/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace

/-!
# Smooth Hodge Inversion on `SL(N, 𝕜)` (`12 ≤ N`)

This module proves Matsushima--Kazhdan coercivity in degrees 1 and 2, exactness `d_2 (d_1 η) = 0`,
co-exactness `d_1^* (d_2^* ω) = 0`, the degree-2 Hodge splitting
`d_1 (d_2^* u) + d_3^* (d_2 u) = L_2 u`, and mollifier Hodge inversion (`hodge_approx_prim`) on
invariant-free unitary Hilbert representations of `SL(N, 𝕜)` (`3 ≤ N`, `14 ≤ cK`), specialized to
`SL(N, ℝ)` and `SL(N, ℂ)` for `12 ≤ N` (`hodge_prim_real`, `hodge_prim_complex`).
-/

public noncomputable section

open scoped Matrix Matrix.Norms.Operator Topology ComplexConjugate
open Filter MeasureTheory
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.LieSpectralGap
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SmoothHodgeInvert

/-! ### 1. Convergence Helpers and Matsushima--Kazhdan Coercivity -/

private theorem cont_sl_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ g.1) :=
  continuous_subtype_val

private theorem tendsto_sum {α ι : Type} {l : Filter α} (s : Finset ι)
    (F : ι → α → ℝ) (L : ι → ℝ) (hF : ∀ i ∈ s, Tendsto (F i) l (𝓝 (L i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, F i a) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hF i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private theorem pilp_tendsto {α ι W : Type} [Finite ι]
    [NormedAddCommGroup W]
    {l : Filter α} {F : α → PiLp 2 fun _ : ι ↦ W} {v : PiLp 2 fun _ : ι ↦ W}
    (hcoord : ∀ i, Tendsto (fun a ↦ F a i) l (𝓝 (v i))) :
    Tendsto F l (𝓝 v) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hsq : Tendsto (fun a ↦ ‖F a - v‖ ^ 2) l (𝓝 0) := by
    have heq : (fun a ↦ ‖F a - v‖ ^ 2) = fun a ↦ ∑ i : ι, ‖F a i - v i‖ ^ 2 := by
      ext a
      rw [PiLp.norm_sq_eq_of_L2]
      rfl
    rw [heq]
    have hsum : Tendsto (fun a ↦ ∑ i : ι, ‖F a i - v i‖ ^ 2) l (𝓝 (∑ _i : ι, (0 : ℝ))) :=
      tendsto_sum Finset.univ (fun i a ↦ ‖F a i - v i‖ ^ 2) (fun _ ↦ 0) fun i _ ↦ by
        have hsub : Tendsto (fun a ↦ ‖F a i - v i‖) l (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp (sub_self (v i) ▸ (hcoord i).sub tendsto_const_nhds)
        simpa using hsub.pow 2
    simpa using hsum
  have hnorm : Tendsto (fun a ↦ ‖F a - v‖) l (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hnorm) ε hε] with a ha
  simpa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using ha

private theorem sum4_swap {ι : Type} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ p, ∑ q, 2 * (∑ a, ∑ b, f a b p q) = 2 * ∑ a, ∑ b, ∑ p, ∑ q, f a b p q := by
  have hm2 : ∀ p, ∑ q, 2 * (∑ a, ∑ b, f a b p q) = 2 * ∑ q, ∑ a, ∑ b, f a b p q :=
    fun p ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hm2]
  rw [← Finset.mul_sum]
  congr 1
  have hq : ∀ p, ∑ q, ∑ a, ∑ b, f a b p q = ∑ a, ∑ b, ∑ q, f a b p q := fun p ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  simp_rw [hq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

private theorem matsushima_slice {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {cK : ℝ}
    (hcK : ∀ A B : SkewLie 𝕜 N,
      ∑ a, inner ℝ (bracketKP A (symBasis 𝕜 N a)) (bracketKP B (symBasis 𝕜 N a)) =
        cK * inner ℝ A B)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (v : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → W) (hv : ∀ p, v p ∈ gardingSub μ ρ) :
    cK * (-∑ p, ∑ q, inner ℝ (lieDeriv ρ (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).val
        (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).tr (v p)) (v q)) ≤
      4 * ∑ a, ∑ p, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (v p)‖ ^ 2 := by
  let X := fun a ↦ symBasis 𝕜 N a
  have hlhs : cK * (-∑ p, ∑ q, inner ℝ (lieDeriv ρ (bracketPP (X p) (X q)).val
        (bracketPP (X p) (X q)).tr (v p)) (v q)) =
      -2 * ∑ a, ∑ b, ∑ p, ∑ q, curvTensor (𝕜 := 𝕜) (N := N) a b p q *
        inner ℝ (lieDeriv ρ (X a).val (X a).tr (v p)) (lieDeriv ρ (X b).val (X b).tr (v q)) := by
    have hpt : ∀ p q,
        cK * inner ℝ (lieDeriv ρ (bracketPP (X p) (X q)).val (bracketPP (X p) (X q)).tr (v p))
          (v q) =
        ∑ a, ∑ b, curvTensor (𝕜 := 𝕜) (N := N) a b p q *
          inner ℝ (lieDeriv ρ (bracketPP (X a) (X b)).val (bracketPP (X a) (X b)).tr (v p))
            (v q) := fun p q ↦ by
      obtain ⟨L, hL⟩ := garding_isDiffVec μ hunit hsc (hv p)
      have hcon := congrArg SkewLie.toMat (curv_contract_bracket hcK p q)
      simp only [map_smul, map_sum] at hcon
      have hcon' : ∑ a, ∑ b, curvTensor (𝕜 := 𝕜) (N := N) a b p q • (bracketPP (X a) (X b)).val =
          cK • (bracketPP (X p) (X q)).val := hcon
      have hL_eq : cK • L (bracketPP (X p) (X q)).val =
          ∑ a, ∑ b, curvTensor (𝕜 := 𝕜) (N := N) a b p q • L (bracketPP (X a) (X b)).val := by
        rw [← map_smul, ← hcon', map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ map_smul L _ _
      rw [(hL _ _).eq_lieDeriv, ← real_inner_smul_left, hL_eq, sum_inner]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum_inner]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [real_inner_smul_left, (hL _ _).eq_lieDeriv]
    have hmul_cK :
        cK * (-∑ p, ∑ q, inner ℝ (lieDeriv ρ (bracketPP (X p) (X q)).val
          (bracketPP (X p) (X q)).tr (v p)) (v q)) =
        -∑ p, ∑ q, ∑ a, ∑ b, curvTensor (𝕜 := 𝕜) (N := N) a b p q *
          inner ℝ (lieDeriv ρ (bracketPP (X a) (X b)).val (bracketPP (X a) (X b)).tr (v p))
            (v q) := by
      rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ hpt p q
    rw [hmul_cK]
    have hbr_step : ∀ a b p q,
        inner ℝ (lieDeriv ρ (bracketPP (X a) (X b)).val (bracketPP (X a) (X b)).tr (v p)) (v q) =
        inner ℝ (lieDeriv ρ (X a).val (X a).tr (v p)) (lieDeriv ρ (X b).val (X b).tr (v q)) -
        inner ℝ (lieDeriv ρ (X b).val (X b).tr (v p)) (lieDeriv ρ (X a).val (X a).tr (v q)) :=
      fun a b p q ↦ by
        have hbr := garding_bracket μ hunit hsc (X a).val (X b).val (X a).tr (X b).tr (hv p)
        have h1 := hasLieDeriv_skew hunit
          (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
            (garding_lieDeriv μ hunit hsc (X b).val (X b).tr (hv p))) (X a).val (X a).tr)
          (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hv q)) (X a).val (X a).tr)
        have h2 := hasLieDeriv_skew hunit
          (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
            (garding_lieDeriv μ hunit hsc (X a).val (X a).tr (hv p))) (X b).val (X b).tr)
          (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hv q)) (X b).val (X b).tr)
        have heq : inner ℝ (lieDeriv ρ (bracketPP (X a) (X b)).val
            (bracketPP (X a) (X b)).tr (v p)) (v q) =
            inner ℝ (lieDeriv ρ (X a).val (X a).tr (lieDeriv ρ (X b).val (X b).tr (v p))) (v q) -
            inner ℝ (lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X a).val (X a).tr (v p))) (v q) :=
          by
            rw [← inner_sub_left]
            congr 1
            simpa only [bracketPP_val] using hbr.symm
        linarith
    simp_rw [hbr_step, mul_sub]
    have hanti : ∀ a b p q,
        curvTensor (𝕜 := 𝕜) (N := N) b a p q = -curvTensor (𝕜 := 𝕜) (N := N) a b p q :=
      fun a b p q ↦ by
        change inner ℝ (bracketPP (X b) (X a)) (bracketPP (X p) (X q)) =
          -inner ℝ (bracketPP (X a) (X b)) (bracketPP (X p) (X q))
        have ha : bracketPP (X b) (X a) = -bracketPP (X a) (X b) := by
          apply SkewLie.ext
          simp only [bracketPP_val, SkewLie.val_neg]
          noncomm_ring
        rw [ha, inner_neg_left]
    have hsw_ab : ∀ p q,
        ∑ a, ∑ b, (curvTensor (𝕜 := 𝕜) (N := N) a b p q *
          inner ℝ (lieDeriv ρ (X a).val (X a).tr (v p)) (lieDeriv ρ (X b).val (X b).tr (v q)) -
          curvTensor (𝕜 := 𝕜) (N := N) a b p q *
          inner ℝ (lieDeriv ρ (X b).val (X b).tr (v p)) (lieDeriv ρ (X a).val (X a).tr (v q))) =
        2 * ∑ a, ∑ b, curvTensor (𝕜 := 𝕜) (N := N) a b p q *
          inner ℝ (lieDeriv ρ (X a).val (X a).tr (v p)) (lieDeriv ρ (X b).val (X b).tr (v q)) :=
      fun p q ↦ by
        simp_rw [Finset.sum_sub_distrib]
        have h1 : ∑ a, ∑ b, curvTensor (𝕜 := 𝕜) (N := N) a b p q *
            inner ℝ (lieDeriv ρ (X b).val (X b).tr (v p)) (lieDeriv ρ (X a).val (X a).tr (v q)) =
            -∑ a, ∑ b, curvTensor (𝕜 := 𝕜) (N := N) a b p q *
              inner ℝ (lieDeriv ρ (X a).val (X a).tr (v p))
                (lieDeriv ρ (X b).val (X b).tr (v q)) := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hanti a b p q, neg_mul]
        rw [h1]
        ring
    simp_rw [hsw_ab]
    rw [sum4_swap fun a b p q ↦ curvTensor (𝕜 := 𝕜) (N := N) a b p q *
      inner ℝ (lieDeriv ρ (X a).val (X a).tr (v p)) (lieDeriv ρ (X b).val (X b).tr (v q)),
      ← neg_mul]
  rw [hlhs]
  have hcb := curv_form_le (𝕜 := 𝕜) (N := N) (fun a p ↦ lieDeriv ρ (X a).val (X a).tr (v p))
  linarith

section Coercive

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **Matsushima--Kazhdan coercivity in degree 1** (`3 ≤ N`, `14 ≤ cK`)
(`\label{thm:gs-shi-coercive}`). -/
theorem hodge_coercive_one (hN : 3 ≤ N) {cK : ℝ} (hcK_ge : 14 ≤ cK)
    (hcK : ∀ A B : SkewLie 𝕜 N,
      ∑ a, inner ℝ (bracketKP A (symBasis 𝕜 N a)) (bracketKP B (symBasis 𝕜 N a)) =
        cK * inner ℝ A B)
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    {η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hη : η ∈ formOneSub ρ) (hg : IsGardingOne μ ρ η) :
    ‖η‖ ^ 2 ≤ ((11 / 3 : ℝ) * (3600 * (2 * (3 * Real.log 4) ^ 2 + 1))) *
      inner ℝ (lapOne ρ η) η := by
  let Qp : ℝ := ∑ a, ∑ p, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η p)‖ ^ 2
  let Qk : ℝ := ∑ p, ∑ r, ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η p)‖ ^ 2
  have hQp_nn : 0 ≤ Qp := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQk_nn : 0 ≤ Qk := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmat := matsushima_slice hcK μ hunit hsc (fun p ↦ η p) hg
  rw [bracket_sum_one μ hunit hsc hη hg, neg_neg] at hmat
  have hQk_le : Qk ≤ (4 / 7 : ℝ) * Qp := by nlinarith
  have hlap : inner ℝ (lapOne ρ η) η = Qp - Qk := by
    rw [PiLp.inner_apply]
    have hpt : ∀ p, inner ℝ ((lapOne ρ η) p) (η p) =
        (∑ a, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η p)‖ ^ 2) -
        (∑ r, ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η p)‖ ^ 2) := fun p ↦ by
      change inner ℝ (casimirOp ρ (η p)) (η p) = _
      rw [casimir_inner μ hunit hsc (hg p) (hg p)]
      simp_rw [real_inner_self_eq_norm_sq]
    simp_rw [hpt, Finset.sum_sub_distrib]
    dsimp only [Qp, Qk]
    congr 1
    exact Finset.sum_comm
  have hgap : ‖η‖ ^ 2 ≤ (3600 * (2 * (3 * Real.log 4) ^ 2 + 1)) * (Qp + Qk) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
      lie_gap_bound hN hunit hsc hinv (garding_isDiffVec μ hunit hsc (hg p))
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hsw : ∑ p, ∑ a, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η p)‖ ^ 2 = Qp :=
      Finset.sum_comm
    rwa [hsw] at hsum
  have hC_nn : 0 ≤ (3600 * (2 * (3 * Real.log 4) ^ 2 + 1) : ℝ) := by positivity
  have hcomb : Qp + Qk ≤ (11 / 3 : ℝ) * (Qp - Qk) := by linarith
  rw [hlap]
  calc ‖η‖ ^ 2 ≤ (3600 * (2 * (3 * Real.log 4) ^ 2 + 1)) * (Qp + Qk) := hgap
    _ ≤ (3600 * (2 * (3 * Real.log 4) ^ 2 + 1)) * ((11 / 3 : ℝ) * (Qp - Qk)) :=
        mul_le_mul_of_nonneg_left hcomb hC_nn
    _ = ((11 / 3 : ℝ) * (3600 * (2 * (3 * Real.log 4) ^ 2 + 1))) * (Qp - Qk) := by ring

/-- **Matsushima--Kazhdan coercivity in degree 2** (`3 ≤ N`, `14 ≤ cK`)
(`\label{thm:gs-shi-coercive}`). -/
theorem hodge_coercive_two (hN : 3 ≤ N) {cK : ℝ} (hcK_ge : 14 ≤ cK)
    (hcK : ∀ A B : SkewLie 𝕜 N,
      ∑ a, inner ℝ (bracketKP A (symBasis 𝕜 N a)) (bracketKP B (symBasis 𝕜 N a)) =
        cK * inner ℝ A B)
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hg : IsGardingTwo μ ρ ω) :
    ‖ω‖ ^ 2 ≤ ((11 / 3 : ℝ) * (3600 * (2 * (3 * Real.log 4) ^ 2 + 1))) *
      inner ℝ (lapTwo ρ ω) ω := by
  let Qp : ℝ :=
    ∑ a, ∑ b, ∑ c, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))‖ ^ 2
  let Qk : ℝ := ∑ b, ∑ c, ∑ r,
    ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (b, c))‖ ^ 2
  have hQk_nn : 0 ≤ Qk := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmat_sum : cK * ((1 / 2 : ℝ) * Qk) ≤ 4 * Qp := by
    have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
      matsushima_slice hcK μ hunit hsc (fun p ↦ ω (p, c)) (fun p ↦ hg p c)
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, bracket_sum_two μ hunit hsc hω hg,
      neg_mul, neg_neg, ← Finset.mul_sum] at hsum
    have hsw :
        ∑ c, ∑ a, ∑ p, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (p, c))‖ ^ 2 =
        Qp := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    rwa [hsw] at hsum
  have hQk_le : Qk ≤ (4 / 7 : ℝ) * Qp := by nlinarith
  have hlap : inner ℝ (lapTwo ρ ω) ω = Qp - Qk := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hpt : ∀ b c, inner ℝ ((lapTwo ρ ω) (b, c)) (ω (b, c)) =
        (∑ a, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))‖ ^ 2) -
        (∑ r, ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (b, c))‖ ^ 2) :=
      fun b c ↦ by
        change inner ℝ (casimirOp ρ (ω (b, c))) (ω (b, c)) = _
        rw [casimir_inner μ hunit hsc (hg b c) (hg b c)]
        simp_rw [real_inner_self_eq_norm_sq]
    simp_rw [hpt, Finset.sum_sub_distrib]
    dsimp only [Qp, Qk]
    congr 1
    have h1 : ∀ b,
        ∑ c, ∑ a, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))‖ ^ 2 =
        ∑ a, ∑ c, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))‖ ^ 2 :=
      fun b ↦ Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm
  have hgap : ‖ω‖ ^ 2 ≤ (3600 * (2 * (3 * Real.log 4) ^ 2 + 1)) * (Qp + Qk) := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
      Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
        lie_gap_bound hN hunit hsc hinv (garding_isDiffVec μ hunit hsc (hg b c))
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hsw :
        ∑ b, ∑ c, ∑ a, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))‖ ^ 2 =
        Qp := by
      have h1 : ∀ b, ∑ c, ∑ a,
          ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))‖ ^ 2 =
          ∑ a, ∑ c, ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))‖ ^ 2 :=
        fun b ↦ Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rwa [hsw] at hsum
  have hC_nn : 0 ≤ (3600 * (2 * (3 * Real.log 4) ^ 2 + 1) : ℝ) := by positivity
  have hcomb : Qp + Qk ≤ (11 / 3 : ℝ) * (Qp - Qk) := by linarith
  rw [hlap]
  calc ‖ω‖ ^ 2 ≤ (3600 * (2 * (3 * Real.log 4) ^ 2 + 1)) * (Qp + Qk) := hgap
    _ ≤ (3600 * (2 * (3 * Real.log 4) ^ 2 + 1)) * ((11 / 3 : ℝ) * (Qp - Qk)) :=
        mul_le_mul_of_nonneg_left hcomb hC_nn
    _ = ((11 / 3 : ℝ) * (3600 * (2 * (3 * Real.log 4) ^ 2 + 1))) * (Qp - Qk) := by ring

/-! ### 2. Exactness, Co-Exactness, and Degree-2 Hodge Splitting -/

/-- Exactness `d_2 (d_1 η) = 0` on Gårding `1`-forms (`\label{prop:gs-shi-split}`). -/
theorem ext_sq_zero (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hη : η ∈ formOneSub ρ) (hg : IsGardingOne μ ρ η) :
    extTwo ρ (extOne ρ η) = 0 := by
  ext ⟨a, b, c⟩
  let X := fun i ↦ symBasis 𝕜 N i
  have hsub : ∀ i j k,
      lieDeriv ρ (X i).val (X i).tr
        (lieDeriv ρ (X j).val (X j).tr (η k) - lieDeriv ρ (X k).val (X k).tr (η j)) =
      lieDeriv ρ (X i).val (X i).tr (lieDeriv ρ (X j).val (X j).tr (η k)) -
      lieDeriv ρ (X i).val (X i).tr (lieDeriv ρ (X k).val (X k).tr (η j)) := fun i j k ↦ by
    have h1 := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
      (garding_lieDeriv μ hunit hsc (X j).val (X j).tr (hg k))) (X i).val (X i).tr
    have h2 := hasLieDeriv_smul (-1) (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
      (garding_lieDeriv μ hunit hsc (X k).val (X k).tr (hg j))) (X i).val (X i).tr)
    have ha := (hasLieDeriv_add h1 h2).eq_lieDeriv
    simpa only [neg_one_smul, ← sub_eq_add_neg] using ha
  have hbr : ∀ i j k,
      lieDeriv ρ (X i).val (X i).tr (lieDeriv ρ (X j).val (X j).tr (η k)) -
      lieDeriv ρ (X j).val (X j).tr (lieDeriv ρ (X i).val (X i).tr (η k)) =
      ∑ d, (-∑ r, structConst 𝕜 N r i j * structConst 𝕜 N r k d) • η d := fun i j k ↦ by
    have h1 := garding_bracket μ hunit hsc (X i).val (X j).val (X i).tr (X j).tr (hg k)
    obtain ⟨L, hL⟩ := garding_isDiffVec μ hunit hsc (hg k)
    have hbr_val : (X i).val * (X j).val - (X j).val * (X i).val =
        ∑ r, (-structConst 𝕜 N r i j) • (skewBasis 𝕜 N r).val :=
      bracket_pp_expand i j
    rw [h1, (hL _ _).eq_lieDeriv, hbr_val, map_sum]
    have hstep : ∀ r, L ((-structConst 𝕜 N r i j) • (skewBasis 𝕜 N r).val) =
        ∑ d, (-(structConst 𝕜 N r i j * structConst 𝕜 N r k d)) • η d := fun r ↦ by
      rw [map_smul, ← (hL _ (skewBasis 𝕜 N r).tr).eq_lieDeriv,
        form_one_skew hη (fun d ↦ garding_isDiffVec μ hunit hsc (hg d)) r k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [smul_smul, neg_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_smul, Finset.sum_neg_distrib]
  have hjac : ∀ d,
      (∑ r, structConst 𝕜 N r a b * structConst 𝕜 N r c d) +
      (∑ r, structConst 𝕜 N r b c * structConst 𝕜 N r a d) +
      (∑ r, structConst 𝕜 N r c a * structConst 𝕜 N r b d) = 0 := fun d ↦ by
    have htr : ∀ i j k,
        ∑ r, structConst 𝕜 N r i j * structConst 𝕜 N r k d =
        -inner ℝ (bracketKP (bracketPP (X i) (X j)) (X k)) (X d) := fun i j k ↦ by
      have hs :=
        (skewBasis 𝕜 N).sum_inner_mul_inner (bracketPP (X i) (X j)) (bracketPP (X k) (X d))
      have h1 : ∀ r, structConst 𝕜 N r i j * structConst 𝕜 N r k d =
          inner ℝ (bracketPP (X i) (X j)) (skewBasis 𝕜 N r) *
          inner ℝ (skewBasis 𝕜 N r) (bracketPP (X k) (X d)) := fun r ↦ by
        rw [struct_const_def, struct_const_def, inner_bracketKP, inner_bracketKP,
          real_inner_comm (skewBasis 𝕜 N r) (bracketPP (X i) (X j))]
        ring
      simp_rw [h1]
      rw [hs, inner_bracketKP, neg_neg]
    rw [htr a b c, htr b c a, htr c a b]
    have hjac_mat :
        ((bracketKP (bracketPP (X a) (X b)) (X c)).val +
         (bracketKP (bracketPP (X b) (X c)) (X a)).val +
         (bracketKP (bracketPP (X c) (X a)) (X b)).val) = 0 := by
      simp only [bracketKP_val, bracketPP_val]
      noncomm_ring
    have hsum_in : inner ℝ (bracketKP (bracketPP (X a) (X b)) (X c)) (X d) +
        inner ℝ (bracketKP (bracketPP (X b) (X c)) (X a)) (X d) +
        inner ℝ (bracketKP (bracketPP (X c) (X a)) (X b)) (X d) = 0 := by
      simp only [SymLie.inner_def, ← map_add, ← Matrix.trace_add, ← Matrix.add_mul]
      rw [hjac_mat, Matrix.zero_mul, Matrix.trace_zero, map_zero]
    linarith
  change lieDeriv ρ (X a).val (X a).tr (lieDeriv ρ (X b).val (X b).tr (η c) -
      lieDeriv ρ (X c).val (X c).tr (η b)) +
    lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X c).val (X c).tr (η a) -
      lieDeriv ρ (X a).val (X a).tr (η c)) +
    lieDeriv ρ (X c).val (X c).tr (lieDeriv ρ (X a).val (X a).tr (η b) -
      lieDeriv ρ (X b).val (X b).tr (η a)) = 0
  rw [hsub a b c, hsub b c a, hsub c a b]
  have hre : (lieDeriv ρ (X a).val (X a).tr (lieDeriv ρ (X b).val (X b).tr (η c)) -
        lieDeriv ρ (X a).val (X a).tr (lieDeriv ρ (X c).val (X c).tr (η b))) +
      (lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X c).val (X c).tr (η a)) -
        lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X a).val (X a).tr (η c))) +
      (lieDeriv ρ (X c).val (X c).tr (lieDeriv ρ (X a).val (X a).tr (η b)) -
        lieDeriv ρ (X c).val (X c).tr (lieDeriv ρ (X b).val (X b).tr (η a))) =
      (lieDeriv ρ (X a).val (X a).tr (lieDeriv ρ (X b).val (X b).tr (η c)) -
        lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X a).val (X a).tr (η c))) +
      (lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X c).val (X c).tr (η a)) -
        lieDeriv ρ (X c).val (X c).tr (lieDeriv ρ (X b).val (X b).tr (η a))) +
      (lieDeriv ρ (X c).val (X c).tr (lieDeriv ρ (X a).val (X a).tr (η b)) -
        lieDeriv ρ (X a).val (X a).tr (lieDeriv ρ (X c).val (X c).tr (η b))) := by abel
  rw [hre, hbr a b c, hbr b c a, hbr c a b, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [← add_smul, ← add_smul]
  have hz : -(∑ r, structConst 𝕜 N r a b * structConst 𝕜 N r c d) +
      -(∑ r, structConst 𝕜 N r b c * structConst 𝕜 N r a d) +
      -(∑ r, structConst 𝕜 N r c a * structConst 𝕜 N r b d) = 0 := by linarith [hjac d]
  rw [hz, zero_smul]

/-- Co-exactness `d_1^* (d_2^* ω) = 0` on Gårding `2`-forms (`\label{prop:gs-shi-split}`). -/
theorem codiff_sq_zero (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hg : IsGardingTwo μ ρ ω) :
    codiffOne ρ (codiffTwo ρ ω) = 0 := by
  let X := fun i ↦ symBasis 𝕜 N i
  rw [codiff_one_def]
  change -∑ b, lieDeriv ρ (X b).val (X b).tr ((codiffTwo ρ ω) b) = 0
  have hterm : ∀ b, lieDeriv ρ (X b).val (X b).tr ((codiffTwo ρ ω) b) =
      -∑ a, lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X a).val (X a).tr (ω (a, b))) := fun b ↦ by
    change lieDeriv ρ (X b).val (X b).tr (-∑ a, lieDeriv ρ (X a).val (X a).tr (ω (a, b))) = _
    rw [← neg_one_smul ℝ (∑ a, _),
      lie_lin_smul μ hunit hsc _ _ (-1) (Submodule.sum_mem _ fun a _ ↦
        garding_lieDeriv μ hunit hsc _ _ (hg a b)),
      neg_one_smul,
      lie_lin_sum μ hunit hsc _ _ _ _ fun a _ ↦ garding_lieDeriv μ hunit hsc _ _ (hg a b)]
  simp_rw [hterm, Finset.sum_neg_distrib, neg_neg]
  have htwice : (2 : ℝ) • ∑ b, ∑ a,
      lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X a).val (X a).tr (ω (a, b))) = 0 := by
    have hsw : ∑ b, ∑ a,
        lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X a).val (X a).tr (ω (a, b))) =
        -∑ b, ∑ a,
          lieDeriv ρ (X a).val (X a).tr (lieDeriv ρ (X b).val (X b).tr (ω (a, b))) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hω.1 a b, ← neg_one_smul ℝ (ω (a, b)),
        lie_lin_smul μ hunit hsc _ _ (-1) (hg a b),
        lie_lin_smul μ hunit hsc _ _ (-1) (garding_lieDeriv μ hunit hsc _ _ (hg a b)),
        neg_one_smul]
    have hdiff : (2 : ℝ) • ∑ b, ∑ a,
        lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X a).val (X a).tr (ω (a, b))) =
        ∑ b, ∑ a, (lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X a).val (X a).tr (ω (a, b))) -
          lieDeriv ρ (X a).val (X a).tr (lieDeriv ρ (X b).val (X b).tr (ω (a, b)))) := by
      rw [two_smul]
      conv_lhs =>
        rhs
        rw [hsw]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_sub_distrib]
    rw [hdiff]
    have hbr : ∀ b a,
        lieDeriv ρ (X b).val (X b).tr (lieDeriv ρ (X a).val (X a).tr (ω (a, b))) -
        lieDeriv ρ (X a).val (X a).tr (lieDeriv ρ (X b).val (X b).tr (ω (a, b))) =
        ∑ r, (-structConst 𝕜 N r b a) •
          ((∑ p, structConst 𝕜 N r a p • ω (p, b)) + (∑ q, structConst 𝕜 N r b q • ω (a, q))) :=
      fun b a ↦ by
        rw [garding_bracket μ hunit hsc (X b).val (X a).val (X b).tr (X a).tr (hg a b)]
        obtain ⟨L, hL⟩ := garding_isDiffVec μ hunit hsc (hg a b)
        have hbr_val : (X b).val * (X a).val - (X a).val * (X b).val =
            ∑ r, (-structConst 𝕜 N r b a) • (skewBasis 𝕜 N r).val :=
          bracket_pp_expand b a
        rw [(hL _ _).eq_lieDeriv, hbr_val, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, ← (hL _ (skewBasis 𝕜 N r).tr).eq_lieDeriv,
          form_two_skew hω (fun x y ↦ garding_isDiffVec μ hunit hsc (hg x y)) r a b]
    simp_rw [hbr]
    rw [Finset.sum_comm]
    have hswap_r : ∑ a, ∑ b, ∑ r, (-structConst 𝕜 N r b a) •
          ((∑ p, structConst 𝕜 N r a p • ω (p, b)) + (∑ q, structConst 𝕜 N r b q • ω (a, q))) =
        ∑ r, ∑ b, ∑ a, (-structConst 𝕜 N r b a) •
          ((∑ p, structConst 𝕜 N r a p • ω (p, b)) + (∑ q, structConst 𝕜 N r b q • ω (a, q))) := by
      have h1 : ∀ a, ∑ b, ∑ r, (-structConst 𝕜 N r b a) •
          ((∑ p, structConst 𝕜 N r a p • ω (p, b)) + (∑ q, structConst 𝕜 N r b q • ω (a, q))) =
          ∑ r, ∑ b, (-structConst 𝕜 N r b a) •
          ((∑ p, structConst 𝕜 N r a p • ω (p, b)) + (∑ q, structConst 𝕜 N r b q • ω (a, q))) :=
        fun a ↦ Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    rw [hswap_r]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp_rw [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
    have hzero1 :
        ∑ b, ∑ a, ∑ p, ((-structConst 𝕜 N r b a) * structConst 𝕜 N r a p) • ω (p, b) = 0 := by
      have hneg : ∑ b, ∑ a, ∑ p,
            ((-structConst 𝕜 N r b a) * structConst 𝕜 N r a p) • ω (p, b) =
          -(∑ b, ∑ a, ∑ p,
            ((-structConst 𝕜 N r b a) * structConst 𝕜 N r a p) • ω (p, b)) := by
        have h1 :
            ∑ b, ∑ a, ∑ p, ((-structConst 𝕜 N r b a) * structConst 𝕜 N r a p) • ω (p, b) =
            ∑ p, ∑ a, ∑ b, ((-structConst 𝕜 N r b a) * structConst 𝕜 N r a p) • ω (p, b) := by
          have hs1 : ∀ b, ∑ a, ∑ p,
              ((-structConst 𝕜 N r b a) * structConst 𝕜 N r a p) • ω (p, b) =
              ∑ p, ∑ a, ((-structConst 𝕜 N r b a) * structConst 𝕜 N r a p) • ω (p, b) :=
            fun b ↦ Finset.sum_comm
          simp_rw [hs1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        conv_lhs => rw [h1]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hω.1 p b, smul_neg, struct_const_skew 𝕜 N r p a, struct_const_skew 𝕜 N r a b]
        congr 1
        congr 1
        ring
      have h2 : (2 : ℝ) • ∑ b, ∑ a, ∑ p,
          ((-structConst 𝕜 N r b a) * structConst 𝕜 N r a p) • ω (p, b) = 0 := by
        rw [two_smul]
        conv_lhs =>
          rhs
          rw [hneg]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hzero2 :
        ∑ b, ∑ a, ∑ q, ((-structConst 𝕜 N r b a) * structConst 𝕜 N r b q) • ω (a, q) = 0 := by
      have hneg : ∑ b, ∑ a, ∑ q,
            ((-structConst 𝕜 N r b a) * structConst 𝕜 N r b q) • ω (a, q) =
          -(∑ b, ∑ a, ∑ q,
            ((-structConst 𝕜 N r b a) * structConst 𝕜 N r b q) • ω (a, q)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hω.1 a q, smul_neg]
        congr 1
        congr 1
        ring
      have h2 : (2 : ℝ) • ∑ b, ∑ a, ∑ q,
          ((-structConst 𝕜 N r b a) * structConst 𝕜 N r b q) • ω (a, q) = 0 := by
        rw [two_smul]
        conv_lhs =>
          rhs
          rw [hneg]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hzero1, hzero2, add_zero]
  exact (smul_eq_zero.mp htwice).resolve_left (by norm_num)

end Coercive

private theorem inner_extOne_codiffTwo {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hgη : IsGardingOne μ ρ η)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hgω : IsGardingTwo μ ρ ω) :
    inner ℝ (extOne ρ η) ω = 2 * inner ℝ η (codiffTwo ρ ω) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  have hpt : ∀ a b, inner ℝ ((extOne ρ η) (a, b)) (ω (a, b)) =
      inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η b)) (ω (a, b)) -
      inner ℝ (lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (η a)) (ω (a, b)) :=
    fun a b ↦ inner_sub_left _ _ _
  simp_rw [hpt, Finset.sum_sub_distrib]
  have hsw : ∑ a, ∑ b, inner ℝ (lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (η a))
      (ω (a, b)) =
      -∑ a, ∑ b, inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η b))
        (ω (a, b)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hω.1 a b, inner_neg_right]
  rw [hsw, sub_neg_eq_add, ← two_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change ∑ a, inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η b)) (ω (a, b)) =
    inner ℝ (η b) (-∑ a, lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (a, b)))
  rw [inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsk := hasLieDeriv_skew hunit
    (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hgη b))
      (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr)
    (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hgω a b))
      (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr)
  linarith

private theorem inner_extTwo_codiffThree {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {α : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
        Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hα_cyc : ∀ a b c, α (b, c, a) = α (a, b, c))
    (hgα : ∀ a b c, α (a, b, c) ∈ gardingSub μ ρ)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hgω : IsGardingTwo μ ρ ω) :
    inner ℝ α (extTwo ρ ω) = 3 * inner ℝ (codiffThree ρ α) ω := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hpt : ∀ a b c, inner ℝ (α (a, b, c)) ((extTwo ρ ω) (a, b, c)) =
      inner ℝ (α (a, b, c)) (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))) +
      inner ℝ (α (a, b, c)) (lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (ω (c, a))) +
      inner ℝ (α (a, b, c)) (lieDeriv ρ (symBasis 𝕜 N c).val (symBasis 𝕜 N c).tr (ω (a, b))) :=
    fun a b c ↦ by
      change inner ℝ _ (_ + _ + _) = _
      rw [inner_add_right, inner_add_right]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hcyc : ∀ {F : Fin (Module.finrank ℝ (SymLie 𝕜 N)) →
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) → Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ},
      ∑ a, ∑ b, ∑ c, F b c a = ∑ a, ∑ b, ∑ c, F a b c := fun {F} ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  have h2 : ∑ a, ∑ b, ∑ c, inner ℝ (α (a, b, c))
      (lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (ω (c, a))) =
      ∑ a, ∑ b, ∑ c, inner ℝ (α (a, b, c))
        (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))) := by
    rw [← hcyc (F := fun a b c ↦ inner ℝ (α (a, b, c))
      (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))))]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by rw [hα_cyc a b c]
  have h3 : ∑ a, ∑ b, ∑ c, inner ℝ (α (a, b, c))
      (lieDeriv ρ (symBasis 𝕜 N c).val (symBasis 𝕜 N c).tr (ω (a, b))) =
      ∑ a, ∑ b, ∑ c, inner ℝ (α (a, b, c))
        (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))) := by
    rw [← h2, ← hcyc (F := fun a b c ↦ inner ℝ (α (a, b, c))
      (lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (ω (c, a))))]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by rw [hα_cyc a b c]
  rw [h2, h3]
  have h3x : (∑ a, ∑ b, ∑ c, inner ℝ (α (a, b, c))
      (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c)))) +
      (∑ a, ∑ b, ∑ c, inner ℝ (α (a, b, c))
        (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c)))) +
      (∑ a, ∑ b, ∑ c, inner ℝ (α (a, b, c))
        (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c)))) =
      3 * ∑ a, ∑ b, ∑ c, inner ℝ (α (a, b, c))
        (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))) := by ring
  rw [h3x]
  congr 1
  have hre : ∑ a, ∑ b, ∑ c, inner ℝ (α (a, b, c))
      (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))) =
      ∑ b, ∑ c, ∑ a, inner ℝ (α (a, b, c))
        (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  rw [hre]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  change ∑ a, inner ℝ (α (a, b, c))
      (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c))) =
    inner ℝ (-∑ a, lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (α (a, b, c))) (ω (b, c))
  rw [inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsk := hasLieDeriv_skew hunit
    (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hgα a b c))
      (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr)
    (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hgω b c))
      (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr)
  linarith

private theorem codiffThree_extTwo_mem {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {u : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hu : u ∈ formTwoSub ρ) (hgu : IsGardingTwo μ ρ u) :
    codiffThree ρ (extTwo ρ u) ∈ formTwoSub ρ := by
  have hga : ∀ a b c, (extTwo ρ u) (a, b, c) ∈ gardingSub μ ρ := fun a b c ↦
    Submodule.add_mem _ (Submodule.add_mem _ (garding_lieDeriv μ hunit hsc _ _ (hgu b c))
      (garding_lieDeriv μ hunit hsc _ _ (hgu c a)))
      (garding_lieDeriv μ hunit hsc _ _ (hgu a b))
  have hskew : ∀ a b c, (extTwo ρ u) (a, c, b) = -(extTwo ρ u) (a, b, c) := fun a b c ↦ by
    change lieDeriv ρ _ _ (u (c, b)) + lieDeriv ρ _ _ (u (b, a)) + lieDeriv ρ _ _ (u (a, c)) =
      -(lieDeriv ρ _ _ (u (b, c)) + lieDeriv ρ _ _ (u (c, a)) + lieDeriv ρ _ _ (u (a, b)))
    rw [hu.1 b c, hu.1 a b, hu.1 c a, ← neg_one_smul ℝ (u (b, c)),
      ← neg_one_smul ℝ (u (a, b)), ← neg_one_smul ℝ (u (c, a)),
      lie_lin_smul μ hunit hsc _ _ (-1) (hgu b c),
      lie_lin_smul μ hunit hsc _ _ (-1) (hgu a b),
      lie_lin_smul μ hunit hsc _ _ (-1) (hgu c a),
      neg_one_smul, neg_one_smul, neg_one_smul]
    abel
  have h3eq : ∀ (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1) a b c,
      ρ k ((extTwo ρ u) (a, b, c)) =
      ∑ p, ∑ q, ∑ s, (conjMat k hk a p * conjMat k hk b q * conjMat k hk c s) •
        (extTwo ρ u) (p, q, s) := fun k hk a b c ↦ by
    have ht : ∀ x y z, ρ k (lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (u (y, z))) =
        ∑ p, ∑ q, ∑ s, (conjMat k hk x p * conjMat k hk y q * conjMat k hk z s) •
          lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (u (q, s)) := fun x y z ↦ by
      rw [lie_conj_sym μ hunit hsc k hk x (hgu y z), hu.2 k hk y z]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [lie_lin_sum μ hunit hsc _ _ _ _ fun q _ ↦
        Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hgu q s), Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [lie_lin_sum μ hunit hsc _ _ _ _ fun s _ ↦ Submodule.smul_mem _ _ (hgu q s),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [lie_lin_smul μ hunit hsc _ _ _ (hgu q s), smul_smul, mul_assoc]
    change ρ k (lieDeriv ρ _ _ (u (b, c)) + lieDeriv ρ _ _ (u (c, a)) +
      lieDeriv ρ _ _ (u (a, b))) = _
    rw [map_add, map_add, ht a b c, ht b c a, ht c a b]
    have hcyc1 : ∀ {F : Fin (Module.finrank ℝ (SymLie 𝕜 N)) →
        Fin (Module.finrank ℝ (SymLie 𝕜 N)) → Fin (Module.finrank ℝ (SymLie 𝕜 N)) → W},
        ∑ p, ∑ q, ∑ s, F q s p = ∑ p, ∑ q, ∑ s, F p q s := fun {F} ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
    have h2 : ∑ p, ∑ q, ∑ s, (conjMat k hk b p * conjMat k hk c q * conjMat k hk a s) •
        lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (u (q, s)) =
        ∑ p, ∑ q, ∑ s, (conjMat k hk a p * conjMat k hk b q * conjMat k hk c s) •
        lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (u (s, p)) := by
      rw [← hcyc1 (F := fun p q s ↦ (conjMat k hk b p * conjMat k hk c q * conjMat k hk a s) •
        lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (u (q, s)))]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun s _ ↦ by
          congr 1
          ring
    have h3 : ∑ p, ∑ q, ∑ s, (conjMat k hk c p * conjMat k hk a q * conjMat k hk b s) •
        lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (u (q, s)) =
        ∑ p, ∑ q, ∑ s, (conjMat k hk a p * conjMat k hk b q * conjMat k hk c s) •
        lieDeriv ρ (symBasis 𝕜 N s).val (symBasis 𝕜 N s).tr (u (p, q)) := by
      rw [← hcyc1 (F := fun p q s ↦ (conjMat k hk a p * conjMat k hk b q * conjMat k hk c s) •
        lieDeriv ρ (symBasis 𝕜 N s).val (symBasis 𝕜 N s).tr (u (p, q)))]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun s _ ↦ by
          congr 1
          ring
    rw [h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← smul_add, ← smul_add]
    rfl
  refine ⟨fun b c ↦ ?_, fun k hk b c ↦ ?_⟩
  · change -∑ a, lieDeriv ρ _ _ ((extTwo ρ u) (a, c, b)) =
      -(-∑ a, lieDeriv ρ _ _ ((extTwo ρ u) (a, b, c)))
    rw [neg_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hskew a b c, ← neg_one_smul ℝ ((extTwo ρ u) (a, b, c)),
      lie_lin_smul μ hunit hsc _ _ (-1) (hga a b c), neg_one_smul, neg_neg]
  · change ρ k (-∑ a, lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
        ((extTwo ρ u) (a, b, c))) =
      ∑ q, ∑ s, (conjMat k hk b q * conjMat k hk c s) •
        (-∑ p, lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr ((extTwo ρ u) (p, q, s)))
    rw [map_neg, map_sum]
    have hterm : ∀ a, ρ k (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
        ((extTwo ρ u) (a, b, c))) =
        ∑ p, ∑ r, ∑ q, ∑ s,
          (conjMat k hk a p * conjMat k hk a r * (conjMat k hk b q * conjMat k hk c s)) •
          lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr ((extTwo ρ u) (r, q, s)) :=
      fun a ↦ by
        rw [lie_conj_sym μ hunit hsc k hk a (hga a b c), h3eq k hk a b c]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [lie_lin_sum μ hunit hsc _ _ _ _ fun r _ ↦
          Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun s _ ↦
            Submodule.smul_mem _ _ (hga r q s), Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [lie_lin_sum μ hunit hsc _ _ _ _ fun q _ ↦
          Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hga r q s), Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [lie_lin_sum μ hunit hsc _ _ _ _ fun s _ ↦ Submodule.smul_mem _ _ (hga r q s),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [lie_lin_smul μ hunit hsc _ _ _ (hga r q s), smul_smul]
        congr 1
        ring
    simp_rw [hterm]
    have hsum_eq : ∑ a, ∑ p, ∑ r, ∑ q, ∑ s,
        (conjMat k hk a p * conjMat k hk a r * (conjMat k hk b q * conjMat k hk c s)) •
          lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr ((extTwo ρ u) (r, q, s)) =
        ∑ q, ∑ s, (conjMat k hk b q * conjMat k hk c s) •
          ∑ p, lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr ((extTwo ρ u) (p, q, s)) := by
      rw [Finset.sum_comm]
      have h1 : ∀ p, ∑ a, ∑ r, ∑ q, ∑ s,
          (conjMat k hk a p * conjMat k hk a r * (conjMat k hk b q * conjMat k hk c s)) •
            lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr ((extTwo ρ u) (r, q, s)) =
          ∑ q, ∑ s, (conjMat k hk b q * conjMat k hk c s) •
            lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr ((extTwo ρ u) (p, q, s)) :=
        fun p ↦ by
          rw [Finset.sum_comm]
          have h2 : ∀ r, ∑ a, ∑ q, ∑ s,
              (conjMat k hk a p * conjMat k hk a r * (conjMat k hk b q * conjMat k hk c s)) •
                lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr ((extTwo ρ u) (r, q, s)) =
              ∑ q, ∑ s, ((if p = r then (1 : ℝ) else 0) *
                (conjMat k hk b q * conjMat k hk c s)) •
                lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr ((extTwo ρ u) (r, q, s)) :=
            fun r ↦ by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← Finset.sum_smul, ← Finset.sum_mul, conj_mat_orth k hk p r]
          simp_rw [h2]
          rw [Finset.sum_eq_single p]
          · simp
          · intro r _ hr
            refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
            simp [Ne.symm hr]
          · intro hm
            exact absurd (Finset.mem_univ _) hm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ (Finset.smul_sum).symm
    rw [hsum_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ (smul_neg _ _).symm

/-- **Degree-2 Hodge splitting**: `d_1 (d_2^* u) + d_3^* (d_2 u) = L_2 u` on Gårding `2`-forms
(`3 ≤ N`) (`\label{prop:gs-shi-split}`). -/
theorem hodge_split_two {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {u : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hu : u ∈ formTwoSub ρ) (hgu : IsGardingTwo μ ρ u) :
    extOne ρ (codiffTwo ρ u) + codiffThree ρ (extTwo ρ u) = lapTwo ρ u := by
  have hg_c2 : IsGardingOne μ ρ (codiffTwo ρ u) := fun b ↦
    Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ ↦ garding_lieDeriv μ hunit hsc _ _ (hgu a b))
  have hga : ∀ a b c, (extTwo ρ u) (a, b, c) ∈ gardingSub μ ρ := fun a b c ↦
    Submodule.add_mem _ (Submodule.add_mem _ (garding_lieDeriv μ hunit hsc _ _ (hgu b c))
      (garding_lieDeriv μ hunit hsc _ _ (hgu c a)))
      (garding_lieDeriv μ hunit hsc _ _ (hgu a b))
  have hcyc : ∀ a b c, (extTwo ρ u) (b, c, a) = (extTwo ρ u) (a, b, c) := fun a b c ↦ by
    change _ + _ + _ = _ + _ + _
    abel
  let D := extOne ρ (codiffTwo ρ u) + codiffThree ρ (extTwo ρ u) - lapTwo ρ u
  have hD_mem : D ∈ formTwoSub ρ :=
    Submodule.sub_mem _ (Submodule.add_mem _
      (ext_one_mem μ hunit hsc (codiff_two_mem μ hunit hsc hu hgu) hg_c2)
      (codiffThree_extTwo_mem μ hunit hsc hu hgu))
      (lap_two_mem μ hunit hsc hu hgu)
  have hpair : ∀ v, v ∈ formTwoSub ρ → IsGardingTwo μ ρ v → inner ℝ D v = 0 := fun v hv hgv ↦ by
    have hadd_mem : u + v ∈ formTwoSub ρ := Submodule.add_mem _ hu hv
    have hsub_mem : u - v ∈ formTwoSub ρ := Submodule.sub_mem _ hu hv
    have hadd_g : IsGardingTwo μ ρ (u + v) := fun a b ↦ Submodule.add_mem _ (hgu a b) (hgv a b)
    have hsub_g : IsGardingTwo μ ρ (u - v) := fun a b ↦ Submodule.sub_mem _ (hgu a b) (hgv a b)
    have hkp := kuga_two μ hunit hsc hadd_mem hadd_g
    have hkm := kuga_two μ hunit hsc hsub_mem hsub_g
    have hlin_add : ∀ x y z,
        lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (u (y, z) + v (y, z)) =
        lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (u (y, z)) +
        lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (v (y, z)) := fun x y z ↦
      (hasLieDeriv_add (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hgu y z)) _ _)
        (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hgv y z)) _ _)).eq_lieDeriv
    have hlin_sub : ∀ x y z,
        lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (u (y, z) - v (y, z)) =
        lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (u (y, z)) -
        lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (v (y, z)) := fun x y z ↦ by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (v (y, z))]
      have h1 := (hasLieDeriv_add
        (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hgu y z))
          (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr)
        (hasLieDeriv_smul (-1)
          (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hgv y z))
            (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr))).eq_lieDeriv
      simpa only [neg_one_smul, ← sub_eq_add_neg] using h1
    have he2_add : extTwo ρ (u + v) = extTwo ρ u + extTwo ρ v := by
      ext ⟨a, b, c⟩
      change lieDeriv ρ _ _ (u (b, c) + v (b, c)) + lieDeriv ρ _ _ (u (c, a) + v (c, a)) +
        lieDeriv ρ _ _ (u (a, b) + v (a, b)) = _
      rw [hlin_add a b c, hlin_add b c a, hlin_add c a b]
      change _ = (lieDeriv ρ _ _ (u (b, c)) + lieDeriv ρ _ _ (u (c, a)) +
        lieDeriv ρ _ _ (u (a, b))) +
        (lieDeriv ρ _ _ (v (b, c)) + lieDeriv ρ _ _ (v (c, a)) + lieDeriv ρ _ _ (v (a, b)))
      abel
    have he2_sub : extTwo ρ (u - v) = extTwo ρ u - extTwo ρ v := by
      ext ⟨a, b, c⟩
      change lieDeriv ρ _ _ (u (b, c) - v (b, c)) + lieDeriv ρ _ _ (u (c, a) - v (c, a)) +
        lieDeriv ρ _ _ (u (a, b) - v (a, b)) = _
      rw [hlin_sub a b c, hlin_sub b c a, hlin_sub c a b]
      change _ = (lieDeriv ρ _ _ (u (b, c)) + lieDeriv ρ _ _ (u (c, a)) +
        lieDeriv ρ _ _ (u (a, b))) -
        (lieDeriv ρ _ _ (v (b, c)) + lieDeriv ρ _ _ (v (c, a)) + lieDeriv ρ _ _ (v (a, b)))
      abel
    have hc2_add : codiffTwo ρ (u + v) = codiffTwo ρ u + codiffTwo ρ v := by
      ext b
      change -∑ a, lieDeriv ρ _ _ (u (a, b) + v (a, b)) =
        (-∑ a, lieDeriv ρ _ _ (u (a, b))) + (-∑ a, lieDeriv ρ _ _ (v (a, b)))
      simp_rw [hlin_add, Finset.sum_add_distrib, neg_add]
    have hc2_sub : codiffTwo ρ (u - v) = codiffTwo ρ u - codiffTwo ρ v := by
      ext b
      change -∑ a, lieDeriv ρ _ _ (u (a, b) - v (a, b)) =
        (-∑ a, lieDeriv ρ _ _ (u (a, b))) - (-∑ a, lieDeriv ρ _ _ (v (a, b)))
      simp_rw [hlin_sub, Finset.sum_sub_distrib]
      abel
    have hlap_sym : inner ℝ (lapTwo ρ u) v = inner ℝ (lapTwo ρ v) u := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      change inner ℝ (casimirOp ρ (u (a, b))) (v (a, b)) =
        inner ℝ (casimirOp ρ (v (a, b))) (u (a, b))
      rw [casimir_inner μ hunit hsc (hgu a b) (hgv a b),
        casimir_inner μ hunit hsc (hgv a b) (hgu a b)]
      congr 1
      · refine Finset.sum_congr rfl fun p _ ↦ real_inner_comm _ _
      · refine Finset.sum_congr rfl fun r _ ↦ real_inner_comm _ _
    have hlap_add : inner ℝ (lapTwo ρ (u + v)) (u + v) - inner ℝ (lapTwo ρ (u - v)) (u - v) =
        4 * inner ℝ (lapTwo ρ u) v := by
      have h1 : lapTwo ρ (u + v) = lapTwo ρ u + lapTwo ρ v := by
        ext ⟨a, b⟩
        exact casimir_add μ hunit hsc (hgu a b) (hgv a b)
      have h2 : lapTwo ρ (u - v) = lapTwo ρ u - lapTwo ρ v := by
        ext ⟨a, b⟩
        exact casimir_sub μ hunit hsc (hgu a b) (hgv a b)
      rw [h1, h2, inner_add_left, inner_add_right, inner_add_right, inner_sub_left,
        inner_sub_right, inner_sub_right, hlap_sym]
      ring
    rw [he2_add, hc2_add, norm_add_sq_real, norm_add_sq_real] at hkp
    rw [he2_sub, hc2_sub, norm_sub_sq_real, norm_sub_sq_real] at hkm
    have hpol : (1 / 3 : ℝ) * inner ℝ (extTwo ρ u) (extTwo ρ v) +
        2 * inner ℝ (codiffTwo ρ u) (codiffTwo ρ v) = inner ℝ (lapTwo ρ u) v := by linarith
    have ha1 := inner_extOne_codiffTwo μ hunit hsc hg_c2 hv hgv
    have ha2 := inner_extTwo_codiffThree μ hunit hsc hcyc hga hgv
    dsimp only [D]
    rw [inner_sub_left, inner_add_left, ha1]
    linarith [hpol, ha2]
  have hmoll_zero : ∀ r : ℝ, 0 < r → inner ℝ D (mollTwo μ ρ r D) = 0 := fun r hr ↦
    hpair (mollTwo μ ρ r D) (moll_two_mem hN μ hsc hr hD_mem)
      (fun a b ↦ mem_garding_moll μ ρ hr (D (a, b)))
  have htend : Tendsto (fun r : ℝ ↦ inner ℝ D (mollTwo μ ρ r D)) (𝓝[>] 0) (𝓝 (inner ℝ D D)) := by
    have hvec : Tendsto (fun r : ℝ ↦ mollTwo μ ρ r D) (𝓝[>] 0) (𝓝 D) :=
      pilp_tendsto fun p ↦ mollOp_tendsto μ hsc (D p)
    exact tendsto_const_nhds.inner hvec
  have hzero_lim : Tendsto (fun r : ℝ ↦ inner ℝ D (mollTwo μ ρ r D)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with r hr using (hmoll_zero r hr).symm)
  have hDD : inner ℝ D D = 0 := tendsto_nhds_unique htend hzero_lim
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hDD)

/-! ### 3. Mollifier Hodge Inversion and `SL(N, ℝ)` / `SL(N, ℂ)` Specializations -/

private theorem cont_moll_two {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r) :
    Continuous (fun x : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W ↦
        mollTwo μ ρ r x) := by
  have hcont_b : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ bumpMat μ r g.1) :=
    (contDiff_bumpMat μ r).continuous.comp cont_sl_val
  have hsupp := compact_bumpMat μ hr
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
  have hsub : mollTwo μ ρ r y - mollTwo μ ρ r x = mollTwo μ ρ r (y - x) := by
    ext p
    change mollOp μ ρ r (y p) - mollOp μ ρ r (x p) = mollOp μ ρ r (y p - x p)
    conv_rhs =>
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (x p), mollOp_def,
        convOp_add μ hsc hcont_b hsupp, convOp_smul, ← mollOp_def, ← mollOp_def,
        neg_one_smul, ← sub_eq_add_neg]
  have hle : ‖mollTwo μ ρ r (y - x)‖ ≤ ‖y - x‖ := by
    have hsq : ‖mollTwo μ ρ r (y - x)‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun p _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (mollOp_norm_le μ hunit hr ((y - x) p)) 2
    nlinarith [norm_nonneg (mollTwo μ ρ r (y - x)), norm_nonneg (y - x)]
  rw [dist_eq_norm] at hy ⊢
  rw [hsub]
  exact hle.trans_lt hy

/-- **Mollifier Hodge inversion (`hodge_approx_prim`)**: for every `C^1` closed `2`-form
`ω ∈ formTwoSub ρ` (`extTwo ρ ω = 0`) in an invariant-free unitary Hilbert representation of
`SL(N, 𝕜)` (`3 ≤ N`, `14 ≤ cK`), there exist `η ∈ formOneSub ρ` and a sequence of Gårding
`1`-forms `ηs : ℕ → ...` with `ηs n → η` and `extOne ρ (ηs n) → ω`
(`\label{thm:gs-shi-invert}`). -/
theorem hodge_approx_prim {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {cK : ℝ} (hcK_ge : 14 ≤ cK)
    (hcK : ∀ A B : SkewLie 𝕜 N,
      ∑ a, inner ℝ (bracketKP A (symBasis 𝕜 N a)) (bracketKP B (symBasis 𝕜 N a)) =
        cK * inner ℝ A B)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hdω : IsDiffTwo ρ ω) (hclosed : extTwo ρ ω = 0) :
    ∃ (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
      (ηs : ℕ → PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W),
      η ∈ formOneSub ρ ∧
      (∀ n, ηs n ∈ formOneSub ρ ∧ IsGardingOne μ ρ (ηs n)) ∧
      Tendsto ηs atTop (𝓝 η) ∧
      Tendsto (fun n ↦ extOne ρ (ηs n)) atTop (𝓝 ω) := by
  let C : ℝ := (11 / 3 : ℝ) * (3600 * (2 * (3 * Real.log 4) ^ 2 + 1))
  have hC_pos : 0 < C := by positivity
  let H2 := PiLp 2 fun _ :
    Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W
  let M : Submodule ℝ H2 :=
    Submodule.span ℝ { y : H2 | ∃ u : H2, u ∈ formTwoSub ρ ∧ IsGardingTwo μ ρ u ∧ y = lapTwo ρ u }
  have hM_le : M ≤ formTwoSub ρ := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨u, hu, hgu, rfl⟩
    exact lap_two_mem μ hunit hsc hu hgu
  have hM_mem : ∀ y ∈ M, ∃ u : H2, u ∈ formTwoSub ρ ∧ IsGardingTwo μ ρ u ∧ y = lapTwo ρ u := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · exact fun _ h ↦ h
    · refine ⟨0, Submodule.zero_mem _, fun _ _ ↦ Submodule.zero_mem _, ?_⟩
      ext ⟨_, _⟩
      exact (casimir_zero ρ).symm
    · rintro _ _ _ _ ⟨u₁, hu₁, hgu₁, rfl⟩ ⟨u₂, hu₂, hgu₂, rfl⟩
      refine ⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂,
        fun a b ↦ Submodule.add_mem _ (hgu₁ a b) (hgu₂ a b), ?_⟩
      ext ⟨a, b⟩
      exact (casimir_add μ hunit hsc (hgu₁ a b) (hgu₂ a b)).symm
    · rintro c _ _ ⟨u, hu, hgu, rfl⟩
      refine ⟨c • u, Submodule.smul_mem _ c hu, fun a b ↦ Submodule.smul_mem _ c (hgu a b), ?_⟩
      ext ⟨a, b⟩
      exact (casimir_smul μ hunit hsc c (hgu a b)).symm
  have hmoll_adj : ∀ (r : ℝ), 0 < r → ∀ x y : H2,
      inner ℝ (mollTwo μ ρ r x) y = inner ℝ x (mollTwo μ ρ r y) := fun r hr x y ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ ↦ mollOp_adj hN μ hunit hsc hr (x p) (y p)
  have hmoll_norm : ∀ (r : ℝ), 0 < r → ∀ x : H2, ‖mollTwo μ ρ r x‖ ≤ ‖x‖ := fun r hr x ↦ by
    have hsq : ‖mollTwo μ ρ r x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun p _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (mollOp_norm_le μ hunit hr (x p)) 2
    nlinarith [norm_nonneg (mollTwo μ ρ r x), norm_nonneg x]
  have hmoll_tend : ∀ x : H2, Tendsto (fun r : ℝ ↦ mollTwo μ ρ r x) (𝓝[>] 0) (𝓝 x) := fun x ↦
    pilp_tendsto fun p ↦ mollOp_tendsto μ hsc (x p)
  have hω_clos : ω ∈ M.topologicalClosure := by
    have hcl_le : M.topologicalClosure ≤ formTwoSub ρ :=
      M.topologicalClosure_minimal hM_le (closed_form_two ρ)
    obtain ⟨p, hp_mem, ζ, hζ_orth, hω_eq⟩ :=
      M.topologicalClosure.exists_add_mem_mem_orthogonal ω
    have hζ_sub : ζ = ω - p := eq_sub_of_add_eq' hω_eq.symm
    have hζ_form : ζ ∈ formTwoSub ρ := hζ_sub ▸ Submodule.sub_mem _ hω (hcl_le hp_mem)
    have hζ_zero : ζ = 0 := by
      have hm0 : ∀ r : ℝ, 0 < r → mollTwo μ ρ r ζ = 0 := fun r hr ↦ by
        have htr_mem : mollTwo μ ρ r ζ ∈ formTwoSub ρ := moll_two_mem hN μ hsc hr hζ_form
        have htr_g : IsGardingTwo μ ρ (mollTwo μ ρ r ζ) := fun a b ↦
          mem_garding_moll μ ρ hr (ζ (a, b))
        have htr2_mem : mollTwo μ ρ r (mollTwo μ ρ r ζ) ∈ formTwoSub ρ :=
          moll_two_mem hN μ hsc hr htr_mem
        have htr2_g : IsGardingTwo μ ρ (mollTwo μ ρ r (mollTwo μ ρ r ζ)) := fun a b ↦
          mem_garding_moll μ ρ hr ((mollTwo μ ρ r ζ) (a, b))
        have hlap_M : lapTwo ρ (mollTwo μ ρ r (mollTwo μ ρ r ζ)) ∈ M.topologicalClosure :=
          M.le_topologicalClosure (Submodule.subset_span ⟨_, htr2_mem, htr2_g, rfl⟩)
        have h0 : inner ℝ (lapTwo ρ (mollTwo μ ρ r (mollTwo μ ρ r ζ))) ζ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hζ_orth _ hlap_M
        have hcomm : lapTwo ρ (mollTwo μ ρ r (mollTwo μ ρ r ζ)) =
            mollTwo μ ρ r (lapTwo ρ (mollTwo μ ρ r ζ)) := by
          ext ⟨a, b⟩
          exact casimir_comm_moll μ hunit hsc hr (htr_g a b)
        rw [hcomm, hmoll_adj r hr] at h0
        have hcoerc := hodge_coercive_two hN hcK_ge hcK μ hunit hsc hinv htr_mem htr_g
        rw [h0, mul_zero] at hcoerc
        exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (mollTwo μ ρ r ζ)])
          (norm_nonneg _))
      have h0lim : Tendsto (fun r : ℝ ↦ mollTwo μ ρ r ζ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with r hr using (hm0 r hr).symm)
      exact tendsto_nhds_unique (hmoll_tend ζ) h0lim
    rw [hω_eq, hζ_zero, add_zero]
    exact hp_mem
  have hex_seq : ∃ v : ℕ → H2, (∀ n, v n ∈ formTwoSub ρ ∧ IsGardingTwo μ ρ (v n)) ∧
      Tendsto (fun n ↦ lapTwo ρ (v n)) atTop (𝓝 ω) := by
    have hcl_mem : ω ∈ closure (M : Set H2) := hω_clos
    obtain ⟨ys, hys_mem, hys_tend⟩ := mem_closure_iff_seq_limit.mp hcl_mem
    choose vs hvs using fun n ↦ hM_mem (ys n) (hys_mem n)
    refine ⟨vs, fun n ↦ ⟨(hvs n).1, (hvs n).2.1⟩, ?_⟩
    have heq : (fun n ↦ lapTwo ρ (vs n)) = ys := funext fun n ↦ (hvs n).2.2.symm
    rwa [heq]
  obtain ⟨vs, hvs_mem, hvs_tend⟩ := hex_seq
  have hvs_cauchy : CauchySeq vs := by
    have hlap_cauchy : CauchySeq (fun n ↦ lapTwo ρ (vs n)) := hvs_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hlap_cauchy ⊢
    intro ε hε
    obtain ⟨N0, hN0⟩ := hlap_cauchy (ε / C) (div_pos hε hC_pos)
    refine ⟨N0, fun m hm n hn ↦ ?_⟩
    have hd_mem : vs m - vs n ∈ formTwoSub ρ := Submodule.sub_mem _ (hvs_mem m).1 (hvs_mem n).1
    have hd_g : IsGardingTwo μ ρ (vs m - vs n) :=
      fun a b ↦ Submodule.sub_mem _ ((hvs_mem m).2 a b) ((hvs_mem n).2 a b)
    have hlap_sub : lapTwo ρ (vs m - vs n) = lapTwo ρ (vs m) - lapTwo ρ (vs n) := by
      ext ⟨a, b⟩
      exact casimir_sub μ hunit hsc ((hvs_mem m).2 a b) ((hvs_mem n).2 a b)
    have hcoerc := hodge_coercive_two hN hcK_ge hcK μ hunit hsc hinv hd_mem hd_g
    rw [hlap_sub] at hcoerc
    have hcs := real_inner_le_norm (lapTwo ρ (vs m) - lapTwo ρ (vs n)) (vs m - vs n)
    have hlt := hN0 m hm n hn
    rw [dist_eq_norm] at hlt ⊢
    by_cases h0 : ‖vs m - vs n‖ = 0
    · linarith
    · have hpos : 0 < ‖vs m - vs n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hbound : ‖vs m - vs n‖ ^ 2 ≤
          C * (‖lapTwo ρ (vs m) - lapTwo ρ (vs n)‖ * ‖vs m - vs n‖) :=
        hcoerc.trans (mul_le_mul_of_nonneg_left hcs hC_pos.le)
      have hdiv : ‖vs m - vs n‖ ≤ C * ‖lapTwo ρ (vs m) - lapTwo ρ (vs n)‖ := by nlinarith
      have hlt' : C * ‖lapTwo ρ (vs m) - lapTwo ρ (vs n)‖ < ε := by
        rw [lt_div_iff₀ hC_pos] at hlt
        linarith
      exact hdiv.trans_lt hlt'
  obtain ⟨u, hu_tend⟩ := cauchySeq_tendsto_of_complete hvs_cauchy
  have hu_mem : u ∈ formTwoSub ρ :=
    (closed_form_two ρ).mem_of_tendsto hu_tend (.of_forall fun n ↦ (hvs_mem n).1)
  have hlu_eq : ∀ (r : ℝ), 0 < r → lapTwo ρ (mollTwo μ ρ r u) = mollTwo μ ρ r ω := fun r hr ↦ by
    have htu_g : IsGardingTwo μ ρ (mollTwo μ ρ r u) :=
      fun a b ↦ mem_garding_moll μ ρ hr (u (a, b))
    have htest : ∀ z : H2, IsGardingTwo μ ρ z →
        inner ℝ (lapTwo ρ (mollTwo μ ρ r u)) z = inner ℝ (mollTwo μ ρ r ω) z := fun z hgz ↦ by
      have hsym : ∀ w : H2, IsGardingTwo μ ρ w →
          inner ℝ (lapTwo ρ w) z = inner ℝ w (lapTwo ρ z) := fun w hgw ↦ by
        rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        change inner ℝ (casimirOp ρ (w (a, b))) (z (a, b)) =
          inner ℝ (w (a, b)) (casimirOp ρ (z (a, b)))
        rw [real_inner_comm (casimirOp ρ (z (a, b))) (w (a, b)),
          casimir_inner μ hunit hsc (hgw a b) (hgz a b),
          casimir_inner μ hunit hsc (hgz a b) (hgw a b)]
        congr 1
        · refine Finset.sum_congr rfl fun p _ ↦ real_inner_comm _ _
        · refine Finset.sum_congr rfl fun s _ ↦ real_inner_comm _ _
      have hcont_m := cont_moll_two μ hunit hsc hr
      have hlim1 : Tendsto (fun n ↦ inner ℝ (mollTwo μ ρ r (vs n)) (lapTwo ρ z)) atTop
          (𝓝 (inner ℝ (mollTwo μ ρ r u) (lapTwo ρ z))) :=
        ((hcont_m.tendsto u).comp hu_tend).inner tendsto_const_nhds
      have hlim2 : Tendsto (fun n ↦ inner ℝ (mollTwo μ ρ r (lapTwo ρ (vs n))) z) atTop
          (𝓝 (inner ℝ (mollTwo μ ρ r ω) z)) :=
        ((hcont_m.tendsto ω).comp hvs_tend).inner tendsto_const_nhds
      have hseq_eq : ∀ n, inner ℝ (mollTwo μ ρ r (vs n)) (lapTwo ρ z) =
          inner ℝ (mollTwo μ ρ r (lapTwo ρ (vs n))) z := fun n ↦ by
        rw [← hsym (mollTwo μ ρ r (vs n)) (fun a b ↦ mem_garding_moll μ ρ hr (vs n (a, b)))]
        congr 1
        ext ⟨a, b⟩
        exact casimir_comm_moll μ hunit hsc hr ((hvs_mem n).2 a b)
      simp_rw [hseq_eq] at hlim1
      rw [hsym (mollTwo μ ρ r u) htu_g]
      exact tendsto_nhds_unique hlim1 hlim2
    let D := lapTwo ρ (mollTwo μ ρ r u) - mollTwo μ ρ r ω
    have hD_moll : ∀ s : ℝ, 0 < s → inner ℝ D (mollTwo μ ρ s D) = 0 := fun s hs ↦ by
      dsimp only [D]
      rw [inner_sub_left, htest (mollTwo μ ρ s D) (fun a b ↦ mem_garding_moll μ ρ hs (D (a, b))),
        sub_self]
    have hDD : inner ℝ D D = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.inner (hmoll_tend D))
      (tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with s hs using (hD_moll s hs).symm))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hDD)
  let rn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hrn_pos : ∀ n, 0 < rn n := fun n ↦ div_pos one_pos (by positivity)
  have hrn_tend : Tendsto rn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall hrn_pos)
  let ηs : ℕ → PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W :=
    fun n ↦ codiffTwo ρ (mollTwo μ ρ (rn n) u)
  have hηs_mem : ∀ n, ηs n ∈ formOneSub ρ ∧ IsGardingOne μ ρ (ηs n) := fun n ↦
    ⟨codiff_two_mem μ hunit hsc (moll_two_mem hN μ hsc (hrn_pos n) hu_mem)
        (fun a b ↦ mem_garding_moll μ ρ (hrn_pos n) (u (a, b))),
      fun b ↦ Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ ↦
        garding_lieDeriv μ hunit hsc _ _ (mem_garding_moll μ ρ (hrn_pos n) (u (a, b))))⟩
  have hd_tend : Tendsto (fun n ↦ extOne ρ (ηs n)) atTop (𝓝 ω) := by
    have hmoll_ω : Tendsto (fun n ↦ mollTwo μ ρ (rn n) ω) atTop (𝓝 ω) :=
      (hmoll_tend ω).comp hrn_tend
    have he2_tend : Tendsto (fun n ↦ extTwo ρ (mollTwo μ ρ (rn n) ω)) atTop (𝓝 0) := by
      rw [← hclosed]
      refine pilp_tendsto fun ⟨a, b, c⟩ ↦ ?_
      change Tendsto (fun n ↦
          lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (mollOp μ ρ (rn n) (ω (b, c))) +
          lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (mollOp μ ρ (rn n) (ω (c, a))) +
          lieDeriv ρ (symBasis 𝕜 N c).val (symBasis 𝕜 N c).tr (mollOp μ ρ (rn n) (ω (a, b))))
        atTop (𝓝 (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c)) +
          lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (ω (c, a)) +
          lieDeriv ρ (symBasis 𝕜 N c).val (symBasis 𝕜 N c).tr (ω (a, b))))
      exact (((moll_deriv_tendsto μ hunit hsc (hdω b c) _ _).comp hrn_tend).add
        ((moll_deriv_tendsto μ hunit hsc (hdω c a) _ _).comp hrn_tend)).add
        ((moll_deriv_tendsto μ hunit hsc (hdω a b) _ _).comp hrn_tend)
    have hdiff_bound : ∀ n, ‖mollTwo μ ρ (rn n) ω - extOne ρ (ηs n)‖ ^ 2 ≤
        (1 / 3 : ℝ) * ‖extTwo ρ (mollTwo μ ρ (rn n) ω)‖ * Real.sqrt (3 * (‖ω‖ * ‖u‖)) :=
      fun n ↦ by
        let ur := mollTwo μ ρ (rn n) u
        have hur_mem : ur ∈ formTwoSub ρ := moll_two_mem hN μ hsc (hrn_pos n) hu_mem
        have hur_g : IsGardingTwo μ ρ ur := fun a b ↦ mem_garding_moll μ ρ (hrn_pos n) (u (a, b))
        have hsp := hodge_split_two hN μ hunit hsc hur_mem hur_g
        rw [hlu_eq (rn n) (hrn_pos n)] at hsp
        have hdiff_eq : mollTwo μ ρ (rn n) ω - extOne ρ (ηs n) = codiffThree ρ (extTwo ρ ur) := by
          dsimp only [ηs, ur]
          rw [← hsp]
          abel
        have hga : ∀ a b c, (extTwo ρ ur) (a, b, c) ∈ gardingSub μ ρ := fun a b c ↦
          Submodule.add_mem _ (Submodule.add_mem _ (garding_lieDeriv μ hunit hsc _ _ (hur_g b c))
            (garding_lieDeriv μ hunit hsc _ _ (hur_g c a)))
            (garding_lieDeriv μ hunit hsc _ _ (hur_g a b))
        have hcyc : ∀ a b c, (extTwo ρ ur) (b, c, a) = (extTwo ρ ur) (a, b, c) := fun a b c ↦ by
          change _ + _ + _ = _ + _ + _
          abel
        have hgs_e1 : IsGardingTwo μ ρ (extOne ρ (ηs n)) := fun a b ↦
          Submodule.sub_mem _ (garding_lieDeriv μ hunit hsc _ _ ((hηs_mem n).2 b))
            (garding_lieDeriv μ hunit hsc _ _ ((hηs_mem n).2 a))
        have horth : inner ℝ (codiffThree ρ (extTwo ρ ur)) (extOne ρ (ηs n)) = 0 := by
          have ha := inner_extTwo_codiffThree μ hunit hsc hcyc hga hgs_e1
          rw [ext_sq_zero μ hunit hsc (hηs_mem n).1 (hηs_mem n).2, inner_zero_right] at ha
          linarith
        have hsq_eq : ‖codiffThree ρ (extTwo ρ ur)‖ ^ 2 =
            (1 / 3 : ℝ) * inner ℝ (extTwo ρ ur) (extTwo ρ (mollTwo μ ρ (rn n) ω)) := by
          have h1 : ‖codiffThree ρ (extTwo ρ ur)‖ ^ 2 =
              inner ℝ (codiffThree ρ (extTwo ρ ur)) (mollTwo μ ρ (rn n) ω) := by
            rw [← real_inner_self_eq_norm_sq, ← hdiff_eq, inner_sub_right, hdiff_eq, horth,
              sub_zero]
          have ha := inner_extTwo_codiffThree μ hunit hsc hcyc hga
            (ω := mollTwo μ ρ (rn n) ω)
            (fun a b ↦ mem_garding_moll μ ρ (hrn_pos n) (ω (a, b)))
          linarith
        have he2_ur : ‖extTwo ρ ur‖ ≤ Real.sqrt (3 * (‖ω‖ * ‖u‖)) := by
          have hk2 := kuga_two μ hunit hsc hur_mem hur_g
          rw [hlu_eq (rn n) (hrn_pos n)] at hk2
          have hcs := real_inner_le_norm (mollTwo μ ρ (rn n) ω) ur
          have hn1 := hmoll_norm (rn n) (hrn_pos n) ω
          have hn2 := hmoll_norm (rn n) (hrn_pos n) u
          have hmul : ‖mollTwo μ ρ (rn n) ω‖ * ‖ur‖ ≤ ‖ω‖ * ‖u‖ :=
            mul_le_mul hn1 hn2 (norm_nonneg _) (norm_nonneg _)
          have hsq : ‖extTwo ρ ur‖ ^ 2 ≤ 3 * (‖ω‖ * ‖u‖) := by
            nlinarith [sq_nonneg ‖codiffTwo ρ ur‖]
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt hsq
        rw [hdiff_eq, hsq_eq]
        have hcs2 := real_inner_le_norm (extTwo ρ ur) (extTwo ρ (mollTwo μ ρ (rn n) ω))
        have hmul2 : ‖extTwo ρ ur‖ * ‖extTwo ρ (mollTwo μ ρ (rn n) ω)‖ ≤
            ‖extTwo ρ (mollTwo μ ρ (rn n) ω)‖ * Real.sqrt (3 * (‖ω‖ * ‖u‖)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left he2_ur (norm_nonneg _)
        linarith
    have hdiff_zero :
        Tendsto (fun n ↦ ‖mollTwo μ ρ (rn n) ω - extOne ρ (ηs n)‖) atTop (𝓝 0) := by
      have hsq_zero :
          Tendsto (fun n ↦ ‖mollTwo μ ρ (rn n) ω - extOne ρ (ηs n)‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ sq_nonneg _) hdiff_bound (by
          simpa using ((tendsto_const_nhds.mul he2_tend.norm).mul tendsto_const_nhds))
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have hsub_zero : Tendsto (fun n ↦ mollTwo μ ρ (rn n) ω - extOne ρ (ηs n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_zero
    have hfin := hmoll_ω.sub hsub_zero
    simpa only [sub_sub_cancel, sub_zero] using hfin
  have hηs_cauchy : CauchySeq ηs := by
    have hd_cauchy : CauchySeq (fun n ↦ extOne ρ (ηs n)) := hd_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hd_cauchy ⊢
    intro ε hε
    have hrad : 0 < Real.sqrt (C / 2) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨N0, hN0⟩ := hd_cauchy (ε / Real.sqrt (C / 2)) (div_pos hε hrad)
    refine ⟨N0, fun m hm n hn ↦ ?_⟩
    have hd_mem : ηs m - ηs n ∈ formOneSub ρ := Submodule.sub_mem _ (hηs_mem m).1 (hηs_mem n).1
    have hd_g : IsGardingOne μ ρ (ηs m - ηs n) :=
      fun a ↦ Submodule.sub_mem _ ((hηs_mem m).2 a) ((hηs_mem n).2 a)
    have hcoerc := hodge_coercive_one hN hcK_ge hcK μ hunit hsc hinv hd_mem hd_g
    have hk1 := kuga_one μ hunit hsc hd_mem hd_g
    have hsub_der : ∀ x y,
        lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (ηs m y - ηs n y) =
        lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (ηs m y) -
        lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (ηs n y) := fun x y ↦ by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (ηs n y)]
      have ha := (hasLieDeriv_add
        (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc ((hηs_mem m).2 y))
          (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr)
        (hasLieDeriv_smul (-1)
          (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc ((hηs_mem n).2 y))
            (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr))).eq_lieDeriv
      simpa only [neg_one_smul, ← sub_eq_add_neg] using ha
    have hcod_zero : codiffOne ρ (ηs m - ηs n) = 0 := by
      have hlin : codiffOne ρ (ηs m - ηs n) = codiffOne ρ (ηs m) - codiffOne ρ (ηs n) := by
        simp only [codiff_one_def, PiLp.sub_apply, hsub_der, Finset.sum_sub_distrib]
        abel
      rw [hlin, codiff_sq_zero μ hunit hsc (moll_two_mem hN μ hsc (hrn_pos m) hu_mem)
          (fun a b ↦ mem_garding_moll μ ρ (hrn_pos m) (u (a, b))),
        codiff_sq_zero μ hunit hsc (moll_two_mem hN μ hsc (hrn_pos n) hu_mem)
          (fun a b ↦ mem_garding_moll μ ρ (hrn_pos n) (u (a, b))), sub_self]
    have he1_sub : extOne ρ (ηs m - ηs n) = extOne ρ (ηs m) - extOne ρ (ηs n) := by
      ext ⟨a, b⟩
      change lieDeriv ρ _ _ (ηs m b - ηs n b) - lieDeriv ρ _ _ (ηs m a - ηs n a) =
        (lieDeriv ρ _ _ (ηs m b) - lieDeriv ρ _ _ (ηs m a)) -
        (lieDeriv ρ _ _ (ηs n b) - lieDeriv ρ _ _ (ηs n a))
      rw [hsub_der a b, hsub_der b a]
      abel
    rw [hcod_zero, norm_zero, zero_pow two_ne_zero, add_zero, he1_sub] at hk1
    rw [← hk1] at hcoerc
    have hlt := hN0 m hm n hn
    rw [dist_eq_norm] at hlt ⊢
    have hlt' : Real.sqrt (C / 2) * ‖extOne ρ (ηs m) - extOne ρ (ηs n)‖ < ε := by
      rw [lt_div_iff₀ hrad] at hlt
      linarith
    have hsq2 : ‖ηs m - ηs n‖ ^ 2 ≤
        (Real.sqrt (C / 2) * ‖extOne ρ (ηs m) - extOne ρ (ηs n)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      change ‖ηs m - ηs n‖ ^ 2 ≤ C * ((1 / 2 : ℝ) * ‖extOne ρ (ηs m) - extOne ρ (ηs n)‖ ^ 2)
        at hcoerc
      linarith
    exact ((sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq2).trans_lt hlt'
  obtain ⟨η, hη_tend⟩ := cauchySeq_tendsto_of_complete hηs_cauchy
  exact ⟨η, ηs, (closed_form_one ρ).mem_of_tendsto hη_tend (.of_forall fun n ↦ (hηs_mem n).1),
    hηs_mem, hη_tend, hd_tend⟩

section PrimSpec

variable {N : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Specialization of `hodge_approx_prim` to `SL(N, ℝ)` (`12 ≤ N`)
(`\label{thm:gs-shi-invert}`). -/
theorem hodge_prim_real (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℝ) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie ℝ N)) × Fin (Module.finrank ℝ (SymLie ℝ N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hdω : IsDiffTwo ρ ω) (hclosed : extTwo ρ ω = 0) :
    ∃ (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie ℝ N)) ↦ W)
      (ηs : ℕ → PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie ℝ N)) ↦ W),
      η ∈ formOneSub ρ ∧ (∀ n, ηs n ∈ formOneSub ρ ∧ IsGardingOne μ ρ (ηs n)) ∧
      Tendsto ηs atTop (𝓝 η) ∧ Tendsto (fun n ↦ extOne ρ (ηs n)) atTop (𝓝 ω) :=
  hodge_approx_prim (by omega) (cK := (N : ℝ) + 2) (by exact_mod_cast (show 14 ≤ N + 2 by omega))
    (casimir_sum_real (by omega)) μ hunit hsc hinv hω hdω hclosed

/-- Specialization of `hodge_approx_prim` to `SL(N, ℂ)` (`12 ≤ N`)
(`\label{thm:gs-shi-invert}`). -/
theorem hodge_prim_complex (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℂ) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie ℂ N)) × Fin (Module.finrank ℝ (SymLie ℂ N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hdω : IsDiffTwo ρ ω) (hclosed : extTwo ρ ω = 0) :
    ∃ (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie ℂ N)) ↦ W)
      (ηs : ℕ → PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie ℂ N)) ↦ W),
      η ∈ formOneSub ρ ∧ (∀ n, ηs n ∈ formOneSub ρ ∧ IsGardingOne μ ρ (ηs n)) ∧
      Tendsto ηs atTop (𝓝 η) ∧ Tendsto (fun n ↦ extOne ρ (ηs n)) atTop (𝓝 ω) :=
  hodge_approx_prim (by omega) (cK := 2 * (N : ℝ)) (by exact_mod_cast (show 14 ≤ 2 * N by omega))
    (casimir_sum_complex (by omega)) μ hunit hsc hinv hω hdω hclosed

end PrimSpec

/-- Ground realization exercising degree-1 and degree-2 form spaces at `N = 3`
(`\label{prop:gs-shi-ground}`). -/
theorem ground_hodge_invert (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ) :
    (0 : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie ℝ 3)) ↦ ℝ) ∈ formOneSub ρ ∧
    (0 : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie ℝ 3)) ×
      Fin (Module.finrank ℝ (SymLie ℝ 3)) ↦ ℝ) ∈ formTwoSub ρ :=
  ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.SmoothHodgeInvert
