/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong Operator Convergence, Isometry Conjugation, and Lattice/Kernel Decay

This module collects four reusable analytical tools frequently combined in operator convergence,
lattice approximation, and decay estimates for integral operators:

1. **Conjugation invariance of operator norms** under linear isometry equivalences
   $S_2^{-1} \circ T \circ S_1$ on seminormed vector spaces over a nontrivially normed field.
2. **Strong operator convergence from uniform boundedness and density**: if a family of bounded
   linear operators $(T_i)_{i}$ is eventually uniformly bounded in operator norm and converges
   pointwise to $S$ on a dense subset $D \subseteq E$, then $T_i x \to S x$ for every $x \in E$;
   moreover, $T_i(u_i) \to S x$ whenever $u_i \to x$, yielding convergence of bilinear and
   quadratic forms $\langle u_i, T_i v_i \rangle \to \langle x, S y \rangle$ on inner product
   spaces.
3. **One- and two-dimensional integer-lattice $p$-series summability and tail decay**: summability
   of $|n|^{-p}$ ($p > 1$) and $|n|^{-k}$ ($k \ge 2$) over $\mathbb{Z}$, summability of anisotropic
   quadratic-form powers $(a m^2 + b n^2)^{-p/2}$ ($a, b > 0$, $p > 2$) over $\mathbb{Z}^2$, and
   vanishing of horizontal lattice tails $\sum_{|m| \ge R} f(m, n) \to 0$ as $R \to \infty$ in any
   Banach space.
4. **Polynomial decay kernels on finite-dimensional real normed spaces with Haar measure**:
   integrability of $C_1 / (C_2 + \|x\|^p)$ for $C_2 > 0$ and $p > \dim_{\mathbb{R}} E$, vanishing
   of exterior-ball set integrals as $R \to \infty$, and translation-invariant extended-real
   domination bounds for functions bounded by shifted polynomial decay kernels.

Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` and `lp (fun _ : ℕ ↦ ℝ) 2`
verify both the positive quadratic-form convergence theorem and the sharpness of the uniform
operator-norm bound hypothesis.

## Main declarations

* `LinearIsometryEquiv.opNorm_conj_left_right`, `LinearIsometryEquiv.opNorm_conj`:
  operator-norm invariance under two-sided and same-space conjugation by linear isometry
  equivalences.
* `ContinuousLinearMap.tendsto_of_dense_of_eventually_norm_le`: strong operator convergence on the
  whole space from eventual uniform norm boundedness and pointwise convergence on a dense subset.
* `ContinuousLinearMap.tendsto_apply_of_tendsto_of_eventually_norm_le`: joint convergence
  `T i (u i) → S x` from eventual norm boundedness, strong convergence at `x`, and `u i → x`.
* `ContinuousLinearMap.tendsto_inner_apply_of_tendsto`,
  `ContinuousLinearMap.tendsto_quadForm_of_tendsto`: bilinear and quadratic-form convergence on
  inner product spaces over `RCLike` scalars.
* `Real.summable_abs_int_rpow_inv`, `Real.summable_int_pow_inv`,
  `Real.summable_int_prod_quad_rpow_inv`: 1D and 2D integer-lattice $p$-series summability.
* `tendsto_tsum_compl_Ioo_fst_zero`: vanishing horizontal-tail sums over `ℤ × ℤ` in a Banach space.
* `MeasureTheory.integrable_div_add_norm_rpow`,
  `MeasureTheory.tendsto_setIntegral_div_add_norm_rpow_atTop`,
  `MeasureTheory.lintegral_enorm_le_of_le_div_add_norm_rpow`: Haar integrability, exterior-ball
  tail decay, and translation-invariant `lintegral` bounds for polynomial decay kernels.
* `ContinuousLinearMap.strongConvergence_euclidean_fin2_witness`: concrete positive witness on
  `EuclideanSpace ℝ (Fin 2)` with explicit quadratic-form limit.
* `ContinuousLinearMap.not_tendsto_of_dense_without_norm_bound`: concrete negative/sharpness
  witness on `lp (fun _ : ℕ ↦ ℝ) 2` showing that dropping the uniform norm bound destroys
  strong convergence off the dense subset.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

/-! ### Conjugation invariance of operator norm by linear isometry equivalences -/

namespace LinearIsometryEquiv

section OpNormConj

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ E₂ F₁ F₂ : Type*}
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

/-- Two-sided conjugation of a bounded linear operator by linear isometry equivalences preserves
the operator norm: `‖S₂⁻¹ ∘ T ∘ S₁‖ = ‖T‖`. -/
theorem opNorm_conj_left_right (S₁ : E₁ ≃ₗᵢ[𝕜] E₂) (S₂ : F₁ ≃ₗᵢ[𝕜] F₂) (T : E₂ →L[𝕜] F₂) :
    ‖S₂.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp S₁.toContinuousLinearEquiv.toContinuousLinearMap)‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
    exact (T.le_opNorm (S₁ x)).trans_eq (by rw [S₁.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have h := (S₂.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp S₁.toContinuousLinearEquiv.toContinuousLinearMap)).le_opNorm (S₁.symm y)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.norm_map] at h
    exact h

/-- Conjugating an endomorphism by a linear isometry equivalence preserves its operator norm:
`‖S⁻¹ ∘ T ∘ S‖ = ‖T‖`. -/
theorem opNorm_conj (S : E₁ ≃ₗᵢ[𝕜] E₂) (T : E₂ →L[𝕜] E₂) :
    ‖S.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp S.toContinuousLinearEquiv.toContinuousLinearMap)‖ = ‖T‖ :=
  opNorm_conj_left_right S S T

end OpNormConj

end LinearIsometryEquiv

/-! ### Strong operator convergence from uniform boundedness and density -/

namespace ContinuousLinearMap

section StrongConvergence

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Strong operator convergence from a dense subset and uniform boundedness**: if a family of
bounded linear operators `T i : E →L[𝕜] F` is eventually bounded in operator norm by `C` along a
filter `l` and converges pointwise to `S` on a dense subset `D ⊆ E`, then `T i x → S x` for every
`x : E`. -/
theorem tendsto_of_dense_of_eventually_norm_le {ι : Type*} {l : Filter ι}
    {T : ι → E →L[𝕜] F} {S : E →L[𝕜] F} {D : Set E} (hD : Dense D)
    {C : ℝ} (hC : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (hconv : ∀ x ∈ D, Tendsto (fun i ↦ T i x) l (𝓝 (S x))) (x : E) :
    Tendsto (fun i ↦ T i x) l (𝓝 (S x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := max C 0 + ‖S‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨y, hxy, hyD⟩ := Metric.dense_iff.mp hD x (ε / (2 * M)) (by positivity)
  have hxy_norm : ‖x - y‖ < ε / (2 * M) := by
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hxy
  have hy_conv := (Metric.tendsto_nhds.mp (hconv y hyD)) (ε / 2) (by positivity)
  filter_upwards [hC, hy_conv] with i hiC hiy
  rw [dist_eq_norm] at hiy ⊢
  have hdecomp : T i x - S x = T i (x - y) + (T i y - S y) - S (x - y) := by
    simp only [map_sub]
    abel
  have hTi_S_le : ‖T i‖ + ‖S‖ ≤ M := by
    have : ‖T i‖ ≤ max C 0 := hiC.trans (le_max_left C 0)
    linarith [show M = max C 0 + ‖S‖ + 1 from rfl]
  calc ‖T i x - S x‖
      = ‖T i (x - y) + (T i y - S y) - S (x - y)‖ := by rw [hdecomp]
    _ ≤ ‖T i (x - y) + (T i y - S y)‖ + ‖S (x - y)‖ := norm_sub_le _ _
    _ ≤ (‖T i (x - y)‖ + ‖T i y - S y‖) + ‖S (x - y)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (‖T i‖ * ‖x - y‖ + ‖T i y - S y‖) + ‖S‖ * ‖x - y‖ := by
        gcongr
        · exact (T i).le_opNorm (x - y)
        · exact S.le_opNorm (x - y)
    _ = (‖T i‖ + ‖S‖) * ‖x - y‖ + ‖T i y - S y‖ := by ring
    _ ≤ M * ‖x - y‖ + ‖T i y - S y‖ := by gcongr
    _ < M * (ε / (2 * M)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hxy_norm hM_pos) hiy
    _ = ε := by field_simp; ring

/-- Joint strong convergence: if `T i` is eventually bounded in operator norm along `l`,
`T i x → S x`, and `u i → x`, then `T i (u i) → S x`. -/
theorem tendsto_apply_of_tendsto_of_eventually_norm_le {ι : Type*} {l : Filter ι}
    {T : ι → E →L[𝕜] F} {S : E →L[𝕜] F} {u : ι → E} {x : E} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖T i‖ ≤ C) (hT : Tendsto (fun i ↦ T i x) l (𝓝 (S x)))
    (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i ↦ T i (u i)) l (𝓝 (S x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  have hu' := (Metric.tendsto_nhds.mp hu) (ε / (2 * M)) (by positivity)
  have hT' := (Metric.tendsto_nhds.mp hT) (ε / 2) (by positivity)
  filter_upwards [hC, hu', hT'] with i hiC hiu hiT
  rw [dist_eq_norm] at hiu hiT ⊢
  have hdecomp : T i (u i) - S x = T i (u i - x) + (T i x - S x) := by
    simp only [map_sub]
    abel
  have hTi_le : ‖T i‖ ≤ M := by
    have : ‖T i‖ ≤ max C 0 := hiC.trans (le_max_left C 0)
    linarith [show M = max C 0 + 1 from rfl]
  calc ‖T i (u i) - S x‖
      = ‖T i (u i - x) + (T i x - S x)‖ := by rw [hdecomp]
    _ ≤ ‖T i (u i - x)‖ + ‖T i x - S x‖ := norm_add_le _ _
    _ ≤ ‖T i‖ * ‖u i - x‖ + ‖T i x - S x‖ := by gcongr; exact (T i).le_opNorm (u i - x)
    _ ≤ M * ‖u i - x‖ + ‖T i x - S x‖ := by gcongr
    _ < M * (ε / (2 * M)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hiu hM_pos) hiT
    _ = ε := by field_simp; ring

end StrongConvergence

section InnerProductStrongConvergence

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Bilinear-form convergence from strong operator convergence and uniform norm boundedness:
if `‖T i‖ ≤ C` eventually, `T i y → S y`, `u i → x`, and `v i → y`, then
`⟪u i, T i (v i)⟫_𝕜 → ⟪x, S y⟫_𝕜`. -/
theorem tendsto_inner_apply_of_tendsto {ι : Type*} {l : Filter ι}
    {T : ι → H →L[𝕜] H} {S : H →L[𝕜] H} {u v : ι → H} {x y : H} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖T i‖ ≤ C) (hT : Tendsto (fun i ↦ T i y) l (𝓝 (S y)))
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i ↦ ⟪u i, T i (v i)⟫_𝕜) l (𝓝 ⟪x, S y⟫_𝕜) :=
  hu.inner (tendsto_apply_of_tendsto_of_eventually_norm_le hC hT hv)

/-- Quadratic-form convergence from strong operator convergence and uniform norm boundedness:
if `‖T i‖ ≤ C` eventually, `T i x → S x`, and `u i → x`, then
`⟪u i, T i (u i)⟫_𝕜 → ⟪x, S x⟫_𝕜`. -/
theorem tendsto_quadForm_of_tendsto {ι : Type*} {l : Filter ι}
    {T : ι → H →L[𝕜] H} {S : H →L[𝕜] H} {u : ι → H} {x : H} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖T i‖ ≤ C) (hT : Tendsto (fun i ↦ T i x) l (𝓝 (S x)))
    (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i ↦ ⟪u i, T i (u i)⟫_𝕜) l (𝓝 ⟪x, S x⟫_𝕜) :=
  tendsto_inner_apply_of_tendsto hC hT hu hu

end InnerProductStrongConvergence

end ContinuousLinearMap

/-! ### 1D and 2D integer-lattice `p`-series summability and tail decay -/

namespace Real

/-- One-dimensional integer-lattice `p`-series summability: for `p > 1`, the function sending
`0 ↦ 0` and `n ≠ 0 ↦ (|n| ^ p)⁻¹` is summable over `ℤ`. -/
theorem summable_abs_int_rpow_inv {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else (|(n : ℝ)| ^ p)⁻¹) := by
  refine (Real.summable_abs_int_rpow hp).congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, abs_zero, ↓reduceIte]
    exact Real.zero_rpow (by linarith)
  · simp only [hn, ↓reduceIte]
    exact Real.rpow_neg (abs_nonneg (n : ℝ)) p

/-- One-dimensional integer-lattice natural-power `p`-series summability: for `k ≥ 2`, the
function sending `0 ↦ 0` and `n ≠ 0 ↦ (|n| ^ k)⁻¹` is summable over `ℤ`. -/
theorem summable_int_pow_inv {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else (|(n : ℝ)| ^ k)⁻¹) := by
  have hk' : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  refine (summable_abs_int_rpow_inv hk').congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, Real.rpow_natCast]

/-- Two-dimensional anisotropic integer-lattice `p`-series summability: for `a > 0`, `b > 0`,
and `p > 2`, the function sending `(0, 0) ↦ 0` and `(m, n) ≠ (0, 0) ↦
((a * m^2 + b * n^2) ^ (p / 2))⁻¹` is summable over `ℤ × ℤ`. -/
theorem summable_int_prod_quad_rpow_inv {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 2 < p) :
    Summable (fun z : ℤ × ℤ ↦
      if z = (0, 0) then (0 : ℝ)
      else ((a * (z.1 : ℝ) ^ 2 + b * (z.2 : ℝ) ^ 2) ^ (p / 2))⁻¹) := by
  have h1d : Summable (fun m : ℤ ↦ ((1 + (m : ℝ) ^ 2) ^ (p / 4))⁻¹) := by
    have hbase : Summable (fun m : ℤ ↦ if m = 0 then (1 : ℝ) else (|(m : ℝ)| ^ (p / 2))⁻¹) := by
      have h0 : Summable (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else (|(m : ℝ)| ^ (p / 2))⁻¹) :=
        summable_abs_int_rpow_inv (by linarith)
      refine h0.congr_cofinite ?_
      filter_upwards [Filter.eventually_cofinite_ne 0] with m hm
      simp [hm]
    refine hbase.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm
      simp [Real.one_rpow]
    · simp only [hm, ↓reduceIte]
      have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
      have hle : |(m : ℝ)| ^ 2 ≤ 1 + (m : ℝ) ^ 2 := by
        rw [sq_abs]
        linarith
      have hrpow : |(m : ℝ)| ^ (p / 2) ≤ (1 + (m : ℝ) ^ 2) ^ (p / 4) := by
        calc |(m : ℝ)| ^ (p / 2)
            = (|(m : ℝ)| ^ (2 : ℝ)) ^ (p / 4) := by
              rw [← Real.rpow_mul (abs_nonneg _)]
              congr 1; ring
          _ = (|(m : ℝ)| ^ 2) ^ (p / 4) := by rw [Real.rpow_two]
          _ ≤ (1 + (m : ℝ) ^ 2) ^ (p / 4) :=
              Real.rpow_le_rpow (sq_nonneg _) hle (by linarith)
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) hrpow
  set c : ℝ := min a b
  have hc : 0 < c := lt_min ha hb
  have hprod : Summable (fun z : ℤ × ℤ ↦
      ((c / 2) ^ (p / 2))⁻¹ *
        (((1 + (z.1 : ℝ) ^ 2) ^ (p / 4))⁻¹ * ((1 + (z.2 : ℝ) ^ 2) ^ (p / 4))⁻¹)) :=
    (h1d.mul_of_nonneg h1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  refine hprod.of_nonneg_of_le (fun z ↦ ?_) fun z ↦ ?_
  · split_ifs
    · exact le_rfl
    · positivity
  · by_cases hz : z = (0, 0)
    · simp only [hz, ↓reduceIte]
      positivity
    · simp only [hz, ↓reduceIte]
      have hsq_ge_one : (1 : ℝ) ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
        have hne : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
          by_contra h
          push Not at h
          exact hz (Prod.ext h.1 h.2)
        rcases hne with h1 | h2
        · have h1' : (1 : ℝ) ≤ |(z.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
          have : (1 : ℝ) ≤ (z.1 : ℝ) ^ 2 := by
            rw [← sq_abs]
            nlinarith
          nlinarith [sq_nonneg (z.2 : ℝ)]
        · have h2' : (1 : ℝ) ≤ |(z.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
          have : (1 : ℝ) ≤ (z.2 : ℝ) ^ 2 := by
            rw [← sq_abs]
            nlinarith
          nlinarith [sq_nonneg (z.1 : ℝ)]
      have hquad_ge : (c / 2) * (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤
          a * (z.1 : ℝ) ^ 2 + b * (z.2 : ℝ) ^ 2 := by
        have hca : c ≤ a := min_le_left a b
        have hcb : c ≤ b := min_le_right a b
        nlinarith [sq_nonneg (z.1 : ℝ), sq_nonneg (z.2 : ℝ)]
      have hprod_le : (1 + (z.1 : ℝ) ^ 2) * (1 + (z.2 : ℝ) ^ 2) ≤
          (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (z.1 : ℝ), sq_nonneg (z.2 : ℝ)]
      have hrpow_prod :
          (1 + (z.1 : ℝ) ^ 2) ^ (p / 4) * (1 + (z.2 : ℝ) ^ 2) ^ (p / 4) ≤
            (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (p / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        calc ((1 + (z.1 : ℝ) ^ 2) * (1 + (z.2 : ℝ) ^ 2)) ^ (p / 4)
            ≤ ((1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ 2) ^ (p / 4) :=
              Real.rpow_le_rpow (by positivity) hprod_le (by linarith)
          _ = ((1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (2 : ℝ)) ^ (p / 4) := by
              rw [Real.rpow_two]
          _ = (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (p / 2) := by
              rw [← Real.rpow_mul (by positivity)]
              congr 1; ring
      have hdenom_le :
          (c / 2) ^ (p / 2) *
            ((1 + (z.1 : ℝ) ^ 2) ^ (p / 4) * (1 + (z.2 : ℝ) ^ 2) ^ (p / 4)) ≤
            (a * (z.1 : ℝ) ^ 2 + b * (z.2 : ℝ) ^ 2) ^ (p / 2) := by
        calc (c / 2) ^ (p / 2) *
              ((1 + (z.1 : ℝ) ^ 2) ^ (p / 4) * (1 + (z.2 : ℝ) ^ 2) ^ (p / 4))
            ≤ (c / 2) ^ (p / 2) * (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (p / 2) := by
              gcongr
          _ = ((c / 2) * (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) ^ (p / 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ (a * (z.1 : ℝ) ^ 2 + b * (z.2 : ℝ) ^ 2) ^ (p / 2) :=
              Real.rpow_le_rpow (by positivity) hquad_ge (by linarith)
      have hpos : 0 < (c / 2) ^ (p / 2) *
          ((1 + (z.1 : ℝ) ^ 2) ^ (p / 4) * (1 + (z.2 : ℝ) ^ 2) ^ (p / 4)) := by positivity
      calc ((a * (z.1 : ℝ) ^ 2 + b * (z.2 : ℝ) ^ 2) ^ (p / 2))⁻¹
          ≤ ((c / 2) ^ (p / 2) *
              ((1 + (z.1 : ℝ) ^ 2) ^ (p / 4) * (1 + (z.2 : ℝ) ^ 2) ^ (p / 4)))⁻¹ :=
            inv_anti₀ hpos hdenom_le
        _ = ((c / 2) ^ (p / 2))⁻¹ *
              (((1 + (z.1 : ℝ) ^ 2) ^ (p / 4))⁻¹ * ((1 + (z.2 : ℝ) ^ 2) ^ (p / 4))⁻¹) := by
            rw [mul_inv, mul_inv]

end Real

/-- Vanishing horizontal lattice tails in a Banach space: if `f : ℤ × ℤ → F` is absolutely
summable, then the tail sum `∑' z : ℤ × ℤ, if R ≤ |(z.1 : ℝ)| then f z else 0` converges to `0`
as `R → +∞`. -/
theorem tendsto_tsum_compl_Ioo_fst_zero {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {f : ℤ × ℤ → F} (hf : Summable (fun z ↦ ‖f z‖)) :
    Tendsto (fun R : ℝ ↦ ∑' z : ℤ × ℤ, if R ≤ |(z.1 : ℝ)| then f z else 0) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun (R : ℝ) (z : ℤ × ℤ) ↦ if R ≤ |(z.1 : ℝ)| then f z else 0)
    (g := fun _ : ℤ × ℤ ↦ (0 : F)) (bound := fun z ↦ ‖f z‖) hf
    (fun z ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop |(z.1 : ℝ)|] with R hR
      simp [not_le.mpr hR])
    (Eventually.of_forall fun R z ↦ by
      split_ifs
      · exact le_rfl
      · simp)
  simpa only [tsum_zero] using h

/-! ### Polynomial decay kernels on finite-dimensional real normed spaces -/

namespace MeasureTheory

section PolyDecayKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Elementary comparison `(1 + t) ^ p ≤ 2 ^ p * (1 + t ^ p)` for `t ≥ 0` and `p ≥ 0`. -/
private lemma one_add_rpow_le_two_rpow_mul {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) :
    (1 + t) ^ p ≤ 2 ^ p * (1 + t ^ p) := by
  rcases le_total t 1 with ht1 | h1t
  · calc (1 + t) ^ p ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * 1 := (mul_one _).symm
      _ ≤ 2 ^ p * (1 + t ^ p) := by gcongr; linarith [Real.rpow_nonneg ht p]
  · calc (1 + t) ^ p ≤ (2 * t) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * t ^ p := Real.mul_rpow zero_le_two ht
      _ ≤ 2 ^ p * (1 + t ^ p) := by gcongr; linarith

/-- Integrability of the polynomial decay kernel `C₁ / (C₂ + ‖x‖ ^ p)` with respect to any
additive Haar measure on a finite-dimensional real normed space, whenever `C₂ > 0` and
`p > finrank ℝ E`. -/
theorem integrable_div_add_norm_rpow {C₁ C₂ p : ℝ} (hC₂ : 0 < C₂)
    (hp : (Module.finrank ℝ E : ℝ) < p) :
    Integrable (fun x : E ↦ C₁ / (C₂ + ‖x‖ ^ p)) μ := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  set c : ℝ := min C₂ 1
  have hc : 0 < c := lt_min hC₂ zero_lt_one
  have hcont : Continuous (fun x : E ↦ C₁ / (C₂ + ‖x‖ ^ p)) := by
    refine continuous_const.div ?_ fun x ↦ ?_
    · exact continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le)
    · positivity
  refine ((integrable_one_add_norm (μ := μ) hp).const_mul (|C₁| * 2 ^ p / c)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < C₂ + ‖x‖ ^ p),
    Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 + ‖x‖) ^ p ≤ 2 ^ p * (1 + ‖x‖ ^ p) :=
    one_add_rpow_le_two_rpow_mul (norm_nonneg x) hp0.le
  have h2 : c * (1 + ‖x‖ ^ p) ≤ C₂ + ‖x‖ ^ p := by
    have hc1 : c ≤ C₂ := min_le_left C₂ 1
    have hc2 : c ≤ 1 := min_le_right C₂ 1
    nlinarith [Real.rpow_nonneg (norm_nonneg x) p]
  calc |C₁| * (c * (1 + ‖x‖) ^ p)
      ≤ |C₁| * (c * (2 ^ p * (1 + ‖x‖ ^ p))) := by gcongr
    _ = |C₁| * 2 ^ p * (c * (1 + ‖x‖ ^ p)) := by ring
    _ ≤ |C₁| * 2 ^ p * (C₂ + ‖x‖ ^ p) := by gcongr

/-- Vanishing exterior-ball set integral of a polynomial decay kernel: for `C₂ > 0` and
`p > finrank ℝ E`, `∫ x in {x | R ≤ ‖x‖}, C₁ / (C₂ + ‖x‖ ^ p) ∂μ → 0` as `R → +∞`. -/
theorem tendsto_setIntegral_div_add_norm_rpow_atTop {C₁ C₂ p : ℝ} (hC₂ : 0 < C₂)
    (hp : (Module.finrank ℝ E : ℝ) < p) :
    Tendsto (fun R : ℝ ↦ ∫ x in {x : E | R ≤ ‖x‖}, C₁ / (C₂ + ‖x‖ ^ p) ∂μ) atTop (𝓝 0) := by
  have hint : Integrable (fun x : E ↦ |C₁| / (C₂ + ‖x‖ ^ p)) μ :=
    integrable_div_add_norm_rpow hC₂ hp
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hmeas_f : AEStronglyMeasurable (fun x : E ↦ C₁ / (C₂ + ‖x‖ ^ p)) μ :=
    (integrable_div_add_norm_rpow (μ := μ) (C₁ := C₁) hC₂ hp).aestronglyMeasurable
  have heq : (fun R : ℝ ↦ ∫ x in {x : E | R ≤ ‖x‖}, C₁ / (C₂ + ‖x‖ ^ p) ∂μ) =
      fun R : ℝ ↦ ∫ x, ({x : E | R ≤ ‖x‖}.indicator (fun x ↦ C₁ / (C₂ + ‖x‖ ^ p)) x) ∂μ := by
    ext R
    exact (integral_indicator (isClosed_le continuous_const continuous_norm).measurableSet).symm
  rw [heq]
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (l := atTop)
    (F := fun (R : ℝ) (x : E) ↦ {x : E | R ≤ ‖x‖}.indicator (fun y ↦ C₁ / (C₂ + ‖y‖ ^ p)) x)
    (f := fun _ : E ↦ (0 : ℝ))
    (bound := fun x : E ↦ |C₁| / (C₂ + ‖x‖ ^ p))
    (Eventually.of_forall fun R ↦
      hmeas_f.indicator (isClosed_le continuous_const continuous_norm).measurableSet)
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ {y : E | R ≤ ‖y‖}
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : 0 < C₂ + ‖x‖ ^ p)]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        positivity)
    hint
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop ‖x‖] with R hR
      have hx : x ∉ {y : E | R ≤ ‖y‖} := by
        simp only [Set.mem_ofPred_eq, not_le]
        exact hR
      simp [hx])
  simpa only [integral_zero] using hdom

/-- Translation-invariant extended-real integral bound for functions dominated by a shifted
polynomial decay kernel: if `‖g y‖ ≤ C₁ / (C₂ + ‖y - x₀‖ ^ p)` everywhere with `0 ≤ C₁`,
`0 < C₂`, and `finrank ℝ E < p`, then
`∫⁻ y, ‖g y‖ₑ ∂μ ≤ ENNReal.ofReal (∫ y, C₁ / (C₂ + ‖y‖ ^ p) ∂μ)`. -/
theorem lintegral_enorm_le_of_le_div_add_norm_rpow {F : Type*} [SeminormedAddCommGroup F]
    {g : E → F} {x₀ : E} {C₁ C₂ p : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hp : (Module.finrank ℝ E : ℝ) < p)
    (hg : ∀ y : E, ‖g y‖ ≤ C₁ / (C₂ + ‖y - x₀‖ ^ p)) :
    ∫⁻ y, ‖g y‖ₑ ∂μ ≤ ENNReal.ofReal (∫ y, C₁ / (C₂ + ‖y‖ ^ p) ∂μ) := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hint : Integrable (fun y : E ↦ C₁ / (C₂ + ‖y‖ ^ p)) μ :=
    integrable_div_add_norm_rpow hC₂ hp
  calc ∫⁻ y, ‖g y‖ₑ ∂μ
      ≤ ∫⁻ y, ENNReal.ofReal (C₁ / (C₂ + ‖y - x₀‖ ^ p)) ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hg y)
    _ = ∫⁻ y, ENNReal.ofReal (C₁ / (C₂ + ‖y‖ ^ p)) ∂μ :=
        lintegral_sub_right_eq_self (fun y : E ↦ ENNReal.ofReal (C₁ / (C₂ + ‖y‖ ^ p))) x₀
    _ = ENNReal.ofReal (∫ y, C₁ / (C₂ + ‖y‖ ^ p) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun y ↦ by positivity)).symm

end PolyDecayKernel

end MeasureTheory

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

namespace ContinuousLinearMap

section Witnesses

/-- Concrete positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the bounded
operator sequence `T n = (1 + (n + 1)⁻¹) • id` converges strongly to `id` with uniform norm
bound `‖T n‖ ≤ 2`, and on the convergent vector sequence `u n = (1 + (n + 1)⁻¹) • x` for
`x = (1, 2) ≠ 0`, the quadratic form `⟪u n, T n (u n)⟫_ℝ` converges to `⟪x, x⟫_ℝ = 5`. -/
theorem strongConvergence_euclidean_fin2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let T : ℕ → E →L[ℝ] E := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹) : ℝ) • ContinuousLinearMap.id ℝ E
    let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let x : E := WithLp.toLp 2 ![1, 2]
    let u : ℕ → E := fun n ↦ (1 + ((n : ℝ) + 1)⁻¹) • x
    x ≠ 0 ∧ (∀ n : ℕ, ‖T n‖ ≤ 2) ∧
      Tendsto (fun n ↦ T n x) atTop (𝓝 (S x)) ∧
      Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n ↦ ⟪u n, T n (u n)⟫_ℝ) atTop (𝓝 5) := by
  intro E T S x u
  have hx_ne : x ≠ 0 := by
    intro h
    have h0 : x 0 = 0 := by simp [h]
    simp [x] at h0
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hscal : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hnorm : ∀ n : ℕ, ‖T n‖ ≤ 2 := fun n ↦ by
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpos : 0 ≤ (1 : ℝ) + ((n : ℝ) + 1)⁻¹ := by positivity
    calc ‖T n‖ = ‖(1 : ℝ) + ((n : ℝ) + 1)⁻¹‖ * ‖ContinuousLinearMap.id ℝ E‖ := norm_smul _ _
      _ ≤ ((1 : ℝ) + ((n : ℝ) + 1)⁻¹) * 1 := by
        rw [Real.norm_of_nonneg hpos]
        gcongr
        exact norm_id_le
      _ ≤ 2 := by linarith
  have hTx : Tendsto (fun n ↦ T n x) atTop (𝓝 (S x)) := by
    have h := hscal.smul_const x
    simpa only [one_smul, T, S, smul_apply, id_apply] using h
  have hu : Tendsto u atTop (𝓝 x) := by
    simpa only [one_smul, u] using hscal.smul_const x
  have hinner : ⟪x, S x⟫_ℝ = 5 := by
    rw [show S x = x from rfl, PiLp.inner_apply]
    simp [Fin.sum_univ_two, x]
    norm_num
  have hquad : Tendsto (fun n ↦ ⟪u n, T n (u n)⟫_ℝ) atTop (𝓝 5) := by
    rw [← hinner]
    exact tendsto_quadForm_of_tendsto (Eventually.of_forall hnorm) hTx hu
  exact ⟨hx_ne, hnorm, hTx, hu, hquad⟩

/-- Negative/sharpness `[Nontrivial]` witness on `ℓ²(ℕ, ℝ)`: the uniform operator-norm bound in
`ContinuousLinearMap.tendsto_of_dense_of_eventually_norm_le` cannot be dropped. For the rank-one
operators `T n f = (n * f n) • e₀` on `lp (fun _ : ℕ ↦ ℝ) 2`, we have:
1. the subspace `D` of finitely supported sequences is dense;
2. `T n g → 0` for every `g ∈ D`;
3. `‖T n‖ = n` for all `n` (so `‖T n‖` is not eventually bounded); and
4. there exists `f ∈ ℓ²(ℕ, ℝ)` (namely `f k = (-1)^k / (k + 1)`) for which `T n f` fails to
   converge to any limit (and in particular fails to converge to `0`). -/
theorem not_tendsto_of_dense_without_norm_bound :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let T : ℕ → H →L[ℝ] H := fun n ↦
      ((n : ℝ) • lp.singleContinuousLinearMap (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 2) 0).comp
        (lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 2) n)
    let D : Set H := {g : H | (Function.support (g : ℕ → ℝ)).Finite}
    Dense D ∧
      (∀ g ∈ D, Tendsto (fun n ↦ T n g) atTop (𝓝 0)) ∧
      (∀ n : ℕ, ‖T n‖ = (n : ℝ)) ∧
      (∃ f : H, ∀ L : H, ¬ Tendsto (fun n ↦ T n f) atTop (𝓝 L)) := by
  intro H T D
  have hD : Dense D := by
    rw [Metric.dense_iff]
    intro g ε hε
    have hsum := lp.hasSum_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) g
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp hsum ε hε).exists
    refine ⟨∑ i ∈ s, lp.single 2 i (g i), by simpa [Metric.mem_ball] using hs, ?_⟩
    refine s.finite_toSet.subset fun k hk ↦ ?_
    simp only [Function.mem_support, ne_eq] at hk
    by_contra hks
    apply hk
    have hval : (∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (g i)) k =
        ∑ i ∈ s, (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (g i)) k :=
      map_sum (lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 2) k) _ s
    rw [hval]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≠ k := fun h ↦ hks (h ▸ hi)
    simp [lp.single_apply, hik.symm]
  have hconvD : ∀ g ∈ D, Tendsto (fun n ↦ T n g) atTop (𝓝 0) := fun g hg ↦ by
    refine tendsto_const_nhds.congr' ?_
    have hfin : (Function.support (g : ℕ → ℝ)).Finite := hg
    set N : ℕ := hfin.toFinset.sup id + 1
    filter_upwards [eventually_ge_atTop N] with n hn
    have hgn : g n = 0 := by
      by_contra hne
      have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hne
      have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
    ext k
    change (0 : ℝ) = ((n : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (g n)) k
    simp [hgn]
  have hnorm : ∀ n : ℕ, ‖T n‖ = (n : ℝ) := fun n ↦ by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg n) fun g ↦ ?_
      change ‖(n : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (g n)‖ ≤ (n : ℝ) * ‖g‖
      rw [norm_smul, Real.norm_natCast, lp.norm_single (by norm_num)]
      gcongr
      exact lp.norm_apply_le_norm (by norm_num) g n
    · let en : H := lp.single 2 n (1 : ℝ)
      have hen : ‖en‖ = 1 := by
        rw [show en = lp.single 2 n (1 : ℝ) from rfl, lp.norm_single (by norm_num), norm_one]
      have hle := (T n).le_opNorm en
      rw [hen, mul_one] at hle
      have hTen : ‖T n en‖ = (n : ℝ) := by
        change ‖(n : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (en n)‖ = (n : ℝ)
        have h1 : en n = 1 := by simp [en, lp.single_apply]
        rw [h1, norm_smul, Real.norm_natCast, lp.norm_single (by norm_num), norm_one, mul_one]
      rwa [hTen] at hle
  have hf_mem : Memℓp (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((k : ℝ) + 1)) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have hsum : Summable (fun k : ℕ ↦ ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine hsum.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), one_div,
      Real.rpow_two, inv_pow, Nat.cast_add, Nat.cast_one]
  let f : H := ⟨fun k : ℕ ↦ (-1 : ℝ) ^ k / ((k : ℝ) + 1), hf_mem⟩
  have hdiv : ∀ L : H, ¬ Tendsto (fun n ↦ T n f) atTop (𝓝 L) := by
    intro L hL
    have heval : Tendsto (fun n ↦ (T n f) 0) atTop (𝓝 (L 0)) :=
      ((lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 2) 0).continuous.tendsto L).comp hL
    have hval : ∀ n : ℕ, (T n f) 0 = (n : ℝ) * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) := fun n ↦ by
      change ((n : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (f n)) 0 = _
      simp [lp.single_apply, f]
    have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
          fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹ := by
        ext n
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [h1]
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    have heven_atTop : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have hodd_atTop : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have heven : Tendsto (fun k : ℕ ↦ (T (2 * k) f) 0) atTop (𝓝 1) := by
      refine (hratio.comp heven_atTop).congr fun k ↦ ?_
      change ((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 1) = (T (2 * k) f) 0
      rw [hval (2 * k)]
      have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
      rw [hpow]
      ring
    have hodd : Tendsto (fun k : ℕ ↦ (T (2 * k + 1) f) 0) atTop (𝓝 (-1)) := by
      refine (hratio.neg.comp hodd_atTop).congr fun k ↦ ?_
      change -(((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1)) = (T (2 * k + 1) f) 0
      rw [hval (2 * k + 1)]
      have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [hpow]
      ring
    have hL_even : Tendsto (fun k : ℕ ↦ (T (2 * k) f) 0) atTop (𝓝 (L 0)) :=
      heval.comp heven_atTop
    have hL_odd : Tendsto (fun k : ℕ ↦ (T (2 * k + 1) f) 0) atTop (𝓝 (L 0)) :=
      heval.comp hodd_atTop
    have h1 : L 0 = 1 := tendsto_nhds_unique hL_even heven
    have h2 : L 0 = -1 := tendsto_nhds_unique hL_odd hodd
    linarith
  exact ⟨hD, hconvD, hnorm, ⟨f, hdiv⟩⟩

end Witnesses

end ContinuousLinearMap
