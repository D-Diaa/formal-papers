module

public import PaperLib.Analysis.BanachLocalTheory.ProjectiveTensor
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Analysis.BanachLocalTheory.GaussianTail
import PaperLib.Geometry.IsotropicConvex.MeanNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lower Bounds for Three-Fold `PiLp` Projective Tensor Identification

This module establishes two complementary lower bounds on the operator norm of the canonical
continuous linear identification `PaperLib.piLpProjectiveTripleIdCLM p q r ι` from
`EuclideanSpace ℝ (ι × ι × ι)` into the nested projective tensor product
`(ℓ^p(ι) ⊗̂_π ℓ^q(ι)) ⊗̂_π ℓ^r(ι)` for `1 ≤ p ≤ q ≤ 2 ≤ r ≤ ∞`:

1. **Gaussian injective norm upper bound
   (`PiLp.integral_finiteMultilinearNorm_two_two_two_stdGaussian_le`)**:
   bounds the expected `(2, 2, 2)` multilinear norm of a standard Gaussian trilinear form
   `PaperLib.trilinearOfArray g.ofLp` on `EuclideanSpace ℝ (ι × ι × ι)` by `C * √|ι|` using a
   `(1/6)`-net on the unit sphere of `EuclideanSpace ℝ ι` and the Lipschitz sub-Gaussian maximum
   inequality.
2. **Gaussian duality lower bound
   (`PiLp.exists_rpow_half_add_inv_le_opNorm_piLpProjectiveTripleId`)**:
   combines the expected Gaussian injective norm upper bound with the lower bound
   `√(|ι|³ / 2) ≤ 𝔼 ‖g‖₂` and `PiLp` norm comparisons to witness a nonzero tensor yielding
   `c * |ι| ^ (1 / 2 + r⁻¹) ≤ ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖`.
3. **Hartley-matrix duality lower bound
   (`PiLp.exists_rpow_inv_q_le_opNorm_piLpProjectiveTripleId`)**:
   uses the real Hartley matrix `H_{i,j} = cos(2πij/n) + sin(2πij/n)`, discrete orthogonality,
   and real multilinear Riesz--Thorin interpolation between `(1, 1)` and `(2, 2)` to witness a
   rank-two-slice tensor yielding `c * |ι| ^ q⁻¹ ≤ ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖`.

## Main declarations

- `PiLp.integral_finiteMultilinearNorm_two_two_two_stdGaussian_le`: expected `(2, 2, 2)`
  multilinear norm upper bound `O(√|ι|)` for standard Gaussian trilinear forms.
- `PiLp.exists_rpow_half_add_inv_le_opNorm_piLpProjectiveTripleId`: lower bound
  `c * |ι| ^ (1 / 2 + r⁻¹) ≤ ‖piLpProjectiveTripleIdCLM p q r ι‖` for `1 ≤ p ≤ q ≤ 2 ≤ r ≤ ∞`.
- `PiLp.exists_rpow_inv_q_le_opNorm_piLpProjectiveTripleId`: lower bound
  `c * |ι| ^ q⁻¹ ≤ ‖piLpProjectiveTripleIdCLM p q r ι‖` for `1 ≤ p ≤ q ≤ 2 ≤ r ≤ ∞`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace PiLp

open PaperLib

/-! ### 1. Gaussian Injective Norm Expectation Bound -/

section GaussianExpectation

private noncomputable def tripleProdVec {ι : Type*}
    (u v w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι × ι × ι) :=
  WithLp.toLp 2 (fun p : ι × ι × ι ↦ u.ofLp p.1 * v.ofLp p.2.1 * w.ofLp p.2.2)

private lemma inner_tripleProdVec {ι : Type*} [Fintype ι]
    (g : EuclideanSpace ℝ (ι × ι × ι)) (u v w : EuclideanSpace ℝ ι) :
    ⟪tripleProdVec u v w, g⟫_ℝ = trilinearOfArray g.ofLp ![u.ofLp, v.ofLp, w.ofLp] := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [tripleProdVec, trilinearOfArray_apply, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma norm_tripleProdVec {ι : Type*} [Fintype ι] (u v w : EuclideanSpace ℝ ι) :
    ‖tripleProdVec u v w‖ = ‖u‖ * ‖v‖ * ‖w‖ := by
  have hsq : ‖tripleProdVec u v w‖ ^ 2 = (‖u‖ * ‖v‖ * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    dsimp only [tripleProdVec]
    calc ∑ i : ι, ∑ j : ι, ∑ k : ι, (u.ofLp i * v.ofLp j * w.ofLp k) ^ 2
        = ∑ i : ι, ∑ j : ι, ∑ k : ι, u.ofLp i ^ 2 * v.ofLp j ^ 2 * w.ofLp k ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ i : ι, u.ofLp i ^ 2) * (∑ j : ι, v.ofLp j ^ 2) * (∑ k : ι, w.ofLp k ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (‖u‖ * ‖v‖ * ‖w‖) ^ 2 := by
          rw [← EuclideanSpace.real_norm_sq_eq u, ← EuclideanSpace.real_norm_sq_eq v,
            ← EuclideanSpace.real_norm_sq_eq w]
          ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma finiteMultilinearNorm_two_two_two_le_norm {ι : Type*} [Fintype ι]
    (g : EuclideanSpace ℝ (ι × ι × ι)) :
    MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp) ≤ ‖g‖ := by
  have hp2 : ∀ m : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> norm_num
  refine (MultilinearMap.finiteMultilinearNorm_le_iff hp2 _).mpr fun x hx ↦ ?_
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (x 0)
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (x 1)
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (x 2)
  have hu : ‖u‖ ≤ 1 := hx 0
  have hv : ‖v‖ ≤ 1 := hx 1
  have hw : ‖w‖ ≤ 1 := hx 2
  have hx_eq : x = ![u.ofLp, v.ofLp, w.ofLp] := by
    ext m i
    fin_cases m <;> rfl
  rw [hx_eq, ← inner_tripleProdVec]
  calc ‖⟪tripleProdVec u v w, g⟫_ℝ‖
      ≤ ‖tripleProdVec u v w‖ * ‖g‖ := abs_real_inner_le_norm _ _
    _ = (‖u‖ * ‖v‖ * ‖w‖) * ‖g‖ := by rw [norm_tripleProdVec]
    _ ≤ (1 * 1 * 1) * ‖g‖ := by gcongr
    _ = ‖g‖ := by ring

private lemma trilinearOfArray_sub {ι : Type*} [Fintype ι]
    (g₁ g₂ : EuclideanSpace ℝ (ι × ι × ι)) (x : Fin 3 → (ι → ℝ)) :
    trilinearOfArray (g₁ - g₂).ofLp x =
      trilinearOfArray g₁.ofLp x - trilinearOfArray g₂.ofLp x := by
  simp only [trilinearOfArray_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma lipschitzWith_one_finiteMultilinearNorm_two_two_two {ι : Type*} [Fintype ι] :
    LipschitzWith 1 (fun g : EuclideanSpace ℝ (ι × ι × ι) ↦
      MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp)) := by
  have hp2 : ∀ m : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> norm_num
  have hsub : ∀ g₁ g₂ : EuclideanSpace ℝ (ι × ι × ι),
      MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₁.ofLp) -
        MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₂.ofLp) ≤
      ‖g₁ - g₂‖ := by
    intro g₁ g₂
    rw [sub_le_iff_le_add']
    refine (MultilinearMap.finiteMultilinearNorm_le_iff hp2 _).mpr fun x hx ↦ ?_
    have h1 : trilinearOfArray g₁.ofLp x =
        trilinearOfArray g₂.ofLp x + trilinearOfArray (g₁ - g₂).ofLp x := by
      rw [trilinearOfArray_sub]; ring
    have hprod : ∏ m : Fin 3, ‖(WithLp.toLp (![2, 2, 2] m) (x m) :
        PiLp (![2, 2, 2] m) (fun _ : ι ↦ ℝ))‖ ≤ 1 :=
      Finset.prod_le_one₀
        (fun m _ ↦ by
          fin_cases m
          · exact norm_nonneg (WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : ι ↦ ℝ))
          · exact norm_nonneg (WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : ι ↦ ℝ))
          · exact norm_nonneg (WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ)))
        (fun m _ ↦ hx m)
    have h2 : ‖trilinearOfArray g₂.ofLp x‖ ≤
        MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₂.ofLp) :=
      (MultilinearMap.norm_apply_le_finiteMultilinearNorm_mul_prod
        hp2 (trilinearOfArray g₂.ofLp) x).trans
        (mul_le_of_le_one_right (MultilinearMap.finiteMultilinearNorm_nonneg _ _) hprod)
    have h3 : ‖trilinearOfArray (g₁ - g₂).ofLp x‖ ≤ ‖g₁ - g₂‖ :=
      (MultilinearMap.norm_apply_le_finiteMultilinearNorm_mul_prod
        hp2 (trilinearOfArray (g₁ - g₂).ofLp) x).trans
        ((mul_le_of_le_one_right
          (MultilinearMap.finiteMultilinearNorm_nonneg _ _) hprod).trans
          (finiteMultilinearNorm_two_two_two_le_norm (g₁ - g₂)))
    calc ‖trilinearOfArray g₁.ofLp x‖
        = ‖trilinearOfArray g₂.ofLp x + trilinearOfArray (g₁ - g₂).ofLp x‖ := by rw [h1]
      _ ≤ ‖trilinearOfArray g₂.ofLp x‖ + ‖trilinearOfArray (g₁ - g₂).ofLp x‖ := norm_add_le _ _
      _ ≤ MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₂.ofLp) +
            ‖g₁ - g₂‖ := add_le_add h2 h3
  refine lipschitzWith_iff_dist_le_mul.mpr fun g₁ g₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  refine ⟨hsub g₁ g₂, ?_⟩
  simpa only [dist_eq_norm, norm_sub_rev] using hsub g₂ g₁

private lemma trilinear_expand {ι : Type*}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ (ι → ℝ)) ℝ)
    (x y z u v w : ι → ℝ) :
    T ![x, y, z] =
      T ![x - u, y, z] + T ![u, y - v, z] + T ![u, v, z - w] + T ![u, v, w] := by
  have h1 : T ![x, y, z] = T ![x - u, y, z] + T ![u, y, z] := by
    have h0 : ![x, y, z] = Function.update ![u, y, z] 0 ((x - u) + u) := by
      ext m i; fin_cases m <;> simp
    have h0a : Function.update ![u, y, z] 0 (x - u) = ![x - u, y, z] := by
      ext m i; fin_cases m <;> simp
    have h0b : Function.update ![u, y, z] 0 u = ![u, y, z] := by
      ext m i; fin_cases m <;> simp
    rw [h0, T.map_update_add, h0a, h0b]
  have h2 : T ![u, y, z] = T ![u, y - v, z] + T ![u, v, z] := by
    have h0 : ![u, y, z] = Function.update ![u, v, z] 1 ((y - v) + v) := by
      ext m i; fin_cases m <;> simp
    have h0a : Function.update ![u, v, z] 1 (y - v) = ![u, y - v, z] := by
      ext m i; fin_cases m <;> simp
    have h0b : Function.update ![u, v, z] 1 v = ![u, v, z] := by
      ext m i; fin_cases m <;> simp
    rw [h0, T.map_update_add, h0a, h0b]
  have h3 : T ![u, v, z] = T ![u, v, z - w] + T ![u, v, w] := by
    have h0 : ![u, v, z] = Function.update ![u, v, w] 2 ((z - w) + w) := by
      ext m i; fin_cases m <;> simp
    have h0a : Function.update ![u, v, w] 2 (z - w) = ![u, v, z - w] := by
      ext m i; fin_cases m <;> simp
    have h0b : Function.update ![u, v, w] 2 w = ![u, v, w] := by
      ext m i; fin_cases m <;> simp
    rw [h0, T.map_update_add, h0a, h0b]
  linarith

private lemma trilinear_smul {ι : Type*}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ (ι → ℝ)) ℝ)
    (a b c : ℝ) (x y z : ι → ℝ) :
    T ![a • x, b • y, c • z] = (a * b * c) * T ![x, y, z] := by
  have h1 : T ![a • x, b • y, c • z] = a * T ![x, b • y, c • z] := by
    have heq : ![a • x, b • y, c • z] = Function.update ![x, b • y, c • z] 0 (a • x) := by
      ext m i; fin_cases m <;> simp
    have h0 : Function.update ![x, b • y, c • z] 0 x = ![x, b • y, c • z] := by
      ext m i; fin_cases m <;> simp
    rw [heq, T.map_update_smul, RingHom.id_apply, smul_eq_mul, h0]
  have h2 : T ![x, b • y, c • z] = b * T ![x, y, c • z] := by
    have heq : ![x, b • y, c • z] = Function.update ![x, y, c • z] 1 (b • y) := by
      ext m i; fin_cases m <;> simp
    have h0 : Function.update ![x, y, c • z] 1 y = ![x, y, c • z] := by
      ext m i; fin_cases m <;> simp
    rw [heq, T.map_update_smul, RingHom.id_apply, smul_eq_mul, h0]
  have h3 : T ![x, y, c • z] = c * T ![x, y, z] := by
    have heq : ![x, y, c • z] = Function.update ![x, y, z] 2 (c • z) := by
      ext m i; fin_cases m <;> simp
    have h0 : Function.update ![x, y, z] 2 z = ![x, y, z] := by
      ext m i; fin_cases m <;> simp
    rw [heq, T.map_update_smul, RingHom.id_apply, smul_eq_mul, h0]
  rw [h1, h2, h3]
  ring

private lemma finiteMultilinearNorm_two_two_two_le_two_mul_net {ι : Type*} [Fintype ι]
    {N : Finset (EuclideanSpace ℝ ι)}
    (hNsph : (N : Set (EuclideanSpace ℝ ι)) ⊆ Metric.sphere 0 1)
    (hNcov : Metric.IsCover (⟨1 / 6, by norm_num⟩ : ℝ≥0)
      (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) N)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ (ι → ℝ)) ℝ)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ N, ∀ v ∈ N, ∀ w ∈ N, ‖T ![u.ofLp, v.ofLp, w.ofLp]‖ ≤ M) :
    MultilinearMap.finiteMultilinearNorm ![2, 2, 2] T ≤ 2 * M := by
  have hp2 : ∀ m : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> norm_num
  set K := MultilinearMap.finiteMultilinearNorm ![2, 2, 2] T
  have hK0 : 0 ≤ K := MultilinearMap.finiteMultilinearNorm_nonneg ![2, 2, 2] T
  have hK_half : K ≤ M + (1 / 2) * K := by
    refine (MultilinearMap.finiteMultilinearNorm_le_iff hp2 T).mpr fun x hx ↦ ?_
    by_cases hz : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0
    · have hT0 : T x = 0 := by
        rcases hz with h0 | h1 | h2
        · exact T.map_coord_zero 0 h0
        · exact T.map_coord_zero 1 h1
        · exact T.map_coord_zero 2 h2
      rw [hT0, norm_zero]
      linarith
    push Not at hz
    let a0 : EuclideanSpace ℝ ι := WithLp.toLp 2 (x 0)
    let a1 : EuclideanSpace ℝ ι := WithLp.toLp 2 (x 1)
    let a2 : EuclideanSpace ℝ ι := WithLp.toLp 2 (x 2)
    have ha0 : a0 ≠ 0 := fun h ↦
      hz.1 (funext fun i ↦ by simpa [a0] using congrArg (·.ofLp i) h)
    have ha1 : a1 ≠ 0 := fun h ↦
      hz.2.1 (funext fun i ↦ by simpa [a1] using congrArg (·.ofLp i) h)
    have ha2 : a2 ≠ 0 := fun h ↦
      hz.2.2 (funext fun i ↦ by simpa [a2] using congrArg (·.ofLp i) h)
    have ha0_norm : ‖a0‖ ≤ 1 := hx 0
    have ha1_norm : ‖a1‖ ≤ 1 := hx 1
    have ha2_norm : ‖a2‖ ≤ 1 := hx 2
    let x' : EuclideanSpace ℝ ι := ‖a0‖⁻¹ • a0
    let y' : EuclideanSpace ℝ ι := ‖a1‖⁻¹ • a1
    let z' : EuclideanSpace ℝ ι := ‖a2‖⁻¹ • a2
    have hx'_norm : ‖x'‖ = 1 := norm_smul_inv_norm ha0
    have hy'_norm : ‖y'‖ = 1 := norm_smul_inv_norm ha1
    have hz'_norm : ‖z'‖ = 1 := norm_smul_inv_norm ha2
    have hcov := Metric.isCover_iff_subset_iUnion_closedBall.mp hNcov
    have hmem_x' : x' ∈ ⋃ u ∈ N, Metric.closedBall u ((1 / 6 : ℝ)) :=
      hcov (mem_sphere_zero_iff_norm.mpr hx'_norm)
    have hmem_y' : y' ∈ ⋃ v ∈ N, Metric.closedBall v ((1 / 6 : ℝ)) :=
      hcov (mem_sphere_zero_iff_norm.mpr hy'_norm)
    have hmem_z' : z' ∈ ⋃ w ∈ N, Metric.closedBall w ((1 / 6 : ℝ)) :=
      hcov (mem_sphere_zero_iff_norm.mpr hz'_norm)
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm, exists_prop]
      at hmem_x' hmem_y' hmem_z'
    obtain ⟨u, huN, hxu⟩ := hmem_x'
    obtain ⟨v, hvN, hyv⟩ := hmem_y'
    obtain ⟨w, hwN, hzw⟩ := hmem_z'
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNsph huN)
    have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (hNsph hvN)
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (hNsph hwN)
    have hx_scale : x = ![‖a0‖ • x'.ofLp, ‖a1‖ • y'.ofLp, ‖a2‖ • z'.ofLp] := by
      ext m i
      fin_cases m
      · change x 0 i = ‖a0‖ * (‖a0‖⁻¹ * a0.ofLp i)
        rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha0), one_mul]
      · change x 1 i = ‖a1‖ * (‖a1‖⁻¹ * a1.ofLp i)
        rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha1), one_mul]
      · change x 2 i = ‖a2‖ * (‖a2‖⁻¹ * a2.ofLp i)
        rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha2), one_mul]
    have ha_prod : ‖a0‖ * ‖a1‖ * ‖a2‖ ≤ 1 := by
      calc ‖a0‖ * ‖a1‖ * ‖a2‖ ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    have hT_scale : ‖T x‖ ≤ ‖T ![x'.ofLp, y'.ofLp, z'.ofLp]‖ := by
      rw [hx_scale, trilinear_smul, norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) ha_prod
    have hmul_b : ∀ p₁ p₂ p₃ : EuclideanSpace ℝ ι,
        ‖T ![p₁.ofLp, p₂.ofLp, p₃.ofLp]‖ ≤ K * (‖p₁‖ * ‖p₂‖ * ‖p₃‖) := by
      intro p₁ p₂ p₃
      have h := MultilinearMap.norm_apply_le_finiteMultilinearNorm_mul_prod
        hp2 T ![p₁.ofLp, p₂.ofLp, p₃.ofLp]
      refine h.trans_eq ?_
      rw [Fin.prod_univ_three]
      rfl
    have ht1 : ‖T ![(x' - u).ofLp, y'.ofLp, z'.ofLp]‖ ≤ K * (1 / 6) := by
      refine (hmul_b (x' - u) y' z').trans ?_
      rw [hy'_norm, hz'_norm, mul_one, mul_one]
      exact mul_le_mul_of_nonneg_left hxu hK0
    have ht2 : ‖T ![u.ofLp, (y' - v).ofLp, z'.ofLp]‖ ≤ K * (1 / 6) := by
      refine (hmul_b u (y' - v) z').trans ?_
      rw [hu_norm, hz'_norm, one_mul, mul_one]
      exact mul_le_mul_of_nonneg_left hyv hK0
    have ht3 : ‖T ![u.ofLp, v.ofLp, (z' - w).ofLp]‖ ≤ K * (1 / 6) := by
      refine (hmul_b u v (z' - w)).trans ?_
      rw [hu_norm, hv_norm, one_mul, one_mul]
      exact mul_le_mul_of_nonneg_left hzw hK0
    have ht4 : ‖T ![u.ofLp, v.ofLp, w.ofLp]‖ ≤ M := hM u huN v hvN w hwN
    have hexp := congrArg norm
      (trilinear_expand T x'.ofLp y'.ofLp z'.ofLp u.ofLp v.ofLp w.ofLp)
    change ‖T ![x'.ofLp, y'.ofLp, z'.ofLp]‖ =
        ‖T ![(x' - u).ofLp, y'.ofLp, z'.ofLp] + T ![u.ofLp, (y' - v).ofLp, z'.ofLp] +
          T ![u.ofLp, v.ofLp, (z' - w).ofLp] + T ![u.ofLp, v.ofLp, w.ofLp]‖ at hexp
    have htri : ‖T ![x'.ofLp, y'.ofLp, z'.ofLp]‖ ≤
        ‖T ![(x' - u).ofLp, y'.ofLp, z'.ofLp]‖ +
        ‖T ![u.ofLp, (y' - v).ofLp, z'.ofLp]‖ +
        ‖T ![u.ofLp, v.ofLp, (z' - w).ofLp]‖ +
        ‖T ![u.ofLp, v.ofLp, w.ofLp]‖ := by
      rw [hexp]
      refine (norm_add_le _ _).trans ?_
      gcongr
      refine (norm_add_le _ _).trans ?_
      gcongr
      exact norm_add_le _ _
    exact hT_scale.trans (htri.trans (by linarith))
  have h2K : 2 * K ≤ 2 * M + K := by
    calc 2 * K ≤ 2 * (M + (1 / 2) * K) := mul_le_mul_of_nonneg_left hK_half (by norm_num)
      _ = 2 * M + K := by ring
  linarith

/-- Expected `(2, 2, 2)` multilinear operator norm of a standard Gaussian trilinear form on
`EuclideanSpace ℝ (ι × ι × ι)` is bounded by `C * Real.sqrt (Fintype.card ι)` for a universal
constant `C > 0`. -/
theorem integral_finiteMultilinearNorm_two_two_two_stdGaussian_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι],
      ∫ g : EuclideanSpace ℝ (ι × ι × ι),
        MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (PaperLib.trilinearOfArray g.ofLp)
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (ι × ι × ι)) ≤
        C * Real.sqrt (Fintype.card ι) := by
  refine ⟨8 * Real.pi * Real.sqrt (Real.log 13), ?_, ?_⟩
  · have hlog13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr hlog13)
  intro ι _ _ _
  let E := EuclideanSpace ℝ (ι × ι × ι)
  let η : ℝ≥0 := ⟨1 / 6, by norm_num⟩
  have hη : η ≠ 0 := by
    intro h
    have h1 : (η : ℝ) = 0 := congrArg NNReal.toReal h
    change (1 / 6 : ℝ) = 0 at h1
    norm_num at h1
  obtain ⟨N, hNsph, hNcov, hNcard⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ ι) hη
  have hN_ne : N.Nonempty := by
    have i₀ : ι := Classical.arbitrary ι
    have hsne : (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty :=
      ⟨EuclideanSpace.single i₀ (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
    exact Finset.coe_nonempty.mp (hNcov.nonempty hsne)
  let S' := (N ×ˢ (N ×ˢ N)) ×ˢ (Finset.univ : Finset Bool)
  have hS'_ne : S'.Nonempty :=
    (hN_ne.product (hN_ne.product hN_ne)).product Finset.univ_nonempty
  let f : ((EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) × Bool) →
      E → ℝ :=
    fun j g ↦ (if j.2 then (1 : ℝ) else -1) *
      trilinearOfArray g.ofLp ![j.1.1.ofLp, j.1.2.1.ofLp, j.1.2.2.ofLp]
  have hf_dual : ∀ j ∈ S', ∃ L : StrongDual ℝ E, ‖L‖ = 1 ∧ (⇑L : E → ℝ) = f j := by
    intro j hj
    have hj1 : j.1 ∈ N ×ˢ (N ×ˢ N) := (Finset.mem_product.mp hj).1
    have hu : j.1.1 ∈ N := (Finset.mem_product.mp hj1).1
    have hj2 : j.1.2 ∈ N ×ˢ N := (Finset.mem_product.mp hj1).2
    have hv : j.1.2.1 ∈ N := (Finset.mem_product.mp hj2).1
    have hw : j.1.2.2 ∈ N := (Finset.mem_product.mp hj2).2
    let sgn : ℝ := if j.2 then 1 else -1
    let v_j : E := sgn • tripleProdVec j.1.1 j.1.2.1 j.1.2.2
    have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hv_norm : ‖v_j‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul, norm_tripleProdVec,
        mem_sphere_zero_iff_norm.mp (hNsph hu),
        mem_sphere_zero_iff_norm.mp (hNsph hv),
        mem_sphere_zero_iff_norm.mp (hNsph hw),
        one_mul, one_mul]
    refine ⟨innerSL ℝ v_j, ?_, funext fun g ↦ ?_⟩
    · rw [innerSL_apply_norm, hv_norm]
    · dsimp only [f, v_j]
      rw [innerSL_apply_apply, real_inner_smul_left, inner_tripleProdVec]
  have hf_lip : ∀ j ∈ S', LipschitzWith 1 (f j) := by
    intro j hj
    obtain ⟨L, hLnorm, hLeq⟩ := hf_dual j hj
    have hLnn : ‖L‖₊ = 1 := by ext; exact hLnorm
    rw [← hLeq, ← hLnn]
    exact L.lipschitzWith
  have hf_mean : ∀ j ∈ S', ∫ y : E, f j y ∂stdGaussian E = 0 := by
    intro j hj
    obtain ⟨L, _, hLeq⟩ := hf_dual j hj
    rw [← hLeq]
    exact ProbabilityTheory.integral_strongDual_stdGaussian L
  have hmax := TauCeti.integral_max_pos_rpow_le_of_lipschitz (E := E) hS'_ne hf_lip
    (q := 1) le_rfl
  simp_rw [Real.rpow_one, div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.rpow_one] at hmax
  have hmax_int : Integrable (fun g : E ↦ max 0 (S'.sup' hS'_ne fun j ↦ f j g))
      (stdGaussian E) := by
    refine hmax.1.congr (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    congr 1
    refine Finset.sup'_congr hS'_ne rfl fun j hj ↦ ?_
    rw [hf_mean j hj, sub_zero]
  have hmax_bound : ∫ g : E, max 0 (S'.sup' hS'_ne fun j ↦ f j g) ∂stdGaussian E ≤
      2 * Real.pi * √(Real.log ((S'.card : ℝ) + 1)) := by
    have hcongr : ∫ g : E, max 0 (S'.sup' hS'_ne fun j ↦ f j g) ∂stdGaussian E =
        ∫ g : E, max 0 (S'.sup' hS'_ne fun j ↦ f j g - ∫ y : E, f j y ∂stdGaussian E)
          ∂stdGaussian E := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      dsimp only
      congr 1
      refine Finset.sup'_congr hS'_ne rfl fun j hj ↦ ?_
      rw [hf_mean j hj, sub_zero]
    rw [hcongr]
    exact hmax.2.trans_eq (by simp only [NNReal.coe_one]; ring)
  have hpt : ∀ g : E,
      MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp) ≤
        2 * max 0 (S'.sup' hS'_ne fun j ↦ f j g) := by
    intro g
    refine finiteMultilinearNorm_two_two_two_le_two_mul_net hNsph hNcov
      (trilinearOfArray g.ofLp) (le_max_left _ _) fun u hu v hv w hw ↦ ?_
    have hpos_mem : ((u, (v, w)), true) ∈ S' :=
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hw⟩⟩,
        Finset.mem_univ true⟩
    have hneg_mem : ((u, (v, w)), false) ∈ S' :=
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hw⟩⟩,
        Finset.mem_univ false⟩
    have hle_pos := Finset.le_sup' (fun j ↦ f j g) hpos_mem
    have hle_neg := Finset.le_sup' (fun j ↦ f j g) hneg_mem
    simp only [f, ↓reduceIte, one_mul, Bool.false_eq_true, neg_one_mul] at hle_pos hle_neg
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (neg_le_neg (hle_neg.trans (le_max_right _ _))) (by simp),
      hle_pos.trans (le_max_right _ _)⟩
  have hnorm_int : Integrable (fun g : E ↦
      MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp))
      (stdGaussian E) :=
    lipschitzWith_one_finiteMultilinearNorm_two_two_two.integrable_stdGaussian
  have hint_le : ∫ g : E,
      MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp) ∂stdGaussian E ≤
      2 * (2 * Real.pi * √(Real.log ((S'.card : ℝ) + 1))) := by
    calc ∫ g : E,
          MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp)
            ∂stdGaussian E
        ≤ ∫ g : E, 2 * max 0 (S'.sup' hS'_ne fun j ↦ f j g) ∂stdGaussian E :=
          integral_mono hnorm_int (hmax_int.const_mul 2) hpt
      _ = 2 * ∫ g : E, max 0 (S'.sup' hS'_ne fun j ↦ f j g) ∂stdGaussian E :=
          integral_const_mul _ _
      _ ≤ 2 * (2 * Real.pi * √(Real.log ((S'.card : ℝ) + 1))) := by gcongr
  have hn_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hbase : (1 + 2 / (η : ℝ)) = 13 := by
    change (1 + 2 / (1 / 6 : ℝ)) = 13
    norm_num
  rw [finrank_euclideanSpace, hbase] at hNcard
  have hS'_card : (S'.card : ℝ) + 1 ≤ (13 : ℝ) ^ (4 * Fintype.card ι) := by
    have hNnn : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
    have hcard_eq : (S'.card : ℝ) = 2 * (N.card : ℝ) ^ 3 := by
      simp only [S', Finset.card_product, Finset.card_univ, Fintype.card_bool]
      push_cast
      ring
    have hpow3 : (N.card : ℝ) ^ 3 ≤ ((13 : ℝ) ^ Fintype.card ι) ^ 3 :=
      pow_le_pow_left₀ hNnn hNcard 3
    have h13_ge3 : (3 : ℝ) ≤ (13 : ℝ) ^ Fintype.card ι := by
      calc (3 : ℝ) ≤ (13 : ℝ) ^ 1 := by norm_num
        _ ≤ (13 : ℝ) ^ Fintype.card ι := by gcongr; norm_num
    have hpow_ge1 : (1 : ℝ) ≤ (13 : ℝ) ^ (3 * Fintype.card ι) := by
      have : (1 : ℝ) ^ (3 * Fintype.card ι) ≤ (13 : ℝ) ^ (3 * Fintype.card ι) := by
        gcongr; norm_num
      simpa using this
    calc (S'.card : ℝ) + 1
        = 2 * (N.card : ℝ) ^ 3 + 1 := by rw [hcard_eq]
      _ ≤ 2 * ((13 : ℝ) ^ Fintype.card ι) ^ 3 + 1 := by linarith
      _ = 2 * (13 : ℝ) ^ (3 * Fintype.card ι) + 1 := by
          rw [← pow_mul]; ring_nf
      _ ≤ 3 * (13 : ℝ) ^ (3 * Fintype.card ι) := by linarith
      _ ≤ (13 : ℝ) ^ Fintype.card ι * (13 : ℝ) ^ (3 * Fintype.card ι) :=
          mul_le_mul_of_nonneg_right h13_ge3 (by positivity)
      _ = (13 : ℝ) ^ (4 * Fintype.card ι) := by
          rw [← pow_add]; ring_nf
  have hlog_le : Real.log ((S'.card : ℝ) + 1) ≤ (4 * (Fintype.card ι : ℝ)) * Real.log 13 := by
    have h1 := Real.log_le_log (by positivity) hS'_card
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hsqrt_le : √(Real.log ((S'.card : ℝ) + 1)) ≤
      2 * √(Real.log 13) * Real.sqrt (Fintype.card ι) := by
    have hlog13 : 0 ≤ Real.log 13 := Real.log_nonneg (by norm_num)
    calc √(Real.log ((S'.card : ℝ) + 1))
        ≤ √((4 * (Fintype.card ι : ℝ)) * Real.log 13) := Real.sqrt_le_sqrt hlog_le
      _ = √((2 : ℝ) ^ 2 * (Real.log 13 * (Fintype.card ι : ℝ))) := by congr 1; ring
      _ = 2 * √(Real.log 13 * (Fintype.card ι : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      _ = 2 * √(Real.log 13) * Real.sqrt (Fintype.card ι) := by
          rw [Real.sqrt_mul hlog13, mul_assoc]
  refine hint_le.trans ?_
  calc 2 * (2 * Real.pi * √(Real.log ((S'.card : ℝ) + 1)))
      ≤ 2 * (2 * Real.pi * (2 * √(Real.log 13) * Real.sqrt (Fintype.card ι))) := by gcongr
    _ = 8 * Real.pi * Real.sqrt (Real.log 13) * Real.sqrt (Fintype.card ι) := by ring

end GaussianExpectation

/-! ### 2. Gaussian Duality Lower Bound -/

section GaussianLower

private lemma finiteMultilinearNorm_trilinearOfArray_pos {ι : Type*} [Fintype ι]
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {a : ι × ι × ι → ℝ} (ha : a ≠ 0) :
    0 < MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) := by
  classical
  obtain ⟨⟨i₀, j₀, k₀⟩, hijk⟩ := Function.ne_iff.mp ha
  have hpqr : ∀ m : Fin 3, 1 ≤ (![p, q, r] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> dsimp <;> exact Fact.out
  let x : Fin 3 → (ι → ℝ) :=
    ![Pi.single i₀ (1 : ℝ), Pi.single j₀ (1 : ℝ), Pi.single k₀ (1 : ℝ)]
  have hx_norm : ∀ m : Fin 3,
      ‖(WithLp.toLp (![p, q, r] m) (x m) : PiLp (![p, q, r] m) (fun _ : ι ↦ ℝ))‖ ≤ 1 := by
    intro m; fin_cases m
    · exact (PiLp.norm_toLp_single (Fact.out : 1 ≤ p) i₀).le
    · exact (PiLp.norm_toLp_single (Fact.out : 1 ≤ q) j₀).le
    · exact (PiLp.norm_toLp_single (Fact.out : 1 ≤ r) k₀).le
  have hval : ‖trilinearOfArray a x‖ = |a (i₀, j₀, k₀)| := by
    have heq : trilinearOfArray a x = a (i₀, j₀, k₀) := by
      simp only [trilinearOfArray_apply, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single k₀]
          · simp
          · intro k' _ hk'; simp [hk']
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        · intro j' _ hj'; simp [hj']
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      · intro i' _ hi'; simp [hi']
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [heq, Real.norm_eq_abs]
  have hpos : 0 < ‖trilinearOfArray a x‖ := hval ▸ abs_pos.mpr hijk
  by_contra hle0
  push Not at hle0
  have h0 :=
    (MultilinearMap.finiteMultilinearNorm_le_iff hpqr (trilinearOfArray a)).mp hle0 x hx_norm
  linarith

private lemma finiteMultilinearNorm_le_rpow_mul_two_two_two {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hq2 : q ≤ 2) (h2r : 2 ≤ r)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ (ι → ℝ)) ℝ) :
    MultilinearMap.finiteMultilinearNorm ![p, q, r] T ≤
      (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) *
        MultilinearMap.finiteMultilinearNorm ![2, 2, 2] T := by
  have hpqr : ∀ m : Fin 3, 1 ≤ (![p, q, r] : Fin 3 → ℝ≥0∞) m := by
    intro m
    fin_cases m
    · exact hp
    · exact hp.trans hpq
    · exact (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans h2r
  have hp2 : ∀ m : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> norm_num
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine (MultilinearMap.finiteMultilinearNorm_le_iff hpqr T).mpr fun x hx ↦ ?_
  have hx0_p : ‖(WithLp.toLp p (x 0) : PiLp p (fun _ : ι ↦ ℝ))‖ ≤ 1 := hx 0
  have hx1_q : ‖(WithLp.toLp q (x 1) : PiLp q (fun _ : ι ↦ ℝ))‖ ≤ 1 := hx 1
  have hx2_r : ‖(WithLp.toLp r (x 2) : PiLp r (fun _ : ι ↦ ℝ))‖ ≤ 1 := hx 2
  have hx0 : ‖(WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : ι ↦ ℝ))‖ ≤ 1 :=
    (PiLp.norm_toLp_le_of_le hp (hpq.trans hq2) (x 0)).trans hx0_p
  have hx1 : ‖(WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : ι ↦ ℝ))‖ ≤ 1 :=
    (PiLp.norm_toLp_le_of_le (hp.trans hpq) hq2 (x 1)).trans hx1_q
  have hx2 : ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖ ≤
      (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) := by
    have hmon := PiLp.card_rpow_mul_norm_toLp_le_of_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) h2r (x 2)
    have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by rw [ENNReal.toReal_inv]; norm_num
    rw [h2inv] at hmon
    have hr_bound : (Fintype.card ι : ℝ) ^ (-(r⁻¹).toReal) *
        ‖(WithLp.toLp r (x 2) : PiLp r (fun _ : ι ↦ ℝ))‖ ≤
        (Fintype.card ι : ℝ) ^ (-(r⁻¹).toReal) :=
      mul_le_of_le_one_right (Real.rpow_nonneg hN_pos.le _) hx2_r
    calc ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖
        = (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) *
            ((Fintype.card ι : ℝ) ^ (-(1 / 2 : ℝ)) *
              ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖) := by
          rw [← mul_assoc, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ (-(r⁻¹).toReal) :=
          mul_le_mul_of_nonneg_left (hmon.trans hr_bound) (Real.rpow_nonneg hN_pos.le _)
      _ = (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) := by
          rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
  have hmul := MultilinearMap.norm_apply_le_finiteMultilinearNorm_mul_prod hp2 T x
  rw [Fin.prod_univ_three] at hmul
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hmul
  have hprod : ‖(WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
      ‖(WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
      ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖ ≤
      (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) := by
    calc ‖(WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
          ‖(WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
          ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖
        ≤ 1 * 1 * (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) := by gcongr
      _ = (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) := by ring
  calc ‖T x‖
      ≤ MultilinearMap.finiteMultilinearNorm ![2, 2, 2] T *
          (‖(WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
            ‖(WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : ι ↦ ℝ))‖ *
            ‖(WithLp.toLp 2 (x 2) : PiLp 2 (fun _ : ι ↦ ℝ))‖) := hmul
    _ ≤ MultilinearMap.finiteMultilinearNorm ![2, 2, 2] T *
          (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) :=
        mul_le_mul_of_nonneg_left hprod (MultilinearMap.finiteMultilinearNorm_nonneg _ _)
    _ = (Fintype.card ι : ℝ) ^ (1 / 2 - (r⁻¹).toReal) *
          MultilinearMap.finiteMultilinearNorm ![2, 2, 2] T := mul_comm _ _

/-- **Gaussian duality lower bound**: there exists a universal constant `c > 0` such that for all
exponents `1 ≤ p ≤ q ≤ 2 ≤ r ≤ ∞` and every nonempty finite index type `ι`,
`c * (Fintype.card ι : ℝ) ^ (1 / 2 + (r⁻¹).toReal) ≤`
`‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖`.
-/
theorem exists_rpow_half_add_inv_le_opNorm_piLpProjectiveTripleId :
    ∃ c : ℝ, 0 < c ∧ ∀ (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)],
      1 ≤ p → p ≤ q → q ≤ 2 → 2 ≤ r →
      ∀ (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι],
        c * (Fintype.card ι : ℝ) ^ (1 / 2 + (r⁻¹).toReal) ≤
          ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ := by
  obtain ⟨C₀, hC₀_pos, hgauss⟩ := integral_finiteMultilinearNorm_two_two_two_stdGaussian_le
  refine ⟨1 / (2 * Real.sqrt 2 * C₀), by positivity, ?_⟩
  intro p q r _ _ _ hp hpq hq2 h2r ι _ _ _
  let E := EuclideanSpace ℝ (ι × ι × ι)
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hE_nontriv : Nontrivial E := by
    refine (Module.finrank_pos_iff (R := ℝ)).mp ?_
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have hnorm_exp : Real.sqrt (n ^ 3 / 2) ≤ ∫ g : E, ‖g‖ ∂stdGaussian E := by
    have hlow := ConvexBody.sqrt_finrank_div_two_le_integral_norm_stdGaussian (E := E)
    have hfr : (Module.finrank ℝ E : ℝ) = n ^ 3 := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
      push_cast
      ring
    rwa [hfr] at hlow
  let lam : ℝ := n / (2 * Real.sqrt 2 * C₀)
  have hlam_pos : 0 < lam := by positivity
  have hsqrt_id : Real.sqrt (n ^ 3 / 2) = n * Real.sqrt n / Real.sqrt 2 := by
    rw [show n ^ 3 / 2 = n ^ 2 * (n / 2) by ring, Real.sqrt_mul (sq_nonneg n),
      Real.sqrt_sq hn_pos.le, Real.sqrt_div hn_pos.le, mul_div_assoc]
  have hlam_prod : lam * (C₀ * Real.sqrt n) = Real.sqrt (n ^ 3 / 2) / 2 := by
    rw [hsqrt_id]
    dsimp only [lam]
    field_simp [hC₀_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hint_norm : Integrable (fun g : E ↦ ‖g‖) (stdGaussian E) :=
    lipschitzWith_one_norm.integrable_stdGaussian
  have hint_mult : Integrable (fun g : E ↦
      MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp))
      (stdGaussian E) :=
    lipschitzWith_one_finiteMultilinearNorm_two_two_two.integrable_stdGaussian
  have hdiff_pos : 0 < ∫ g : E, (‖g‖ -
      lam * MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp))
      ∂stdGaussian E := by
    rw [integral_sub hint_norm (hint_mult.const_mul lam), integral_const_mul]
    have hg := hgauss ι
    have hsub : Real.sqrt (n ^ 3 / 2) / 2 ≤
        ∫ g : E, ‖g‖ ∂stdGaussian E - lam * ∫ g : E,
          MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp)
          ∂stdGaussian E := by
      nlinarith [mul_le_mul_of_nonneg_left hg hlam_pos.le]
    have hpos_half : 0 < Real.sqrt (n ^ 3 / 2) / 2 :=
      div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos
    exact hpos_half.trans_le hsub
  have hex_g : ∃ g₀ : E,
      lam * MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₀.ofLp) <
        ‖g₀‖ := by
    by_contra hall
    push Not at hall
    have hnonpos : ∫ g : E, (‖g‖ -
        lam * MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g.ofLp))
        ∂stdGaussian E ≤ 0 := by
      simpa using integral_mono (hint_norm.sub (hint_mult.const_mul lam)) (integrable_zero _ _ _)
        (fun g ↦ sub_nonpos.mpr (hall g))
    linarith
  obtain ⟨g₀, hg₀⟩ := hex_g
  have hg₀_norm_pos : 0 < ‖g₀‖ :=
    lt_of_le_of_lt (mul_nonneg hlam_pos.le (MultilinearMap.finiteMultilinearNorm_nonneg _ _)) hg₀
  have hg₀_ne : g₀.ofLp ≠ 0 := by
    intro h0
    have : g₀ = 0 := by ext idx; exact congrFun h0 idx
    rw [this, norm_zero] at hg₀_norm_pos
    exact lt_irrefl _ hg₀_norm_pos
  have h222_pos : 0 <
      MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₀.ofLp) := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    exact finiteMultilinearNorm_trilinearOfArray_pos hg₀_ne
  have hpqr_pos : 0 <
      MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray g₀.ofLp) :=
    finiteMultilinearNorm_trilinearOfArray_pos hg₀_ne
  have hpqr_le : MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray g₀.ofLp) ≤
      n ^ (1 / 2 - (r⁻¹).toReal) *
        MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₀.ofLp) :=
    finiteMultilinearNorm_le_rpow_mul_two_two_two hp hpq hq2 h2r (trilinearOfArray g₀.ofLp)
  have hlam_le : lam ≤ ‖g₀‖ /
      MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₀.ofLp) :=
    (le_div_iff₀ h222_pos).mpr hg₀.le
  have hexp_eq : 1 / (2 * Real.sqrt 2 * C₀) * n ^ (1 / 2 + (r⁻¹).toReal) =
      lam / n ^ (1 / 2 - (r⁻¹).toReal) := by
    dsimp only [lam]
    calc 1 / (2 * Real.sqrt 2 * C₀) * n ^ (1 / 2 + (r⁻¹).toReal)
        = (1 / (2 * Real.sqrt 2 * C₀)) * (n ^ (1 : ℝ) * n ^ (-(1 / 2 - (r⁻¹).toReal))) := by
          rw [← Real.rpow_add hn_pos]
          congr 2; ring
      _ = (n / (2 * Real.sqrt 2 * C₀)) / n ^ (1 / 2 - (r⁻¹).toReal) := by
          rw [Real.rpow_one, Real.rpow_neg hn_pos.le]; ring
  have hduality := norm_div_finiteMultilinearNorm_le_opNorm_piLpProjectiveTripleId
    (p := p) (q := q) (r := r) hg₀_ne
  have hnorm_g₀ : ‖(WithLp.toLp 2 g₀.ofLp : PiLp 2 (fun _ : ι × ι × ι ↦ ℝ))‖ = ‖g₀‖ := rfl
  rw [hnorm_g₀] at hduality
  calc 1 / (2 * Real.sqrt 2 * C₀) * n ^ (1 / 2 + (r⁻¹).toReal)
      = lam / n ^ (1 / 2 - (r⁻¹).toReal) := hexp_eq
    _ ≤ (‖g₀‖ /
          MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₀.ofLp)) /
          n ^ (1 / 2 - (r⁻¹).toReal) :=
        div_le_div_of_nonneg_right hlam_le (Real.rpow_nonneg hn_pos.le _)
    _ = ‖g₀‖ / (n ^ (1 / 2 - (r⁻¹).toReal) *
          MultilinearMap.finiteMultilinearNorm ![2, 2, 2] (trilinearOfArray g₀.ofLp)) := by
        rw [div_div, mul_comm]
    _ ≤ ‖g₀‖ /
          MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray g₀.ofLp) :=
        div_le_div_of_nonneg_left hg₀_norm_pos.le hpqr_pos hpqr_le
    _ ≤ ‖piLpProjectiveTripleIdCLM p q r ι‖ := hduality

end GaussianLower

/-! ### 3. Hartley-Matrix Duality Lower Bound -/

section HartleyLower

private noncomputable def hartleyMatrix (n : ℕ) (i j : Fin n) : ℝ :=
  Real.cos (2 * Real.pi * (i : ℝ) * (j : ℝ) / n) +
    Real.sin (2 * Real.pi * (i : ℝ) * (j : ℝ) / n)

private lemma sum_complex_exp_root {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ i : Fin n,
        Complex.exp (((2 * Real.pi * (i : ℝ) * (m : ℝ) / n : ℝ) : ℂ) * Complex.I) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_C : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hterm : ∀ i : Fin n,
        Complex.exp (((2 * Real.pi * (i : ℝ) * ((n * k : ℤ) : ℝ) / n : ℝ) : ℂ) * Complex.I) =
          1 := by
      intro i
      have hang : (2 * Real.pi * (i : ℝ) * ((n * k : ℤ) : ℝ) / n : ℝ) =
          (((i : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [hn_pos.ne']
      rw [hang, Complex.exp_ofReal_mul_I, Real.cos_int_mul_two_pi,
        show (((i : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) =
          (((2 * ((i : ℤ) * k) : ℤ) : ℝ) * Real.pi) by push_cast; ring,
        Real.sin_int_mul_pi]
      norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · let θ : ℝ := 2 * Real.pi * (m : ℝ) / n
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hz_ne : z ≠ 1 := by
      intro hz1
      have hre : Real.cos θ = 1 := by
        have h := congrArg Complex.re hz1
        simpa [z, Complex.exp_ofReal_mul_I_re] using h
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff θ).mp hre
      have hm_eq : m = n * k := by
        have hreal : (m : ℝ) = (n * k : ℤ) := by
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
          have h1 : 2 * Real.pi * (m : ℝ) / n = (k : ℝ) * (2 * Real.pi) := hk.symm
          have h2 : (m : ℝ) = (n : ℝ) * (k : ℝ) := by
            field_simp [hn_pos.ne', h2pi] at h1 ⊢
            linarith
          exact_mod_cast h2
        exact Int.cast_injective hreal
      exact hdvd ⟨k, hm_eq⟩
    have hzn : z ^ n = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have hmul : (n : ℂ) * ((θ : ℂ) * Complex.I) =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        dsimp only [θ]
        push_cast
        field_simp [hn_C]
      rw [hmul, Complex.exp_ofReal_mul_I,
        show (m : ℝ) * (2 * Real.pi) = (m : ℤ) * (2 * Real.pi) by rfl,
        Real.cos_int_mul_two_pi,
        show (m : ℝ) * (2 * Real.pi) = (((2 * m : ℤ) : ℝ) * Real.pi) by push_cast; ring,
        Real.sin_int_mul_pi]
      norm_num
    have hpow : ∀ i : Fin n,
        Complex.exp (((2 * Real.pi * (i : ℝ) * (m : ℝ) / n : ℝ) : ℂ) * Complex.I) =
          z ^ (i : ℕ) := by
      intro i
      dsimp only [z, θ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hpow]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ z ^ i) n, geom_sum_eq hz_ne, hzn, sub_self, zero_div]

private lemma sum_cos_two_pi_mul_div_eq {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ i : Fin n, Real.cos (2 * Real.pi * (i : ℝ) * (m : ℝ) / n) =
      if (n : ℤ) ∣ m then (n : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_complex_exp_root hn m)
  rw [Complex.re_sum] at h
  simp_rw [Complex.exp_ofReal_mul_I_re] at h
  rw [h]
  split_ifs <;> simp

private lemma sum_sin_two_pi_mul_div_eq {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ i : Fin n, Real.sin (2 * Real.pi * (i : ℝ) * (m : ℝ) / n) = 0 := by
  have h := congrArg Complex.im (sum_complex_exp_root hn m)
  rw [Complex.im_sum] at h
  simp_rw [Complex.exp_ofReal_mul_I_im] at h
  rw [h]
  split_ifs <;> simp

private lemma sum_hartleyMatrix_mul {n : ℕ} (hn : 0 < n) (j j' : Fin n) :
    ∑ i : Fin n, hartleyMatrix n i j * hartleyMatrix n i j' =
      if j = j' then (n : ℝ) else 0 := by
  have hterm : ∀ i : Fin n, hartleyMatrix n i j * hartleyMatrix n i j' =
      Real.cos (2 * Real.pi * (i : ℝ) * (((j : ℤ) - (j' : ℤ) : ℤ) : ℝ) / n) +
        Real.sin (2 * Real.pi * (i : ℝ) * (((j : ℤ) + (j' : ℤ) : ℤ) : ℝ) / n) := by
    intro i
    dsimp only [hartleyMatrix]
    have hdiff : 2 * Real.pi * (i : ℝ) * (((j : ℤ) - (j' : ℤ) : ℤ) : ℝ) / n =
        2 * Real.pi * (i : ℝ) * (j : ℝ) / n - 2 * Real.pi * (i : ℝ) * (j' : ℝ) / n := by
      push_cast; ring
    have hsum : 2 * Real.pi * (i : ℝ) * (((j : ℤ) + (j' : ℤ) : ℤ) : ℝ) / n =
        2 * Real.pi * (i : ℝ) * (j : ℝ) / n + 2 * Real.pi * (i : ℝ) * (j' : ℝ) / n := by
      push_cast; ring
    rw [hdiff, hsum, Real.cos_sub, Real.sin_add]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, sum_sin_two_pi_mul_div_eq hn, add_zero,
    sum_cos_two_pi_mul_div_eq hn]
  have hdvd_iff : (n : ℤ) ∣ ((j : ℤ) - (j' : ℤ)) ↔ j = j' := by
    constructor
    · rintro ⟨k, hk⟩
      have hlt : -(n : ℤ) < (j : ℤ) - (j' : ℤ) ∧ (j : ℤ) - (j' : ℤ) < n := by
        constructor <;> omega
      have hk0 : k = 0 := by nlinarith
      subst hk0
      simp only [mul_zero, sub_eq_zero] at hk
      exact Fin.ext (Int.ofNat.inj hk)
    · rintro rfl
      simp
  simp [hdvd_iff]

private noncomputable def hartleyBilinear (n : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ (Fin n → ℝ)) ℝ where
  toFun x := ∑ i : Fin n, ∑ j : Fin n, hartleyMatrix n i j * x 0 i * x 1 j
  map_update_add' {hDec} x m u v := by
    have hdec_eq : hDec = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec_eq
    match m with
    | 0 =>
      simp only [Function.update_self, Pi.add_apply, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, mul_add, add_mul, Finset.sum_add_distrib]
    | 1 =>
      simp only [Function.update_self, Pi.add_apply, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, mul_add, Finset.sum_add_distrib]
  map_update_smul' {hDec} x m c u := by
    have hdec_eq : hDec = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec_eq
    match m with
    | 0 =>
      simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ne_eq,
        Fin.reduceEq, not_false_eq_true, Function.update_of_ne, mul_left_comm _ c, mul_assoc,
        ← Finset.mul_sum]
    | 1 =>
      simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ne_eq,
        Fin.reduceEq, not_false_eq_true, Function.update_of_ne, mul_left_comm _ c, mul_assoc,
        ← Finset.mul_sum]

private lemma finiteMultilinearNorm_one_one_hartleyBilinear_le (n : ℕ) :
    MultilinearMap.finiteMultilinearNorm ![1, 1] (hartleyBilinear n) ≤ 2 := by
  have hp1 : ∀ m : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℝ≥0∞) m := fun m ↦ by
    fin_cases m <;> norm_num
  refine (MultilinearMap.finiteMultilinearNorm_le_iff hp1 _).mpr fun x hx ↦ ?_
  have h1 : ∀ i j : Fin n, |hartleyMatrix n i j| ≤ 2 := fun i j ↦
    (abs_add_le _ _).trans
      ((add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)).trans (by norm_num))
  have hx0 : ∑ i : Fin n, |x 0 i| ≤ 1 := by
    have h : ‖(WithLp.toLp 1 (x 0) : PiLp 1 (fun _ : Fin n ↦ ℝ))‖ ≤ 1 := hx 0
    simpa [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] using h
  have hx1 : ∑ j : Fin n, |x 1 j| ≤ 1 := by
    have h : ‖(WithLp.toLp 1 (x 1) : PiLp 1 (fun _ : Fin n ↦ ℝ))‖ ≤ 1 := hx 1
    simpa [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] using h
  change |∑ i : Fin n, ∑ j : Fin n, hartleyMatrix n i j * x 0 i * x 1 j| ≤ 2
  calc |∑ i : Fin n, ∑ j : Fin n, hartleyMatrix n i j * x 0 i * x 1 j|
      ≤ ∑ i : Fin n, |∑ j : Fin n, hartleyMatrix n i j * x 0 i * x 1 j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |hartleyMatrix n i j * x 0 i * x 1 j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, 2 * |x 0 i| * |x 1 j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (h1 i j) (abs_nonneg _)) (abs_nonneg _)
    _ = 2 * (∑ i : Fin n, |x 0 i|) * (∑ j : Fin n, |x 1 j|) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 2 * 1 * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hx0 (by norm_num)) hx1
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
    _ = 2 := by ring

private lemma finiteMultilinearNorm_two_two_hartleyBilinear_le {n : ℕ} (hn : 0 < n) :
    MultilinearMap.finiteMultilinearNorm ![2, 2] (hartleyBilinear n) ≤ Real.sqrt n := by
  have hp2 : ∀ m : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℝ≥0∞) m := fun m ↦ by
    fin_cases m <;> norm_num
  refine (MultilinearMap.finiteMultilinearNorm_le_iff hp2 _).mpr fun x hx ↦ ?_
  have hx0_norm : ‖(WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : Fin n ↦ ℝ))‖ ≤ 1 := hx 0
  have hx1_norm : ‖(WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : Fin n ↦ ℝ))‖ ≤ 1 := hx 1
  have hx0 : ∑ i : Fin n, x 0 i ^ 2 ≤ 1 := by
    have h : ‖(WithLp.toLp 2 (x 0) : PiLp 2 (fun _ : Fin n ↦ ℝ))‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hx0_norm
    simpa [PiLp.norm_sq_eq_of_L2] using h
  have hx1 : ∑ j : Fin n, x 1 j ^ 2 ≤ 1 := by
    have h : ‖(WithLp.toLp 2 (x 1) : PiLp 2 (fun _ : Fin n ↦ ℝ))‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hx1_norm
    simpa [PiLp.norm_sq_eq_of_L2] using h
  let y : Fin n → ℝ := fun i ↦ ∑ j : Fin n, hartleyMatrix n i j * x 1 j
  have hB : hartleyBilinear n x = ∑ i : Fin n, x 0 i * y i := by
    dsimp only [hartleyBilinear, MultilinearMap.coe_mk, y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hhy : ∑ i : Fin n, y i ^ 2 = (n : ℝ) * ∑ j : Fin n, x 1 j ^ 2 := by
    calc ∑ i : Fin n, y i ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, ∑ j' : Fin n,
            (hartleyMatrix n i j * hartleyMatrix n i j') * (x 1 j * x 1 j') := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [y, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
      _ = ∑ j : Fin n, ∑ j' : Fin n,
            (∑ i : Fin n, hartleyMatrix n i j * hartleyMatrix n i j') * (x 1 j * x 1 j') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ ↦ by rw [Finset.sum_mul]
      _ = ∑ j : Fin n, ∑ j' : Fin n,
            (if j = j' then (n : ℝ) else 0) * (x 1 j * x 1 j') := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [sum_hartleyMatrix_mul hn]
      _ = (n : ℝ) * ∑ j : Fin n, x 1 j ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp [sq]
          · intro j' _ hj'; simp [Ne.symm hj']
          · intro hj; exact absurd (Finset.mem_univ j) hj
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (x 0) y
  have hsq_le : ‖hartleyBilinear n x‖ ^ 2 ≤ (n : ℝ) := by
    rw [Real.norm_eq_abs, sq_abs, hB]
    calc (∑ i : Fin n, x 0 i * y i) ^ 2
        ≤ (∑ i : Fin n, x 0 i ^ 2) * (∑ i : Fin n, y i ^ 2) := hcs
      _ = (∑ i : Fin n, x 0 i ^ 2) * ((n : ℝ) * ∑ j : Fin n, x 1 j ^ 2) := by rw [hhy]
      _ ≤ 1 * ((n : ℝ) * 1) := by
          refine mul_le_mul hx0 (mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg n))
            (by positivity) zero_le_one
      _ = n := by ring
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma finiteMultilinearNorm_qq_hartleyBilinear_le {n : ℕ} (hn : 0 < n)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    MultilinearMap.finiteMultilinearNorm ![q, q] (hartleyBilinear n) ≤
      8 * (n : ℝ) ^ (1 - (q⁻¹).toReal) := by
  have hp0 : ∀ m : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℝ≥0∞) m := fun m ↦ by
    fin_cases m <;> norm_num
  have hp1 : ∀ m : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℝ≥0∞) m := fun m ↦ by
    fin_cases m <;> norm_num
  have hp : ∀ m : Fin 2, 1 ≤ (![q, q] : Fin 2 → ℝ≥0∞) m := fun m ↦ by
    fin_cases m <;> exact hq1
  let θ : ℝ := 2 - 2 * (q⁻¹).toReal
  have hqinv_le1 : (q⁻¹).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hq1)
  have hqinv_ge_half : 1 / 2 ≤ (q⁻¹).toReal := by
    have hinv : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ := ENNReal.inv_le_inv.mpr hq2
    have htr := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq1).ne') hinv
    rw [ENNReal.toReal_inv, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at htr
    linarith
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hp_interp : ∀ m : Fin 2, ((![q, q] : Fin 2 → ℝ≥0∞) m)⁻¹.toReal =
      (1 - θ) * ((![1, 1] : Fin 2 → ℝ≥0∞) m)⁻¹.toReal +
        θ * ((![2, 2] : Fin 2 → ℝ≥0∞) m)⁻¹.toReal := by
    intro m
    have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by rw [ENNReal.toReal_inv]; norm_num
    fin_cases m <;> simp [θ, h2inv] <;> ring
  have hrt := MultilinearMap.finiteMultilinearNorm_le_two_pow_mul_rpow_mul_rpow_real
    (hartleyBilinear n) hp0 hp1 hp ⟨hθ0, hθ1⟩ hp_interp
  have h11 := finiteMultilinearNorm_one_one_hartleyBilinear_le n
  have h22 := finiteMultilinearNorm_two_two_hartleyBilinear_le hn
  have hrpow1 : MultilinearMap.finiteMultilinearNorm ![1, 1] (hartleyBilinear n) ^ (1 - θ) ≤
      (2 : ℝ) ^ (1 - θ) :=
    Real.rpow_le_rpow (MultilinearMap.finiteMultilinearNorm_nonneg _ _) h11 h1θ
  have h2_le : (2 : ℝ) ^ (1 - θ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - θ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hrpow2 : MultilinearMap.finiteMultilinearNorm ![2, 2] (hartleyBilinear n) ^ θ ≤
      (n : ℝ) ^ (1 - (q⁻¹).toReal) := by
    calc MultilinearMap.finiteMultilinearNorm ![2, 2] (hartleyBilinear n) ^ θ
        ≤ (Real.sqrt n) ^ θ :=
          Real.rpow_le_rpow (MultilinearMap.finiteMultilinearNorm_nonneg _ _) h22 hθ0
      _ = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ θ := by rw [Real.sqrt_eq_rpow]
      _ = (n : ℝ) ^ ((1 / 2 : ℝ) * θ) := by rw [← Real.rpow_mul hn_nonneg]
      _ = (n : ℝ) ^ (1 - (q⁻¹).toReal) := by congr 1; dsimp [θ]; ring
  calc MultilinearMap.finiteMultilinearNorm ![q, q] (hartleyBilinear n)
      ≤ (2 : ℝ) ^ 2 *
          (MultilinearMap.finiteMultilinearNorm ![1, 1] (hartleyBilinear n) ^ (1 - θ) *
            MultilinearMap.finiteMultilinearNorm ![2, 2] (hartleyBilinear n) ^ θ) := hrt
    _ ≤ 4 * (2 * (n : ℝ) ^ (1 - (q⁻¹).toReal)) := by
        have h2pow : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h2pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hrpow1.trans h2_le) hrpow2
            (Real.rpow_nonneg (MultilinearMap.finiteMultilinearNorm_nonneg _ _) _) (by norm_num))
          (by norm_num)
    _ = 8 * (n : ℝ) ^ (1 - (q⁻¹).toReal) := by ring

/-- **Hartley-matrix duality lower bound**: there exists a universal constant `c > 0` such that
for all exponents `1 ≤ p ≤ q ≤ 2 ≤ r ≤ ∞` and every nonempty finite index type `ι`,
`c * (Fintype.card ι : ℝ) ^ (q⁻¹).toReal ≤ ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖`. -/
theorem exists_rpow_inv_q_le_opNorm_piLpProjectiveTripleId :
    ∃ c : ℝ, 0 < c ∧ ∀ (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)],
      1 ≤ p → p ≤ q → q ≤ 2 → 2 ≤ r →
      ∀ (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι],
        c * (Fintype.card ι : ℝ) ^ (q⁻¹).toReal ≤
          ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro p q r _ _ _ hp hpq hq2 _ ι _ _ _
  let n : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let z0 : Fin n := ⟨0, hn_pos⟩
  let a : ι × ι × ι → ℝ := fun p₀ ↦
    if e p₀.2.2 = z0 then hartleyMatrix n (e p₀.1) (e p₀.2.1) else 0
  have ha_ne : a ≠ 0 := by
    intro h0
    have hval := congrFun h0 (e.symm z0, e.symm z0, e.symm z0)
    simp only [a, Equiv.apply_symm_apply, ↓reduceIte, Pi.zero_apply] at hval
    have hcos : hartleyMatrix n z0 z0 = 1 := by simp [hartleyMatrix, z0]
    linarith
  have ha_l2 : ‖(WithLp.toLp 2 a : PiLp 2 (fun _ : ι × ι × ι ↦ ℝ))‖ = (n : ℝ) := by
    have hsq : ‖(WithLp.toLp 2 a : PiLp 2 (fun _ : ι × ι × ι ↦ ℝ))‖ ^ 2 = (n : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hsum_k : ∀ i j : ι, ∑ k : ι, ‖a (i, j, k)‖ ^ 2 =
          hartleyMatrix n (e i) (e j) ^ 2 := by
        intro i j
        rw [Finset.sum_eq_single (e.symm z0)]
        · simp [a]
        · intro k _ hk
          have hek : e k ≠ z0 := fun h ↦ hk (e.injective (by simpa using h))
          simp [a, hek]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hsum_k]
      calc ∑ i : ι, ∑ j : ι, hartleyMatrix n (e i) (e j) ^ 2
          = ∑ i' : Fin n, ∑ j' : Fin n, hartleyMatrix n i' j' ^ 2 :=
            Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ rfl
        _ = ∑ j' : Fin n, ∑ i' : Fin n, hartleyMatrix n i' j' * hartleyMatrix n i' j' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
        _ = ∑ j' : Fin n, (n : ℝ) := by
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [sum_hartleyMatrix_mul hn_pos]
            simp
        _ = (n : ℝ) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) hn_real.le).mp hsq
  have ha_norm_le : MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) ≤
      8 * (n : ℝ) ^ (1 - (q⁻¹).toReal) := by
    have hpqr : ∀ m : Fin 3, 1 ≤ (![p, q, r] : Fin 3 → ℝ≥0∞) m := fun m ↦ by
      fin_cases m <;> dsimp <;> exact Fact.out
    have hqq : ∀ m : Fin 2, 1 ≤ (![q, q] : Fin 2 → ℝ≥0∞) m := fun m ↦ by
      fin_cases m <;> dsimp <;> exact Fact.out
    refine ((MultilinearMap.finiteMultilinearNorm_le_iff hpqr _).mpr fun x hx ↦ ?_).trans
      (finiteMultilinearNorm_qq_hartleyBilinear_le hn_pos (Fact.out : 1 ≤ q) hq2)
    have hx0_p : ‖(WithLp.toLp p (x 0) : PiLp p (fun _ : ι ↦ ℝ))‖ ≤ 1 := hx 0
    have hx1_q : ‖(WithLp.toLp q (x 1) : PiLp q (fun _ : ι ↦ ℝ))‖ ≤ 1 := hx 1
    have hx2_r : ‖(WithLp.toLp r (x 2) : PiLp r (fun _ : ι ↦ ℝ))‖ ≤ 1 := hx 2
    let u0 : Fin n → ℝ := fun i' ↦ x 0 (e.symm i')
    let u1 : Fin n → ℝ := fun j' ↦ x 1 (e.symm j')
    have hu0_norm : ‖(WithLp.toLp q u0 : PiLp q (fun _ : Fin n ↦ ℝ))‖ ≤ 1 := by
      have heq : ‖(WithLp.toLp q u0 : PiLp q (fun _ : Fin n ↦ ℝ))‖ =
          ‖(WithLp.toLp q (x 0) : PiLp q (fun _ : ι ↦ ℝ))‖ := by
        rcases eq_or_ne q ⊤ with rfl | hqt
        · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
          exact e.symm.iSup_congr fun _ ↦ rfl
        · have hq_pos : 0 < q.toReal :=
            ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hqt
          rw [PiLp.norm_eq_sum hq_pos, PiLp.norm_eq_sum hq_pos]
          congr 1
          exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      rw [heq]
      exact (PiLp.norm_toLp_le_of_le hp hpq (x 0)).trans hx0_p
    have hu1_norm : ‖(WithLp.toLp q u1 : PiLp q (fun _ : Fin n ↦ ℝ))‖ ≤ 1 := by
      have heq : ‖(WithLp.toLp q u1 : PiLp q (fun _ : Fin n ↦ ℝ))‖ =
          ‖(WithLp.toLp q (x 1) : PiLp q (fun _ : ι ↦ ℝ))‖ := by
        rcases eq_or_ne q ⊤ with rfl | hqt
        · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
          exact e.symm.iSup_congr fun _ ↦ rfl
        · have hq_pos : 0 < q.toReal :=
            ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hqt
          rw [PiLp.norm_eq_sum hq_pos, PiLp.norm_eq_sum hq_pos]
          congr 1
          exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      rw [heq]
      exact hx1_q
    have hx2_coord : |x 2 (e.symm z0)| ≤ 1 :=
      (PiLp.norm_apply_le (WithLp.toLp r (x 2) : PiLp r (fun _ : ι ↦ ℝ)) (e.symm z0)).trans hx2_r
    have heval : trilinearOfArray a x = x 2 (e.symm z0) * hartleyBilinear n ![u0, u1] := by
      simp only [trilinearOfArray_apply, hartleyBilinear, MultilinearMap.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hinner : ∀ i j : ι,
          ∑ k : ι, a (i, j, k) * x 0 i * x 1 j * x 2 k =
            x 2 (e.symm z0) * (hartleyMatrix n (e i) (e j) * x 0 i * x 1 j) := by
        intro i j
        rw [Finset.sum_eq_single (e.symm z0)]
        · simp [a]; ring
        · intro k _ hk
          have hek : e k ≠ z0 := fun h ↦ hk (e.injective (by simpa using h))
          simp [a, hek]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      refine Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ ?_
      simp [u0, u1]
    have hB_le : ‖hartleyBilinear n ![u0, u1]‖ ≤
        MultilinearMap.finiteMultilinearNorm ![q, q] (hartleyBilinear n) := by
      have hmul := MultilinearMap.norm_apply_le_finiteMultilinearNorm_mul_prod
        hqq (hartleyBilinear n) ![u0, u1]
      rw [Fin.prod_univ_two] at hmul
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmul
      have hprod : ‖(WithLp.toLp q u0 : PiLp q (fun _ : Fin n ↦ ℝ))‖ *
          ‖(WithLp.toLp q u1 : PiLp q (fun _ : Fin n ↦ ℝ))‖ ≤ 1 := by
        calc ‖(WithLp.toLp q u0 : PiLp q (fun _ : Fin n ↦ ℝ))‖ *
              ‖(WithLp.toLp q u1 : PiLp q (fun _ : Fin n ↦ ℝ))‖
            ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
      exact hmul.trans
        (mul_le_of_le_one_right (MultilinearMap.finiteMultilinearNorm_nonneg _ _) hprod)
    rw [heval, norm_mul, Real.norm_eq_abs]
    calc |x 2 (e.symm z0)| * ‖hartleyBilinear n ![u0, u1]‖
        ≤ 1 * MultilinearMap.finiteMultilinearNorm ![q, q] (hartleyBilinear n) :=
          mul_le_mul hx2_coord hB_le (norm_nonneg _) zero_le_one
      _ = MultilinearMap.finiteMultilinearNorm ![q, q] (hartleyBilinear n) := one_mul _
  have hM_pos : 0 < MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) :=
    finiteMultilinearNorm_trilinearOfArray_pos ha_ne
  have hduality := norm_div_finiteMultilinearNorm_le_opNorm_piLpProjectiveTripleId
    (p := p) (q := q) (r := r) ha_ne
  rw [ha_l2] at hduality
  have hdiv_eq : (1 / 8 : ℝ) * (n : ℝ) ^ (q⁻¹).toReal =
      (n : ℝ) / (8 * (n : ℝ) ^ (1 - (q⁻¹).toReal)) := by
    calc (1 / 8 : ℝ) * (n : ℝ) ^ (q⁻¹).toReal
        = (1 / 8 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - (q⁻¹).toReal))) := by
          rw [← Real.rpow_add hn_real]
          congr 2; ring
      _ = (n : ℝ) / (8 * (n : ℝ) ^ (1 - (q⁻¹).toReal)) := by
          rw [Real.rpow_one, Real.rpow_neg hn_real.le]; ring
  calc (1 / 8 : ℝ) * (n : ℝ) ^ (q⁻¹).toReal
      = (n : ℝ) / (8 * (n : ℝ) ^ (1 - (q⁻¹).toReal)) := hdiv_eq
    _ ≤ (n : ℝ) / MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) :=
        div_le_div_of_nonneg_left hn_real.le hM_pos ha_norm_le
    _ ≤ ‖piLpProjectiveTripleIdCLM p q r ι‖ := hduality

end HartleyLower

end PiLp
