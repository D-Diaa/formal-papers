module

public import PaperLib.Geometry.SpherePacking.DelsarteBound
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Bachoc--Vallentin Three-Point Positive-Semidefinite Zonal Bound

Develops the Bachoc--Vallentin (2008) three-point positive-semidefinite zonal framework and
semidefinite programming upper bound for spherical codes and Euclidean kissing numbers in
ambient dimension `3 ≤ d`:
1. The three-point Gram determinant `gramDetThree u v w = 1 + 2 * u * v * w - u^2 - v^2 - w^2`,
   its `S_3` permutation symmetries and diagonal evaluations, Cauchy--Schwarz nonnegativity on
   unit-sphere triples (`gramDetThree_inner_nonneg`), and the three-point semialgebraic domain
   `IsInThreePointDomain` (`isInThreePointDomain_of_unitSphere`,
   `exists_isInThreePointDomain_half`, `isInThreePointDomain_neg_half_iff`).
2. The square-root-free homogenized orthogonal-slice Gegenbauer polynomial `orthSlicePoly`,
   homogenized trace-free slice tensor `homogTraceFreeTensor`, orthogonal slice projection
   `orthComplEquiv` / `orthSliceProj`, and the addition identity `orthSlicePoly_inner_eq_sum_mul`
   on `x^⊥`.
3. The unsymmetrized and `S_3`-symmetrized three-point zonal kernels `threePointZonal` and
   `symThreePointZonal`, matrix symmetry `symThreePointZonal_comm`, diagonal evaluations, and the
   Bachoc--Vallentin three-point positive-semidefiniteness theorem
   `sum_symThreePointZonal_cholesky_nonneg`.
4. The general Bachoc--Vallentin three-point semidefinite programming upper bounds for spherical
   codes and kissing numbers (`card_le_of_threePoint_sdp_c`, `card_le_of_threePoint_sdp`,
   `kissingNumber_le_of_threePoint_sdp`), Delsarte `L = 0` recovery
   (`card_le_of_twoPoint_via_threePoint_sdp`, `kissingNumber_eight_le_via_threePoint_sdp`), and
   a pure three-point `L ≠ 0` sharp simplex bound
   (`card_le_three_of_inner_le_neg_half_via_threePoint_sdp`).

## Main declarations

- **Three-point Gram determinant and domain**: `gramDetThree`, `gramDetThree_def`,
  `gramDetThree_eq_mul_sub_sq`, `gramDetThree_one_one_one`, `gramDetThree_zero_zero_zero`,
  `gramDetThree_diag_right`, `gramDetThree_diag_mid`, `gramDetThree_diag_left`,
  `gramDetThree_swap12`, `gramDetThree_swap23`, `gramDetThree_swap13`, `gramDetThree_inner_nonneg`,
  `IsInThreePointDomain`, `isInThreePointDomain_def`, `isInThreePointDomain_iff`,
  `IsInThreePointDomain.swap12`, `IsInThreePointDomain.swap23`, `IsInThreePointDomain.swap13`,
  `IsInThreePointDomain.mono`, `isInThreePointDomain_of_inner_le`,
  `isInThreePointDomain_of_unitSphere`, `isInThreePointDomain_zero`,
  `exists_isInThreePointDomain_half`, `isInThreePointDomain_neg_half_iff`.
- **Orthogonal-slice Gegenbauer polynomials and homogenized tensors**: `orthSlicePoly`,
  `orthSlicePoly_def`, `orthSlicePoly_mul_scale`, `orthSlicePoly_sqrt_mul_scale`,
  `orthSlicePoly_diag`, `orthSlicePoly_zero`, `orthSlicePoly_one`,
  `orthSlicePoly_zero_zero_of_pos`, `homogTraceFreeTensor`, `homogTraceFreeTensor_def`,
  `homogTraceFreeTensor_zero`, `homogTraceFreeTensor_zero_vec_of_pos`,
  `homogTraceFreeTensor_of_norm_eq_one`, `sum_homogTraceFreeTensor_mul`,
  `finrank_orthogonal_span_unit`, `sub_inner_smul_mem_orthogonal`, `orthComplEquiv`,
  `orthComplEquiv_def`, `orthSliceProj`, `orthSliceProj_def`, `orthSliceProj_self`,
  `inner_orthSliceProj`, `norm_sq_orthSliceProj`, `norm_sq_orthSliceProj_of_unit`,
  `orthSlicePoly_inner_eq_sum_mul`.
- **Three-point zonal kernels and PSD theorem**: `threePointZonal`, `threePointZonal_def`,
  `threePointZonal_swap12_comm`, `threePointZonal_zero`, `threePointZonal_one`,
  `threePointZonal_one_one_of_pos`, `symThreePointZonal`, `symThreePointZonal_def`,
  `symThreePointZonal_swap12`, `symThreePointZonal_swap23`, `symThreePointZonal_swap13`,
  `symThreePointZonal_comm`, `symThreePointZonal_zero_one`, `symThreePointZonal_pos_one_eq_zero`,
  `symThreePointZonal_zero_diag_right`, `symThreePointZonal_pos_diag_right`,
  `sum_triple_symThreePointZonal_eq`, `sum_threePointZonal_cholesky_nonneg`,
  `sum_symThreePointZonal_cholesky_nonneg`.
- **Three-point SDP upper bounds and specializations**: `twoPointZonalSum`,
  `twoPointZonalSum_def`, `twoPointZonalSum_zero_deg`, `twoPointZonalSum_eval_one`,
  `threePointCholeskySum`, `threePointCholeskySum_def`, `threePointCholeskySum_zero_factor`,
  `threePointCholeskySum_swap12`, `threePointCholeskySum_swap23`,
  `threePointCholeskySum_swap13`, `threePointCholeskySum_one_one_one_eq`,
  `threePointCholeskySum_one_one_one_nonneg`, `sum_threePointCholeskySum_nonneg`,
  `card_le_of_threePoint_sdp_c`, `card_le_of_threePoint_sdp`,
  `kissingNumber_le_of_threePoint_sdp`, `card_le_of_twoPoint_via_threePoint_sdp`,
  `kissingNumber_eight_le_via_threePoint_sdp`,
  `card_le_three_of_inner_le_neg_half_via_threePoint_sdp`.

## References

- C. Bachoc and F. Vallentin, *New upper bounds for kissing numbers from semidefinite
  programming*, J. Amer. Math. Soc. 21 (2008), no. 3, 909--924.
-/

public section

namespace EuclideanGeometry.ThreePointZonal

open EuclideanGeometry
open scoped InnerProductSpace

/-! ### Three-point Gram determinant and semialgebraic domain -/

section GramDetAndDomain

/-- Determinant `1 + 2 u v w - u^2 - v^2 - w^2` of the `3 × 3` symmetric Gram matrix with unit
diagonal and off-diagonal entries `u, v, w`. -/
@[expose] def gramDetThree (u v w : ℝ) : ℝ :=
  1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2

/-- Definitional unfolding of `gramDetThree`. -/
theorem gramDetThree_def (u v w : ℝ) :
    gramDetThree u v w = 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 := rfl

/-- Schur-complement factorization `gramDetThree u v w = (1 - u^2) * (1 - v^2) - (w - u * v)^2`. -/
theorem gramDetThree_eq_mul_sub_sq (u v w : ℝ) :
    gramDetThree u v w = (1 - u ^ 2) * (1 - v ^ 2) - (w - u * v) ^ 2 := by
  rw [gramDetThree_def]
  ring

/-- At `(1, 1, 1)`, the three-point Gram determinant vanishes. -/
@[scoped simp]
theorem gramDetThree_one_one_one : gramDetThree 1 1 1 = 0 := by
  norm_num [gramDetThree_def]

/-- At `(0, 0, 0)` (pairwise orthogonal unit vectors), the Gram determinant equals `1`. -/
@[scoped simp]
theorem gramDetThree_zero_zero_zero : gramDetThree 0 0 0 = 1 := by
  norm_num [gramDetThree_def]

/-- On the degenerate two-point boundary `(t, t, 1)`, `gramDetThree` vanishes. -/
@[scoped simp]
theorem gramDetThree_diag_right (t : ℝ) : gramDetThree t t 1 = 0 := by
  rw [gramDetThree_def]
  ring

/-- On the degenerate two-point boundary `(t, 1, t)`, `gramDetThree` vanishes. -/
@[scoped simp]
theorem gramDetThree_diag_mid (t : ℝ) : gramDetThree t 1 t = 0 := by
  rw [gramDetThree_def]
  ring

/-- On the degenerate two-point boundary `(1, t, t)`, `gramDetThree` vanishes. -/
@[scoped simp]
theorem gramDetThree_diag_left (t : ℝ) : gramDetThree 1 t t = 0 := by
  rw [gramDetThree_def]
  ring

/-- Symmetry of `gramDetThree` under swapping the first two arguments. -/
theorem gramDetThree_swap12 (u v w : ℝ) : gramDetThree v u w = gramDetThree u v w := by
  rw [gramDetThree_def, gramDetThree_def]
  ring

/-- Symmetry of `gramDetThree` under swapping the last two arguments. -/
theorem gramDetThree_swap23 (u v w : ℝ) : gramDetThree u w v = gramDetThree u v w := by
  rw [gramDetThree_def, gramDetThree_def]
  ring

/-- Symmetry of `gramDetThree` under swapping the first and third arguments. -/
theorem gramDetThree_swap13 (u v w : ℝ) : gramDetThree w v u = gramDetThree u v w := by
  rw [gramDetThree_def, gramDetThree_def]
  ring

/-- **Three-Point Gram Determinant Nonnegativity**: for any three unit vectors
`x, y, z : EuclideanSpace ℝ (Fin d)`, `0 ≤ gramDetThree ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ`. -/
theorem gramDetThree_inner_nonneg {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ gramDetThree ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ := by
  let y' : EuclideanSpace ℝ (Fin d) := y - ⟪x, y⟫_ℝ • x
  let z' : EuclideanSpace ℝ (Fin d) := z - ⟪x, z⟫_ℝ • x
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hyy : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hzz : ⟪z, z⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
  have hy' : ‖y'‖ ^ 2 = 1 - ⟪x, y⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [y', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm y x, hxx, hyy]
    ring
  have hz' : ‖z'‖ ^ 2 = 1 - ⟪x, z⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm z x, hxx, hzz]
    ring
  have hyz' : ⟪y', z'⟫_ℝ = ⟪y, z⟫_ℝ - ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ := by
    simp only [y', z', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm y x, hxx]
    ring
  have hcs := abs_real_inner_le_norm y' z'
  have hsq : ⟪y', z'⟫_ℝ ^ 2 ≤ ‖y'‖ ^ 2 * ‖z'‖ ^ 2 := by
    have hm := mul_self_le_mul_self (abs_nonneg ⟪y', z'⟫_ℝ) hcs
    calc ⟪y', z'⟫_ℝ ^ 2 = |⟪y', z'⟫_ℝ| * |⟪y', z'⟫_ℝ| := by rw [← sq, sq_abs]
      _ ≤ (‖y'‖ * ‖z'‖) * (‖y'‖ * ‖z'‖) := hm
      _ = ‖y'‖ ^ 2 * ‖z'‖ ^ 2 := by ring
  rw [hyz', hy', hz'] at hsq
  rw [gramDetThree_eq_mul_sub_sq]
  linarith

/-- Bachoc--Vallentin three-point semialgebraic inner-product domain at cutoff `c`:
`u, v, w ∈ [-1, c]` and `0 ≤ gramDetThree u v w`. -/
@[expose] def IsInThreePointDomain (c u v w : ℝ) : Prop :=
  u ∈ Set.Icc (-1) c ∧ v ∈ Set.Icc (-1) c ∧ w ∈ Set.Icc (-1) c ∧ 0 ≤ gramDetThree u v w

/-- Definitional unfolding of `IsInThreePointDomain`. -/
theorem isInThreePointDomain_def (c u v w : ℝ) :
    IsInThreePointDomain c u v w =
      (u ∈ Set.Icc (-1) c ∧ v ∈ Set.Icc (-1) c ∧ w ∈ Set.Icc (-1) c ∧
        0 ≤ gramDetThree u v w) := rfl

/-- Logical characterization of `IsInThreePointDomain`. -/
theorem isInThreePointDomain_iff {c u v w : ℝ} :
    IsInThreePointDomain c u v w ↔
      u ∈ Set.Icc (-1) c ∧ v ∈ Set.Icc (-1) c ∧ w ∈ Set.Icc (-1) c ∧
        0 ≤ gramDetThree u v w := Iff.rfl

/-- `IsInThreePointDomain` is preserved under swapping `u` and `v`. -/
theorem IsInThreePointDomain.swap12 {c u v w : ℝ} (h : IsInThreePointDomain c u v w) :
    IsInThreePointDomain c v u w := by
  rcases h with ⟨hu, hv, hw, hdet⟩
  exact ⟨hv, hu, hw, by rwa [gramDetThree_swap12]⟩

/-- `IsInThreePointDomain` is preserved under swapping `v` and `w`. -/
theorem IsInThreePointDomain.swap23 {c u v w : ℝ} (h : IsInThreePointDomain c u v w) :
    IsInThreePointDomain c u w v := by
  rcases h with ⟨hu, hv, hw, hdet⟩
  exact ⟨hu, hw, hv, by rwa [gramDetThree_swap23]⟩

/-- `IsInThreePointDomain` is preserved under swapping `u` and `w`. -/
theorem IsInThreePointDomain.swap13 {c u v w : ℝ} (h : IsInThreePointDomain c u v w) :
    IsInThreePointDomain c w v u := by
  rcases h with ⟨hu, hv, hw, hdet⟩
  exact ⟨hw, hv, hu, by rwa [gramDetThree_swap13]⟩

/-- Monotonicity of `IsInThreePointDomain` in the upper inner-product bound `c`. -/
theorem IsInThreePointDomain.mono {c₁ c₂ u v w : ℝ} (hc : c₁ ≤ c₂)
    (h : IsInThreePointDomain c₁ u v w) : IsInThreePointDomain c₂ u v w := by
  rcases h with ⟨hu, hv, hw, hdet⟩
  exact ⟨⟨hu.1, hu.2.trans hc⟩, ⟨hv.1, hv.2.trans hc⟩, ⟨hw.1, hw.2.trans hc⟩, hdet⟩

private theorem neg_one_le_inner_of_unit {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ ⟪x, y⟫_ℝ := by
  have habs := abs_real_inner_le_norm x y
  rw [hx, hy, mul_one] at habs
  exact (abs_le.mp habs).1

/-- Any three unit vectors `x, y, z` whose pairwise inner products are at most `c` have triple of
inner products `(⟪x, y⟫_ℝ, ⟪x, z⟫_ℝ, ⟪y, z⟫_ℝ)` in `IsInThreePointDomain c`. -/
theorem isInThreePointDomain_of_inner_le {d : ℕ} {c : ℝ} {x y z : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : ⟪x, y⟫_ℝ ≤ c) (hxz : ⟪x, z⟫_ℝ ≤ c) (hyz : ⟪y, z⟫_ℝ ≤ c) :
    IsInThreePointDomain c ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ :=
  ⟨⟨neg_one_le_inner_of_unit hx hy, hxy⟩, ⟨neg_one_le_inner_of_unit hx hz, hxz⟩,
   ⟨neg_one_le_inner_of_unit hy hz, hyz⟩, gramDetThree_inner_nonneg hx hy hz⟩

/-- Any three pairwise distinct vectors in a finite unit spherical code `F` with maximum inner
product `c` have inner-product triple in `IsInThreePointDomain c`. -/
theorem isInThreePointDomain_of_unitSphere {d : ℕ} {c : ℝ}
    (F : Finset (EuclideanSpace ℝ (Fin d))) (hnorm : ∀ u ∈ F, ‖u‖ = 1)
    (hinner : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ ≤ c)
    {x y z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    IsInThreePointDomain c ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ :=
  isInThreePointDomain_of_inner_le (hnorm x hx) (hnorm y hy) (hnorm z hz)
    (hinner x hx y hy hxy) (hinner x hx z hz hxz) (hinner y hy z hz hyz)

/-- The origin `(0, 0, 0)` belongs to `IsInThreePointDomain c` whenever `0 ≤ c`. -/
theorem isInThreePointDomain_zero {c : ℝ} (hc : 0 ≤ c) : IsInThreePointDomain c 0 0 0 := by
  refine ⟨⟨by norm_num, hc⟩, ⟨by norm_num, hc⟩, ⟨by norm_num, hc⟩, ?_⟩
  rw [gramDetThree_zero_zero_zero]
  norm_num

/-- Non-vacuity witness for the kissing-number three-point domain `IsInThreePointDomain (1 / 2)`. -/
theorem exists_isInThreePointDomain_half :
    ∃ u v w : ℝ, IsInThreePointDomain (1 / 2) u v w :=
  ⟨0, 0, 0, isInThreePointDomain_zero (by norm_num)⟩

/-- Exact characterization of `IsInThreePointDomain (-1 / 2)`: the domain collapses to the single
equilateral simplex point `(-1 / 2, -1 / 2, -1 / 2)`. -/
theorem isInThreePointDomain_neg_half_iff {u v w : ℝ} :
    IsInThreePointDomain (-1 / 2) u v w ↔ u = -1 / 2 ∧ v = -1 / 2 ∧ w = -1 / 2 := by
  constructor
  · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩, hdet⟩
    rw [gramDetThree_def] at hdet
    have huv_pos : 0 < u * v := by nlinarith
    have hwm : 2 * u * v * w ≤ - (u * v) := by nlinarith
    have hw_sq : 1 / 4 ≤ w ^ 2 := by nlinarith
    have hsum : u ^ 2 + u * v + v ^ 2 ≤ 3 / 4 := by linarith
    have hu_sq : 1 / 4 ≤ u ^ 2 := by nlinarith
    have hv_sq : 1 / 4 ≤ v ^ 2 := by nlinarith
    have huv_low : 1 / 4 ≤ u * v := by nlinarith
    have hu_eq : u = -1 / 2 := by nlinarith
    have hv_eq : v = -1 / 2 := by nlinarith
    subst hu_eq
    subst hv_eq
    refine ⟨rfl, rfl, ?_⟩
    nlinarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, ?_⟩
    norm_num [gramDetThree_def]

end GramDetAndDomain

/-! ### Orthogonal-slice Gegenbauer polynomials and homogenized slice tensors -/

section OrthSlicePolyAndTensors

/-- Square-root-free homogenized Gegenbauer polynomial on the `(d - 1)`-dimensional orthogonal
slice `x^⊥`, satisfying
`orthSlicePoly d k (ρ₁ * ρ₂ * t) (ρ₁^2 * ρ₂^2) = (ρ₁ * ρ₂)^k * P_k^{(d-1)}(t)` for `3 ≤ d`. -/
@[expose] noncomputable def orthSlicePoly (d k : ℕ) (x s : ℝ) : ℝ :=
  ((traceFreePoly (d - 1) k).eval 1)⁻¹ *
    ∑ r ∈ Finset.range (k / 2 + 1),
      traceFreeCoeff (d - 1) k r *
        ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) *
        x ^ (k - 2 * r) * s ^ r

/-- Definitional unfolding of `orthSlicePoly`. -/
theorem orthSlicePoly_def (d k : ℕ) (x s : ℝ) :
    orthSlicePoly d k x s =
      ((traceFreePoly (d - 1) k).eval 1)⁻¹ *
        ∑ r ∈ Finset.range (k / 2 + 1),
          traceFreeCoeff (d - 1) k r *
            ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) *
            x ^ (k - 2 * r) * s ^ r := rfl

/-- Scaling identity relating `orthSlicePoly` to `normalizedTraceFreePoly (d - 1) k` for `3 ≤ d`. -/
theorem orthSlicePoly_mul_scale {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (ρ₁ ρ₂ t : ℝ) :
    orthSlicePoly d k (ρ₁ * ρ₂ * t) (ρ₁ ^ 2 * ρ₂ ^ 2) =
      (ρ₁ * ρ₂) ^ k * (normalizedTraceFreePoly (d - 1) k).eval t := by
  have hpos : 0 < (traceFreePoly (d - 1) k).eval 1 :=
    traceFreePoly_eval_one_pos (by omega) k
  apply mul_left_cancel₀ hpos.ne'
  rw [orthSlicePoly_def, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul,
    normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    mul_left_comm ((traceFreePoly (d - 1) k).eval 1) ((ρ₁ * ρ₂) ^ k),
    ← mul_assoc ((traceFreePoly (d - 1) k).eval 1), mul_inv_cancel₀ hpos.ne', one_mul,
    traceFreePoly_def, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr2 : 2 * r ≤ k := by
    have hlt := Finset.mem_range.mp hr
    omega
  have hpow : (ρ₁ * ρ₂ * t) ^ (k - 2 * r) * (ρ₁ ^ 2 * ρ₂ ^ 2) ^ r =
      (ρ₁ * ρ₂) ^ k * t ^ (k - 2 * r) := by
    have hsq : (ρ₁ ^ 2 * ρ₂ ^ 2) ^ r = (ρ₁ * ρ₂) ^ (2 * r) := by
      rw [show ρ₁ ^ 2 * ρ₂ ^ 2 = (ρ₁ * ρ₂) ^ 2 by ring, ← pow_mul]
    rw [mul_pow, hsq, mul_right_comm ((ρ₁ * ρ₂) ^ (k - 2 * r)), ← pow_add,
      Nat.sub_add_cancel hr2]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  calc traceFreeCoeff (d - 1) k r *
        ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) *
        (ρ₁ * ρ₂ * t) ^ (k - 2 * r) * (ρ₁ ^ 2 * ρ₂ ^ 2) ^ r
      = traceFreeCoeff (d - 1) k r *
          ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) *
          ((ρ₁ * ρ₂ * t) ^ (k - 2 * r) * (ρ₁ ^ 2 * ρ₂ ^ 2) ^ r) := by ring
    _ = (ρ₁ * ρ₂) ^ k * (traceFreeCoeff (d - 1) k r *
          ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) *
          t ^ (k - 2 * r)) := by
        rw [hpow]
        ring

/-- Polar square-root scaling identity for `orthSlicePoly` when `0 ≤ s₁` and `0 ≤ s₂`. -/
theorem orthSlicePoly_sqrt_mul_scale {d : ℕ} (hd : 3 ≤ d) (k : ℕ) {s₁ s₂ : ℝ} (t : ℝ)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    orthSlicePoly d k (Real.sqrt s₁ * Real.sqrt s₂ * t) (s₁ * s₂) =
      (Real.sqrt s₁ * Real.sqrt s₂) ^ k * (normalizedTraceFreePoly (d - 1) k).eval t := by
  rw [← orthSlicePoly_mul_scale hd k (Real.sqrt s₁) (Real.sqrt s₂) t,
    Real.sq_sqrt hs₁, Real.sq_sqrt hs₂]

/-- Diagonal evaluation `orthSlicePoly d k (1 - t^2) ((1 - t^2)^2) = (1 - t^2)^k` for `3 ≤ d`. -/
@[scoped simp]
theorem orthSlicePoly_diag {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (t : ℝ) :
    orthSlicePoly d k (1 - t ^ 2) ((1 - t ^ 2) ^ 2) = (1 - t ^ 2) ^ k := by
  have hpos : 0 < (traceFreePoly (d - 1) k).eval 1 :=
    traceFreePoly_eval_one_pos (by omega) k
  have hsc := orthSlicePoly_mul_scale hd k (1 - t ^ 2) 1 1
  simp only [mul_one, one_pow] at hsc
  rw [hsc, normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    inv_mul_cancel₀ hpos.ne', mul_one]

/-- Degree-zero evaluation `orthSlicePoly d 0 x s = 1` for `3 ≤ d`. -/
@[scoped simp]
theorem orthSlicePoly_zero {d : ℕ} (hd : 3 ≤ d) (x s : ℝ) :
    orthSlicePoly d 0 x s = 1 := by
  have hconst : orthSlicePoly d 0 x s = orthSlicePoly d 0 (1 - 0 ^ 2) ((1 - 0 ^ 2) ^ 2) := by
    simp only [orthSlicePoly_def, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.mul_zero, Nat.sub_zero, pow_zero]
  rw [hconst, orthSlicePoly_diag hd 0 0, pow_zero]

/-- Degree-one evaluation `orthSlicePoly d 1 x s = x` for `3 ≤ d`. -/
@[scoped simp]
theorem orthSlicePoly_one {d : ℕ} (hd : 3 ≤ d) (x s : ℝ) :
    orthSlicePoly d 1 x s = x := by
  have hpos : 0 < (traceFreePoly (d - 1) 1).eval 1 :=
    traceFreePoly_eval_one_pos (by omega) 1
  apply mul_left_cancel₀ hpos.ne'
  have hd1 : (1 / 2 + 1 : ℕ) = 1 := by norm_num
  have hval : (traceFreePoly (d - 1) 1).eval 1 = 1 := by
    rw [traceFreePoly_def, hd1, Finset.range_one, Finset.sum_singleton, traceFreeCoeff_zero,
      partialMatchings_zero]
    simp
  rw [orthSlicePoly_def, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, hval, one_mul, hd1,
    Finset.range_one, Finset.sum_singleton, traceFreeCoeff_zero, partialMatchings_zero]
  simp

/-- Origin evaluation `orthSlicePoly d k 0 0 = 0` for `3 ≤ d` and `1 ≤ k`. -/
@[scoped simp]
theorem orthSlicePoly_zero_zero_of_pos {d : ℕ} (hd : 3 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    orthSlicePoly d k 0 0 = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hsc := orthSlicePoly_mul_scale hd k 0 0 0
  simp only [mul_zero, sq, zero_pow hk0, zero_mul] at hsc
  exact hsc

/-- Homogenized trace-free symmetric `k`-tensor on `EuclideanSpace ℝ (Fin m)`, avoiding
division-by-zero at `w = 0`: equals `1` at `k = 0`, `0` at `w = 0` for `k ≥ 1`, and
`‖w‖^k * traceFreeTensor k (‖w‖⁻¹ • w) α` for `w ≠ 0`. -/
@[expose] noncomputable def homogTraceFreeTensor {m : ℕ} (k : ℕ) (w : EuclideanSpace ℝ (Fin m))
    (α : Fin k → Fin m) : ℝ :=
  if k = 0 then 1 else if w = 0 then 0 else ‖w‖ ^ k * traceFreeTensor k (‖w‖⁻¹ • w) α

/-- Definitional unfolding of `homogTraceFreeTensor`. -/
theorem homogTraceFreeTensor_def {m : ℕ} (k : ℕ) (w : EuclideanSpace ℝ (Fin m))
    (α : Fin k → Fin m) :
    homogTraceFreeTensor k w α =
      if k = 0 then 1 else if w = 0 then 0 else ‖w‖ ^ k * traceFreeTensor k (‖w‖⁻¹ • w) α := rfl

/-- At degree `0`, `homogTraceFreeTensor` evaluates identically to `1`. -/
@[scoped simp]
theorem homogTraceFreeTensor_zero {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) (α : Fin 0 → Fin m) :
    homogTraceFreeTensor 0 w α = 1 := by
  simp [homogTraceFreeTensor_def]

/-- At the zero vector for `1 ≤ k`, `homogTraceFreeTensor` evaluates to `0`. -/
@[scoped simp]
theorem homogTraceFreeTensor_zero_vec_of_pos {m k : ℕ} (hk : 1 ≤ k) (α : Fin k → Fin m) :
    homogTraceFreeTensor k (0 : EuclideanSpace ℝ (Fin m)) α = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp [homogTraceFreeTensor_def, hk0]

/-- On unit vectors `‖u‖ = 1`, `homogTraceFreeTensor k u` agrees with `traceFreeTensor k u`. -/
theorem homogTraceFreeTensor_of_norm_eq_one {m k : ℕ} {u : EuclideanSpace ℝ (Fin m)}
    (hu : ‖u‖ = 1) (α : Fin k → Fin m) :
    homogTraceFreeTensor k u α = traceFreeTensor k u α := by
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  rw [homogTraceFreeTensor_def]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, traceFreeTensor_def, Nat.zero_div, zero_add, Finset.range_one,
      Finset.sum_singleton, traceFreeCoeff_zero, partialMatchings_zero, Finset.prod_empty,
      Finset.biUnion_empty, Finset.sdiff_empty, one_mul]
    symm
    exact Finset.prod_eq_one fun c _ ↦ Fin.elim0 c
  · simp only [hk, hu0, ↓reduceIte, hu, one_pow, inv_one, one_smul, one_mul]

/-- Inner product of homogenized trace-free `k`-tensors on `EuclideanSpace ℝ (Fin m)` (`1 ≤ m`):
`∑ α, homogTraceFreeTensor k w₁ α * homogTraceFreeTensor k w₂ α` equals the unnormalized
homogenized Gegenbauer polynomial in `⟪w₁, w₂⟫_ℝ` and `‖w₁‖^2 * ‖w₂‖^2`. -/
theorem sum_homogTraceFreeTensor_mul {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin m)) :
    ∑ α : Fin k → Fin m, homogTraceFreeTensor k w₁ α * homogTraceFreeTensor k w₂ α =
      ∑ r ∈ Finset.range (k / 2 + 1),
        traceFreeCoeff m k r *
          ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) *
          ⟪w₁, w₂⟫_ℝ ^ (k - 2 * r) * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) ^ r := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [homogTraceFreeTensor_zero, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_fin, Finset.prod_const, pow_zero, Nat.cast_one, Nat.zero_div,
      zero_add, Finset.range_one, Finset.sum_singleton, traceFreeCoeff_zero, partialMatchings_zero,
      Finset.card_singleton, Nat.mul_zero, Nat.sub_zero, nsmul_eq_mul]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hw1 : w₁ = 0
    · subst hw1
      simp only [homogTraceFreeTensor_zero_vec_of_pos hk1, zero_mul, Finset.sum_const_zero,
        inner_zero_left, norm_zero]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rcases eq_or_ne r 0 with rfl | hr0
      · simp [zero_pow hk0]
      · have h0 : (0 : ℝ) ^ 2 * ‖w₂‖ ^ 2 = 0 := by ring
        rw [h0, zero_pow hr0, mul_zero]
    · by_cases hw2 : w₂ = 0
      · subst hw2
        simp only [homogTraceFreeTensor_zero_vec_of_pos hk1, mul_zero, Finset.sum_const_zero,
          inner_zero_right, norm_zero]
        symm
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rcases eq_or_ne r 0 with rfl | hr0
        · simp [zero_pow hk0]
        · have h0 : ‖w₁‖ ^ 2 * (0 : ℝ) ^ 2 = 0 := by ring
          rw [h0, zero_pow hr0, mul_zero]
      · have hn1 : ‖w₁‖ ≠ 0 := norm_ne_zero_iff.mpr hw1
        have hn2 : ‖w₂‖ ≠ 0 := norm_ne_zero_iff.mpr hw2
        let u₁ : EuclideanSpace ℝ (Fin m) := ‖w₁‖⁻¹ • w₁
        let u₂ : EuclideanSpace ℝ (Fin m) := ‖w₂‖⁻¹ • w₂
        have hu1 : ‖u₁‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn1]
        have hu2 : ‖u₂‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn2]
        have hterm : ∀ α : Fin k → Fin m,
            homogTraceFreeTensor k w₁ α * homogTraceFreeTensor k w₂ α =
              (‖w₁‖ * ‖w₂‖) ^ k * (traceFreeTensor k u₁ α * traceFreeTensor k u₂ α) := fun α ↦ by
          simp only [homogTraceFreeTensor_def, hk0, hw1, hw2, ↓reduceIte, u₁, u₂, mul_pow]
          ring
        rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.mul_sum,
          sum_traceFreeTensor_mul_traceFreeTensor hm hu1 hu2, traceFreePoly_def,
          ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
        have hinner_u : (‖w₁‖ * ‖w₂‖) * ⟪u₁, u₂⟫_ℝ = ⟪w₁, w₂⟫_ℝ := by
          simp only [u₁, u₂, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          calc ‖w₁‖ * ‖w₂‖ * (‖w₂‖⁻¹ * (‖w₁‖⁻¹ * ⟪w₁, w₂⟫_ℝ))
              = (‖w₁‖ * ‖w₁‖⁻¹) * (‖w₂‖ * ‖w₂‖⁻¹) * ⟪w₁, w₂⟫_ℝ := by ring
            _ = ⟪w₁, w₂⟫_ℝ := by rw [mul_inv_cancel₀ hn1, mul_inv_cancel₀ hn2, one_mul, one_mul]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr2 : 2 * r ≤ k := by
          have hlt := Finset.mem_range.mp hr
          omega
        have hpow : (‖w₁‖ * ‖w₂‖) ^ k * ⟪u₁, u₂⟫_ℝ ^ (k - 2 * r) =
            ⟪w₁, w₂⟫_ℝ ^ (k - 2 * r) * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) ^ r := by
          have hk_split : k = (k - 2 * r) + 2 * r := (Nat.sub_add_cancel hr2).symm
          calc (‖w₁‖ * ‖w₂‖) ^ k * ⟪u₁, u₂⟫_ℝ ^ (k - 2 * r)
              = (‖w₁‖ * ‖w₂‖) ^ ((k - 2 * r) + 2 * r) * ⟪u₁, u₂⟫_ℝ ^ (k - 2 * r) := by
                rw [← hk_split]
            _ = ((‖w₁‖ * ‖w₂‖) * ⟪u₁, u₂⟫_ℝ) ^ (k - 2 * r) * (‖w₁‖ * ‖w₂‖) ^ (2 * r) := by
                rw [pow_add, mul_pow]
                ring
            _ = ⟪w₁, w₂⟫_ℝ ^ (k - 2 * r) * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) ^ r := by
                rw [hinner_u, pow_mul]
                ring
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        calc (‖w₁‖ * ‖w₂‖) ^ k * (traceFreeCoeff m k r *
              ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) *
              ⟪u₁, u₂⟫_ℝ ^ (k - 2 * r))
            = traceFreeCoeff m k r *
                ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) *
                ((‖w₁‖ * ‖w₂‖) ^ k * ⟪u₁, u₂⟫_ℝ ^ (k - 2 * r)) := by ring
          _ = traceFreeCoeff m k r *
                ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) *
                ⟪w₁, w₂⟫_ℝ ^ (k - 2 * r) * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) ^ r := by
              rw [hpow]
              ring

/-- The orthogonal complement `(ℝ ∙ x)ᗮ` of a unit vector `x ∈ ℝ^d` has dimension `d - 1`. -/
theorem finrank_orthogonal_span_unit {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    Module.finrank ℝ (Submodule.span ℝ ({x} : Set (EuclideanSpace ℝ (Fin d))))ᗮ = d - 1 := by
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    exact zero_ne_one hx
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    subst h0
    exact hx_ne (Subsingleton.elim x 0)
  refine Submodule.finrank_add_finrank_orthogonal' ?_
  rw [finrank_span_singleton hx_ne, finrank_euclideanSpace_fin]
  omega

/-- Subtracting `⟪x, y⟫_ℝ • x` projects `y` into `(ℝ ∙ x)ᗮ` whenever `‖x‖ = 1`. -/
theorem sub_inner_smul_mem_orthogonal {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) (y : EuclideanSpace ℝ (Fin d)) :
    y - ⟪x, y⟫_ℝ • x ∈ (Submodule.span ℝ ({x} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [inner_sub_right, inner_smul_right, hxx, mul_one, sub_self]

/-- Linear isometric equivalence `(ℝ ∙ x)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1))` induced by an
orthonormal basis of the orthogonal complement of a unit vector `x`. -/
noncomputable def orthComplEquiv {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
    (Submodule.span ℝ ({x} : Set (EuclideanSpace ℝ (Fin d))))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d - 1)) :=
  ((stdOrthonormalBasis ℝ (Submodule.span ℝ ({x} : Set (EuclideanSpace ℝ (Fin d))))ᗮ).reindex
    (finCongr (finrank_orthogonal_span_unit hx))).repr

/-- Definitional unfolding of `orthComplEquiv`. -/
theorem orthComplEquiv_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
    orthComplEquiv x hx =
      ((stdOrthonormalBasis ℝ (Submodule.span ℝ ({x} : Set (EuclideanSpace ℝ (Fin d))))ᗮ).reindex
        (finCongr (finrank_orthogonal_span_unit hx))).repr := by
  rw [orthComplEquiv]

/-- Orthogonal slice projection `y ↦ Φ_x(y - ⟪x, y⟫_ℝ • x) ∈ EuclideanSpace ℝ (Fin (d - 1))`
along a unit vector `x : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def orthSliceProj {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d - 1)) :=
  orthComplEquiv x hx ⟨y - ⟪x, y⟫_ℝ • x, sub_inner_smul_mem_orthogonal hx y⟩

/-- Definitional unfolding of `orthSliceProj`. -/
theorem orthSliceProj_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    orthSliceProj x hx y =
      orthComplEquiv x hx ⟨y - ⟪x, y⟫_ℝ • x, sub_inner_smul_mem_orthogonal hx y⟩ := by
  rw [orthSliceProj]

/-- `orthSliceProj x hx` maps `x` itself to `0`. -/
@[scoped simp]
theorem orthSliceProj_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
    orthSliceProj x hx x = 0 := by
  rw [orthSliceProj_def]
  have hsub : (⟨x - ⟪x, x⟫_ℝ • x, sub_inner_smul_mem_orthogonal hx x⟩ :
      (Submodule.span ℝ ({x} : Set (EuclideanSpace ℝ (Fin d))))ᗮ) = 0 := by
    apply Subtype.ext
    simp [hx]
  rw [hsub, map_zero]

/-- Inner product of slice projections:
`⟪orthSliceProj x hx y, orthSliceProj x hx z⟫_ℝ = ⟪y, z⟫_ℝ - ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ`. -/
theorem inner_orthSliceProj {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    (y z : EuclideanSpace ℝ (Fin d)) :
    ⟪orthSliceProj x hx y, orthSliceProj x hx z⟫_ℝ = ⟪y, z⟫_ℝ - ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ := by
  rw [orthSliceProj_def, orthSliceProj_def, LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm y x, hxx]
  ring

/-- Squared norm of a slice projection: `‖orthSliceProj x hx y‖^2 = ‖y‖^2 - ⟪x, y⟫_ℝ^2`. -/
theorem norm_sq_orthSliceProj {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖orthSliceProj x hx y‖ ^ 2 = ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_orthSliceProj, real_inner_self_eq_norm_sq]
  ring

/-- Squared norm of the slice projection of a unit vector `y`:
`‖orthSliceProj x hx y‖^2 = 1 - ⟪x, y⟫_ℝ^2`. -/
theorem norm_sq_orthSliceProj_of_unit {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = 1) :
    ‖orthSliceProj x hx y‖ ^ 2 = 1 - ⟪x, y⟫_ℝ ^ 2 := by
  rw [norm_sq_orthSliceProj, hy, one_pow]

/-- **Orthogonal-Slice Addition Identity**: for `3 ≤ d` and unit vectors `x, y, z ∈ ℝ^d`,
`orthSlicePoly d k (⟪y, z⟫ - ⟪x, y⟫⟪x, z⟫) ((1 - ⟪x, y⟫^2)(1 - ⟪x, z⟫^2))` factors as a positive
multiple of the Euclidean inner product of `homogTraceFreeTensor k` along `orthSliceProj x hx`. -/
theorem orthSlicePoly_inner_eq_sum_mul {d : ℕ} (hd : 3 ≤ d) (k : ℕ)
    {x y z : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    orthSlicePoly d k (⟪y, z⟫_ℝ - ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ)
        ((1 - ⟪x, y⟫_ℝ ^ 2) * (1 - ⟪x, z⟫_ℝ ^ 2)) =
      ((traceFreePoly (d - 1) k).eval 1)⁻¹ *
        ∑ α : Fin k → Fin (d - 1),
          homogTraceFreeTensor k (orthSliceProj x hx y) α *
            homogTraceFreeTensor k (orthSliceProj x hx z) α := by
  rw [sum_homogTraceFreeTensor_mul (by omega : 1 ≤ d - 1), inner_orthSliceProj,
    norm_sq_orthSliceProj_of_unit x hx hy, norm_sq_orthSliceProj_of_unit x hx hz,
    orthSlicePoly_def]

end OrthSlicePolyAndTensors

/-! ### Three-point zonal kernels and Bachoc--Vallentin PSD theorem -/

section ThreePointZonalKernels

/-- Unsymmetrized Bachoc--Vallentin three-point zonal entry of degree `k` and indices `(i, j)`:
`u^i * v^j * orthSlicePoly d k (w - u * v) ((1 - u^2) * (1 - v^2))`. -/
@[expose] noncomputable def threePointZonal (d k i j : ℕ) (u v w : ℝ) : ℝ :=
  u ^ i * v ^ j * orthSlicePoly d k (w - u * v) ((1 - u ^ 2) * (1 - v ^ 2))

/-- Definitional unfolding of `threePointZonal`. -/
theorem threePointZonal_def (d k i j : ℕ) (u v w : ℝ) :
    threePointZonal d k i j u v w =
      u ^ i * v ^ j * orthSlicePoly d k (w - u * v) ((1 - u ^ 2) * (1 - v ^ 2)) := rfl

/-- Simultaneous transposition of `(i, j)` and swap of `(u, v)` leaves `threePointZonal`
unchanged. -/
theorem threePointZonal_swap12_comm (d k i j : ℕ) (u v w : ℝ) :
    threePointZonal d k j i v u w = threePointZonal d k i j u v w := by
  rw [threePointZonal_def, threePointZonal_def, show w - v * u = w - u * v by ring,
    show (1 - v ^ 2) * (1 - u ^ 2) = (1 - u ^ 2) * (1 - v ^ 2) by ring]
  ring

/-- At `k = 0` (`3 ≤ d`), `threePointZonal d 0 i j u v w = u^i * v^j`. -/
@[scoped simp]
theorem threePointZonal_zero {d : ℕ} (hd : 3 ≤ d) (i j : ℕ) (u v w : ℝ) :
    threePointZonal d 0 i j u v w = u ^ i * v ^ j := by
  rw [threePointZonal_def, orthSlicePoly_zero hd, mul_one]

/-- At `k = 1` (`3 ≤ d`), `threePointZonal d 1 i j u v w = u^i * v^j * (w - u * v)`. -/
@[scoped simp]
theorem threePointZonal_one {d : ℕ} (hd : 3 ≤ d) (i j : ℕ) (u v w : ℝ) :
    threePointZonal d 1 i j u v w = u ^ i * v ^ j * (w - u * v) := by
  rw [threePointZonal_def, orthSlicePoly_one hd]

/-- At `(1, 1, 1)` for `3 ≤ d` and `1 ≤ k`, `threePointZonal` vanishes. -/
theorem threePointZonal_one_one_of_pos {d : ℕ} (hd : 3 ≤ d) {k : ℕ} (hk : 1 ≤ k) (i j : ℕ) :
    threePointZonal d k i j 1 1 1 = 0 := by
  rw [threePointZonal_def, show (1 : ℝ) - 1 * 1 = 0 by ring,
    show (1 - (1 : ℝ) ^ 2) * (1 - 1 ^ 2) = 0 by ring,
    orthSlicePoly_zero_zero_of_pos hd hk, mul_zero]

/-- `S_3`-symmetrized Bachoc--Vallentin three-point zonal matrix entry
`S_k^d(i, j; u, v, w)` obtained by averaging `threePointZonal d k i j` over all six permutations
of `(u, v, w)`. -/
@[expose] noncomputable def symThreePointZonal (d k i j : ℕ) (u v w : ℝ) : ℝ :=
  (threePointZonal d k i j u v w + threePointZonal d k i j v u w +
    threePointZonal d k i j u w v + threePointZonal d k i j w v u +
    threePointZonal d k i j v w u + threePointZonal d k i j w u v) / 6

/-- Definitional unfolding of `symThreePointZonal`. -/
theorem symThreePointZonal_def (d k i j : ℕ) (u v w : ℝ) :
    symThreePointZonal d k i j u v w =
      (threePointZonal d k i j u v w + threePointZonal d k i j v u w +
        threePointZonal d k i j u w v + threePointZonal d k i j w v u +
        threePointZonal d k i j v w u + threePointZonal d k i j w u v) / 6 := rfl

/-- Invariance of `symThreePointZonal` under swapping `u` and `v`. -/
theorem symThreePointZonal_swap12 (d k i j : ℕ) (u v w : ℝ) :
    symThreePointZonal d k i j v u w = symThreePointZonal d k i j u v w := by
  rw [symThreePointZonal_def, symThreePointZonal_def]
  ring

/-- Invariance of `symThreePointZonal` under swapping `v` and `w`. -/
theorem symThreePointZonal_swap23 (d k i j : ℕ) (u v w : ℝ) :
    symThreePointZonal d k i j u w v = symThreePointZonal d k i j u v w := by
  rw [symThreePointZonal_def, symThreePointZonal_def]
  ring

/-- Invariance of `symThreePointZonal` under swapping `u` and `w`. -/
theorem symThreePointZonal_swap13 (d k i j : ℕ) (u v w : ℝ) :
    symThreePointZonal d k i j w v u = symThreePointZonal d k i j u v w := by
  rw [symThreePointZonal_def, symThreePointZonal_def]
  ring

/-- Matrix symmetry of `symThreePointZonal` in the indices `(i, j)`. -/
theorem symThreePointZonal_comm (d k i j : ℕ) (u v w : ℝ) :
    symThreePointZonal d k j i u v w = symThreePointZonal d k i j u v w := by
  rw [symThreePointZonal_def, symThreePointZonal_def,
    threePointZonal_swap12_comm d k i j v u w, threePointZonal_swap12_comm d k i j u v w,
    threePointZonal_swap12_comm d k i j w u v, threePointZonal_swap12_comm d k i j v w u,
    threePointZonal_swap12_comm d k i j w v u, threePointZonal_swap12_comm d k i j u w v]
  ring

/-- Diagonal evaluation `symThreePointZonal d 0 i j 1 1 1 = 1` for `3 ≤ d`. -/
@[scoped simp]
theorem symThreePointZonal_zero_one {d : ℕ} (hd : 3 ≤ d) (i j : ℕ) :
    symThreePointZonal d 0 i j 1 1 1 = 1 := by
  rw [symThreePointZonal_def]
  simp only [threePointZonal_zero hd, one_pow, mul_one]
  norm_num

/-- Diagonal evaluation `symThreePointZonal d k i j 1 1 1 = 0` for `3 ≤ d` and `1 ≤ k`. -/
@[scoped simp]
theorem symThreePointZonal_pos_one_eq_zero {d : ℕ} (hd : 3 ≤ d) {k : ℕ} (hk : 1 ≤ k) (i j : ℕ) :
    symThreePointZonal d k i j 1 1 1 = 0 := by
  rw [symThreePointZonal_def, threePointZonal_one_one_of_pos hd hk]
  norm_num

/-- Degenerate two-point evaluation `symThreePointZonal d 0 i j t t 1 = (t^(i+j) + t^i + t^j)/3`
for `3 ≤ d`. -/
theorem symThreePointZonal_zero_diag_right {d : ℕ} (hd : 3 ≤ d) (i j : ℕ) (t : ℝ) :
    symThreePointZonal d 0 i j t t 1 = (t ^ (i + j) + t ^ i + t ^ j) / 3 := by
  rw [symThreePointZonal_def]
  simp only [threePointZonal_zero hd, pow_add, one_pow]
  ring

/-- Degenerate two-point evaluation `symThreePointZonal d k i j t t 1 = t^(i+j) * (1 - t^2)^k / 3`
for `3 ≤ d` and `1 ≤ k`. -/
theorem symThreePointZonal_pos_diag_right {d : ℕ} (hd : 3 ≤ d) {k : ℕ} (hk : 1 ≤ k)
    (i j : ℕ) (t : ℝ) :
    symThreePointZonal d k i j t t 1 = t ^ (i + j) * (1 - t ^ 2) ^ k / 3 := by
  have htt : threePointZonal d k i j t t 1 = t ^ (i + j) * (1 - t ^ 2) ^ k := by
    rw [threePointZonal_def, show (1 : ℝ) - t * t = 1 - t ^ 2 by ring,
      show (1 - t ^ 2) * (1 - t ^ 2) = (1 - t ^ 2) ^ 2 by ring,
      orthSlicePoly_diag hd k t, pow_add]
  have ht1 : threePointZonal d k i j t 1 t = 0 := by
    rw [threePointZonal_def, show t - t * 1 = (0 : ℝ) by ring,
      show (1 - t ^ 2) * (1 - (1 : ℝ) ^ 2) = 0 by ring,
      orthSlicePoly_zero_zero_of_pos hd hk, mul_zero]
  have h1t : threePointZonal d k i j 1 t t = 0 := by
    rw [threePointZonal_def, show t - 1 * t = (0 : ℝ) by ring,
      show (1 - (1 : ℝ) ^ 2) * (1 - t ^ 2) = 0 by ring,
      orthSlicePoly_zero_zero_of_pos hd hk, mul_zero]
  rw [symThreePointZonal_def, htt, ht1, h1t]
  ring

private theorem sum_comm_double {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem sum_comm_triple {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (v : Finset δ) (f : α → β → γ → δ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d =
      ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c d := by
  have h1 : ∀ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d =
      ∑ d ∈ v, ∑ b ∈ t, ∑ c ∈ u, f a b c d := fun a _ ↦ sum_comm_double t u v (f a)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

private theorem sum_triple_swap23 {d : ℕ} (F : Finset (EuclideanSpace ℝ (Fin d)))
    (H : ℝ → ℝ → ℝ → ℝ) :
    ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, z⟫_ℝ ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ =
      ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [real_inner_comm z y]

private theorem sum_triple_swap12 {d : ℕ} (F : Finset (EuclideanSpace ℝ (Fin d)))
    (H : ℝ → ℝ → ℝ → ℝ) :
    ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ ⟪x, z⟫_ℝ =
      ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  rw [real_inner_comm y x]

/-- Summing `symThreePointZonal` over all ordered triples `(x, y, z) ∈ F^3` agrees with summing
the unsymmetrized kernel `threePointZonal`. -/
theorem sum_triple_symThreePointZonal_eq {d : ℕ} (k i j : ℕ)
    (F : Finset (EuclideanSpace ℝ (Fin d))) :
    ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F,
        symThreePointZonal d k i j ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ =
      ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F,
        threePointZonal d k i j ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ := by
  let H : ℝ → ℝ → ℝ → ℝ := threePointZonal d k i j
  let S : ℝ := ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ
  have h2 : ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, z⟫_ℝ ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ = S :=
    sum_triple_swap23 F H
  have h3 : ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ ⟪x, z⟫_ℝ = S :=
    sum_triple_swap12 F H
  have h5 : ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ ⟪x, y⟫_ℝ = S :=
    (sum_triple_swap23 F (fun a b c ↦ H a c b)).trans h3
  have h6 : ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪y, z⟫_ℝ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ = S :=
    (sum_triple_swap12 F (fun a b c ↦ H b a c)).trans h2
  have h4 : ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪y, z⟫_ℝ ⟪x, z⟫_ℝ ⟪x, y⟫_ℝ = S :=
    (sum_triple_swap23 F (fun a b c ↦ H c a b)).trans h6
  have hexp : ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F,
        symThreePointZonal d k i j ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ =
      ((∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ) +
        (∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, z⟫_ℝ ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ) +
        (∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ ⟪x, z⟫_ℝ) +
        (∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪y, z⟫_ℝ ⟪x, z⟫_ℝ ⟪x, y⟫_ℝ) +
        (∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ ⟪x, y⟫_ℝ) +
        (∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, H ⟪y, z⟫_ℝ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ)) / 6 := by
    simp_rw [symThreePointZonal_def, H, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [hexp, h2, h3, h4, h5, h6]
  change (S + S + S + S + S + S) / 6 = S
  ring

/-- Positive semidefiniteness of the unsymmetrized three-point zonal block against any Cholesky
factor `L : Fin (m + 1) → Fin r → ℝ` on unit vectors in `ℝ^d` (`3 ≤ d`). -/
theorem sum_threePointZonal_cholesky_nonneg {d : ℕ} (hd : 3 ≤ d) (k m r : ℕ)
    (L : Fin (m + 1) → Fin r → ℝ) (F : Finset (EuclideanSpace ℝ (Fin d)))
    (hnorm : ∀ x ∈ F, ‖x‖ = 1) :
    0 ≤ ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (∑ l : Fin r, L i l * L j l) *
        threePointZonal d k i.val j.val ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ := by
  have hpos : 0 < (traceFreePoly (d - 1) k).eval 1 :=
    traceFreePoly_eval_one_pos (by omega) k
  refine Finset.sum_nonneg fun x hxF ↦ ?_
  have hx : ‖x‖ = 1 := hnorm x hxF
  let term (y : EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)) (l : Fin r)
      (α : Fin k → Fin (d - 1)) : ℝ :=
    L i l * ⟪x, y⟫_ℝ ^ i.val * homogTraceFreeTensor k (orthSliceProj x hx y) α
  have hpt : ∀ y ∈ F, ∀ z ∈ F,
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (∑ l : Fin r, L i l * L j l) *
          threePointZonal d k i.val j.val ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ =
      ((traceFreePoly (d - 1) k).eval 1)⁻¹ *
        ∑ l : Fin r, ∑ α : Fin k → Fin (d - 1),
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), term y i l α * term z j l α :=
    fun y hyF z hzF ↦ by
      have hy : ‖y‖ = 1 := hnorm y hyF
      have hz : ‖z‖ = 1 := hnorm z hzF
      have hij : ∀ (i j : Fin (m + 1)),
          (∑ l : Fin r, L i l * L j l) *
              threePointZonal d k i.val j.val ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ =
            ∑ l : Fin r, ∑ α : Fin k → Fin (d - 1),
              ((traceFreePoly (d - 1) k).eval 1)⁻¹ * (term y i l α * term z j l α) :=
        fun i j ↦ by
          rw [threePointZonal_def, orthSlicePoly_inner_eq_sum_mul hd k hx hy hz, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          dsimp only [term]
          ring
      simp_rw [hij]
      rw [sum_comm_double Finset.univ Finset.univ Finset.univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [sum_comm_double Finset.univ Finset.univ Finset.univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hsum_yz : ∑ y ∈ F, ∑ z ∈ F, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (∑ l : Fin r, L i l * L j l) *
          threePointZonal d k i.val j.val ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ =
      ((traceFreePoly (d - 1) k).eval 1)⁻¹ *
        ∑ l : Fin r, ∑ α : Fin k → Fin (d - 1),
          (∑ y ∈ F, ∑ i : Fin (m + 1), term y i l α) ^ 2 := by
    calc _ = ∑ y ∈ F, ∑ z ∈ F, ((traceFreePoly (d - 1) k).eval 1)⁻¹ *
            ∑ l : Fin r, ∑ α : Fin k → Fin (d - 1),
              ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), term y i l α * term z j l α :=
          Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ hpt y hy z hz
      _ = ((traceFreePoly (d - 1) k).eval 1)⁻¹ *
            ∑ l : Fin r, ∑ α : Fin k → Fin (d - 1),
              ∑ y ∈ F, ∑ z ∈ F, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                term y i l α * term z j l α := by
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [sum_comm_double F F Finset.univ]
          exact Finset.sum_congr rfl fun l _ ↦ sum_comm_double F F Finset.univ _
      _ = ((traceFreePoly (d - 1) k).eval 1)⁻¹ *
            ∑ l : Fin r, ∑ α : Fin k → Fin (d - 1),
              (∑ y ∈ F, ∑ i : Fin (m + 1), term y i l α) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum_yz]
  exact mul_nonneg (inv_nonneg.mpr hpos.le)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Bachoc--Vallentin Three-Point Positive-Semidefiniteness Theorem**: for `3 ≤ d`, any degree
`k : ℕ`, any block size `m + 1`, any Cholesky factor `L : Fin (m + 1) → Fin r → ℝ`, and any finite
set `F` of unit vectors in `ℝ^d`, the triple sum of `(L L^T) • S_k^d` over `F^3` is nonnegative. -/
theorem sum_symThreePointZonal_cholesky_nonneg {d : ℕ} (hd : 3 ≤ d) (k m r : ℕ)
    (L : Fin (m + 1) → Fin r → ℝ) (F : Finset (EuclideanSpace ℝ (Fin d)))
    (hnorm : ∀ x ∈ F, ‖x‖ = 1) :
    0 ≤ ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (∑ l : Fin r, L i l * L j l) *
        symThreePointZonal d k i.val j.val ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ := by
  have hswap : ∀ (G : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ),
      ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (∑ l : Fin r, L i l * L j l) * G i.val j.val ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (∑ l : Fin r, L i l * L j l) *
            ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, G i.val j.val ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ := fun G ↦ by
    rw [sum_comm_triple F F F Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm_triple F F F Finset.univ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  have heq : ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (∑ l : Fin r, L i l * L j l) *
          symThreePointZonal d k i.val j.val ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ =
      ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (∑ l : Fin r, L i l * L j l) *
          threePointZonal d k i.val j.val ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ := by
    rw [hswap (symThreePointZonal d k), hswap (threePointZonal d k)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_triple_symThreePointZonal_eq]
  rw [heq]
  exact sum_threePointZonal_cholesky_nonneg hd k m r L F hnorm

end ThreePointZonalKernels

/-! ### Bachoc--Vallentin three-point SDP upper bounds and specializations -/

section ThreePointSdpBound

/-- Two-point positive-degree normalized Gegenbauer combination
`g(t) = ∑_{k < M} a_k P_{k+1}^{(d)}(t)`. -/
@[expose] noncomputable def twoPointZonalSum (d M : ℕ) (a : Fin M → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin M, a k * (normalizedTraceFreePoly d (k.val + 1)).eval t

/-- Definitional unfolding of `twoPointZonalSum`. -/
theorem twoPointZonalSum_def (d M : ℕ) (a : Fin M → ℝ) (t : ℝ) :
    twoPointZonalSum d M a t =
      ∑ k : Fin M, a k * (normalizedTraceFreePoly d (k.val + 1)).eval t := rfl

/-- At `M = 0`, `twoPointZonalSum` vanishes identically. -/
@[scoped simp]
theorem twoPointZonalSum_zero_deg (d : ℕ) (a : Fin 0 → ℝ) (t : ℝ) :
    twoPointZonalSum d 0 a t = 0 := by
  simp [twoPointZonalSum_def]

/-- Evaluation `twoPointZonalSum d M a 1 = ∑ k, a k` for `2 ≤ d`. -/
theorem twoPointZonalSum_eval_one {d : ℕ} (hd : 2 ≤ d) (M : ℕ) (a : Fin M → ℝ) :
    twoPointZonalSum d M a 1 = ∑ k : Fin M, a k := by
  rw [twoPointZonalSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos := traceFreePoly_eval_one_pos hd (k.val + 1)
  rw [normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    inv_mul_cancel₀ hpos.ne', mul_one]

/-- Three-point Cholesky-factored zonal polynomial combination
`Φ(u, v, w) = ∑_{k=0}^D ∑_{i, j < D + 1 - k} (L_k L_k^T)_{i, j} S_k^d(i, j; u, v, w)`. -/
@[expose] noncomputable def threePointCholeskySum (d D : ℕ)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ)
    (u v w : ℝ) : ℝ :=
  ∑ k : Fin (D + 1), ∑ i : Fin (D + 1 - k.val), ∑ j : Fin (D + 1 - k.val),
    (∑ l : Fin (D + 1 - k.val), L k i l * L k j l) *
      symThreePointZonal d k.val i.val j.val u v w

/-- Definitional unfolding of `threePointCholeskySum`. -/
theorem threePointCholeskySum_def (d D : ℕ)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ) (u v w : ℝ) :
    threePointCholeskySum d D L u v w =
      ∑ k : Fin (D + 1), ∑ i : Fin (D + 1 - k.val), ∑ j : Fin (D + 1 - k.val),
        (∑ l : Fin (D + 1 - k.val), L k i l * L k j l) *
          symThreePointZonal d k.val i.val j.val u v w := rfl

/-- At `L = 0`, `threePointCholeskySum` vanishes identically. -/
@[scoped simp]
theorem threePointCholeskySum_zero_factor (d D : ℕ) (u v w : ℝ) :
    threePointCholeskySum d D 0 u v w = 0 := by
  simp [threePointCholeskySum_def]

/-- `S_3`-invariance of `threePointCholeskySum` under swapping `u` and `v`. -/
theorem threePointCholeskySum_swap12 (d D : ℕ)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ) (u v w : ℝ) :
    threePointCholeskySum d D L v u w = threePointCholeskySum d D L u v w := by
  simp only [threePointCholeskySum_def, symThreePointZonal_swap12]

/-- `S_3`-invariance of `threePointCholeskySum` under swapping `v` and `w`. -/
theorem threePointCholeskySum_swap23 (d D : ℕ)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ) (u v w : ℝ) :
    threePointCholeskySum d D L u w v = threePointCholeskySum d D L u v w := by
  simp only [threePointCholeskySum_def, symThreePointZonal_swap23]

/-- `S_3`-invariance of `threePointCholeskySum` under swapping `u` and `w`. -/
theorem threePointCholeskySum_swap13 (d D : ℕ)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ) (u v w : ℝ) :
    threePointCholeskySum d D L w v u = threePointCholeskySum d D L u v w := by
  simp only [threePointCholeskySum_def, symThreePointZonal_swap13]

/-- Diagonal evaluation of `threePointCholeskySum` at `(1, 1, 1)` for `3 ≤ d`: only the `k = 0`
block contributes, yielding a sum of squares `∑ l, (∑ i, L 0 i l)^2`. -/
theorem threePointCholeskySum_one_one_one_eq {d : ℕ} (hd : 3 ≤ d) (D : ℕ)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ) :
    threePointCholeskySum d D L 1 1 1 =
      ∑ l : Fin (D + 1), (∑ i : Fin (D + 1), L 0 i l) ^ 2 := by
  rw [threePointCholeskySum_def, Fin.sum_univ_succ]
  have htail : ∑ k : Fin D, ∑ i : Fin (D + 1 - k.succ.val), ∑ j : Fin (D + 1 - k.succ.val),
        (∑ l : Fin (D + 1 - k.succ.val), L k.succ i l * L k.succ j l) *
          symThreePointZonal d k.succ.val i.val j.val 1 1 1 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hk1 : 1 ≤ k.succ.val := by simp
      rw [symThreePointZonal_pos_one_eq_zero hd hk1, mul_zero]
  rw [htail, add_zero]
  change (∑ i : Fin (D + 1), ∑ j : Fin (D + 1),
      (∑ l : Fin (D + 1), L 0 i l * L 0 j l) * symThreePointZonal d 0 i.val j.val 1 1 1) =
    ∑ l : Fin (D + 1), (∑ i : Fin (D + 1), L 0 i l) ^ 2
  simp only [symThreePointZonal_zero_one hd, mul_one]
  rw [sum_comm_double Finset.univ Finset.univ Finset.univ]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Nonnegativity of `threePointCholeskySum d D L 1 1 1` for `3 ≤ d`. -/
theorem threePointCholeskySum_one_one_one_nonneg {d : ℕ} (hd : 3 ≤ d) (D : ℕ)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ) :
    0 ≤ threePointCholeskySum d D L 1 1 1 := by
  rw [threePointCholeskySum_one_one_one_eq hd]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Triple sum of `threePointCholeskySum` over any finite set of unit vectors in `ℝ^d` (`3 ≤ d`)
is nonnegative. -/
theorem sum_threePointCholeskySum_nonneg {d : ℕ} (hd : 3 ≤ d) (D : ℕ)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ)
    (F : Finset (EuclideanSpace ℝ (Fin d))) (hnorm : ∀ x ∈ F, ‖x‖ = 1) :
    0 ≤ ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F,
      threePointCholeskySum d D L ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ := by
  simp only [threePointCholeskySum_def]
  rw [sum_comm_triple F F F Finset.univ]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hm : (D - k.val) + 1 = D + 1 - k.val := by omega
  let e : Fin ((D - k.val) + 1) ≃ Fin (D + 1 - k.val) := finCongr hm
  let L' : Fin ((D - k.val) + 1) → Fin (D + 1 - k.val) → ℝ := fun i l ↦ L k (e i) l
  have hnonneg := sum_symThreePointZonal_cholesky_nonneg hd k.val (D - k.val)
    (D + 1 - k.val) L' F hnorm
  refine hnonneg.trans_eq ?_
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  let f (i j : Fin (D + 1 - k.val)) : ℝ :=
    (∑ l : Fin (D + 1 - k.val), L k i l * L k j l) *
      symThreePointZonal d k.val i.val j.val ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ
  change (∑ i : Fin ((D - k.val) + 1), ∑ j : Fin ((D - k.val) + 1), f (e i) (e j)) =
    ∑ i : Fin (D + 1 - k.val), ∑ j : Fin (D + 1 - k.val), f i j
  rw [Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp e (f (e i))]
  exact Equiv.sum_comp e (fun i ↦ ∑ j : Fin (D + 1 - k.val), f i j)

/-- **General Bachoc--Vallentin Three-Point SDP Spherical-Code Upper Bound**: for `3 ≤ d`, any
cutoff `c : ℝ`, nonnegative two-point weights `a : Fin M → ℝ`, and Cholesky factors `L`, if
`twoPointZonalSum d M a t + 3 * threePointCholeskySum d D L t t 1 ≤ -1` on `[-1, c]` and
`threePointCholeskySum d D L u v w ≤ 0` on `IsInThreePointDomain c`, then every finite unit
spherical code `F ⊆ S^{d-1}` with pairwise inner products `≤ c` satisfies
`(F.card : ℝ) ≤ 1 + (∑ k, a k) + threePointCholeskySum d D L 1 1 1`. -/
theorem card_le_of_threePoint_sdp_c {d M D : ℕ} (hd : 3 ≤ d) (c : ℝ)
    (a : Fin M → ℝ) (ha : ∀ k, 0 ≤ a k)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ)
    (h2 : ∀ t ∈ Set.Icc (-1 : ℝ) c,
      twoPointZonalSum d M a t + 3 * threePointCholeskySum d D L t t 1 ≤ -1)
    (h3 : ∀ u v w : ℝ, IsInThreePointDomain c u v w → threePointCholeskySum d D L u v w ≤ 0)
    (F : Finset (EuclideanSpace ℝ (Fin d))) (hnorm : ∀ x ∈ F, ‖x‖ = 1)
    (hinner : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ⟪x, y⟫_ℝ ≤ c) :
    (F.card : ℝ) ≤ 1 + (∑ k : Fin M, a k) + threePointCholeskySum d D L 1 1 1 := by
  let g : ℝ → ℝ := twoPointZonalSum d M a
  let Φ : ℝ → ℝ → ℝ → ℝ := threePointCholeskySum d D L
  by_cases hF : F.card = 0
  · rw [hF, Nat.cast_zero]
    have ha_sum : 0 ≤ ∑ k : Fin M, a k := Finset.sum_nonneg fun k _ ↦ ha k
    have hΦ1 : 0 ≤ Φ 1 1 1 := threePointCholeskySum_one_one_one_nonneg hd D L
    linarith
  · have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF)
    have hg_nonneg : 0 ≤ ∑ x ∈ F, ∑ y ∈ F, g ⟪x, y⟫_ℝ := by
      simp only [g, twoPointZonalSum_def]
      rw [sum_comm_double F F Finset.univ]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      simp_rw [← Finset.mul_sum]
      refine mul_nonneg (ha k) ?_
      simpa using sum_normalizedTraceFreePoly_nonneg (by omega : 2 ≤ d) (k.val + 1) F
        (fun _ ↦ 1) id hnorm
    have htwo_split : ∑ x ∈ F, ∑ y ∈ F, g ⟪x, y⟫_ℝ =
        (F.card : ℝ) * (∑ k : Fin M, a k) + ∑ x ∈ F, ∑ y ∈ F.erase x, g ⟪x, y⟫_ℝ := by
      have hrow : ∀ x ∈ F, ∑ y ∈ F, g ⟪x, y⟫_ℝ =
          (∑ k : Fin M, a k) + ∑ y ∈ F.erase x, g ⟪x, y⟫_ℝ := fun x hx ↦ by
        rw [← Finset.add_sum_erase F _ hx, real_inner_self_eq_norm_sq, hnorm x hx, one_pow,
          show g 1 = ∑ k : Fin M, a k from twoPointZonalSum_eval_one (by omega) M a]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hΦ_nonneg : 0 ≤ ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, Φ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ :=
      sum_threePointCholeskySum_nonneg hd D L F hnorm
    have hΦ_upper : ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, Φ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ ≤
        (F.card : ℝ) * Φ 1 1 1 +
          ∑ x ∈ F, ∑ y ∈ F.erase x, 3 * Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1 := by
      have hrow_x : ∀ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, Φ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ ≤
          Φ 1 1 1 + ∑ y ∈ F.erase x, 3 * Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1 := fun x hx ↦ by
        have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm x hx, one_pow]
        rw [← Finset.add_sum_erase F (fun y ↦ ∑ z ∈ F, Φ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ) hx,
          ← Finset.add_sum_erase F (fun z ↦ Φ ⟪x, x⟫_ℝ ⟪x, z⟫_ℝ ⟪x, z⟫_ℝ) hx, hxx]
        have h1tt : ∀ y ∈ F.erase x, Φ 1 ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ = Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1 :=
          fun y _ ↦ threePointCholeskySum_swap13 d D L ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1
        rw [Finset.sum_congr rfl h1tt]
        have hrest : ∑ y ∈ F.erase x, ∑ z ∈ F, Φ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ ≤
            ∑ y ∈ F.erase x, 2 * Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1 :=
          Finset.sum_le_sum fun y hy ↦ by
            have hyF := Finset.mem_of_mem_erase hy
            have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
            have hyy : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm y hyF, one_pow]
            rw [← Finset.add_sum_erase F (fun z ↦ Φ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ) hx,
              ← Finset.add_sum_erase (F.erase x) (fun z ↦ Φ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ) hy,
              hxx, hyy, real_inner_comm x y,
              show Φ ⟪x, y⟫_ℝ 1 ⟪x, y⟫_ℝ = Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1 from
                threePointCholeskySum_swap23 d D L ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1]
            have hdist_le : ∑ z ∈ (F.erase x).erase y, Φ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ ≤ 0 :=
              Finset.sum_nonpos fun z hz ↦ by
                have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
                have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
                have hzF : z ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
                exact h3 ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ
                  (isInThreePointDomain_of_unitSphere F hnorm hinner hx hyF hzF
                    hyx.symm hzx.symm hzy.symm)
            linarith
        have hcomb : (∑ y ∈ F.erase x, Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1) +
              (∑ y ∈ F.erase x, 2 * Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1) =
            ∑ y ∈ F.erase x, 3 * Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        linarith
      calc ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F, Φ ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ
          ≤ ∑ x ∈ F, (Φ 1 1 1 + ∑ y ∈ F.erase x, 3 * Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1) :=
            Finset.sum_le_sum hrow_x
        _ = (F.card : ℝ) * Φ 1 1 1 +
              ∑ x ∈ F, ∑ y ∈ F.erase x, 3 * Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hoff_card : ∑ x ∈ F, ∑ y ∈ F.erase x, (1 : ℝ) = (F.card : ℝ) ^ 2 - (F.card : ℝ) := by
      have hrow1 : ∀ x ∈ F, (1 : ℝ) + ∑ y ∈ F.erase x, (1 : ℝ) = (F.card : ℝ) := fun x hx ↦ by
        have h := Finset.add_sum_erase F (fun _ ↦ (1 : ℝ)) hx
        conv at h =>
          rhs
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact h
      have hsum1 : ∑ x ∈ F, ((1 : ℝ) + ∑ y ∈ F.erase x, (1 : ℝ)) = (F.card : ℝ) ^ 2 := by
        rw [Finset.sum_congr rfl hrow1, Finset.sum_const, nsmul_eq_mul, sq]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum1
      linarith
    have hoff_le : ∑ x ∈ F, ∑ y ∈ F.erase x,
        ((1 : ℝ) + g ⟪x, y⟫_ℝ + 3 * Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1) ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦ Finset.sum_nonpos fun y hy ↦ by
        have hyF := Finset.mem_of_mem_erase hy
        have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        have ht : ⟪x, y⟫_ℝ ∈ Set.Icc (-1 : ℝ) c :=
          ⟨neg_one_le_inner_of_unit (hnorm x hx) (hnorm y hyF), hinner x hx y hyF hxy⟩
        have hle := h2 ⟪x, y⟫_ℝ ht
        dsimp only [g, Φ]
        linarith
    have hoff_expand : ∑ x ∈ F, ∑ y ∈ F.erase x,
          ((1 : ℝ) + g ⟪x, y⟫_ℝ + 3 * Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1) =
        ((F.card : ℝ) ^ 2 - (F.card : ℝ)) +
          (∑ x ∈ F, ∑ y ∈ F.erase x, g ⟪x, y⟫_ℝ) +
          (∑ x ∈ F, ∑ y ∈ F.erase x, 3 * Φ ⟪x, y⟫_ℝ ⟪x, y⟫_ℝ 1) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hoff_card]
    have hmul : (F.card : ℝ) ^ 2 ≤
        (F.card : ℝ) * (1 + (∑ k : Fin M, a k) + Φ 1 1 1) := by
      linarith [hg_nonneg, htwo_split, hΦ_nonneg, hΦ_upper, hoff_le, hoff_expand]
    nlinarith

/-- **Bachoc--Vallentin Three-Point SDP Kissing-Code Upper Bound**: specialization of
`card_le_of_threePoint_sdp_c` to unit-sphere kissing codes (`c = 1 / 2`) in `ℝ^d` (`3 ≤ d`). -/
theorem card_le_of_threePoint_sdp {d M D : ℕ} (hd : 3 ≤ d)
    (a : Fin M → ℝ) (ha : ∀ k, 0 ≤ a k)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ)
    (h2 : ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2),
      twoPointZonalSum d M a t + 3 * threePointCholeskySum d D L t t 1 ≤ -1)
    (h3 : ∀ u v w : ℝ,
      IsInThreePointDomain (1 / 2) u v w → threePointCholeskySum d D L u v w ≤ 0)
    (F : Finset (EuclideanSpace ℝ (Fin d))) (hnorm : ∀ x ∈ F, ‖x‖ = 1)
    (hinner : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ⟪x, y⟫_ℝ ≤ 1 / 2) :
    (F.card : ℝ) ≤ 1 + (∑ k : Fin M, a k) + threePointCholeskySum d D L 1 1 1 :=
  card_le_of_threePoint_sdp_c hd (1 / 2) a ha L h2 h3 F hnorm hinner

/-- **Bachoc--Vallentin Three-Point SDP Kissing-Number Upper Bound**: if `3 ≤ d`, nonnegative
weights `a : Fin M → ℝ` and Cholesky factors `L` satisfy the two-point and three-point SDP
inequalities at `c = 1 / 2`, and `1 + (∑ k, a k) + threePointCholeskySum d D L 1 1 1 < N + 1`,
then `kissingNumber d ≤ N`. -/
theorem kissingNumber_le_of_threePoint_sdp {d M D N : ℕ} (hd : 3 ≤ d)
    (a : Fin M → ℝ) (ha : ∀ k, 0 ≤ a k)
    (L : (k : Fin (D + 1)) → Fin (D + 1 - k.val) → Fin (D + 1 - k.val) → ℝ)
    (h2 : ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2),
      twoPointZonalSum d M a t + 3 * threePointCholeskySum d D L t t 1 ≤ -1)
    (h3 : ∀ u v w : ℝ,
      IsInThreePointDomain (1 / 2) u v w → threePointCholeskySum d D L u v w ≤ 0)
    (hbound : 1 + (∑ k : Fin M, a k) + threePointCholeskySum d D L 1 1 1 < (N : ℝ) + 1) :
    kissingNumber d ≤ N := by
  refine kissingNumber_le_of_unitSphere fun F hnorm hinner ↦ ?_
  have hcard := card_le_of_threePoint_sdp hd a ha L h2 h3 F hnorm hinner
  have hlt : (F.card : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    push_cast
    exact hcard.trans_lt hbound
  have hlt_nat : F.card < N + 1 := Nat.cast_lt.mp hlt
  omega

/-- Setting `L = 0` in `card_le_of_threePoint_sdp` recovers Delsarte's two-point linear
programming upper bound `(F.card : ℝ) ≤ 1 + ∑ k, a k`. -/
theorem card_le_of_twoPoint_via_threePoint_sdp {d M : ℕ} (hd : 3 ≤ d)
    (a : Fin M → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2), twoPointZonalSum d M a t ≤ -1)
    (F : Finset (EuclideanSpace ℝ (Fin d))) (hnorm : ∀ x ∈ F, ‖x‖ = 1)
    (hinner : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ⟪x, y⟫_ℝ ≤ 1 / 2) :
    (F.card : ℝ) ≤ 1 + ∑ k : Fin M, a k := by
  have h := card_le_of_threePoint_sdp (D := 0) hd a ha 0
    (fun t ht ↦ by
      simp only [threePointCholeskySum_zero_factor, mul_zero, add_zero]
      exact hg t ht)
    (fun _ _ _ _ ↦ by simp only [threePointCholeskySum_zero_factor, le_refl])
    F hnorm hinner
  simpa only [threePointCholeskySum_zero_factor, add_zero] using h

private theorem traceFreePoly_eval_factorial (d k : ℕ) (t : ℝ) :
    (traceFreePoly d k).eval t = ∑ r ∈ Finset.range (k / 2 + 1),
      traceFreeCoeff d k r * ((Nat.factorial k : ℝ) /
        ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ)) * t ^ (k - 2 * r) := by
  rw [traceFreePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : 2 * r ≤ (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hlt := Finset.mem_range.mp hr
    omega
  have hmul := mul_card_partialMatchings r (Finset.univ : Finset (Fin k)) hr_le
  rw [Finset.card_univ, Fintype.card_fin] at hmul
  have hmul_r : ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) *
      ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) = (Nat.factorial k : ℝ) := by
    exact_mod_cast hmul
  have hcard : ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) =
      (Nat.factorial k : ℝ) / ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) :=
    eq_div_of_mul_eq (by positivity) (by linarith)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hcard]

/-- Concrete specialization of `kissingNumber_le_of_threePoint_sdp` at `d = 8, M = 6, L = 0`,
recovering the sharp Odlyzko--Sloane / Levenshtein upper bound `kissingNumber 8 ≤ 240`. -/
theorem kissingNumber_eight_le_via_threePoint_sdp : kissingNumber 8 ≤ 240 := by
  let a : Fin 6 → ℝ := ![8, 25, 52, 133 / 2, 60, 55 / 2]
  refine kissingNumber_le_of_threePoint_sdp (d := 8) (M := 6) (D := 0) (N := 240) (by norm_num)
    a (fun k ↦ by
      fin_cases k
      · norm_num [a]
      · norm_num [a]
      · norm_num [a]
      · norm_num [a]
      · norm_num [a]
      · norm_num [a])
    0
    (fun t ht ↦ ?_)
    (fun _ _ _ _ ↦ by simp only [threePointCholeskySum_zero_factor, le_refl])
    (by
      rw [Fin.sum_univ_six, threePointCholeskySum_zero_factor]
      norm_num [a])
  simp only [threePointCholeskySum_zero_factor, mul_zero, add_zero, twoPointZonalSum_def]
  have hid : 1 + ∑ k : Fin 6, a k * (normalizedTraceFreePoly 8 (k.val + 1)).eval t =
      (320 / 3 : ℝ) * (t + 1) * (t + 1 / 2) ^ 2 * t ^ 2 * (t - 1 / 2) := by
    rw [Fin.sum_univ_six]
    simp only [normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
      traceFreePoly_eval_factorial, traceFreeCoeff_def, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, Nat.reduceAdd, Nat.reduceDiv, a]
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
    ring
  have hprod : (320 / 3 : ℝ) * (t + 1) * (t + 1 / 2) ^ 2 * t ^ 2 * (t - 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.1])) (sq_nonneg _))
        (sq_nonneg _))
      (by linarith [ht.2])
  linarith

/-- Pure three-point (`M = 0`, `L ≠ 0`) sharp simplex bound via `card_le_of_threePoint_sdp_c`:
in any dimension `3 ≤ d`, every finite unit spherical code `F ⊆ S^{d-1}` with pairwise inner
products at most `-1 / 2` has cardinality at most `3`, proved using nonzero Cholesky blocks at
`k = 0` and `k = 1` with zero two-point Gegenbauer weights. -/
theorem card_le_three_of_inner_le_neg_half_via_threePoint_sdp {d : ℕ} (hd : 3 ≤ d)
    (F : Finset (EuclideanSpace ℝ (Fin d))) (hnorm : ∀ x ∈ F, ‖x‖ = 1)
    (hinner : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ⟪x, y⟫_ℝ ≤ -1 / 2) :
    F.card ≤ 3 := by
  let L : (k : Fin 2) → Fin (2 - k.val) → Fin (2 - k.val) → ℝ := fun k ↦
    match k with
    | ⟨0, _⟩ => fun i l ↦ if l.val = 0 then (if i.val = 0 then 1 / 5 else 7 / 5) else 0
    | ⟨1, _⟩ => fun _ _ ↦ 3 / 5
  have hΦ_eval : ∀ u v w : ℝ,
      threePointCholeskySum d 1 L u v w =
        ((1 / 5 + 7 / 5 * u) * (1 / 5 + 7 / 5 * v) +
          (1 / 5 + 7 / 5 * u) * (1 / 5 + 7 / 5 * w) +
          (1 / 5 + 7 / 5 * v) * (1 / 5 + 7 / 5 * w)) / 3 +
          (9 / 25) * ((u + v + w - u * v - u * w - v * w) / 3) := fun u v w ↦ by
    rw [threePointCholeskySum_def, Fin.sum_univ_two]
    change (∑ i : Fin 2, ∑ j : Fin 2,
          (∑ l : Fin 2, L ⟨0, by omega⟩ i l * L ⟨0, by omega⟩ j l) *
            symThreePointZonal d 0 i.val j.val u v w) +
        (∑ i : Fin 1, ∑ j : Fin 1,
          (∑ l : Fin 1, L ⟨1, by omega⟩ i l * L ⟨1, by omega⟩ j l) *
            symThreePointZonal d 1 i.val j.val u v w) = _
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Fin.val_one, L,
      symThreePointZonal_def, threePointZonal_zero hd, threePointZonal_one hd, pow_zero, pow_one]
    norm_num
    ring
  have hcard := card_le_of_threePoint_sdp_c (d := d) (M := 0) (D := 1) hd (-1 / 2)
    Fin.elim0 (fun k ↦ Fin.elim0 k) L
    (fun t ht ↦ by
      rw [twoPointZonalSum_zero_deg, zero_add, hΦ_eval t t 1]
      have hfac : 0 ≤ (t + 1) * (-1 / 2 - t) :=
        mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
      nlinarith [ht.1, ht.2, hfac])
    (fun u v w hdom ↦ by
      rcases isInThreePointDomain_neg_half_iff.mp hdom with ⟨rfl, rfl, rfl⟩
      rw [hΦ_eval]
      norm_num)
    F hnorm hinner
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hΦ_eval 1 1 1] at hcard
  have h89 : (89 / 25 : ℝ) < ((4 : ℕ) : ℝ) := by norm_num
  have hcard_num : (F.card : ℝ) ≤ 89 / 25 := by linarith
  have hlt_nat : F.card < 4 := Nat.cast_lt.mp (hcard_num.trans_lt h89)
  omega

end ThreePointSdpBound

end EuclideanGeometry.ThreePointZonal
