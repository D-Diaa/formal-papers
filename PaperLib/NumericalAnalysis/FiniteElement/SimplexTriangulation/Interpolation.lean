module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexTriangulation.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.CompletePartialOrder

/-!
# Quantitative Interpolation Estimates, Trimmed Simplices, and Grid Extension

Establishes all five quantitative finite-element estimates (`\ell^\infty` stability, $C^1$ and
Lipschitz approximation error, Lipschitz/derivative stability, secant/derivative error, and the
inverse inequality) for `kuhnInterp` both elementwise on each `kuhnSimplexCell` and globally on
`stdSimplexSet`, transfers the triangulation and all five estimates via `simplexHomothety` to
trimmed interior simplices `trimmedSimplexSet`, constructs the nearest-node grid extension operator
`gridExtension`, and provides concrete witnesses.

## Main declarations

- **Quantitative estimates on `stdSimplexSet` and `kuhnSimplexCell`**:
  `norm_kuhnInterp_le_on_cell`, `norm_kuhnInterp_le`,
  `norm_kuhnInterp_sub_le_of_linear_approx_on_cell`,
  `norm_sub_sub_linear_le_of_hasFDerivWithinAt`,
  `norm_kuhnInterp_sub_le_of_fderiv_modulus_on_cell`,
  `norm_kuhnInterp_sub_le_of_lipschitzOn_on_cell`,
  `norm_kuhnInterp_sub_kuhnInterp_le_of_lipschitzOn_on_cell`,
  `norm_kuhnInterp_sub_kuhnInterp_le_of_lipschitzOn`,
  `norm_kuhnInterp_error_sub_le_of_linear_approx_on_cell`,
  `norm_kuhnInterp_error_sub_le_of_fderiv_modulus_on_cell`,
  `norm_kuhnInterp_sub_kuhnInterp_le_inv_on_cell`, `norm_kuhnInterp_sub_kuhnInterp_le_inv`,
  `continuousOn_kuhnInterp`.
- **Trimmed-simplex triangulation & interpolant**: `trimmedKuhnNode`, `trimmedKuhnCell`,
  `trimmedMeshSize`, `diam_trimmedKuhnCell_le`, `trimmedKuhnInterp`,
  `trimmedKuhnInterp_trimmedKuhnNode`, `continuousOn_trimmedKuhnInterp`,
  `norm_trimmedKuhnInterp_le_on_cell`, `norm_trimmedKuhnInterp_le`,
  `norm_trimmedKuhnInterp_sub_le_of_linear_approx_on_cell`,
  `norm_trimmedKuhnInterp_sub_le_of_fderiv_modulus_on_cell`,
  `norm_trimmedKuhnInterp_sub_le_of_lipschitzOn_on_cell`,
  `norm_trimmedKuhnInterp_sub_trimmedKuhnInterp_le_of_lipschitzOn_on_cell`,
  `norm_trimmedKuhnInterp_sub_trimmedKuhnInterp_le_of_lipschitzOn`,
  `norm_trimmedKuhnInterp_error_sub_le_of_linear_approx_on_cell`,
  `norm_trimmedKuhnInterp_error_sub_le_of_fderiv_modulus_on_cell`,
  `norm_trimmedKuhnInterp_sub_trimmedKuhnInterp_le_inv_on_cell`,
  `norm_trimmedKuhnInterp_sub_trimmedKuhnInterp_le_inv`.
- **Nearest-node grid extension**: `nearestGridNode`, `nearestGridNode_mem`,
  `nearestGridNode_of_mem`, `norm_kuhnNode_nearestGridNode_sub_le`, `gridExtension`,
  `gridExtension_of_mem`, `norm_gridExtension_le`, `norm_trimmedKuhnInterp_gridExtension_le`.
- **Nontrivial witnesses**: `kuhnInterp_witness_dim_one_res_two`,
  `exists_notMem_stdSimplexSet_dim_one`.
-/

@[expose] public section

namespace FiniteElement

open Set
open scoped NNReal

/-! ### 1. Quantitative Estimates and Continuity for `kuhnInterp` -/

section KuhnInterpolantEstimates

/-- Estimate 1 (cell-local $\ell^\infty$ stability): `‖kuhnInterp m J hJ g μ‖ ≤ M` on any cell
whose vertex values have norm at most `M`. -/
theorem norm_kuhnInterp_le_on_cell {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : CumulativeGridPoint m J → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {M : ℝ} (hM : ∀ k : Fin (m + 1), ‖g (gridKuhnVertex h k)‖ ≤ M)
    {μ : EuclideanSpace ℝ (Fin (m + 1))} (hμ : μ ∈ kuhnSimplexCell m J h) :
    ‖kuhnInterp m J hJ g μ‖ ≤ M := by
  obtain ⟨w, hw0, hw1, hsum⟩ := (mem_kuhnSimplexCell_iff h).mp hμ
  rw [kuhnInterp_eq_sum_of_barycentric hJ g h hw0 hw1 hsum]
  refine ((norm_sum_le _ _).trans <|
    Finset.sum_le_sum (g := fun k ↦ w k * M) fun k _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hw1, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (hw0 k)]
  exact mul_le_mul_of_nonneg_left (hM k) (hw0 k)

/-- Estimate 1 (global $\ell^\infty$ stability on `stdSimplexSet m`). -/
theorem norm_kuhnInterp_le {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : CumulativeGridPoint m J → E) {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M)
    {μ : EuclideanSpace ℝ (Fin (m + 1))} (hμ : μ ∈ stdSimplexSet m) :
    ‖kuhnInterp m J hJ g μ‖ ≤ M := by
  obtain ⟨b, π, h, w, hw0, hw1, hsum⟩ := exists_kuhnSimplex_barycentric hJ hμ
  exact norm_kuhnInterp_le_on_cell hJ g h (fun _ ↦ hM _)
    ((mem_kuhnSimplexCell_iff h).mpr ⟨w, hw0, hw1, hsum⟩)

/-- Estimate 2 (cell-local $C^1$ linear-approximation error): if
`‖f y - f μ - L (y - μ)‖ ≤ ω * ‖y - μ‖` for all `y ∈ kuhnSimplexCell m J h`, then
`‖kuhnInterp m J hJ (f ∘ kuhnNode m J) μ - f μ‖ ≤ ω * (√(m + 1) / J)`. -/
theorem norm_kuhnInterp_sub_le_of_linear_approx_on_cell {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {μ : EuclideanSpace ℝ (Fin (m + 1))} (hμ : μ ∈ kuhnSimplexCell m J h)
    (L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E) {ω : ℝ} (hω : 0 ≤ ω)
    (happrox : ∀ y ∈ kuhnSimplexCell m J h, ‖f y - f μ - L (y - μ)‖ ≤ ω * ‖y - μ‖) :
    ‖kuhnInterp m J hJ (f ∘ kuhnNode m J) μ - f μ‖ ≤
      ω * (Real.sqrt (m + 1 : ℕ) / (J : ℝ)) := by
  obtain ⟨w, hw0, hw1, hsum⟩ := (mem_kuhnSimplexCell_iff h).mp hμ
  rw [kuhnInterp_eq_sum_of_barycentric hJ (f ∘ kuhnNode m J) h hw0 hw1 hsum]
  have hzero : L (∑ k, w k • (kuhnNode m J (gridKuhnVertex h k) - μ)) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hsum, ← Finset.sum_smul, hw1, one_smul,
      sub_self, map_zero]
  have hrew : (∑ k, w k • (f ∘ kuhnNode m J) (gridKuhnVertex h k)) - f μ =
      ∑ k, w k • (f (kuhnNode m J (gridKuhnVertex h k)) - f μ -
        L (kuhnNode m J (gridKuhnVertex h k) - μ)) := by
    simp only [Function.comp_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1,
      one_smul]
    have hL : ∑ k, w k • L (kuhnNode m J (gridKuhnVertex h k) - μ) = 0 := by
      rw [← hzero, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ (map_smul L (w k) _).symm
    rw [hL, sub_zero]
  rw [hrew]
  refine ((norm_sum_le _ _).trans <| Finset.sum_le_sum
    (g := fun k ↦ w k * (ω * (Real.sqrt (m + 1 : ℕ) / (J : ℝ)))) fun k _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hw1, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (hw0 k)]
  exact mul_le_mul_of_nonneg_left
    ((happrox _ (kuhnNode_gridKuhnVertex_mem_kuhnSimplexCell h k)).trans
      (mul_le_mul_of_nonneg_left
        (diam_kuhnSimplexCell_le hJ h (kuhnNode_gridKuhnVertex_mem_kuhnSimplexCell h k) hμ) hω))
    (hw0 k)

/-- Mean-value linear approximation helper on any convex set `S`. -/
theorem norm_sub_sub_linear_le_of_hasFDerivWithinAt {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set X} (hS : Convex ℝ S) {f : X → E} {D : X → X →L[ℝ] E}
    (hf : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x)
    {L : X →L[ℝ] E} {ω : ℝ} (hD : ∀ x ∈ S, ‖D x - L‖ ≤ ω) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - L (y - x)‖ ≤ ω * ‖y - x‖ := by
  simpa [map_sub, sub_sub_sub_comm] using hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hf z hz).sub L.hasFDerivWithinAt) hD hx hy

/-- Estimate 2 (cell-local $C^1$ Fréchet-derivative modulus error). -/
theorem norm_kuhnInterp_sub_le_of_fderiv_modulus_on_cell {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin (m + 1)) → E}
    {D : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E}
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    (hf : ∀ x ∈ kuhnSimplexCell m J h, HasFDerivWithinAt f (D x) (kuhnSimplexCell m J h) x)
    {ω : ℝ} (hω : 0 ≤ ω)
    (hmod : ∀ x ∈ kuhnSimplexCell m J h, ∀ y ∈ kuhnSimplexCell m J h, ‖D x - D y‖ ≤ ω)
    {μ : EuclideanSpace ℝ (Fin (m + 1))} (hμ : μ ∈ kuhnSimplexCell m J h) :
    ‖kuhnInterp m J hJ (f ∘ kuhnNode m J) μ - f μ‖ ≤ ω * (Real.sqrt (m + 1 : ℕ) / (J : ℝ)) :=
  norm_kuhnInterp_sub_le_of_linear_approx_on_cell hJ f h hμ (D μ) hω fun _ hy ↦
    norm_sub_sub_linear_le_of_hasFDerivWithinAt (convex_kuhnSimplexCell h) hf
      (fun x hx ↦ hmod x hx μ hμ) hμ hy

/-- Estimate 2 (cell-local Lipschitz error): bounded by `L * (√(m + 1) / J)`. -/
theorem norm_kuhnInterp_sub_le_of_lipschitzOn_on_cell {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ kuhnSimplexCell m J h, ∀ y ∈ kuhnSimplexCell m J h, ‖f y - f x‖ ≤ L * ‖y - x‖)
    {μ : EuclideanSpace ℝ (Fin (m + 1))} (hμ : μ ∈ kuhnSimplexCell m J h) :
    ‖kuhnInterp m J hJ (f ∘ kuhnNode m J) μ - f μ‖ ≤ L * (Real.sqrt (m + 1 : ℕ) / (J : ℝ)) :=
  norm_kuhnInterp_sub_le_of_linear_approx_on_cell hJ f h hμ 0 hL fun y hy ↦ by
    simpa using hlip μ hμ y hy

/-- Estimate 3 (cell-local Lipschitz / derivative stability): `kuhnInterp` is
`(m * √(2 * (m + 1)) * L)`-Lipschitz on `kuhnSimplexCell m J h`. -/
theorem norm_kuhnInterp_sub_kuhnInterp_le_of_lipschitzOn_on_cell {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π) {L : ℝ}
    (hlip : ∀ x ∈ kuhnSimplexCell m J h, ∀ y ∈ kuhnSimplexCell m J h, ‖f y - f x‖ ≤ L * ‖y - x‖)
    {μ μ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ kuhnSimplexCell m J h) (hμ' : μ' ∈ kuhnSimplexCell m J h) :
    ‖kuhnInterp m J hJ (f ∘ kuhnNode m J) μ' - kuhnInterp m J hJ (f ∘ kuhnNode m J) μ‖ ≤
      ((m : ℝ) * Real.sqrt (2 * (m + 1 : ℕ)) * L) * ‖μ' - μ‖ := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [kuhnInterp_sub_eq_sum_on_cell hJ (f ∘ kuhnNode m J) h hμ hμ']
  refine ((norm_sum_le _ _).trans <| Finset.sum_le_sum
    (g := fun _ ↦ ((J : ℝ) * Real.sqrt (m + 1 : ℕ) * ‖μ' - μ‖) * (L * (Real.sqrt 2 / (J : ℝ))))
    fun k _ ↦ ?_).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_cumulCoord_sub_le m J μ μ' (π k))
      ((hlip _ (kuhnNode_gridKuhnVertex_mem_kuhnSimplexCell h k.castSucc) _
        (kuhnNode_gridKuhnVertex_mem_kuhnSimplexCell h k.succ)).trans_eq
        (by rw [norm_kuhnNode_gridKuhnVertex_succ_sub_castSucc hJ h k]))
      (norm_nonneg _) (by positivity)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [hJpos.ne']

/-- Estimate 3 (global Lipschitz stability on `stdSimplexSet m` via finite closed-cover gluing). -/
theorem norm_kuhnInterp_sub_kuhnInterp_le_of_lipschitzOn {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → E) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ stdSimplexSet m, ∀ y ∈ stdSimplexSet m, ‖f y - f x‖ ≤ L * ‖y - x‖)
    {μ μ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ stdSimplexSet m) (hμ' : μ' ∈ stdSimplexSet m) :
    ‖kuhnInterp m J hJ (f ∘ kuhnNode m J) μ' - kuhnInterp m J hJ (f ∘ kuhnNode m J) μ‖ ≤
      ((m : ℝ) * Real.sqrt (2 * (m + 1 : ℕ)) * L) * ‖μ' - μ‖ :=
  norm_sub_le_of_finite_closed_cover (convex_stdSimplexSet m)
    (Finset.univ : Finset (GridKuhnSimplex m J)) (fun σ ↦ kuhnSimplexCell m J σ.2)
    (kuhnInterp m J hJ (f ∘ kuhnNode m J)) (by positivity) (fun σ _ ↦ isClosed_kuhnSimplexCell σ.2)
    (fun _ hx ↦ by
      obtain ⟨σ, hσ⟩ := mem_iUnion.mp (stdSimplexSet_subset_iUnion_kuhnSimplexCell hJ hx)
      exact mem_iUnion₂.mpr ⟨σ, Finset.mem_univ σ, hσ⟩)
    (fun σ _ _ hx _ hy ↦ norm_kuhnInterp_sub_kuhnInterp_le_of_lipschitzOn_on_cell hJ f σ.2
      (fun a ha b hb ↦ hlip a (kuhnSimplexCell_subset_stdSimplexSet hJ σ.2 ha)
        b (kuhnSimplexCell_subset_stdSimplexSet hJ σ.2 hb)) hx.2 hy.2) hμ hμ'

/-- Estimate 4 (cell-local derivative error from linear approximation). -/
theorem norm_kuhnInterp_error_sub_le_of_linear_approx_on_cell {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    (L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E) {ω : ℝ}
    (happrox : ∀ x ∈ kuhnSimplexCell m J h, ∀ y ∈ kuhnSimplexCell m J h,
      ‖f y - f x - L (y - x)‖ ≤ ω * ‖y - x‖)
    {μ μ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ kuhnSimplexCell m J h) (hμ' : μ' ∈ kuhnSimplexCell m J h) :
    ‖(kuhnInterp m J hJ (f ∘ kuhnNode m J) μ' - kuhnInterp m J hJ (f ∘ kuhnNode m J) μ) -
        L (μ' - μ)‖ ≤ ((m : ℝ) * Real.sqrt (2 * (m + 1 : ℕ)) * ω) * ‖μ' - μ‖ := by
  let r : EuclideanSpace ℝ (Fin (m + 1)) → E := fun x ↦ f x - L x
  have hcomp : r ∘ kuhnNode m J = (f ∘ kuhnNode m J) - fun z ↦ L.toLinearMap (kuhnNode m J z) := rfl
  have hrew : (kuhnInterp m J hJ (f ∘ kuhnNode m J) μ' - kuhnInterp m J hJ (f ∘ kuhnNode m J) μ) -
      L (μ' - μ) =
      kuhnInterp m J hJ (r ∘ kuhnNode m J) μ' - kuhnInterp m J hJ (r ∘ kuhnNode m J) μ := by
    rw [hcomp, kuhnInterp_sub, kuhnInterp_sub,
      kuhnInterp_linearMap hJ L.toLinearMap (kuhnSimplexCell_subset_stdSimplexSet hJ h hμ'),
      kuhnInterp_linearMap hJ L.toLinearMap (kuhnSimplexCell_subset_stdSimplexSet hJ h hμ)]
    simp only [ContinuousLinearMap.coe_coe, map_sub]; abel
  rw [hrew]
  exact norm_kuhnInterp_sub_kuhnInterp_le_of_lipschitzOn_on_cell hJ r h
    (fun x hx y hy ↦ by simpa [r, map_sub, sub_sub_sub_comm] using happrox x hx y hy) hμ hμ'

/-- Estimate 4 (cell-local $C^1$ Fréchet-derivative error). -/
theorem norm_kuhnInterp_error_sub_le_of_fderiv_modulus_on_cell {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin (m + 1)) → E}
    {D : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E}
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    (hf : ∀ x ∈ kuhnSimplexCell m J h, HasFDerivWithinAt f (D x) (kuhnSimplexCell m J h) x)
    {ω : ℝ} (hmod : ∀ x ∈ kuhnSimplexCell m J h, ∀ y ∈ kuhnSimplexCell m J h, ‖D x - D y‖ ≤ ω)
    {x₀ μ μ' : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ kuhnSimplexCell m J h)
    (hμ : μ ∈ kuhnSimplexCell m J h) (hμ' : μ' ∈ kuhnSimplexCell m J h) :
    ‖(kuhnInterp m J hJ (f ∘ kuhnNode m J) μ' - kuhnInterp m J hJ (f ∘ kuhnNode m J) μ) -
        D x₀ (μ' - μ)‖ ≤ ((m : ℝ) * Real.sqrt (2 * (m + 1 : ℕ)) * ω) * ‖μ' - μ‖ :=
  norm_kuhnInterp_error_sub_le_of_linear_approx_on_cell hJ f h (D x₀)
    (fun _ hx _ hy ↦ norm_sub_sub_linear_le_of_hasFDerivWithinAt (convex_kuhnSimplexCell h) hf
      (fun z hz ↦ hmod z hz x₀ hx₀) hx hy) hμ hμ'

/-- Estimate 5 (cell-local inverse inequality): bounded by
`(2 * m * √(m + 1) * J * M) * ‖μ' - μ‖`. -/
theorem norm_kuhnInterp_sub_kuhnInterp_le_inv_on_cell {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : CumulativeGridPoint m J → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {M : ℝ} (hM : ∀ k : Fin (m + 1), ‖g (gridKuhnVertex h k)‖ ≤ M)
    {μ μ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ kuhnSimplexCell m J h) (hμ' : μ' ∈ kuhnSimplexCell m J h) :
    ‖kuhnInterp m J hJ g μ' - kuhnInterp m J hJ g μ‖ ≤
      (2 * (m : ℝ) * Real.sqrt (m + 1 : ℕ) * (J : ℝ) * M) * ‖μ' - μ‖ := by
  rw [kuhnInterp_sub_eq_sum_on_cell hJ g h hμ hμ']
  refine ((norm_sum_le _ _).trans <| Finset.sum_le_sum
    (g := fun _ ↦ ((J : ℝ) * Real.sqrt (m + 1 : ℕ) * ‖μ' - μ‖) * (2 * M)) fun k _ ↦ ?_).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_cumulCoord_sub_le m J μ μ' (π k))
    ((norm_sub_le _ _).trans ((add_le_add (hM k.succ) (hM k.castSucc)).trans_eq (by ring)))
    (norm_nonneg _) (by positivity)

/-- Estimate 5 (global inverse inequality on `stdSimplexSet m`). -/
theorem norm_kuhnInterp_sub_kuhnInterp_le_inv {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : CumulativeGridPoint m J → E) {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M)
    {μ μ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ stdSimplexSet m) (hμ' : μ' ∈ stdSimplexSet m) :
    ‖kuhnInterp m J hJ g μ' - kuhnInterp m J hJ g μ‖ ≤
      (2 * (m : ℝ) * Real.sqrt (m + 1 : ℕ) * (J : ℝ) * M) * ‖μ' - μ‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM default)
  exact norm_sub_le_of_finite_closed_cover (convex_stdSimplexSet m)
    (Finset.univ : Finset (GridKuhnSimplex m J)) (fun σ ↦ kuhnSimplexCell m J σ.2)
    (kuhnInterp m J hJ g) (by positivity) (fun σ _ ↦ isClosed_kuhnSimplexCell σ.2)
    (fun _ hx ↦ by
      obtain ⟨σ, hσ⟩ := mem_iUnion.mp (stdSimplexSet_subset_iUnion_kuhnSimplexCell hJ hx)
      exact mem_iUnion₂.mpr ⟨σ, Finset.mem_univ σ, hσ⟩)
    (fun σ _ _ hx _ hy ↦
      norm_kuhnInterp_sub_kuhnInterp_le_inv_on_cell hJ g σ.2 (fun _ ↦ hM _) hx.2 hy.2) hμ hμ'

/-- Global continuity of `kuhnInterp m J hJ g` on `stdSimplexSet m`. -/
theorem continuousOn_kuhnInterp {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : CumulativeGridPoint m J → E) :
    ContinuousOn (kuhnInterp m J hJ g) (stdSimplexSet m) := by
  let M : ℝ := (Finset.univ : Finset (CumulativeGridPoint m J)).sup'
    ⟨default, Finset.mem_univ default⟩ (fun z ↦ ‖g z‖)
  have hM : ∀ z, ‖g z‖ ≤ M := fun z ↦ Finset.le_sup' (f := fun w ↦ ‖g w‖) (Finset.mem_univ z)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM default)
  refine (LipschitzOnWith.of_dist_le_mul
    (K := ⟨2 * (m : ℝ) * Real.sqrt (m + 1 : ℕ) * (J : ℝ) * M, by positivity⟩)
    fun x hx y hy ↦ ?_).continuousOn
  rw [dist_eq_norm, dist_eq_norm]; exact norm_kuhnInterp_sub_kuhnInterp_le_inv hJ g hM hy hx

end KuhnInterpolantEstimates

/-! ### 2. Trimmed-Simplex Triangulation, Interpolant, and Grid Extension -/

section TrimmedTriangulation

/-- Geometric mesh node on the trimmed simplex `trimmedSimplexSet m ε`. -/
noncomputable def trimmedKuhnNode (m J : ℕ) (ε : ℝ) (z : CumulativeGridPoint m J) :
    EuclideanSpace ℝ (Fin (m + 1)) := simplexHomothety m ε (kuhnNode m J z)

/-- Definitional expansion of `trimmedKuhnNode`. -/
theorem trimmedKuhnNode_def (m J : ℕ) (ε : ℝ) (z : CumulativeGridPoint m J) :
    trimmedKuhnNode m J ε z = simplexHomothety m ε (kuhnNode m J z) := rfl

/-- Coordinate evaluation of `trimmedKuhnNode`. -/
@[simp, grind =] theorem trimmedKuhnNode_apply (m J : ℕ) (ε : ℝ) (z : CumulativeGridPoint m J)
    (i : Fin (m + 1)) :
    trimmedKuhnNode m J ε z i = (1 - ((m + 1 : ℕ) : ℝ) * ε) * kuhnNode m J z i + ε := rfl

/-- Every trimmed Kuhn node belongs to `trimmedSimplexSet m ε`. -/
theorem trimmedKuhnNode_mem_trimmedSimplexSet {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) (z : CumulativeGridPoint m J) :
    trimmedKuhnNode m J ε z ∈ trimmedSimplexSet m ε :=
  mapsTo_simplexHomothety hε (kuhnNode_mem_stdSimplexSet hJ z)

/-- Trimmed geometric Kuhn simplex cell `simplexHomothety m ε '' kuhnSimplexCell m J h`. -/
noncomputable def trimmedKuhnCell (m J : ℕ) (ε : ℝ) {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  simplexHomothety m ε '' kuhnSimplexCell m J h

/-- Definitional expansion of `trimmedKuhnCell`. -/
theorem trimmedKuhnCell_def (m J : ℕ) (ε : ℝ) {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) :
    trimmedKuhnCell m J ε h = simplexHomothety m ε '' kuhnSimplexCell m J h := rfl

/-- Membership characterization for `trimmedKuhnCell m J ε h` via `simplexHomothetyInv`. -/
theorem mem_trimmedKuhnCell_iff {m J : ℕ} {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) {ρ : EuclideanSpace ℝ (Fin (m + 1))} :
    ρ ∈ trimmedKuhnCell m J ε h ↔ simplexHomothetyInv m ε ρ ∈ kuhnSimplexCell m J h := by
  have hc : 1 - ((m + 1 : ℕ) : ℝ) * ε ≠ 0 := (sub_pos.mpr hε).ne'
  exact ⟨by rintro ⟨μ, hμ, rfl⟩; rwa [simplexHomothetyInv_simplexHomothety hc],
    fun hinv ↦ ⟨simplexHomothetyInv m ε ρ, hinv, simplexHomothety_simplexHomothetyInv hc ρ⟩⟩

/-- Compactness of `trimmedKuhnCell m J ε h`. -/
theorem isCompact_trimmedKuhnCell {m J : ℕ} (ε : ℝ) {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) : IsCompact (trimmedKuhnCell m J ε h) :=
  (isCompact_kuhnSimplexCell h).image (continuous_simplexHomothety m ε)

/-- Closedness of `trimmedKuhnCell m J ε h`. -/
theorem isClosed_trimmedKuhnCell {m J : ℕ} (ε : ℝ) {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) : IsClosed (trimmedKuhnCell m J ε h) :=
  (isCompact_trimmedKuhnCell ε h).isClosed

/-- Convexity of `trimmedKuhnCell m J ε h`. -/
theorem convex_trimmedKuhnCell {m J : ℕ} (ε : ℝ) {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) : Convex ℝ (trimmedKuhnCell m J ε h) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, convex_kuhnSimplexCell h hx hy ha hb hab, ?_⟩
  ext i; simp only [simplexHomothety_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc (1 - ((m + 1 : ℕ) : ℝ) * ε) * (a * x i + b * y i) + ε
      = (1 - ((m + 1 : ℕ) : ℝ) * ε) * (a * x i + b * y i) + (a + b) * ε := by rw [hab, one_mul]
    _ = a * ((1 - ((m + 1 : ℕ) : ℝ) * ε) * x i + ε) +
          b * ((1 - ((m + 1 : ℕ) : ℝ) * ε) * y i + ε) := by ring

/-- Containment `trimmedKuhnCell m J ε h ⊆ trimmedSimplexSet m ε`. -/
theorem trimmedKuhnCell_subset_trimmedSimplexSet {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) : trimmedKuhnCell m J ε h ⊆ trimmedSimplexSet m ε := by
  rintro _ ⟨μ, hμ, rfl⟩
  exact mapsTo_simplexHomothety hε (kuhnSimplexCell_subset_stdSimplexSet hJ h hμ)

/-- The finite family of trimmed Kuhn cells covers `trimmedSimplexSet m ε`. -/
theorem trimmedSimplexSet_subset_iUnion_trimmedKuhnCell {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) :
    trimmedSimplexSet m ε ⊆ ⋃ σ : GridKuhnSimplex m J, trimmedKuhnCell m J ε σ.2 := fun _ hρ ↦ by
  obtain ⟨σ, hσ⟩ := mem_iUnion.mp
    (stdSimplexSet_subset_iUnion_kuhnSimplexCell hJ (mapsTo_simplexHomothetyInv hε hρ))
  exact mem_iUnion.mpr ⟨σ, (mem_trimmedKuhnCell_iff hε σ.2).mpr hσ⟩

/-- Mesh-size upper bound `h_{J,ε} = (1 - (m + 1) ε) √(m + 1) / J` for the trimmed Kuhn mesh. -/
noncomputable def trimmedMeshSize (m J : ℕ) (ε : ℝ) : ℝ :=
  (1 - ((m + 1 : ℕ) : ℝ) * ε) * Real.sqrt (m + 1 : ℕ) / (J : ℝ)

/-- Definitional expansion of `trimmedMeshSize`. -/
theorem trimmedMeshSize_def (m J : ℕ) (ε : ℝ) :
    trimmedMeshSize m J ε = (1 - ((m + 1 : ℕ) : ℝ) * ε) * Real.sqrt (m + 1 : ℕ) / (J : ℝ) := rfl

/-- Strict positivity of `trimmedMeshSize m J ε` when `1 ≤ J` and `(m + 1) * ε < 1`. -/
theorem trimmedMeshSize_pos {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) :
    0 < trimmedMeshSize m J ε := by
  rw [trimmedMeshSize_def]
  have : 0 < 1 - ((m + 1 : ℕ) : ℝ) * ε := sub_pos.mpr hε
  have : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have : 0 < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Euclidean diameter bound `‖ρ - σ‖ ≤ trimmedMeshSize m J ε` on any trimmed Kuhn cell. -/
theorem diam_trimmedKuhnCell_le {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {ρ σ : EuclideanSpace ℝ (Fin (m + 1))}
    (hρ : ρ ∈ trimmedKuhnCell m J ε h) (hσ : σ ∈ trimmedKuhnCell m J ε h) :
    ‖ρ - σ‖ ≤ trimmedMeshSize m J ε := by
  rcases hρ with ⟨μ, hμ, rfl⟩; rcases hσ with ⟨ν, hν, rfl⟩
  have hc : 0 < 1 - ((m + 1 : ℕ) : ℝ) * ε := sub_pos.mpr hε
  rw [norm_simplexHomothety_sub, abs_of_pos hc, trimmedMeshSize_def, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (diam_kuhnSimplexCell_le hJ h hμ hν) hc.le

/-- Piecewise-affine Kuhn interpolant $\mathcal{I}_{J,\varepsilon}$ on `trimmedSimplexSet m ε`. -/
noncomputable def trimmedKuhnInterp (m J : ℕ) (hJ : 1 ≤ J) (ε : ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : CumulativeGridPoint m J → E) (ρ : EuclideanSpace ℝ (Fin (m + 1))) : E :=
  kuhnInterp m J hJ g (simplexHomothetyInv m ε ρ)

/-- Definitional expansion of `trimmedKuhnInterp`. -/
theorem trimmedKuhnInterp_def (m J : ℕ) (hJ : 1 ≤ J) (ε : ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : CumulativeGridPoint m J → E) (ρ : EuclideanSpace ℝ (Fin (m + 1))) :
    trimmedKuhnInterp m J hJ ε g ρ = kuhnInterp m J hJ g (simplexHomothetyInv m ε ρ) := rfl

/-- Pointwise evaluation of `trimmedKuhnInterp`. -/
@[simp, grind =] theorem trimmedKuhnInterp_apply (m J : ℕ) (hJ : 1 ≤ J) (ε : ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : CumulativeGridPoint m J → E) (ρ : EuclideanSpace ℝ (Fin (m + 1))) :
    trimmedKuhnInterp m J hJ ε g ρ = kuhnInterp m J hJ g (simplexHomothetyInv m ε ρ) := rfl

/-- Nodal exactness of `trimmedKuhnInterp` at every trimmed grid node. -/
theorem trimmedKuhnInterp_trimmedKuhnNode {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : CumulativeGridPoint m J → E) (z : CumulativeGridPoint m J) :
    trimmedKuhnInterp m J hJ ε g (trimmedKuhnNode m J ε z) = g z := by
  rw [trimmedKuhnInterp_apply, trimmedKuhnNode_def,
    simplexHomothetyInv_simplexHomothety (sub_pos.mpr hε).ne', kuhnInterp_kuhnNode]

/-- Additivity of `trimmedKuhnInterp` in `g`. -/
theorem trimmedKuhnInterp_add {m J : ℕ} (hJ : 1 ≤ J) (ε : ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : CumulativeGridPoint m J → E) (ρ : EuclideanSpace ℝ (Fin (m + 1))) :
    trimmedKuhnInterp m J hJ ε (g₁ + g₂) ρ =
      trimmedKuhnInterp m J hJ ε g₁ ρ + trimmedKuhnInterp m J hJ ε g₂ ρ := kuhnInterp_add hJ g₁ g₂ _

/-- Scalar homogeneity of `trimmedKuhnInterp` in `g`. -/
theorem trimmedKuhnInterp_smul {m J : ℕ} (hJ : 1 ≤ J) (ε : ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (g : CumulativeGridPoint m J → E) (ρ : EuclideanSpace ℝ (Fin (m + 1))) :
    trimmedKuhnInterp m J hJ ε (c • g) ρ = c • trimmedKuhnInterp m J hJ ε g ρ :=
  kuhnInterp_smul hJ c g _

/-- Subtraction linearity of `trimmedKuhnInterp` in `g`. -/
theorem trimmedKuhnInterp_sub {m J : ℕ} (hJ : 1 ≤ J) (ε : ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : CumulativeGridPoint m J → E) (ρ : EuclideanSpace ℝ (Fin (m + 1))) :
    trimmedKuhnInterp m J hJ ε (g₁ - g₂) ρ =
      trimmedKuhnInterp m J hJ ε g₁ ρ - trimmedKuhnInterp m J hJ ε g₂ ρ := kuhnInterp_sub hJ g₁ g₂ _

/-- Global continuity of `trimmedKuhnInterp` on `trimmedSimplexSet m ε`. -/
theorem continuousOn_trimmedKuhnInterp {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : CumulativeGridPoint m J → E) :
    ContinuousOn (trimmedKuhnInterp m J hJ ε g) (trimmedSimplexSet m ε) :=
  (continuousOn_kuhnInterp hJ g).comp (continuous_simplexHomothetyInv m ε).continuousOn
    (mapsTo_simplexHomothetyInv hε)

/-- Trimmed Estimate 1 (cell-local $\ell^\infty$ stability). -/
theorem norm_trimmedKuhnInterp_le_on_cell {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : CumulativeGridPoint m J → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {M : ℝ} (hM : ∀ k : Fin (m + 1), ‖g (gridKuhnVertex h k)‖ ≤ M)
    {ρ : EuclideanSpace ℝ (Fin (m + 1))} (hρ : ρ ∈ trimmedKuhnCell m J ε h) :
    ‖trimmedKuhnInterp m J hJ ε g ρ‖ ≤ M :=
  norm_kuhnInterp_le_on_cell hJ g h hM ((mem_trimmedKuhnCell_iff hε h).mp hρ)

/-- Trimmed Estimate 1 (global $\ell^\infty$ stability on `trimmedSimplexSet m ε`). -/
theorem norm_trimmedKuhnInterp_le {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : CumulativeGridPoint m J → E) {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M)
    {ρ : EuclideanSpace ℝ (Fin (m + 1))} (hρ : ρ ∈ trimmedSimplexSet m ε) :
    ‖trimmedKuhnInterp m J hJ ε g ρ‖ ≤ M :=
  norm_kuhnInterp_le hJ g hM (mapsTo_simplexHomothetyInv hε hρ)

/-- Trimmed Estimate 2 (cell-local $C^1$ linear-approximation error):
`‖trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ - f ρ‖ ≤ ω * trimmedMeshSize m J ε`. -/
theorem norm_trimmedKuhnInterp_sub_le_of_linear_approx_on_cell {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {ρ : EuclideanSpace ℝ (Fin (m + 1))} (hρ : ρ ∈ trimmedKuhnCell m J ε h)
    (L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E) {ω : ℝ} (hω : 0 ≤ ω)
    (happrox : ∀ y ∈ trimmedKuhnCell m J ε h, ‖f y - f ρ - L (y - ρ)‖ ≤ ω * ‖y - ρ‖) :
    ‖trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ - f ρ‖ ≤
      ω * trimmedMeshSize m J ε := by
  have hc : 0 < 1 - ((m + 1 : ℕ) : ℝ) * ε := sub_pos.mpr hε
  let μ := simplexHomothetyInv m ε ρ
  have hμ : μ ∈ kuhnSimplexCell m J h := (mem_trimmedKuhnCell_iff hε h).mp hρ
  have hFμ : simplexHomothety m ε μ = ρ := simplexHomothety_simplexHomothetyInv hc.ne' ρ
  have hbound := norm_kuhnInterp_sub_le_of_linear_approx_on_cell hJ
    (fun x ↦ f (simplexHomothety m ε x)) h hμ ((1 - ((m + 1 : ℕ) : ℝ) * ε) • L)
    (mul_nonneg hω hc.le) fun y hy ↦ by
      have h1 := happrox (simplexHomothety m ε y) ⟨y, hy, rfl⟩
      rw [← hFμ, norm_simplexHomothety_sub, abs_of_pos hc, simplexHomothety_sub, map_smul] at h1
      simpa [smul_apply, mul_assoc] using h1
  have hfn : (fun x ↦ f (simplexHomothety m ε x)) ∘ kuhnNode m J = f ∘ trimmedKuhnNode m J ε := rfl
  rw [hfn, hFμ] at hbound; rw [trimmedKuhnInterp_apply, trimmedMeshSize_def]
  exact hbound.trans_eq (by ring)

/-- Trimmed Estimate 2 (cell-local $C^1$ Fréchet-derivative modulus error). -/
theorem norm_trimmedKuhnInterp_sub_le_of_fderiv_modulus_on_cell {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin (m + 1)) → E}
    {D : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E}
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    (hf : ∀ x ∈ trimmedKuhnCell m J ε h, HasFDerivWithinAt f (D x) (trimmedKuhnCell m J ε h) x)
    {ω : ℝ} (hω : 0 ≤ ω)
    (hmod : ∀ x ∈ trimmedKuhnCell m J ε h, ∀ y ∈ trimmedKuhnCell m J ε h, ‖D x - D y‖ ≤ ω)
    {ρ : EuclideanSpace ℝ (Fin (m + 1))} (hρ : ρ ∈ trimmedKuhnCell m J ε h) :
    ‖trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ - f ρ‖ ≤
      ω * trimmedMeshSize m J ε :=
  norm_trimmedKuhnInterp_sub_le_of_linear_approx_on_cell hJ hε f h hρ (D ρ) hω fun _ hy ↦
    norm_sub_sub_linear_le_of_hasFDerivWithinAt (convex_trimmedKuhnCell ε h) hf
      (fun x hx ↦ hmod x hx ρ hρ) hρ hy

/-- Trimmed Estimate 2 (cell-local Lipschitz error). -/
theorem norm_trimmedKuhnInterp_sub_le_of_lipschitzOn_on_cell {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ trimmedKuhnCell m J ε h, ∀ y ∈ trimmedKuhnCell m J ε h,
      ‖f y - f x‖ ≤ L * ‖y - x‖)
    {ρ : EuclideanSpace ℝ (Fin (m + 1))} (hρ : ρ ∈ trimmedKuhnCell m J ε h) :
    ‖trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ - f ρ‖ ≤
      L * trimmedMeshSize m J ε :=
  norm_trimmedKuhnInterp_sub_le_of_linear_approx_on_cell hJ hε f h hρ 0 hL fun y hy ↦ by
    simpa using hlip ρ hρ y hy

/-- Trimmed Estimate 3 (cell-local Lipschitz / derivative stability): the constant
`m * √(2 * (m + 1)) * L` is independent of `ε` and `J`. -/
theorem norm_trimmedKuhnInterp_sub_trimmedKuhnInterp_le_of_lipschitzOn_on_cell {m J : ℕ}
    (hJ : 1 ≤ J) {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π) {L : ℝ}
    (hlip : ∀ x ∈ trimmedKuhnCell m J ε h, ∀ y ∈ trimmedKuhnCell m J ε h,
      ‖f y - f x‖ ≤ L * ‖y - x‖)
    {ρ ρ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hρ : ρ ∈ trimmedKuhnCell m J ε h) (hρ' : ρ' ∈ trimmedKuhnCell m J ε h) :
    ‖trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ' -
        trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ‖ ≤
      ((m : ℝ) * Real.sqrt (2 * (m + 1 : ℕ)) * L) * ‖ρ' - ρ‖ := by
  have hc : 0 < 1 - ((m + 1 : ℕ) : ℝ) * ε := sub_pos.mpr hε
  have hbound := norm_kuhnInterp_sub_kuhnInterp_le_of_lipschitzOn_on_cell hJ
    (fun x ↦ f (simplexHomothety m ε x)) h (L := L * (1 - ((m + 1 : ℕ) : ℝ) * ε))
    (fun x hx y hy ↦ by
      have h1 := hlip (simplexHomothety m ε x) ⟨x, hx, rfl⟩ (simplexHomothety m ε y) ⟨y, hy, rfl⟩
      rw [norm_simplexHomothety_sub, abs_of_pos hc] at h1; linarith)
    ((mem_trimmedKuhnCell_iff hε h).mp hρ) ((mem_trimmedKuhnCell_iff hε h).mp hρ')
  rw [norm_simplexHomothetyInv_sub, abs_of_pos hc] at hbound
  have hfn : (fun x ↦ f (simplexHomothety m ε x)) ∘ kuhnNode m J = f ∘ trimmedKuhnNode m J ε := rfl
  rw [hfn] at hbound; rw [trimmedKuhnInterp_apply, trimmedKuhnInterp_apply]
  exact hbound.trans_eq (by field_simp [hc.ne'])

/-- Trimmed Estimate 3 (global Lipschitz stability on `trimmedSimplexSet m ε`). -/
theorem norm_trimmedKuhnInterp_sub_trimmedKuhnInterp_le_of_lipschitzOn {m J : ℕ}
    (hJ : 1 ≤ J) {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → E) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ trimmedSimplexSet m ε, ∀ y ∈ trimmedSimplexSet m ε,
      ‖f y - f x‖ ≤ L * ‖y - x‖)
    {ρ ρ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hρ : ρ ∈ trimmedSimplexSet m ε) (hρ' : ρ' ∈ trimmedSimplexSet m ε) :
    ‖trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ' -
        trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ‖ ≤
      ((m : ℝ) * Real.sqrt (2 * (m + 1 : ℕ)) * L) * ‖ρ' - ρ‖ :=
  norm_sub_le_of_finite_closed_cover (convex_trimmedSimplexSet m ε)
    (Finset.univ : Finset (GridKuhnSimplex m J)) (fun σ ↦ trimmedKuhnCell m J ε σ.2)
    (trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε)) (by positivity)
    (fun σ _ ↦ isClosed_trimmedKuhnCell ε σ.2)
    (fun _ hx ↦ by
      obtain ⟨σ, hσ⟩ := mem_iUnion.mp (trimmedSimplexSet_subset_iUnion_trimmedKuhnCell hJ hε hx)
      exact mem_iUnion₂.mpr ⟨σ, Finset.mem_univ σ, hσ⟩)
    (fun σ _ _ hx _ hy ↦ norm_trimmedKuhnInterp_sub_trimmedKuhnInterp_le_of_lipschitzOn_on_cell
      hJ hε f σ.2 (fun a ha b hb ↦ hlip a (trimmedKuhnCell_subset_trimmedSimplexSet hJ hε σ.2 ha)
        b (trimmedKuhnCell_subset_trimmedSimplexSet hJ hε σ.2 hb)) hx.2 hy.2) hρ hρ'

/-- Trimmed Estimate 4 (cell-local derivative error from linear approximation). -/
theorem norm_trimmedKuhnInterp_error_sub_le_of_linear_approx_on_cell {m J : ℕ}
    (hJ : 1 ≤ J) {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    (L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E) {ω : ℝ}
    (happrox : ∀ x ∈ trimmedKuhnCell m J ε h, ∀ y ∈ trimmedKuhnCell m J ε h,
      ‖f y - f x - L (y - x)‖ ≤ ω * ‖y - x‖)
    {ρ ρ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hρ : ρ ∈ trimmedKuhnCell m J ε h) (hρ' : ρ' ∈ trimmedKuhnCell m J ε h) :
    ‖(trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ' -
        trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ) - L (ρ' - ρ)‖ ≤
      ((m : ℝ) * Real.sqrt (2 * (m + 1 : ℕ)) * ω) * ‖ρ' - ρ‖ := by
  have hc : 0 < 1 - ((m + 1 : ℕ) : ℝ) * ε := sub_pos.mpr hε
  have hbound := norm_kuhnInterp_error_sub_le_of_linear_approx_on_cell hJ
    (fun x ↦ f (simplexHomothety m ε x)) h ((1 - ((m + 1 : ℕ) : ℝ) * ε) • L)
    (ω := ω * (1 - ((m + 1 : ℕ) : ℝ) * ε))
    (fun x hx y hy ↦ by
      have h1 := happrox (simplexHomothety m ε x) ⟨x, hx, rfl⟩
        (simplexHomothety m ε y) ⟨y, hy, rfl⟩
      rw [norm_simplexHomothety_sub, abs_of_pos hc, simplexHomothety_sub, map_smul] at h1
      simpa [smul_apply, mul_assoc] using h1)
    ((mem_trimmedKuhnCell_iff hε h).mp hρ) ((mem_trimmedKuhnCell_iff hε h).mp hρ')
  rw [norm_simplexHomothetyInv_sub, abs_of_pos hc, simplexHomothetyInv_sub, smul_apply, map_smul,
    smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hbound
  have hfn : (fun x ↦ f (simplexHomothety m ε x)) ∘ kuhnNode m J = f ∘ trimmedKuhnNode m J ε := rfl
  rw [hfn] at hbound; rw [trimmedKuhnInterp_apply, trimmedKuhnInterp_apply]
  exact hbound.trans_eq (by field_simp [hc.ne'])

/-- Trimmed Estimate 4 (cell-local $C^1$ Fréchet-derivative error). -/
theorem norm_trimmedKuhnInterp_error_sub_le_of_fderiv_modulus_on_cell {m J : ℕ}
    (hJ : 1 ≤ J) {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin (m + 1)) → E}
    {D : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E}
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    (hf : ∀ x ∈ trimmedKuhnCell m J ε h, HasFDerivWithinAt f (D x) (trimmedKuhnCell m J ε h) x)
    {ω : ℝ} (hmod : ∀ x ∈ trimmedKuhnCell m J ε h, ∀ y ∈ trimmedKuhnCell m J ε h, ‖D x - D y‖ ≤ ω)
    {x₀ ρ ρ' : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ trimmedKuhnCell m J ε h)
    (hρ : ρ ∈ trimmedKuhnCell m J ε h) (hρ' : ρ' ∈ trimmedKuhnCell m J ε h) :
    ‖(trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ' -
        trimmedKuhnInterp m J hJ ε (f ∘ trimmedKuhnNode m J ε) ρ) - D x₀ (ρ' - ρ)‖ ≤
      ((m : ℝ) * Real.sqrt (2 * (m + 1 : ℕ)) * ω) * ‖ρ' - ρ‖ :=
  norm_trimmedKuhnInterp_error_sub_le_of_linear_approx_on_cell hJ hε f h (D x₀)
    (fun _ hx _ hy ↦ norm_sub_sub_linear_le_of_hasFDerivWithinAt (convex_trimmedKuhnCell ε h) hf
      (fun z hz ↦ hmod z hz x₀ hx₀) hx hy) hρ hρ'

/-- Trimmed Estimate 5 (cell-local inverse inequality): bounded by
`(2 * m * (m + 1) / trimmedMeshSize m J ε * M) * ‖ρ' - ρ‖`. -/
theorem norm_trimmedKuhnInterp_sub_trimmedKuhnInterp_le_inv_on_cell {m J : ℕ}
    (hJ : 1 ≤ J) {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : CumulativeGridPoint m J → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {M : ℝ} (hM : ∀ k : Fin (m + 1), ‖g (gridKuhnVertex h k)‖ ≤ M)
    {ρ ρ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hρ : ρ ∈ trimmedKuhnCell m J ε h) (hρ' : ρ' ∈ trimmedKuhnCell m J ε h) :
    ‖trimmedKuhnInterp m J hJ ε g ρ' - trimmedKuhnInterp m J hJ ε g ρ‖ ≤
      (2 * (m : ℝ) * ((m + 1 : ℕ) : ℝ) / trimmedMeshSize m J ε * M) * ‖ρ' - ρ‖ := by
  have hc : 0 < 1 - ((m + 1 : ℕ) : ℝ) * ε := sub_pos.mpr hε
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
  have hbound := norm_kuhnInterp_sub_kuhnInterp_le_inv_on_cell hJ g h hM
    ((mem_trimmedKuhnCell_iff hε h).mp hρ) ((mem_trimmedKuhnCell_iff hε h).mp hρ')
  rw [norm_simplexHomothetyInv_sub, abs_of_pos hc] at hbound
  rw [trimmedKuhnInterp_apply, trimmedKuhnInterp_apply]
  refine hbound.trans_eq ?_
  rw [trimmedMeshSize_def]; field_simp [hc.ne', hJpos.ne', hsq_pos.ne']
  rw [Real.sq_sqrt (Nat.cast_nonneg (m + 1))]; ring

/-- Trimmed Estimate 5 (global inverse inequality on `trimmedSimplexSet m ε`). -/
theorem norm_trimmedKuhnInterp_sub_trimmedKuhnInterp_le_inv {m J : ℕ}
    (hJ : 1 ≤ J) {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : CumulativeGridPoint m J → E) {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M)
    {ρ ρ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hρ : ρ ∈ trimmedSimplexSet m ε) (hρ' : ρ' ∈ trimmedSimplexSet m ε) :
    ‖trimmedKuhnInterp m J hJ ε g ρ' - trimmedKuhnInterp m J hJ ε g ρ‖ ≤
      (2 * (m : ℝ) * ((m + 1 : ℕ) : ℝ) / trimmedMeshSize m J ε * M) * ‖ρ' - ρ‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM default)
  have hmesh_pos : 0 < trimmedMeshSize m J ε := trimmedMeshSize_pos hJ hε
  exact norm_sub_le_of_finite_closed_cover (convex_trimmedSimplexSet m ε)
    (Finset.univ : Finset (GridKuhnSimplex m J)) (fun σ ↦ trimmedKuhnCell m J ε σ.2)
    (trimmedKuhnInterp m J hJ ε g) (by positivity) (fun σ _ ↦ isClosed_trimmedKuhnCell ε σ.2)
    (fun _ hx ↦ by
      obtain ⟨σ, hσ⟩ := mem_iUnion.mp (trimmedSimplexSet_subset_iUnion_trimmedKuhnCell hJ hε hx)
      exact mem_iUnion₂.mpr ⟨σ, Finset.mem_univ σ, hσ⟩)
    (fun σ _ _ hx _ hy ↦ norm_trimmedKuhnInterp_sub_trimmedKuhnInterp_le_inv_on_cell hJ hε g σ.2
      (fun _ ↦ hM _) hx.2 hy.2) hρ hρ'

/-- A nearest grid node in `S` to `z` with respect to Euclidean distance on `kuhnNode m J`
(equal to `z` whenever `z ∈ S`). -/
noncomputable def nearestGridNode {m J : ℕ} (S : Finset (CumulativeGridPoint m J))
    (hS : S.Nonempty) (z : CumulativeGridPoint m J) : CumulativeGridPoint m J := by
  classical
  exact if z ∈ S then z
    else (Finset.exists_mem_eq_inf' hS fun w ↦ ‖kuhnNode m J w - kuhnNode m J z‖).choose

/-- Definitional expansion of `nearestGridNode`. -/
theorem nearestGridNode_def {m J : ℕ} (S : Finset (CumulativeGridPoint m J))
    (hS : S.Nonempty) (z : CumulativeGridPoint m J) :
    nearestGridNode S hS z = by
      classical
      exact if z ∈ S then z
        else (Finset.exists_mem_eq_inf' hS fun w ↦ ‖kuhnNode m J w - kuhnNode m J z‖).choose := rfl

/-- `nearestGridNode S hS z` always lies in `S`. -/
theorem nearestGridNode_mem {m J : ℕ} (S : Finset (CumulativeGridPoint m J))
    (hS : S.Nonempty) (z : CumulativeGridPoint m J) : nearestGridNode S hS z ∈ S := by
  classical rw [nearestGridNode_def]; split_ifs with hz
  · exact hz
  · exact (Finset.exists_mem_eq_inf' hS fun w ↦ ‖kuhnNode m J w - kuhnNode m J z‖).choose_spec.1

/-- Identity on `S`: `nearestGridNode S hS z = z` whenever `z ∈ S`. -/
@[simp, grind =] theorem nearestGridNode_of_mem {m J : ℕ} {S : Finset (CumulativeGridPoint m J)}
    (hS : S.Nonempty) {z : CumulativeGridPoint m J} (hz : z ∈ S) : nearestGridNode S hS z = z := by
  classical rw [nearestGridNode_def]; simp [hz]

/-- Metric optimality of `nearestGridNode S hS z` among all `w ∈ S`. -/
theorem norm_kuhnNode_nearestGridNode_sub_le {m J : ℕ}
    (S : Finset (CumulativeGridPoint m J)) (hS : S.Nonempty)
    (z : CumulativeGridPoint m J) {w : CumulativeGridPoint m J} (hw : w ∈ S) :
    ‖kuhnNode m J (nearestGridNode S hS z) - kuhnNode m J z‖ ≤
      ‖kuhnNode m J w - kuhnNode m J z‖ := by
  classical rw [nearestGridNode_def]; split_ifs with hz
  · simp
  · rw [← (Finset.exists_mem_eq_inf' hS fun u ↦ ‖kuhnNode m J u - kuhnNode m J z‖).choose_spec.2]
    exact Finset.inf'_le (f := fun u ↦ ‖kuhnNode m J u - kuhnNode m J z‖) hw

/-- Nearest-node grid extension operator $\mathcal{E}_h$ from `S` to `CumulativeGridPoint m J`. -/
noncomputable def gridExtension {m J : ℕ} {E : Type*} (S : Finset (CumulativeGridPoint m J))
    (hS : S.Nonempty) (g : CumulativeGridPoint m J → E) (z : CumulativeGridPoint m J) : E :=
  g (nearestGridNode S hS z)

/-- Definitional expansion of `gridExtension`. -/
theorem gridExtension_def {m J : ℕ} {E : Type*} (S : Finset (CumulativeGridPoint m J))
    (hS : S.Nonempty) (g : CumulativeGridPoint m J → E) (z : CumulativeGridPoint m J) :
    gridExtension S hS g z = g (nearestGridNode S hS z) := rfl

/-- Pointwise evaluation of `gridExtension`. -/
@[simp, grind =] theorem gridExtension_apply {m J : ℕ} {E : Type*}
    (S : Finset (CumulativeGridPoint m J)) (hS : S.Nonempty)
    (g : CumulativeGridPoint m J → E) (z : CumulativeGridPoint m J) :
    gridExtension S hS g z = g (nearestGridNode S hS z) := rfl

/-- Exact restriction property: `gridExtension S hS g z = g z` for `z ∈ S`. -/
@[grind =] theorem gridExtension_of_mem {m J : ℕ} {E : Type*}
    {S : Finset (CumulativeGridPoint m J)} (hS : S.Nonempty) (g : CumulativeGridPoint m J → E)
    {z : CumulativeGridPoint m J} (hz : z ∈ S) : gridExtension S hS g z = g z := by
  rw [gridExtension_apply, nearestGridNode_of_mem hS hz]

/-- Additivity of `gridExtension` in `g`. -/
theorem gridExtension_add {m J : ℕ} {E : Type*} [Add E]
    (S : Finset (CumulativeGridPoint m J)) (hS : S.Nonempty)
    (g₁ g₂ : CumulativeGridPoint m J → E) (z : CumulativeGridPoint m J) :
    gridExtension S hS (g₁ + g₂) z = gridExtension S hS g₁ z + gridExtension S hS g₂ z := rfl

/-- Scalar homogeneity of `gridExtension` in `g`. -/
theorem gridExtension_smul {m J : ℕ} {E : Type*} [SMul ℝ E]
    (S : Finset (CumulativeGridPoint m J)) (hS : S.Nonempty)
    (c : ℝ) (g : CumulativeGridPoint m J → E) (z : CumulativeGridPoint m J) :
    gridExtension S hS (c • g) z = c • gridExtension S hS g z := rfl

/-- Subtraction linearity of `gridExtension` in `g`. -/
theorem gridExtension_sub {m J : ℕ} {E : Type*} [Sub E]
    (S : Finset (CumulativeGridPoint m J)) (hS : S.Nonempty)
    (g₁ g₂ : CumulativeGridPoint m J → E) (z : CumulativeGridPoint m J) :
    gridExtension S hS (g₁ - g₂) z = gridExtension S hS g₁ z - gridExtension S hS g₂ z := rfl

/-- Maximum-norm stability of `gridExtension`. -/
theorem norm_gridExtension_le {m J : ℕ} {E : Type*} [NormedAddCommGroup E]
    (S : Finset (CumulativeGridPoint m J)) (hS : S.Nonempty)
    (g : CumulativeGridPoint m J → E) {M : ℝ} (hM : ∀ w ∈ S, ‖g w‖ ≤ M)
    (z : CumulativeGridPoint m J) : ‖gridExtension S hS g z‖ ≤ M :=
  hM _ (nearestGridNode_mem S hS z)

/-- Combined stability of `trimmedKuhnInterp` composed with `gridExtension`. -/
theorem norm_trimmedKuhnInterp_gridExtension_le {m J : ℕ} (hJ : 1 ≤ J) {ε : ℝ}
    (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset (CumulativeGridPoint m J)) (hS : S.Nonempty)
    (g : CumulativeGridPoint m J → E) {M : ℝ} (hM : ∀ w ∈ S, ‖g w‖ ≤ M)
    {ρ : EuclideanSpace ℝ (Fin (m + 1))} (hρ : ρ ∈ trimmedSimplexSet m ε) :
    ‖trimmedKuhnInterp m J hJ ε (gridExtension S hS g) ρ‖ ≤ M :=
  norm_trimmedKuhnInterp_le hJ hε (gridExtension S hS g) (norm_gridExtension_le S hS g hM) hρ

end TrimmedTriangulation

/-! ### 3. Nontrivial Witnesses -/

section Witnesses

/-- Active 1D witness (`m = 1`, `J = 2`): interpolating `g(z) = (z 0 : ℝ)^2` at `(1/4, 3/4)`
gives exact midpoint linear interpolation `(0^2 + 1^2) / 2 = 1/2`. -/
theorem kuhnInterp_witness_dim_one_res_two :
    kuhnInterp 1 2 (by omega) (fun z : CumulativeGridPoint 1 2 ↦ ((z.1 0 : ℝ) ^ 2))
      (WithLp.toLp 2 ![((1 : ℝ) / 4), ((3 : ℝ) / 4)]) = 1 / 2 := by
  have hgrid : IsGridKuhnSimplex 1 2 (fun _ ↦ 0) (Equiv.refl (Fin 1)) := fun k ↦
    ⟨fun a b _ ↦ by fin_cases a; fin_cases b; exact le_rfl, fun r ↦ by
      fin_cases r; simp only [kuhnVertex_apply, Equiv.refl_symm, Equiv.refl_apply, zero_add]
      split_ifs <;> omega⟩
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hw0 : ∀ k : Fin 2, 0 ≤ w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hw1 : ∑ k : Fin 2, w k = 1 := by rw [Fin.sum_univ_two]; norm_num [w]
  have hv0 := kuhnVertex_zero (fun _ : Fin 1 ↦ (0 : ℤ)) (Equiv.refl (Fin 1))
  have hv1 : kuhnVertex (fun _ : Fin 1 ↦ (0 : ℤ)) (Equiv.refl (Fin 1)) 1 = fun _ ↦ 1 := by
    simpa using kuhnVertex_last (fun _ : Fin 1 ↦ (0 : ℤ)) (Equiv.refl (Fin 1))
  have hsum : ∑ k : Fin 2, w k • kuhnNode 1 2 (gridKuhnVertex hgrid k) =
      WithLp.toLp 2 ![((1 : ℝ) / 4), ((3 : ℝ) / 4)] := by
    ext i; rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, kuhnNode_apply, kuhnToSimplex_apply,
      coe_gridKuhnVertex, hv0, hv1, w]
    fin_cases i
    · change ![1 / 2, 1 / 2] 0 * ((kuhnBarycentricWeight 1 2 (fun _ ↦ 0) 0 : ℝ) / (2 : ℕ)) +
        ![1 / 2, 1 / 2] 1 * ((kuhnBarycentricWeight 1 2 (fun _ ↦ 1) 0 : ℝ) / (2 : ℕ)) =
        ![1 / 4, 3 / 4] 0
      rw [kuhnBarycentricWeight_succ_zero, kuhnBarycentricWeight_succ_zero]; norm_num
    · change ![1 / 2, 1 / 2] 0 *
          ((kuhnBarycentricWeight 1 2 (fun _ ↦ 0) (Fin.last 1) : ℝ) / (2 : ℕ)) +
        ![1 / 2, 1 / 2] 1 *
          ((kuhnBarycentricWeight 1 2 (fun _ ↦ 1) (Fin.last 1) : ℝ) / (2 : ℕ)) = ![1 / 4, 3 / 4] 1
      rw [kuhnBarycentricWeight_succ_last, kuhnBarycentricWeight_succ_last]; norm_num
  rw [kuhnInterp_eq_sum_of_barycentric (by omega) _ hgrid hw0 hw1 hsum, Fin.sum_univ_two]
  simp only [smul_eq_mul, coe_gridKuhnVertex, hv0, hv1, w]; norm_num

/-- Negative non-tautology witness: `(-1, 2)` does not belong to `stdSimplexSet 1`. -/
theorem exists_notMem_stdSimplexSet_dim_one :
    WithLp.toLp 2 ![(-1 : ℝ), 2] ∉ stdSimplexSet 1 := by
  intro h; have h0 := h.1 0; simp at h0; linarith

end Witnesses

end FiniteElement
