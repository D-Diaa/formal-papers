module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential-Sum Tensor Memory Kernels and Positive-Definite Young Duality

Matrix-analytic and spectral theory of rank-one outer tensors, the symmetric positive-definite
inverse Young inequality, Bessel summability of orthonormal Hilbert-space modal projections, and
countable exponential-sum tensor memory kernels `Matrix.expMemoryKernel` together with the
integrated steady-state tensor `Matrix.expSteadyTensor` on `Matrix ι ι ℝ`.

## Main declarations

- **Rank-one outer tensors**: `Matrix.rankOneOuter`, `Matrix.rankOneOuter_def`,
  `Matrix.rankOneOuter_apply`, `Matrix.rankOneOuter_zero`, `Matrix.rankOneOuter_neg`,
  `Matrix.rankOneOuter_smul`, `Matrix.transpose_rankOneOuter`, `Matrix.isSymm_rankOneOuter`,
  `Matrix.isHermitian_rankOneOuter`, `Matrix.posSemidef_rankOneOuter`,
  `Matrix.posSemidef_smul_rankOneOuter`, `Matrix.mulVec_rankOneOuter`,
  `Matrix.dotProduct_mulVec_rankOneOuter`.
- **Positive-definite inverse Young duality**: `Matrix.PosDef.sub_inv_mulVec_dotProduct_mulVec`,
  `Matrix.PosDef.dotProduct_le_half_add_inv`, `Matrix.PosDef.dotProduct_le_add_inv_of_pos`,
  `Matrix.PosDef.dotProduct_eq_half_add_inv_iff`, `Matrix.PosDef.inner_euclidean_le_half_add_inv`,
  `Matrix.exists_not_dotProduct_le_half_add_inv_of_neg`.
- **Modal projections**: `Matrix.modalProjection`, `Matrix.modalProjection_def`,
  `Matrix.modalProjection_apply`, `Matrix.summable_sq_modalProjection`,
  `Matrix.tsum_sq_modalProjection_le`.
- **Countable exponential-sum memory kernels**: `Matrix.expMemoryKernel`,
  `Matrix.expMemoryKernel_def`, `Matrix.expMemoryKernel_apply`, `Matrix.expSteadyTensor`,
  `Matrix.expSteadyTensor_def`, `Matrix.expSteadyTensor_apply`.
- **Spectral, integral, and `PosDef` transfer properties**: `Matrix.summable_abs_mul_modal`,
  `Matrix.summable_expMemoryKernel_term`, `Matrix.summable_expMemoryKernel_term_of_monotone`,
  `Matrix.summable_expSteadyTensor_term`, `Matrix.summable_expSteadyTensor_term_of_monotone`,
  `Matrix.isSymm_expMemoryKernel`, `Matrix.isHermitian_expMemoryKernel`,
  `Matrix.isSymm_expSteadyTensor`, `Matrix.isHermitian_expSteadyTensor`,
  `Matrix.abs_expMemoryKernel_apply_le_tsum_abs`, `Matrix.abs_expMemoryKernel_apply_le`,
  `Matrix.abs_expMemoryKernel_apply_le_of_monotone`,
  `Matrix.integrableOn_expMemoryKernel_apply_Ioi`,
  `Matrix.setIntegral_Ioi_expMemoryKernel_apply`,
  `Matrix.setIntegral_Ioi_expMemoryKernel_apply_of_monotone`,
  `Matrix.posSemidef_expMemoryKernel`, `Matrix.posSemidef_expMemoryKernel_of_monotone`,
  `Matrix.posSemidef_expSteadyTensor`, `Matrix.posSemidef_expSteadyTensor_of_monotone`,
  `Matrix.posDef_expMemoryKernel_of_posDef_expSteadyTensor`,
  `Matrix.posDef_expMemoryKernel_of_posDef_expSteadyTensor_of_monotone`,
  `Matrix.dotProduct_mulVec_expMemoryKernel`, `Matrix.dotProduct_mulVec_expSteadyTensor`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Rank-One Outer Tensors -/

section RankOneOuter
variable {ι : Type*}

/-- The symmetric rank-one outer tensor `v ⊗ v` with `(i, j)` entry `v i * v j`. -/
def rankOneOuter (v : ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j ↦ v i * v j

/-- Definitional formula for `Matrix.rankOneOuter`. -/
theorem rankOneOuter_def (v : ι → ℝ) : rankOneOuter v = Matrix.of fun i j ↦ v i * v j := rfl

@[simp, grind =] theorem rankOneOuter_apply (v : ι → ℝ) (i j : ι) :
    rankOneOuter v i j = v i * v j := rfl

@[simp, grind =] theorem rankOneOuter_zero : rankOneOuter (0 : ι → ℝ) = 0 := by ext i j; simp

@[simp, grind =] theorem rankOneOuter_neg (v : ι → ℝ) : rankOneOuter (-v) = rankOneOuter v := by
  ext i j; simp

/-- Scaling `v` by `c : ℝ` scales `Matrix.rankOneOuter v` by `c ^ 2`. -/
theorem rankOneOuter_smul (c : ℝ) (v : ι → ℝ) :
    rankOneOuter (c • v) = (c ^ 2) • rankOneOuter v := by
  ext i j; simp only [rankOneOuter_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

@[simp] theorem transpose_rankOneOuter (v : ι → ℝ) : (rankOneOuter v)ᵀ = rankOneOuter v := by
  ext i j; simp [mul_comm]

/-- Every rank-one outer tensor `Matrix.rankOneOuter v` is symmetric. -/
theorem isSymm_rankOneOuter (v : ι → ℝ) : (rankOneOuter v).IsSymm := transpose_rankOneOuter v

/-- Over `ℝ`, every rank-one outer tensor `Matrix.rankOneOuter v` is Hermitian. -/
theorem isHermitian_rankOneOuter (v : ι → ℝ) : (rankOneOuter v).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_rankOneOuter v)

/-- Every rank-one outer tensor `Matrix.rankOneOuter v` is positive semidefinite. -/
theorem posSemidef_rankOneOuter (v : ι → ℝ) : (rankOneOuter v).PosSemidef := by
  refine ⟨isHermitian_rankOneOuter v, fun x ↦ ?_⟩
  have hsq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * rankOneOuter v i j * xj) =
      (∑ i ∈ x.support, x i * v i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, rankOneOuter_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hsq ▸ sq_nonneg _

/-- Scaling `Matrix.rankOneOuter v` by `c ≥ 0` preserves positive semidefiniteness. -/
theorem posSemidef_smul_rankOneOuter (v : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (c • rankOneOuter v).PosSemidef := (posSemidef_rankOneOuter v).smul hc

end RankOneOuter

section RankOneOuterFinite
variable {ι : Type*} [Fintype ι]

/-- Matrix-vector multiplication by `Matrix.rankOneOuter v` projects along `v`. -/
theorem mulVec_rankOneOuter (v x : ι → ℝ) : rankOneOuter v *ᵥ x = (v ⬝ᵥ x) • v := by
  ext i
  simp only [mulVec, dotProduct, rankOneOuter_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The quadratic form of `Matrix.rankOneOuter v` at `x` equals `(v ⬝ᵥ x) ^ 2`. -/
theorem dotProduct_mulVec_rankOneOuter (v x : ι → ℝ) :
    x ⬝ᵥ (rankOneOuter v *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
  rw [mulVec_rankOneOuter, dotProduct_smul, smul_eq_mul, dotProduct_comm x v, sq]

end RankOneOuterFinite

/-! ### 2. Symmetric Positive-Definite Inverse Young Inequality and Sharpness -/

section YoungPosDef
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic completion-of-the-square identity for a symmetric positive-definite real matrix `K`:
`(u - K⁻¹ g)ᵀ K (u - K⁻¹ g) = uᵀ K u + gᵀ K⁻¹ g - 2 (g · u)`. -/
theorem PosDef.sub_inv_mulVec_dotProduct_mulVec {K : Matrix ι ι ℝ} (hK : K.PosDef)
    (g u : ι → ℝ) :
    (u - K⁻¹ *ᵥ g) ⬝ᵥ (K *ᵥ (u - K⁻¹ *ᵥ g)) =
      u ⬝ᵥ (K *ᵥ u) + g ⬝ᵥ (K⁻¹ *ᵥ g) - 2 * (g ⬝ᵥ u) := by
  have hKKinv : K * K⁻¹ = 1 := mul_nonsing_inv K (isUnit_iff_isUnit_det K |>.mp hK.isUnit)
  have hK_mul_inv : K *ᵥ (K⁻¹ *ᵥ g) = g := by rw [mulVec_mulVec, hKKinv, one_mulVec]
  have hcross : (K⁻¹ *ᵥ g) ⬝ᵥ (K *ᵥ u) = g ⬝ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, isHermitian_iff_isSymm.mp hK.isHermitian, hK_mul_inv]
  rw [mulVec_sub, hK_mul_inv, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross,
    dotProduct_comm u g, dotProduct_comm (K⁻¹ *ᵥ g) g]; ring

/-- Symmetric positive-definite inverse Young inequality:
`g ⬝ᵥ u ≤ (1 / 2) * (u ⬝ᵥ (K *ᵥ u)) + (1 / 2) * (g ⬝ᵥ (K⁻¹ *ᵥ g))`. -/
theorem PosDef.dotProduct_le_half_add_inv {K : Matrix ι ι ℝ} (hK : K.PosDef) (g u : ι → ℝ) :
    g ⬝ᵥ u ≤ (1 / 2 : ℝ) * (u ⬝ᵥ (K *ᵥ u)) + (1 / 2 : ℝ) * (g ⬝ᵥ (K⁻¹ *ᵥ g)) := by
  have hnonneg : 0 ≤ (u - K⁻¹ *ᵥ g) ⬝ᵥ (K *ᵥ (u - K⁻¹ *ᵥ g)) := by
    simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg (u - K⁻¹ *ᵥ g)
  rw [hK.sub_inv_mulVec_dotProduct_mulVec g u] at hnonneg; linarith

/-- Weighted positive-definite inverse Young inequality for `ε > 0`:
`g ⬝ᵥ u ≤ (ε / 2) * (u ⬝ᵥ (K *ᵥ u)) + (1 / (2 * ε)) * (g ⬝ᵥ (K⁻¹ *ᵥ g))`. -/
theorem PosDef.dotProduct_le_add_inv_of_pos {K : Matrix ι ι ℝ} (hK : K.PosDef) {ε : ℝ}
    (hε : 0 < ε) (g u : ι → ℝ) :
    g ⬝ᵥ u ≤ (ε / 2) * (u ⬝ᵥ (K *ᵥ u)) + (1 / (2 * ε)) * (g ⬝ᵥ (K⁻¹ *ᵥ g)) := by
  let s : ℝ := Real.sqrt ε
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε.le
  have hbase := hK.dotProduct_le_half_add_inv (s⁻¹ • g) (s • u)
  have h1 : (s⁻¹ • g) ⬝ᵥ (s • u) = g ⬝ᵥ u := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hs_ne, one_mul]
  have h2 : (s • u) ⬝ᵥ (K *ᵥ (s • u)) = ε * (u ⬝ᵥ (K *ᵥ u)) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, hs_sq]
  have h3 : (s⁻¹ • g) ⬝ᵥ (K⁻¹ *ᵥ (s⁻¹ • g)) = ε⁻¹ * (g ⬝ᵥ (K⁻¹ *ᵥ g)) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, hs_sq]
  rw [h1, h2, h3] at hbase
  linarith [show (1 / 2 : ℝ) * (ε * (u ⬝ᵥ (K *ᵥ u))) + (1 / 2 : ℝ) * (ε⁻¹ * (g ⬝ᵥ (K⁻¹ *ᵥ g))) =
    (ε / 2) * (u ⬝ᵥ (K *ᵥ u)) + (1 / (2 * ε)) * (g ⬝ᵥ (K⁻¹ *ᵥ g)) by ring]

/-- Equality holds in `Matrix.PosDef.dotProduct_le_half_add_inv` if and only if `K *ᵥ u = g`. -/
theorem PosDef.dotProduct_eq_half_add_inv_iff {K : Matrix ι ι ℝ} (hK : K.PosDef) (g u : ι → ℝ) :
    g ⬝ᵥ u = (1 / 2 : ℝ) * (u ⬝ᵥ (K *ᵥ u)) + (1 / 2 : ℝ) * (g ⬝ᵥ (K⁻¹ *ᵥ g)) ↔ K *ᵥ u = g := by
  have hKKinv : K * K⁻¹ = 1 := mul_nonsing_inv K (isUnit_iff_isUnit_det K |>.mp hK.isUnit)
  have hK_mul_inv : K *ᵥ (K⁻¹ *ᵥ g) = g := by rw [mulVec_mulVec, hKKinv, one_mulVec]
  have hzero_iff :
      (u - K⁻¹ *ᵥ g) ⬝ᵥ (K *ᵥ (u - K⁻¹ *ᵥ g)) = 0 ↔ K *ᵥ (u - K⁻¹ *ᵥ g) = 0 := by
    simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_zero_iff (x := u - K⁻¹ *ᵥ g)
  have hrhs : K *ᵥ (u - K⁻¹ *ᵥ g) = 0 ↔ K *ᵥ u = g := by rw [mulVec_sub, hK_mul_inv, sub_eq_zero]
  rw [hK.sub_inv_mulVec_dotProduct_mulVec g u, hrhs] at hzero_iff
  exact ⟨fun heq ↦ hzero_iff.mp (by linarith), fun hKu ↦ by linarith [hzero_iff.mpr hKu]⟩

/-- Euclidean `L²` inner-product formulation of the symmetric positive-definite inverse Young
inequality on `EuclideanSpace ℝ ι`. -/
theorem PosDef.inner_euclidean_le_half_add_inv {K : Matrix ι ι ℝ} (hK : K.PosDef)
    (g u : EuclideanSpace ℝ ι) :
    ⟪g, u⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (K *ᵥ u.ofLp), u⟫_ℝ +
      (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (K⁻¹ *ᵥ g.ofLp), g⟫_ℝ := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm u.ofLp g.ofLp]
    using hK.dotProduct_le_half_add_inv g.ofLp u.ofLp

/-- Sharpness counterexample showing `PosDef` cannot be omitted in
`Matrix.PosDef.dotProduct_le_half_add_inv`: on any nonempty finite index type `ι`, `K = -1` is
symmetric, invertible, and negative definite, yet violates the inverse Young inequality. -/
theorem exists_not_dotProduct_le_half_add_inv_of_neg [Nonempty ι] :
    ∃ (K : Matrix ι ι ℝ) (g u : ι → ℝ),
      K.IsSymm ∧ IsUnit K ∧ (∀ x, x ≠ 0 → x ⬝ᵥ (K *ᵥ x) < 0) ∧
        ¬ (g ⬝ᵥ u ≤ (1 / 2 : ℝ) * (u ⬝ᵥ (K *ᵥ u)) + (1 / 2 : ℝ) * (g ⬝ᵥ (K⁻¹ *ᵥ g))) := by
  refine ⟨-(1 : Matrix ι ι ℝ), fun _ ↦ 1, fun _ ↦ 1, by simp [IsSymm], isUnit_one.neg, ?_, ?_⟩
  · intro x hx
    have hpos : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial, one_mulVec] using
        (PosDef.one (n := ι) (R := ℝ)).dotProduct_mulVec_pos hx
    rw [neg_mulVec, one_mulVec, dotProduct_neg]; linarith
  · have hinv : (-(1 : Matrix ι ι ℝ))⁻¹ = -(1 : Matrix ι ι ℝ) := inv_eq_right_inv (by simp)
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hdot : ((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ fun _ : ι ↦ (1 : ℝ)) = (Fintype.card ι : ℝ) := by
      simp [dotProduct]
    rw [hinv, neg_mulVec, one_mulVec, dotProduct_neg, hdot]; linarith

end YoungPosDef

/-! ### 3. Orthonormal Hilbert-Space Modal Projections and Bessel Summability -/

section ModalProjection
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Modal projection `a_{k,i} = ⟪e_i, φ_k⟫_ℝ` of `e : ι → H` against `φ : ℕ → H`. -/
def modalProjection (e : ι → H) (φ : ℕ → H) (k : ℕ) (i : ι) : ℝ := ⟪e i, φ k⟫_ℝ

/-- Definitional formula for `Matrix.modalProjection`. -/
theorem modalProjection_def (e : ι → H) (φ : ℕ → H) :
    modalProjection e φ = fun k i ↦ ⟪e i, φ k⟫_ℝ := rfl

@[simp, grind =] theorem modalProjection_apply (e : ι → H) (φ : ℕ → H) (k : ℕ) (i : ι) :
    modalProjection e φ k i = ⟪e i, φ k⟫_ℝ := rfl

/-- Bessel square-summability of modal projections against an orthonormal sequence `φ : ℕ → H`. -/
theorem summable_sq_modalProjection {φ : ℕ → H} (hφ : Orthonormal ℝ φ) (e : ι → H) (i : ι) :
    Summable fun k ↦ (modalProjection e φ k i) ^ 2 :=
  (hφ.inner_products_summable (e i)).congr fun k ↦ by
    rw [modalProjection_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]

/-- Bessel's inequality for modal projections: `∑' k, (modalProjection e φ k i) ^ 2 ≤ ‖e i‖ ^ 2`. -/
theorem tsum_sq_modalProjection_le {φ : ℕ → H} (hφ : Orthonormal ℝ φ) (e : ι → H) (i : ι) :
    (∑' k, (modalProjection e φ k i) ^ 2) ≤ ‖e i‖ ^ 2 := by
  have h := hφ.tsum_inner_products_le (e i)
  have heq : (fun k ↦ ‖⟪φ k, e i⟫_ℝ‖ ^ 2) = fun k ↦ (modalProjection e φ k i) ^ 2 := by
    ext k; rw [modalProjection_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]
  rwa [heq] at h

end ModalProjection

/-! ### 4. Countable Exponential-Sum Memory Kernels -/

section CountableKernels
variable {ι : Type*}

/-- Countable exponential-sum tensor memory kernel
`K_{ij}(t) = ∑' k, a k i * a k j * exp (-lam k * t)`. -/
def expMemoryKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑' k, a k i * a k j * Real.exp (-lam k * t)

/-- Definitional formula for `Matrix.expMemoryKernel`. -/
theorem expMemoryKernel_def (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (t : ℝ) :
    expMemoryKernel a lam t =
      Matrix.of fun i j ↦ ∑' k, a k i * a k j * Real.exp (-lam k * t) := rfl

@[simp, grind =] theorem expMemoryKernel_apply (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (t : ℝ) (i j : ι) :
    expMemoryKernel a lam t i j = ∑' k, a k i * a k j * Real.exp (-lam k * t) := rfl

/-- Integrated steady-state tensor `K̄_{ij} = ∑' k, a k i * a k j / lam k`. -/
def expSteadyTensor (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑' k, a k i * a k j / lam k

/-- Definitional formula for `Matrix.expSteadyTensor`. -/
theorem expSteadyTensor_def (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) :
    expSteadyTensor a lam = Matrix.of fun i j ↦ ∑' k, a k i * a k j / lam k := rfl

@[simp, grind =] theorem expSteadyTensor_apply (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (i j : ι) :
    expSteadyTensor a lam i j = ∑' k, a k i * a k j / lam k := rfl

end CountableKernels

/-! ### 5. Summability, Cone Properties, Decay, Half-Line Integral, and `PosDef` Transfer -/

section SpectralProperties
variable {ι : Type*}

/-- Under entrywise square-summability `∀ i, Summable fun k ↦ (a k i) ^ 2`, the cross-product
amplitudes `|a k i * a k j|` are summable for all `i, j : ι`. -/
theorem summable_abs_mul_modal {a : ℕ → ι → ℝ} (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2)
    (i j : ι) : Summable fun k ↦ |a k i * a k j| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (((ha i).add (ha j)).mul_left (1 / 2 : ℝ))
  rw [abs_mul]; linarith [sq_nonneg (|a k i| - |a k j|), sq_abs (a k i), sq_abs (a k j)]

private lemma tsum_abs_mul_modal_le {a : ℕ → ι → ℝ} (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2)
    (i j : ι) :
    (∑' k, |a k i * a k j|) ≤ (1 / 2 : ℝ) * ((∑' k, (a k i) ^ 2) + ∑' k, (a k j) ^ 2) := by
  refine ((summable_abs_mul_modal ha i j).tsum_le_tsum (fun k ↦ ?_)
    (((ha i).add (ha j)).mul_left (1 / 2 : ℝ))).trans_eq ?_
  · rw [abs_mul]; linarith [sq_nonneg (|a k i| - |a k j|), sq_abs (a k i), sq_abs (a k j)]
  · rw [tsum_mul_left, (ha i).tsum_add (ha j)]

/-- Absolute summability of the series defining `Matrix.expMemoryKernel a lam t i j` for `0 ≤ t`
under square-summable modal amplitudes and a lower spectral bound `c ≤ lam k`. -/
theorem summable_expMemoryKernel_term {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hlam : ∀ k, c ≤ lam k)
    {t : ℝ} (ht : 0 ≤ t) (i j : ι) :
    Summable fun k ↦ a k i * a k j * Real.exp (-lam k * t) := by
  refine Summable.of_norm_bounded ((summable_abs_mul_modal ha i j).mul_right (Real.exp (-c * t)))
    fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hlam k])) (abs_nonneg _)

/-- Specialization of `Matrix.summable_expMemoryKernel_term` for `Monotone lam`. -/
theorem summable_expMemoryKernel_term_of_monotone {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) (hmono : Monotone lam)
    {t : ℝ} (ht : 0 ≤ t) (i j : ι) :
    Summable fun k ↦ a k i * a k j * Real.exp (-lam k * t) :=
  summable_expMemoryKernel_term ha (fun k ↦ hmono (Nat.zero_le k)) ht i j

/-- Absolute summability of the series defining `Matrix.expSteadyTensor a lam i j` under
square-summable modal amplitudes and a positive spectral floor `0 < c ≤ lam k`. -/
theorem summable_expSteadyTensor_term {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    (i j : ι) : Summable fun k ↦ a k i * a k j / lam k := by
  refine Summable.of_norm_bounded ((summable_abs_mul_modal ha i j).mul_right c⁻¹) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hc (hlam k)), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hc (hlam k)) (abs_nonneg _)

/-- Specialization of `Matrix.summable_expSteadyTensor_term` for `0 < lam 0` and `Monotone lam`. -/
theorem summable_expSteadyTensor_term_of_monotone {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) (hlam₀ : 0 < lam 0) (hmono : Monotone lam)
    (i j : ι) : Summable fun k ↦ a k i * a k j / lam k :=
  summable_expSteadyTensor_term ha hlam₀ (fun k ↦ hmono (Nat.zero_le k)) i j

/-- `Matrix.expMemoryKernel a lam t` is symmetric for all `t : ℝ`. -/
theorem isSymm_expMemoryKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (t : ℝ) :
    (expMemoryKernel a lam t).IsSymm := by ext i j; simp [mul_comm (a _ j)]

/-- Over `ℝ`, `Matrix.expMemoryKernel a lam t` is Hermitian for all `t : ℝ`. -/
theorem isHermitian_expMemoryKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (t : ℝ) :
    (expMemoryKernel a lam t).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_expMemoryKernel a lam t)

/-- `Matrix.expSteadyTensor a lam` is symmetric. -/
theorem isSymm_expSteadyTensor (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) :
    (expSteadyTensor a lam).IsSymm := by ext i j; simp [mul_comm (a _ j)]

/-- Over `ℝ`, `Matrix.expSteadyTensor a lam` is Hermitian. -/
theorem isHermitian_expSteadyTensor (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) :
    (expSteadyTensor a lam).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_expSteadyTensor a lam)

/-- Entrywise exponential decay bound in terms of `∑' k, |a k i * a k j|` for `0 ≤ t`. -/
theorem abs_expMemoryKernel_apply_le_tsum_abs {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hlam : ∀ k, c ≤ lam k)
    {t : ℝ} (ht : 0 ≤ t) (i j : ι) :
    |expMemoryKernel a lam t i j| ≤ Real.exp (-c * t) * ∑' k, |a k i * a k j| := by
  have hnorm := (summable_expMemoryKernel_term ha hlam ht i j).norm
  rw [expMemoryKernel_apply, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum (fun k ↦ ?_)
    ((summable_abs_mul_modal ha i j).mul_left (Real.exp (-c * t)))).trans_eq tsum_mul_left)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hlam k])) (abs_nonneg _)

/-- Entrywise exponential decay bound for `Matrix.expMemoryKernel` in terms of modal `ℓ²` energies
for `0 ≤ t`. -/
theorem abs_expMemoryKernel_apply_le {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hlam : ∀ k, c ≤ lam k)
    {t : ℝ} (ht : 0 ≤ t) (i j : ι) :
    |expMemoryKernel a lam t i j| ≤
      (Real.exp (-c * t) / 2) * ((∑' k, (a k i) ^ 2) + ∑' k, (a k j) ^ 2) := by
  refine (abs_expMemoryKernel_apply_le_tsum_abs ha hlam ht i j).trans ?_
  refine (mul_le_mul_of_nonneg_left (tsum_abs_mul_modal_le ha i j) (Real.exp_pos _).le).trans_eq ?_
  ring

/-- Specialization of `Matrix.abs_expMemoryKernel_apply_le` for `Monotone lam`. -/
theorem abs_expMemoryKernel_apply_le_of_monotone {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) (hmono : Monotone lam)
    {t : ℝ} (ht : 0 ≤ t) (i j : ι) :
    |expMemoryKernel a lam t i j| ≤
      (Real.exp (-lam 0 * t) / 2) * ((∑' k, (a k i) ^ 2) + ∑' k, (a k j) ^ 2) :=
  abs_expMemoryKernel_apply_le ha (fun k ↦ hmono (Nat.zero_le k)) ht i j

/-- Each entry `t ↦ expMemoryKernel a lam t i j` is Lebesgue integrable on `(0, ∞)` under
square-summable modal amplitudes and a positive spectral floor `0 < c ≤ lam k`. -/
theorem integrableOn_expMemoryKernel_apply_Ioi {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    (i j : ι) : IntegrableOn (fun t ↦ expMemoryKernel a lam t i j) (Ioi (0 : ℝ)) := by
  let C : ℝ := ∑' k, |a k i * a k j|
  have hmeas : Measurable fun t : ℝ ↦ expMemoryKernel a lam t i j := by
    simp only [expMemoryKernel_apply]; exact Measurable.tsum fun k ↦ by fun_prop
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul C).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, mul_comm C]
  exact abs_expMemoryKernel_apply_le_tsum_abs ha hlam (le_of_lt ht) i j

/-- Exact half-line integral identity `∫ t in Ioi 0, expMemoryKernel a lam t i j =
expSteadyTensor a lam i j` under square-summable modal amplitudes and a positive spectral floor. -/
theorem setIntegral_Ioi_expMemoryKernel_apply {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    (i j : ι) : ∫ t in Ioi (0 : ℝ), expMemoryKernel a lam t i j = expSteadyTensor a lam i j := by
  let F : ℕ → ℝ → ℝ := fun k t ↦ a k i * a k j * Real.exp (-lam k * t)
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ lt_of_lt_of_le hc (hlam k)
  have hF_int : ∀ k, Integrable (F k) (volume.restrict (Ioi (0 : ℝ))) := fun k ↦
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hlam_pos k)) 0).const_mul (a k i * a k j)
  have hF_norm_int : ∀ k, ∫ t in Ioi (0 : ℝ), ‖F k t‖ = |a k i * a k j| / lam k := by
    intro k
    have heq : (fun t : ℝ ↦ ‖F k t‖) = fun t ↦ |a k i * a k j| * Real.exp (-lam k * t) := by
      ext t; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [heq, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hlam_pos k)) 0]
    simp only [mul_zero, Real.exp_zero, div_neg]; ring
  have hF_sum : Summable fun k ↦ ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    simp_rw [hF_norm_int]
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (abs_nonneg _) (hlam_pos k).le)
      (fun k ↦ ?_) ((summable_abs_mul_modal ha i j).mul_right c⁻¹)
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hc (hlam k)) (abs_nonneg _)
  simp_rw [expMemoryKernel_apply]
  rw [expSteadyTensor_apply, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun k ↦ ?_
  change ∫ t in Ioi (0 : ℝ), (a k i * a k j) * Real.exp (-lam k * t) = a k i * a k j / lam k
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hlam_pos k)) 0]
  simp only [mul_zero, Real.exp_zero, div_neg]; ring

/-- Specialization of `Matrix.setIntegral_Ioi_expMemoryKernel_apply` for `Monotone lam`. -/
theorem setIntegral_Ioi_expMemoryKernel_apply_of_monotone {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) (hlam₀ : 0 < lam 0) (hmono : Monotone lam)
    (i j : ι) : ∫ t in Ioi (0 : ℝ), expMemoryKernel a lam t i j = expSteadyTensor a lam i j :=
  setIntegral_Ioi_expMemoryKernel_apply ha hlam₀ (fun k ↦ hmono (Nat.zero_le k)) i j

private lemma finset_quad_tsum_eq {a : ℕ → ι → ℝ} {w : ℕ → ℝ}
    (hw : ∀ i j, Summable fun k ↦ a k i * a k j * w k) (s : Finset ι) (x : ι → ℝ) :
    (Summable fun k ↦ (∑ i ∈ s, a k i * x i) ^ 2 * w k) ∧
      (∑ i ∈ s, ∑ j ∈ s, x i * (∑' k, a k i * a k j * w k) * x j) =
        ∑' k, (∑ i ∈ s, a k i * x i) ^ 2 * w k := by
  have hterm : ∀ i j, Summable fun k ↦ (x i * x j) * (a k i * a k j * w k) :=
    fun i j ↦ (hw i j).mul_left (x i * x j)
  have hfun : (fun k ↦ (∑ i ∈ s, a k i * x i) ^ 2 * w k) =
      fun k ↦ ∑ i ∈ s, ∑ j ∈ s, (x i * x j) * (a k i * a k j * w k) := by
    ext k; simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hfun ▸ summable_sum fun i _ ↦ summable_sum fun j _ ↦ hterm i j, ?_⟩
  calc
    (∑ i ∈ s, ∑ j ∈ s, x i * (∑' k, a k i * a k j * w k) * x j)
      = ∑ i ∈ s, ∑ j ∈ s, ∑' k, (x i * x j) * (a k i * a k j * w k) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_right_comm, ← tsum_mul_left]
    _ = ∑ i ∈ s, ∑' k, ∑ j ∈ s, (x i * x j) * (a k i * a k j * w k) :=
        Finset.sum_congr rfl fun i _ ↦ (Summable.tsum_finsetSum fun j _ ↦ hterm i j).symm
    _ = ∑' k, ∑ i ∈ s, ∑ j ∈ s, (x i * x j) * (a k i * a k j * w k) :=
        (Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hterm i j).symm
    _ = ∑' k, (∑ i ∈ s, a k i * x i) ^ 2 * w k := by rw [hfun]

/-- `Matrix.expMemoryKernel a lam t` is positive semidefinite for `0 ≤ t` under square-summable
modal amplitudes and a lower spectral bound `c ≤ lam k`. -/
theorem posSemidef_expMemoryKernel {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hlam : ∀ k, c ≤ lam k)
    {t : ℝ} (ht : 0 ≤ t) : (expMemoryKernel a lam t).PosSemidef := by
  refine ⟨isHermitian_expMemoryKernel a lam t, fun x ↦ ?_⟩
  have hquad := (finset_quad_tsum_eq
    (fun i j ↦ summable_expMemoryKernel_term ha hlam ht i j) x.support x).2
  simp only [Finsupp.sum, star_trivial, expMemoryKernel_apply]; rw [hquad]
  exact tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- Specialization of `Matrix.posSemidef_expMemoryKernel` for `Monotone lam`. -/
theorem posSemidef_expMemoryKernel_of_monotone {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) (hmono : Monotone lam)
    {t : ℝ} (ht : 0 ≤ t) : (expMemoryKernel a lam t).PosSemidef :=
  posSemidef_expMemoryKernel ha (fun k ↦ hmono (Nat.zero_le k)) ht

/-- `Matrix.expSteadyTensor a lam` is positive semidefinite under square-summable modal amplitudes
and a positive spectral floor `0 < c ≤ lam k`. -/
theorem posSemidef_expSteadyTensor {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k) :
    (expSteadyTensor a lam).PosSemidef := by
  refine ⟨isHermitian_expSteadyTensor a lam, fun x ↦ ?_⟩
  have hquad := (finset_quad_tsum_eq (w := fun k ↦ (lam k)⁻¹)
    (fun i j ↦ by simpa [div_eq_mul_inv] using summable_expSteadyTensor_term ha hc hlam i j)
    x.support x).2
  simp only [Finsupp.sum, star_trivial, expSteadyTensor_apply, div_eq_mul_inv]; rw [hquad]
  exact tsum_nonneg fun k ↦
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (lt_of_lt_of_le hc (hlam k)).le)

/-- Specialization of `Matrix.posSemidef_expSteadyTensor` for `0 < lam 0` and `Monotone lam`. -/
theorem posSemidef_expSteadyTensor_of_monotone {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) (hlam₀ : 0 < lam 0) (hmono : Monotone lam) :
    (expSteadyTensor a lam).PosSemidef :=
  posSemidef_expSteadyTensor ha hlam₀ (fun k ↦ hmono (Nat.zero_le k))

/-- Strict positive-definiteness transfer from `expSteadyTensor a lam` to `expMemoryKernel a lam t`
at every nonnegative time `0 ≤ t`. -/
theorem posDef_expMemoryKernel_of_posDef_expSteadyTensor {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    (hKbar : (expSteadyTensor a lam).PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (expMemoryKernel a lam t).PosDef := by
  refine ⟨isHermitian_expMemoryKernel a lam t, fun x hx ↦ ?_⟩
  have hsteady_pos := hKbar.2 hx
  have hquad_steady := (finset_quad_tsum_eq (w := fun k ↦ (lam k)⁻¹)
    (fun i j ↦ by simpa [div_eq_mul_inv] using summable_expSteadyTensor_term ha hc hlam i j)
    x.support x).2
  simp only [Finsupp.sum, star_trivial, expSteadyTensor_apply, div_eq_mul_inv] at hsteady_pos
  rw [hquad_steady] at hsteady_pos
  have hex : ∃ k₀, (∑ i ∈ x.support, a k₀ i * x i) ≠ 0 := by
    by_contra h_all; push Not at h_all; simp [h_all] at hsteady_pos
  obtain ⟨k₀, hk₀⟩ := hex
  obtain ⟨hsum_dyn, hquad_dyn⟩ := finset_quad_tsum_eq
    (fun i j ↦ summable_expMemoryKernel_term ha hlam ht i j) x.support x
  simp only [Finsupp.sum, star_trivial, expMemoryKernel_apply]; rw [hquad_dyn]
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hk₀) (Real.exp_pos _))
    (hsum_dyn.le_tsum k₀ fun k _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

/-- Specialization of `Matrix.posDef_expMemoryKernel_of_posDef_expSteadyTensor` for `Monotone lam`
with `0 < lam 0`. -/
theorem posDef_expMemoryKernel_of_posDef_expSteadyTensor_of_monotone {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) (hlam₀ : 0 < lam 0) (hmono : Monotone lam)
    (hKbar : (expSteadyTensor a lam).PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (expMemoryKernel a lam t).PosDef :=
  posDef_expMemoryKernel_of_posDef_expSteadyTensor ha hlam₀
    (fun k ↦ hmono (Nat.zero_le k)) hKbar ht

end SpectralProperties

section SpectralPropertiesFinite
variable {ι : Type*} [Fintype ι]

/-- Exact modal series expansion of `x ⬝ᵥ (expMemoryKernel a lam t *ᵥ x)` for `0 ≤ t`. -/
theorem dotProduct_mulVec_expMemoryKernel {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hlam : ∀ k, c ≤ lam k)
    {t : ℝ} (ht : 0 ≤ t) (x : ι → ℝ) :
    x ⬝ᵥ (expMemoryKernel a lam t *ᵥ x) = ∑' k, (a k ⬝ᵥ x) ^ 2 * Real.exp (-lam k * t) := by
  have hquad := (finset_quad_tsum_eq
    (fun i j ↦ summable_expMemoryKernel_term ha hlam ht i j) Finset.univ x).2
  refine (?_ : x ⬝ᵥ (expMemoryKernel a lam t *ᵥ x) = _).trans
    (hquad.trans (tsum_congr fun k ↦ by simp only [dotProduct]))
  simp only [dotProduct, mulVec, expMemoryKernel_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact modal series expansion of `x ⬝ᵥ (expSteadyTensor a lam *ᵥ x)`. -/
theorem dotProduct_mulVec_expSteadyTensor {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    (x : ι → ℝ) :
    x ⬝ᵥ (expSteadyTensor a lam *ᵥ x) = ∑' k, (a k ⬝ᵥ x) ^ 2 / lam k := by
  have hquad := (finset_quad_tsum_eq (w := fun k ↦ (lam k)⁻¹)
    (fun i j ↦ by simpa [div_eq_mul_inv] using summable_expSteadyTensor_term ha hc hlam i j)
    Finset.univ x).2
  refine (?_ : x ⬝ᵥ (expSteadyTensor a lam *ᵥ x) = _).trans
    (hquad.trans (tsum_congr fun k ↦ by simp only [dotProduct, div_eq_mul_inv]))
  simp only [dotProduct, mulVec, expSteadyTensor_apply, div_eq_mul_inv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end SpectralPropertiesFinite

end Matrix
