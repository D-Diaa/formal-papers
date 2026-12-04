module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.NumericalAnalysis.Approximation.HybridLegendre.Projection

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hybrid Product Integration Matrix and Operational Galerkin Coefficient Matrix

Develops the $L^2([0, 1))$ Gram matrix $L = \int_0^1 B(t) B(t)^{\mathsf{T}}\,\mathrm{d}t$ of the
hybrid Legendre--block-pulse basis vector $B(t)$ and the Galerkin product-projection coefficient
matrix $\widetilde{C}$ approximating $B(t) B(t)^{\mathsf{T}} C \approx \widetilde{C} B(t)$:

* **Hybrid product integration matrix**: `PaperLib.HybridLegendre.gramBlockD`,
  `PaperLib.HybridLegendre.productGramMatrix`, $L^2([0, 1))$ integral identity
  (`PaperLib.HybridLegendre.productGramMatrix_eq_integral`), symmetry, positive definiteness
  (`PaperLib.HybridLegendre.productGramMatrix_posDef`,
  `PaperLib.HybridLegendre.posDef_productGramMatrix`), determinant positivity
  (`PaperLib.HybridLegendre.det_productGramMatrix_pos`), invertibility
  (`PaperLib.HybridLegendre.isUnit_productGramMatrix`), and explicit diagonal inverse
  (`PaperLib.HybridLegendre.inv_productGramMatrix_eq_diagonal`,
  `PaperLib.HybridLegendre.productGramMatrix_mul_inv`,
  `PaperLib.HybridLegendre.inv_mul_productGramMatrix`).
* **Galerkin coefficient matrix $\widetilde{C}$**: `PaperLib.HybridLegendre.coeffMatrix`, entrywise
  $L^2$ projection characterization (`PaperLib.HybridLegendre.hybridProj_hybridVec_mul_dotProduct`),
  bilinear triple-product integral identity
  (`PaperLib.HybridLegendre.integral_hybridVec_mul_dotProduct_mul_dotProduct`), symmetry of
  $\widetilde{C} L$ (`PaperLib.HybridLegendre.coeffMatrix_mul_productGramMatrix_transpose`),
  quadratic projection identity (`PaperLib.HybridLegendre.hybridProj_dotProduct_mul_dotProduct`),
  and block-diagonal vanishing (`PaperLib.HybridLegendre.coeffMatrix_block_vanishing`).
* **Exactness for $r = 1$ vs. obstruction for $r \ge 2$**: exact diagonal identity
  `PaperLib.HybridLegendre.coeffMatrix_one_eq_diagonal` and pointwise equality
  `PaperLib.HybridLegendre.hybridVec_mul_dotProduct_eq_of_r_eq_one` when $r = 1$, contrasted with
  the general degree-counting obstruction
  `PaperLib.HybridLegendre.not_exists_matrix_mul_hybridVec_eq_of_two_le` for all $q \ge 1, r \ge 2$.

## Main definitions

* `PaperLib.HybridLegendre.gramBlockD`: the $r \times r$ diagonal Legendre Gram block.
* `PaperLib.HybridLegendre.productGramMatrix`: the $(qr) \times (qr)$ hybrid product integration
  (Gram) matrix $L = \int_0^1 B(t) B(t)^{\mathsf{T}}\,\mathrm{d}t$.
* `PaperLib.HybridLegendre.coeffMatrix`: the $(qr) \times (qr)$ Galerkin product-projection
  coefficient matrix $\widetilde{C}$.

## Main results

* **Diagonal Gram block & product integration matrix**:
  `PaperLib.HybridLegendre.gramBlockD_def`, `PaperLib.HybridLegendre.gramBlockD_apply`,
  `PaperLib.HybridLegendre.gramBlockD_transpose`, `PaperLib.HybridLegendre.gramBlockD_pos`,
  `PaperLib.HybridLegendre.productGramMatrix_def`,
  `PaperLib.HybridLegendre.productGramMatrix_apply`,
  `PaperLib.HybridLegendre.productGramMatrix_finProdFinEquiv`,
  `PaperLib.HybridLegendre.productGramMatrix_eq_integral`,
  `PaperLib.HybridLegendre.productGramMatrix_transpose`,
  `PaperLib.HybridLegendre.productGramMatrix_pos`,
  `PaperLib.HybridLegendre.productGramMatrix_posDef`,
  `PaperLib.HybridLegendre.posDef_productGramMatrix`,
  `PaperLib.HybridLegendre.det_productGramMatrix_pos`,
  `PaperLib.HybridLegendre.isUnit_productGramMatrix`,
  `PaperLib.HybridLegendre.inv_productGramMatrix_eq_diagonal`,
  `PaperLib.HybridLegendre.inv_productGramMatrix_apply`,
  `PaperLib.HybridLegendre.productGramMatrix_mul_inv`,
  `PaperLib.HybridLegendre.inv_mul_productGramMatrix`.
* **Galerkin coefficient matrix**: `PaperLib.HybridLegendre.coeffMatrix_def`,
  `PaperLib.HybridLegendre.coeffMatrix_apply`,
  `PaperLib.HybridLegendre.coeffMatrix_apply_of_pos`,
  `PaperLib.HybridLegendre.hybridProj_hybridVec_mul_dotProduct`,
  `PaperLib.HybridLegendre.integral_hybridVec_mul_dotProduct_mul_dotProduct`,
  `PaperLib.HybridLegendre.coeffMatrix_mul_productGramMatrix_transpose`,
  `PaperLib.HybridLegendre.hybridProj_dotProduct_mul_dotProduct`,
  `PaperLib.HybridLegendre.coeffMatrix_block_vanishing`.
* **Exactness for $r = 1$ & obstruction for $r \ge 2$**:
  `PaperLib.HybridLegendre.coeffMatrix_one_eq_diagonal`,
  `PaperLib.HybridLegendre.hybridVec_mul_dotProduct_eq_of_r_eq_one`,
  `PaperLib.HybridLegendre.not_exists_matrix_mul_hybridVec_eq_of_two_le`.

## References

* Jie Shen, Tao Tang, and Li-Lian Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011 (DOI: 10.1007/978-3-540-71041-7).
* Z. H. Jiang and W. Schaufelberger, *Block Pulse Functions and Their Applications in Control
  Systems*, Springer, 1992 (DOI: 10.1007/bfb0009162).
* Khosrow Maleknejad and Majid Tavassoli Kajani, *Solving second kind integral equations by
  Galerkin methods with hybrid Legendre and Block-Pulse functions*, Applied Mathematics and
  Computation, 2003 (DOI: 10.1016/s0096-3003(03)00139-5).
* Khosrow Maleknejad, Behnam Basirat, and Elham Hashemizadeh, *Hybrid Legendre polynomials and
  Block-Pulse functions approach for nonlinear Volterra--Fredholm integro-differential equations*,
  Computers & Mathematics with Applications, 2011 (DOI: 10.1016/j.camwa.2011.03.055).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Real Polynomial

namespace PaperLib.HybridLegendre

-- ## Shared integral and coefficient helpers

section Helpers

private lemma intervalIntegrable_of_integrableOn_Ico {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1)) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact hf.mono_set Set.Ioo_subset_Ico_self

private lemma intervalIntegrable_mul_bounded {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo 0 1)))
    (hg_bd : ∀ t, ‖g t‖ ≤ 1) : IntervalIntegrable (fun t ↦ f t * g t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hint : Integrable (fun t ↦ g t * f t) (volume.restrict (Set.Ioo 0 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hf).bdd_mul hg_meas
      (Filter.Eventually.of_forall hg_bd)
  exact hint.congr (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)

private lemma hybridCoeffVec_apply (q r : ℕ) (f : ℝ → ℝ) (j : Fin (q * r)) :
    hybridCoeffVec q r f j =
      (q : ℝ) * (2 * ((finProdFinEquiv.symm j).2 : ℝ) + 1) *
        ∫ s in (0 : ℝ)..1, f s * hybridVec q r s j := rfl

private lemma intervalIntegrable_hybridVec_mul_dotProduct_mul_hybridVec
    (q r : ℕ) (C : Fin (q * r) → ℝ) (i j : Fin (q * r)) :
    IntervalIntegrable
      (fun s ↦ hybridVec q r s i * dotProduct (hybridVec q r s) C * hybridVec q r s j)
      volume 0 1 := by
  have hi_int : IntervalIntegrable (fun s ↦ hybridVec q r s i) volume 0 1 :=
    intervalIntegrable_of_integrableOn_Ico
      ((memLp_hybridVec_coord q r i).integrable one_le_two)
  have hsum_eq : (fun s ↦ hybridVec q r s i * dotProduct (hybridVec q r s) C) =
      ∑ l : Fin (q * r), fun s ↦ C l * (hybridVec q r s i * hybridVec q r s l) := by
    ext s
    simp only [Finset.sum_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h1 : IntervalIntegrable
      (fun s ↦ hybridVec q r s i * dotProduct (hybridVec q r s) C) volume 0 1 := by
    rw [hsum_eq]
    refine IntervalIntegrable.sum Finset.univ fun l _ ↦ ?_
    have hbd : ∀ s, ‖hybridVec q r s l‖ ≤ 1 := fun s ↦ by
      rw [Real.norm_eq_abs, hybridVec_apply]
      exact abs_hybridFun_le_one q _ _ s
    exact (intervalIntegrable_mul_bounded hi_int
      ((measurable_hybridVec_coord q r l).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ico_self le_rfl))
      hbd).const_mul (C l)
  have hbdj : ∀ s, ‖hybridVec q r s j‖ ≤ 1 := fun s ↦ by
    rw [Real.norm_eq_abs, hybridVec_apply]
    exact abs_hybridFun_le_one q _ _ s
  exact intervalIntegrable_mul_bounded h1
    ((measurable_hybridVec_coord q r j).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Set.Ioo_subset_Ico_self le_rfl))
    hbdj

end Helpers

-- ## Hybrid product integration matrix $L = \int_0^1 B(t) B(t)^{\mathsf{T}}\,\mathrm{d}t$

section ProductGramMatrix

/-- The $r \times r$ diagonal Legendre Gram block
$D = \mathrm{diag}\bigl(\frac{1}{q}, \frac{1}{3q}, \dots, \frac{1}{(2r - 1)q}\bigr)$. -/
@[expose]
def gramBlockD (q r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun m : Fin r ↦ 1 / ((q : ℝ) * (2 * (m : ℝ) + 1))

/-- Definitional unfolding of `PaperLib.HybridLegendre.gramBlockD`. -/
lemma gramBlockD_def (q r : ℕ) :
    gramBlockD q r = Matrix.diagonal fun m : Fin r ↦ 1 / ((q : ℝ) * (2 * (m : ℝ) + 1)) := rfl

/-- Entrywise evaluation formula for `PaperLib.HybridLegendre.gramBlockD`. -/
@[grind =]
lemma gramBlockD_apply (q r : ℕ) (m n : Fin r) :
    gramBlockD q r m n = if m = n then 1 / ((q : ℝ) * (2 * (m : ℝ) + 1)) else 0 := by
  rw [gramBlockD_def, Matrix.diagonal_apply]

/-- Symmetry of the diagonal Legendre Gram block `gramBlockD`. -/
theorem gramBlockD_transpose (q r : ℕ) : (gramBlockD q r)ᵀ = gramBlockD q r := by
  ext m n
  simp only [Matrix.transpose_apply, gramBlockD_apply]
  split_ifs with h1 h2 h3 <;> simp_all

/-- Positivity of every diagonal entry of `gramBlockD` when `0 < q`. -/
theorem gramBlockD_pos {q r : ℕ} (hq : 0 < q) (m : Fin r) :
    0 < (gramBlockD q r) m m := by
  rw [gramBlockD_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have _hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  positivity

/-- The $(qr) \times (qr)$ hybrid product integration (Gram) matrix
$L = \int_0^1 B(t) B(t)^{\mathsf{T}}\,\mathrm{d}t = \mathrm{diag}(D, \dots, D)$. -/
@[expose]
def productGramMatrix (q r : ℕ) : Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  Matrix.diagonal fun i : Fin (q * r) ↦
    1 / ((q : ℝ) * (2 * ((finProdFinEquiv.symm i).2 : ℝ) + 1))

/-- Definitional unfolding of `PaperLib.HybridLegendre.productGramMatrix`. -/
lemma productGramMatrix_def (q r : ℕ) :
    productGramMatrix q r =
      Matrix.diagonal fun i : Fin (q * r) ↦
        1 / ((q : ℝ) * (2 * ((finProdFinEquiv.symm i).2 : ℝ) + 1)) := rfl

/-- Entrywise evaluation formula for `PaperLib.HybridLegendre.productGramMatrix`. -/
@[grind =]
lemma productGramMatrix_apply (q r : ℕ) (i j : Fin (q * r)) :
    productGramMatrix q r i j =
      if i = j then 1 / ((q : ℝ) * (2 * ((finProdFinEquiv.symm i).2 : ℝ) + 1)) else 0 := by
  rw [productGramMatrix_def, Matrix.diagonal_apply]

/-- Block-diagonal Kronecker decomposition of `productGramMatrix q r` into $q$ copies of
`gramBlockD q r`. -/
theorem productGramMatrix_finProdFinEquiv (q r : ℕ) (k l : Fin q) (m n : Fin r) :
    productGramMatrix q r (finProdFinEquiv (k, m)) (finProdFinEquiv (l, n)) =
      if k = l then gramBlockD q r m n else 0 := by
  simp only [productGramMatrix_apply, gramBlockD_apply, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- $L^2([0, 1))$ Gram matrix identity: for `0 < q`,
`productGramMatrix q r i j = ∫ t in 0..1, hybridVec q r t i * hybridVec q r t j`. -/
theorem productGramMatrix_eq_integral {q r : ℕ} (hq : 0 < q) (i j : Fin (q * r)) :
    (productGramMatrix q r) i j =
      ∫ t in (0 : ℝ)..1, hybridVec q r t i * hybridVec q r t j := by
  have _ := hq
  rw [productGramMatrix_apply]
  have hfun : (fun t ↦ hybridVec q r t i * hybridVec q r t j) =
      fun t ↦ hybridFun q (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 t *
        hybridFun q (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 t := by
    ext t
    simp only [hybridVec_apply]
  rw [hfun, integral_hybridFun_mul_hybridFun
    (finProdFinEquiv.symm i).1.isLt (finProdFinEquiv.symm j).1.isLt]
  have hiff : ((finProdFinEquiv.symm i).1 : ℕ) = ((finProdFinEquiv.symm j).1 : ℕ) ∧
      ((finProdFinEquiv.symm i).2 : ℕ) = ((finProdFinEquiv.symm j).2 : ℕ) ↔ i = j := by
    rw [Fin.val_inj, Fin.val_inj, ← Prod.ext_iff, Equiv.symm_apply_eq, Equiv.apply_symm_apply]
  split_ifs with h1 h2 h3
  · rw [one_div]
  · exact absurd (hiff.mpr h1) h2
  · exact absurd (hiff.mp h3) h1
  · rfl

/-- Symmetry of `productGramMatrix q r`. -/
theorem productGramMatrix_transpose (q r : ℕ) :
    (productGramMatrix q r)ᵀ = productGramMatrix q r := by
  ext i j
  simp only [Matrix.transpose_apply, productGramMatrix_apply]
  split_ifs with h1 h2 h3 <;> simp_all

/-- Strict positivity of every diagonal entry of `productGramMatrix q r` when `0 < q`. -/
theorem productGramMatrix_pos {q r : ℕ} (hq : 0 < q) (i : Fin (q * r)) :
    0 < (productGramMatrix q r) i i := by
  rw [productGramMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have _hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  positivity

/-- Positive definiteness of `productGramMatrix q r` in quadratic-form notation when `0 < q`. -/
theorem productGramMatrix_posDef {q r : ℕ} (hq : 0 < q) {v : Fin (q * r) → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (productGramMatrix q r *ᵥ v) := by
  have hsum : dotProduct v (productGramMatrix q r *ᵥ v) =
      ∑ i : Fin (q * r), (productGramMatrix q r) i i * (v i) ^ 2 := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      rw [productGramMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [hsum]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (productGramMatrix_pos hq i).le (sq_nonneg (v i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (productGramMatrix_pos hq i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- `Matrix.PosDef` witness for `productGramMatrix q r` when `0 < q`. -/
theorem posDef_productGramMatrix {q r : ℕ} (hq : 0 < q) :
    (productGramMatrix q r).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, productGramMatrix_apply]
    split_ifs with h1 h2 h3 <;> simp_all
  · simpa only [star_trivial] using productGramMatrix_posDef hq hv

/-- Strict positivity of `det (productGramMatrix q r)` when `0 < q`. -/
theorem det_productGramMatrix_pos {q r : ℕ} (hq : 0 < q) :
    0 < (productGramMatrix q r).det := by
  rw [productGramMatrix_def, Matrix.det_diagonal]
  refine Finset.prod_pos fun i _ ↦ ?_
  simpa only [productGramMatrix_apply, ↓reduceIte] using productGramMatrix_pos hq i

/-- Invertibility (`IsUnit`) of `productGramMatrix q r` when `0 < q`. -/
theorem isUnit_productGramMatrix {q r : ℕ} (hq : 0 < q) :
    IsUnit (productGramMatrix q r) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact IsUnit.mk0 _ (det_productGramMatrix_pos hq).ne'

/-- Explicit diagonal inverse of `productGramMatrix q r`. -/
theorem inv_productGramMatrix_eq_diagonal (q r : ℕ) :
    (productGramMatrix q r)⁻¹ =
      Matrix.diagonal fun i : Fin (q * r) ↦
        (q : ℝ) * (2 * ((finProdFinEquiv.symm i).2 : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · ext i
    exact Fin.elim0 (Fin.cast (Nat.zero_mul r) i)
  · set L_inv : Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
      Matrix.diagonal fun i : Fin (q * r) ↦
        (q : ℝ) * (2 * ((finProdFinEquiv.symm i).2 : ℝ) + 1)
    have hmul : productGramMatrix q r * L_inv = 1 := by
      rw [productGramMatrix_def, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · have _hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        have hpos : (q : ℝ) * (2 * ((finProdFinEquiv.symm i).2 : ℝ) + 1) ≠ 0 := by positivity
        exact one_div_mul_cancel hpos
      · rfl
    exact Matrix.inv_eq_right_inv hmul

/-- Entrywise evaluation formula for `(productGramMatrix q r)⁻¹`. -/
@[simp, grind =]
theorem inv_productGramMatrix_apply (q r : ℕ) (i j : Fin (q * r)) :
    (productGramMatrix q r)⁻¹ i j =
      if i = j then (q : ℝ) * (2 * ((finProdFinEquiv.symm i).2 : ℝ) + 1) else 0 := by
  rw [inv_productGramMatrix_eq_diagonal, Matrix.diagonal_apply]

/-- Right inverse identity `productGramMatrix q r * (productGramMatrix q r)⁻¹ = 1` for `0 < q`. -/
theorem productGramMatrix_mul_inv {q r : ℕ} (hq : 0 < q) :
    productGramMatrix q r * (productGramMatrix q r)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (productGramMatrix q r)
    (IsUnit.mk0 _ (det_productGramMatrix_pos hq).ne')

/-- Left inverse identity `(productGramMatrix q r)⁻¹ * productGramMatrix q r = 1` for `0 < q`. -/
theorem inv_mul_productGramMatrix {q r : ℕ} (hq : 0 < q) :
    (productGramMatrix q r)⁻¹ * productGramMatrix q r = 1 :=
  Matrix.nonsing_inv_mul (productGramMatrix q r)
    (IsUnit.mk0 _ (det_productGramMatrix_pos hq).ne')

end ProductGramMatrix

-- ## Galerkin coefficient matrix $\widetilde{C}$

section CoeffMatrix

/-- The $(qr) \times (qr)$ Galerkin coefficient matrix $\widetilde{C}$ associated to a coefficient
vector $C \in \mathbb{R}^{qr}$, whose $i$-th row consists of the hybrid Fourier coefficients of
$s \mapsto B_{(i)}(s)\,(B(s)^{\mathsf{T}} C)$:
$\widetilde{C}_{ij} = L_{jj}^{-1} \int_0^1 B_{(i)}(s)(B(s)^{\mathsf{T}} C)B_{(j)}(s)\,\mathrm{d}s$.
-/
@[expose]
def coeffMatrix (q r : ℕ) (C : Fin (q * r) → ℝ) : Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  fun i j ↦ ((productGramMatrix q r) j j)⁻¹ *
    ∫ s in (0 : ℝ)..1,
      hybridVec q r s i * dotProduct (hybridVec q r s) C * hybridVec q r s j

/-- Definitional unfolding of `PaperLib.HybridLegendre.coeffMatrix`. -/
lemma coeffMatrix_def (q r : ℕ) (C : Fin (q * r) → ℝ) :
    coeffMatrix q r C =
      fun i j ↦ ((productGramMatrix q r) j j)⁻¹ *
        ∫ s in (0 : ℝ)..1,
          hybridVec q r s i * dotProduct (hybridVec q r s) C * hybridVec q r s j := rfl

/-- Entrywise evaluation formula for `PaperLib.HybridLegendre.coeffMatrix`. -/
@[grind =]
lemma coeffMatrix_apply (q r : ℕ) (C : Fin (q * r) → ℝ) (i j : Fin (q * r)) :
    coeffMatrix q r C i j =
      ((productGramMatrix q r) j j)⁻¹ *
        ∫ s in (0 : ℝ)..1,
          hybridVec q r s i * dotProduct (hybridVec q r s) C * hybridVec q r s j := rfl

/-- Simplified entrywise evaluation formula for `PaperLib.HybridLegendre.coeffMatrix` when
`0 < q`. -/
theorem coeffMatrix_apply_of_pos {q r : ℕ} (hq : 0 < q) (C : Fin (q * r) → ℝ)
    (i j : Fin (q * r)) :
    coeffMatrix q r C i j =
      (q : ℝ) * (2 * ((finProdFinEquiv.symm j).2 : ℝ) + 1) *
        ∫ s in (0 : ℝ)..1,
          hybridVec q r s i * dotProduct (hybridVec q r s) C * hybridVec q r s j := by
  have _ := hq
  rw [coeffMatrix_apply, productGramMatrix_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_div, inv_inv]

/-- Row-wise $L^2([0, 1))$ projection identity for $\widetilde{C}$: for every `0 < q`, `C`, `i`, and
`t ∈ [0, 1)`, the hybrid $L^2$ projection of $s \mapsto B_{(i)}(s)\,(B(s)^{\mathsf{T}} C)$ equals
$(\widetilde{C} B(t))_i$. -/
theorem hybridProj_hybridVec_mul_dotProduct {q r : ℕ} (hq : 0 < q) (C : Fin (q * r) → ℝ)
    (i : Fin (q * r)) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    hybridProj q r (fun s ↦ hybridVec q r s i * dotProduct (hybridVec q r s) C) t =
      (coeffMatrix q r C *ᵥ hybridVec q r t) i := by
  have _ := ht
  rw [hybridProj_apply, dotProduct, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hybridCoeffVec_apply, coeffMatrix_apply_of_pos hq]

/-- Bilinear triple-product integral identity:
$\int_0^1 B_{(i)}(s)\,(B(s)^{\mathsf{T}} C)\,(B(s)^{\mathsf{T}} W)\,\mathrm{d}s
= (\widetilde{C} L W)_i$. -/
theorem integral_hybridVec_mul_dotProduct_mul_dotProduct {q r : ℕ} (hq : 0 < q)
    (C W : Fin (q * r) → ℝ) (i : Fin (q * r)) :
    ∫ s in (0 : ℝ)..1,
        hybridVec q r s i * dotProduct (hybridVec q r s) C * dotProduct (hybridVec q r s) W =
      ((coeffMatrix q r C * productGramMatrix q r) *ᵥ W) i := by
  have hsum_fn :
      (fun s ↦ hybridVec q r s i * dotProduct (hybridVec q r s) C *
        dotProduct (hybridVec q r s) W) =
      fun s ↦ ∑ j : Fin (q * r),
        W j * (hybridVec q r s i * dotProduct (hybridVec q r s) C * hybridVec q r s j) := by
    ext s
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_fn, intervalIntegral.integral_finsetSum fun j _ ↦
      (intervalIntegrable_hybridVec_mul_dotProduct_mul_hybridVec q r C i j).const_mul (W j)]
  change _ = ∑ j : Fin (q * r), (coeffMatrix q r C * productGramMatrix q r) i j * W j
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [coeffMatrix_apply]
    have hinv : (productGramMatrix q r j j)⁻¹ * productGramMatrix q r j j = 1 :=
      inv_mul_cancel₀ (productGramMatrix_pos hq j).ne'
    linear_combination
      (W j * ∫ s in (0 : ℝ)..1,
        hybridVec q r s i * dotProduct (hybridVec q r s) C * hybridVec q r s j) * hinv.symm
  · intro l _ hlj
    rw [productGramMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlj, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Symmetry of $\widetilde{C} L$:
$(\widetilde{C} L)^{\mathsf{T}} = \widetilde{C} L$ when `0 < q`. -/
theorem coeffMatrix_mul_productGramMatrix_transpose {q r : ℕ} (hq : 0 < q)
    (C : Fin (q * r) → ℝ) :
    (coeffMatrix q r C * productGramMatrix q r)ᵀ =
      coeffMatrix q r C * productGramMatrix q r := by
  have hentry : ∀ a b : Fin (q * r),
      (coeffMatrix q r C * productGramMatrix q r) a b =
        ∫ s in (0 : ℝ)..1,
          hybridVec q r s a * dotProduct (hybridVec q r s) C * hybridVec q r s b := by
    intro a b
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [coeffMatrix_apply, mul_right_comm,
        inv_mul_cancel₀ (productGramMatrix_pos hq b).ne', one_mul]
    · intro l _ hlb
      rw [productGramMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlb, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ b) hmem
  ext i j
  rw [Matrix.transpose_apply, hentry j i, hentry i j]
  refine intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Quadratic hybrid projection identity: for all `0 < q`, `C`, `W`, and `t ∈ [0, 1)`,
$\Pi_{q, r}\bigl((C^{\mathsf{T}} B)(W^{\mathsf{T}} B)\bigr)(t)
= B(t)^{\mathsf{T}} \widetilde{C}^{\mathsf{T}} W$. -/
theorem hybridProj_dotProduct_mul_dotProduct {q r : ℕ} (hq : 0 < q)
    (C W : Fin (q * r) → ℝ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    hybridProj q r
        (fun s ↦ dotProduct C (hybridVec q r s) * dotProduct W (hybridVec q r s)) t =
      dotProduct (hybridVec q r t) ((coeffMatrix q r C)ᵀ *ᵥ W) := by
  have _ := ht
  rw [hybridProj_apply, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (hybridVec q r t j)]
  congr 1
  rw [hybridCoeffVec_apply]
  have hsum_fn :
      (fun s ↦ (dotProduct C (hybridVec q r s) * dotProduct W (hybridVec q r s)) *
        hybridVec q r s j) =
      fun s ↦ ∑ i : Fin (q * r),
        W i * (hybridVec q r s i * dotProduct (hybridVec q r s) C * hybridVec q r s j) := by
    ext s
    rw [dotProduct_comm C (hybridVec q r s)]
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum_fn, intervalIntegral.integral_finsetSum fun i _ ↦
      (intervalIntegrable_hybridVec_mul_dotProduct_mul_hybridVec q r C i j).const_mul (W i),
    Finset.mul_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, Matrix.transpose_apply,
    coeffMatrix_apply_of_pos hq]
  ring

/-- Block-diagonal structure of $\widetilde{C}$: entries coupling distinct subintervals $k \ne l$
vanish identically. -/
theorem coeffMatrix_block_vanishing {q r : ℕ} (hq : 0 < q) (C : Fin (q * r) → ℝ)
    {k l : Fin q} (hkl : k ≠ l) (m n : Fin r) :
    coeffMatrix q r C (finProdFinEquiv (k, m)) (finProdFinEquiv (l, n)) = 0 := by
  rw [coeffMatrix_apply_of_pos hq]
  have hzero : ∫ s in (0 : ℝ)..1,
      hybridVec q r s (finProdFinEquiv (k, m)) * dotProduct (hybridVec q r s) C *
        hybridVec q r s (finProdFinEquiv (l, n)) = 0 := by
    have hfun : (fun s ↦ hybridVec q r s (finProdFinEquiv (k, m)) *
          dotProduct (hybridVec q r s) C * hybridVec q r s (finProdFinEquiv (l, n))) =
        fun _ ↦ (0 : ℝ) := by
      ext s
      rw [hybridVec_finProdFinEquiv, hybridVec_finProdFinEquiv, hybridFun_apply, hybridFun_apply]
      have hbp : blockPulse q k s * blockPulse q l s = 0 := by
        rw [blockPulse_mul_blockPulse,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.val_ne_of_ne hkl)]
      calc
        blockPulse q k s * (Polynomial.legendre m).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1) *
            dotProduct (hybridVec q r s) C *
            (blockPulse q l s * (Polynomial.legendre n).eval (2 * (q : ℝ) * s - 2 * (l : ℝ) - 1))
          = (blockPulse q k s * blockPulse q l s) *
              ((Polynomial.legendre m).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1) *
               dotProduct (hybridVec q r s) C *
               (Polynomial.legendre n).eval (2 * (q : ℝ) * s - 2 * (l : ℝ) - 1)) := by ring
        _ = 0 := by rw [hbp, zero_mul]
    rw [hfun, intervalIntegral.integral_zero]
  rw [hzero, mul_zero]

end CoeffMatrix

-- ## Exact pointwise equality for $r = 1$ vs. obstruction for $r \ge 2$

section ExactnessAndObstruction

private lemma hybridVec_r_one_eq_blockPulse (q : ℕ) (k : Fin q) (m : Fin 1) (s : ℝ) :
    hybridVec q 1 s (finProdFinEquiv (k, m)) = blockPulse q k s := by
  have hm : m = 0 := Subsingleton.elim _ _
  subst hm
  rw [hybridVec_finProdFinEquiv, hybridFun_apply, Fin.val_zero, Polynomial.legendre_zero,
    Polynomial.eval_one, mul_one]

private lemma intervalIntegrable_blockPulse (q k : ℕ) :
    IntervalIntegrable (blockPulse q k) volume 0 1 := by
  have hfun : blockPulse q k = hybridFun q k 0 := by
    ext s
    simp [hybridFun_apply]
  rw [hfun]
  exact intervalIntegrable_of_integrableOn_Ico
    ((memLp_hybridFun q k 0).integrable one_le_two)

/-- For $r = 1$ (pure block-pulse basis), $\widetilde{C} = \mathrm{diag}(C)$. -/
theorem coeffMatrix_one_eq_diagonal {q : ℕ} (hq : 0 < q) (C : Fin (q * 1) → ℝ) :
    coeffMatrix q 1 C = Matrix.diagonal C := by
  ext i j
  obtain ⟨⟨k, m⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨l, n⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hm : m = 0 := Subsingleton.elim _ _
  have hn : n = 0 := Subsingleton.elim _ _
  subst hm hn
  rw [coeffMatrix_apply_of_pos hq, Matrix.diagonal_apply, Equiv.symm_apply_apply, Fin.val_zero]
  have hsum_fn :
      (fun s ↦ hybridVec q 1 s (finProdFinEquiv (k, 0)) *
        dotProduct (hybridVec q 1 s) C * hybridVec q 1 s (finProdFinEquiv (l, 0))) =
      fun s ↦ ∑ p : Fin q, C (finProdFinEquiv (p, 0)) *
        (blockPulse q k s * blockPulse q p s * blockPulse q l s) := by
    ext s
    simp only [hybridVec_r_one_eq_blockPulse, dotProduct,
      ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hint_term : ∀ p : Fin q, IntervalIntegrable
      (fun s ↦ C (finProdFinEquiv (p, 0)) *
        (blockPulse q k s * blockPulse q p s * blockPulse q l s)) volume 0 1 := by
    intro p
    have h1 : IntervalIntegrable (fun s ↦ blockPulse q k s * blockPulse q p s) volume 0 1 := by
      simp_rw [blockPulse_mul_blockPulse]
      split_ifs
      · exact intervalIntegrable_blockPulse q k
      · exact intervalIntegrable_const
    exact (intervalIntegrable_mul_bounded h1
      ((measurable_blockPulse q l).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ico_self le_rfl))
      fun s ↦ by simpa only [Real.norm_eq_abs] using abs_blockPulse_le_one q l s).const_mul _
  rw [hsum_fn, intervalIntegral.integral_finsetSum fun p _ ↦ hint_term p]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single k]
    · rw [intervalIntegral.integral_const_mul]
      have hbp : (fun s ↦ blockPulse q k s * blockPulse q k s * blockPulse q k s) =
          blockPulse q k := by
        ext s
        simp only [blockPulse_mul_blockPulse, ↓reduceIte]
      rw [hbp, integral_blockPulse k.isLt]
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      field_simp [hq_pos.ne']
      simp
    · intro p _ hpk
      rw [intervalIntegral.integral_const_mul]
      have hbp : (fun s ↦ blockPulse q k s * blockPulse q p s * blockPulse q k s) =
          fun _ ↦ 0 := by
        ext s
        simp only [blockPulse_mul_blockPulse,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.val_ne_of_ne hpk.symm), zero_mul]
      rw [hbp, intervalIntegral.integral_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem
  · have hne_idx : finProdFinEquiv (k, (0 : Fin 1)) ≠ finProdFinEquiv (l, 0) := by
      intro h
      exact hkl (Prod.mk.inj (finProdFinEquiv.injective h)).1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_idx]
    have hsum0 : ∑ p : Fin q, ∫ s in (0 : ℝ)..1,
        C (finProdFinEquiv (p, 0)) *
          (blockPulse q k s * blockPulse q p s * blockPulse q l s) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hbp : (fun s ↦ C (finProdFinEquiv (p, 0)) *
            (blockPulse q k s * blockPulse q p s * blockPulse q l s)) = fun _ ↦ 0 := by
        ext s
        simp only [blockPulse_mul_blockPulse]
        split_ifs with h1
        · rw [blockPulse_mul_blockPulse,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.val_ne_of_ne hkl), mul_zero]
        · simp
      rw [hbp, intervalIntegral.integral_zero]
    rw [hsum0, mul_zero]

/-- Exact pointwise product identity for $r = 1$:
$B(t) B(t)^{\mathsf{T}} C = \widetilde{C} B(t)$ holds identically on $\mathbb{R}$ when $r = 1$. -/
theorem hybridVec_mul_dotProduct_eq_of_r_eq_one {q : ℕ} (hq : 0 < q)
    (C : Fin (q * 1) → ℝ) (t : ℝ) (i : Fin (q * 1)) :
    hybridVec q 1 t i * dotProduct (hybridVec q 1 t) C =
      (coeffMatrix q 1 C *ᵥ hybridVec q 1 t) i := by
  rw [coeffMatrix_one_eq_diagonal hq, Matrix.mulVec_diagonal]
  obtain ⟨⟨k, m⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hm : m = 0 := Subsingleton.elim _ _
  subst hm
  rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, hybridVec_r_one_eq_blockPulse]
  rw [Finset.mul_sum, Finset.sum_eq_single k]
  · rw [← mul_assoc, blockPulse_mul_blockPulse, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_comm]
  · intro p _ hpk
    rw [← mul_assoc, blockPulse_mul_blockPulse,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.val_ne_of_ne hpk.symm), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

/-- General obstruction for $r \ge 2$: for every $q \ge 1$ and $r \ge 2$, taking
$C = e_{(0, r - 1)}$ (supported on the highest-degree Legendre mode $P_{r-1}$ of the first
subinterval), there exists **no** matrix $M \in \mathbb{R}^{(qr) \times (qr)}$ satisfying
$B(t) B(t)^{\mathsf{T}} C = M B(t)$ pointwise on $[0, 1)$, because $(P_{r-1})^2$ has degree
$2(r - 1) > r - 1$. -/
theorem not_exists_matrix_mul_hybridVec_eq_of_two_le {q r : ℕ} (hq : 0 < q) (hr : 2 ≤ r) :
    let idx : Fin (q * r) := finProdFinEquiv (⟨0, hq⟩, ⟨r - 1, by omega⟩)
    let C : Fin (q * r) → ℝ := Pi.single idx 1
    ¬ ∃ M : Matrix (Fin (q * r)) (Fin (q * r)) ℝ,
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ i,
        hybridVec q r t i * dotProduct (hybridVec q r t) C = (M *ᵥ hybridVec q r t) i := by
  intro idx C ⟨M, hM⟩
  let k₀ : Fin q := ⟨0, hq⟩
  let m₀ : Fin r := ⟨r - 1, by omega⟩
  have hidx_def : idx = finProdFinEquiv (k₀, m₀) := rfl
  let Q : ℝ[X] := ∑ m : Fin r,
    Polynomial.C (M idx (finProdFinEquiv (k₀, m))) * Polynomial.legendre m
  have hagree : ∀ u ∈ Set.Ico (-1 : ℝ) 1,
      ((Polynomial.legendre (r - 1)) ^ 2).eval u = Q.eval u := by
    intro u hu
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    let t : ℝ := (u + 1) / (2 * (q : ℝ))
    have ht_sub : t ∈ subinterval q k₀ := by
      rw [mem_subinterval_iff]
      change ((0 : ℕ) : ℝ) / q ≤ t ∧ t < (((0 : ℕ) : ℝ) + 1) / q
      rw [Nat.cast_zero, zero_div, zero_add]
      refine ⟨div_nonneg (by linarith [hu.1]) (by positivity), ?_⟩
      dsimp [t]
      rw [div_lt_div_iff₀ (by positivity) hq_pos]
      nlinarith [hu.2, hq_pos]
    have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := subinterval_subset_Ico hq ht_sub
    have hu_eq : 2 * (q : ℝ) * t - 2 * ((k₀ : ℕ) : ℝ) - 1 = u := by
      dsimp [t, k₀]
      field_simp [hq_pos.ne']
      ring
    have hbp0 : blockPulse q k₀ t = 1 := blockPulse_of_mem hq ht_sub
    have hpt := hM t ht_Ico idx
    have hdot : dotProduct (hybridVec q r t) C = hybridVec q r t idx := by
      rw [dotProduct, Finset.sum_eq_single idx]
      · simp [C]
      · intro j _ hj
        simp [C, Pi.single_eq_of_ne hj]
      · intro hmem
        exact absurd (Finset.mem_univ idx) hmem
    have hlhs : hybridVec q r t idx * dotProduct (hybridVec q r t) C =
        ((Polynomial.legendre (r - 1)) ^ 2).eval u := by
      rw [hdot, hidx_def, hybridVec_finProdFinEquiv, hybridFun_apply, hbp0, one_mul, hu_eq,
        Polynomial.eval_pow, sq]
    have hrhs : (M *ᵥ hybridVec q r t) idx = Q.eval u := by
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
        Finset.sum_eq_single k₀]
      · dsimp only [Q]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          hybridVec_finProdFinEquiv, hybridFun_apply, hbp0, one_mul, hu_eq]
      · intro k _ hk
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [hybridVec_finProdFinEquiv, hybridFun_apply]
        have hnot : t ∉ subinterval q k :=
          Set.disjoint_left.mp (pairwise_disjoint_subinterval q (Fin.val_ne_of_ne hk.symm)) ht_sub
        rw [blockPulse_of_notMem hnot, zero_mul, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ k₀) hmem
    linarith [hpt, hlhs, hrhs]
  have hpoly_eq : (Polynomial.legendre (r - 1)) ^ 2 = Q :=
    Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.Ico_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun u hu ↦ hagree u hu)
  have hP_ne : Polynomial.legendre (r - 1) ≠ 0 := Polynomial.legendre_ne_zero (r - 1)
  have hdeg_lhs : ((Polynomial.legendre (r - 1)) ^ 2).natDegree = 2 * (r - 1) := by
    rw [Polynomial.natDegree_pow' (by simp [hP_ne]), Polynomial.natDegree_legendre]
  have hdeg_rhs : Q.natDegree ≤ r - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_legendre]
    exact Nat.le_sub_one_of_lt m.isLt
  rw [hpoly_eq] at hdeg_lhs
  omega

-- Concrete obstruction witness at `q = 1, r = 2`: taking `C = (0, 1)ᵀ`, there is no
-- `2 × 2` matrix `M` with `B(t) B(t)ᵀ C = M B(t)` for all `t ∈ [0, 1)`.
example :
    let idx : Fin (1 * 2) := finProdFinEquiv (⟨0, zero_lt_one⟩, ⟨1, by omega⟩)
    let C : Fin (1 * 2) → ℝ := Pi.single idx 1
    ¬ ∃ M : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ,
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ i,
        hybridVec 1 2 t i * dotProduct (hybridVec 1 2 t) C = (M *ᵥ hybridVec 1 2 t) i :=
  not_exists_matrix_mul_hybridVec_eq_of_two_le zero_lt_one le_rfl

-- Concrete non-vacuity witness at `q = 1, r = 2` for `productGramMatrix` and its inverse:
-- `L_{0, 0} = 1`, `L_{1, 1} = 1 / 3`, `(L⁻¹)_{0, 0} = 1`, and `(L⁻¹)_{1, 1} = 3`.
example :
    productGramMatrix 1 2 0 0 = 1 ∧
      productGramMatrix 1 2 1 1 = 1 / 3 ∧
      (productGramMatrix 1 2)⁻¹ 0 0 = 1 ∧
      (productGramMatrix 1 2)⁻¹ 1 1 = 3 := by
  have h0 : (finProdFinEquiv.symm (0 : Fin (1 * 2))).2 = 0 := rfl
  have h1 : (finProdFinEquiv.symm (1 : Fin (1 * 2))).2 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [productGramMatrix_apply, h0]
  · simp [productGramMatrix_apply, h1]; norm_num
  · rw [inv_productGramMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h0]; norm_num
  · rw [inv_productGramMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h1]; norm_num

end ExactnessAndObstruction

end PaperLib.HybridLegendre
