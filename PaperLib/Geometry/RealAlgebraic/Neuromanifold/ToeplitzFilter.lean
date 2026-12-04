module

public import TauCeti.Geometry.Neuromanifold.Convolution.Linear
public import TauCeti.Geometry.Neuromanifold.Neurovariety

import TauCeti.Geometry.Neuromanifold.Convolution.Composition

/-!
# Polynomial Filter Algebra and Factorization of Linear Convolutional Networks

This file develops the univariate polynomial dictionary for one-dimensional valid convolutional
layers (`TauCeti.Neuromanifold.convolution` and `TauCeti.Neuromanifold.convolutionMatrix`), exact
composition of strided convolutions via dilated polynomial multiplication, bounded-degree univariate
polynomial factorization over algebraically closed fields, surjectivity and neuromanifold collapse
of unit-stride linear convolutional networks, Zariski closedness (`IsAlgebraicImage`) of flattened
convolutional matrix parametrizations, and the Segre quadric obstruction for initial stride two.

## Main declarations

* `PaperLib.Neuromanifold.filterPolynomial`, `PaperLib.Neuromanifold.truncateFilter`,
  `PaperLib.Neuromanifold.filterPolynomialEquiv`: `R`-linear filter-polynomial map, truncation
  left inverse, and `R`-linear equivalence `(Fin k → R) ≃ₗ[R] Polynomial.degreeLT R k`.
* `PaperLib.Neuromanifold.stridedCompositeFilter`: composite filter `w₂ ⊛_{s₁} w₁` of length
  `s₁ * (k₂ - 1) + k₁`.
* `PaperLib.Neuromanifold.valid_length_comp`,
  `PaperLib.Neuromanifold.compose_convolution_convolution`,
  `PaperLib.Neuromanifold.convolutionMatrix_mul_convolutionMatrix`: valid-window arithmetic and
  two-layer strided convolution composition.
* `PaperLib.Neuromanifold.convolutionMatrixLinearMap`,
  `PaperLib.Neuromanifold.convolutionMatrixLeftInv`,
  `PaperLib.Neuromanifold.convolution_injective_of_pos`,
  `PaperLib.Neuromanifold.convolutionMatrix_injective_of_pos`: `R`-linear left inverse and
  injectivity of positive-output valid convolutions.
* `PaperLib.Neuromanifold.exists_mul_eq_of_coeff_eq_zero_of_gt`: bounded-degree polynomial
  factorization `p = f * g` over algebraically closed fields.
* `PaperLib.Neuromanifold.iteratedUnitStrideLength`,
  `PaperLib.Neuromanifold.iteratedUnitStrideFilter`,
  `PaperLib.Neuromanifold.surjective_stridedCompositeFilter_one`,
  `PaperLib.Neuromanifold.surjective_iteratedUnitStrideFilter`: iterated unit-stride filter
  composition and its surjectivity over algebraically closed fields.
* `PaperLib.Neuromanifold.realizedFunctions_compose_convolution_unit_stride`,
  `PaperLib.Neuromanifold.isAlgebraicImage_uncurry_convolutionMatrix`,
  `PaperLib.Neuromanifold.isAlgebraicImage_uncurry_convolutionMatrix_mul_unit_stride`,
  `PaperLib.Neuromanifold.ConvolutionSpec.realizedFunctions_realizeWeights_of_unit_stride`:
  unit-stride neuromanifold collapse and Zariski closedness of flattened matrix parametrizations.
* `PaperLib.Neuromanifold.stridedCompositeFilter_two_two_mul_eq`,
  `PaperLib.Neuromanifold.not_surjective_stridedCompositeFilter_two`,
  `PaperLib.Neuromanifold.range_stridedCompositeFilter_two_eq_segreQuadric`,
  `PaperLib.Neuromanifold.isAlgebraicImage_stridedCompositeFilter_two`: Segre quadric obstruction,
  non-surjectivity, exact quadric locus, and Zariski closedness at `s₁ = k₁ = k₂ = 2`.

## References

* K. Kohn, T. Merkh, G. Montúfar, M. Trager, *Geometry of Linear Convolutional Networks*,
  SIAM J. Appl. Algebra Geom. **6** (2022), no. 3, 368–406, DOI `10.1137/21m1441183`.
* J. Kileel, M. Trager, J. Bruna, *On the Expressive Power of Deep Polynomial Neural Networks*,
  Adv. Neural Inf. Process. Syst. **32** (2019), arXiv:1905.12207.
* J. M. Landsberg, *Tensors: Geometry and Applications*, Grad. Stud. Math. **128**, Amer. Math.
  Soc., 2011, DOI `10.1090/gsm/128`.
* R. Hartshorne, *Algebraic Geometry*, Springer-Verlag, New York, 1977, ISBN 0-387-90244-9,
  DOI `10.1007/978-1-4757-3849-0`.
-/

public section

noncomputable section

namespace PaperLib.Neuromanifold

open TauCeti.Neuromanifold

/-! ### Filter polynomials, truncated filters, and strided composite filters -/

section FilterPolynomial

variable {R : Type*} [Semiring R]

/-- The univariate filter polynomial `∑ j : Fin k, monomial j (w j)` of `w : Fin k → R`. -/
def filterPolynomial {k : ℕ} : (Fin k → R) →ₗ[R] Polynomial R where
  toFun w := ∑ j : Fin k, Polynomial.monomial j.val (w j)
  map_add' w₁ w₂ := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c w := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- Definitional expansion of `filterPolynomial` as a sum of monomials. -/
theorem filterPolynomial_def {k : ℕ} (w : Fin k → R) :
    filterPolynomial w = ∑ j : Fin k, Polynomial.monomial j.val (w j) := by rfl

/-- Coefficient formula for `filterPolynomial w` at any degree `d : ℕ`. -/
@[simp, grind =]
theorem coeff_filterPolynomial {k : ℕ} (w : Fin k → R) (d : ℕ) :
    (filterPolynomial w).coeff d = if hd : d < k then w ⟨d, hd⟩ else 0 := by
  rw [filterPolynomial_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro b _ hb; simp [show b.val ≠ d from fun hval ↦ hb (Fin.ext hval)]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [show j.val ≠ d by omega]

/-- At a valid filter index `j : Fin k`, the `j`-th coefficient of `filterPolynomial w` is `w j`. -/
theorem coeff_filterPolynomial_val {k : ℕ} (w : Fin k → R) (j : Fin k) :
    (filterPolynomial w).coeff j.val = w j := by simp

/-- Every coefficient of `filterPolynomial w` at degree `d ≥ k` vanishes. -/
theorem coeff_filterPolynomial_of_le {k : ℕ} (w : Fin k → R) {d : ℕ} (hd : k ≤ d) :
    (filterPolynomial w).coeff d = 0 := by simp [show ¬ d < k by omega]

/-- Every filter polynomial of a length-`k` filter belongs to `Polynomial.degreeLT R k`. -/
theorem filterPolynomial_mem_degreeLT {k : ℕ} (w : Fin k → R) :
    filterPolynomial w ∈ Polynomial.degreeLT R k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  exact fun _ hd ↦ coeff_filterPolynomial_of_le w hd

/-- The `R`-linear truncation map sending `p : Polynomial R` to `fun j : Fin k ↦ p.coeff j.val`. -/
def truncateFilter (k : ℕ) : Polynomial R →ₗ[R] (Fin k → R) where
  toFun p j := p.coeff j.val
  map_add' p q := by ext j; simp
  map_smul' c p := by ext j; simp

/-- Definitional expansion of `truncateFilter`. -/
theorem truncateFilter_def (k : ℕ) (p : Polynomial R) :
    truncateFilter k p = fun j ↦ p.coeff j.val := by rfl

/-- Pointwise coordinate evaluation `truncateFilter k p j = p.coeff j.val`. -/
@[simp, grind =]
theorem truncateFilter_apply (k : ℕ) (p : Polynomial R) (j : Fin k) :
    truncateFilter k p j = p.coeff j.val := by rfl

/-- Truncating `filterPolynomial w` at length `k` recovers `w`. -/
@[simp]
theorem truncateFilter_filterPolynomial {k : ℕ} (w : Fin k → R) :
    truncateFilter k (filterPolynomial w) = w := by ext j; simp

/-- The filter polynomial map `filterPolynomial` is injective for every filter length `k`. -/
theorem filterPolynomial_injective {k : ℕ} :
    Function.Injective (filterPolynomial (R := R) (k := k)) :=
  Function.LeftInverse.injective truncateFilter_filterPolynomial

/-- If all coefficients of `p : Polynomial R` in degrees `d ≥ k` vanish, then
`filterPolynomial (truncateFilter k p) = p`. -/
theorem filterPolynomial_truncateFilter_of_coeff_eq_zero {k : ℕ} {p : Polynomial R}
    (hp : ∀ d, k ≤ d → p.coeff d = 0) :
    filterPolynomial (truncateFilter k p) = p := by
  ext d; rw [coeff_filterPolynomial]
  split_ifs with hd
  · simp
  · exact (hp d (by omega)).symm

variable (R) in
/-- The `R`-linear equivalence between filters `Fin k → R` and `Polynomial.degreeLT R k`. -/
def filterPolynomialEquiv (k : ℕ) : (Fin k → R) ≃ₗ[R] Polynomial.degreeLT R k where
  toFun w := ⟨filterPolynomial w, filterPolynomial_mem_degreeLT w⟩
  map_add' w₁ w₂ := by ext1; exact map_add filterPolynomial w₁ w₂
  map_smul' c w := by ext1; exact map_smul filterPolynomial c w
  invFun p := truncateFilter k p.1
  left_inv w := truncateFilter_filterPolynomial w
  right_inv p := Subtype.ext <| filterPolynomial_truncateFilter_of_coeff_eq_zero
    ((Polynomial.degree_lt_iff_coeff_zero p.1 k).mp (Polynomial.mem_degreeLT.mp p.2))

/-- Definitional expansion of `filterPolynomialEquiv R k w`. -/
theorem filterPolynomialEquiv_apply {k : ℕ} (w : Fin k → R) :
    filterPolynomialEquiv R k w = ⟨filterPolynomial w, filterPolynomial_mem_degreeLT w⟩ := by rfl

/-- Coercing `filterPolynomialEquiv R k w` to `Polynomial R` yields `filterPolynomial w`. -/
@[simp]
theorem coe_filterPolynomialEquiv_apply {k : ℕ} (w : Fin k → R) :
    (filterPolynomialEquiv R k w : Polynomial R) = filterPolynomial w := by rfl

/-- Inverse of `filterPolynomialEquiv R k`: truncates a degree-`< k` polynomial to `Fin k → R`. -/
@[simp]
theorem filterPolynomialEquiv_symm_apply {k : ℕ} (p : Polynomial.degreeLT R k) :
    (filterPolynomialEquiv R k).symm p = truncateFilter k p.1 := by rfl

/-- The strided composite filter `w₂ ⊛_{s₁} w₁ : Fin (s₁ * (k₂ - 1) + k₁) → R` formed by
truncating `((filterPolynomial w₂).comp (X ^ s₁)) * filterPolynomial w₁`. -/
def stridedCompositeFilter (s₁ : ℕ) {k₁ k₂ : ℕ} (w₂ : Fin k₂ → R) (w₁ : Fin k₁ → R) :
    Fin (s₁ * (k₂ - 1) + k₁) → R :=
  truncateFilter (s₁ * (k₂ - 1) + k₁)
    (((filterPolynomial w₂).comp (Polynomial.X ^ s₁)) * filterPolynomial w₁)

/-- Definitional expansion of `stridedCompositeFilter`. -/
theorem stridedCompositeFilter_def (s₁ : ℕ) {k₁ k₂ : ℕ} (w₂ : Fin k₂ → R) (w₁ : Fin k₁ → R) :
    stridedCompositeFilter s₁ w₂ w₁ =
      truncateFilter (s₁ * (k₂ - 1) + k₁)
        (((filterPolynomial w₂).comp (Polynomial.X ^ s₁)) * filterPolynomial w₁) := by rfl

private lemma filterPolynomial_comp_X_pow_mul (s₁ : ℕ) {k₁ k₂ : ℕ}
    (w₂ : Fin k₂ → R) (w₁ : Fin k₁ → R) :
    ((filterPolynomial w₂).comp (Polynomial.X ^ s₁)) * filterPolynomial w₁ =
      ∑ p : Fin k₂ × Fin k₁,
        Polynomial.monomial (s₁ * p.1.val + p.2.val) (w₂ p.1 * w₁ p.2) := by
  have hdil : (filterPolynomial w₂).comp (Polynomial.X ^ s₁) =
      ∑ j₂ : Fin k₂, Polynomial.monomial (s₁ * j₂.val) (w₂ j₂) := by
    rw [filterPolynomial_def, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hdil, filterPolynomial_def, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.monomial_mul_monomial ..

private lemma coeff_filterPolynomial_comp_X_pow_mul_eq_zero (s₁ : ℕ) {k₁ k₂ : ℕ}
    (w₂ : Fin k₂ → R) (w₁ : Fin k₁ → R) {d : ℕ} (hd : s₁ * (k₂ - 1) + k₁ ≤ d) :
    (((filterPolynomial w₂).comp (Polynomial.X ^ s₁)) * filterPolynomial w₁).coeff d = 0 := by
  rw [filterPolynomial_comp_X_pow_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hps : s₁ * p.1.val ≤ s₁ * (k₂ - 1) := Nat.mul_le_mul_left s₁ (by omega)
  have hp2 : p.2.val < k₁ := p.2.isLt
  simp [Polynomial.coeff_monomial, show s₁ * p.1.val + p.2.val ≠ d by omega]

/-- Coordinate sum formula for `stridedCompositeFilter s₁ w₂ w₁` at index `c`. -/
@[grind =]
theorem stridedCompositeFilter_apply (s₁ : ℕ) {k₁ k₂ : ℕ}
    (w₂ : Fin k₂ → R) (w₁ : Fin k₁ → R) (c : Fin (s₁ * (k₂ - 1) + k₁)) :
    stridedCompositeFilter s₁ w₂ w₁ c =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k₂ × Fin k₁ ↦ s₁ * p.1.val + p.2.val = c.val),
        w₂ p.1 * w₁ p.2 := by
  rw [stridedCompositeFilter_def, truncateFilter_apply, filterPolynomial_comp_X_pow_mul,
    Polynomial.finsetSum_coeff, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.coeff_monomial, Finsupp.single_apply]

/-- The filter polynomial of `stridedCompositeFilter s₁ w₂ w₁` equals
`((filterPolynomial w₂).comp (X ^ s₁)) * filterPolynomial w₁` without truncation loss. -/
@[simp]
theorem filterPolynomial_stridedCompositeFilter (s₁ : ℕ) {k₁ k₂ : ℕ}
    (w₂ : Fin k₂ → R) (w₁ : Fin k₁ → R) :
    filterPolynomial (stridedCompositeFilter s₁ w₂ w₁) =
      ((filterPolynomial w₂).comp (Polynomial.X ^ s₁)) * filterPolynomial w₁ :=
  filterPolynomial_truncateFilter_of_coeff_eq_zero fun _ hd ↦
    coeff_filterPolynomial_comp_X_pow_mul_eq_zero s₁ w₂ w₁ hd

/-- At unit stride `s₁ = 1`, `filterPolynomial (stridedCompositeFilter 1 w₂ w₁)` is the ordinary
polynomial product `filterPolynomial w₂ * filterPolynomial w₁`. -/
theorem filterPolynomial_stridedCompositeFilter_one {k₁ k₂ : ℕ}
    (w₂ : Fin k₂ → R) (w₁ : Fin k₁ → R) :
    filterPolynomial (stridedCompositeFilter 1 w₂ w₁) =
      filterPolynomial w₂ * filterPolynomial w₁ := by simp

end FilterPolynomial

/-! ### Strided convolution composition and injectivity of single-layer convolutions -/

/-- Valid-window arithmetic for composing two strided valid convolution layers (`1 ≤ k₂`). -/
theorem valid_length_comp {n₀ n₁ n₂ k₁ k₂ s₁ s₂ : ℕ}
    (h₁ : n₀ = s₁ * (n₁ - 1) + k₁) (h₂ : n₁ = s₂ * (n₂ - 1) + k₂) (hk₂ : 1 ≤ k₂) :
    n₀ = (s₁ * s₂) * (n₂ - 1) + (s₁ * (k₂ - 1) + k₁) := by
  have hn₁ : n₁ - 1 = s₂ * (n₂ - 1) + (k₂ - 1) := by omega
  calc
    n₀ = s₁ * (s₂ * (n₂ - 1) + (k₂ - 1)) + k₁ := by rw [h₁, hn₁]
    _ = (s₁ * s₂) * (n₂ - 1) + (s₁ * (k₂ - 1) + k₁) := by ring

private lemma composite_index_lt {s₁ k₁ k₂ : ℕ} (j₂ : Fin k₂) (j₁ : Fin k₁) :
    s₁ * j₂.val + j₁.val < s₁ * (k₂ - 1) + k₁ := by
  have hs : s₁ * j₂.val ≤ s₁ * (k₂ - 1) := Nat.mul_le_mul_left s₁ (by omega)
  have hj₁ : j₁.val < k₁ := j₁.isLt
  omega

private lemma convolutionIndex_comp {n₀ n₁ n₂ k₁ k₂ s₁ s₂ : ℕ}
    (h₁ : n₀ = s₁ * (n₁ - 1) + k₁) (h₂ : n₁ = s₂ * (n₂ - 1) + k₂) (hk₂ : 1 ≤ k₂)
    (i : Fin n₂) (j₂ : Fin k₂) (j₁ : Fin k₁) :
    convolutionIndex h₁ (convolutionIndex h₂ i j₂) j₁ =
      convolutionIndex (valid_length_comp h₁ h₂ hk₂) i
        ⟨s₁ * j₂.val + j₁.val, composite_index_lt j₂ j₁⟩ := by
  apply Fin.ext; simp only [convolutionIndex_val]; ring

section ConvolutionComposition

variable {R : Type*} [Semiring R]

/-- Executing valid convolution `w₁` (stride `s₁`) followed by valid convolution `w₂` (stride `s₂`)
when `1 ≤ k₂` equals executing the single valid convolution of `stridedCompositeFilter s₁ w₂ w₁`
with stride `s₁ * s₂`. -/
theorem convolution_comp_convolution {n₀ n₁ n₂ k₁ k₂ s₁ s₂ : ℕ}
    (h₁ : n₀ = s₁ * (n₁ - 1) + k₁) (h₂ : n₁ = s₂ * (n₂ - 1) + k₂) (hk₂ : 1 ≤ k₂)
    (w₂ : Fin k₂ → R) (w₁ : Fin k₁ → R) (x : Fin n₀ → R) :
    convolution h₂ w₂ (convolution h₁ w₁ x) =
      convolution (valid_length_comp h₁ h₂ hk₂) (stridedCompositeFilter s₁ w₂ w₁) x := by
  funext i
  rw [convolution_apply, convolution_apply]
  simp_rw [convolution_apply, Finset.mul_sum, ← mul_assoc, ← Fintype.sum_prod_type',
    stridedCompositeFilter_apply, Finset.sum_mul]
  let idx : Fin k₂ × Fin k₁ → Fin (s₁ * (k₂ - 1) + k₁) :=
    fun p ↦ ⟨s₁ * p.1.val + p.2.val, composite_index_lt p.1 p.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := idx)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p ↦ w₂ p.1 * w₁ p.2 * x (convolutionIndex h₁ (convolutionIndex h₂ i p.1) p.2))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfilter : Finset.univ.filter (fun p : Fin k₂ × Fin k₁ ↦ idx p = c) =
      Finset.univ.filter (fun p : Fin k₂ × Fin k₁ ↦ s₁ * p.1.val + p.2.val = c.val) := by
    ext p; simp [idx, Fin.ext_iff]
  rw [hfilter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpc : (⟨s₁ * p.1.val + p.2.val, composite_index_lt p.1 p.2⟩ :
      Fin (s₁ * (k₂ - 1) + k₁)) = c := Fin.ext (Finset.mem_filter.mp hp).2
  rw [convolutionIndex_comp h₁ h₂ hk₂ i p.1 p.2, hpc]

/-- The realization-map composition `compose (convolution h₁) (convolution h₂)` at `(w₁, w₂)`
equals the single valid convolution of `stridedCompositeFilter s₁ w₂ w₁` with stride `s₁ * s₂`. -/
theorem compose_convolution_convolution {n₀ n₁ n₂ k₁ k₂ s₁ s₂ : ℕ}
    (h₁ : n₀ = s₁ * (n₁ - 1) + k₁) (h₂ : n₁ = s₂ * (n₂ - 1) + k₂) (hk₂ : 1 ≤ k₂)
    (w₁ : Fin k₁ → R) (w₂ : Fin k₂ → R) :
    compose (convolution h₁) (convolution h₂) (w₁, w₂) =
      convolution (valid_length_comp h₁ h₂ hk₂) (stridedCompositeFilter s₁ w₂ w₁) := by
  funext x; rw [compose_apply_apply]; exact convolution_comp_convolution h₁ h₂ hk₂ w₂ w₁ x

/-- The product of two valid structured convolution matrices (`1 ≤ k₂`) is the single valid
convolution matrix of `stridedCompositeFilter s₁ w₂ w₁` with stride `s₁ * s₂`. -/
theorem convolutionMatrix_mul_convolutionMatrix {n₀ n₁ n₂ k₁ k₂ s₁ s₂ : ℕ}
    (h₁ : n₀ = s₁ * (n₁ - 1) + k₁) (h₂ : n₁ = s₂ * (n₂ - 1) + k₂) (hk₂ : 1 ≤ k₂)
    (w₂ : Fin k₂ → R) (w₁ : Fin k₁ → R) :
    convolutionMatrix h₂ w₂ * convolutionMatrix h₁ w₁ =
      convolutionMatrix (valid_length_comp h₁ h₂ hk₂) (stridedCompositeFilter s₁ w₂ w₁) := by
  ext i a
  calc
    (convolutionMatrix h₂ w₂ * convolutionMatrix h₁ w₁) i a
      = ((convolutionMatrix h₂ w₂ * convolutionMatrix h₁ w₁).mulVec (Pi.single a 1)) i := by
          rw [Matrix.mulVec_single_one, Matrix.col_apply]
    _ = convolution h₂ w₂ (convolution h₁ w₁ (Pi.single a 1)) i := by
          rw [← Matrix.mulVec_mulVec, convolutionMatrix_mulVec, convolutionMatrix_mulVec]
    _ = convolution (valid_length_comp h₁ h₂ hk₂) (stridedCompositeFilter s₁ w₂ w₁)
          (Pi.single a 1) i := by rw [convolution_comp_convolution h₁ h₂ hk₂]
    _ = convolutionMatrix (valid_length_comp h₁ h₂ hk₂) (stridedCompositeFilter s₁ w₂ w₁) i a := by
          rw [← convolutionMatrix_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]

/-- The structured convolution matrix constructor bundled as an `R`-linear map. -/
def convolutionMatrixLinearMap {n k s m : ℕ} (h : n = s * (m - 1) + k) :
    (Fin k → R) →ₗ[R] Matrix (Fin m) (Fin n) R where
  toFun := convolutionMatrix h
  map_add' w₁ w₂ := by
    ext i a
    simp only [Matrix.add_apply, convolutionMatrix_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  map_smul' c w := by
    ext i a
    simp only [Matrix.smul_apply, convolutionMatrix_apply, Pi.smul_apply, Finset.smul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Definitional expansion of `convolutionMatrixLinearMap`. -/
theorem convolutionMatrixLinearMap_def {n k s m : ℕ} (h : n = s * (m - 1) + k)
    (w : Fin k → R) : convolutionMatrixLinearMap h w = convolutionMatrix h w := by rfl

/-- Entrywise evaluation of `convolutionMatrixLinearMap h w` agrees with `convolutionMatrix h w`. -/
@[simp, grind =]
theorem convolutionMatrixLinearMap_apply {n k s m : ℕ} (h : n = s * (m - 1) + k)
    (w : Fin k → R) (i : Fin m) (a : Fin n) :
    convolutionMatrixLinearMap h w i a = convolutionMatrix h w i a := by rfl

/-- Explicit `R`-linear left inverse to `convolutionMatrix h` when `1 ≤ m`, reading row `0` along
the zeroth convolution window. -/
def convolutionMatrixLeftInv {n k s m : ℕ} (h : n = s * (m - 1) + k) (hm : 1 ≤ m) :
    Matrix (Fin m) (Fin n) R →ₗ[R] (Fin k → R) where
  toFun M j := M ⟨0, hm⟩ (convolutionIndex h ⟨0, hm⟩ j)
  map_add' M₁ M₂ := by ext j; simp
  map_smul' c M := by ext j; simp

/-- Definitional expansion of `convolutionMatrixLeftInv`. -/
theorem convolutionMatrixLeftInv_def {n k s m : ℕ} (h : n = s * (m - 1) + k) (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin n) R) :
    convolutionMatrixLeftInv h hm M = fun j ↦ M ⟨0, hm⟩ (convolutionIndex h ⟨0, hm⟩ j) := by rfl

/-- Pointwise coordinate evaluation of `convolutionMatrixLeftInv h hm M` at filter index `j`. -/
@[simp, grind =]
theorem convolutionMatrixLeftInv_apply {n k s m : ℕ} (h : n = s * (m - 1) + k) (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin n) R) (j : Fin k) :
    convolutionMatrixLeftInv h hm M j = M ⟨0, hm⟩ (convolutionIndex h ⟨0, hm⟩ j) := by rfl

/-- Applying `convolutionMatrixLeftInv h hm` to `convolutionMatrix h w` recovers `w`. -/
@[simp]
theorem convolutionMatrixLeftInv_convolutionMatrix {n k s m : ℕ} (h : n = s * (m - 1) + k)
    (hm : 1 ≤ m) (w : Fin k → R) :
    convolutionMatrixLeftInv h hm (convolutionMatrix h w) = w := by ext j; simp

/-- Evaluating `convolution h w` at `Pi.single (convolutionIndex h ⟨0, hm⟩ j) 1` and reading output
coordinate `0` recovers `w j`. -/
theorem convolution_apply_single_zero {n k s m : ℕ} (h : n = s * (m - 1) + k) (hm : 1 ≤ m)
    (w : Fin k → R) (j : Fin k) :
    convolution h w (Pi.single (convolutionIndex h ⟨0, hm⟩ j) 1) ⟨0, hm⟩ = w j := by
  rw [← convolutionMatrix_mulVec, Matrix.mulVec_single_one, Matrix.col_apply,
    convolutionMatrix_apply_index]

/-- When output length satisfies `1 ≤ m`, `convolutionMatrix h` is injective. -/
theorem convolutionMatrix_injective_of_pos {n k s m : ℕ} (h : n = s * (m - 1) + k)
    (hm : 1 ≤ m) : Function.Injective (convolutionMatrix (K := R) h) :=
  Function.LeftInverse.injective (convolutionMatrixLeftInv_convolutionMatrix h hm)

/-- When output length satisfies `1 ≤ m`, `convolution h` is injective. -/
theorem convolution_injective_of_pos {n k s m : ℕ} (h : n = s * (m - 1) + k) (hm : 1 ≤ m) :
    Function.Injective (convolution (K := R) h) := fun w₁ w₂ hw ↦ by
  ext j
  rw [← convolution_apply_single_zero h hm w₁ j, ← convolution_apply_single_zero h hm w₂ j, hw]

/-- Sharpness of `1 ≤ m` in `convolutionMatrix_injective_of_pos`: at `m = 0` over a nontrivial
semiring, `convolutionMatrix` on length-`1` filters is not injective. -/
theorem not_injective_convolutionMatrix_zero_out [Nontrivial R] :
    ¬ Function.Injective
        (convolutionMatrix (K := R) (n := 1) (s := 0) (m := 0) (k := 1) rfl) := fun hinj ↦
  zero_ne_one (congrFun (hinj (Matrix.ext fun i ↦ Fin.elim0 i) :
    (fun _ : Fin 1 ↦ (0 : R)) = fun _ : Fin 1 ↦ (1 : R)) 0)

end ConvolutionComposition

/-! ### Bounded-degree polynomial factorization over algebraically closed fields -/

section PolynomialFactorization

/-- Over an integral domain `R`, every split polynomial `p : Polynomial R` with `p.coeff d = 0` for
all `d > a + b` factors as `p = f * g` with `f.coeff d = 0` for `d > a` and `g.coeff d = 0` for
`d > b`. -/
theorem exists_mul_eq_of_splits_of_coeff_eq_zero_of_gt {R : Type*} [CommRing R] [IsDomain R]
    (a b : ℕ) {p : Polynomial R} (hsplits : p.Splits) (hp : ∀ d, a + b < d → p.coeff d = 0) :
    ∃ f g : Polynomial R,
      p = f * g ∧ (∀ d, a < d → f.coeff d = 0) ∧ (∀ d, b < d → g.coeff d = 0) := by
  have hdeg : p.natDegree ≤ a + b := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp
  let L : List R := p.roots.toList
  let m₁ : Multiset R := ↑(L.take a)
  let m₂ : Multiset R := ↑(L.drop a)
  let f : Polynomial R :=
    Polynomial.C p.leadingCoeff * (m₁.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod
  let g : Polynomial R := (m₂.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod
  refine ⟨f, g, ?_, ?_, ?_⟩
  · have hm : p.roots = m₁ + m₂ := by
      calc
        p.roots = (L : Multiset R) := (Multiset.coe_toList p.roots).symm
        _ = ↑(L.take a ++ L.drop a) := by rw [List.take_append_drop]
        _ = m₁ + m₂ := Multiset.coe_add _ _
    calc
      p = Polynomial.C p.leadingCoeff *
            (p.roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod := hsplits.eq_prod_roots
      _ = Polynomial.C p.leadingCoeff *
            ((m₁.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod *
              (m₂.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod) := by
            rw [hm, Multiset.map_add, Multiset.prod_add]
      _ = f * g := (mul_assoc _ _ _).symm
  · have hf_deg : f.natDegree ≤ a := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card,
        Multiset.coe_card]
      exact List.length_take_le a L
    exact fun _ hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf_deg hd)
  · have hg_deg : g.natDegree ≤ b := by
      rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card, List.length_drop,
        Multiset.length_toList, ← hsplits.natDegree_eq_card_roots]
      omega
    exact fun _ hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg_deg hd)

/-- Over an algebraically closed field `K`, every polynomial `p : Polynomial K` with `p.coeff d = 0`
for all `d > a + b` factors as `p = f * g` with `f.coeff d = 0` for `d > a` and `g.coeff d = 0` for
`d > b`. -/
theorem exists_mul_eq_of_coeff_eq_zero_of_gt {K : Type*} [Field K] [IsAlgClosed K]
    (a b : ℕ) {p : Polynomial K} (hp : ∀ d, a + b < d → p.coeff d = 0) :
    ∃ f g : Polynomial K,
      p = f * g ∧ (∀ d, a < d → f.coeff d = 0) ∧ (∀ d, b < d → g.coeff d = 0) :=
  exists_mul_eq_of_splits_of_coeff_eq_zero_of_gt a b (IsAlgClosed.splits p) hp

end PolynomialFactorization

/-! ### Unit-stride filter surjectivity, neuromanifold collapse, and Zariski closedness -/

/-- Output filter length of an `(L + 1)`-layer unit-stride filter cascade with filter lengths
`k : Fin (L + 1) → ℕ`. -/
@[expose]
def iteratedUnitStrideLength : ∀ {L : ℕ}, (Fin (L + 1) → ℕ) → ℕ
  | 0, k => k 0
  | _ + 1, k => 1 * (iteratedUnitStrideLength (fun i ↦ k i.succ) - 1) + k 0

/-- For a single layer (`L = 0`), `iteratedUnitStrideLength k` is `k 0`. -/
@[simp]
theorem iteratedUnitStrideLength_zero (k : Fin 1 → ℕ) :
    iteratedUnitStrideLength k = k 0 := rfl

/-- Recursive length step for `iteratedUnitStrideLength` on `L + 2` layers. -/
@[simp]
theorem iteratedUnitStrideLength_succ {L : ℕ} (k : Fin (L + 2) → ℕ) :
    iteratedUnitStrideLength k = 1 * (iteratedUnitStrideLength (fun i ↦ k i.succ) - 1) + k 0 := rfl

/-- If `1 ≤ k 0`, the composite filter length `iteratedUnitStrideLength k` is at least `1`. -/
theorem iteratedUnitStrideLength_pos {L : ℕ} {k : Fin (L + 1) → ℕ} (hk₀ : 1 ≤ k 0) :
    1 ≤ iteratedUnitStrideLength k := by
  cases L with
  | zero => exact hk₀
  | succ L => rw [iteratedUnitStrideLength_succ]; omega

/-- When `∀ i, 1 ≤ k i`, `iteratedUnitStrideLength k` equals `1 + ∑ i : Fin (L + 1), (k i - 1)`. -/
theorem iteratedUnitStrideLength_eq_sum {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : ∀ i, 1 ≤ k i) :
    iteratedUnitStrideLength k = 1 + ∑ i : Fin (L + 1), (k i - 1) := by
  induction L with
  | zero => have h0 := hk 0; rw [iteratedUnitStrideLength_zero, Fin.sum_univ_one]; omega
  | succ L ih =>
    have h0 := hk 0
    let S := ∑ i : Fin (L + 1), (k i.succ - 1)
    have htail : iteratedUnitStrideLength (fun i ↦ k i.succ) = 1 + S := ih fun i ↦ hk i.succ
    rw [iteratedUnitStrideLength_succ, htail, Fin.sum_univ_succ]
    change 1 * ((1 + S) - 1) + k 0 = 1 + ((k 0 - 1) + S); omega

section IteratedUnitStride

variable {R : Type*} [Semiring R]

/-- Iterated unit-stride filter composition across `L + 1` convolutional layers. -/
def iteratedUnitStrideFilter :
    ∀ {L : ℕ} {k : Fin (L + 1) → ℕ},
      ((i : Fin (L + 1)) → Fin (k i) → R) → Fin (iteratedUnitStrideLength k) → R
  | 0, _, w => w 0
  | _ + 1, _, w => stridedCompositeFilter 1 (iteratedUnitStrideFilter fun i ↦ w i.succ) (w 0)

/-- For a single layer (`L = 0`), `iteratedUnitStrideFilter w` is `w 0`. -/
@[simp]
theorem iteratedUnitStrideFilter_zero {k : Fin 1 → ℕ} (w : (i : Fin 1) → Fin (k i) → R) :
    iteratedUnitStrideFilter w = w 0 := by rfl

/-- Recursive composition step for `iteratedUnitStrideFilter` on `L + 2` layers. -/
@[simp]
theorem iteratedUnitStrideFilter_succ {L : ℕ} {k : Fin (L + 2) → ℕ}
    (w : (i : Fin (L + 2)) → Fin (k i) → R) :
    iteratedUnitStrideFilter w =
      stridedCompositeFilter 1 (iteratedUnitStrideFilter fun i ↦ w i.succ) (w 0) := by rfl

end IteratedUnitStride

/-- Over a commutative semiring, `filterPolynomial (iteratedUnitStrideFilter w)` is the product of
the layer filter polynomials. -/
theorem filterPolynomial_iteratedUnitStrideFilter {R : Type*} [CommSemiring R] {L : ℕ}
    {k : Fin (L + 1) → ℕ} (w : (i : Fin (L + 1)) → Fin (k i) → R) :
    filterPolynomial (iteratedUnitStrideFilter w) = ∏ i : Fin (L + 1), filterPolynomial (w i) := by
  induction L with
  | zero =>
    rw [Fin.prod_univ_one]
    exact congrArg filterPolynomial (iteratedUnitStrideFilter_zero w)
  | succ L ih =>
    have hstep : filterPolynomial (iteratedUnitStrideFilter w) =
        filterPolynomial
          (stridedCompositeFilter 1 (iteratedUnitStrideFilter fun i ↦ w i.succ) (w 0)) :=
      congrArg filterPolynomial (iteratedUnitStrideFilter_succ w)
    rw [Fin.prod_univ_succ (n := L + 1), hstep, filterPolynomial_stridedCompositeFilter_one, ih,
      mul_comm]

/-- Over a commutative semiring, `iteratedUnitStrideFilter w` is obtained by truncating the product
of the layer filter polynomials to length `iteratedUnitStrideLength k`. -/
theorem iteratedUnitStrideFilter_eq {R : Type*} [CommSemiring R] {L : ℕ}
    {k : Fin (L + 1) → ℕ} (w : (i : Fin (L + 1)) → Fin (k i) → R) :
    iteratedUnitStrideFilter w =
      truncateFilter (iteratedUnitStrideLength k) (∏ i : Fin (L + 1), filterPolynomial (w i)) := by
  rw [← filterPolynomial_iteratedUnitStrideFilter, truncateFilter_filterPolynomial]

section UnitStrideCollapse

variable {K : Type*} [Field K]

/-- Over any field `K`, flattening `convolutionMatrix h w` into `Fin m × Fin n → K` has
Zariski-closed (`IsAlgebraicImage`) image. -/
theorem isAlgebraicImage_uncurry_convolutionMatrix {n k s m : ℕ} (h : n = s * (m - 1) + k) :
    IsAlgebraicImage (fun w : Fin k → K ↦ Function.uncurry (convolutionMatrix h w)) := by
  by_cases hm : 1 ≤ m
  · let f : (Fin k → K) →ₗ[K] (Fin m × Fin n → K) :=
      { toFun := fun w p ↦ convolutionMatrixLinearMap h w p.1 p.2
        map_add' := fun w₁ w₂ ↦ by
          ext p; exact congrFun (congrFun (map_add (convolutionMatrixLinearMap h) w₁ w₂) p.1) p.2
        map_smul' := fun c w ↦ by
          ext p; exact congrFun (congrFun (map_smul (convolutionMatrixLinearMap h) c w) p.1) p.2 }
    let g : (Fin m × Fin n → K) →ₗ[K] (Fin k → K) :=
      { toFun := fun M j ↦ M (⟨0, hm⟩, convolutionIndex h ⟨0, hm⟩ j)
        map_add' := fun M₁ M₂ ↦ by ext j; simp
        map_smul' := fun c M ↦ by ext j; simp }
    have hfg : ∀ w : Fin k → K, g (f w) = w := fun w ↦ by
      ext j; exact convolutionMatrix_apply_index h w ⟨0, hm⟩ j
    exact (isAlgebraicImage_linearMap_comp_iff f g (c := id) hfg).mpr
      (isAlgebraicImage_of_surjective Function.surjective_id)
  · have hm0 : m = 0 := by omega
    subst hm0
    exact isAlgebraicImage_of_surjective fun _ ↦ ⟨0, funext fun ⟨i, _⟩ ↦ Fin.elim0 i⟩

variable [IsAlgClosed K]

/-- Over an algebraically closed field `K`, for `1 ≤ k₁` and `1 ≤ k₂`, the unit-stride filter
composition `(w₂, w₁) ↦ stridedCompositeFilter 1 w₂ w₁` is surjective. -/
theorem surjective_stridedCompositeFilter_one {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    Function.Surjective
      (fun p : (Fin k₂ → K) × (Fin k₁ → K) ↦ stridedCompositeFilter 1 p.1 p.2) := by
  intro u
  have hdeg : ∀ d, (k₂ - 1) + (k₁ - 1) < d → (filterPolynomial u).coeff d = 0 := fun _ hd ↦
    coeff_filterPolynomial_of_le u (by omega)
  obtain ⟨f, g, hfg, hf, hg⟩ := exists_mul_eq_of_coeff_eq_zero_of_gt (k₂ - 1) (k₁ - 1) hdeg
  refine ⟨(truncateFilter k₂ f, truncateFilter k₁ g), filterPolynomial_injective ?_⟩
  rw [filterPolynomial_stridedCompositeFilter_one,
    filterPolynomial_truncateFilter_of_coeff_eq_zero (fun d hd ↦ hf d (by omega)),
    filterPolynomial_truncateFilter_of_coeff_eq_zero (fun d hd ↦ hg d (by omega)), ← hfg]

/-- Over an algebraically closed field `K`, iterated unit-stride filter composition across `L + 1`
layers with positive filter lengths (`∀ i, 1 ≤ k i`) is surjective. -/
theorem surjective_iteratedUnitStrideFilter {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : ∀ i, 1 ≤ k i) :
    Function.Surjective (iteratedUnitStrideFilter (R := K) (k := k)) := by
  induction L with
  | zero =>
    exact fun u ↦ ⟨Fin.cons u (fun i ↦ Fin.elim0 i), by rw [iteratedUnitStrideFilter_zero]; rfl⟩
  | succ L ih =>
    intro u
    have htail_pos : 1 ≤ iteratedUnitStrideLength (fun i ↦ k i.succ) :=
      iteratedUnitStrideLength_pos (hk 1)
    obtain ⟨⟨u_tail, w₀⟩, rfl⟩ := surjective_stridedCompositeFilter_one (K := K) (hk 0) htail_pos u
    obtain ⟨w_tail, rfl⟩ := ih (fun i ↦ hk i.succ) u_tail
    exact ⟨Fin.cons w₀ w_tail, by rw [iteratedUnitStrideFilter_succ]; rfl⟩

/-- Over an algebraically closed field `K`, the neuromanifold of a two-layer valid linear
convolution with unit first-layer stride (`s₁ = 1`, `1 ≤ k₁`, `1 ≤ k₂`) coincides with the
neuromanifold of the single composite valid convolution layer. -/
theorem realizedFunctions_compose_convolution_unit_stride {n₀ n₁ n₂ k₁ k₂ s₂ : ℕ}
    (h₁ : n₀ = 1 * (n₁ - 1) + k₁) (h₂ : n₁ = s₂ * (n₂ - 1) + k₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    realizedFunctions (compose (convolution (K := K) h₁) (convolution (K := K) h₂)) =
      realizedFunctions (convolution (K := K) (valid_length_comp h₁ h₂ hk₂)) := by
  have hcomp : compose (convolution (K := K) h₁) (convolution (K := K) h₂) =
      convolution (valid_length_comp h₁ h₂ hk₂) ∘
        ((fun p : (Fin k₂ → K) × (Fin k₁ → K) ↦ stridedCompositeFilter 1 p.1 p.2) ∘
          (Equiv.prodComm (Fin k₁ → K) (Fin k₂ → K))) :=
    funext fun ⟨w₁, w₂⟩ ↦ compose_convolution_convolution h₁ h₂ hk₂ w₁ w₂
  have hsurj : Function.Surjective
      ((fun p : (Fin k₂ → K) × (Fin k₁ → K) ↦ stridedCompositeFilter 1 p.1 p.2) ∘
        (Equiv.prodComm (Fin k₁ → K) (Fin k₂ → K))) :=
    (surjective_stridedCompositeFilter_one hk₁ hk₂).comp (Equiv.prodComm _ _).surjective
  rw [realizedFunctions_def, realizedFunctions_def, hcomp, hsurj.range_comp]

/-- Over an algebraically closed field `K`, the flattened matrix-entry parametrization of a
two-layer unit-stride linear convolution (`s₁ = 1`, `1 ≤ k₁`, `1 ≤ k₂`) has `IsAlgebraicImage`. -/
theorem isAlgebraicImage_uncurry_convolutionMatrix_mul_unit_stride {n₀ n₁ n₂ k₁ k₂ s₂ : ℕ}
    (h₁ : n₀ = 1 * (n₁ - 1) + k₁) (h₂ : n₁ = s₂ * (n₂ - 1) + k₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    IsAlgebraicImage (fun p : (Fin k₁ → K) × (Fin k₂ → K) ↦
      Function.uncurry (convolutionMatrix h₂ p.2 * convolutionMatrix h₁ p.1)) := by
  let c₁ := fun u : Fin (1 * (k₂ - 1) + k₁) → K ↦
    Function.uncurry (convolutionMatrix (valid_length_comp h₁ h₂ hk₂) u)
  let φ := (fun p : (Fin k₂ → K) × (Fin k₁ → K) ↦ stridedCompositeFilter 1 p.1 p.2) ∘
    (Equiv.prodComm (Fin k₁ → K) (Fin k₂ → K))
  have hsurj : Function.Surjective φ :=
    (surjective_stridedCompositeFilter_one hk₁ hk₂).comp (Equiv.prodComm _ _).surjective
  have hfun : (fun p : (Fin k₁ → K) × (Fin k₂ → K) ↦
      Function.uncurry (convolutionMatrix h₂ p.2 * convolutionMatrix h₁ p.1)) = c₁ ∘ φ := by
    funext ⟨w₁, w₂⟩
    change Function.uncurry (convolutionMatrix h₂ w₂ * convolutionMatrix h₁ w₁) =
      Function.uncurry (convolutionMatrix (valid_length_comp h₁ h₂ hk₂)
        (stridedCompositeFilter 1 w₂ w₁))
    rw [convolutionMatrix_mul_convolutionMatrix h₁ h₂ hk₂ w₂ w₁]
  rw [hfun, isAlgebraicImage_iff, neurovariety_def, hsurj.range_comp, ← neurovariety_def]
  exact isAlgebraicImage_iff.mp (isAlgebraicImage_uncurry_convolutionMatrix _)

end UnitStrideCollapse

/-! ### Multi-layer unit-stride collapse for `ConvolutionSpec` chains -/

namespace ConvolutionSpec

open TauCeti.Neuromanifold.ConvolutionSpec

/-- Valid-window equation for an `(L + 1)`-layer `ConvolutionSpec` with unit non-final strides and
positive filter lengths. -/
theorem width_zero_eq_of_unit_stride {S : Type*} {L : ℕ} (A : ConvolutionSpec S (L + 1))
    (hs : ∀ i : Fin L, A.stride i.castSucc = 1) (hk : ∀ i, 1 ≤ A.filterLength i) :
    A.width 0 =
      A.stride (Fin.last L) * (A.width (Fin.last (L + 1)) - 1) +
        iteratedUnitStrideLength A.filterLength := by
  induction L with
  | zero => exact A.length_eq 0
  | succ L ih =>
    have hs0 : A.stride 0 = 1 := by simpa only [Fin.castSucc_zero] using hs 0
    have h0 : A.width (0 : Fin (L + 2)).castSucc =
        1 * (A.width (0 : Fin (L + 2)).succ - 1) + A.filterLength 0 := by
      have h := A.length_eq 0; rw [hs0] at h; exact h
    have htail := ih A.tail (fun i ↦ hs i.succ) (fun i ↦ hk i.succ)
    have hraw : A.width 0 = (1 * A.stride (Fin.last (L + 1))) * (A.width (Fin.last (L + 2)) - 1) +
        iteratedUnitStrideLength A.filterLength :=
      valid_length_comp h0 htail (iteratedUnitStrideLength_pos (hk 1))
    simpa only [one_mul] using hraw

/-- In a linear `(L + 1)`-layer `ConvolutionSpec` with unit non-final strides and positive filter
lengths, the full convolution matrix product equals `convolutionMatrix _ (iteratedUnitStrideFilter
w)`. -/
theorem weightProduct_denseWeights_eq_convolutionMatrix_iteratedUnitStrideFilter {R : Type*}
    [Semiring R] {L : ℕ} (A : ConvolutionSpec R (L + 1)) (hact : ∀ j, A.activation j = id)
    (hs : ∀ i : Fin L, A.stride i.castSucc = 1) (hk : ∀ i, 1 ≤ A.filterLength i)
    (w : A.Weights) :
    A.toMLPSpec.weightProduct (A.denseWeights w) (Fin.last (L + 1)) =
      convolutionMatrix (width_zero_eq_of_unit_stride A hs hk) (iteratedUnitStrideFilter w) := by
  have hreal : A.realizeWeights w =
      convolution (width_zero_eq_of_unit_stride A hs hk) (iteratedUnitStrideFilter w) := by
    induction L with
    | zero => exact A.realizeWeights_depth_one w
    | succ L ih =>
      have hact0 : A.toMLPSpec.layerActivation 0 = id :=
        (A.toMLPSpec.layerActivation_castSucc ⟨0, by omega⟩).trans (hact ⟨0, by omega⟩)
      have hs0 : A.stride 0 = 1 := by simpa only [Fin.castSucc_zero] using hs 0
      have h0 : A.width (0 : Fin (L + 2)).castSucc =
          1 * (A.width (0 : Fin (L + 2)).succ - 1) + A.filterLength 0 := by
        have h := A.length_eq 0; rw [hs0] at h; exact h
      have hact_tail : ∀ j : Fin L, A.tail.activation j = id := fun j ↦ hact j.succ
      have hs_tail : ∀ i : Fin L, A.tail.stride i.castSucc = 1 := fun i ↦ hs i.succ
      have hk_tail : ∀ i, 1 ≤ A.tail.filterLength i := fun i ↦ hk i.succ
      have hpos : 1 ≤ iteratedUnitStrideLength A.tail.filterLength :=
        iteratedUnitStrideLength_pos (hk 1)
      let wt : A.tail.Weights := Fin.tail w
      funext x
      have hstep1 : A.realizeWeights w x =
          A.tail.realizeWeights wt (convolution (A.length_eq 0) (w 0) x) := by
        have h := congrFun (A.realizeWeights_eq_tail_comp w) x
        rw [hact0, activation_id] at h; exact h
      have hconv0 : convolution (A.length_eq 0) (w 0) x = convolution h0 (w 0) x := by
        funext i
        refine (convolution_apply _ _ _ _).trans ((Finset.sum_congr rfl fun c _ ↦
          congrArg (w 0 c * x ·) (Fin.ext ?_)).trans (convolution_apply _ _ _ _).symm)
        simp [hs0]
      have hstep2 := (congrFun (ih A.tail hact_tail hs_tail hk_tail wt) _).trans
        (congrArg (convolution (width_zero_eq_of_unit_stride A.tail hs_tail hk_tail)
          (iteratedUnitStrideFilter wt)) hconv0)
      have hstep3 := convolution_comp_convolution h0
        (width_zero_eq_of_unit_stride A.tail hs_tail hk_tail) hpos
        (iteratedUnitStrideFilter wt) (w 0) x
      have hstep4 : convolution
          (valid_length_comp h0 (width_zero_eq_of_unit_stride A.tail hs_tail hk_tail) hpos)
          (stridedCompositeFilter 1 (iteratedUnitStrideFilter wt) (w 0)) x =
          convolution (width_zero_eq_of_unit_stride A hs hk) (iteratedUnitStrideFilter w) x := by
        funext i
        refine (convolution_apply _ _ _ _).trans ((Finset.sum_congr rfl fun c _ ↦
          congrArg (_ * x ·) (Fin.ext ?_)).trans (convolution_apply _ _ _ _).symm)
        refine (convolutionIndex_val _ i c).trans (Eq.trans ?_
          (convolutionIndex_val (width_zero_eq_of_unit_stride A hs hk) i c).symm)
        simp [tail_stride]
      exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  ext i a
  have hmv := congrFun (congrFun (A.realizeWeights_eq_mulVec_of_activation_eq_id hact w)
    (Pi.single a 1)) i
  rw [hreal, ← convolutionMatrix_mulVec] at hmv
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hmv.symm

/-- Over an algebraically closed field `K`, the bias-free neuromanifold of a linear `(L + 1)`-layer
`ConvolutionSpec` with unit non-final strides and positive filter lengths equals the neuromanifold
of a single valid convolution layer of filter length `iteratedUnitStrideLength A.filterLength`. -/
theorem realizedFunctions_realizeWeights_of_unit_stride {K : Type*} [Field K] [IsAlgClosed K]
    {L : ℕ} (A : ConvolutionSpec K (L + 1)) (hact : ∀ j, A.activation j = id)
    (hs : ∀ i : Fin L, A.stride i.castSucc = 1) (hk : ∀ i, 1 ≤ A.filterLength i) :
    realizedFunctions A.realizeWeights =
      realizedFunctions (convolution (K := K) (width_zero_eq_of_unit_stride A hs hk)) := by
  rw [A.realizedFunctions_realizeWeights_of_activation_eq_id hact]
  have hprod : (Set.range fun w : A.Weights ↦
      A.toMLPSpec.weightProduct (A.denseWeights w) (Fin.last (L + 1))) =
      Set.range (convolutionMatrix (K := K) (width_zero_eq_of_unit_stride A hs hk)) := by
    rw [show (fun w : A.Weights ↦
        A.toMLPSpec.weightProduct (A.denseWeights w) (Fin.last (L + 1))) =
        convolutionMatrix (width_zero_eq_of_unit_stride A hs hk) ∘
          iteratedUnitStrideFilter (R := K) (k := A.filterLength) from
      funext (weightProduct_denseWeights_eq_convolutionMatrix_iteratedUnitStrideFilter A
        hact hs hk), (surjective_iteratedUnitStrideFilter hk).range_comp]
  rw [hprod, realizedFunctions_def, ← Set.range_comp]
  exact congrArg Set.range (funext fun u ↦ funext (convolutionMatrix_mulVec _ u))

end ConvolutionSpec

/-! ### Strided Segre quadric obstruction (`s₁ = 2`, `k₁ = k₂ = 2`) -/

section SegreSemiring

variable {R : Type*} [Semiring R]

private lemma filter_two_two_eq_singleton (c : Fin 4) (j₂ j₁ : Fin 2)
    (hc : 2 * j₂.val + j₁.val = c.val) :
    Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ 2 * p.1.val + p.2.val = c.val) = {(j₂, j₁)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
    Fin.ext_iff]; omega

/-- Coordinate `0` of `stridedCompositeFilter 2 w₂ w₁` on length-`2` filters is `w₂ 0 * w₁ 0`. -/
@[simp]
theorem stridedCompositeFilter_two_two_zero (w₂ w₁ : Fin 2 → R) :
    stridedCompositeFilter 2 w₂ w₁ 0 = w₂ 0 * w₁ 0 := by
  rw [stridedCompositeFilter_apply, filter_two_two_eq_singleton 0 0 0 rfl, Finset.sum_singleton]

/-- Coordinate `1` of `stridedCompositeFilter 2 w₂ w₁` on length-`2` filters is `w₂ 0 * w₁ 1`. -/
@[simp]
theorem stridedCompositeFilter_two_two_one (w₂ w₁ : Fin 2 → R) :
    stridedCompositeFilter 2 w₂ w₁ 1 = w₂ 0 * w₁ 1 := by
  rw [stridedCompositeFilter_apply, filter_two_two_eq_singleton 1 0 1 rfl, Finset.sum_singleton]

/-- Coordinate `2` of `stridedCompositeFilter 2 w₂ w₁` on length-`2` filters is `w₂ 1 * w₁ 0`. -/
@[simp]
theorem stridedCompositeFilter_two_two_two (w₂ w₁ : Fin 2 → R) :
    stridedCompositeFilter 2 w₂ w₁ 2 = w₂ 1 * w₁ 0 := by
  rw [stridedCompositeFilter_apply, filter_two_two_eq_singleton 2 1 0 rfl, Finset.sum_singleton]

/-- Coordinate `3` of `stridedCompositeFilter 2 w₂ w₁` on length-`2` filters is `w₂ 1 * w₁ 1`. -/
@[simp]
theorem stridedCompositeFilter_two_two_three (w₂ w₁ : Fin 2 → R) :
    stridedCompositeFilter 2 w₂ w₁ 3 = w₂ 1 * w₁ 1 := by
  rw [stridedCompositeFilter_apply, filter_two_two_eq_singleton 3 1 1 rfl, Finset.sum_singleton]

private lemma fin_four_ext {α : Type*} {u v : Fin 4 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  funext i; fin_cases i; exacts [h0, h1, h2, h3]

end SegreSemiring

section SegreCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Every composite filter `u = stridedCompositeFilter 2 w₂ w₁ : Fin 4 → R` over a commutative
semiring satisfies the homogeneous Segre quadratic relation `u 0 * u 3 = u 1 * u 2`. -/
theorem stridedCompositeFilter_two_two_mul_eq (w₂ w₁ : Fin 2 → R) :
    stridedCompositeFilter 2 w₂ w₁ 0 * stridedCompositeFilter 2 w₂ w₁ 3 =
      stridedCompositeFilter 2 w₂ w₁ 1 * stridedCompositeFilter 2 w₂ w₁ 2 := by
  simp only [stridedCompositeFilter_two_two_zero, stridedCompositeFilter_two_two_one,
    stridedCompositeFilter_two_two_two, stridedCompositeFilter_two_two_three]; ring

/-- Positive witness: `![1, 0, 0, 0]` lies in the range of `stridedCompositeFilter 2` on length-`2`
filters over every commutative semiring. -/
theorem vec_one_zero_zero_zero_mem_range_stridedCompositeFilter_two :
    ![(1 : R), 0, 0, 0] ∈
      Set.range (fun p : (Fin 2 → R) × (Fin 2 → R) ↦ stridedCompositeFilter 2 p.1 p.2) :=
  ⟨(![1, 0], ![1, 0]), fin_four_ext (by simp) (by simp) (by simp) (by simp)⟩

/-- Negative witness: over any nontrivial commutative semiring `R`, `![1, 0, 0, 1]` violates the
Segre relation and therefore does not lie in the range of `stridedCompositeFilter 2`. -/
theorem vec_one_zero_zero_one_notMem_range_stridedCompositeFilter_two [Nontrivial R] :
    ![(1 : R), 0, 0, 1] ∉
      Set.range (fun p : (Fin 2 → R) × (Fin 2 → R) ↦ stridedCompositeFilter 2 p.1 p.2) := by
  rintro ⟨⟨w₂, w₁⟩, h⟩
  have hseg := stridedCompositeFilter_two_two_mul_eq w₂ w₁
  change stridedCompositeFilter 2 w₂ w₁ = ![(1 : R), 0, 0, 1] at h
  rw [h] at hseg; simp at hseg

/-- Over any nontrivial commutative semiring `R`, the stride-`2` filter composition map on
length-`2` filters is not surjective onto `Fin 4 → R`. -/
theorem not_surjective_stridedCompositeFilter_two [Nontrivial R] :
    ¬ Function.Surjective
        (fun p : (Fin 2 → R) × (Fin 2 → R) ↦ stridedCompositeFilter 2 p.1 p.2) :=
  fun hsurj ↦ vec_one_zero_zero_one_notMem_range_stridedCompositeFilter_two
    (hsurj ![(1 : R), 0, 0, 1])

/-- When `s₁ = 2`, `k₁ = k₂ = 2`, and `1 ≤ n₂` over a nontrivial commutative semiring `R`, the
two-layer linear convolutional neuromanifold is a strict subset of the single-layer composite
convolutional neuromanifold. -/
theorem realizedFunctions_compose_convolution_two_ssubset {n₀ n₁ n₂ s₂ : ℕ} [Nontrivial R]
    (h₁ : n₀ = 2 * (n₁ - 1) + 2) (h₂ : n₁ = s₂ * (n₂ - 1) + 2) (hn₂ : 1 ≤ n₂) :
    realizedFunctions (compose (convolution (K := R) h₁) (convolution (K := R) h₂)) ⊂
      realizedFunctions (convolution (K := R) (valid_length_comp h₁ h₂ (by decide))) := by
  rw [realizedFunctions_def, realizedFunctions_def]
  refine lt_of_le_of_ne ?_ ?_
  · rintro _ ⟨⟨w₁, w₂⟩, rfl⟩
    exact ⟨stridedCompositeFilter 2 w₂ w₁,
      (compose_convolution_convolution h₁ h₂ (by decide) w₁ w₂).symm⟩
  · intro heq_set
    have hmem : convolution (K := R) (valid_length_comp h₁ h₂ (by decide)) ![(1 : R), 0, 0, 1] ∈
        Set.range (compose (convolution (K := R) h₁) (convolution (K := R) h₂)) := by
      rw [heq_set]; exact ⟨![(1 : R), 0, 0, 1], rfl⟩
    obtain ⟨⟨w₁, w₂⟩, heq⟩ := hmem
    rw [compose_convolution_convolution h₁ h₂ (by decide) w₁ w₂] at heq
    have hu := convolution_injective_of_pos (valid_length_comp h₁ h₂ (by decide)) hn₂ heq
    exact vec_one_zero_zero_one_notMem_range_stridedCompositeFilter_two ⟨(w₂, w₁), hu⟩

end SegreCommSemiring

section SegreField

variable {K : Type*} [Field K]

/-- Over any field `K`, the image of `stridedCompositeFilter 2` on pairs of length-`2` filters is
the `2 × 2` Segre quadric hypersurface `{u : Fin 4 → K | u 0 * u 3 - u 1 * u 2 = 0}`. -/
theorem range_stridedCompositeFilter_two_eq_segreQuadric :
    Set.range (fun p : (Fin 2 → K) × (Fin 2 → K) ↦ stridedCompositeFilter 2 p.1 p.2) =
      {u : Fin 4 → K | u 0 * u 3 - u 1 * u 2 = 0} := by
  ext u
  simp only [Set.mem_range, Set.mem_ofPred_eq, sub_eq_zero]
  refine ⟨by rintro ⟨⟨w₂, w₁⟩, rfl⟩; exact stridedCompositeFilter_two_two_mul_eq w₂ w₁, fun hu ↦ ?_⟩
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨(![1, u 2 * (u 0)⁻¹], ![u 0, u 1]), fin_four_ext (by simp) (by simp) ?_ ?_⟩
    · simp [mul_assoc, inv_mul_cancel₀ hu0]
    · rw [stridedCompositeFilter_two_two_three]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      calc
        u 2 * (u 0)⁻¹ * u 1 = (u 1 * u 2) * (u 0)⁻¹ := by ring
        _ = (u 0 * u 3) * (u 0)⁻¹ := by rw [← hu]
        _ = u 3 * (u 0 * (u 0)⁻¹) := by ring
        _ = u 3 := by rw [mul_inv_cancel₀ hu0, mul_one]
  · push Not at hu0
    have h12 : u 1 * u 2 = 0 := by simpa [hu0] using hu.symm
    by_cases hu1 : u 1 = 0
    · exact ⟨(![0, 1], ![u 2, u 3]),
        fin_four_ext (by simp [hu0]) (by simp [hu1]) (by simp) (by simp)⟩
    · have hu2 : u 2 = 0 := (mul_eq_zero.mp h12).resolve_left hu1
      refine ⟨(![1, u 3 * (u 1)⁻¹], ![0, u 1]),
        fin_four_ext (by simp [hu0]) (by simp) (by simp [hu2]) ?_⟩
      simp [mul_assoc, inv_mul_cancel₀ hu1]

/-- Over any field `K`, the stride-`2` filter parametrization on pairs of length-`2` filters has
algebraic (Zariski closed) image, cut out by `X 0 * X 3 - X 1 * X 2`. -/
theorem isAlgebraicImage_stridedCompositeFilter_two :
    IsAlgebraicImage (fun p : (Fin 2 → K) × (Fin 2 → K) ↦ stridedCompositeFilter 2 p.1 p.2) := by
  refine isAlgebraicImage_iff_exists_zeroLocus.mpr
    ⟨Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 :
        MvPolynomial (Fin 4) K)}, ?_⟩
  rw [range_stridedCompositeFilter_two_eq_segreQuadric, MvPolynomial.zeroLocus_span]
  ext u; simp

end SegreField

end PaperLib.Neuromanifold
