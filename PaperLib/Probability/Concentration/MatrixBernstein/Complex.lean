module

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import PaperLib.Probability.Concentration.MatrixBernstein.Rectangular
public import TauCeti.Analysis.Matrix.Realify
public import TauCeti.LinearAlgebra.Matrix.Realify

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Complex Matrix Bernstein Inequalities via Matrix Realification

For complex Hermitian random matrices `Matrix d d ℂ` and complex rectangular random matrices
`Matrix p q ℂ` under `Matrix.Norms.L2Operator` and `MatrixOrder`, this module lifts the real
classic and rectangular Matrix Bernstein inequalities via realification `Matrix.realify` and the
operator-norm isometry `Matrix.l2_opNorm_realify` (from `TauCeti.Analysis.Matrix.Realify`):

1. **Realification Loewner-order and Bochner-integral bridges**:
   * `PosSemidef.realify` and `realify_mono` transfer positive semidefiniteness and the Loewner
     partial order from `Matrix d d ℂ` to `Matrix (d ⊕ d) (d ⊕ d) ℝ` for arbitrary index types.
   * `realify_integral` commutes `Matrix.realify` with Bochner integration via
     `ContinuousLinearMap.integral_comp_comm`.
2. **Complex Hermitian Matrix Bernstein**:
   * `complex_hermitian_matrix_bernstein_norm` lifts `matrix_bernstein_norm` to independent
     centered bounded Hermitian complex random matrices with prefactor `4 * (Fintype.card d : ℝ)`.
   * `complex_hermitian_matrix_bernstein_norm_of_pos` provides the empty-dimension-safe `0 < t`
     variant.
3. **Complex Rectangular Matrix Bernstein**:
   * `complex_rectangular_matrix_bernstein_norm` lifts `rectangular_matrix_bernstein_norm` to
     independent centered bounded complex rectangular random matrices with prefactor
     `2 * ((Fintype.card p + Fintype.card q : ℕ) : ℝ)` and variance parameter `max ‖V₁‖ ‖V₂‖`.
   * `complex_rectangular_matrix_bernstein_norm_of_pos` provides the empty-dimension-safe `0 < t`
     variant.
   * `complex_rectangular_matrix_bernstein_probReal_norm_le` proves the high-probability quantile
     bound for `0 < δ ≤ 1` and `max ‖V₁‖ ‖V₂‖ ≤ v` without assuming `[Nonempty (p ⊕ q)]`.
4. **Concrete positive witnesses**:
   * `complex_hermitian_matrix_bernstein_witness_fin_one` exhibits a `1 × 1` complex Hermitian
     Rademacher witness satisfying every hypothesis and strict tail inequality.
   * `complex_rectangular_matrix_bernstein_witness_fin_one_two` exhibits a genuinely complex
     `1 × 2` phase-Rademacher witness (`A 0 0 = Complex.I`) satisfying every hypothesis and strict
     tail inequality.

## Main declarations

* `Matrix.PosSemidef.realify`, `Matrix.realify_mono`, `Matrix.realify_integral`
* `Matrix.complex_hermitian_matrix_bernstein_norm`,
  `Matrix.complex_hermitian_matrix_bernstein_norm_of_pos`
* `Matrix.complex_rectangular_matrix_bernstein_norm`,
  `Matrix.complex_rectangular_matrix_bernstein_norm_of_pos`,
  `Matrix.complex_rectangular_matrix_bernstein_probReal_norm_le`
* `Matrix.complex_hermitian_matrix_bernstein_witness_fin_one`,
  `Matrix.complex_rectangular_matrix_bernstein_witness_fin_one_two`
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set WithLp
open scoped ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Realification Loewner-Order and Bochner-Integral Bridges -/

section RealifyBridges

/-- Realification preserves positive semidefiniteness for complex square matrices. -/
theorem PosSemidef.realify {d : Type*} {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    A.realify.PosSemidef := by
  classical
  refine ⟨isHermitian_iff_isSymm.mpr hA.isHermitian.isSymm_realify, fun x ↦ ?_⟩
  let x₁ : d →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
  let x₂ : d →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
  let s : Finset d := x₁.support ∪ x₂.support
  let A' : Matrix s s ℂ := A.submatrix Subtype.val Subtype.val
  let z : s → ℂ := fun i ↦ ⟨x₁ i.1, x₂ i.1⟩
  let w : s ⊕ s → ℝ := Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)
  have hq_eq : x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * A.realify i j * xj) =
      w ⬝ᵥ A'.realify *ᵥ w := by
    let e : s ⊕ s ↪ d ⊕ d :=
      ⟨Sum.map Subtype.val Subtype.val, Sum.map_injective.mpr ⟨Subtype.val_injective,
        Subtype.val_injective⟩⟩
    have hsupp : x.support ⊆ Finset.univ.map e := by
      intro p hp
      rw [Finset.mem_map]
      cases p with
      | inl i =>
        have hi : i ∈ s := Finset.mem_union_left _ (by simpa [x₁] using hp)
        exact ⟨Sum.inl ⟨i, hi⟩, Finset.mem_univ _, rfl⟩
      | inr i =>
        have hi : i ∈ s := Finset.mem_union_right _ (by simpa [x₂] using hp)
        exact ⟨Sum.inr ⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    have houter : x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * A.realify i j * xj) =
        ∑ p : s ⊕ s, ∑ q : s ⊕ s, x (e p) * A.realify (e p) (e q) * x (e q) := by
      rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp), Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp), Finset.sum_map]
      simp [star_trivial]
    rw [houter]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    cases p <;> cases q <;> simp [e, w, z, x₁, x₂, A'] <;> ring
  rw [hq_eq]
  have hreal : w ⬝ᵥ A'.realify *ᵥ w = RCLike.re (star z ⬝ᵥ A' *ᵥ z) :=
    dotProduct_realify_mulVec A' z
  rw [hreal]
  exact (hA.submatrix Subtype.val).re_dotProduct_nonneg z

/-- Realification is monotone with respect to the Loewner partial order `MatrixOrder`. -/
theorem realify_mono {d : Type*} {A B : Matrix d d ℂ} (h : A ≤ B) :
    A.realify ≤ B.realify := by
  rw [Matrix.le_iff] at h ⊢
  have hsub : B.realify - A.realify = (B - A).realify := by
    rw [sub_eq_add_neg, sub_eq_add_neg, realify_add, realify_neg]
  rw [hsub]
  exact h.realify

/-- Realification commutes with Bochner integration on `Matrix p q ℂ`. -/
theorem realify_integral {p q Ω : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Matrix p q ℂ} (hf : Integrable f μ) :
    (∫ ω, f ω ∂μ).realify = ∫ ω, (f ω).realify ∂μ := by
  let T : Matrix p q ℂ →L[ℝ] Matrix (p ⊕ p) (q ⊕ q) ℝ :=
    (realifyLinearMap p q ℂ).toContinuousLinearMap
  have hT (A : Matrix p q ℂ) : T A = A.realify := realifyLinearMap_apply A
  simpa only [hT] using (T.integral_comp_comm hf).symm

private def realifyLI (p q : Type*) [Fintype p] [Fintype q] [DecidableEq q] :
    Matrix p q ℂ →ₗᵢ[ℝ] Matrix (p ⊕ p) (q ⊕ q) ℝ where
  toFun := Matrix.realify
  map_add' := realify_add
  map_smul' := realify_smul
  norm_map' := l2_opNorm_realify

private lemma realify_finsetSum {p q ι : Type*} (s : Finset ι) (f : ι → Matrix p q ℂ) :
    (∑ i ∈ s, f i).realify = ∑ i ∈ s, (f i).realify := by
  simpa only [realifyLinearMap_apply] using map_sum (realifyLinearMap p q ℂ) f s

end RealifyBridges

/-! ### 2. Complex Hermitian Matrix Bernstein Inequalities -/

section ComplexHermitian

variable {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d ℂ}

/-- **Complex Hermitian Matrix Bernstein inequality (two-sided operator norm)**: for independent
centered bounded Hermitian complex random matrices `Z i : Ω → Matrix d d ℂ` (`i ∈ s`) on a
nonempty finite index set `d` with variance proxy `∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V`, every
`t ≥ 0` satisfies
`μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤ 4 * Fintype.card d * exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3))`.
-/
theorem complex_hermitian_matrix_bernstein_norm [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d ℂ} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      4 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  let Z' : ι → Ω → Matrix (d ⊕ d) (d ⊕ d) ℝ := fun i ω ↦ (Z i ω).realify
  have hZ'_ind : iIndepFun Z' μ :=
    hZ_ind.comp (fun _ ↦ Matrix.realify) (fun _ ↦ (realifyLI d d).continuous.measurable)
  have hZ'_meas (i : ι) : AEMeasurable (Z' i) μ :=
    (realifyLI d d).continuous.measurable.comp_aemeasurable (hZ_meas i)
  have hZ'_symm (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, (Z' i ω).IsSymm := by
    filter_upwards [hZ_herm i hi] with ω hω
    exact hω.isSymm_realify
  have hZ'_mean (i : ι) (hi : i ∈ s) : ∫ ω, Z' i ω ∂μ = 0 := by
    have hZi_int : Integrable (Z i) μ :=
      Integrable.of_bound (hZ_meas i).aestronglyMeasurable M (hZ_bdd i hi)
    rw [show (fun ω ↦ Z' i ω) = fun ω ↦ (Z i ω).realify from rfl, ← realify_integral hZi_int,
      hZ_mean i hi, realify_zero]
  have hZ'_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖Z' i ω‖ ≤ M := by
    filter_upwards [hZ_bdd i hi] with ω hω
    simpa only [Z', l2_opNorm_realify] using hω
  have hV'_le : ∑ i ∈ s, ∫ ω, (Z' i ω) ^ 2 ∂μ ≤ V.realify := by
    have hterm (i : ι) (hi : i ∈ s) :
        ∫ ω, (Z' i ω) ^ 2 ∂μ = (∫ ω, (Z i ω) ^ 2 ∂μ).realify := by
      have hsq_int : Integrable (fun ω ↦ (Z i ω) ^ 2) μ := by
        have hcont : Continuous (fun A : Matrix d d ℂ ↦ A ^ 2) := by
          simpa only [sq, id_eq] using
            (continuous_id (X := Matrix d d ℂ)).matrix_mul continuous_id
        refine Integrable.of_bound
          (hcont.measurable.comp_aemeasurable (hZ_meas i)).aestronglyMeasurable (M ^ 2) ?_
        filter_upwards [hZ_bdd i hi] with ω hω
        rw [sq]
        exact (l2_opNorm_mul (Z i ω) (Z i ω)).trans (by
          rw [← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
      have hsq_eq : (fun ω ↦ (Z' i ω) ^ 2) = fun ω ↦ ((Z i ω) ^ 2).realify := by
        ext ω
        simp only [Z', sq, realify_mul]
      rw [hsq_eq, ← realify_integral hsq_int]
    rw [sum_congr rfl hterm, ← realify_finsetSum]
    exact realify_mono hV_le
  have hbound := matrix_bernstein_norm hZ'_ind hZ'_meas hM hZ'_symm hZ'_mean hZ'_bdd hV'_le ht
  have hevent : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = {ω | t ≤ ‖∑ i ∈ s, Z' i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Z', ← realify_finsetSum, l2_opNorm_realify]
  have hcard : 2 * (Fintype.card (d ⊕ d) : ℝ) = 4 * (Fintype.card d : ℝ) := by
    simp only [Fintype.card_sum, Nat.cast_add]
    ring
  rw [hevent, ← hcard, ← l2_opNorm_realify V]
  exact hbound

/-- Empty-dimension-safe complex Hermitian Matrix Bernstein inequality assuming `0 < t`. -/
theorem complex_hermitian_matrix_bernstein_norm_of_pos (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d ℂ} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      4 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  by_cases hd : Nonempty d
  · exact complex_hermitian_matrix_bernstein_norm hZ_ind hZ_meas hM hZ_herm hZ_mean hZ_bdd
      hV_le ht.le
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have h0 : ∀ ω, ∑ i ∈ s, Z i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    simp [h0, not_le.mpr ht]

end ComplexHermitian

/-! ### 3. Complex Rectangular Matrix Bernstein Inequalities -/

section ComplexRectangular

private lemma integrable_conjTranspose_mul_complex {p q Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Matrix p q ℂ} (hX_meas : AEMeasurable X μ) {M : ℝ}
    (hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    Integrable (fun ω ↦ (X ω)ᴴ * X ω) μ := by
  classical
  have hcont : Continuous (fun A : Matrix p q ℂ ↦ Aᴴ * A) :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_id
  refine Integrable.of_bound
    (hcont.measurable.comp_aemeasurable hX_meas).aestronglyMeasurable (M ^ 2) ?_
  filter_upwards [hX_bdd] with ω hω
  refine (l2_opNorm_mul (X ω)ᴴ (X ω)).trans ?_
  rw [l2_opNorm_conjTranspose, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma realify_sum_integral_conjTranspose_mul_le {p q ι Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → Matrix p q ℂ} {s : Finset ι} {M : ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₂ : Matrix q q ℂ} (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ ≤ V₂) :
    ∑ i ∈ s, ∫ ω, ((X i ω).realify)ᵀ * (X i ω).realify ∂μ ≤ V₂.realify := by
  have hterm (i : ι) (hi : i ∈ s) :
      ∫ ω, ((X i ω).realify)ᵀ * (X i ω).realify ∂μ = (∫ ω, (X i ω)ᴴ * X i ω ∂μ).realify := by
    have hmul : (fun ω ↦ ((X i ω).realify)ᵀ * (X i ω).realify) =
        fun ω ↦ ((X i ω)ᴴ * X i ω).realify := by
      ext ω
      rw [← realify_conjTranspose, ← realify_mul]
    rw [hmul, ← realify_integral (integrable_conjTranspose_mul_complex (hX_meas i) (hX_bdd i hi))]
  rw [sum_congr rfl hterm, ← realify_finsetSum]
  exact realify_mono hV₂

variable {p q ι Ω : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → Matrix p q ℂ}

private lemma integrable_mul_conjTranspose_complex {X : Ω → Matrix p q ℂ}
    (hX_meas : AEMeasurable X μ) {M : ℝ} (hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    Integrable (fun ω ↦ X ω * (X ω)ᴴ) μ := by
  have hcont : Continuous (fun A : Matrix p q ℂ ↦ A * Aᴴ) :=
    continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  refine Integrable.of_bound
    (hcont.measurable.comp_aemeasurable hX_meas).aestronglyMeasurable (M ^ 2) ?_
  filter_upwards [hX_bdd] with ω hω
  refine (l2_opNorm_mul (X ω) (X ω)ᴴ).trans ?_
  rw [l2_opNorm_conjTranspose, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma realify_sum_integral_mul_conjTranspose_le {s : Finset ι} {M : ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix p p ℂ} (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ ≤ V₁) :
    ∑ i ∈ s, ∫ ω, (X i ω).realify * ((X i ω).realify)ᵀ ∂μ ≤ V₁.realify := by
  have hterm (i : ι) (hi : i ∈ s) :
      ∫ ω, (X i ω).realify * ((X i ω).realify)ᵀ ∂μ = (∫ ω, X i ω * (X i ω)ᴴ ∂μ).realify := by
    have hmul : (fun ω ↦ (X i ω).realify * ((X i ω).realify)ᵀ) =
        fun ω ↦ (X i ω * (X i ω)ᴴ).realify := by
      ext ω
      rw [← realify_conjTranspose, ← realify_mul]
    rw [hmul, ← realify_integral (integrable_mul_conjTranspose_complex (hX_meas i) (hX_bdd i hi))]
  rw [sum_congr rfl hterm, ← realify_finsetSum]
  exact realify_mono hV₁

/-- **Complex Rectangular Matrix Bernstein inequality**: for independent centered bounded complex
rectangular random matrices `X i : Ω → Matrix p q ℂ` (`i ∈ s`) with `Nonempty (p ⊕ q)` and
Gram variance proxies `∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ ≤ V₁` and
`∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ ≤ V₂`, every `t ≥ 0` satisfies
`μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤`
`2 * (card p + card q) * exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3))`. -/
theorem complex_rectangular_matrix_bernstein_norm [Nonempty (p ⊕ q)]
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix p p ℂ} (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ ≤ V₁)
    {V₂ : Matrix q q ℂ} (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ ≤ V₂)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * ((Fintype.card p + Fintype.card q : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) := by
  have _ : Nonempty ((p ⊕ p) ⊕ (q ⊕ q)) := by
    obtain a | b := Classical.arbitrary (p ⊕ q)
    · exact ⟨Sum.inl (Sum.inl a)⟩
    · exact ⟨Sum.inr (Sum.inl b)⟩
  let X' : ι → Ω → Matrix (p ⊕ p) (q ⊕ q) ℝ := fun i ω ↦ (X i ω).realify
  have hX'_ind : iIndepFun X' μ :=
    hX_ind.comp (fun _ ↦ Matrix.realify) (fun _ ↦ (realifyLI p q).continuous.measurable)
  have hX'_meas (i : ι) : AEMeasurable (X' i) μ :=
    (realifyLI p q).continuous.measurable.comp_aemeasurable (hX_meas i)
  have hX'_mean (i : ι) (hi : i ∈ s) : ∫ ω, X' i ω ∂μ = 0 := by
    have hXi_int : Integrable (X i) μ :=
      Integrable.of_bound (hX_meas i).aestronglyMeasurable M (hX_bdd i hi)
    rw [show (fun ω ↦ X' i ω) = fun ω ↦ (X i ω).realify from rfl, ← realify_integral hXi_int,
      hX_mean i hi, realify_zero]
  have hX'_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖X' i ω‖ ≤ M := by
    filter_upwards [hX_bdd i hi] with ω hω
    simpa only [X', l2_opNorm_realify] using hω
  have hV₁' := realify_sum_integral_mul_conjTranspose_le hX_meas hX_bdd hV₁
  have hV₂' := realify_sum_integral_conjTranspose_mul_le hX_meas hX_bdd hV₂
  have hbound := rectangular_matrix_bernstein_norm hX'_ind hX'_meas hM hX'_mean hX'_bdd
    hV₁' hV₂' ht
  have hevent : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} = {ω | t ≤ ‖∑ i ∈ s, X' i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X', ← realify_finsetSum, l2_opNorm_realify]
  have hcard : ((Fintype.card (p ⊕ p) + Fintype.card (q ⊕ q) : ℕ) : ℝ) =
      2 * ((Fintype.card p + Fintype.card q : ℕ) : ℝ) := by
    simp only [Fintype.card_sum, Nat.cast_add]
    ring
  rw [hevent, ← hcard, ← l2_opNorm_realify V₁, ← l2_opNorm_realify V₂]
  exact hbound

/-- Empty-dimension-safe complex rectangular Matrix Bernstein inequality assuming `0 < t`. -/
theorem complex_rectangular_matrix_bernstein_norm_of_pos
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix p p ℂ} (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ ≤ V₁)
    {V₂ : Matrix q q ℂ} (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ ≤ V₂)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * ((Fintype.card p + Fintype.card q : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) := by
  by_cases hpq : Nonempty (p ⊕ q)
  · exact complex_rectangular_matrix_bernstein_norm hX_ind hX_meas hM hX_mean hX_bdd
      hV₁ hV₂ ht.le
  · have : IsEmpty (p ⊕ q) := not_nonempty_iff.mp hpq
    have : IsEmpty p := Function.isEmpty (Sum.inl : p → p ⊕ q)
    have : IsEmpty q := Function.isEmpty (Sum.inr : q → p ⊕ q)
    have h0 : ∀ ω, ∑ i ∈ s, X i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    simp [h0, not_le.mpr ht]

/-- **High-probability quantile form of Complex Rectangular Matrix Bernstein**: without assuming
`[Nonempty (p ⊕ q)]`, for any `0 < δ ≤ 1` and scalar variance upper bound `max ‖V₁‖ ‖V₂‖ ≤ v`,
letting `u = Real.log ((2 * (Fintype.card p + Fintype.card q) : ℕ) / δ)`,
`1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤ √(2 * v * u) + 2 / 3 * M * u}`. -/
theorem complex_rectangular_matrix_bernstein_probReal_norm_le
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix p p ℂ} (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ ≤ V₁)
    {V₂ : Matrix q q ℂ} (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ ≤ V₂)
    {v : ℝ} (hv : max ‖V₁‖ ‖V₂‖ ≤ v) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤
      Real.sqrt (2 * v * Real.log (((2 * (Fintype.card p + Fintype.card q) : ℕ) : ℝ) / δ)) +
        2 / 3 * M * Real.log (((2 * (Fintype.card p + Fintype.card q) : ℕ) : ℝ) / δ)} := by
  let X' : ι → Ω → Matrix (p ⊕ p) (q ⊕ q) ℝ := fun i ω ↦ (X i ω).realify
  have hX'_ind : iIndepFun X' μ :=
    hX_ind.comp (fun _ ↦ Matrix.realify) (fun _ ↦ (realifyLI p q).continuous.measurable)
  have hX'_meas (i : ι) : AEMeasurable (X' i) μ :=
    (realifyLI p q).continuous.measurable.comp_aemeasurable (hX_meas i)
  have hX'_mean (i : ι) (hi : i ∈ s) : ∫ ω, X' i ω ∂μ = 0 := by
    have hXi_int : Integrable (X i) μ :=
      Integrable.of_bound (hX_meas i).aestronglyMeasurable M (hX_bdd i hi)
    rw [show (fun ω ↦ X' i ω) = fun ω ↦ (X i ω).realify from rfl, ← realify_integral hXi_int,
      hX_mean i hi, realify_zero]
  have hX'_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖X' i ω‖ ≤ M := by
    filter_upwards [hX_bdd i hi] with ω hω
    simpa only [X', l2_opNorm_realify] using hω
  have hV₁' := realify_sum_integral_mul_conjTranspose_le hX_meas hX_bdd hV₁
  have hV₂' := realify_sum_integral_conjTranspose_mul_le hX_meas hX_bdd hV₂
  have hv' : max ‖V₁.realify‖ ‖V₂.realify‖ ≤ v := by
    rwa [l2_opNorm_realify, l2_opNorm_realify]
  have hbound := rectangular_matrix_bernstein_probReal_norm_le hX'_ind hX'_meas hM hX'_mean
    hX'_bdd hV₁' hV₂' hv' hδ0 hδ1
  have hcard : Fintype.card (p ⊕ p) + Fintype.card (q ⊕ q) =
      2 * (Fintype.card p + Fintype.card q) := by
    simp only [Fintype.card_sum]
    omega
  rw [hcard] at hbound
  have hevent : {ω | ‖∑ i ∈ s, X i ω‖ ≤
      Real.sqrt (2 * v * Real.log (((2 * (Fintype.card p + Fintype.card q) : ℕ) : ℝ) / δ)) +
        2 / 3 * M * Real.log (((2 * (Fintype.card p + Fintype.card q) : ℕ) : ℝ) / δ)} =
    {ω | ‖∑ i ∈ s, X' i ω‖ ≤
      Real.sqrt (2 * v * Real.log (((2 * (Fintype.card p + Fintype.card q) : ℕ) : ℝ) / δ)) +
        2 / 3 * M * Real.log (((2 * (Fintype.card p + Fintype.card q) : ℕ) : ℝ) / δ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X', ← realify_finsetSum, l2_opNorm_realify]
  rw [hevent]
  exact hbound

end ComplexRectangular

/-! ### 4. Concrete Positive Witnesses -/

section Witnesses

private lemma iIndepFun_fin_one_complex {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin 1 → Ω → α) :
    iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hS1 : S = {0} := by
      ext i
      simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Fin.eq_zero i, fun hi ↦ by
        obtain ⟨j, hj⟩ := hSne
        rwa [hi, ← Fin.eq_zero j]⟩
    subst hS1
    simp

/-- Positive `1 × 1` complex Hermitian Rademacher witness: verifies every hypothesis of
`complex_hermitian_matrix_bernstein_norm` with `M = 1`, `V = 1`, `‖V‖ = 1`, prefactor `4`,
exact tail probability `1` at `t = 1`, and strict bound `1 < 4 * exp (-3 / 8)`. -/
theorem complex_hermitian_matrix_bernstein_witness_fin_one :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ),
      let V : Matrix (Fin 1) (Fin 1) ℂ := 1
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, (Z i ω).IsHermitian) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧
        ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V ∧
        ‖V‖ = 1 ∧ 4 * (Fintype.card (Fin 1) : ℝ) = 4 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
          4 * (Fintype.card (Fin 1) : ℝ) * Real.exp (-((1 : ℝ) ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} <
          4 * (Fintype.card (Fin 1) : ℝ) * Real.exp (-((1 : ℝ) ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
    fun _ ω ↦ (![1, -1] ω : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let V : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hμ_prob : IsProbabilityMeasure μ :=
    (isUniformFintype_iff.mpr
      ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩).isProbabilityMeasure
  have hV_norm : ‖V‖ = 1 := by
    rw [← l2_opNorm_realify, show V.realify = (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) from
      realify_one, ← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]
  have hind : iIndepFun Z μ := iIndepFun_fin_one_complex Z
  have hmeas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ (measurable_of_finite (Z i)).aemeasurable
  have hherm : ∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, (Z i ω).IsHermitian := by
    intro i _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    fin_cases ω <;> simp [Z, isHermitian_one, IsHermitian.neg]
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, Z i ω ∂μ = 0 := by
    intro i _
    rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_two]
    simp [Z, μ]
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ) := by
    intro i _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    fin_cases ω <;> simp [Z]
  have hvar : ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
    have hconst (ω : Fin 2) : (Z 0 ω) ^ 2 = V := by
      fin_cases ω <;> simp [Z, V]
    simp [hconst]
  have hbound := complex_hermitian_matrix_bernstein_norm hind hmeas zero_le_one hherm hmean hbdd
    hvar zero_le_one
  have hprob : μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by
    rw [show {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = Set.univ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      fin_cases ω <;> simp [Z], probReal_univ]
  have hcard4 : 4 * (Fintype.card (Fin 1) : ℝ) = 4 := by norm_num
  have hexp_gt : 1 < 4 * Real.exp (-((1 : ℝ) ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) := by
    rw [hV_norm]
    have hpow : Real.exp (3 / 8 : ℝ) < 4 :=
      (Real.exp_le_exp.mpr (by norm_num : (3 / 8 : ℝ) ≤ 1)).trans_lt
        (Real.exp_one_lt_d9.trans (by norm_num))
    have hinv : 1 / 4 < (Real.exp (3 / 8 : ℝ))⁻¹ := by
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos _) hpow
    rw [show -((1 : ℝ) ^ 2 / 2) / ((1 : ℝ) + 1 * 1 / 3) = -(3 / 8 : ℝ) by norm_num, Real.exp_neg]
    linarith
  refine ⟨μ, Z, hμ_prob, hind, hmeas, hherm, hmean, hbdd, hvar, hV_norm, hcard4, hprob, hbound, ?_⟩
  rw [hprob, hcard4]
  exact hexp_gt

/-- Positive `1 × 2` genuinely complex rectangular phase-Rademacher witness (`X 0 0 0 0 = I`):
verifies every hypothesis of `complex_rectangular_matrix_bernstein_norm` with `M = 1`, `V₁ = 1`,
`V₂ = diagonal ![1, 0]`, `max ‖V₁‖ ‖V₂‖ = 1`, prefactor `2 * (1 + 2) = 6`, exact tail
probability `1` at `t = 1`, and strict bound `1 < 6 * exp (-3 / 8)`. -/
theorem complex_rectangular_matrix_bernstein_witness_fin_one_two :
    ∃ (μ : Measure (Fin 2)) (X : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 2) ℂ),
      let V₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
      let V₂ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, AEMeasurable (X i) μ) ∧
        X 0 0 0 0 = Complex.I ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω ∂μ = 0) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ)) ∧
        ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω * (X i ω)ᴴ ∂μ ≤ V₁ ∧
        ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (X i ω)ᴴ * X i ω ∂μ ≤ V₂ ∧
        max ‖V₁‖ ‖V₂‖ = 1 ∧
        2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) = 6 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} ≤
          2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} <
          2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let A : Matrix (Fin 1) (Fin 2) ℂ := Matrix.single 0 0 Complex.I
  let X : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 2) ℂ := fun _ ω ↦ (![1, -1] ω : ℝ) • A
  let V₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let V₂ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  have hμ_prob : IsProbabilityMeasure μ :=
    (isUniformFintype_iff.mpr
      ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩).isProbabilityMeasure
  have hAH_mul : Aᴴ * A = V₂ := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [A, V₂, Matrix.mul_apply, Matrix.single]
  have hA_mul_H : A * Aᴴ = V₁ := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, V₁, Matrix.mul_apply, Matrix.single]
  have hV₁_norm : ‖V₁‖ = 1 := by
    rw [← l2_opNorm_realify, show V₁.realify = (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) from
      realify_one, ← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]
  have hV₂_norm : ‖V₂‖ = 1 := by
    rw [l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      fin_cases j <;> norm_num) (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℂ) 0)
  have hA_norm : ‖A‖ = 1 := by
    have hsq : ‖A‖ * ‖A‖ = 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hAH_mul, hV₂_norm]
    nlinarith [norm_nonneg A]
  have hmax : max ‖V₁‖ ‖V₂‖ = 1 := by simp [hV₁_norm, hV₂_norm]
  have hind : iIndepFun X μ := iIndepFun_fin_one_complex X
  have hmeas : ∀ i, AEMeasurable (X i) μ := fun i ↦ (measurable_of_finite (X i)).aemeasurable
  have hX00 : X 0 0 0 0 = Complex.I := by simp [X, A, Matrix.single]
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω ∂μ = 0 := by
    intro i _
    rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_two]
    simp [X, μ]
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ) := by
    intro i _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    fin_cases ω <;> simp [X, hA_norm]
  have hvar1 : ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω * (X i ω)ᴴ ∂μ ≤ V₁ := by
    have hconst (ω : Fin 2) : X 0 ω * (X 0 ω)ᴴ = V₁ := by
      fin_cases ω <;> simp [X, hA_mul_H]
    simp [hconst]
  have hvar2 : ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (X i ω)ᴴ * X i ω ∂μ ≤ V₂ := by
    have hconst (ω : Fin 2) : (X 0 ω)ᴴ * X 0 ω = V₂ := by
      fin_cases ω <;> simp [X, hAH_mul]
    simp [hconst]
  have hbound := complex_rectangular_matrix_bernstein_norm hind hmeas zero_le_one hmean hbdd
    hvar1 hvar2 zero_le_one
  have hprob : μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 := by
    rw [show {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = Set.univ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      fin_cases ω <;> simp [X, hA_norm], probReal_univ]
  have hcard6 : 2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) = 6 := by norm_num
  have hexp_gt : 1 < 6 * Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) := by
    rw [hmax]
    have hpow : Real.exp (3 / 8 : ℝ) < 6 :=
      (Real.exp_le_exp.mpr (by norm_num : (3 / 8 : ℝ) ≤ 1)).trans_lt
        (Real.exp_one_lt_d9.trans (by norm_num))
    have hinv : 1 / 6 < (Real.exp (3 / 8 : ℝ))⁻¹ := by
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos _) hpow
    rw [show -((1 : ℝ) ^ 2 / 2) / ((1 : ℝ) + 1 * 1 / 3) = -(3 / 8 : ℝ) by norm_num, Real.exp_neg]
    linarith
  refine ⟨μ, X, hμ_prob, hind, hmeas, hX00, hmean, hbdd, hvar1, hvar2, hmax, hcard6, hprob,
    hbound, ?_⟩
  rw [hprob, hcard6]
  exact hexp_gt

end Witnesses

end Matrix
