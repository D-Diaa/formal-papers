/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.IntervalHermite.GlobalSpace

/-!
# Assembled Global Cubic Hermite Matrices and Euler–Bernoulli Beam Boundary Conditions

Assembled global real mass, gradient stiffness, and Euler–Bernoulli bending matrices for the 1D
`C¹` cubic Hermite finite element space on an arbitrary strict interval subdivision
`y : Fin (N + 2) → ℝ`:

1. **Assembled global matrices** (`hermiteMassMatrix`, `hermiteStiffnessMatrix`,
   `hermiteBendingMatrix`): exact integral formulas, element-by-element assembly identities,
   symmetry, positive definiteness of `hermiteMassMatrix`, positive semidefiniteness and constant
   kernel of `hermiteStiffnessMatrix`, and positive semidefiniteness with exact two-dimensional
   global affine kernel (`v_{2i} = v_0 + v_1 (y_i - y_0)`, `v_{2i+1} = v_1`) of
   `hermiteBendingMatrix`.
2. **Euler–Bernoulli boundary-constrained submatrices**: general positivity criterion
   `posDef_hermiteBendingMatrix_submatrix`, positive definiteness for clamped–clamped
   (`posDef_hermiteBendingMatrix_clamped`), simply–supported
   (`posDef_hermiteBendingMatrix_simplySupported`), and cantilever
   (`posDef_hermiteBendingMatrix_cantilever`) boundary conditions, plus the singular
   Neumann-only (zero-slope) obstruction `not_posDef_hermiteBendingMatrix_neumann`.
3. **Unit-interval examples** on `[0, 1]`.

## Main definitions

* `PaperLib.FiniteElement.hermiteMassMatrix`: assembled global `C¹` cubic Hermite mass matrix.
* `PaperLib.FiniteElement.hermiteStiffnessMatrix`: assembled global `C¹` cubic Hermite gradient
  stiffness matrix.
* `PaperLib.FiniteElement.hermiteBendingMatrix`: assembled global Euler–Bernoulli cubic Hermite
  bending matrix.

## Main results

* Assembly and definiteness: `PaperLib.FiniteElement.hermiteMassMatrix_eq_sum_elem`,
  `PaperLib.FiniteElement.hermiteMassMatrix_apply_eq_integral`,
  `PaperLib.FiniteElement.hermiteMassMatrix_isSymm`,
  `PaperLib.FiniteElement.transpose_hermiteMassMatrix`,
  `PaperLib.FiniteElement.dotProduct_hermiteMassMatrix_mulVec_eq_sum_elem`,
  `PaperLib.FiniteElement.posDef_hermiteMassMatrix`,
  `PaperLib.FiniteElement.hermiteStiffnessMatrix_apply_eq_integral`,
  `PaperLib.FiniteElement.hermiteStiffnessMatrix_eq_sum_elem`,
  `PaperLib.FiniteElement.hermiteStiffnessMatrix_isSymm`,
  `PaperLib.FiniteElement.transpose_hermiteStiffnessMatrix`,
  `PaperLib.FiniteElement.dotProduct_hermiteStiffnessMatrix_mulVec_eq_sum_elem`,
  `PaperLib.FiniteElement.posSemidef_hermiteStiffnessMatrix`,
  `PaperLib.FiniteElement.dotProduct_hermiteStiffnessMatrix_mulVec_eq_zero_iff`,
  `PaperLib.FiniteElement.hermiteBendingMatrix_apply_eq_integral`,
  `PaperLib.FiniteElement.hermiteBendingMatrix_eq_sum_elem`,
  `PaperLib.FiniteElement.hermiteBendingMatrix_isSymm`,
  `PaperLib.FiniteElement.transpose_hermiteBendingMatrix`,
  `PaperLib.FiniteElement.dotProduct_hermiteBendingMatrix_mulVec_eq_sum_elem`,
  `PaperLib.FiniteElement.posSemidef_hermiteBendingMatrix`,
  `PaperLib.FiniteElement.dotProduct_hermiteBendingMatrix_mulVec_eq_zero_iff`.
* Beam boundary conditions: `PaperLib.FiniteElement.posDef_hermiteBendingMatrix_submatrix`,
  `PaperLib.FiniteElement.posDef_hermiteBendingMatrix_clamped`,
  `PaperLib.FiniteElement.posDef_hermiteBendingMatrix_simplySupported`,
  `PaperLib.FiniteElement.posDef_hermiteBendingMatrix_cantilever`,
  `PaperLib.FiniteElement.not_posDef_hermiteBendingMatrix_neumann`.
* Unit-interval examples: `PaperLib.FiniteElement.isStrictIntervalSubdivision_unitHermite`,
  `PaperLib.FiniteElement.hermiteBendingMatrix_unitInterval`,
  `PaperLib.FiniteElement.hermiteBendingMatrix_simplySupported_unitInterval`,
  `PaperLib.FiniteElement.hermiteBendingMatrix_cantilever_unitInterval`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 2nd ed.,
  Texts in Applied Mathematics 15, Springer, 2002. doi:10.1007/978-1-4757-3658-8
* P. G. Ciarlet, *Basic error estimates for elliptic problems*, in Handbook of Numerical Analysis,
  Vol. 2, North-Holland, 1991, pp. 17–351. doi:10.1016/s1570-8659(05)80039-0
* P. G. Ciarlet and P.-A. Raviart, *General Lagrange and Hermite interpolation in $\mathbb{R}^n$
  with applications to finite element methods*, Arch. Rational Mech. Anal. 46 (1972), 177–199.
  doi:10.1007/bf00252458
* A. Quarteroni and A. Valli, *Numerical Approximation of Partial Differential Equations*,
  Springer Series in Computational Mathematics 23, Springer, 1994. doi:10.1007/978-3-540-85268-1
-/

public section

noncomputable section

open Matrix Set MeasureTheory FiniteElement
open scoped BigOperators

namespace PaperLib.FiniteElement

/-! ### Private Assembly and Submatrix Helpers -/

private lemma integral_subdivision_eq_sum {N : ℕ} {y : Fin (N + 2) → ℝ} {f : ℝ → ℝ}
    (hf : ∀ e : Fin (N + 1), IntervalIntegrable f volume (y e.castSucc) (y e.succ)) :
    (∫ t in y 0..y (Fin.last (N + 1)), f t) =
      ∑ e : Fin (N + 1), ∫ t in y e.castSucc..y e.succ, f t := by
  let a : ℕ → ℝ := fun k ↦ if h : k < N + 2 then y ⟨k, h⟩ else y (Fin.last (N + 1))
  have ha : ∀ k (hk : k < N + 2), a k = y ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := f) (n := N + 1)
    fun k hk ↦ by rw [ha k (by omega), ha (k + 1) (by omega)]; exact hf ⟨k, hk⟩
  rw [ha 0 (by omega), ha (N + 1) (by omega)] at hsum
  change (∫ t in y ⟨0, by omega⟩..y ⟨N + 1, by omega⟩, f t) = _
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [ha e.val (by omega), ha (e.val + 1) (by omega)]; rfl

private lemma intervalIntegrable_and_integral_eq_of_eqOn_Ioo {a b : ℝ} (hab : a < b)
    (f g : ℝ → ℝ) (hg : Continuous g) (heq : ∀ t ∈ Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b ∧ (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  have hnull : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → t ∈ Ioo a b := by
    rw [Set.uIoc_of_le hab.le, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton b)
    simp only [Set.mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at ht
    exact le_antisymm ht.1.2 (ht.2.resolve_left (not_le_of_gt ht.1.1))
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → f t = g t := by
    filter_upwards [hnull] with t ht hmem using heq t (ht hmem)
  exact ⟨(hg.intervalIntegrable a b).congr_ae (by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with t ht hmem using (ht hmem).symm),
    intervalIntegral.integral_congr_ae hae⟩

private lemma global_gram_assembly {N M d : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (φ : Fin M → ℝ → ℝ) (loc : Fin (N + 1) → Fin d → Fin M)
    (hloc : ∀ e, Function.Injective (loc e)) (ψ : Fin (N + 1) → Fin d → ℝ → ℝ)
    (hcont : ∀ e r, Continuous (ψ e r)) (A : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ e r s, A e r s = ∫ t in y e.castSucc..y e.succ, ψ e r t * ψ e s t)
    (hmatch : ∀ (e : Fin (N + 1)) (i : Fin M) (r : Fin d), loc e r = i →
      ∀ t ∈ Ioo (y e.castSucc) (y e.succ), φ i t = ψ e r t)
    (hzero : ∀ (e : Fin (N + 1)) (i : Fin M), (∀ r : Fin d, loc e r ≠ i) →
      ∀ t ∈ Ioo (y e.castSucc) (y e.succ), φ i t = 0) (i j : Fin M) :
    (∫ t in y 0..y (Fin.last (N + 1)), φ i t * φ j t) =
      ∑ e : Fin (N + 1), ∑ r : Fin d, ∑ s : Fin d,
        if loc e r = i ∧ loc e s = j then A e r s else 0 := by
  classical
  have hcell (e : Fin (N + 1)) :
      IntervalIntegrable (fun t ↦ φ i t * φ j t) volume (y e.castSucc) (y e.succ) ∧
      (∫ t in y e.castSucc..y e.succ, φ i t * φ j t) = ∑ r, ∑ s,
        if loc e r = i ∧ loc e s = j then A e r s else 0 := by
    have hlt := hy e.castSucc_lt_succ
    have mkZ (hz : ∀ t ∈ Ioo (y e.castSucc) (y e.succ), φ i t * φ j t = 0)
        (hno : ∀ r s : Fin d, ¬ (loc e r = i ∧ loc e s = j)) :
        IntervalIntegrable (fun t ↦ φ i t * φ j t) volume (y e.castSucc) (y e.succ) ∧
        (∫ t in y e.castSucc..y e.succ, φ i t * φ j t) = ∑ r, ∑ s,
          if loc e r = i ∧ loc e s = j then A e r s else 0 := by
      obtain ⟨hI, hE⟩ := intervalIntegrable_and_integral_eq_of_eqOn_Ioo hlt
        (fun t ↦ φ i t * φ j t) (fun _ ↦ 0) continuous_const hz
      exact ⟨hI, by rw [hE, intervalIntegral.integral_zero]
                    exact (Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
                      ite_eq_right (hno r s)).symm⟩
    by_cases hi : ∃ r : Fin d, loc e r = i
    · obtain ⟨r₀, hr₀⟩ := hi
      by_cases hj : ∃ s : Fin d, loc e s = j
      · obtain ⟨s₀, hs₀⟩ := hj
        obtain ⟨hI, hE⟩ := intervalIntegrable_and_integral_eq_of_eqOn_Ioo hlt
          (fun t ↦ φ i t * φ j t) (fun t ↦ ψ e r₀ t * ψ e s₀ t)
          ((hcont e r₀).mul (hcont e s₀)) fun t ht ↦ by
            rw [hmatch e i r₀ hr₀ t ht, hmatch e j s₀ hs₀ t ht]
        refine ⟨hI, hE.trans ?_⟩; rw [← hA e r₀ s₀]; symm
        rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single s₀]
          · simp [hr₀, hs₀]
          · exact fun s _ hne ↦ ite_eq_right fun h ↦ hne (hloc e (h.2.trans hs₀.symm))
          · exact fun h ↦ absurd (Finset.mem_univ s₀) h
        · exact fun r _ hne ↦ Finset.sum_eq_zero fun s _ ↦
            ite_eq_right fun h ↦ hne (hloc e (h.1.trans hr₀.symm))
        · exact fun h ↦ absurd (Finset.mem_univ r₀) h
      · push Not at hj
        exact mkZ (fun t ht ↦ by rw [hzero e j hj t ht, mul_zero]) fun _ s h ↦ hj s h.2
    · push Not at hi
      exact mkZ (fun t ht ↦ by rw [hzero e i hi t ht, zero_mul]) fun r _ h ↦ hi r h.1
  rw [integral_subdivision_eq_sum fun e ↦ (hcell e).1]
  exact Finset.sum_congr rfl fun e _ ↦ (hcell e).2

private lemma sum_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma dotProduct_assembled_mulVec {N M d : ℕ}
    {loc : Fin (N + 1) → Fin d → Fin M} {A : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ}
    {K : Matrix (Fin M) (Fin M) ℝ}
    (hK : ∀ i j, K i j = ∑ e : Fin (N + 1), ∑ r : Fin d, ∑ s : Fin d,
      if loc e r = i ∧ loc e s = j then A e r s else 0)
    (v : Fin M → ℝ) :
    v ⬝ᵥ (K *ᵥ v) =
      ∑ e : Fin (N + 1), (fun r ↦ v (loc e r)) ⬝ᵥ (A e *ᵥ fun r ↦ v (loc e r)) := by
  classical
  have hpad (e : Fin (N + 1)) (r : Fin d) :
      (∑ i : Fin M, if loc e r = i then v i else 0) = v (loc e r) := by
    rw [Finset.sum_eq_single (loc e r)]
    · simp
    · exact fun i _ hne ↦ ite_eq_right fun he ↦ hne he.symm
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hswap (f : Fin M → Fin M → Fin (N + 1) → Fin d → Fin d → ℝ) :
      (∑ i, ∑ j, ∑ e, ∑ r, ∑ s, f i j e r s) = ∑ e, ∑ r, ∑ s, ∑ i, ∑ j, f i j e r s := by
    rw [sum_swap3 (fun i j e ↦ ∑ r, ∑ s, f i j e r s)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sum_swap3 (fun i j r ↦ ∑ s, f i j e r s)]
    exact Finset.sum_congr rfl fun r _ ↦ sum_swap3 (fun i j s ↦ f i j e r s)
  calc v ⬝ᵥ (K *ᵥ v)
      = ∑ i, ∑ j, ∑ e, ∑ r, ∑ s, (if loc e r = i then v i else 0) * A e r s *
          (if loc e s = j then v j else 0) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, hK]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hr : loc e r = i <;> by_cases hs : loc e s = j
        · rw [ite_eq_left ⟨hr, hs⟩, ite_eq_left hr, ite_eq_left hs]; ring
        · rw [ite_eq_right fun h ↦ hs h.2, ite_eq_right hs]; ring
        · rw [ite_eq_right fun h ↦ hr h.1, ite_eq_right hr]; ring
        · rw [ite_eq_right fun h ↦ hr h.1, ite_eq_right hr]; ring
    _ = ∑ e, ∑ r, ∑ s, (∑ i, if loc e r = i then v i else 0) * A e r s *
          (∑ j, if loc e s = j then v j else 0) := by
        rw [hswap]; refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ e, (fun r ↦ v (loc e r)) ⬝ᵥ (A e *ᵥ fun r ↦ v (loc e r)) :=
        Finset.sum_congr rfl fun e _ ↦ by
          simp_rw [hpad, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma dotProduct_submatrix_eq_extend {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → Prop) [Fintype {k : Fin n // P k}] (w : {k : Fin n // P k} → ℝ) (v : Fin n → ℝ)
    (hmem : ∀ k (hk : P k), v k = w ⟨k, hk⟩) (hzero : ∀ k, ¬ P k → v k = 0) :
    w ⬝ᵥ (K.submatrix Subtype.val Subtype.val *ᵥ w) = v ⬝ᵥ (K *ᵥ v) := by
  classical
  have hsum_eq (f : Fin n → ℝ) (hf0 : ∀ k, ¬ P k → f k = 0) :
      (∑ b : {k : Fin n // P k}, f b.val) = ∑ l : Fin n, f l := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P,
      Finset.sum_eq_zero fun l hl ↦ hf0 l (Finset.mem_filter.mp hl).2, add_zero]
    exact Finset.sum_bij (fun (b : {k : Fin n // P k}) _ ↦ b.val)
      (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun l hl ↦ ⟨⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  have hrow : ∀ a : {k : Fin n // P k},
      (∑ b : {k : Fin n // P k}, K a.val b.val * w b) = ∑ l : Fin n, K a.val l * v l := fun a ↦ by
    have hr := hsum_eq (fun l ↦ K a.val l * v l) fun l hl ↦ by rw [hzero l hl, mul_zero]
    refine Eq.trans ?_ hr
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hmem b.1 b.2]
  simp_rw [hrow]
  refine Eq.trans ?_ (hsum_eq (fun k ↦ v k * ∑ l : Fin n, K k l * v l)
    fun k hk ↦ by rw [hzero k hk, zero_mul])
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hmem a.1 a.2]

private lemma hermiteLocalToGlobal_zero {N : ℕ} (e : Fin (N + 1)) :
    hermiteLocalToGlobal e 0 = ⟨2 * e.castSucc.val, by omega⟩ :=
  Fin.ext (by simp only [hermiteLocalToGlobal_val, Fin.val_castSucc, Fin.val_zero, add_zero])

private lemma hermiteLocalToGlobal_one {N : ℕ} (e : Fin (N + 1)) :
    hermiteLocalToGlobal e 1 = ⟨2 * e.castSucc.val + 1, by omega⟩ :=
  Fin.ext (by simp only [hermiteLocalToGlobal_val, Fin.val_castSucc, Fin.val_one])

private lemma hermiteLocalToGlobal_two {N : ℕ} (e : Fin (N + 1)) :
    hermiteLocalToGlobal e 2 = ⟨2 * e.succ.val, by omega⟩ :=
  Fin.ext (by simp only [hermiteLocalToGlobal_val, Fin.val_succ, Fin.val_two]; omega)

private lemma hermiteLocalToGlobal_three {N : ℕ} (e : Fin (N + 1)) :
    hermiteLocalToGlobal e 3 = ⟨2 * e.succ.val + 1, by omega⟩ :=
  Fin.ext (by
    have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [hermiteLocalToGlobal_val, Fin.val_succ, h3v]; omega)

/-! ### 1. Assembled Global Mass, Gradient Stiffness, and Bending Matrices -/

section GlobalMatrices

variable {N : ℕ} {y : Fin (N + 2) → ℝ}

/-- Global `C¹` cubic Hermite real mass matrix assembled from local element mass matrices. -/
@[expose] def hermiteMassMatrix (y : Fin (N + 2) → ℝ) :
    Matrix (Fin (2 * N + 4)) (Fin (2 * N + 4)) ℝ :=
  Matrix.of fun k l ↦ ∑ e : Fin (N + 1), ∑ r : Fin 4, ∑ s : Fin 4,
    if hermiteLocalToGlobal e r = k ∧ hermiteLocalToGlobal e s = l then
      elementHermiteMassMatrix (y e.castSucc) (y e.succ) r s else 0

/-- Entrywise assembled formula for `hermiteMassMatrix y`. -/
theorem hermiteMassMatrix_apply (y : Fin (N + 2) → ℝ) (k l : Fin (2 * N + 4)) :
    hermiteMassMatrix y k l = ∑ e : Fin (N + 1), ∑ r : Fin 4, ∑ s : Fin 4,
      if hermiteLocalToGlobal e r = k ∧ hermiteLocalToGlobal e s = l then
        elementHermiteMassMatrix (y e.castSucc) (y e.succ) r s else 0 := rfl

/-- Element-by-element assembly identity for `hermiteMassMatrix y`. -/
theorem hermiteMassMatrix_eq_sum_elem (y : Fin (N + 2) → ℝ) (k l : Fin (2 * N + 4)) :
    hermiteMassMatrix y k l = ∑ e : Fin (N + 1), ∑ r : Fin 4, ∑ s : Fin 4,
      if hermiteLocalToGlobal e r = k ∧ hermiteLocalToGlobal e s = l then
        elementHermiteMassMatrix (y e.castSucc) (y e.succ) r s else 0 := rfl

/-- Exact integral formula for entries of `hermiteMassMatrix y`. -/
theorem hermiteMassMatrix_apply_eq_integral (hy : StrictMono y) (k l : Fin (2 * N + 4)) :
    hermiteMassMatrix y k l =
      ∫ t in y 0..y (Fin.last (N + 1)),
        globalCubicHermiteBasis y k t * globalCubicHermiteBasis y l t := by
  symm
  exact global_gram_assembly hy (globalCubicHermiteBasis y) hermiteLocalToGlobal
    hermiteLocalToGlobal_injective
    (fun e r ↦ cubicHermiteShape (y e.castSucc) (y e.succ) r)
    (fun e r ↦ continuous_cubicHermiteShape _ _ r)
    (fun e ↦ elementHermiteMassMatrix (y e.castSucc) (y e.succ))
    (fun _ _ _ ↦ rfl)
    (fun e i r hr _ ht ↦ by
      rw [← hr]
      exact globalCubicHermiteBasis_eq_cubicHermiteShape hy e r
        (mem_elemCell_iff.mpr (Ioo_subset_Icc_self ht)))
    (fun e i hi _ ht ↦ globalCubicHermiteBasis_eq_zero_of_ne_nodes hy hi
      (mem_elemCell_iff.mpr (Ioo_subset_Icc_self ht)))
    k l

/-- Symmetry of `hermiteMassMatrix y`. -/
theorem hermiteMassMatrix_isSymm (y : Fin (N + 2) → ℝ) : (hermiteMassMatrix y).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, hermiteMassMatrix_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [(elementHermiteMassMatrix_isSymm (y e.castSucc) (y e.succ)).apply r s]
  by_cases h : hermiteLocalToGlobal e r = l ∧ hermiteLocalToGlobal e s = k
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ⟨h'.2, h'.1⟩]

/-- Transpose invariance of `hermiteMassMatrix y`. -/
@[simp]
theorem transpose_hermiteMassMatrix (y : Fin (N + 2) → ℝ) :
    (hermiteMassMatrix y).transpose = hermiteMassMatrix y :=
  (hermiteMassMatrix_isSymm y).eq

/-- Element-by-element assembly of the `hermiteMassMatrix` quadratic form. -/
theorem dotProduct_hermiteMassMatrix_mulVec_eq_sum_elem (y : Fin (N + 2) → ℝ)
    (v : Fin (2 * N + 4) → ℝ) :
    v ⬝ᵥ (hermiteMassMatrix y *ᵥ v) = ∑ e : Fin (N + 1),
      (fun r ↦ v (hermiteLocalToGlobal e r)) ⬝ᵥ
        (elementHermiteMassMatrix (y e.castSucc) (y e.succ) *ᵥ
          fun r ↦ v (hermiteLocalToGlobal e r)) :=
  dotProduct_assembled_mulVec (hermiteMassMatrix_apply y) v

/-- Positive definiteness of `hermiteMassMatrix y` for every strict subdivision `y`. -/
theorem posDef_hermiteMassMatrix (hy : StrictMono y) : (hermiteMassMatrix y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hermiteMassMatrix_isSymm y, fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_hermiteMassMatrix_mulVec_eq_sum_elem]
  obtain ⟨k, hvk⟩ := Function.ne_iff.mp hv
  let e : Fin (N + 1) :=
    if h : k.val < 2 * N + 2 then ⟨k.val / 2, by omega⟩ else Fin.last N
  let r : Fin 4 :=
    if h : k.val < 2 * N + 2 then ⟨k.val % 2, by omega⟩ else ⟨k.val - 2 * N, by omega⟩
  have her : hermiteLocalToGlobal e r = k := by
    by_cases h : k.val < 2 * N + 2
    · refine Fin.ext ?_
      rw [hermiteLocalToGlobal_val]
      dsimp [e, r]; rw [dite_eq_left h, dite_eq_left h]; dsimp; omega
    · refine Fin.ext ?_
      rw [hermiteLocalToGlobal_val]
      dsimp [e, r]; rw [dite_eq_right h, dite_eq_right h, Fin.val_last]; dsimp; omega
  refine Finset.sum_pos' (fun e' _ ↦ by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posDef_elementHermiteMassMatrix (hy e'.castSucc_lt_succ)).posSemidef).2
      (fun s ↦ v (hermiteLocalToGlobal e' s))) ⟨e, Finset.mem_univ e, ?_⟩
  simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp
    (posDef_elementHermiteMassMatrix (hy e.castSucc_lt_succ))).2
    (show (fun s ↦ v (hermiteLocalToGlobal e s)) ≠ 0 from fun h0 ↦
      hvk (by simpa [her] using congr_fun h0 r))

/-- Global `C¹` cubic Hermite real gradient stiffness matrix
`S_{k, l} = ∫_{y_0}^{y_{N+1}} φ'_k(t) φ'_l(t) dt`. -/
@[expose] def hermiteStiffnessMatrix (y : Fin (N + 2) → ℝ) :
    Matrix (Fin (2 * N + 4)) (Fin (2 * N + 4)) ℝ :=
  Matrix.of fun k l ↦
    ∫ t in y 0..y (Fin.last (N + 1)),
      deriv (globalCubicHermiteBasis y k) t * deriv (globalCubicHermiteBasis y l) t

/-- Entrywise integral formula for `hermiteStiffnessMatrix y`. -/
theorem hermiteStiffnessMatrix_apply (y : Fin (N + 2) → ℝ) (k l : Fin (2 * N + 4)) :
    hermiteStiffnessMatrix y k l =
      ∫ t in y 0..y (Fin.last (N + 1)),
        deriv (globalCubicHermiteBasis y k) t * deriv (globalCubicHermiteBasis y l) t := rfl

/-- Exact integral formula for entries of `hermiteStiffnessMatrix y`. -/
theorem hermiteStiffnessMatrix_apply_eq_integral (y : Fin (N + 2) → ℝ) (k l : Fin (2 * N + 4)) :
    hermiteStiffnessMatrix y k l =
      ∫ t in y 0..y (Fin.last (N + 1)),
        deriv (globalCubicHermiteBasis y k) t * deriv (globalCubicHermiteBasis y l) t := rfl

/-- Element-by-element assembly identity for `hermiteStiffnessMatrix y`. -/
theorem hermiteStiffnessMatrix_eq_sum_elem (hy : StrictMono y) (k l : Fin (2 * N + 4)) :
    hermiteStiffnessMatrix y k l = ∑ e : Fin (N + 1), ∑ r : Fin 4, ∑ s : Fin 4,
      if hermiteLocalToGlobal e r = k ∧ hermiteLocalToGlobal e s = l then
        elementHermiteStiffnessMatrix (y e.castSucc) (y e.succ) r s else 0 := by
  have hsub (e : Fin (N + 1)) : Ioo (y e.castSucc) (y e.succ) ⊆ Ioo (y 0) (y (Fin.last (N + 1))) :=
    Ioo_subset_Ioo (hy.monotone (Fin.zero_le _)) (hy.monotone (Fin.le_last _))
  exact global_gram_assembly hy (fun m ↦ deriv (globalCubicHermiteBasis y m))
    hermiteLocalToGlobal hermiteLocalToGlobal_injective
    (fun e r ↦ cubicHermiteShapeDeriv (y e.castSucc) (y e.succ) r)
    (fun e r ↦ continuous_cubicHermiteShapeDeriv _ _ r)
    (fun e ↦ elementHermiteStiffnessMatrix (y e.castSucc) (y e.succ))
    (fun _ _ _ ↦ rfl)
    (fun e i r hr t ht ↦ by
      rw [← hr, deriv_globalCubicHermiteBasis_of_mem_Ioo hy _ (hsub e ht),
        globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv hy e r
          (mem_elemCell_iff.mpr (Ioo_subset_Icc_self ht))])
    (fun e i hi t ht ↦ by
      rw [deriv_globalCubicHermiteBasis_of_mem_Ioo hy _ (hsub e ht),
        globalCubicHermiteBasisDeriv_eq_zero_of_ne_nodes hy hi
          (mem_elemCell_iff.mpr (Ioo_subset_Icc_self ht))])
    k l

/-- Symmetry of `hermiteStiffnessMatrix y`. -/
theorem hermiteStiffnessMatrix_isSymm (y : Fin (N + 2) → ℝ) :
    (hermiteStiffnessMatrix y).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, hermiteStiffnessMatrix_apply, mul_comm]

/-- Transpose invariance of `hermiteStiffnessMatrix y`. -/
@[simp]
theorem transpose_hermiteStiffnessMatrix (y : Fin (N + 2) → ℝ) :
    (hermiteStiffnessMatrix y).transpose = hermiteStiffnessMatrix y :=
  (hermiteStiffnessMatrix_isSymm y).eq

/-- Element-by-element quadratic-form identity for `hermiteStiffnessMatrix y`. -/
theorem dotProduct_hermiteStiffnessMatrix_mulVec_eq_sum_elem (hy : StrictMono y)
    (v : Fin (2 * N + 4) → ℝ) :
    v ⬝ᵥ (hermiteStiffnessMatrix y *ᵥ v) = ∑ e : Fin (N + 1),
      (fun r ↦ v (hermiteLocalToGlobal e r)) ⬝ᵥ
        (elementHermiteStiffnessMatrix (y e.castSucc) (y e.succ) *ᵥ
          fun r ↦ v (hermiteLocalToGlobal e r)) :=
  dotProduct_assembled_mulVec (hermiteStiffnessMatrix_eq_sum_elem hy) v

/-- Positive semidefiniteness of `hermiteStiffnessMatrix y` for every strict subdivision `y`. -/
theorem posSemidef_hermiteStiffnessMatrix (hy : StrictMono y) :
    (hermiteStiffnessMatrix y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hermiteStiffnessMatrix_isSymm y, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_hermiteStiffnessMatrix_mulVec_eq_sum_elem hy]
  exact Finset.sum_nonneg fun e _ ↦ by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_elementHermiteStiffnessMatrix (hy e.castSucc_lt_succ))).2
      (fun r ↦ v (hermiteLocalToGlobal e r))

/-- Kernel characterization of `hermiteStiffnessMatrix y`: vanishing Dirichlet energy iff `v`
represents a global constant (`v ⟨2 * i, _⟩ = v 0 ∧ v ⟨2 * i + 1, _⟩ = 0`). -/
theorem dotProduct_hermiteStiffnessMatrix_mulVec_eq_zero_iff (hy : StrictMono y)
    (v : Fin (2 * N + 4) → ℝ) :
    v ⬝ᵥ (hermiteStiffnessMatrix y *ᵥ v) = 0 ↔
      ∀ i : Fin (N + 2), v ⟨2 * i.val, by omega⟩ = v 0 ∧ v ⟨2 * i.val + 1, by omega⟩ = 0 := by
  rw [dotProduct_hermiteStiffnessMatrix_mulVec_eq_sum_elem hy, Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ ↦ by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (posSemidef_elementHermiteStiffnessMatrix (hy e.castSucc_lt_succ))).2
        (fun r ↦ v (hermiteLocalToGlobal e r)))]
  have hiff : ∀ e : Fin (N + 1),
      (fun r ↦ v (hermiteLocalToGlobal e r)) ⬝ᵥ
        (elementHermiteStiffnessMatrix (y e.castSucc) (y e.succ) *ᵥ
          fun r ↦ v (hermiteLocalToGlobal e r)) = 0 ↔
      v (hermiteLocalToGlobal e 0) = v (hermiteLocalToGlobal e 2) ∧
        v (hermiteLocalToGlobal e 1) = 0 ∧ v (hermiteLocalToGlobal e 3) = 0 := fun e ↦
    dotProduct_elementHermiteStiffnessMatrix_mulVec_eq_zero_iff (hy e.castSucc_lt_succ)
      (fun r ↦ v (hermiteLocalToGlobal e r))
  simp only [Finset.mem_univ, forall_true_left, hiff]
  constructor
  · intro he i
    induction i using Fin.induction with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [show (⟨2 * (0 : Fin (N + 2)).val + 1, by omega⟩ : Fin (2 * N + 4)) =
        hermiteLocalToGlobal 0 1 from Fin.ext (by simp)]
      exact (he 0).2.1
    | succ e ih =>
      obtain ⟨h02, -, h3⟩ := he e
      have hv0 : v ⟨2 * e.succ.val, by omega⟩ = v 0 := by
        rw [← hermiteLocalToGlobal_two e, ← h02, hermiteLocalToGlobal_zero e]
        exact ih.1
      have hv1 : v ⟨2 * e.succ.val + 1, by omega⟩ = 0 := by
        rw [← hermiteLocalToGlobal_three e]
        exact h3
      exact ⟨hv0, hv1⟩
  · intro hi e
    obtain ⟨hvL, hdvL⟩ := hi e.castSucc
    obtain ⟨hvR, hdvR⟩ := hi e.succ
    rw [hermiteLocalToGlobal_zero, hermiteLocalToGlobal_one, hermiteLocalToGlobal_two,
      hermiteLocalToGlobal_three, hvL, hvR, hdvL, hdvR]
    exact ⟨rfl, rfl, rfl⟩

/-- Global Euler–Bernoulli cubic Hermite bending matrix
`K_{k, l} = ∫_{y_0}^{y_{N+1}} φ''_k(t) φ''_l(t) dt`. -/
@[expose] def hermiteBendingMatrix (y : Fin (N + 2) → ℝ) :
    Matrix (Fin (2 * N + 4)) (Fin (2 * N + 4)) ℝ :=
  Matrix.of fun k l ↦
    ∫ t in y 0..y (Fin.last (N + 1)),
      deriv (deriv (globalCubicHermiteBasis y k)) t *
        deriv (deriv (globalCubicHermiteBasis y l)) t

/-- Entrywise integral formula for `hermiteBendingMatrix y`. -/
theorem hermiteBendingMatrix_apply (y : Fin (N + 2) → ℝ) (k l : Fin (2 * N + 4)) :
    hermiteBendingMatrix y k l =
      ∫ t in y 0..y (Fin.last (N + 1)),
        deriv (deriv (globalCubicHermiteBasis y k)) t *
          deriv (deriv (globalCubicHermiteBasis y l)) t := rfl

/-- Exact integral formula for entries of `hermiteBendingMatrix y`. -/
theorem hermiteBendingMatrix_apply_eq_integral (y : Fin (N + 2) → ℝ) (k l : Fin (2 * N + 4)) :
    hermiteBendingMatrix y k l =
      ∫ t in y 0..y (Fin.last (N + 1)),
        deriv (deriv (globalCubicHermiteBasis y k)) t *
          deriv (deriv (globalCubicHermiteBasis y l)) t := rfl

/-- Element-by-element assembly identity for `hermiteBendingMatrix y`. -/
theorem hermiteBendingMatrix_eq_sum_elem (hy : StrictMono y) (k l : Fin (2 * N + 4)) :
    hermiteBendingMatrix y k l = ∑ e : Fin (N + 1), ∑ r : Fin 4, ∑ s : Fin 4,
      if hermiteLocalToGlobal e r = k ∧ hermiteLocalToGlobal e s = l then
        elementHermiteBendingMatrix (y e.castSucc) (y e.succ) r s else 0 :=
  global_gram_assembly hy (fun m ↦ deriv (deriv (globalCubicHermiteBasis y m)))
    hermiteLocalToGlobal hermiteLocalToGlobal_injective
    (fun e r ↦ cubicHermiteShapeSecondDeriv (y e.castSucc) (y e.succ) r)
    (fun e r ↦ continuous_cubicHermiteShapeSecondDeriv _ _ r)
    (fun e ↦ elementHermiteBendingMatrix (y e.castSucc) (y e.succ))
    (fun _ _ _ ↦ rfl)
    (fun e i r hr _ ht ↦ by
      rw [← hr]; exact deriv_deriv_globalCubicHermiteBasis_of_mem_Ioo hy e r ht)
    (fun e i hi _ ht ↦ deriv_deriv_globalCubicHermiteBasis_zero_of_mem_Ioo hy hi ht)
    k l

/-- Symmetry of `hermiteBendingMatrix y`. -/
theorem hermiteBendingMatrix_isSymm (y : Fin (N + 2) → ℝ) :
    (hermiteBendingMatrix y).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, hermiteBendingMatrix_apply, mul_comm]

/-- Transpose invariance of `hermiteBendingMatrix y`. -/
@[simp]
theorem transpose_hermiteBendingMatrix (y : Fin (N + 2) → ℝ) :
    (hermiteBendingMatrix y).transpose = hermiteBendingMatrix y :=
  (hermiteBendingMatrix_isSymm y).eq

/-- Element-by-element quadratic-form identity for `hermiteBendingMatrix y`. -/
theorem dotProduct_hermiteBendingMatrix_mulVec_eq_sum_elem (hy : StrictMono y)
    (v : Fin (2 * N + 4) → ℝ) :
    v ⬝ᵥ (hermiteBendingMatrix y *ᵥ v) = ∑ e : Fin (N + 1),
      (fun r ↦ v (hermiteLocalToGlobal e r)) ⬝ᵥ
        (elementHermiteBendingMatrix (y e.castSucc) (y e.succ) *ᵥ
          fun r ↦ v (hermiteLocalToGlobal e r)) :=
  dotProduct_assembled_mulVec (hermiteBendingMatrix_eq_sum_elem hy) v

/-- Positive semidefiniteness of `hermiteBendingMatrix y` for every strict subdivision `y`. -/
theorem posSemidef_hermiteBendingMatrix (hy : StrictMono y) :
    (hermiteBendingMatrix y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hermiteBendingMatrix_isSymm y, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_hermiteBendingMatrix_mulVec_eq_sum_elem hy]
  exact Finset.sum_nonneg fun e _ ↦ by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_elementHermiteBendingMatrix (hy e.castSucc_lt_succ))).2
      (fun r ↦ v (hermiteLocalToGlobal e r))

/-- Exact global affine kernel characterization of `hermiteBendingMatrix y`:
`v ⬝ᵥ (K *ᵥ v) = 0 ↔ ∀ i, v ⟨2 * i, _⟩ = v 0 + v 1 * (y i - y 0) ∧ v ⟨2 * i + 1, _⟩ = v 1`. -/
theorem dotProduct_hermiteBendingMatrix_mulVec_eq_zero_iff (hy : StrictMono y)
    (v : Fin (2 * N + 4) → ℝ) :
    v ⬝ᵥ (hermiteBendingMatrix y *ᵥ v) = 0 ↔
      ∀ i : Fin (N + 2),
        v ⟨2 * i.val, by omega⟩ = v 0 + v 1 * (y i - y 0) ∧
          v ⟨2 * i.val + 1, by omega⟩ = v 1 := by
  rw [dotProduct_hermiteBendingMatrix_mulVec_eq_sum_elem hy, Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ ↦ by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (posSemidef_elementHermiteBendingMatrix (hy e.castSucc_lt_succ))).2
        (fun r ↦ v (hermiteLocalToGlobal e r)))]
  have hiff : ∀ e : Fin (N + 1),
      (fun r ↦ v (hermiteLocalToGlobal e r)) ⬝ᵥ
        (elementHermiteBendingMatrix (y e.castSucc) (y e.succ) *ᵥ
          fun r ↦ v (hermiteLocalToGlobal e r)) = 0 ↔
      v (hermiteLocalToGlobal e 2) = v (hermiteLocalToGlobal e 0) +
        (y e.succ - y e.castSucc) * v (hermiteLocalToGlobal e 1) ∧
        v (hermiteLocalToGlobal e 3) = v (hermiteLocalToGlobal e 1) := fun e ↦
    dotProduct_elementHermiteBendingMatrix_mulVec_eq_zero_iff (hy e.castSucc_lt_succ)
      (fun r ↦ v (hermiteLocalToGlobal e r))
  simp only [Finset.mem_univ, forall_true_left, hiff]
  constructor
  · intro he i
    induction i using Fin.induction with
    | zero => exact ⟨by simp only [Fin.val_zero, mul_zero, sub_self, add_zero]; rfl, rfl⟩
    | succ e ih =>
      obtain ⟨ihv, ihd⟩ := ih
      obtain ⟨hv2, hd3⟩ := he e
      rw [hermiteLocalToGlobal_zero, hermiteLocalToGlobal_one, hermiteLocalToGlobal_two,
        ihv, ihd] at hv2
      rw [hermiteLocalToGlobal_one, hermiteLocalToGlobal_three, ihd] at hd3
      exact ⟨by rw [hv2]; ring, hd3⟩
  · intro hi e
    obtain ⟨hvL, hdvL⟩ := hi e.castSucc
    obtain ⟨hvR, hdvR⟩ := hi e.succ
    rw [hermiteLocalToGlobal_zero, hermiteLocalToGlobal_one, hermiteLocalToGlobal_two,
      hermiteLocalToGlobal_three, hvR, hvL, hdvL, hdvR]
    exact ⟨by ring, rfl⟩

/-! ### 2. Boundary-Constrained Euler–Bernoulli Bending Submatrices -/

/-- General boundary-condition positivity criterion for `hermiteBendingMatrix y`: if every
constrained (`¬ P k → v k = 0`) global affine mode is identically zero, then the principal
submatrix on `{k : Fin (2 * N + 4) // P k}` is positive definite. -/
theorem posDef_hermiteBendingMatrix_submatrix (hy : StrictMono y)
    (P : Fin (2 * N + 4) → Prop)
    (hBC : ∀ v : Fin (2 * N + 4) → ℝ, (∀ k, ¬ P k → v k = 0) →
      (∀ i : Fin (N + 2),
        v ⟨2 * i.val, by omega⟩ = v 0 + v 1 * (y i - y 0) ∧
          v ⟨2 * i.val + 1, by omega⟩ = v 1) → v = 0) :
    ((hermiteBendingMatrix y).submatrix
      (Subtype.val : {k : Fin (2 * N + 4) // P k} → Fin (2 * N + 4)) Subtype.val).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, star_trivial,
      (hermiteBendingMatrix_isSymm y).apply]
  · let v : Fin (2 * N + 4) → ℝ := fun k ↦ if hk : P k then w ⟨k, hk⟩ else 0
    have hv0 : ∀ k, ¬ P k → v k = 0 := fun k hk ↦ dite_eq_right hk
    have hvne : v ≠ 0 := by
      obtain ⟨⟨k, hk⟩, hwk⟩ := Function.ne_iff.mp hw
      exact Function.ne_iff.mpr ⟨k, by simpa [v, hk] using hwk⟩
    rw [star_trivial, dotProduct_submatrix_eq_extend (hermiteBendingMatrix y) P w v
      (fun _ hk ↦ dite_eq_left hk) hv0]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_hermiteBendingMatrix hy)).2 v
    rw [star_trivial] at hpsd
    refine lt_of_le_of_ne hpsd fun hzero ↦ hvne (hBC v hv0 ?_)
    exact (dotProduct_hermiteBendingMatrix_mulVec_eq_zero_iff hy v).mp hzero.symm

private lemma eq_zero_of_affine_and_left_zero {N : ℕ} {y : Fin (N + 2) → ℝ}
    {v : Fin (2 * N + 4) → ℝ} (hv0 : v 0 = 0) (hv1 : v 1 = 0)
    (haff : ∀ i : Fin (N + 2),
      v ⟨2 * i.val, by omega⟩ = v 0 + v 1 * (y i - y 0) ∧ v ⟨2 * i.val + 1, by omega⟩ = v 1) :
    v = 0 := by
  ext k
  let i : Fin (N + 2) := ⟨k.val / 2, by omega⟩
  obtain ⟨hval, hder⟩ := haff i
  rw [hv0] at hval
  rw [hv1, zero_mul, add_zero] at hval
  rw [hv1] at hder
  by_cases hpar : k.val % 2 = 0
  · rwa [show k = ⟨2 * i.val, by omega⟩ from Fin.ext (by dsimp [i]; omega)]
  · rwa [show k = ⟨2 * i.val + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega)]

/-- Clamped–clamped Euler–Bernoulli bending submatrix (`1 < k.val ∧ k.val < 2 * N + 2`,
clamping values and slopes at both endpoints) is positive definite. -/
theorem posDef_hermiteBendingMatrix_clamped (hy : StrictMono y) :
    ((hermiteBendingMatrix y).submatrix (Subtype.val : {k : Fin (2 * N + 4) //
      1 < k.val ∧ k.val < 2 * N + 2} → Fin (2 * N + 4)) Subtype.val).PosDef :=
  posDef_hermiteBendingMatrix_submatrix hy (fun k ↦ 1 < k.val ∧ k.val < 2 * N + 2)
    fun _ hbc haff ↦ eq_zero_of_affine_and_left_zero (hbc 0 (by simp)) (hbc 1 (by simp)) haff

/-- Simply–supported Euler–Bernoulli bending submatrix (`k.val ≠ 0 ∧ k.val ≠ 2 * N + 2`,
pinning deflections at both endpoints) is positive definite. -/
theorem posDef_hermiteBendingMatrix_simplySupported (hy : StrictMono y) :
    ((hermiteBendingMatrix y).submatrix (Subtype.val : {k : Fin (2 * N + 4) //
      k.val ≠ 0 ∧ k.val ≠ 2 * N + 2} → Fin (2 * N + 4)) Subtype.val).PosDef := by
  refine posDef_hermiteBendingMatrix_submatrix hy (fun k ↦ k.val ≠ 0 ∧ k.val ≠ 2 * N + 2)
    fun v hbc haff ↦ ?_
  have hv0 : v 0 = 0 := hbc 0 (by simp)
  have hvR : v ⟨2 * N + 2, by omega⟩ = 0 := hbc ⟨2 * N + 2, by omega⟩ (by simp)
  obtain ⟨hvalL, -⟩ := haff (Fin.last (N + 1))
  rw [show (⟨2 * (Fin.last (N + 1)).val, by omega⟩ : Fin (2 * N + 4)) = ⟨2 * N + 2, by omega⟩ from
      Fin.ext (by simp only [Fin.val_last]; omega),
    hvR, hv0, zero_add] at hvalL
  have hlen : y (Fin.last (N + 1)) - y 0 ≠ 0 :=
    sub_ne_zero.mpr (hy (Fin.lt_def.mpr (by simp [Fin.val_last]))).ne'
  exact eq_zero_of_affine_and_left_zero hv0 ((mul_eq_zero.mp hvalL.symm).resolve_right hlen) haff

/-- Cantilever Euler–Bernoulli bending submatrix (`1 < k.val`, clamping value and slope at the left
endpoint while leaving the right endpoint free) is positive definite. -/
theorem posDef_hermiteBendingMatrix_cantilever (hy : StrictMono y) :
    ((hermiteBendingMatrix y).submatrix (Subtype.val : {k : Fin (2 * N + 4) //
      1 < k.val} → Fin (2 * N + 4)) Subtype.val).PosDef :=
  posDef_hermiteBendingMatrix_submatrix hy (fun k ↦ 1 < k.val)
    fun _ hbc haff ↦ eq_zero_of_affine_and_left_zero (hbc 0 (by simp)) (hbc 1 (by simp)) haff

/-- Sharpness obstruction: zero-slope (Neumann-only) boundary conditions
(`k.val ≠ 1 ∧ k.val ≠ 2 * N + 3`) do NOT yield a positive-definite bending submatrix, because
constant functions `u ≡ 1` satisfy `u'(a) = u'(b) = 0` and `u'' ≡ 0`. -/
theorem not_posDef_hermiteBendingMatrix_neumann (hy : StrictMono y) :
    ¬ ((hermiteBendingMatrix y).submatrix (Subtype.val : {k : Fin (2 * N + 4) //
      k.val ≠ 1 ∧ k.val ≠ 2 * N + 3} → Fin (2 * N + 4)) Subtype.val).PosDef := by
  classical
  intro hpd
  let P : Fin (2 * N + 4) → Prop := fun k ↦ k.val ≠ 1 ∧ k.val ≠ 2 * N + 3
  let w : {k : Fin (2 * N + 4) // P k} → ℝ := fun k ↦ if k.val.val % 2 = 0 then 1 else 0
  have hw0 : w ≠ 0 := fun h ↦ by
    have h0 := congr_fun h ⟨0, by simp [P]⟩
    norm_num [w] at h0
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hw0
  let v : Fin (2 * N + 4) → ℝ := fun k ↦ if hk : P k then w ⟨k, hk⟩ else 0
  have hv_even : ∀ i : Fin (N + 2), v ⟨2 * i.val, by omega⟩ = 1 := fun i ↦ by
    have hP : P ⟨2 * i.val, by omega⟩ := by dsimp [P]; exact ⟨by omega, by omega⟩
    simp [v, hP, w]
  have hv_odd : ∀ i : Fin (N + 2), v ⟨2 * i.val + 1, by omega⟩ = 0 := fun i ↦ by
    by_cases hP : P ⟨2 * i.val + 1, by omega⟩
    · dsimp [v]; rw [dite_eq_left hP]; dsimp [w]; exact ite_eq_right fun h ↦ by omega
    · simp [v, hP]
  have hzero_v : v ⬝ᵥ (hermiteBendingMatrix y *ᵥ v) = 0 := by
    rw [dotProduct_hermiteBendingMatrix_mulVec_eq_zero_iff hy v]
    intro i
    have hv0 : v 0 = 1 := hv_even 0
    have hv1 : v 1 = 0 := hv_odd 0
    rw [hv_even i, hv_odd i, hv0, hv1, zero_mul, add_zero]; exact ⟨rfl, rfl⟩
  rw [star_trivial, dotProduct_submatrix_eq_extend (hermiteBendingMatrix y) P w v
    (fun _ hk ↦ dite_eq_left hk) (fun _ hk ↦ dite_eq_right hk), hzero_v] at hpos
  exact lt_irrefl 0 hpos

end GlobalMatrices

/-! ### 3. Unit-Interval Examples on `[0, 1]` -/

section UnitIntervalExamples

/-- Canonical single-element strict subdivision `![0, 1]` of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_unitHermite :
    Order.IsStrictIntervalSubdivision (![(0 : ℝ), 1]) 0 1 :=
  Order.isStrictIntervalSubdivision_iff.mpr
    ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num, rfl, rfl⟩

/-- On `[0, 1]`, `hermiteBendingMatrix (![0, 1])` equals `elementHermiteBendingMatrix 0 1`. -/
theorem hermiteBendingMatrix_unitInterval :
    hermiteBendingMatrix (![(0 : ℝ), 1]) = elementHermiteBendingMatrix 0 1 := by
  have hy := isStrictIntervalSubdivision_unitHermite.strictMono
  ext k l
  rw [hermiteBendingMatrix_eq_sum_elem hy, Fin.sum_univ_one]
  have h0 : (0 : Fin 1).castSucc = 0 := rfl
  have h1 : (0 : Fin 1).succ = 1 := rfl
  have hl : ∀ r : Fin 4, hermiteLocalToGlobal (0 : Fin 1) r = r := fun r ↦
    Fin.ext (by simp)
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single l]
    · simp [hl, h0, h1]
    · exact fun s _ hne ↦ ite_eq_right fun h ↦ hne (by simpa [hl] using h.2)
    · exact fun hm ↦ absurd (Finset.mem_univ l) hm
  · exact fun r _ hne ↦ Finset.sum_eq_zero fun s _ ↦
      ite_eq_right fun h ↦ hne (by simpa [hl] using h.1)
  · exact fun hm ↦ absurd (Finset.mem_univ k) hm

/-- On `[0, 1]`, the simply–supported bending submatrix (`k ∈ {1, 3}`) has entries
`[[4, 2], [2, 4]]`. -/
theorem hermiteBendingMatrix_simplySupported_unitInterval
    (i j : {k : Fin 4 // k.val ≠ 0 ∧ k.val ≠ 2}) :
    ((hermiteBendingMatrix (![(0 : ℝ), 1])).submatrix Subtype.val Subtype.val) i j =
      if i.val = j.val then 4 else 2 := by
  rw [Matrix.submatrix_apply, hermiteBendingMatrix_unitInterval,
    elementHermiteBendingMatrix_eq (zero_ne_one' ℝ)]
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  dsimp at hi hj ⊢
  fin_cases i <;> fin_cases j <;> dsimp at hi hj ⊢ <;> first | (exfalso; omega) | norm_num

/-- On `[0, 1]`, the cantilever bending submatrix (`k ∈ {2, 3}`) has entries `[[12, -6], [-6, 4]]`.
-/
theorem hermiteBendingMatrix_cantilever_unitInterval
    (i j : {k : Fin 4 // 1 < k.val}) :
    ((hermiteBendingMatrix (![(0 : ℝ), 1])).submatrix Subtype.val Subtype.val) i j =
      if i.val = 2 ∧ j.val = 2 then 12 else if i.val = 3 ∧ j.val = 3 then 4 else -6 := by
  rw [Matrix.submatrix_apply, hermiteBendingMatrix_unitInterval,
    elementHermiteBendingMatrix_eq (zero_ne_one' ℝ)]
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  dsimp at hi hj ⊢
  fin_cases i <;> fin_cases j <;> dsimp at hi hj ⊢ <;> first | (exfalso; omega) | norm_num

-- Combined global definiteness and boundary-condition example on `[0, 1]`.
example :
    let y : Fin 2 → ℝ := ![0, 1]
    (hermiteMassMatrix y).PosDef ∧
      (hermiteStiffnessMatrix y).PosSemidef ∧
      ¬ (hermiteStiffnessMatrix y).PosDef ∧
      (hermiteBendingMatrix y).PosSemidef ∧
      ¬ (hermiteBendingMatrix y).PosDef ∧
      ((hermiteBendingMatrix y).submatrix (Subtype.val : {k : Fin 4 //
        1 < k.val ∧ k.val < 2} → Fin 4) Subtype.val).PosDef ∧
      ((hermiteBendingMatrix y).submatrix (Subtype.val : {k : Fin 4 //
        k.val ≠ 0 ∧ k.val ≠ 2} → Fin 4) Subtype.val).PosDef ∧
      ((hermiteBendingMatrix y).submatrix (Subtype.val : {k : Fin 4 //
        1 < k.val} → Fin 4) Subtype.val).PosDef ∧
      ¬ ((hermiteBendingMatrix y).submatrix (Subtype.val : {k : Fin 4 //
        k.val ≠ 1 ∧ k.val ≠ 3} → Fin 4) Subtype.val).PosDef ∧
      ¬ TauCeti.IsInH1Interval 0 1
          (fun t ↦ ((deriv (globalCubicHermiteBasis y 1) t : ℝ) : ℂ)) := by
  have hy := isStrictIntervalSubdivision_unitHermite
  refine ⟨posDef_hermiteMassMatrix hy.strictMono,
    posSemidef_hermiteStiffnessMatrix hy.strictMono, fun hpd ↦ ?_,
    posSemidef_hermiteBendingMatrix hy.strictMono, fun hpd ↦ ?_,
    posDef_hermiteBendingMatrix_clamped hy.strictMono,
    posDef_hermiteBendingMatrix_simplySupported hy.strictMono,
    posDef_hermiteBendingMatrix_cantilever hy.strictMono,
    not_posDef_hermiteBendingMatrix_neumann hy.strictMono,
    not_isInH1Interval_deriv_globalCubicHermiteBasis_one⟩
  · have hne : (![1, 0, 1, 0] : Fin 4 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 0; norm_num at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
    have h0 : (![1, 0, 1, 0] : Fin 4 → ℝ) ⬝ᵥ
        (hermiteStiffnessMatrix (![(0 : ℝ), 1]) *ᵥ ![1, 0, 1, 0]) = 0 := by
      rw [dotProduct_hermiteStiffnessMatrix_mulVec_eq_zero_iff hy.strictMono]
      intro i; fin_cases i <;> simp
    rw [star_trivial, h0] at hpos
    exact lt_irrefl 0 hpos
  · have hne : (![1, 1, 2, 1] : Fin 4 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 0; norm_num at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
    have h0 : (![1, 1, 2, 1] : Fin 4 → ℝ) ⬝ᵥ
        (hermiteBendingMatrix (![(0 : ℝ), 1]) *ᵥ ![1, 1, 2, 1]) = 0 := by
      rw [dotProduct_hermiteBendingMatrix_mulVec_eq_zero_iff hy.strictMono]
      intro i; fin_cases i <;> norm_num
    rw [star_trivial, h0] at hpos
    exact lt_irrefl 0 hpos

end UnitIntervalExamples

end PaperLib.FiniteElement

end
