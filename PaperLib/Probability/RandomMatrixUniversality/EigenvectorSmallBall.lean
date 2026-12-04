module

public import PaperLib.Probability.RandomMatrixUniversality.EntrywiseLocalLaw

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Measurable Eigenvector Selection and Sub-Gaussian Small-Ball Estimates

This module provides the measurable eigenvector selection and 1D Berry--Esseen small-ball
infrastructure used in `EigenvalueRepulsion` to establish 1-gap level repulsion for sub-Gaussian
Wigner matrices:

1. **Measurable unit eigenvector selector** `measurableEigenvector`, constructed via the
   spectral-projection limit `Q_k(B) = (1 + (k + 1) (B - μ I)^2)⁻¹ → P_ker(B)`.
2. **Deterministic minor eigenvector inner-product bound**
   `norm_eigenvector_mul_norm_dotProduct_le`.
3. **1D Berry--Esseen small-ball estimate** `measureReal_norm_dotProduct_le_of_subgaussian` for
   linear combinations of independent sub-Gaussian complex entries (both real symmetric and
   complex Hermitian).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Measurable unit eigenvector selector -/

section MeasurableEigenvector

private def pickFirstNonzeroCol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℂ :=
  (List.finRange n).foldr
    (fun r acc ↦ if (fun a ↦ M a r) ≠ 0 then (fun a ↦ M a r) else acc)
    0

private lemma measurable_pickFirstNonzeroCol {n : ℕ} :
    Measurable (pickFirstNonzeroCol (n := n)) := by
  suffices h : ∀ L : List (Fin n),
      Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦
        L.foldr (fun r acc ↦ if (fun a ↦ M a r) ≠ 0 then (fun a ↦ M a r) else acc) 0) from
    h (List.finRange n)
  intro L
  induction L with
  | nil => exact measurable_const
  | cons r L ih =>
    simp only [List.foldr_cons]
    have hcol : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦ fun a ↦ M a r) :=
      measurable_pi_iff.mpr fun a ↦ (measurable_pi_apply r).comp (measurable_pi_apply a)
    have hset : MeasurableSet {M : Matrix (Fin n) (Fin n) ℂ | (fun a ↦ M a r) ≠ 0} :=
      (measurableSet_eq_fun hcol measurable_const).compl
    exact Measurable.ite hset hcol ih

private lemma pickFirstNonzeroCol_mem_cols_and_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ≠ 0) :
    (∃ r : Fin n, pickFirstNonzeroCol M = fun a ↦ M a r) ∧ pickFirstNonzeroCol M ≠ 0 := by
  have hcol_ex : ∃ r : Fin n, (fun a ↦ M a r) ≠ 0 := by
    by_contra h
    push Not at h
    apply hM
    ext a r
    exact congrFun (h r) a
  suffices h : ∀ L : List (Fin n), (∃ r ∈ L, (fun a ↦ M a r) ≠ 0) →
      (∃ r ∈ L, L.foldr (fun r acc ↦ if (fun a ↦ M a r) ≠ 0 then (fun a ↦ M a r) else acc) 0 =
        fun a ↦ M a r) ∧
      L.foldr (fun r acc ↦ if (fun a ↦ M a r) ≠ 0 then (fun a ↦ M a r) else acc) 0 ≠ 0 by
    obtain ⟨r₀, hr₀⟩ := hcol_ex
    obtain ⟨⟨r, _, hr⟩, hne⟩ := h (List.finRange n) ⟨r₀, List.mem_finRange r₀, hr₀⟩
    exact ⟨⟨r, hr⟩, hne⟩
  intro L
  induction L with
  | nil => rintro ⟨r, hr, _⟩; cases hr
  | cons r L ih =>
    intro hex
    simp only [List.foldr_cons]
    split_ifs with hr
    · exact ⟨⟨r, List.mem_cons_self, rfl⟩, hr⟩
    · obtain ⟨r', hr', hne'⟩ := hex
      rcases List.mem_cons.mp hr' with rfl | hr'L
      · exact absurd hne' hr
      · obtain ⟨⟨r'', hr'', heq⟩, hnz⟩ := ih ⟨r', hr'L, hne'⟩
        exact ⟨⟨r'', List.mem_cons_of_mem r hr'', heq⟩, hnz⟩

private def kerProj {n : ℕ} (i : Fin (Fintype.card (Fin n)))
    (B : {B : Matrix (Fin n) (Fin n) ℂ // B.IsHermitian}) : Matrix (Fin n) (Fin n) ℂ :=
  Unitary.conjStarAlgAut ℂ _ B.2.eigenvectorUnitary
    (Matrix.diagonal fun j ↦ if B.2.eigenvalues j = B.2.eigenvalues₀ i then 1 else 0)

private lemma kerProj_measurable {n : ℕ} (i : Fin (Fintype.card (Fin n))) :
    Measurable (kerProj (n := n) i) := by
  let Q : ℕ → {B : Matrix (Fin n) (Fin n) ℂ // B.IsHermitian} → Matrix (Fin n) (Fin n) ℂ :=
    fun k B ↦
      (1 + (((k + 1 : ℕ) : ℝ) : ℂ) • (B.1 - (B.2.eigenvalues₀ i : ℂ) • 1) ^ 2)⁻¹
  have hinv_meas :
      Measurable (Inv.inv : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := by
    have heq : (Inv.inv : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
        fun A ↦ (A.det)⁻¹ • A.adjugate := by
      ext A a b; simp [Matrix.inv_def]
    rw [heq]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have hQ_meas (k : ℕ) : Measurable (Q k) := by
    have hB : Measurable (fun B : {B : Matrix (Fin n) (Fin n) ℂ // B.IsHermitian} ↦ B.1) :=
      measurable_subtype_coe
    have hμ : Measurable (fun B : {B : Matrix (Fin n) (Fin n) ℂ // B.IsHermitian} ↦
        (B.2.eigenvalues₀ i : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply i).comp (Matrix.measurable_eigenvalues₀ (n := Fin n) (𝕜 := ℂ)))
    have hsub : Measurable (fun B : {B : Matrix (Fin n) (Fin n) ℂ // B.IsHermitian} ↦
        B.1 - (B.2.eigenvalues₀ i : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      hB.sub (hμ.smul measurable_const)
    have hsq : Measurable (fun B : {B : Matrix (Fin n) (Fin n) ℂ // B.IsHermitian} ↦
        (B.1 - (B.2.eigenvalues₀ i : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2) :=
      hsub.pow_const 2
    exact hinv_meas.comp (measurable_const.add
      ((continuous_const_smul (((k + 1 : ℕ) : ℝ) : ℂ)).measurable.comp hsq))
  refine measurable_of_tendsto_metrizable hQ_meas (tendsto_pi_nhds.mpr fun B ↦ ?_)
  set μ : ℝ := B.2.eigenvalues₀ i
  set U := B.2.eigenvectorUnitary
  have hQ_eq (k : ℕ) : Q k B =
      Unitary.conjStarAlgAut ℂ _ U
        (Matrix.diagonal fun j ↦
          ((1 + ((k + 1 : ℕ) : ℝ) * (B.2.eigenvalues j - μ) ^ 2 : ℝ) : ℂ)⁻¹) := by
    let d : Fin n → ℂ := fun j ↦
      ((1 + ((k + 1 : ℕ) : ℝ) * (B.2.eigenvalues j - μ) ^ 2 : ℝ) : ℂ)
    have hd_ne (j : Fin n) : d j ≠ 0 := by
      refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
      positivity
    have hmat_eq : 1 + (((k + 1 : ℕ) : ℝ) : ℂ) • (B.1 - (μ : ℂ) • 1) ^ 2 =
        Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal d) := by
      have hB_diag : B.1 = Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal (RCLike.ofReal ∘ B.2.eigenvalues)) := B.2.spectral_theorem
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = Unitary.conjStarAlgAut ℂ _ U 1 :=
        (map_one _).symm
      rw [hB_diag]
      conv_lhs => rw [h1, ← map_smul, ← map_sub, ← map_pow, ← map_smul, ← map_add]
      congr 1
      have hsub_diag : Matrix.diagonal (RCLike.ofReal ∘ B.2.eigenvalues) -
          (μ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
          Matrix.diagonal (fun j : Fin n ↦ (B.2.eigenvalues j : ℂ) - (μ : ℂ)) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      rw [hsub_diag, sq, Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul, d]
        push_cast; ring
      · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    have hmul : Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal d) *
        Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun j ↦ (d j)⁻¹) = 1 := by
      rw [← map_mul, Matrix.diagonal_mul_diagonal]
      have hdiag1 : Matrix.diagonal (fun j ↦ d j * (d j)⁻¹) = 1 := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [mul_inv_cancel₀ (hd_ne a)]
        · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      rw [hdiag1, map_one]
    dsimp only [Q]
    rw [hmat_eq]
    exact Matrix.inv_eq_right_inv hmul
  simp_rw [hQ_eq]
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ Unitary.conjStarAlgAut ℂ _ U M) :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine hcont.continuousAt.tendsto.comp ?_
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq]
    by_cases hμ : B.2.eigenvalues a = μ
    · simp [hμ, μ]
    · have hμ' : B.2.eigenvalues a ≠ B.2.eigenvalues₀ i := hμ
      simp only [hμ', ↓reduceIte]
      have hpos : 0 < (B.2.eigenvalues a - μ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hμ)
      have hreal : Tendsto
          (fun k : ℕ ↦ (1 + ((k + 1 : ℕ) : ℝ) * (B.2.eigenvalues a - μ) ^ 2)⁻¹)
          atTop (𝓝 0) := by
        refine Tendsto.inv_tendsto_atTop ?_
        refine Filter.tendsto_atTop_add_const_left _ 1 ?_
        exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hpos
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hreal
  · simp [Matrix.diagonal_apply_ne _ hab]

/-- Measurably selects a unit eigenvector of a Hermitian matrix `B` for eigenvalue `λ_i(B)`. -/
def measurableEigenvector {n : ℕ} (i : Fin (Fintype.card (Fin n)))
    (B : {B : Matrix (Fin n) (Fin n) ℂ // B.IsHermitian}) : Fin n → ℂ :=
  let v := pickFirstNonzeroCol (kerProj i B)
  ((‖WithLp.toLp 2 v‖ : ℝ) : ℂ)⁻¹ • v

/-- `measurableEigenvector i` is measurable on the subtype of Hermitian matrices. -/
theorem measurable_measurableEigenvector {n : ℕ} (i : Fin (Fintype.card (Fin n))) :
    Measurable (measurableEigenvector (n := n) i) := by
  have hv : Measurable (fun B : {B : Matrix (Fin n) (Fin n) ℂ // B.IsHermitian} ↦
      pickFirstNonzeroCol (kerProj i B)) :=
    measurable_pickFirstNonzeroCol.comp (kerProj_measurable i)
  have hsc : Measurable (fun B : {B : Matrix (Fin n) (Fin n) ℂ // B.IsHermitian} ↦
      ((‖WithLp.toLp 2 (pickFirstNonzeroCol (kerProj i B))‖ : ℝ) : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp hv))).inv
  exact hsc.smul hv

/-- `measurableEigenvector i B` is a unit eigenvector of `B` with eigenvalue
`B.2.eigenvalues₀ i`. -/
theorem measurableEigenvector_spec {n : ℕ} (i : Fin (Fintype.card (Fin n)))
    (B : {B : Matrix (Fin n) (Fin n) ℂ // B.IsHermitian}) :
    ‖WithLp.toLp 2 (measurableEigenvector i B)‖ = 1 ∧
    B.1 *ᵥ measurableEigenvector i B = (B.2.eigenvalues₀ i : ℂ) • measurableEigenvector i B := by
  set P := kerProj i B
  set μ := B.2.eigenvalues₀ i
  have hP_ne : P ≠ 0 := by
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have he_val : B.2.eigenvalues (e i) = μ := by
      simp [Matrix.IsHermitian.eigenvalues, e, μ]
    intro h0
    have hdiag0 : (Matrix.diagonal fun j : Fin n ↦
        if B.2.eigenvalues j = μ then (1 : ℂ) else 0) = 0 := by
      have h1 := congrArg (Unitary.conjStarAlgAut ℂ _ (star B.2.eigenvectorUnitary)) h0
      simp only [P, kerProj, ← Unitary.conjStarAlgAut_mul_apply, Unitary.star_mul_self,
        map_one, map_zero] at h1
      exact h1
    have h1 := congrFun (congrFun hdiag0 (e i)) (e i)
    simp [he_val] at h1
  have hBP : B.1 * P = (μ : ℂ) • P := by
    have hmul : B.1 * P = Unitary.conjStarAlgAut ℂ _ B.2.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ B.2.eigenvalues)) * P :=
      congrArg (· * P) B.2.spectral_theorem
    rw [hmul]
    dsimp only [P, kerProj]
    rw [← map_mul, ← map_smul, Matrix.diagonal_mul_diagonal]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hμ : B.2.eigenvalues a = B.2.eigenvalues₀ i
      · simp [hμ, μ]
      · simp [hμ]
    · simp [Matrix.diagonal_apply_ne _ hab]
  obtain ⟨⟨r, hr⟩, hv_ne⟩ := pickFirstNonzeroCol_mem_cols_and_ne_zero hP_ne
  set v := pickFirstNonzeroCol P
  have hv_norm_pos : 0 < ‖WithLp.toLp 2 v‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hv_ne
    ext a
    exact congrFun (congrArg WithLp.ofLp h0) a
  have hBv : B.1 *ᵥ v = (μ : ℂ) • v := by
    have hcol : v = P *ᵥ Pi.single r 1 := by
      ext a
      rw [hr, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hcol, Matrix.mulVec_mulVec, hBP, Matrix.smul_mulVec]
  constructor
  · change ‖WithLp.toLp 2 (((‖WithLp.toLp 2 v‖ : ℝ) : ℂ)⁻¹ • v)‖ = 1
    rw [show WithLp.toLp 2 (((‖WithLp.toLp 2 v‖ : ℝ) : ℂ)⁻¹ • v) =
        ((‖WithLp.toLp 2 v‖ : ℝ) : ℂ)⁻¹ • WithLp.toLp 2 v from rfl,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_norm_pos.le,
      inv_mul_cancel₀ hv_norm_pos.ne']
  · change B.1 *ᵥ (((‖WithLp.toLp 2 v‖ : ℝ) : ℂ)⁻¹ • v) =
      (μ : ℂ) • (((‖WithLp.toLp 2 v‖ : ℝ) : ℂ)⁻¹ • v)
    rw [Matrix.mulVec_smul, hBv, smul_comm]

end MeasurableEigenvector

/-! ### Deterministic minor eigenvector inner product bound -/

section MinorInnerProduct

/-- Deterministic Cauchy-interlacing inner-product bound relating an eigenvector of `A` and an
eigenvector of its `a`-th principal minor. -/
theorem norm_eigenvector_mul_norm_dotProduct_le {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.IsHermitian)
    (a : Fin (n + 1)) {u : EuclideanSpace ℂ (Fin (n + 1))} (hu_norm : ‖u‖ = 1)
    {lam : ℝ} (hu_eig : A *ᵥ u.ofLp = (lam : ℂ) • u.ofLp)
    {v : EuclideanSpace ℂ (Fin n)} (hv_norm : ‖v‖ = 1)
    {μ : ℝ} (hv_eig : (A.submatrix a.succAbove a.succAbove) *ᵥ v.ofLp = (μ : ℂ) • v.ofLp) :
    ‖u.ofLp a‖ * ‖star v.ofLp ⬝ᵥ fun k : Fin n ↦ A (a.succAbove k) a‖ ≤ |lam - μ| := by
  set B : Matrix (Fin n) (Fin n) ℂ := A.submatrix a.succAbove a.succAbove
  have hB : B.IsHermitian := hA.submatrix a.succAbove
  let col_a : Fin n → ℂ := fun k ↦ A (a.succAbove k) a
  let w : Fin n → ℂ := fun k ↦ u.ofLp (a.succAbove k)
  have hBw : B *ᵥ w + u.ofLp a • col_a = (lam : ℂ) • w := by
    ext k
    have hrow := congrFun hu_eig (a.succAbove k)
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, B,
      Matrix.submatrix_apply, col_a, w] at hrow ⊢
    rw [Fin.sum_univ_succAbove _ a] at hrow
    linear_combination hrow
  have hstar_vB : star v.ofLp ᵥ* B = (μ : ℂ) • star v.ofLp := by
    have h1 := congrArg star hv_eig
    rw [star_smul, Complex.star_def, Complex.conj_ofReal] at h1
    rw [← hB.eq, ← Matrix.star_mulVec, h1]
  have hid : u.ofLp a * (star v.ofLp ⬝ᵥ col_a) = ((lam - μ : ℝ) : ℂ) * (star v.ofLp ⬝ᵥ w) := by
    have hdot := congrArg (fun f : Fin n → ℂ ↦ star v.ofLp ⬝ᵥ f) hBw
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
    have hBv : star v.ofLp ⬝ᵥ (B *ᵥ w) = (μ : ℂ) * (star v.ofLp ⬝ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, hstar_vB, smul_dotProduct, smul_eq_mul]
    rw [hBv] at hdot
    push_cast
    linear_combination hdot
  have hw_le : ‖WithLp.toLp 2 w‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ a]
      simp only [w]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [hu_norm, one_pow] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 w)]
  have hcs : ‖star v.ofLp ⬝ᵥ w‖ ≤ 1 := by
    have hinner : inner ℂ v (WithLp.toLp 2 w) = star v.ofLp ⬝ᵥ w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [← hinner]
    calc ‖inner ℂ v (WithLp.toLp 2 w)‖ ≤ ‖v‖ * ‖WithLp.toLp 2 w‖ := norm_inner_le_norm _ _
      _ = ‖WithLp.toLp 2 w‖ := by rw [hv_norm, one_mul]
      _ ≤ 1 := hw_le
  calc ‖u.ofLp a‖ * ‖star v.ofLp ⬝ᵥ col_a‖
      = ‖u.ofLp a * (star v.ofLp ⬝ᵥ col_a)‖ := (norm_mul _ _).symm
    _ = ‖((lam - μ : ℝ) : ℂ) * (star v.ofLp ⬝ᵥ w)‖ := by rw [hid]
    _ = |lam - μ| * ‖star v.ofLp ⬝ᵥ w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |lam - μ| * 1 := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    _ = |lam - μ| := mul_one _

end MinorInnerProduct

/-! ### Sub-Gaussian moment bounds and 1D Berry--Esseen small-ball estimate -/

section BerryEsseenSmallBall

private lemma integral_le_zero_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ≥0}
    (hX : HasSubgaussianMGF X K P) : ∫ ω, X ω ∂P ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set μ := ∫ ω, X ω ∂P
  have hμ_pos : 0 < μ := hpos
  set t : ℝ := min 1 (min (Real.sqrt ((K : ℝ) + 1))⁻¹ (μ / (2 * ((K : ℝ) + 1))))
  have ht_pos : 0 < t := lt_min one_pos (lt_min (by positivity) (by positivity))
  have ht_sq_le : (K : ℝ) * t ^ 2 / 2 ≤ 1 := by
    have ht_le : t ≤ (Real.sqrt ((K : ℝ) + 1))⁻¹ :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hsq : t ^ 2 ≤ ((K : ℝ) + 1)⁻¹ :=
      (pow_le_pow_left₀ ht_pos.le ht_le 2).trans_eq (by rw [inv_pow, Real.sq_sqrt (by positivity)])
    have : (K : ℝ) * t ^ 2 ≤ ((K : ℝ) + 1) * ((K : ℝ) + 1)⁻¹ :=
      mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at this
    linarith
  have hexp_le : Real.exp ((K : ℝ) * t ^ 2 / 2) - 1 ≤ ((K : ℝ) + 1) * t ^ 2 := by
    set u := (K : ℝ) * t ^ 2 / 2
    have hu_nn : 0 ≤ u := by positivity
    have hquad := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_nonneg hu_nn]; exact ht_sq_le)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add, Nat.factorial_two,
      Nat.cast_ofNat] at hquad
    norm_num [Nat.succ_eq_add_one] at hquad
    have h1 : Real.exp u - (1 + u) ≤ u ^ 2 * (3 / 4) := (le_abs_self _).trans hquad
    have hu_sq : u ^ 2 ≤ u := by nlinarith
    have h2 : Real.exp u - 1 ≤ 2 * u := by nlinarith
    dsimp only [u] at h2
    nlinarith [sq_nonneg t]
  have hμ_bound : t * μ ≤ ((K : ℝ) + 1) * t ^ 2 := by
    have hpt : ∀ ω, 1 + t * X ω ≤ Real.exp (t * X ω) := fun ω ↦ by
      linarith [Real.add_one_le_exp (t * X ω)]
    have hint_lhs : Integrable (fun ω ↦ 1 + t * X ω) P :=
      (integrable_const (1 : ℝ)).add (hX.integrable.const_mul t)
    have h1 : 1 + t * μ ≤ ∫ ω, Real.exp (t * X ω) ∂P := by
      calc 1 + t * μ
          = ∫ ω, (1 + t * X ω) ∂P := by
              rw [integral_add (integrable_const _) (hX.integrable.const_mul t), integral_const,
                probReal_univ, one_smul, integral_const_mul]
        _ ≤ ∫ ω, Real.exp (t * X ω) ∂P := integral_mono hint_lhs (hX.integrable_exp_mul t) hpt
    have hmgf := hX.mgf_le t
    rw [mgf] at hmgf
    linarith
  have ht_le_μ : t ≤ μ / (2 * ((K : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hcontra : ((K : ℝ) + 1) * t ≤ μ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht_le_μ (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)
    have h2 : ((K : ℝ) + 1) * (μ / (2 * ((K : ℝ) + 1))) = μ / 2 := by
      field_simp [(by positivity : (K : ℝ) + 1 ≠ 0)]
    exact h1.trans_eq h2
  have hcancel : μ ≤ ((K : ℝ) + 1) * t := by nlinarith
  linarith

private lemma integral_eq_zero_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ≥0}
    (hX : HasSubgaussianMGF X K P) : ∫ ω, X ω ∂P = 0 := by
  have h1 : ∫ ω, X ω ∂P ≤ 0 := integral_le_zero_of_hasSubgaussianMGF hX
  have h2 : ∫ ω, (-X) ω ∂P ≤ 0 := integral_le_zero_of_hasSubgaussianMGF hX.neg
  have h2' : -(∫ ω, X ω ∂P) ≤ 0 := by
    simpa only [Pi.neg_apply, integral_neg] using h2
  linarith

private lemma integrable_abs_pow_three_and_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ≥0}
    (hX : HasSubgaussianMGF X K P) :
    Integrable (fun ω ↦ |X ω| ^ 3) P ∧ ∫ ω, |X ω| ^ 3 ∂P ≤ 24 * (K : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hK : (K : ℝ) = 0
  · have hK0 : K = 0 := NNReal.coe_eq_zero.mp hK
    subst hK0
    have h0 : X =ᵐ[P] 0 := hX.ae_eq_zero_of_hasSubgaussianMGF_zero
    have habs0 : (fun ω ↦ |X ω| ^ 3) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h0] with ω hω
      simp [hω]
    refine ⟨(integrable_const (0 : ℝ)).congr habs0.symm, ?_⟩
    rw [integral_congr_ae habs0, integral_zero]
    positivity
  · have hK_pos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK)
    set t : ℝ := (Real.sqrt (K : ℝ))⁻¹
    have ht_pos : 0 < t := by positivity
    have hpt (ω : Ω) : |X ω| ^ 3 ≤
        6 * t⁻¹ ^ 3 * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) := by
      have hpow := Real.pow_div_factorial_le_exp (t * |X ω|) (by positivity) 3
      have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hfac] at hpow
      have hexp_abs : Real.exp (t * |X ω|) ≤ Real.exp (t * X ω) + Real.exp ((-t) * X ω) := by
        rcases le_or_gt 0 (X ω) with hnn | hneg
        · rw [abs_of_nonneg hnn]
          linarith [Real.exp_pos ((-t) * X ω)]
        · rw [abs_of_neg hneg, mul_neg, ← neg_mul]
          linarith [Real.exp_pos (t * X ω)]
      have h1 : (t * |X ω|) ^ 3 ≤ 6 * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) := by
        linarith
      rw [mul_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ t⁻¹ ^ 3)
      have hcancel : t⁻¹ ^ 3 * (t ^ 3 * |X ω| ^ 3) = |X ω| ^ 3 := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht_pos.ne', one_pow, one_mul]
      linarith
    have hdom_int : Integrable
        (fun ω ↦ 6 * t⁻¹ ^ 3 * (Real.exp (t * X ω) + Real.exp ((-t) * X ω))) P :=
      ((hX.integrable_exp_mul t).add (hX.integrable_exp_mul (-t))).const_mul _
    have hint : Integrable (fun ω ↦ |X ω| ^ 3) P := by
      refine hdom_int.mono' ((hX.aestronglyMeasurable.norm).pow 3) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt ω
    refine ⟨hint, ?_⟩
    have hmgf1 : ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp (1 / 2) := by
      have h1 := hX.mgf_le t
      have hsq : (K : ℝ) * t ^ 2 / 2 = 1 / 2 := by
        dsimp only [t]
        rw [inv_pow, Real.sq_sqrt hK_pos.le, mul_inv_cancel₀ hK_pos.ne']
      simpa [mgf, hsq] using h1
    have hmgf2 : ∫ ω, Real.exp ((-t) * X ω) ∂P ≤ Real.exp (1 / 2) := by
      have h1 := hX.mgf_le (-t)
      have hsq : (K : ℝ) * (-t) ^ 2 / 2 = 1 / 2 := by
        dsimp only [t]
        rw [neg_sq, inv_pow, Real.sq_sqrt hK_pos.le, mul_inv_cancel₀ hK_pos.ne']
      rw [mgf, hsq] at h1
      exact h1
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hquad := Real.exp_bound (x := 1 / 2) (n := 2) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add, Nat.factorial_two,
        Nat.cast_ofNat] at hquad
      norm_num [Nat.succ_eq_add_one] at hquad
      linarith [(le_abs_self _).trans hquad]
    have hpow_eq : t⁻¹ ^ 3 = (K : ℝ) ^ (3 / 2 : ℝ) := by
      dsimp only [t]
      rw [inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
      congr 1; norm_num
    calc ∫ ω, |X ω| ^ 3 ∂P
        ≤ ∫ ω, 6 * t⁻¹ ^ 3 * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) ∂P :=
          integral_mono hint hdom_int hpt
      _ = 6 * t⁻¹ ^ 3 * (∫ ω, Real.exp (t * X ω) ∂P + ∫ ω, Real.exp ((-t) * X ω) ∂P) := by
          rw [integral_const_mul, integral_add (hX.integrable_exp_mul t)
            (hX.integrable_exp_mul (-t))]
      _ ≤ 6 * t⁻¹ ^ 3 * (Real.exp (1 / 2) + Real.exp (1 / 2)) := by gcongr
      _ ≤ 6 * t⁻¹ ^ 3 * 4 := by gcongr; linarith
      _ = 24 * (K : ℝ) ^ (3 / 2 : ℝ) := by rw [hpow_eq]; ring

private lemma cdf_gaussianReal_zero_one_sub_le {a b : ℝ} (hab : a ≤ b) :
    cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a ≤ b - a := by
  rw [cdf_eq_real, cdf_eq_real]
  have hsub : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab
  have hdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
    ext x; simp
  rw [← measureReal_sdiff hsub measurableSet_Iic, hdiff, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hpdf_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt_ge1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
      have : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      exact Real.one_le_sqrt.mpr this
    have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge1
    have hexp_le1 : Real.exp (-x ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    exact (mul_le_mul hinv_le1 hexp_le1 (Real.exp_nonneg _) zero_le_one).trans_eq (mul_one 1)
  calc ∫ x in Set.Ioc a b, gaussianPDFReal 0 1 x
      ≤ ∫ _x in Set.Ioc a b, (1 : ℝ) :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioc fun x _ ↦ hpdf_le x
    _ = b - a := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma measureReal_abs_sum_le_of_berryEsseen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hY : ∀ j < N, Measurable (Y j))
    (hind : iIndepFun ((Finset.range N).restrict Y) P)
    (hint3 : ∀ j < N, Integrable (fun ω ↦ |Y j ω| ^ 3) P)
    (hmean : ∀ j < N, ∫ ω, Y j ω ∂P = 0)
    {B : ℝ} (hB_eq : B = ∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂P) (hB : 0 < B)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | |∑ j ∈ Finset.range N, Y j ω| ≤ t} ≤
      3 * t / Real.sqrt B +
        54 * B ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range N, ∫ ω, |Y j ω| ^ 3 ∂P := by
  set S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, Y j ω
  set σ : ℝ := Real.sqrt B
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hB
  have hsub1 : {ω | |S ω| ≤ t} ⊆ {ω | S ω ≤ t} \ {ω | S ω ≤ -2 * t} := by
    intro ω hω
    simp only [mem_ofPred_eq, abs_le] at hω
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_le]
    exact ⟨hω.2, by linarith⟩
  have hsub2 : {ω | S ω ≤ -2 * t} ⊆ {ω | S ω ≤ t} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢; linarith
  have hS_meas : Measurable S :=
    Finset.measurable_sum (Finset.range N) fun j hj ↦ hY j (Finset.mem_range.mp hj)
  have hmeas_le (c : ℝ) : MeasurableSet {ω | S ω ≤ c} :=
    measurableSet_le hS_meas measurable_const
  have hdiff_eq : P.real ({ω | S ω ≤ t} \ {ω | S ω ≤ -2 * t}) =
      P.real {ω | S ω ≤ t} - P.real {ω | S ω ≤ -2 * t} :=
    measureReal_sdiff hsub2 (hmeas_le (-2 * t))
  have hscale (c : ℝ) : {ω | S ω ≤ c} = {ω | σ⁻¹ * S ω ≤ c / σ} := by
    ext ω
    simp only [mem_ofPred_eq, div_eq_inv_mul]
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hσ_pos)).symm
  have hY_aem : ∀ j < N, AEMeasurable (Y j) P := fun j hj ↦ (hY j hj).aemeasurable
  have hBE1 := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hY_aem hind hint3 hmean
    (hB_eq ▸ hB) (t / σ)
  have hBE2 := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hY_aem hind hint3 hmean
    (hB_eq ▸ hB) (-2 * t / σ)
  rw [← hB_eq] at hBE1 hBE2
  have hcdf_diff : cdf (gaussianReal 0 1) (t / σ) - cdf (gaussianReal 0 1) (-2 * t / σ) ≤
      3 * t / σ := by
    have h1 := cdf_gaussianReal_zero_one_sub_le (a := -2 * t / σ) (b := t / σ)
      (div_le_div_of_nonneg_right (by linarith) hσ_pos.le)
    linarith [show t / σ - -2 * t / σ = 3 * t / σ by ring]
  have hBE1' := (abs_le.mp hBE1).2
  have hBE2' := (abs_le.mp hBE2).1
  calc P.real {ω | |S ω| ≤ t}
      ≤ P.real ({ω | S ω ≤ t} \ {ω | S ω ≤ -2 * t}) := measureReal_mono hsub1
    _ = P.real {ω | σ⁻¹ * S ω ≤ t / σ} - P.real {ω | σ⁻¹ * S ω ≤ -2 * t / σ} := by
        rw [hdiff_eq, hscale t, hscale (-2 * t)]
    _ ≤ 3 * t / σ + 54 * B ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range N, ∫ ω, |Y j ω| ^ 3 ∂P := by
        dsimp only [S, σ] at hBE1' hBE2' hcdf_diff ⊢
        linarith

/-- 1D Berry--Esseen small-ball bound for a linear combination of independent sub-Gaussian
complex random variables with independent real and imaginary parts. -/
theorem measureReal_norm_dotProduct_le_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {K : ℝ≥0} {X : Fin n → Ω → ℂ}
    (hmeas : ∀ k : Fin n, Measurable (X k))
    (hindep : iIndepFun X P)
    (hre_im : ∀ k : Fin n, IndepFun (fun ω ↦ (X k ω).re) (fun ω ↦ (X k ω).im) P)
    (hsg_re : ∀ k : Fin n, HasSubgaussianMGF (fun ω ↦ (X k ω).re) K P)
    (hsg_im : ∀ k : Fin n, HasSubgaussianMGF (fun ω ↦ (X k ω).im) K P)
    {c_lo : ℝ} (hc_lo : 0 < c_lo)
    (hvar_lo : ∀ k : Fin n, c_lo ≤ ∫ ω, ‖X k ω‖ ^ 2 ∂P)
    {v : Fin n → ℂ} (hv_norm : ∑ k : Fin n, ‖v k‖ ^ 2 = 1)
    {D : ℝ} (hD : ∀ k : Fin n, ‖v k‖ ≤ D)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | ‖star v ⬝ᵥ fun k ↦ X k ω‖ ≤ t} ≤
      3 * t / Real.sqrt (c_lo / 2) +
        54 * (c_lo / 2) ^ (-(3 / 2 : ℝ)) * (48 * (K : ℝ) ^ (3 / 2 : ℝ) * D) := by
  have hjoint := iIndepFun_re_im_sum hindep hre_im
  have hsum_var :
      (∑ k : Fin n, ((v k).re ^ 2 * ∫ ω, (X k ω).re ^ 2 ∂P +
          (v k).im ^ 2 * ∫ ω, (X k ω).im ^ 2 ∂P)) +
      (∑ k : Fin n, ((v k).re ^ 2 * ∫ ω, (X k ω).im ^ 2 ∂P +
          (v k).im ^ 2 * ∫ ω, (X k ω).re ^ 2 ∂P)) ≥ c_lo := by
    have hnorm_sq (k : Fin n) : ∫ ω, ‖X k ω‖ ^ 2 ∂P =
        ∫ ω, (X k ω).re ^ 2 ∂P + ∫ ω, (X k ω).im ^ 2 ∂P := by
      have hint_re : Integrable (fun ω ↦ (X k ω).re ^ 2) P := (hsg_re k).memLp 2 |>.integrable_sq
      have hint_im : Integrable (fun ω ↦ (X k ω).im ^ 2) P := (hsg_im k).memLp 2 |>.integrable_sq
      rw [← integral_add hint_re hint_im]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hadd : (∑ k : Fin n, ((v k).re ^ 2 * ∫ ω, (X k ω).re ^ 2 ∂P +
            (v k).im ^ 2 * ∫ ω, (X k ω).im ^ 2 ∂P)) +
        (∑ k : Fin n, ((v k).re ^ 2 * ∫ ω, (X k ω).im ^ 2 ∂P +
            (v k).im ^ 2 * ∫ ω, (X k ω).re ^ 2 ∂P)) =
        ∑ k : Fin n, ‖v k‖ ^ 2 * ∫ ω, ‖X k ω‖ ^ 2 ∂P := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hnorm_sq k, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hadd]
    calc c_lo = (∑ k : Fin n, ‖v k‖ ^ 2) * c_lo := by rw [hv_norm, one_mul]
      _ = ∑ k : Fin n, ‖v k‖ ^ 2 * c_lo := Finset.sum_mul _ _ _
      _ ≤ ∑ k : Fin n, ‖v k‖ ^ 2 * ∫ ω, ‖X k ω‖ ^ 2 ∂P :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hvar_lo k) (sq_nonneg _)
  -- Helper for any linear combination `∑ (a_k X_k.re + b_k X_k.im)` with `a_k^2 + b_k^2 = ‖v k‖^2`
  have hlin (a b : Fin n → ℝ) (hab : ∀ k, a k ^ 2 + b k ^ 2 = ‖v k‖ ^ 2)
      (hvar_ge : c_lo / 2 ≤ ∑ k : Fin n, (a k ^ 2 * ∫ ω, (X k ω).re ^ 2 ∂P +
        b k ^ 2 * ∫ ω, (X k ω).im ^ 2 ∂P)) :
      P.real {ω | |∑ k : Fin n, (a k * (X k ω).re + b k * (X k ω).im)| ≤ t} ≤
        3 * t / Real.sqrt (c_lo / 2) +
          54 * (c_lo / 2) ^ (-(3 / 2 : ℝ)) * (48 * (K : ℝ) ^ (3 / 2 : ℝ) * D) := by
    let Y : ℕ → Ω → ℝ := fun j ω ↦
      if h1 : j < n then a ⟨j, h1⟩ * (X ⟨j, h1⟩ ω).re
      else if h2 : j - n < n then b ⟨j - n, h2⟩ * (X ⟨j - n, h2⟩ ω).im
      else 0
    have hY_sum (ω : Ω) : ∑ j ∈ Finset.range (2 * n), Y j ω =
        ∑ k : Fin n, (a k * (X k ω).re + b k * (X k ω).im) := by
      rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [Y, k.isLt]
      · rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ by
          have hnot : ¬ (n + k.val < n) := by omega
          simp [Y, hnot, k.isLt]
    have hY_meas (j : ℕ) (hj : j < 2 * n) : Measurable (Y j) := by
      dsimp only [Y]
      split_ifs with h1 h2
      · exact (Complex.continuous_re.measurable.comp (hmeas _)).const_mul _
      · exact (Complex.continuous_im.measurable.comp (hmeas _)).const_mul _
      · exact measurable_const
    let idxMap : (Finset.range (2 * n) : Set ℕ) → Fin n ⊕ Fin n := fun j ↦
      if h : j.1 < n then Sum.inl ⟨j.1, h⟩
      else Sum.inr ⟨j.1 - n, by have := Finset.mem_range.mp j.2; omega⟩
    have hidx_inj : Function.Injective idxMap := by
      intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
      have h₁ := Finset.mem_range.mp hj₁
      have h₂ := Finset.mem_range.mp hj₂
      dsimp only [idxMap] at h
      by_cases c₁ : j₁ < n <;> by_cases c₂ : j₂ < n
      · simp only [c₁, c₂, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at h
        exact Subtype.ext h
      · simp only [c₁, c₂, ↓reduceDIte, reduceCtorEq] at h
      · simp only [c₁, c₂, ↓reduceDIte, reduceCtorEq] at h
      · simp only [c₁, c₂, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at h
        exact Subtype.ext (by dsimp only at c₁ c₂ h ⊢; omega)
    have hY_indep : iIndepFun ((Finset.range (2 * n)).restrict Y) P := by
      have hpre := hjoint.precomp hidx_inj
      let scale : (Finset.range (2 * n) : Set ℕ) → ℝ → ℝ := fun j x ↦
        if h1 : j.1 < n then a ⟨j.1, h1⟩ * x
        else b ⟨j.1 - n, by have := Finset.mem_range.mp j.2; omega⟩ * x
      have hcomp := hpre.comp scale fun j ↦ by
        dsimp only [scale]; split_ifs <;> exact measurable_const.mul measurable_id
      convert hcomp using 1
      ext ⟨j, hj⟩ ω
      have hj' := Finset.mem_range.mp hj
      dsimp only [Finset.restrict, Set.domRestrict_apply, Function.comp_apply, Y, idxMap, scale]
      by_cases h1 : j < n
      · simp only [h1, ↓reduceDIte, Sum.elim_inl]
      · have h2 : j - n < n := by omega
        simp only [h1, h2, ↓reduceDIte, Sum.elim_inr]
    have hY_int3 (j : ℕ) (hj : j < 2 * n) : Integrable (fun ω ↦ |Y j ω| ^ 3) P := by
      dsimp only [Y]
      split_ifs with h1 h2
      · have h3 := (integrable_abs_pow_three_and_le_of_hasSubgaussianMGF (hsg_re ⟨j, h1⟩)).1
        simpa only [abs_mul, mul_pow] using h3.const_mul (|a ⟨j, h1⟩| ^ 3)
      · have h3 := (integrable_abs_pow_three_and_le_of_hasSubgaussianMGF (hsg_im ⟨j - n, h2⟩)).1
        simpa only [abs_mul, mul_pow] using h3.const_mul (|b ⟨j - n, h2⟩| ^ 3)
      · simp
    have hY_mean (j : ℕ) (hj : j < 2 * n) : ∫ ω, Y j ω ∂P = 0 := by
      dsimp only [Y]
      split_ifs with h1 h2
      · rw [integral_const_mul, integral_eq_zero_of_hasSubgaussianMGF (hsg_re _), mul_zero]
      · rw [integral_const_mul, integral_eq_zero_of_hasSubgaussianMGF (hsg_im _), mul_zero]
      · simp
    set B : ℝ := ∑ j ∈ Finset.range (2 * n), ∫ ω, Y j ω ^ 2 ∂P
    have hB_eq : B = ∑ k : Fin n, (a k ^ 2 * ∫ ω, (X k ω).re ^ 2 ∂P +
        b k ^ 2 * ∫ ω, (X k ω).im ^ 2 ∂P) := by
      dsimp only [B]
      rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ by
          simp only [Y, k.isLt, ↓reduceDIte, mul_pow, integral_const_mul]
      · rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ by
          have hnot : ¬ (n + k.val < n) := by omega
          simp only [Y, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, k.isLt, mul_pow,
            integral_const_mul]
    have hB_ge : c_lo / 2 ≤ B := hB_eq ▸ hvar_ge
    have hB_pos : 0 < B := (half_pos hc_lo).trans_le hB_ge
    have hρ3_le : ∑ j ∈ Finset.range (2 * n), ∫ ω, |Y j ω| ^ 3 ∂P ≤
        48 * (K : ℝ) ^ (3 / 2 : ℝ) * D := by
      rw [two_mul, Finset.sum_range_add]
      have h1 : ∑ j ∈ Finset.range n, ∫ ω, |Y j ω| ^ 3 ∂P ≤
          24 * (K : ℝ) ^ (3 / 2 : ℝ) * D := by
        rw [Finset.sum_range]
        calc ∑ k : Fin n, ∫ ω, |Y k.val ω| ^ 3 ∂P
            = ∑ k : Fin n, |a k| ^ 3 * ∫ ω, |(X k ω).re| ^ 3 ∂P := by
                refine Finset.sum_congr rfl fun k _ ↦ by
                  simp only [Y, k.isLt, ↓reduceDIte, abs_mul, mul_pow, integral_const_mul]
          _ ≤ ∑ k : Fin n, |a k| ^ 3 * (24 * (K : ℝ) ^ (3 / 2 : ℝ)) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (integrable_abs_pow_three_and_le_of_hasSubgaussianMGF (hsg_re k)).2 (by positivity)
          _ ≤ ∑ k : Fin n, (‖v k‖ ^ 2 * D) * (24 * (K : ℝ) ^ (3 / 2 : ℝ)) := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
              have ha_le : |a k| ≤ ‖v k‖ := by
                have hsq : |a k| ^ 2 ≤ ‖v k‖ ^ 2 := by
                  rw [sq_abs, ← hab k]; linarith [sq_nonneg (b k)]
                exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
              calc |a k| ^ 3 = |a k| ^ 2 * |a k| := by ring
                _ ≤ ‖v k‖ ^ 2 * D := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha_le 2)
                    (ha_le.trans (hD k)) (abs_nonneg _) (sq_nonneg _)
          _ = 24 * (K : ℝ) ^ (3 / 2 : ℝ) * D := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, hv_norm, one_mul]; ring
      have h2 : ∑ j ∈ Finset.range n, ∫ ω, |Y (n + j) ω| ^ 3 ∂P ≤
          24 * (K : ℝ) ^ (3 / 2 : ℝ) * D := by
        rw [Finset.sum_range]
        calc ∑ k : Fin n, ∫ ω, |Y (n + k.val) ω| ^ 3 ∂P
            = ∑ k : Fin n, |b k| ^ 3 * ∫ ω, |(X k ω).im| ^ 3 ∂P := by
                refine Finset.sum_congr rfl fun k _ ↦ by
                  have hnot : ¬ (n + k.val < n) := by omega
                  simp only [Y, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, k.isLt, abs_mul,
                    mul_pow, integral_const_mul]
          _ ≤ ∑ k : Fin n, |b k| ^ 3 * (24 * (K : ℝ) ^ (3 / 2 : ℝ)) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (integrable_abs_pow_three_and_le_of_hasSubgaussianMGF (hsg_im k)).2 (by positivity)
          _ ≤ ∑ k : Fin n, (‖v k‖ ^ 2 * D) * (24 * (K : ℝ) ^ (3 / 2 : ℝ)) := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hb_le : |b k| ≤ ‖v k‖ := by
                have hsq : |b k| ^ 2 ≤ ‖v k‖ ^ 2 := by
                  rw [sq_abs, ← hab k]; linarith [sq_nonneg (a k)]
                exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
              calc |b k| ^ 3 = |b k| ^ 2 * |b k| := by ring
                _ ≤ ‖v k‖ ^ 2 * D := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb_le 2)
                    (hb_le.trans (hD k)) (abs_nonneg _) (sq_nonneg _)
          _ = 24 * (K : ℝ) ^ (3 / 2 : ℝ) * D := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, hv_norm, one_mul]; ring
      linarith
    have hbe := measureReal_abs_sum_le_of_berryEsseen hY_meas hY_indep hY_int3 hY_mean rfl hB_pos ht
    have hset_eq : {ω | |∑ k : Fin n, (a k * (X k ω).re + b k * (X k ω).im)| ≤ t} =
        {ω | |∑ j ∈ Finset.range (2 * n), Y j ω| ≤ t} := by
      ext ω; simp [hY_sum ω]
    rw [hset_eq]
    refine hbe.trans ?_
    have hsqrt_le : Real.sqrt (c_lo / 2) ≤ Real.sqrt B := Real.sqrt_le_sqrt hB_ge
    have hpow_le : B ^ (-(3 / 2 : ℝ)) ≤ (c_lo / 2) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hB_pos.le, Real.rpow_neg (half_pos hc_lo).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hc_lo) _)
        (Real.rpow_le_rpow (half_pos hc_lo).le hB_ge (by norm_num))
    have hρ3_nn : 0 ≤ ∑ j ∈ Finset.range (2 * n), ∫ ω, |Y j ω| ^ 3 ∂P :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
    have h1 : 3 * t / Real.sqrt B ≤ 3 * t / Real.sqrt (c_lo / 2) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (half_pos hc_lo)) hsqrt_le
    have h2 : 54 * B ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range (2 * n), ∫ ω, |Y j ω| ^ 3 ∂P ≤
        54 * (c_lo / 2) ^ (-(3 / 2 : ℝ)) * (48 * (K : ℝ) ^ (3 / 2 : ℝ) * D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hρ3_le hρ3_nn (by positivity)
    linarith
  rcases le_or_gt (c_lo / 2) (∑ k : Fin n, ((v k).re ^ 2 * ∫ ω, (X k ω).re ^ 2 ∂P +
      (v k).im ^ 2 * ∫ ω, (X k ω).im ^ 2 ∂P)) with hre_ge | hre_lt
  · have hsub : {ω | ‖star v ⬝ᵥ fun k ↦ X k ω‖ ≤ t} ⊆
        {ω | |∑ k : Fin n, ((v k).re * (X k ω).re + (v k).im * (X k ω).im)| ≤ t} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have hre_eq : (star v ⬝ᵥ fun k ↦ X k ω).re =
          ∑ k : Fin n, ((v k).re * (X k ω).re + (v k).im * (X k ω).im) := by
        change (∑ k : Fin n, star (v k) * X k ω).re = _
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by
          simp [Complex.mul_re]
      rw [← hre_eq]
      exact (Complex.abs_re_le_norm _).trans hω
    refine (measureReal_mono hsub).trans (hlin (fun k ↦ (v k).re) (fun k ↦ (v k).im) (fun k ↦ ?_)
      hre_ge)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  · have him_ge : c_lo / 2 ≤ ∑ k : Fin n, ((-(v k).im) ^ 2 * ∫ ω, (X k ω).re ^ 2 ∂P +
        (v k).re ^ 2 * ∫ ω, (X k ω).im ^ 2 ∂P) := by
      have heq : ∑ k : Fin n, ((-(v k).im) ^ 2 * ∫ ω, (X k ω).re ^ 2 ∂P +
            (v k).re ^ 2 * ∫ ω, (X k ω).im ^ 2 ∂P) =
          ∑ k : Fin n, ((v k).re ^ 2 * ∫ ω, (X k ω).im ^ 2 ∂P +
            (v k).im ^ 2 * ∫ ω, (X k ω).re ^ 2 ∂P) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [heq]; linarith
    have hsub : {ω | ‖star v ⬝ᵥ fun k ↦ X k ω‖ ≤ t} ⊆
        {ω | |∑ k : Fin n, ((-(v k).im) * (X k ω).re + (v k).re * (X k ω).im)| ≤ t} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have him_eq : (star v ⬝ᵥ fun k ↦ X k ω).im =
          ∑ k : Fin n, ((-(v k).im) * (X k ω).re + (v k).re * (X k ω).im) := by
        change (∑ k : Fin n, star (v k) * X k ω).im = _
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by
          simp [Complex.mul_im]; ring
      rw [← him_eq]
      exact (Complex.abs_im_le_norm _).trans hω
    refine (measureReal_mono hsub).trans
      (hlin (fun k ↦ -(v k).im) (fun k ↦ (v k).re) (fun k ↦ ?_) him_ge)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

end BerryEsseenSmallBall


end ProbabilityTheory
