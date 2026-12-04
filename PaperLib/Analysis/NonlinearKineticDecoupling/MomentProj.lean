module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MomentAffine
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Last-Coordinate Projection and `L²` Plancherel Decoupling for the Moment Curve

This module proves invertibility and inverse-norm bounds for the last-`r` binomial projection
matrix, exact last-`r` projection inclusion into lower-dimensional `Γ_r`-Frenet balls, and exact
`L²` Plancherel decoupling for all `k ≥ 1` and all dilation factors `lam ≥ 0`.

## Main declarations

- Last-`r` binomial projection: `MeasureTheory.momentBinomMatrix`,
  `MeasureTheory.momentBinomMatrix_apply`, `MeasureTheory.momentBinomMatrix_det_ne_zero`,
  `MeasureTheory.momentBinomEquiv`, `MeasureTheory.momentBinomEquiv_apply`,
  `MeasureTheory.exists_momentBinomEquiv_symm_bound`, `MeasureTheory.momentLastProj`,
  `MeasureTheory.momentLastProj_apply`, `MeasureTheory.momentDiagEquiv`,
  `MeasureTheory.momentDiagEquiv_apply`, `MeasureTheory.momentDiagEquiv_symm_apply`,
  `MeasureTheory.exists_momentLastProj_mem_frenet`.
- `L²` Plancherel decoupling: `MeasureTheory.momentTube_coord_zero_mem`,
  `MeasureTheory.disjoint_momentTube_of_sep`, `MeasureTheory.momentTube_decoupling_l2`.
-/

@[expose] public section

namespace MeasureTheory

open Complex Real FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-! ### Section 4: Last-`r` Binomial Projection Matrix and Tube Inclusion -/

section LastRProjection

/-- The `r × r` binomial matrix `M_{i, j} = choose (k - r + i + 1) (j + 1)` (`0 ≤ i, j < r`). -/
def momentBinomMatrix (k r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (((k - r + i.1 + 1).choose (j.1 + 1) : ℕ) : ℝ)

/-- Entry formula for the `r × r` binomial projection matrix `momentBinomMatrix k r`. -/
@[simp]
lemma momentBinomMatrix_apply (k r : ℕ) (i j : Fin r) :
    momentBinomMatrix k r i j = (((k - r + i.1 + 1).choose (j.1 + 1) : ℕ) : ℝ) := rfl

/-- The `r × r` binomial matrix `momentBinomMatrix k r` has nonzero determinant for all `k, r : ℕ`
(proved via the polynomial root bound on `P(x) = ∑ c_j C(x, j+1)`). -/
theorem momentBinomMatrix_det_ne_zero {k r : ℕ} :
    (momentBinomMatrix k r).det ≠ 0 := by
  suffices hinj : Function.Injective (Matrix.mulVecLin (momentBinomMatrix k r)) by
    have hu : IsUnit (momentBinomMatrix k r) :=
      Matrix.mulVec_injective_iff_isUnit.mp (fun x y h ↦ hinj h)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
  -- Construct `P(X) = ∑_{j=0}^{r-1} c_j * (∏_{l=0}^j (X - l)) / (j+1)! ∈ ℝ[X]`.
  let binomPoly : ℕ → Polynomial ℝ := fun m ↦
    ((m.factorial : ℝ)⁻¹ : ℝ) • ∏ l ∈ Finset.range m, (Polynomial.X - Polynomial.C (l : ℝ))
  have hbinom_natDeg : ∀ m : ℕ, (binomPoly m).natDegree ≤ m := fun m ↦ by
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hbinom_eval_nat : ∀ m n : ℕ, (binomPoly m).eval (n : ℝ) = ((n.choose m : ℕ) : ℝ) := by
    intro m n
    simp only [binomPoly, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hprod : ∏ l ∈ Finset.range m, ((n : ℝ) - (l : ℝ)) = ((n.descFactorial m : ℕ) : ℝ) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
        by_cases hmn : m ≤ n
        · rw [Nat.cast_sub hmn]; ring
        · have h0 : n.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          have h1 : n - m = 0 := by omega
          rw [h0, h1]; simp
    rw [hprod, Nat.choose_eq_descFactorial_div_factorial,
      Nat.cast_div (Nat.factorial_dvd_descFactorial n m)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
    ring
  let P : Polynomial ℝ := ∑ j : Fin r, (c j) • binomPoly (j.1 + 1)
  have hP_deg : P.natDegree ≤ r := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le r, fun j _ ↦ ?_⟩
    exact (Polynomial.natDegree_smul_le _ _).trans ((hbinom_natDeg (j.1 + 1)).trans (by omega))
  have hP_eval : ∀ n : ℕ, P.eval (n : ℝ) =
      ∑ j : Fin r, c j * ((n.choose (j.1 + 1) : ℕ) : ℝ) := fun n ↦ by
    change (Polynomial.evalRingHom (n : ℝ)) P = _
    simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul,
      hbinom_eval_nat]
  -- `P` vanishes at `0` and at `k - r + 1, ..., k`: that's `r + 1` distinct roots!
  let roots : Finset ℝ := insert 0 (Finset.univ.image fun i : Fin r ↦ ((k - r + i.1 + 1 : ℕ) : ℝ))
  have hroots_card : roots.card = r + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_fin]
    · intro i₁ i₂ hEq
      have hnat : k - r + i₁.1 + 1 = k - r + i₂.1 + 1 := Nat.cast_injective hEq
      exact Fin.ext (by omega)
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hEq
      have hpos : (0 : ℝ) < ((k - r + i.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
  have hP_zero : P = 0 := by
    by_contra hPne
    have hsub : roots.val ≤ P.roots := by
      rw [Multiset.le_iff_subset roots.nodup]
      intro x hx
      rw [Polynomial.mem_roots hPne, Polynomial.IsRoot]
      rw [Finset.mem_val, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨i, _, rfl⟩
      · simpa using hP_eval 0
      · have hi := congrFun hc i
        simp only [Matrix.mulVec, dotProduct, momentBinomMatrix_apply, Pi.zero_apply] at hi
        rw [hP_eval (k - r + i.1 + 1)]
        simpa [mul_comm] using hi
    have hle := (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)
    rw [Finset.card_val, hroots_card] at hle
    omega
  -- Extract `c j = 0` by strong induction on `j.1`, evaluating `P` at `j.1 + 1`!
  ext j
  induction hj : j.1 using Nat.strong_induction_on generalizing j with
  | _ m ih =>
    have h0 : P.eval ((m + 1 : ℕ) : ℝ) = 0 := by rw [hP_zero, Polynomial.eval_zero]
    rw [hP_eval (m + 1)] at h0
    rw [Finset.sum_eq_single j] at h0
    · rw [hj, Nat.choose_self, Nat.cast_one, mul_one] at h0
      exact h0
    · intro l _ hlj
      by_cases hlt : l.1 < m
      · rw [ih l.1 hlt l rfl, Pi.zero_apply, zero_mul]
      · have hgt : m + 1 < l.1 + 1 := by
          have : l.1 ≠ m := fun h ↦ hlj (Fin.ext (by omega))
          omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'

/-- Linear equivalence on `ℝ^r` corresponding to the shifted last-`r` binomial matrix
`A(t₀)_{i, j} = choose (k - r + i + 1) (j + 1) * t₀ ^ (k - r + i - j)`. -/
noncomputable def momentBinomEquiv (k r : ℕ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r) := by
  let M : Matrix (Fin r) (Fin r) ℝ := momentBinomMatrix k r
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr momentBinomMatrix_det_ne_zero
  let Drow : EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (LinearEquiv.ofLinearMap
      ({ toFun := fun v ↦ WithLp.toLp 2 fun i : Fin r ↦ t₀ ^ (k - r + i.1 + 1) * v i
         map_add' := fun u v ↦ by ext i; simp [mul_add]
         map_smul' := fun c v ↦ by ext i; simp [mul_left_comm] } :
          EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
      ({ toFun := fun v ↦ WithLp.toLp 2 fun i : Fin r ↦ (t₀ ^ (k - r + i.1 + 1))⁻¹ * v i
         map_add' := fun u v ↦ by ext i; simp [mul_add]
         map_smul' := fun c v ↦ by ext i; simp [mul_left_comm] } :
          EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
      (by ext v i; simp [mul_inv_cancel_left₀ (pow_ne_zero _ ht₀)])
      (by ext v i; simp [inv_mul_cancel_left₀ (pow_ne_zero _ ht₀)])).toContinuousLinearEquiv
  let Dcol : EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (LinearEquiv.ofLinearMap
      ({ toFun := fun v ↦ WithLp.toLp 2 fun j : Fin r ↦ (t₀ ^ (j.1 + 1))⁻¹ * v j
         map_add' := fun u v ↦ by ext j; simp [mul_add]
         map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] } :
          EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
      ({ toFun := fun v ↦ WithLp.toLp 2 fun j : Fin r ↦ t₀ ^ (j.1 + 1) * v j
         map_add' := fun u v ↦ by ext j; simp [mul_add]
         map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] } :
          EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
      (by ext v j; simp [inv_mul_cancel_left₀ (pow_ne_zero _ ht₀)])
      (by ext v j; simp [mul_inv_cancel_left₀ (pow_ne_zero _ ht₀)])).toContinuousLinearEquiv
  let eM : EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (LinearEquiv.ofLinearMap
      ({ toFun := fun v ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp v))
         map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
         map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul] } :
          EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
      ({ toFun := fun v ↦ WithLp.toLp 2 (M⁻¹.mulVec (WithLp.ofLp v))
         map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
         map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul] } :
          EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
      (by
        ext v i
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
          LinearMap.id_apply]
        have h := congrFun (Matrix.mulVec_mulVec (WithLp.ofLp v) M M⁻¹) i
        rw [Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec] at h
        exact h)
      (by
        ext v i
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
          LinearMap.id_apply]
        have h := congrFun (Matrix.mulVec_mulVec (WithLp.ofLp v) M⁻¹ M) i
        rw [Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec] at h
        exact h)).toContinuousLinearEquiv
  exact Dcol.trans (eM.trans Drow)

/-- Coordinate formula for the shifted binomial equivalence `momentBinomEquiv k r ht₀`. -/
@[simp]
lemma momentBinomEquiv_apply {k r : ℕ} {t₀ : ℝ} (ht₀ : t₀ ≠ 0)
    (v : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    momentBinomEquiv k r ht₀ v i =
      ∑ j : Fin r, (((k - r + i.1 + 1).choose (j.1 + 1) : ℕ) : ℝ) *
        t₀ ^ (k - r + i.1 - j.1) * v j := by
  have hraw : momentBinomEquiv k r ht₀ v i =
      t₀ ^ (k - r + i.1 + 1) *
        ∑ j : Fin r, (((k - r + i.1 + 1).choose (j.1 + 1) : ℕ) : ℝ) *
          ((t₀ ^ (j.1 + 1))⁻¹ * v j) := rfl
  rw [hraw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hle : j.1 + 1 ≤ k - r + i.1 + 1
  · have hpow : t₀ ^ (k - r + i.1 + 1) * (t₀ ^ (j.1 + 1))⁻¹ = t₀ ^ (k - r + i.1 - j.1) := by
      have hadd : k - r + i.1 + 1 = (k - r + i.1 - j.1) + (j.1 + 1) := by omega
      rw [hadd, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ ht₀)]
    calc t₀ ^ (k - r + i.1 + 1) *
          ((((k - r + i.1 + 1).choose (j.1 + 1) : ℕ) : ℝ) * ((t₀ ^ (j.1 + 1))⁻¹ * v j))
        = (((k - r + i.1 + 1).choose (j.1 + 1) : ℕ) : ℝ) *
          (t₀ ^ (k - r + i.1 + 1) * (t₀ ^ (j.1 + 1))⁻¹) * v j := by ring
      _ = (((k - r + i.1 + 1).choose (j.1 + 1) : ℕ) : ℝ) *
          t₀ ^ (k - r + i.1 - j.1) * v j := by rw [hpow]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Explicit uniform operator-norm bound for `(momentBinomEquiv k r ht₀).symm` when
`0 < ν ≤ |t₀| ≤ 1`: `‖(momentBinomEquiv k r ht₀).symm v‖ ≤ C(k, r) * ν^(-k) * ‖v‖`. -/
theorem exists_momentBinomEquiv_symm_bound (k r : ℕ) (hrk : r ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν t₀ : ℝ}, 0 < ν → ν ≤ |t₀| → |t₀| ≤ 1 →
      ∀ (ht₀ : t₀ ≠ 0) (v : EuclideanSpace ℝ (Fin r)) (j : Fin r),
        |(momentBinomEquiv k r ht₀).symm v j| ≤
          C * ν ^ (-(k : ℝ)) * ∑ i : Fin r, |v i| := by
  let M : Matrix (Fin r) (Fin r) ℝ := momentBinomMatrix k r
  let C₀ : ℝ := 1 + ∑ j : Fin r, ∑ i : Fin r, |M⁻¹ j i|
  have hC₀ : 0 < C₀ := by
    have hnn : 0 ≤ ∑ j : Fin r, ∑ i : Fin r, |M⁻¹ j i| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨C₀, hC₀, fun {ν t₀} hν hνt ht1 ht₀ v j ↦ ?_⟩
  have hsymm : (momentBinomEquiv k r ht₀).symm v j =
      t₀ ^ (j.1 + 1) * ∑ i : Fin r, M⁻¹ j i * ((t₀ ^ (k - r + i.1 + 1))⁻¹ * v i) := rfl
  rw [hsymm, abs_mul, abs_pow]
  have htj : |t₀| ^ (j.1 + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) ht1
  have hinv : ∀ i : Fin r, |(t₀ ^ (k - r + i.1 + 1))⁻¹| ≤ ν ^ (-(k : ℝ)) := fun i ↦ by
    rw [abs_inv, abs_pow, Real.rpow_neg hν.le, Real.rpow_natCast]
    have h1 : ν ^ k ≤ ν ^ (k - r + i.1 + 1) := by
      have hν1 : ν ≤ 1 := hνt.trans ht1
      exact pow_le_pow_of_le_one hν.le hν1 (by omega)
    have h2 : ν ^ (k - r + i.1 + 1) ≤ |t₀| ^ (k - r + i.1 + 1) :=
      pow_le_pow_left₀ hν.le hνt _
    exact inv_anti₀ (pow_pos hν _) (h1.trans h2)
  have hM_le : ∀ i : Fin r, |M⁻¹ j i| ≤ C₀ := fun i ↦ by
    have h1 : |M⁻¹ j i| ≤ ∑ i' : Fin r, |M⁻¹ j i'| :=
      Finset.single_le_sum (f := fun i' ↦ |M⁻¹ j i'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i' : Fin r, |M⁻¹ j i'| ≤ ∑ j' : Fin r, ∑ i' : Fin r, |M⁻¹ j' i'| :=
      Finset.single_le_sum (f := fun j' ↦ ∑ i' : Fin r, |M⁻¹ j' i'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    linarith
  calc |t₀| ^ (j.1 + 1) * |∑ i : Fin r, M⁻¹ j i * ((t₀ ^ (k - r + i.1 + 1))⁻¹ * v i)|
      ≤ 1 * ∑ i : Fin r, |M⁻¹ j i * ((t₀ ^ (k - r + i.1 + 1))⁻¹ * v i)| :=
        mul_le_mul htj (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
    _ = ∑ i : Fin r, |M⁻¹ j i| * (|(t₀ ^ (k - r + i.1 + 1))⁻¹| * |v i|) := by
        rw [one_mul]; refine Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_mul]
    _ ≤ ∑ i : Fin r, C₀ * (ν ^ (-(k : ℝ)) * |v i|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul (hM_le i)
          (mul_le_mul_of_nonneg_right (hinv i) (abs_nonneg _)) (by positivity) hC₀.le
    _ = C₀ * ν ^ (-(k : ℝ)) * ∑ i : Fin r, |v i| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Projection `ℝ^k → ℝ^r` onto the last `r` coordinates `k - r, ..., k - 1`. -/
noncomputable def momentLastProj (k r : ℕ) (hrk : r ≤ k) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 fun i : Fin r ↦ v ⟨k - r + i.1, by omega⟩
     map_add' := fun u v ↦ by ext i; rfl
     map_smul' := fun c v ↦ by ext i; rfl } :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).toContinuousLinearMap

/-- Coordinate evaluation of the last-`r` projection `momentLastProj k r hrk`. -/
@[simp]
lemma momentLastProj_apply (k r : ℕ) (hrk : r ≤ k) (v : EuclideanSpace ℝ (Fin k)) (i : Fin r) :
    momentLastProj k r hrk v i = v ⟨k - r + i.1, by omega⟩ := rfl

/-- Anisotropic diagonal dilation `(v_0, ..., v_{r-1}) ↦ (σ^1 v_0, ..., σ^r v_{r-1})`. -/
noncomputable def momentDiagEquiv (r : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
  momentAffineEquiv r 0 hσ

/-- Coordinate formula for the anisotropic diagonal dilation `momentDiagEquiv r hσ`. -/
@[simp]
lemma momentDiagEquiv_apply (r : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (v : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    momentDiagEquiv r hσ v i = σ ^ (i.1 + 1) * v i := by
  simp only [momentDiagEquiv, momentAffineEquiv_apply, momentAffineLin_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    by_cases hlt : j.1 < i.1
    · rw [zero_pow (by omega : i.1 - j.1 ≠ 0)]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : i.1 + 1 < j.1 + 1)]; simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Coordinate formula for the inverse anisotropic diagonal dilation `(momentDiagEquiv r hσ).symm`.
-/
@[simp]
lemma momentDiagEquiv_symm_apply (r : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (v : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    (momentDiagEquiv r hσ).symm v i = (σ ^ (i.1 + 1))⁻¹ * v i := by
  apply mul_left_cancel₀ (pow_ne_zero (i.1 + 1) hσ)
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin r) ↦ w i)
    ((momentDiagEquiv r hσ).apply_symm_apply v)
  rw [momentDiagEquiv_apply] at h
  rw [h, mul_inv_cancel_left₀ (pow_ne_zero _ hσ)]

/-- Exact `r`-dimensional Frenet-frame matrix inversion for an error vector `v ∈ ℝ^r`:
if `|v i| ≤ B * τ^r / σ₁^(i+1)` for `0 < τ ≤ σ₁ ≤ 1` and `u ∈ [0, 1]`, then `v` can be written
as `∑ j, d_j • Γ_r^{(j+1)}(u)` with `|d_j| ≤ C_r * B * (τ / σ₁)^(j+1)`. -/
private lemma exists_frenet_coords_of_scaled_error (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u τ σ₁ B : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 →
      0 < τ → τ ≤ σ₁ → σ₁ ≤ 1 → 0 ≤ B →
      ∀ v : EuclideanSpace ℝ (Fin r),
        (∀ i : Fin r, |v i| ≤ B * (τ ^ r / σ₁ ^ (i.1 + 1))) →
        ∃ d : Fin r → ℝ,
          (∀ j : Fin r, |d j| ≤ C * B * (τ / σ₁) ^ (j.1 + 1)) ∧
          v = ∑ j : Fin r, d j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve r) u := by
  -- Use `momentAffineLin r u 1`! Since `L_{u, 1}` is invertible with inverse `L_{-u, 1}`,
  -- `L_{u, 1}(e_j) = (1/(j+1)!) * Γ_r^{(j+1)}(u)`!
  -- Wait: check `momentAffineLin r u 1 (e_j)`!
  -- `(L_{u, 1}(e_j))_i = C(i+1, j+1) * u^(i - j) = (1/(j+1)!) * (i+1)_{j+1} * u^(i-j)`.
  -- So `d_j = (L_{-u, 1} v)_j / (j+1)!`!
  let C : ℝ := 1 + ∑ j : Fin r, ∑ i : Fin r, (((j.1 + 1).choose (i.1 + 1) : ℕ) : ℝ)
  have hC : 0 < C := by
    have hnn : 0 ≤ ∑ j : Fin r, ∑ i : Fin r, (((j.1 + 1).choose (i.1 + 1) : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  refine ⟨C, hC, fun {u τ σ₁ B} hu hτ hτσ hσ1 hB v hv ↦ ?_⟩
  have hσ_pos : 0 < σ₁ := hτ.trans_le hτσ
  have hu_abs : |u| ≤ 1 := by rw [abs_le]; exact ⟨by linarith [hu.1], hu.2⟩
  let w : EuclideanSpace ℝ (Fin r) := momentAffineLin r (-u) 1 v
  let d : Fin r → ℝ := fun j ↦ w j / ((j.1 + 1).factorial : ℝ)
  refine ⟨d, fun j ↦ ?_, ?_⟩
  · -- Bound `|d j| ≤ |w j| ≤ C * B * (τ / σ₁)^(j+1)` using lower-triangularity of `L_{-u, 1}`.
    have hfac : (1 : ℝ) ≤ ((j.1 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hdj : |d j| ≤ |w j| := by
      rw [abs_div, Nat.abs_cast]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hfac).trans_eq (div_one _)
    refine hdj.trans ?_
    change |∑ i : Fin r, ((j.1 + 1).choose (i.1 + 1) : ℝ) * (-u) ^ (j.1 - i.1) *
        (1 : ℝ) ^ (i.1 + 1) * v i| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin r,
        |((j.1 + 1).choose (i.1 + 1) : ℝ) * (-u) ^ (j.1 - i.1) * (1 : ℝ) ^ (i.1 + 1) * v i| ≤
        ((j.1 + 1).choose (i.1 + 1) : ℝ) * (B * (τ / σ₁) ^ (j.1 + 1)) := fun i ↦ by
      by_cases hij : i.1 ≤ j.1
      · rw [one_pow, mul_one, abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_neg]
        have hu_pow : |u| ^ (j.1 - i.1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hu_abs
        have hratio : τ ^ r / σ₁ ^ (i.1 + 1) ≤ (τ / σ₁) ^ (j.1 + 1) := by
          rw [div_pow, div_le_div_iff₀ (pow_pos hσ_pos _) (pow_pos hσ_pos _)]
          have h1 : τ ^ r = τ ^ (j.1 + 1) * τ ^ (r - (j.1 + 1)) := by
            rw [← pow_add]; congr 1; omega
          have h2 : σ₁ ^ (j.1 + 1) = σ₁ ^ (i.1 + 1) * σ₁ ^ (j.1 - i.1) := by
            rw [← pow_add]; congr 1; omega
          have hτ1 : τ ≤ 1 := hτσ.trans hσ1
          calc τ ^ r * σ₁ ^ (j.1 + 1)
              = τ ^ (j.1 + 1) * τ ^ (r - (j.1 + 1)) * (σ₁ ^ (i.1 + 1) * σ₁ ^ (j.1 - i.1)) := by
                rw [h1, h2]
            _ = (τ ^ (j.1 + 1) * σ₁ ^ (i.1 + 1)) * (τ ^ (r - (j.1 + 1)) * σ₁ ^ (j.1 - i.1)) := by
                ring
            _ ≤ (τ ^ (j.1 + 1) * σ₁ ^ (i.1 + 1)) * (1 * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (pow_le_one₀ hτ.le hτ1) (pow_le_one₀ hσ_pos.le hσ1)
                    (pow_nonneg hσ_pos.le _) zero_le_one)
                  (by positivity)
            _ = τ ^ (j.1 + 1) * σ₁ ^ (i.1 + 1) := by ring
        calc ((j.1 + 1).choose (i.1 + 1) : ℝ) * |u| ^ (j.1 - i.1) * |v i|
            ≤ ((j.1 + 1).choose (i.1 + 1) : ℝ) * 1 * (B * (τ ^ r / σ₁ ^ (i.1 + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu_pow (Nat.cast_nonneg _))
                (hv i) (abs_nonneg _) (by positivity)
          _ ≤ ((j.1 + 1).choose (i.1 + 1) : ℝ) * (B * (τ / σ₁) ^ (j.1 + 1)) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio hB)
                (Nat.cast_nonneg _)
      · rw [Nat.choose_eq_zero_of_lt (by omega : j.1 + 1 < i.1 + 1)]; simp
    calc ∑ i : Fin r,
          |((j.1 + 1).choose (i.1 + 1) : ℝ) * (-u) ^ (j.1 - i.1) * (1 : ℝ) ^ (i.1 + 1) * v i|
        ≤ ∑ i : Fin r, ((j.1 + 1).choose (i.1 + 1) : ℝ) * (B * (τ / σ₁) ^ (j.1 + 1)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin r, ((j.1 + 1).choose (i.1 + 1) : ℝ)) * (B * (τ / σ₁) ^ (j.1 + 1)) := by
          rw [Finset.sum_mul]
      _ ≤ C * B * (τ / σ₁) ^ (j.1 + 1) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : ∑ i : Fin r, ((j.1 + 1).choose (i.1 + 1) : ℝ) ≤
              ∑ j' : Fin r, ∑ i : Fin r, ((j'.1 + 1).choose (i.1 + 1) : ℝ) :=
            Finset.single_le_sum
              (f := fun j' : Fin r ↦ ∑ i : Fin r, ((j'.1 + 1).choose (i.1 + 1) : ℝ))
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
              (Finset.mem_univ j)
          linarith
  · -- Verify `v = ∑ j, d j • Γ_r^{(j+1)}(u)` via `L_{u, 1}(L_{-u, 1}(v)) = v`!
    have hid : momentAffineLin r u 1 w = v := by
      have h := congrArg (fun f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) ↦ f v)
        (momentAffineLin_comp r u 1 (-u) 1)
      have h0 : u + 1 * (-u) = 0 := by ring
      have h1 : (1 : ℝ) * 1 = 1 := one_mul 1
      rw [h0, h1, momentAffineLin_zero_one] at h
      exact h
    rw [← hid]
    ext i
    rw [momentAffineLin_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [d, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      bourgainDemeterIteratedDeriv_momentCurve, one_pow, mul_one]
    by_cases hji : j.1 ≤ i.1
    · rw [show i.1 + 1 - (j.1 + 1) = i.1 - j.1 by omega,
        Nat.choose_eq_descFactorial_div_factorial,
        Nat.cast_div (Nat.factorial_dvd_descFactorial _ _)
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : i.1 + 1 < j.1 + 1),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : i.1 + 1 < j.1 + 1)]
      simp

/-- **Exact last-`r` projection tube inclusion**:
For `1 ≤ r < k`, `0 < ν ≤ |t₀| ≤ 1`, `0 < τ ≤ σ₁ ≤ 1`, `0 < σ₂ ≤ 1`,
`σ₁ ^ (r + 1) ≤ τ ^ r`, `σ₂ ^ (k - r + 1) ≤ τ ^ r`, `u ∈ [0, 1]`, `t_J = t₀ + σ₁ * u`:
any frequency `ξ = y + e` where `y ∈ momentFrenetBall k lam τ t_J` and
`∀ m : Fin k, |e m| ≤ σ₂ ^ (m.1 + 1)` projects under
`D_{σ₁}^{-1} ∘ A(t₀)^{-1} ∘ (π_{last, r}(·) - π_{last, r}(Γ_k(t₀)))` into
`momentFrenetBall r (C_{k, r} * (lam + 1) * ν^(-k)) (τ / σ₁) u`! -/
theorem exists_momentLastProj_mem_frenet (k r : ℕ) (hr : 1 ≤ r) (hrk : r < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν t₀ σ₁ σ₂ τ lam u : ℝ},
      0 < ν → ν ≤ |t₀| → |t₀| ≤ 1 → (ht₀ : t₀ ≠ 0) →
      (hτ : 0 < τ) → (hτσ : τ ≤ σ₁) → σ₁ ≤ 1 → 0 < σ₂ → σ₂ ≤ 1 → 0 ≤ lam →
      σ₁ ^ (r + 1) ≤ τ ^ r → σ₂ ^ (k - r + 1) ≤ τ ^ r → u ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {y e : EuclideanSpace ℝ (Fin k)},
        y ∈ momentFrenetBall k lam τ (t₀ + σ₁ * u) →
        (∀ m : Fin k, |e m| ≤ σ₂ ^ (m.1 + 1)) →
        (momentDiagEquiv r (hτ.trans_le hτσ).ne').symm
          ((momentBinomEquiv k r ht₀).symm
            (momentLastProj k r hrk.le (y + e - EuclideanSpace.momentCurve k t₀))) ∈
          momentFrenetBall r (C * (lam + 1) * ν ^ (-(k : ℝ))) (τ / σ₁) u := by
  obtain ⟨C₁, hC₁, hBinom⟩ := exists_momentBinomEquiv_symm_bound k r hrk.le
  obtain ⟨C₂, hC₂, hFrenet⟩ := exists_frenet_coords_of_scaled_error r
  -- Total raw coordinate error bound constant depending only on `k, r`:
  let K₀ : ℝ := (r : ℝ) * ((k : ℝ) * 2 ^ k * (k.factorial : ℝ) + 2 ^ k + 1)
  have hK₀ : 0 < K₀ := by positivity
  let C : ℝ := 1 + C₂ * C₁ * K₀
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {ν t₀ σ₁ σ₂ τ lam u} hν hνt ht1 ht₀ hτ hτσ hσ1 hσ₂ hσ₂1 hlam
      hcap₁ hcap₂ hu {y e} hy he ↦ ?_⟩
  have hσ_pos : 0 < σ₁ := hτ.trans_le hτσ
  have hτ1 : τ ≤ 1 := hτσ.trans hσ1
  have hν1 : ν ≤ 1 := hνt.trans ht1
  have hνk_ge1 : 1 ≤ ν ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hν.le, Real.rpow_natCast]
    exact one_le_inv₀ (pow_pos hν k) |>.mpr (pow_le_one₀ hν.le hν1)
  rcases hy with ⟨c, hc, rfl⟩
  set s := σ₁ * u with hs_def
  have hs_abs : |s| ≤ σ₁ := by
    rw [hs_def, abs_mul, abs_of_pos hσ_pos, abs_of_nonneg hu.1]
    nlinarith [hu.2]
  -- Define the `r`-dim main part `Γ_r(u) + ∑ (c_j / σ₁^(j+1)) • Γ_r^{(j+1)}(u)`.
  let cR : Fin r → ℝ := fun j ↦ c ⟨j.1, by omega⟩ / σ₁ ^ (j.1 + 1)
  let mainVec : EuclideanSpace ℝ (Fin r) :=
    EuclideanSpace.momentCurve r u +
      ∑ j : Fin r, cR j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve r) u
  -- Compute the residual `E := π_{last, r}(y + e - Γ_k(t₀)) - A(t₀)(D_{σ₁}(mainVec))` in `ℝ^r`.
  let projVec : EuclideanSpace ℝ (Fin r) :=
    momentLastProj k r hrk.le
      (EuclideanSpace.momentCurve k (t₀ + s) +
        (∑ j : Fin k, c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) (t₀ + s)) +
        e - EuclideanSpace.momentCurve k t₀)
  let E : EuclideanSpace ℝ (Fin r) :=
    projVec - momentBinomEquiv k r ht₀ (momentDiagEquiv r hσ_pos.ne' mainVec)
  -- Bound `|E i| ≤ ((k : ℝ) * 2^k * k! + 2^k + 1) * (lam + 1) * τ^r` for every `i : Fin r`.
  have hE_bound : ∀ i : Fin r,
      |E i| ≤ ((k : ℝ) * 2 ^ k * (k.factorial : ℝ) + 2 ^ k + 1) * (lam + 1) * τ ^ r := fun i ↦ by
    set m : ℕ := k - r + i.1 + 1 with hm_def
    have hm_le : m ≤ k := by omega
    have hm_ge : k - r + 1 ≤ m := by omega
    -- Compute `A(t₀)(D_{σ₁}(mainVec)) i` explicitly:
    have hmain_i : momentBinomEquiv k r ht₀ (momentDiagEquiv r hσ_pos.ne' mainVec) i =
        (∑ l : Fin r, ((m.choose (l.1 + 1) : ℕ) : ℝ) * t₀ ^ (m - (l.1 + 1)) * s ^ (l.1 + 1)) +
        ∑ j : Fin r, c ⟨j.1, by omega⟩ *
          ((m.descFactorial (j.1 + 1) : ℝ) *
            ∑ l ∈ Finset.range (r - j.1),
              (((m - (j.1 + 1)).choose l : ℕ) : ℝ) * t₀ ^ (m - (j.1 + 1) - l) * s ^ l) := by
      rw [momentBinomEquiv_apply]
      have hdm : ∀ l : Fin r,
          momentDiagEquiv r hσ_pos.ne' mainVec l =
            s ^ (l.1 + 1) + ∑ j : Fin r,
              c ⟨j.1, by omega⟩ * (((l.1 + 1).descFactorial (j.1 + 1) : ℝ) * s ^ (l.1 - j.1)) := by
        intro l
        rw [momentDiagEquiv_apply]
        simp only [mainVec, WithLp.ofLp_add, Pi.add_apply, EuclideanSpace.momentCurve_apply,
          WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          bourgainDemeterIteratedDeriv_momentCurve, mul_add, Finset.mul_sum]
        congr 1
        · rw [hs_def, mul_pow]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjl : j.1 ≤ l.1
          · rw [show l.1 + 1 - (j.1 + 1) = l.1 - j.1 by omega, hs_def, mul_pow,
              show σ₁ ^ (l.1 + 1) = σ₁ ^ (j.1 + 1) * σ₁ ^ (l.1 - j.1) by
                rw [← pow_add]; congr 1; omega]
            dsimp only [cR]
            field_simp [(pow_pos hσ_pos (j.1 + 1)).ne']
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : l.1 + 1 < j.1 + 1)]
            simp
      simp_rw [hdm, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ by
          rw [show k - r + i.1 - l.1 = m - (l.1 + 1) by omega]
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        -- Filter `l` to `j.1 ≤ l.1` and reindex `l' = l.1 - j.1 ∈ Finset.range (r - j.1)`.
        have hflt : ∑ l : Fin r,
            (((m.choose (l.1 + 1) : ℕ) : ℝ) * t₀ ^ (k - r + i.1 - l.1)) *
              (c ⟨j.1, by omega⟩ * (((l.1 + 1).descFactorial (j.1 + 1) : ℝ) * s ^ (l.1 - j.1))) =
            ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ j.1 ≤ l.1),
              (((m.choose (l.1 + 1) : ℕ) : ℝ) * t₀ ^ (k - r + i.1 - l.1)) *
                (c ⟨j.1, by omega⟩ *
                  (((l.1 + 1).descFactorial (j.1 + 1) : ℝ) * s ^ (l.1 - j.1))) := by
          refine (Finset.sum_filter_of_ne fun l _ hne ↦ ?_).symm
          by_contra hlt
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : l.1 + 1 < j.1 + 1)] at hne
          exact hne (by simp)
        rw [hflt]
        refine Finset.sum_bij (fun l _ ↦ l.1 - j.1)
          (fun l hl ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hl).2; omega))
          (fun l₁ hl₁ l₂ hl₂ hEq ↦ by
            have h1 := (Finset.mem_filter.mp hl₁).2
            have h2 := (Finset.mem_filter.mp hl₂).2
            exact Fin.ext (by omega))
          (fun l' hl' ↦ ⟨⟨j.1 + l', by rw [Finset.mem_range] at hl'; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
          (fun l hl ↦ ?_)
        have hjl : j.1 ≤ l.1 := (Finset.mem_filter.mp hl).2
        have hsub : k - r + i.1 - l.1 = m - (j.1 + 1) - (l.1 - j.1) := by omega
        rw [hsub]
        -- Binomial identity: `C(m, l+1) * (l+1)_{j+1} = m_{j+1} * C(m-(j+1), l-j)`.
        have hcomb : m.choose (l.1 + 1) * (l.1 + 1).descFactorial (j.1 + 1) =
            m.descFactorial (j.1 + 1) * (m - (j.1 + 1)).choose (l.1 - j.1) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose,
            Nat.descFactorial_eq_factorial_mul_choose,
            mul_left_comm, Nat.choose_mul (show j.1 + 1 ≤ l.1 + 1 by omega),
            show l.1 + 1 - (j.1 + 1) = l.1 - j.1 by omega, mul_assoc]
        have hcombR : ((m.choose (l.1 + 1) : ℕ) : ℝ) *
              (((l.1 + 1).descFactorial (j.1 + 1) : ℕ) : ℝ) =
            ((m.descFactorial (j.1 + 1) : ℕ) : ℝ) *
              (((m - (j.1 + 1)).choose (l.1 - j.1) : ℕ) : ℝ) := by
          exact_mod_cast hcomb
        calc ((m.choose (l.1 + 1) : ℕ) : ℝ) * t₀ ^ (m - (j.1 + 1) - (l.1 - j.1)) *
              (c ⟨j.1, by omega⟩ *
                ((((l.1 + 1).descFactorial (j.1 + 1) : ℕ) : ℝ) * s ^ (l.1 - j.1)))
            = c ⟨j.1, by omega⟩ *
                (((m.choose (l.1 + 1) : ℕ) : ℝ) *
                  (((l.1 + 1).descFactorial (j.1 + 1) : ℕ) : ℝ)) *
                t₀ ^ (m - (j.1 + 1) - (l.1 - j.1)) * s ^ (l.1 - j.1) := by ring
          _ = c ⟨j.1, by omega⟩ *
                (((m.descFactorial (j.1 + 1) : ℕ) : ℝ) *
                  (((m - (j.1 + 1)).choose (l.1 - j.1) : ℕ) : ℝ)) *
                t₀ ^ (m - (j.1 + 1) - (l.1 - j.1)) * s ^ (l.1 - j.1) := by rw [hcombR]
          _ = c ⟨j.1, by omega⟩ *
                (((m.descFactorial (j.1 + 1) : ℕ) : ℝ) *
                  ((((m - (j.1 + 1)).choose (l.1 - j.1) : ℕ) : ℝ) *
                    t₀ ^ (m - (j.1 + 1) - (l.1 - j.1)) * s ^ (l.1 - j.1))) := by ring
    -- Compute `projVec i` explicitly:
    have hproj_i : projVec i =
        ((t₀ + s) ^ m - t₀ ^ m) +
        (∑ j : Fin k, c j * ((m.descFactorial (j.1 + 1) : ℝ) * (t₀ + s) ^ (m - (j.1 + 1)))) +
        e ⟨k - r + i.1, by omega⟩ := by
      simp only [projVec, momentLastProj_apply, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_add,
        Pi.add_apply, EuclideanSpace.momentCurve_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, bourgainDemeterIteratedDeriv_momentCurve,
        hm_def]
      ring
    -- Split `E i = remCurve + remLow + remHigh + e_m`:
    have hremCurve : |((t₀ + s) ^ m - t₀ ^ m) -
        ∑ l : Fin r, ((m.choose (l.1 + 1) : ℕ) : ℝ) * t₀ ^ (m - (l.1 + 1)) * s ^ (l.1 + 1)| ≤
        (2 : ℝ) ^ m * σ₁ ^ (r + 1) := by
      rw [add_comm t₀ s, add_pow]
      have hsum_split : (∑ l ∈ Finset.range (m + 1), s ^ l * t₀ ^ (m - l) * (m.choose l : ℝ)) -
          t₀ ^ m -
          ∑ l : Fin r, ((m.choose (l.1 + 1) : ℕ) : ℝ) * t₀ ^ (m - (l.1 + 1)) * s ^ (l.1 + 1) =
          ∑ l ∈ (Finset.range (m + 1)).filter (fun l ↦ r + 1 ≤ l),
            s ^ l * t₀ ^ (m - l) * (m.choose l : ℝ) := by
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
          (fun l ↦ r + 1 ≤ l) (fun l ↦ s ^ l * t₀ ^ (m - l) * (m.choose l : ℝ))).symm
        rw [hpart]
        have hlow : ∑ l ∈ (Finset.range (m + 1)).filter (fun l ↦ ¬ r + 1 ≤ l),
            s ^ l * t₀ ^ (m - l) * (m.choose l : ℝ) =
            t₀ ^ m + ∑ l : Fin r,
              ((m.choose (l.1 + 1) : ℕ) : ℝ) * t₀ ^ (m - (l.1 + 1)) * s ^ (l.1 + 1) := by
          have hflt_eq : (Finset.range (m + 1)).filter (fun l ↦ ¬ r + 1 ≤ l) =
              insert 0 ((Finset.univ.filter (fun l : Fin r ↦ l.1 + 1 ≤ m)).image
                (fun l : Fin r ↦ l.1 + 1)) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_range, not_le, Finset.mem_insert,
              Finset.mem_image, Finset.mem_univ, true_and]
            rcases l with _ | l'
            · simp
            · constructor
              · intro ⟨h1, h2⟩
                right
                exact ⟨⟨l', by omega⟩, by dsimp; omega, rfl⟩
              · rintro (h0 | ⟨j, hj, hEq⟩)
                · omega
                · have := j.2; omega
          rw [hflt_eq, Finset.sum_insert (by simp),
            Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by omega))]
          simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
          congr 1
          refine (Finset.sum_filter_of_ne fun l _ hne ↦ ?_).trans
            (Finset.sum_congr rfl fun l _ ↦ by ring)
          · by_contra hlt
            rw [Nat.choose_eq_zero_of_lt (by omega : m < l.1 + 1)] at hne
            exact hne (by simp)
        rw [hlow]
        ring
      rw [hsum_split]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l ∈ (Finset.range (m + 1)).filter (fun l ↦ r + 1 ≤ l),
            |s ^ l * t₀ ^ (m - l) * (m.choose l : ℝ)|
          ≤ ∑ l ∈ (Finset.range (m + 1)).filter (fun l ↦ r + 1 ≤ l),
              σ₁ ^ (r + 1) * (m.choose l : ℝ) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hrl : r + 1 ≤ l := (Finset.mem_filter.mp hl).2
            rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
            have hsl : |s| ^ l ≤ σ₁ ^ (r + 1) :=
              (pow_le_pow_left₀ (abs_nonneg _) hs_abs l).trans
                (pow_le_pow_of_le_one hσ_pos.le hσ1 hrl)
            have ht0l : |t₀| ^ (m - l) ≤ 1 := pow_le_one₀ (abs_nonneg _) ht1
            calc |s| ^ l * |t₀| ^ (m - l) * (m.choose l : ℝ)
                ≤ σ₁ ^ (r + 1) * 1 * (m.choose l : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul hsl ht0l (pow_nonneg (abs_nonneg _) _) (pow_nonneg hσ_pos.le _))
                    (Nat.cast_nonneg _)
              _ = σ₁ ^ (r + 1) * (m.choose l : ℝ) := by ring
        _ ≤ ∑ l ∈ Finset.range (m + 1), σ₁ ^ (r + 1) * (m.choose l : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by positivity)
        _ = (2 : ℝ) ^ m * σ₁ ^ (r + 1) := by
            rw [← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose,
              Nat.cast_pow, Nat.cast_ofNat]
            ring
    -- Split the `j : Fin k` Frenet sum into `j.1 < r` and `r ≤ j.1`:
    have hsplit_j : ∑ j : Fin k,
        c j * ((m.descFactorial (j.1 + 1) : ℝ) * (t₀ + s) ^ (m - (j.1 + 1))) =
        (∑ j : Fin r, c ⟨j.1, by omega⟩ *
          ((m.descFactorial (j.1 + 1) : ℝ) * (t₀ + s) ^ (m - (j.1 + 1)))) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1),
          c j * ((m.descFactorial (j.1 + 1) : ℝ) * (t₀ + s) ^ (m - (j.1 + 1))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ j.1 < r)]
      congr 1
      · refine (Finset.sum_bij (fun (j : Fin r) _ ↦ (⟨j.1, by omega⟩ : Fin k))
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      · refine Finset.sum_congr (by ext j; simp [not_lt]) fun _ _ ↦ rfl
    -- Bound the low-`j` remainder (`j : Fin r`):
    have hremLow : |∑ j : Fin r, c ⟨j.1, by omega⟩ *
        ((m.descFactorial (j.1 + 1) : ℝ) *
          ((t₀ + s) ^ (m - (j.1 + 1)) -
            ∑ l ∈ Finset.range (r - j.1),
              (((m - (j.1 + 1)).choose l : ℕ) : ℝ) * t₀ ^ (m - (j.1 + 1) - l) * s ^ l))| ≤
        (r : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * σ₁ ^ (r + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : Fin r,
          |c ⟨j.1, by omega⟩ * ((m.descFactorial (j.1 + 1) : ℝ) *
            ((t₀ + s) ^ (m - (j.1 + 1)) -
              ∑ l ∈ Finset.range (r - j.1),
                (((m - (j.1 + 1)).choose l : ℕ) : ℝ) * t₀ ^ (m - (j.1 + 1) - l) * s ^ l))| ≤
          lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * σ₁ ^ (r + 1) := fun j ↦ by
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have hcj : |c ⟨j.1, by omega⟩| ≤ lam * σ₁ ^ (j.1 + 1) :=
          (hc ⟨j.1, by omega⟩).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hτσ _) hlam)
        have hdesc_le : (m.descFactorial (j.1 + 1) : ℝ) ≤ (k.factorial : ℝ) := by
          exact_mod_cast (by
            by_cases hjm : j.1 + 1 ≤ m
            · exact (Nat.le_of_dvd (Nat.factorial_pos m)
                ⟨(m - (j.1 + 1)).factorial,
                  by linarith [Nat.factorial_mul_descFactorial hjm]⟩).trans
                (Nat.factorial_le hm_le)
            · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; exact Nat.zero_le _ :
            m.descFactorial (j.1 + 1) ≤ k.factorial)
        -- Bound the truncated binomial remainder `|(t₀ + s)^d - ∑_{l < r - j} ...|`.
        set d := m - (j.1 + 1) with hd_def
        have htail : |(t₀ + s) ^ d - ∑ l ∈ Finset.range (r - j.1),
            ((d.choose l : ℕ) : ℝ) * t₀ ^ (d - l) * s ^ l| ≤
            (2 : ℝ) ^ m * σ₁ ^ (r - j.1) := by
          rw [add_comm t₀ s, add_pow]
          have hsub_eq : (∑ l ∈ Finset.range (d + 1), s ^ l * t₀ ^ (d - l) * (d.choose l : ℝ)) -
              ∑ l ∈ Finset.range (r - j.1), ((d.choose l : ℕ) : ℝ) * t₀ ^ (d - l) * s ^ l =
              ∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ r - j.1 ≤ l),
                s ^ l * t₀ ^ (d - l) * (d.choose l : ℝ) := by
            have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1))
              (fun l ↦ r - j.1 ≤ l) (fun l ↦ s ^ l * t₀ ^ (d - l) * (d.choose l : ℝ))).symm
            rw [hpart]
            have hlow : ∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ ¬ r - j.1 ≤ l),
                s ^ l * t₀ ^ (d - l) * (d.choose l : ℝ) =
                ∑ l ∈ Finset.range (r - j.1), ((d.choose l : ℕ) : ℝ) * t₀ ^ (d - l) * s ^ l := by
              have hflt : ∑ l ∈ Finset.range (r - j.1),
                  ((d.choose l : ℕ) : ℝ) * t₀ ^ (d - l) * s ^ l =
                  ∑ l ∈ (Finset.range (r - j.1)).filter (fun l ↦ l < d + 1),
                    ((d.choose l : ℕ) : ℝ) * t₀ ^ (d - l) * s ^ l := by
                refine (Finset.sum_filter_of_ne fun l _ hne ↦ ?_).symm
                by_contra hlt
                rw [Nat.choose_eq_zero_of_lt (by omega : d < l)] at hne
                exact hne (by simp)
              rw [hflt]
              refine Finset.sum_congr (by
                ext l; simp only [Finset.mem_filter, Finset.mem_range, not_le]; omega)
                fun l _ ↦ by ring
            rw [hlow]; ring
          rw [hsub_eq]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ r - j.1 ≤ l),
                |s ^ l * t₀ ^ (d - l) * (d.choose l : ℝ)|
              ≤ ∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ r - j.1 ≤ l),
                  σ₁ ^ (r - j.1) * (d.choose l : ℝ) := by
                refine Finset.sum_le_sum fun l hl ↦ ?_
                have hrl : r - j.1 ≤ l := (Finset.mem_filter.mp hl).2
                rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
                have hsl : |s| ^ l ≤ σ₁ ^ (r - j.1) :=
                  (pow_le_pow_left₀ (abs_nonneg _) hs_abs l).trans
                    (pow_le_pow_of_le_one hσ_pos.le hσ1 hrl)
                have ht0l : |t₀| ^ (d - l) ≤ 1 := pow_le_one₀ (abs_nonneg _) ht1
                calc |s| ^ l * |t₀| ^ (d - l) * (d.choose l : ℝ)
                    ≤ σ₁ ^ (r - j.1) * 1 * (d.choose l : ℝ) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul hsl ht0l (pow_nonneg (abs_nonneg _) _) (pow_nonneg hσ_pos.le _))
                        (Nat.cast_nonneg _)
                  _ = σ₁ ^ (r - j.1) * (d.choose l : ℝ) := by ring
            _ ≤ ∑ l ∈ Finset.range (d + 1), σ₁ ^ (r - j.1) * (d.choose l : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ by positivity)
            _ = (2 : ℝ) ^ d * σ₁ ^ (r - j.1) := by
                rw [← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose,
                  Nat.cast_pow, Nat.cast_ofNat]; ring
            _ ≤ (2 : ℝ) ^ m * σ₁ ^ (r - j.1) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                  (by positivity)
        calc |c ⟨j.1, by omega⟩| * ((m.descFactorial (j.1 + 1) : ℝ) *
              |(t₀ + s) ^ d - ∑ l ∈ Finset.range (r - j.1),
                ((d.choose l : ℕ) : ℝ) * t₀ ^ (d - l) * s ^ l|)
            ≤ (lam * σ₁ ^ (j.1 + 1)) * ((k.factorial : ℝ) * ((2 : ℝ) ^ m * σ₁ ^ (r - j.1))) :=
              mul_le_mul hcj
                (mul_le_mul hdesc_le htail (abs_nonneg _) (Nat.cast_nonneg _))
                (by positivity) (by positivity)
          _ = lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * (σ₁ ^ (j.1 + 1) * σ₁ ^ (r - j.1)) := by ring
          _ = lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * σ₁ ^ (r + 1) := by
              rw [← pow_add, show j.1 + 1 + (r - j.1) = r + 1 by omega]
      calc ∑ j : Fin r, _ ≤ ∑ _j : Fin r, (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * σ₁ ^ (r + 1)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (r : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * σ₁ ^ (r + 1)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    -- Bound the high-`j` terms (`r ≤ j.1`, so `|c j| ≤ lam * τ^(r+1) ≤ lam * τ^r`):
    have hremHigh : |∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1),
        c j * ((m.descFactorial (j.1 + 1) : ℝ) * (t₀ + s) ^ (m - (j.1 + 1)))| ≤
        ((k - r : ℕ) : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * τ ^ r) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hts : |t₀ + s| ≤ 2 := (abs_add_le _ _).trans (by linarith [ht1, hs_abs, hσ1])
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1),
          |c j * ((m.descFactorial (j.1 + 1) : ℝ) * (t₀ + s) ^ (m - (j.1 + 1)))| ≤
          lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * τ ^ r := fun j hj ↦ by
        have hrj : r ≤ j.1 := (Finset.mem_filter.mp hj).2
        rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow]
        have hcj : |c j| ≤ lam * τ ^ r :=
          (hc j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ.le hτ1 (by omega)) hlam)
        have hdesc_le : (m.descFactorial (j.1 + 1) : ℝ) ≤ (k.factorial : ℝ) := by
          exact_mod_cast (by
            by_cases hjm : j.1 + 1 ≤ m
            · exact (Nat.le_of_dvd (Nat.factorial_pos m)
                ⟨(m - (j.1 + 1)).factorial,
                  by linarith [Nat.factorial_mul_descFactorial hjm]⟩).trans
                (Nat.factorial_le hm_le)
            · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; exact Nat.zero_le _ :
            m.descFactorial (j.1 + 1) ≤ k.factorial)
        have hpow_le : |t₀ + s| ^ (m - (j.1 + 1)) ≤ (2 : ℝ) ^ m :=
          (pow_le_pow_left₀ (abs_nonneg _) hts _).trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
        calc |c j| * ((m.descFactorial (j.1 + 1) : ℝ) * |t₀ + s| ^ (m - (j.1 + 1)))
            ≤ (lam * τ ^ r) * ((k.factorial : ℝ) * (2 : ℝ) ^ m) :=
              mul_le_mul hcj (mul_le_mul hdesc_le hpow_le (pow_nonneg (abs_nonneg _) _)
                (Nat.cast_nonneg _)) (by positivity) (by positivity)
          _ = lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * τ ^ r := by ring
      have hcard : (Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1)).card ≤ k - r := by
        have hsub : (Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1)).image Fin.val ⊆
            Finset.Ico r k := by
          intro n hn
          rw [Finset.mem_image] at hn
          rcases hn with ⟨j, hj, rfl⟩
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
        calc (Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1)).card
            = ((Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Ico r k).card := Finset.card_le_card hsub
          _ = k - r := Nat.card_Ico r k
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1), _
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1),
              (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * τ ^ r) := Finset.sum_le_sum hterm
        _ = ((Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1)).card : ℝ) *
              (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * τ ^ r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k - r : ℕ) : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * τ ^ r) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    -- Bound `|e_m| ≤ σ₂ ^ m ≤ σ₂ ^ (k - r + 1) ≤ τ ^ r`:
    have he_m : |e ⟨k - r + i.1, by omega⟩| ≤ τ ^ r :=
      (he ⟨k - r + i.1, by omega⟩).trans
        ((pow_le_pow_of_le_one hσ₂.le hσ₂1 hm_ge).trans hcap₂)
    -- Assemble all four pieces of `E i`:
    have hE_eq : E i =
        (((t₀ + s) ^ m - t₀ ^ m) -
          ∑ l : Fin r, ((m.choose (l.1 + 1) : ℕ) : ℝ) * t₀ ^ (m - (l.1 + 1)) * s ^ (l.1 + 1)) +
        (∑ j : Fin r, c ⟨j.1, by omega⟩ *
          ((m.descFactorial (j.1 + 1) : ℝ) *
            ((t₀ + s) ^ (m - (j.1 + 1)) -
              ∑ l ∈ Finset.range (r - j.1),
                (((m - (j.1 + 1)).choose l : ℕ) : ℝ) * t₀ ^ (m - (j.1 + 1) - l) * s ^ l))) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1),
          c j * ((m.descFactorial (j.1 + 1) : ℝ) * (t₀ + s) ^ (m - (j.1 + 1)))) +
        e ⟨k - r + i.1, by omega⟩ := by
      change projVec i -
        momentBinomEquiv k r ht₀ (momentDiagEquiv r hσ_pos.ne' mainVec) i = _
      rw [hproj_i, hmain_i, hsplit_j]
      have hsub_sum : (∑ j : Fin r, c ⟨j.1, by omega⟩ *
          ((m.descFactorial (j.1 + 1) : ℝ) * (t₀ + s) ^ (m - (j.1 + 1)))) -
          (∑ j : Fin r, c ⟨j.1, by omega⟩ *
            ((m.descFactorial (j.1 + 1) : ℝ) *
              ∑ l ∈ Finset.range (r - j.1),
                (((m - (j.1 + 1)).choose l : ℕ) : ℝ) * t₀ ^ (m - (j.1 + 1) - l) * s ^ l)) =
          ∑ j : Fin r, c ⟨j.1, by omega⟩ *
            ((m.descFactorial (j.1 + 1) : ℝ) *
              ((t₀ + s) ^ (m - (j.1 + 1)) -
                ∑ l ∈ Finset.range (r - j.1),
                  (((m - (j.1 + 1)).choose l : ℕ) : ℝ) * t₀ ^ (m - (j.1 + 1) - l) * s ^ l)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hm_le
    have hkr_cast : (r : ℝ) + ((k - r : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hrk.le
    have habs : |E i| ≤
        (2 : ℝ) ^ m * σ₁ ^ (r + 1) +
        (r : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * σ₁ ^ (r + 1)) +
        ((k - r : ℕ) : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * τ ^ r) +
        τ ^ r := by
      rw [hE_eq]
      exact (abs_add_le _ _).trans <| add_le_add
        ((abs_add_le _ _).trans <| add_le_add
          ((abs_add_le _ _).trans <| add_le_add hremCurve hremLow) hremHigh) he_m
    have hτr_nn : 0 ≤ τ ^ r := pow_nonneg hτ.le r
    have h1 : (2 : ℝ) ^ m * σ₁ ^ (r + 1) ≤ (2 : ℝ) ^ k * τ ^ r :=
      mul_le_mul h2m hcap₁ (pow_nonneg hσ_pos.le _) (by positivity)
    have h2 : (r : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * σ₁ ^ (r + 1)) ≤
        (r : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ k * τ ^ r) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left h2m (by positivity)) hcap₁
          (pow_nonneg hσ_pos.le _) (by positivity)) (Nat.cast_nonneg r)
    have h3 : ((k - r : ℕ) : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ m * τ ^ r) ≤
        ((k - r : ℕ) : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ k * τ ^ r) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m (by positivity)) hτr_nn)
        (Nat.cast_nonneg _)
    calc |E i|
        ≤ (2 : ℝ) ^ k * τ ^ r +
          (r : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ k * τ ^ r) +
          ((k - r : ℕ) : ℝ) * (lam * (k.factorial : ℝ) * (2 : ℝ) ^ k * τ ^ r) + τ ^ r :=
          habs.trans (add_le_add (add_le_add (add_le_add h1 h2) h3) le_rfl)
      _ = ((k : ℝ) * 2 ^ k * (k.factorial : ℝ) * lam + 2 ^ k + 1) * τ ^ r := by
          rw [← hkr_cast]; ring
      _ ≤ ((k : ℝ) * 2 ^ k * (k.factorial : ℝ) + 2 ^ k + 1) * (lam + 1) * τ ^ r := by
          refine mul_le_mul_of_nonneg_right ?_ hτr_nn
          have hA : 0 ≤ (k : ℝ) * 2 ^ k * (k.factorial : ℝ) := by positivity
          have hB : 0 ≤ (2 : ℝ) ^ k := by positivity
          nlinarith
  -- Apply `D_{σ₁}^{-1} A(t₀)^{-1}` to `projVec = A(t₀)(D_{σ₁}(mainVec)) + E`:
  let errVec : EuclideanSpace ℝ (Fin r) :=
    (momentDiagEquiv r hσ_pos.ne').symm ((momentBinomEquiv k r ht₀).symm E)
  have hdecomp :
      (momentDiagEquiv r hσ_pos.ne').symm ((momentBinomEquiv k r ht₀).symm projVec) =
        mainVec + errVec := by
    have hpe : projVec =
        momentBinomEquiv k r ht₀ (momentDiagEquiv r hσ_pos.ne' mainVec) + E := by
      simp [E]
    rw [hpe, map_add, map_add, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have herr_coord : ∀ i : Fin r,
      |errVec i| ≤ (C₁ * K₀ * (lam + 1) * ν ^ (-(k : ℝ))) * (τ ^ r / σ₁ ^ (i.1 + 1)) := fun i ↦ by
    simp only [errVec, momentDiagEquiv_symm_apply, abs_mul, abs_inv, abs_pow, abs_of_pos hσ_pos]
    have h1 := hBinom hν hνt ht1 ht₀ E i
    have hsumE : ∑ l : Fin r, |E l| ≤ K₀ * (lam + 1) * τ ^ r := by
      calc ∑ l : Fin r, |E l|
          ≤ ∑ _l : Fin r, ((k : ℝ) * 2 ^ k * (k.factorial : ℝ) + 2 ^ k + 1) * (lam + 1) * τ ^ r :=
            Finset.sum_le_sum fun l _ ↦ hE_bound l
        _ = K₀ * (lam + 1) * τ ^ r := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp only [K₀]; ring
    calc (σ₁ ^ (i.1 + 1))⁻¹ * |(momentBinomEquiv k r ht₀).symm E i|
        ≤ (σ₁ ^ (i.1 + 1))⁻¹ * (C₁ * ν ^ (-(k : ℝ)) * ∑ l : Fin r, |E l|) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hσ_pos.le _))
      _ ≤ (σ₁ ^ (i.1 + 1))⁻¹ * (C₁ * ν ^ (-(k : ℝ)) * (K₀ * (lam + 1) * τ ^ r)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsumE (by positivity))
            (inv_nonneg.mpr (pow_nonneg hσ_pos.le _))
      _ = (C₁ * K₀ * (lam + 1) * ν ^ (-(k : ℝ))) * (τ ^ r / σ₁ ^ (i.1 + 1)) := by ring
  obtain ⟨d, hd, hdv⟩ := hFrenet hu hτ hτσ hσ1 (by positivity) errVec herr_coord
  rw [hdecomp, hdv]
  refine ⟨fun j ↦ cR j + d j, fun j ↦ ?_, ?_⟩
  · have hcR : |cR j| ≤ lam * (τ / σ₁) ^ (j.1 + 1) := by
      simp only [cR, abs_div, abs_pow, abs_of_pos hσ_pos, div_pow]
      exact (div_le_div_of_nonneg_right (hc ⟨j.1, by omega⟩) (pow_nonneg hσ_pos.le _)).trans_eq
        (by ring)
    have h1 : lam ≤ (lam + 1) * ν ^ (-(k : ℝ)) := by nlinarith [hνk_ge1, hlam]
    calc |cR j + d j| ≤ |cR j| + |d j| := abs_add_le _ _
      _ ≤ lam * (τ / σ₁) ^ (j.1 + 1) +
            C₂ * (C₁ * K₀ * (lam + 1) * ν ^ (-(k : ℝ))) * (τ / σ₁) ^ (j.1 + 1) :=
          add_le_add hcR (hd j)
      _ ≤ (1 * (lam + 1) * ν ^ (-(k : ℝ))) * (τ / σ₁) ^ (j.1 + 1) +
            (C₂ * C₁ * K₀ * (lam + 1) * ν ^ (-(k : ℝ))) * (τ / σ₁) ^ (j.1 + 1) := by
          refine add_le_add ?_ (le_of_eq (by ring))
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = C * (lam + 1) * ν ^ (-(k : ℝ)) * (τ / σ₁) ^ (j.1 + 1) := by dsimp only [C]; ring
  · simp only [mainVec, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [add_smul]

end LastRProjection

/-! ### Section 5: `L²` Plancherel Decoupling for All `k ≥ 1` and All `lam ≥ 0` -/

section L2PlancherelDecoupling

/-- Coordinate `0` of any point in `momentTube k lam δ (momentInterval k δ m)` lies in
`[(m + 1/2 - lam) * h, (m + 1/2 + lam) * h]` where `h = δ^(1/k)`. -/
lemma momentTube_coord_zero_mem {k : ℕ} (hk : 1 ≤ k) {lam δ : ℝ} (hδ : 0 < δ)
    (m : Fin (Nat.floor (δ ^ (-(1 / (k : ℝ)))))) {ξ : EuclideanSpace ℝ (Fin k)}
    (hξ : ξ ∈ momentTube k lam δ (momentInterval k δ m)) :
    |ξ ⟨0, hk⟩ - ((m : ℝ) + 1 / 2) * δ ^ (1 / (k : ℝ))| ≤ lam * δ ^ (1 / (k : ℝ)) := by
  have hh_pos : 0 < δ ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hδ _
  have hmid : (sInf (momentInterval k δ m) + sSup (momentInterval k δ m)) / 2 =
      ((m : ℝ) + 1 / 2) * δ ^ (1 / (k : ℝ)) := by
    rw [momentInterval_def, csInf_Icc (by nlinarith), csSup_Icc (by nlinarith)]
    ring
  rw [mem_momentTube_iff, hmid] at hξ
  rcases hξ with ⟨c, hc, rfl⟩
  have hcoord : (EuclideanSpace.momentCurve k (((m : ℝ) + 1 / 2) * δ ^ (1 / (k : ℝ))) +
      ∑ j : Fin k, c j •
        iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k)
          (((m : ℝ) + 1 / 2) * δ ^ (1 / (k : ℝ)))) ⟨0, hk⟩ =
      ((m : ℝ) + 1 / 2) * δ ^ (1 / (k : ℝ)) + c ⟨0, hk⟩ := by
    rw [WithLp.ofLp_add, Pi.add_apply, EuclideanSpace.momentCurve_apply, pow_one,
      WithLp.ofLp_sum, Finset.sum_apply]
    congr 1
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · simp [bourgainDemeterIteratedDeriv_momentCurve]
    · intro j _ hj0
      have hjpos : 1 < j.1 + 1 := by
        have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        omega
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        bourgainDemeterIteratedDeriv_momentCurve,
        Nat.descFactorial_eq_zero_iff_lt.mpr hjpos, Nat.cast_zero, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcoord, add_sub_cancel_left]
  simpa using hc ⟨0, hk⟩

/-- Two `lam`-dilated Frenet tubes at scale `δ` whose indices differ by at least `2 * ⌈lam⌉ + 2`
are disjoint. -/
lemma disjoint_momentTube_of_sep {k : ℕ} (hk : 1 ≤ k) {lam δ : ℝ} (hδ : 0 < δ)
    {m₁ m₂ : Fin (Nat.floor (δ ^ (-(1 / (k : ℝ)))))}
    (hsep : 2 * Nat.ceil lam + 2 ≤ m₁.1 - m₂.1 ∨ 2 * Nat.ceil lam + 2 ≤ m₂.1 - m₁.1) :
    Disjoint (momentTube k lam δ (momentInterval k δ m₁))
      (momentTube k lam δ (momentInterval k δ m₂)) := by
  rw [Set.disjoint_left]
  intro ξ h1 h2
  have hh_pos : 0 < δ ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hδ _
  have hb1 := momentTube_coord_zero_mem hk hδ m₁ h1
  have hb2 := momentTube_coord_zero_mem hk hδ m₂ h2
  have hceil : lam ≤ (Nat.ceil lam : ℝ) := Nat.le_ceil lam
  have htri : |(((m₁ : ℝ) + 1 / 2) - ((m₂ : ℝ) + 1 / 2)) * δ ^ (1 / (k : ℝ))| ≤
      2 * lam * δ ^ (1 / (k : ℝ)) := by
    have heq : (((m₁ : ℝ) + 1 / 2) - ((m₂ : ℝ) + 1 / 2)) * δ ^ (1 / (k : ℝ)) =
        (ξ ⟨0, hk⟩ - ((m₂ : ℝ) + 1 / 2) * δ ^ (1 / (k : ℝ))) -
        (ξ ⟨0, hk⟩ - ((m₁ : ℝ) + 1 / 2) * δ ^ (1 / (k : ℝ))) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_of_pos hh_pos] at htri
  have hdiff : |(m₁ : ℝ) - (m₂ : ℝ)| ≤ 2 * lam := by
    have : |(m₁ : ℝ) + 1 / 2 - ((m₂ : ℝ) + 1 / 2)| = |(m₁ : ℝ) - (m₂ : ℝ)| := by ring_nf
    rw [this] at htri
    exact le_of_mul_le_mul_right htri hh_pos
  rcases hsep with h12 | h21
  · have hge : (2 * Nat.ceil lam + 2 : ℝ) ≤ (m₁ : ℝ) - (m₂ : ℝ) := by
      have hm : m₂.1 ≤ m₁.1 := by omega
      have hcast : ((m₁.1 - m₂.1 : ℕ) : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := Nat.cast_sub hm
      rw [← hcast]
      exact_mod_cast h12
    linarith [le_abs_self ((m₁ : ℝ) - (m₂ : ℝ))]
  · have hge : (2 * Nat.ceil lam + 2 : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) := by
      have hm : m₁.1 ≤ m₂.1 := by omega
      have hcast : ((m₂.1 - m₁.1 : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := Nat.cast_sub hm
      rw [← hcast]
      exact_mod_cast h21
    linarith [neg_le_abs ((m₁ : ℝ) - (m₂ : ℝ))]

/-- **Exact `L²` Plancherel decoupling for dilated Frenet tubes**: for every `k ≥ 1`, every
`lam ≥ 0`, and every admissible scale `δ`,
`‖∑_I f_I‖_{L²} ≤ √(2 ⌈lam⌉ + 2) * (∑_I ‖f_I‖_{L²}^2)^{1/2}`. -/
theorem momentTube_decoupling_l2 {k : ℕ} (hk : 1 ≤ k) {lam δ : ℝ}
    (hδ : 0 < δ) (fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hsupp : ∀ I ∈ momentIntervalPartition k δ,
      tsupport (𝓕 (fTube I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k lam δ I) :
    eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) 2 volume ≤
      ENNReal.ofReal (Real.sqrt ((2 * Nat.ceil lam + 2 : ℕ) : ℝ)) *
        (∑ I ∈ momentIntervalPartition k δ, eLpNorm (fTube I) 2 volume ^ 2) ^ (1 / 2 : ℝ) := by
  let M : ℕ := 2 * Nat.ceil lam + 2
  have hM_pos : 0 < M := by positivity
  let K : ℕ := Nat.floor (δ ^ (-(1 / (k : ℝ))))
  -- Reindex `momentIntervalPartition k δ` by `m : Fin K` (injective since `δ^(1/k) > 0`).
  have hh_pos : 0 < δ ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hδ _
  have hinj : Function.Injective (momentInterval k δ) := fun m₁ m₂ hEq ↦ by
    have hinf := congrArg sInf hEq
    rw [momentInterval_def, momentInterval_def, csInf_Icc (by nlinarith),
      csInf_Icc (by nlinarith)] at hinf
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hh_pos.ne' hinf))
  have hpart_eq : momentIntervalPartition k δ = Finset.univ.image (momentInterval k δ) := by
    ext I
    simp [mem_momentIntervalPartition_iff]
  -- Work with `∫ ‖·‖^2` directly via `SchwartzMap.integral_norm_sq_fourier`.
  have hsq_eq : ∀ g : 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      (eLpNorm g 2 volume) ^ 2 = ENNReal.ofReal (∫ ξ, ‖𝓕 g ξ‖ ^ 2) := fun g ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      g.continuous.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    have hplanch : ∫ x, ‖g x‖ ^ 2 = ∫ ξ, ‖𝓕 g ξ‖ ^ 2 :=
      (SchwartzMap.integral_norm_sq_fourier g).symm
    rw [← hplanch]
    have hint : Integrable (fun x ↦ ‖g x‖ ^ 2) volume := ((g.memLp 2 volume).norm).integrable_sq
    calc ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume
        = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            Real.rpow_two]
      _ = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  -- Pointwise Plancherel overlap bound using residue classes mod `M`:
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin k),
      ‖𝓕 (∑ I ∈ momentIntervalPartition k δ, fTube I) ξ‖ ^ 2 ≤
        (M : ℝ) * ∑ I ∈ momentIntervalPartition k δ, ‖𝓕 (fTube I) ξ‖ ^ 2 := fun ξ ↦ by
    have hsum_F : 𝓕 (∑ I ∈ momentIntervalPartition k δ, fTube I) ξ =
        ∑ m : Fin K, 𝓕 (fTube (momentInterval k δ m)) ξ := by
      change (SchwartzMap.fourierTransformCLM ℂ
        (∑ I ∈ momentIntervalPartition k δ, fTube I)) ξ = _
      rw [map_sum, sum_apply, hpart_eq, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      rfl
    have hsum_norm : ∑ I ∈ momentIntervalPartition k δ, ‖𝓕 (fTube I) ξ‖ ^ 2 =
        ∑ m : Fin K, ‖𝓕 (fTube (momentInterval k δ m)) ξ‖ ^ 2 := by
      rw [hpart_eq, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    rw [hsum_F, hsum_norm]
    -- Group `m : Fin K` by `m.1 % M : Fin M`.
    have hgroup : ∑ m : Fin K, 𝓕 (fTube (momentInterval k δ m)) ξ =
        ∑ r : Fin M, ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 % M = r.1),
          𝓕 (fTube (momentInterval k δ m)) ξ := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun m : Fin K ↦ (⟨m.1 % M, Nat.mod_lt _ hM_pos⟩ : Fin M))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr (by ext m; simp [Fin.ext_iff]) fun _ _ ↦ rfl
    have hgroup_sq : ∑ m : Fin K, ‖𝓕 (fTube (momentInterval k δ m)) ξ‖ ^ 2 =
        ∑ r : Fin M, ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 % M = r.1),
          ‖𝓕 (fTube (momentInterval k δ m)) ξ‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun m : Fin K ↦ (⟨m.1 % M, Nat.mod_lt _ hM_pos⟩ : Fin M))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr (by ext m; simp [Fin.ext_iff]) fun _ _ ↦ rfl
    rw [hgroup, hgroup_sq]
    -- Apply Cauchy-Schwarz over `r : Fin M`.
    have hcs : ‖∑ r : Fin M, ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 % M = r.1),
        𝓕 (fTube (momentInterval k δ m)) ξ‖ ^ 2 ≤
        (M : ℝ) * ∑ r : Fin M,
          ‖∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 % M = r.1),
            𝓕 (fTube (momentInterval k δ m)) ξ‖ ^ 2 := by
      have h1 := norm_sum_le (Finset.univ : Finset (Fin M))
        (fun r ↦ ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 % M = r.1),
          𝓕 (fTube (momentInterval k δ m)) ξ)
      have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M)))
        (f := fun r ↦ ‖∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 % M = r.1),
          𝓕 (fTube (momentInterval k δ m)) ξ‖)
      rw [Finset.card_fin] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    refine hcs.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (Nat.cast_nonneg M))
    -- Inside residue class `r`, at most ONE term is nonzero at `ξ`!
    by_cases hex : ∃ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 % M = r.1),
        𝓕 (fTube (momentInterval k δ m)) ξ ≠ 0
    · rcases hex with ⟨m₀, hm₀, hne₀⟩
      have huniq : ∀ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 % M = r.1), m ≠ m₀ →
          𝓕 (fTube (momentInterval k δ m)) ξ = 0 := fun m hm hne ↦ by
        by_contra hne_m
        have hmem₀ : ξ ∈ momentTube k lam δ (momentInterval k δ m₀) :=
          hsupp _ (mem_momentIntervalPartition_iff.mpr ⟨m₀, rfl⟩)
            (subset_tsupport _ (by rwa [← SchwartzMap.fourier_coe]))
        have hmem : ξ ∈ momentTube k lam δ (momentInterval k δ m) :=
          hsupp _ (mem_momentIntervalPartition_iff.mpr ⟨m, rfl⟩)
            (subset_tsupport _ (by rwa [← SchwartzMap.fourier_coe]))
        have hmod₀ : m₀.1 % M = r.1 := (Finset.mem_filter.mp hm₀).2
        have hmod : m.1 % M = r.1 := (Finset.mem_filter.mp hm).2
        have hsep : M ≤ m.1 - m₀.1 ∨ M ≤ m₀.1 - m.1 := by
          have hval_ne : m.1 ≠ m₀.1 := fun h ↦ hne (Fin.ext h)
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · right
            have hq : m.1 / M + 1 ≤ m₀.1 / M := by
              by_contra hge
              have hle : m₀.1 / M ≤ m.1 / M := by omega
              have hmul : M * (m₀.1 / M) ≤ M * (m.1 / M) := Nat.mul_le_mul_left M hle
              have := Nat.div_add_mod m.1 M
              have := Nat.div_add_mod m₀.1 M
              omega
            have hmul : M * (m.1 / M + 1) ≤ M * (m₀.1 / M) := Nat.mul_le_mul_left M hq
            rw [Nat.mul_add, mul_one] at hmul
            have := Nat.div_add_mod m.1 M
            have := Nat.div_add_mod m₀.1 M
            omega
          · left
            have hq : m₀.1 / M + 1 ≤ m.1 / M := by
              by_contra hge
              have hle : m.1 / M ≤ m₀.1 / M := by omega
              have hmul : M * (m.1 / M) ≤ M * (m₀.1 / M) := Nat.mul_le_mul_left M hle
              have := Nat.div_add_mod m.1 M
              have := Nat.div_add_mod m₀.1 M
              omega
            have hmul : M * (m₀.1 / M + 1) ≤ M * (m.1 / M) := Nat.mul_le_mul_left M hq
            rw [Nat.mul_add, mul_one] at hmul
            have := Nat.div_add_mod m.1 M
            have := Nat.div_add_mod m₀.1 M
            omega
        exact Set.disjoint_left.mp (disjoint_momentTube_of_sep hk hδ hsep) hmem hmem₀
      rw [Finset.sum_eq_single m₀ (fun m hm hne ↦ huniq m hm hne) (fun h ↦ absurd hm₀ h)]
      exact Finset.single_le_sum
        (f := fun m : Fin K ↦ ‖𝓕 (fTube (momentInterval k δ m)) ξ‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hm₀
    · push Not at hex
      rw [Finset.sum_eq_zero hex, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  -- Integrate `hpt` over `ξ` and take square roots.
  have hint_lhs : Integrable
      (fun ξ ↦ ‖𝓕 (∑ I ∈ momentIntervalPartition k δ, fTube I) ξ‖ ^ 2) volume :=
    (((𝓕 (∑ I ∈ momentIntervalPartition k δ, fTube I)).memLp 2 volume).norm).integrable_sq
  have hint_rhs : ∀ I ∈ momentIntervalPartition k δ,
      Integrable (fun ξ ↦ ‖𝓕 (fTube I) ξ‖ ^ 2) volume :=
    fun I _ ↦ (((𝓕 (fTube I)).memLp 2 volume).norm).integrable_sq
  have hint_sum : Integrable
      (fun ξ ↦ (M : ℝ) * ∑ I ∈ momentIntervalPartition k δ, ‖𝓕 (fTube I) ξ‖ ^ 2) volume :=
    (integrable_finsetSum _ hint_rhs).const_mul _
  have hint_le : ∫ ξ, ‖𝓕 (∑ I ∈ momentIntervalPartition k δ, fTube I) ξ‖ ^ 2 ≤
      (M : ℝ) * ∑ I ∈ momentIntervalPartition k δ, ∫ ξ, ‖𝓕 (fTube I) ξ‖ ^ 2 := by
    refine (integral_mono hint_lhs hint_sum hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ hint_rhs]
  have hcoe : (∑ I ∈ momentIntervalPartition k δ, (fTube I : EuclideanSpace ℝ (Fin k) → ℂ)) =
      ⇑(∑ I ∈ momentIntervalPartition k δ, fTube I) := by
    ext x
    simp [Finset.sum_apply]
  have hsq_le : (eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) 2 volume) ^ 2 ≤
      ENNReal.ofReal (M : ℝ) *
        ∑ I ∈ momentIntervalPartition k δ, eLpNorm (fTube I) 2 volume ^ 2 := by
    rw [hcoe, hsq_eq]
    simp_rw [hsq_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hhalf := ENNReal.rpow_le_rpow hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg M) (by norm_num),
    ← Real.sqrt_eq_rpow] at hhalf
  exact hhalf

end L2PlancherelDecoupling

end MeasureTheory
