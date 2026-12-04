module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Scalar Cauchy--Rolle Lagrange Remainder and Point-Constrained Polynomial Least Squares

This module establishes the exact scalar intermediate-point Cauchy--Rolle remainder identity for
univariate Lagrange interpolation on compact intervals `[a, b]` (`a < b`) and develops
point-constrained discrete polynomial least-squares approximation via Amemiya's explicit rank-one
constrained least-squares update.

## Main declarations

* `Lagrange.exists_eval_sub_interpolate_eq`: exact scalar Cauchy--Rolle Lagrange remainder identity
  producing an intermediate point `ζ ∈ Set.Icc a b` for `f ∈ C^{p+1}([a, b])`.
* `Polynomial.discreteSqLoss`, `Polynomial.IsDiscreteLeastSquaresPoly`,
  `Polynomial.IsConstrainedLeastSquaresPoly`: discrete squared residual sum, unconstrained
  degree-`p` least-squares polynomials, and anchor-constrained degree-`p` least-squares polynomials
  satisfying `P(t 0) = z 0`.
* `Polynomial.isDiscreteLeastSquaresPoly_zero_iff`,
  `Polynomial.isDiscreteLeastSquaresPoly_zero_two_iff`: characterization of unconstrained
  degree-`0` least-squares polynomials by the arithmetic mean of the sample values.
* `Polynomial.vandermondeDesign`, `Polynomial.vandermondeGram`, `Polynomial.posDef_vandermondeGram`,
  `Polynomial.isUnit_det_vandermondeGram`, `Polynomial.anchorBasisVec`,
  `Polynomial.olsPolyCoeff`, `Polynomial.clsPolyCoeff`, `Polynomial.constrainedLeastSquaresPoly`:
  Vandermonde design and Gram matrices, strict positive definiteness for `p ≤ m` and injective
  nodes, and Amemiya's constrained least-squares estimator.
* `Polynomial.eval_constrainedLeastSquaresPoly_anchor`,
  `Polynomial.isConstrainedLeastSquaresPoly_constrainedLeastSquaresPoly`,
  `Polynomial.isConstrainedLeastSquaresPoly_iff_eq`,
  `Polynomial.existsUnique_isConstrainedLeastSquaresPoly`,
  `Polynomial.constrainedLeastSquaresPoly_reproduce`,
  `Polynomial.constrainedLeastSquaresPoly_add`, `Polynomial.constrainedLeastSquaresPoly_smul`:
  anchor exactness, global optimality and uniqueness, exact polynomial reproduction, and linearity.
* `Polynomial.clsLebesgueSum`, `Polynomial.abs_eval_constrainedLeastSquaresPoly_le`,
  `Polynomial.abs_sub_eval_constrainedLeastSquaresPoly_le`,
  `Polynomial.constrainedLeastSquaresPoly_one_three_points`: pointwise Lebesgue stability,
  `O((b - a)^{p+1})` approximation bound for `C^{p+1}` functions, and non-degenerate quadratic
  benchmark.
-/

public section

open scoped Matrix Polynomial

private theorem poly_eval_contDiff (P : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ P.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using P.contDiff_aeval (𝕜 := ℝ) n

private theorem exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros {a b : ℝ} (hab : a < b) :
    ∀ {k : ℕ} {g : ℝ → ℝ}, ContDiffOn ℝ k g (Set.Icc a b) →
      ∀ (x : Fin (k + 1) → ℝ), StrictMono x → (∀ i, x i ∈ Set.Icc a b) → (∀ i, g (x i) = 0) →
        ∃ c ∈ Set.Icc a b, iteratedDerivWithin k g (Set.Icc a b) c = 0
  | 0, _, _, x, _, hx_mem, hx_zero => ⟨x 0, hx_mem 0, by simp [hx_zero 0]⟩
  | k + 1, g, hg, x, hx_mono, hx_mem, hx_zero => by
      have hrolle : ∀ i : Fin (k + 1),
          ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv g y = 0 := fun i ↦
        exists_deriv_eq_zero (hx_mono Fin.castSucc_lt_succ)
          (hg.continuousOn.mono (Set.Icc_subset_Icc (hx_mem i.castSucc).1 (hx_mem i.succ).2))
          ((hx_zero i.castSucc).trans (hx_zero i.succ).symm)
      choose y hy_mem hy_deriv using hrolle
      have hy_mono : StrictMono y := fun i j hij ↦
        (hy_mem i).2.trans
          ((hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
      have hy_Ioo : ∀ i, y i ∈ Set.Ioo a b := fun i ↦
        ⟨lt_of_le_of_lt (hx_mem i.castSucc).1 (hy_mem i).1,
         lt_of_lt_of_le (hy_mem i).2 (hx_mem i.succ).2⟩
      have hy_zero : ∀ i, derivWithin g (Set.Icc a b) (y i) = 0 := fun i ↦ by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds (hy_Ioo i).1 (hy_Ioo i).2), hy_deriv i]
      obtain ⟨c, hc_mem, hc_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros hab
        (hg.derivWithin (uniqueDiffOn_Icc hab) (by norm_cast)) y hy_mono
        (fun i ↦ Set.Ioo_subset_Icc_self (hy_Ioo i)) hy_zero
      exact ⟨c, hc_mem, by rwa [iteratedDerivWithin_succ']⟩

private theorem iteratedDerivWithin_poly_eval {a b : ℝ} (hab : a < b) (k : ℕ) (P : ℝ[X])
    {c : ℝ} (hc : c ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun s ↦ P.eval s) (Set.Icc a b) c =
      (Polynomial.derivative^[k] P).eval c := by
  induction k generalizing P c with
  | zero => simp
  | succ k ih =>
      rw [iteratedDerivWithin_succ']
      have hcongr : Set.EqOn (derivWithin (fun s ↦ P.eval s) (Set.Icc a b))
          (fun s ↦ P.derivative.eval s) (Set.Icc a b) := fun s hs ↦
        ((Polynomial.hasDerivAt P s).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab s hs)
      rw [iteratedDerivWithin_congr hcongr hc, ih P.derivative hc, Function.iterate_succ_apply]

private theorem iterate_derivative_prod_X_sub_C_eval {p : ℕ} (ξ : Fin (p + 1) → ℝ) (c : ℝ) :
    (Polynomial.derivative^[p + 1]
        (∏ j : Fin (p + 1), (Polynomial.X - Polynomial.C (ξ j)))).eval c =
      ((p + 1).factorial : ℝ) := by
  set ω : ℝ[X] := ∏ j : Fin (p + 1), (Polynomial.X - Polynomial.C (ξ j))
  have hmonic : ω.Monic := Polynomial.monic_prod_X_sub_C ξ Finset.univ
  have hdeg : ω.natDegree = p + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C (ξ j))]
    simp
  have hconst : (Polynomial.derivative^[p + 1] ω).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative ω (p + 1)).trans (by omega))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hconst, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    ← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff, nsmul_eq_mul, mul_one]

namespace Lagrange

/-- **Scalar Cauchy--Rolle Lagrange remainder identity**: for `a < b`, pairwise distinct nodes
`ξ : Fin (p + 1) → ℝ` in `Set.Icc a b`, a `C^{p+1}` function `f : ℝ → ℝ` on `Set.Icc a b`, and
`t ∈ Set.Icc a b`, there exists an intermediate point `ζ ∈ Set.Icc a b` such that
`f t - (Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j))).eval t =
  iteratedDerivWithin (p + 1) f (Set.Icc a b) ζ / ((p + 1).factorial : ℝ) *
    ∏ j : Fin (p + 1), (t - ξ j)`. -/
theorem exists_eval_sub_interpolate_eq {p : ℕ} {a b : ℝ} (hab : a < b) {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (hξm : ∀ j, ξ j ∈ Set.Icc a b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ ζ ∈ Set.Icc a b,
      f t - (Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j))).eval t =
        iteratedDerivWithin (p + 1) f (Set.Icc a b) ζ / ((p + 1).factorial : ℝ) *
          ∏ j : Fin (p + 1), (t - ξ j) := by
  by_cases hhit : ∃ j : Fin (p + 1), t = ξ j
  · obtain ⟨j, rfl⟩ := hhit
    refine ⟨ξ j, hξm j, ?_⟩
    rw [Lagrange.eval_interpolate_at_node _ hξ.injOn (Finset.mem_univ j), sub_self,
      Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero]
  · push Not at hhit
    set L : ℝ[X] := Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j))
    set ω : ℝ[X] := ∏ j : Fin (p + 1), (Polynomial.X - Polynomial.C (ξ j))
    have hω_eval : ∀ s, ω.eval s = ∏ j : Fin (p + 1), (s - ξ j) := fun s ↦ by
      simp [ω, Polynomial.eval_prod]
    let g : ℝ → ℝ := fun s ↦ (f s - L.eval s) * ω.eval t - (f t - L.eval t) * ω.eval s
    let pts : Finset ℝ := insert t (Finset.univ.image ξ)
    have hcard : pts.card = p + 2 := by
      have ht_nm : t ∉ Finset.univ.image ξ := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun j hj ↦ hhit j hj.symm
      rw [Finset.card_insert_of_notMem ht_nm, Finset.card_image_of_injective _ hξ,
        Finset.card_univ, Fintype.card_fin]
    let x : Fin (p + 2) → ℝ := pts.orderEmbOfFin hcard
    have hx_pts : ∀ i, x i ∈ pts := fun i ↦ pts.orderEmbOfFin_mem hcard i
    have hx_mem : ∀ i, x i ∈ Set.Icc a b := fun i ↦ by
      rcases Finset.mem_insert.mp (hx_pts i) with hEq | hIm
      · exact hEq ▸ ht
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hIm
        exact hj ▸ hξm j
    have hx_zero : ∀ i, g (x i) = 0 := fun i ↦ by
      rcases Finset.mem_insert.mp (hx_pts i) with hEq | hIm
      · simp [g, hEq]
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hIm
        rw [← hj]
        have hLj : L.eval (ξ j) = f (ξ j) :=
          Lagrange.eval_interpolate_at_node _ hξ.injOn (Finset.mem_univ j)
        have hωj : ω.eval (ξ j) = 0 := by
          rw [hω_eval]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
        simp [g, hLj, hωj]
    have hg_smooth : ContDiffOn ℝ (p + 1) g (Set.Icc a b) :=
      ((hf.sub (poly_eval_contDiff L _).contDiffOn).mul contDiffOn_const).sub
        (contDiffOn_const.mul (poly_eval_contDiff ω _).contDiffOn)
    obtain ⟨ζ, hζ_mem, hζ_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros hab
      hg_smooth x (pts.orderEmbOfFin hcard).strictMono hx_mem hx_zero
    have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    have hL_cd : ContDiffWithinAt ℝ (p + 1) (fun s ↦ L.eval s) (Set.Icc a b) ζ :=
      (poly_eval_contDiff L _).contDiffWithinAt
    have hω_cd : ContDiffWithinAt ℝ (p + 1) (fun s ↦ ω.eval s) (Set.Icc a b) ζ :=
      (poly_eval_contDiff ω _).contDiffWithinAt
    have hsub_fL : iteratedDerivWithin (p + 1) (fun s ↦ f s - L.eval s) (Set.Icc a b) ζ =
        iteratedDerivWithin (p + 1) f (Set.Icc a b) ζ -
          iteratedDerivWithin (p + 1) (fun s ↦ L.eval s) (Set.Icc a b) ζ :=
      iteratedDerivWithin_sub hζ_mem hu (hf ζ hζ_mem) hL_cd
    have hL_deg : L.natDegree < p + 1 := by
      have hlt : L.degree < (Finset.univ : Finset (Fin (p + 1))).card :=
        Lagrange.degree_interpolate_lt _ hξ.injOn
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      rcases eq_or_ne L 0 with hL0 | hL0
      · simp [hL0]
      · rw [Polynomial.degree_eq_natDegree hL0] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have h1 : iteratedDerivWithin (p + 1) g (Set.Icc a b) ζ =
        iteratedDerivWithin (p + 1) (fun s ↦ (f s - L.eval s) * ω.eval t) (Set.Icc a b) ζ -
        iteratedDerivWithin (p + 1) (fun s ↦ (f t - L.eval t) * ω.eval s) (Set.Icc a b) ζ :=
      iteratedDerivWithin_sub hζ_mem hu (((hf ζ hζ_mem).sub hL_cd).mul contDiffWithinAt_const)
        (contDiffWithinAt_const.mul hω_cd)
    rw [h1, iteratedDerivWithin_mul_const_field, iteratedDerivWithin_const_mul_field, hsub_fL,
      iteratedDerivWithin_poly_eval hab (p + 1) L hζ_mem,
      iteratedDerivWithin_poly_eval hab (p + 1) ω hζ_mem,
      Polynomial.iterate_derivative_eq_zero hL_deg, Polynomial.eval_zero, sub_zero,
      iterate_derivative_prod_X_sub_C_eval, sub_eq_zero] at hζ_zero
    have hfac_pos : (0 : ℝ) < ((p + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    refine ⟨ζ, hζ_mem, ?_⟩
    rw [← hω_eval t]
    field_simp [hfac_pos.ne']
    linarith

end Lagrange

namespace Polynomial

/-! ### Discrete squared residual functional and unconstrained degree-`0` least squares -/

/-- Discrete squared residual sum `∑ r, (z r - P.eval (t r)) ^ 2` of `P : ℝ[X]` at sample
abscissas `t : Fin n → ℝ` and target values `z : Fin n → ℝ`. -/
def discreteSqLoss {n : ℕ} (t z : Fin n → ℝ) (P : ℝ[X]) : ℝ :=
  ∑ r : Fin n, (z r - P.eval (t r)) ^ 2

/-- Definitional formula for `Polynomial.discreteSqLoss`. -/
theorem discreteSqLoss_def {n : ℕ} (t z : Fin n → ℝ) (P : ℝ[X]) :
    discreteSqLoss t z P = ∑ r : Fin n, (z r - P.eval (t r)) ^ 2 := by rfl

/-- The discrete squared residual functional is everywhere nonnegative. -/
theorem discreteSqLoss_nonneg {n : ℕ} (t z : Fin n → ℝ) (P : ℝ[X]) :
    0 ≤ discreteSqLoss t z P :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem discreteSqLoss_eval_self {n : ℕ} (t : Fin n → ℝ) (P : ℝ[X]) :
    discreteSqLoss t (fun r ↦ P.eval (t r)) P = 0 := by
  simp [discreteSqLoss]

/-- `Polynomial.discreteSqLoss t z P` vanishes if and only if `P` interpolates `z` at every
sample point `t r`. -/
theorem discreteSqLoss_eq_zero_iff {n : ℕ} {t z : Fin n → ℝ} {P : ℝ[X]} :
    discreteSqLoss t z P = 0 ↔ ∀ r, P.eval (t r) = z r := by
  rw [discreteSqLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h r ↦ ?_, fun h r _ ↦ by simp [h r]⟩
  have hr := sq_eq_zero_iff.mp (h r (Finset.mem_univ r))
  linarith

/-- Predicate asserting that `P : ℝ[X]` is an unconstrained degree-`p` discrete least-squares
polynomial for samples `(t, z)`. -/
def IsDiscreteLeastSquaresPoly {n : ℕ} (p : ℕ) (t z : Fin n → ℝ) (P : ℝ[X]) : Prop :=
  P ∈ Polynomial.degreeLE ℝ p ∧
    ∀ Q ∈ Polynomial.degreeLE ℝ p, discreteSqLoss t z P ≤ discreteSqLoss t z Q

/-- Definitional unfolding of `Polynomial.IsDiscreteLeastSquaresPoly`. -/
theorem isDiscreteLeastSquaresPoly_def {n : ℕ} (p : ℕ) (t z : Fin n → ℝ) (P : ℝ[X]) :
    IsDiscreteLeastSquaresPoly p t z P ↔
      P ∈ Polynomial.degreeLE ℝ p ∧
        ∀ Q ∈ Polynomial.degreeLE ℝ p, discreteSqLoss t z P ≤ discreteSqLoss t z Q := by
  rfl

/-- Characterization of `Polynomial.IsDiscreteLeastSquaresPoly`. -/
theorem isDiscreteLeastSquaresPoly_iff {n : ℕ} {p : ℕ} {t z : Fin n → ℝ} {P : ℝ[X]} :
    IsDiscreteLeastSquaresPoly p t z P ↔
      P ∈ Polynomial.degreeLE ℝ p ∧
        ∀ Q ∈ Polynomial.degreeLE ℝ p, discreteSqLoss t z P ≤ discreteSqLoss t z Q := by
  rfl

private theorem discreteSqLoss_C_eq {m : ℕ} (t z : Fin (m + 1) → ℝ) (c : ℝ) :
    let zbar := (∑ r : Fin (m + 1), z r) / ((m + 1 : ℕ) : ℝ)
    discreteSqLoss t z (Polynomial.C c) =
      discreteSqLoss t z (Polynomial.C zbar) + ((m + 1 : ℕ) : ℝ) * (c - zbar) ^ 2 := by
  intro zbar
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hsum_zero : ∑ r : Fin (m + 1), (z r - zbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [zbar]
    field_simp [hm_ne]
    ring
  have hterm : ∀ r : Fin (m + 1),
      (z r - c) ^ 2 =
        (z r - zbar) ^ 2 - 2 * (c - zbar) * (z r - zbar) + (c - zbar) ^ 2 := fun r ↦ by ring
  simp only [discreteSqLoss_def, Polynomial.eval_C, hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero, mul_zero,
    sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Unconstrained degree-`0` least-squares characterization**: on `m + 1` sample points, `P` is
an unconstrained degree-`0` discrete least-squares polynomial for `(t, z)` if and only if `P` is
the constant sample-mean polynomial `Polynomial.C ((∑ r, z r) / (m + 1))`. -/
theorem isDiscreteLeastSquaresPoly_zero_iff {m : ℕ} (t z : Fin (m + 1) → ℝ) (P : ℝ[X]) :
    IsDiscreteLeastSquaresPoly 0 t z P ↔
      P = Polynomial.C ((∑ r : Fin (m + 1), z r) / ((m + 1 : ℕ) : ℝ)) := by
  let zbar : ℝ := (∑ r : Fin (m + 1), z r) / ((m + 1 : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hzbar_deg : Polynomial.C zbar ∈ Polynomial.degreeLE ℝ 0 :=
    Polynomial.mem_degreeLE.mpr Polynomial.degree_C_le
  constructor
  · rintro ⟨hP_deg, hP_min⟩
    have hP_eq : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hP_deg)
    have hle := hP_min (Polynomial.C zbar) hzbar_deg
    rw [hP_eq, discreteSqLoss_C_eq t z (P.coeff 0)] at hle
    have hsq_nonpos : ((m + 1 : ℕ) : ℝ) * (P.coeff 0 - zbar) ^ 2 ≤ 0 := by linarith
    have hsq_zero : (P.coeff 0 - zbar) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos hm_pos) (sq_nonneg _)
    have hc_eq : P.coeff 0 = zbar := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    rw [hP_eq, hc_eq]
  · rintro rfl
    refine ⟨hzbar_deg, fun Q hQ_deg ↦ ?_⟩
    have hQ_eq : Q = Polynomial.C (Q.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hQ_deg)
    rw [hQ_eq, discreteSqLoss_C_eq t z (Q.coeff 0)]
    have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * (Q.coeff 0 - zbar) ^ 2 := by positivity
    linarith

/-- Two-point specialization of `Polynomial.isDiscreteLeastSquaresPoly_zero_iff`: the unique
unconstrained degree-`0` least-squares polynomial for `![z₀, z₁]` is `Polynomial.C ((z₀ + z₁) / 2)`.
-/
theorem isDiscreteLeastSquaresPoly_zero_two_iff (t : Fin 2 → ℝ) (z₀ z₁ : ℝ) (P : ℝ[X]) :
    IsDiscreteLeastSquaresPoly 0 t ![z₀, z₁] P ↔ P = Polynomial.C ((z₀ + z₁) / 2) := by
  rw [isDiscreteLeastSquaresPoly_zero_iff, Fin.sum_univ_two]
  norm_num

/-! ### Anchor-constrained least squares and Amemiya's estimator -/

/-- Predicate asserting that `P : ℝ[X]` minimizes `Polynomial.discreteSqLoss t z` over all
polynomials in `Polynomial.degreeLE ℝ p` satisfying the anchor constraint `P.eval (t 0) = z 0`. -/
def IsConstrainedLeastSquaresPoly {m : ℕ} (p : ℕ) (t z : Fin (m + 1) → ℝ) (P : ℝ[X]) : Prop :=
  P ∈ Polynomial.degreeLE ℝ p ∧ P.eval (t 0) = z 0 ∧
    ∀ Q ∈ Polynomial.degreeLE ℝ p, Q.eval (t 0) = z 0 →
      discreteSqLoss t z P ≤ discreteSqLoss t z Q

/-- Definitional unfolding of `Polynomial.IsConstrainedLeastSquaresPoly`. -/
theorem isConstrainedLeastSquaresPoly_def {m : ℕ} (p : ℕ) (t z : Fin (m + 1) → ℝ) (P : ℝ[X]) :
    IsConstrainedLeastSquaresPoly p t z P ↔
      P ∈ Polynomial.degreeLE ℝ p ∧ P.eval (t 0) = z 0 ∧
        ∀ Q ∈ Polynomial.degreeLE ℝ p, Q.eval (t 0) = z 0 →
          discreteSqLoss t z P ≤ discreteSqLoss t z Q := by
  rfl

/-- Characterization of `Polynomial.IsConstrainedLeastSquaresPoly`. -/
theorem isConstrainedLeastSquaresPoly_iff {m : ℕ} {p : ℕ} {t z : Fin (m + 1) → ℝ} {P : ℝ[X]} :
    IsConstrainedLeastSquaresPoly p t z P ↔
      P ∈ Polynomial.degreeLE ℝ p ∧ P.eval (t 0) = z 0 ∧
        ∀ Q ∈ Polynomial.degreeLE ℝ p, Q.eval (t 0) = z 0 →
          discreteSqLoss t z P ≤ discreteSqLoss t z Q := by
  rfl

/-- The `(m + 1) × (p + 1)` Vandermonde design matrix `(r, i) ↦ (t r) ^ (i : ℕ)`. -/
def vandermondeDesign {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun r i ↦ (t r) ^ (i : ℕ)

/-- Definitional formula for `Polynomial.vandermondeDesign`. -/
theorem vandermondeDesign_def {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ) :
    vandermondeDesign p t = Matrix.of fun r (i : Fin (p + 1)) ↦ (t r) ^ (i : ℕ) := by rfl

@[simp, grind =]
theorem vandermondeDesign_apply {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ)
    (r : Fin (m + 1)) (i : Fin (p + 1)) :
    vandermondeDesign p t r i = (t r) ^ (i : ℕ) := by rfl

/-- The `(p + 1) × (p + 1)` Vandermonde Gram matrix
`(vandermondeDesign p t)ᵀ * vandermondeDesign p t`. -/
def vandermondeGram {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (vandermondeDesign p t)ᵀ * vandermondeDesign p t

/-- Definitional formula for `Polynomial.vandermondeGram`. -/
theorem vandermondeGram_def {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ) :
    vandermondeGram p t = (vandermondeDesign p t)ᵀ * vandermondeDesign p t := by rfl

/-- The monomial basis vector `i ↦ t₀ ^ (i : ℕ)` in `Fin (p + 1) → ℝ` at anchor `t₀`. -/
def anchorBasisVec (p : ℕ) (t₀ : ℝ) : Fin (p + 1) → ℝ :=
  fun i ↦ t₀ ^ (i : ℕ)

/-- Definitional formula for `Polynomial.anchorBasisVec`. -/
theorem anchorBasisVec_def (p : ℕ) (t₀ : ℝ) :
    anchorBasisVec p t₀ = fun i : Fin (p + 1) ↦ t₀ ^ (i : ℕ) := by rfl

@[simp, grind =]
theorem anchorBasisVec_apply (p : ℕ) (t₀ : ℝ) (i : Fin (p + 1)) :
    anchorBasisVec p t₀ i = t₀ ^ (i : ℕ) := by rfl

/-- The anchor basis vector `anchorBasisVec p t₀` is nonzero since its `0`-th entry equals `1`. -/
theorem anchorBasisVec_ne_zero (p : ℕ) (t₀ : ℝ) : anchorBasisVec p t₀ ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

private noncomputable def polyOfCoeff {p : ℕ} (a : Fin (p + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (p + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)

private theorem polyOfCoeff_mem_degreeLE {p : ℕ} (a : Fin (p + 1) → ℝ) :
    polyOfCoeff a ∈ Polynomial.degreeLE ℝ p := by
  refine Submodule.sum_mem _ fun i _ ↦ Polynomial.mem_degreeLE.mpr ?_
  exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (a i)).trans
    (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.isLt))

private theorem coeff_polyOfCoeff {p : ℕ} (a : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    (polyOfCoeff a).coeff (i : ℕ) = a i := by
  rw [polyOfCoeff, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hval]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem eq_polyOfCoeff_of_mem_degreeLE {p : ℕ} {Q : ℝ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℝ p) :
    Q = polyOfCoeff (fun i : Fin (p + 1) ↦ Q.coeff (i : ℕ)) := by
  ext k
  by_cases hk : k < p + 1
  · exact (coeff_polyOfCoeff (fun i : Fin (p + 1) ↦ Q.coeff (i : ℕ)) ⟨k, hk⟩).symm
  · have hpk : p < k := by omega
    have hdeg_lt : Q.degree < k :=
      lt_of_le_of_lt (Polynomial.mem_degreeLE.mp hQ) (WithBot.coe_lt_coe.mpr hpk)
    have hRHS_lt : (polyOfCoeff (fun i : Fin (p + 1) ↦ Q.coeff (i : ℕ))).degree < k :=
      lt_of_le_of_lt (Polynomial.mem_degreeLE.mp (polyOfCoeff_mem_degreeLE _))
        (WithBot.coe_lt_coe.mpr hpk)
    rw [Polynomial.coeff_eq_zero_of_degree_lt hdeg_lt,
      Polynomial.coeff_eq_zero_of_degree_lt hRHS_lt]

private theorem eval_polyOfCoeff {p : ℕ} (a : Fin (p + 1) → ℝ) (x : ℝ) :
    (polyOfCoeff a).eval x = dotProduct (anchorBasisVec p x) a := by
  rw [polyOfCoeff, Polynomial.eval_finsetSum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    anchorBasisVec_apply, mul_comm]

private theorem eval_polyOfCoeff_eq_mulVec {m p : ℕ} (t : Fin (m + 1) → ℝ)
    (a : Fin (p + 1) → ℝ) (r : Fin (m + 1)) :
    (polyOfCoeff a).eval (t r) = (vandermondeDesign p t *ᵥ a) r := by
  rw [polyOfCoeff, Polynomial.eval_finsetSum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    vandermondeDesign_apply, mul_comm]

private theorem mulVec_vandermondeDesign_injective {m p : ℕ} {t : Fin (m + 1) → ℝ}
    (hp : p ≤ m) (ht : Function.Injective t) :
    Function.Injective (vandermondeDesign p t).mulVec := by
  intro a b hab
  suffices hzero : a - b = 0 from sub_eq_zero.mp hzero
  have hmul : vandermondeDesign p t *ᵥ (a - b) = 0 := by
    rw [Matrix.mulVec_sub, hab, sub_self]
  let P : ℝ[X] := polyOfCoeff (a - b)
  have hP_zero : P = 0 := by
    by_contra hP_ne
    have hroots : ∀ x ∈ Finset.univ.image t, x ∈ P.roots := by
      intro x hx
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, eval_polyOfCoeff_eq_mulVec, hmul,
        Pi.zero_apply]
    have hcard_le : (Finset.univ.image t).card ≤ P.roots.card :=
      Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr fun x hx ↦ hroots x hx)
    rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin] at hcard_le
    have hdeg_le : P.natDegree ≤ p :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp (polyOfCoeff_mem_degreeLE _))
    have hroots_le : P.roots.card ≤ p := P.card_roots'.trans hdeg_le
    omega
  ext i
  have hi := congrArg (fun Q : ℝ[X] ↦ Q.coeff (i : ℕ)) hP_zero
  simpa [P, coeff_polyOfCoeff] using hi

/-- **Strict positive definiteness of the Vandermonde Gram matrix**: when `p ≤ m` and the sample
abscissas `t : Fin (m + 1) → ℝ` are pairwise distinct, `vandermondeGram p t` is strictly positive
definite. -/
theorem posDef_vandermondeGram {m p : ℕ} {t : Fin (m + 1) → ℝ} (hp : p ≤ m)
    (ht : Function.Injective t) : (vandermondeGram p t).PosDef := by
  rw [vandermondeGram_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.conjTranspose_mul_self (vandermondeDesign p t)
    (mulVec_vandermondeDesign_injective hp ht)

/-- When `p ≤ m` and `t : Fin (m + 1) → ℝ` is injective, `vandermondeGram p t` has invertible
determinant. -/
theorem isUnit_det_vandermondeGram {m p : ℕ} {t : Fin (m + 1) → ℝ} (hp : p ≤ m)
    (ht : Function.Injective t) : IsUnit (vandermondeGram p t).det :=
  Matrix.isUnit_iff_isUnit_det _ |>.mp (posDef_vandermondeGram hp ht).isUnit

/-- **Positivity of the Schur scalar**: when `p ≤ m` and `t : Fin (m + 1) → ℝ` is injective,
`dotProduct R ((vandermondeGram p t)⁻¹ *ᵥ R) > 0` for `R = anchorBasisVec p (t 0)`. -/
theorem dotProduct_anchorBasisVec_vandermondeGram_inv_pos {m p : ℕ} {t : Fin (m + 1) → ℝ}
    (hp : p ≤ m) (ht : Function.Injective t) :
    0 < dotProduct (anchorBasisVec p (t 0))
      ((vandermondeGram p t)⁻¹ *ᵥ anchorBasisVec p (t 0)) := by
  simpa using (posDef_vandermondeGram hp ht).inv.dotProduct_mulVec_pos
    (anchorBasisVec_ne_zero p (t 0))

/-- Unconstrained ordinary least-squares polynomial coefficient vector
`(vandermondeGram p t)⁻¹ *ᵥ ((vandermondeDesign p t)ᵀ *ᵥ z)`. -/
noncomputable def olsPolyCoeff {m : ℕ} (p : ℕ) (t z : Fin (m + 1) → ℝ) : Fin (p + 1) → ℝ :=
  (vandermondeGram p t)⁻¹ *ᵥ ((vandermondeDesign p t)ᵀ *ᵥ z)

/-- Definitional formula for `Polynomial.olsPolyCoeff`. -/
theorem olsPolyCoeff_def {m : ℕ} (p : ℕ) (t z : Fin (m + 1) → ℝ) :
    olsPolyCoeff p t z = (vandermondeGram p t)⁻¹ *ᵥ ((vandermondeDesign p t)ᵀ *ᵥ z) := by rfl

/-- Amemiya's anchor-constrained least-squares coefficient vector
`aOLS + (σ⁻¹ * (z 0 - dotProduct R aOLS)) • (Winv *ᵥ R)`, where `Winv = (vandermondeGram p t)⁻¹`,
`R = anchorBasisVec p (t 0)`, `aOLS = olsPolyCoeff p t z`, and `σ = dotProduct R (Winv *ᵥ R)`. -/
noncomputable def clsPolyCoeff {m : ℕ} (p : ℕ) (t z : Fin (m + 1) → ℝ) : Fin (p + 1) → ℝ :=
  let Winv := (vandermondeGram p t)⁻¹
  let R := anchorBasisVec p (t 0)
  let aOLS := olsPolyCoeff p t z
  let σ := dotProduct R (Winv *ᵥ R)
  aOLS + (σ⁻¹ * (z 0 - dotProduct R aOLS)) • (Winv *ᵥ R)

/-- Definitional formula for `Polynomial.clsPolyCoeff`. -/
theorem clsPolyCoeff_def {m : ℕ} (p : ℕ) (t z : Fin (m + 1) → ℝ) :
    clsPolyCoeff p t z =
      let Winv := (vandermondeGram p t)⁻¹
      let R := anchorBasisVec p (t 0)
      let aOLS := olsPolyCoeff p t z
      let σ := dotProduct R (Winv *ᵥ R)
      aOLS + (σ⁻¹ * (z 0 - dotProduct R aOLS)) • (Winv *ᵥ R) := by rfl

/-- Amemiya's anchor-constrained degree-`p` least-squares polynomial
`∑ i : Fin (p + 1), Polynomial.C (clsPolyCoeff p t z i) * Polynomial.X ^ (i : ℕ)`. -/
noncomputable def constrainedLeastSquaresPoly {m : ℕ} (p : ℕ) (t z : Fin (m + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (p + 1), Polynomial.C (clsPolyCoeff p t z i) * Polynomial.X ^ (i : ℕ)

/-- Definitional formula for `Polynomial.constrainedLeastSquaresPoly`. -/
theorem constrainedLeastSquaresPoly_def {m : ℕ} (p : ℕ) (t z : Fin (m + 1) → ℝ) :
    constrainedLeastSquaresPoly p t z =
      ∑ i : Fin (p + 1), Polynomial.C (clsPolyCoeff p t z i) * Polynomial.X ^ (i : ℕ) := by rfl

/-- `Polynomial.constrainedLeastSquaresPoly p t z` has degree at most `p`. -/
theorem constrainedLeastSquaresPoly_mem_degreeLE {m : ℕ} (p : ℕ) (t z : Fin (m + 1) → ℝ) :
    constrainedLeastSquaresPoly p t z ∈ Polynomial.degreeLE ℝ p :=
  polyOfCoeff_mem_degreeLE (clsPolyCoeff p t z)

@[simp, grind =]
theorem constrainedLeastSquaresPoly_zero {m : ℕ} (t z : Fin (m + 1) → ℝ) :
    constrainedLeastSquaresPoly 0 t z = Polynomial.C (z 0) := by
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hW : vandermondeGram 0 t = Matrix.of fun _ _ ↦ ((m + 1 : ℕ) : ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [vandermondeGram_def, Matrix.mul_apply, vandermondeDesign_apply]
  have hWinv : (vandermondeGram 0 t)⁻¹ 0 0 = ((m + 1 : ℕ) : ℝ)⁻¹ := by
    rw [hW, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
    simp
  have hR : anchorBasisVec 0 (t 0) 0 = 1 := by simp
  have hWinvR : ((vandermondeGram 0 t)⁻¹ *ᵥ anchorBasisVec 0 (t 0)) 0 = ((m + 1 : ℕ) : ℝ)⁻¹ := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hWinv, hR, mul_one]
  have hσ : dotProduct (anchorBasisVec 0 (t 0))
      ((vandermondeGram 0 t)⁻¹ *ᵥ anchorBasisVec 0 (t 0)) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
    rw [dotProduct, Fin.sum_univ_one, hR, one_mul, hWinvR]
  have hR_ols :
      dotProduct (anchorBasisVec 0 (t 0)) (olsPolyCoeff 0 t z) = olsPolyCoeff 0 t z 0 := by
    rw [dotProduct, Fin.sum_univ_one, hR, one_mul]
  have hcls0 : clsPolyCoeff 0 t z 0 = z 0 := by
    rw [clsPolyCoeff_def]
    dsimp only
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hσ, hR_ols, hWinvR]
    field_simp [hm_ne]
    ring
  rw [constrainedLeastSquaresPoly_def, Fin.sum_univ_one, hcls0, Fin.val_zero, pow_zero, mul_one]

@[simp, grind =]
theorem eval_constrainedLeastSquaresPoly_anchor {m p : ℕ} {t : Fin (m + 1) → ℝ} (hp : p ≤ m)
    (ht : Function.Injective t) (z : Fin (m + 1) → ℝ) :
    (constrainedLeastSquaresPoly p t z).eval (t 0) = z 0 := by
  have hσ_pos := dotProduct_anchorBasisVec_vandermondeGram_inv_pos hp ht
  change (polyOfCoeff (clsPolyCoeff p t z)).eval (t 0) = z 0
  rw [eval_polyOfCoeff, clsPolyCoeff_def]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  field_simp [hσ_pos.ne']
  ring

private theorem discreteSqLoss_polyOfCoeff_decomp {m p : ℕ} {t : Fin (m + 1) → ℝ} (hp : p ≤ m)
    (ht : Function.Injective t) (z : Fin (m + 1) → ℝ) {a : Fin (p + 1) → ℝ}
    (ha : dotProduct (anchorBasisVec p (t 0)) a = z 0) :
    let aHat := clsPolyCoeff p t z
    discreteSqLoss t z (polyOfCoeff a) =
      discreteSqLoss t z (polyOfCoeff aHat) +
        dotProduct (a - aHat) (vandermondeGram p t *ᵥ (a - aHat)) := by
  intro aHat
  let V := vandermondeDesign p t
  let W := vandermondeGram p t
  let R := anchorBasisVec p (t 0)
  let d := a - aHat
  have hW_unit : IsUnit W.det := isUnit_det_vandermondeGram hp ht
  have haHat_anchor : dotProduct R aHat = z 0 := by
    rw [← eval_polyOfCoeff]
    exact eval_constrainedLeastSquaresPoly_anchor hp ht z
  have hRd : dotProduct R d = 0 := by
    dsimp only [d]
    rw [dotProduct_sub, ha, haHat_anchor, sub_self]
  let lam : ℝ := (dotProduct R (W⁻¹ *ᵥ R))⁻¹ * (z 0 - dotProduct R (olsPolyCoeff p t z))
  have hWaHat : W *ᵥ aHat = Vᵀ *ᵥ z + lam • R := by
    have haOLS : W *ᵥ olsPolyCoeff p t z = Vᵀ *ᵥ z := by
      rw [olsPolyCoeff_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW_unit,
        Matrix.one_mulVec]
    have hWR : W *ᵥ (W⁻¹ *ᵥ R) = R := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW_unit, Matrix.one_mulVec]
    calc W *ᵥ aHat
        = W *ᵥ olsPolyCoeff p t z + lam • (W *ᵥ (W⁻¹ *ᵥ R)) := by
          dsimp only [aHat, lam, W, R]
          rw [clsPolyCoeff_def, Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = Vᵀ *ᵥ z + lam • R := by rw [haOLS, hWR]
  have hcross : ∑ r : Fin (m + 1), (z r - (V *ᵥ aHat) r) * (V *ᵥ d) r = 0 := by
    have hdot : dotProduct (z - V *ᵥ aHat) (V *ᵥ d) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub]
      have hVVaHat : Vᵀ *ᵥ (V *ᵥ aHat) = W *ᵥ aHat := by
        dsimp only [W, V]
        rw [vandermondeGram_def, Matrix.mulVec_mulVec]
      rw [hVVaHat, hWaHat]
      have hsub : Vᵀ *ᵥ z - (Vᵀ *ᵥ z + lam • R) = -(lam • R) := by abel
      rw [hsub, neg_dotProduct, smul_dotProduct, smul_eq_mul, hRd, mul_zero, neg_zero]
    simpa [dotProduct] using hdot
  have hquad : ∑ r : Fin (m + 1), ((V *ᵥ d) r) ^ 2 = dotProduct d (W *ᵥ d) := by
    have h1 : dotProduct (V *ᵥ d) (V *ᵥ d) = dotProduct d (W *ᵥ d) := by
      dsimp only [W, V]
      rw [vandermondeGram_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.mulVec_mulVec, dotProduct_comm]
    simpa [dotProduct, sq] using h1
  have hloss_eq : ∀ b : Fin (p + 1) → ℝ,
      discreteSqLoss t z (polyOfCoeff b) = ∑ r : Fin (m + 1), (z r - (V *ᵥ b) r) ^ 2 := fun b ↦ by
    simp only [discreteSqLoss_def, eval_polyOfCoeff_eq_mulVec, V]
  rw [hloss_eq a, hloss_eq aHat, ← hquad]
  have hpoint : ∀ r : Fin (m + 1),
      (z r - (V *ᵥ a) r) ^ 2 =
        (z r - (V *ᵥ aHat) r) ^ 2 - 2 * ((z r - (V *ᵥ aHat) r) * (V *ᵥ d) r) +
          ((V *ᵥ d) r) ^ 2 := fun r ↦ by
    have ha_eq : a = aHat + d := (add_sub_cancel aHat a).symm
    have hVr : (V *ᵥ a) r = (V *ᵥ aHat) r + (V *ᵥ d) r := by
      rw [ha_eq, Matrix.mulVec_add, Pi.add_apply]
    rw [hVr]
    ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross, mul_zero, sub_zero]

/-- **Amemiya's constrained least-squares optimality**: when `p ≤ m` and `t : Fin (m + 1) → ℝ` is
injective, `constrainedLeastSquaresPoly p t z` minimizes `discreteSqLoss t z` over all polynomials
in `Polynomial.degreeLE ℝ p` satisfying `Q.eval (t 0) = z 0`. -/
theorem isConstrainedLeastSquaresPoly_constrainedLeastSquaresPoly {m p : ℕ}
    {t : Fin (m + 1) → ℝ} (hp : p ≤ m) (ht : Function.Injective t) (z : Fin (m + 1) → ℝ) :
    IsConstrainedLeastSquaresPoly p t z (constrainedLeastSquaresPoly p t z) := by
  refine ⟨constrainedLeastSquaresPoly_mem_degreeLE p t z,
    eval_constrainedLeastSquaresPoly_anchor hp ht z, fun Q hQ_deg hQ_anc ↦ ?_⟩
  let a : Fin (p + 1) → ℝ := fun i ↦ Q.coeff (i : ℕ)
  have hQ_eq : Q = polyOfCoeff a := eq_polyOfCoeff_of_mem_degreeLE hQ_deg
  have ha : dotProduct (anchorBasisVec p (t 0)) a = z 0 := by
    rw [← eval_polyOfCoeff, ← hQ_eq, hQ_anc]
  rw [hQ_eq]
  change discreteSqLoss t z (polyOfCoeff (clsPolyCoeff p t z)) ≤ discreteSqLoss t z (polyOfCoeff a)
  rw [discreteSqLoss_polyOfCoeff_decomp hp ht z ha]
  have hnn : 0 ≤ dotProduct (a - clsPolyCoeff p t z)
      (vandermondeGram p t *ᵥ (a - clsPolyCoeff p t z)) := by
    simpa using (posDef_vandermondeGram hp ht).posSemidef.dotProduct_mulVec_nonneg
      (a - clsPolyCoeff p t z)
  linarith

/-- **Uniqueness characterization of anchor-constrained least-squares polynomials**: when `p ≤ m`
and `t : Fin (m + 1) → ℝ` is injective, `Q` is an anchor-constrained degree-`p` least-squares
polynomial for `(t, z)` if and only if `Q = constrainedLeastSquaresPoly p t z`. -/
theorem isConstrainedLeastSquaresPoly_iff_eq {m p : ℕ} {t : Fin (m + 1) → ℝ} (hp : p ≤ m)
    (ht : Function.Injective t) {z : Fin (m + 1) → ℝ} {Q : ℝ[X]} :
    IsConstrainedLeastSquaresPoly p t z Q ↔ Q = constrainedLeastSquaresPoly p t z := by
  constructor
  · rintro ⟨hQ_deg, hQ_anc, hQ_min⟩
    let a : Fin (p + 1) → ℝ := fun i ↦ Q.coeff (i : ℕ)
    have hQ_eq : Q = polyOfCoeff a := eq_polyOfCoeff_of_mem_degreeLE hQ_deg
    have ha : dotProduct (anchorBasisVec p (t 0)) a = z 0 := by
      rw [← eval_polyOfCoeff, ← hQ_eq, hQ_anc]
    have hle := hQ_min (constrainedLeastSquaresPoly p t z)
      (constrainedLeastSquaresPoly_mem_degreeLE p t z)
      (eval_constrainedLeastSquaresPoly_anchor hp ht z)
    rw [hQ_eq] at hle ⊢
    change discreteSqLoss t z (polyOfCoeff a) ≤
      discreteSqLoss t z (polyOfCoeff (clsPolyCoeff p t z)) at hle
    rw [discreteSqLoss_polyOfCoeff_decomp hp ht z ha] at hle
    have hquad_nonpos :
        dotProduct (a - clsPolyCoeff p t z)
          (vandermondeGram p t *ᵥ (a - clsPolyCoeff p t z)) ≤ 0 := by linarith
    have hd_zero : a - clsPolyCoeff p t z = 0 := by
      by_contra hd_ne
      have hpos : 0 < dotProduct (a - clsPolyCoeff p t z)
          (vandermondeGram p t *ᵥ (a - clsPolyCoeff p t z)) := by
        simpa using (posDef_vandermondeGram hp ht).dotProduct_mulVec_pos hd_ne
      linarith
    rw [sub_eq_zero.mp hd_zero]
    rfl
  · rintro rfl
    exact isConstrainedLeastSquaresPoly_constrainedLeastSquaresPoly hp ht z

/-- **Existence and global uniqueness of the anchor-constrained degree-`p` least-squares
polynomial** for `p ≤ m` and injective sample abscissas `t : Fin (m + 1) → ℝ`. -/
theorem existsUnique_isConstrainedLeastSquaresPoly {m p : ℕ} {t : Fin (m + 1) → ℝ} (hp : p ≤ m)
    (ht : Function.Injective t) (z : Fin (m + 1) → ℝ) :
    ∃! P : ℝ[X], IsConstrainedLeastSquaresPoly p t z P :=
  ⟨constrainedLeastSquaresPoly p t z,
    isConstrainedLeastSquaresPoly_constrainedLeastSquaresPoly hp ht z,
    fun _ hQ ↦ (isConstrainedLeastSquaresPoly_iff_eq hp ht).mp hQ⟩

/-- **Exact polynomial reproduction**: for `p ≤ m`, injective `t : Fin (m + 1) → ℝ`, and every
`P ∈ Polynomial.degreeLE ℝ p`, `constrainedLeastSquaresPoly` recovers `P` from its nodal values
`r ↦ P.eval (t r)`. -/
theorem constrainedLeastSquaresPoly_reproduce {m p : ℕ} {t : Fin (m + 1) → ℝ} (hp : p ≤ m)
    (ht : Function.Injective t) {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ p) :
    constrainedLeastSquaresPoly p t (fun r ↦ P.eval (t r)) = P := by
  symm
  rw [← isConstrainedLeastSquaresPoly_iff_eq hp ht]
  refine ⟨hP, rfl, fun Q _ _ ↦ ?_⟩
  rw [discreteSqLoss_eval_self]
  exact discreteSqLoss_nonneg t (fun r ↦ P.eval (t r)) Q

/-- Additivity of `Polynomial.constrainedLeastSquaresPoly` in the data vector `z`. -/
theorem constrainedLeastSquaresPoly_add {m : ℕ} (p : ℕ) (t z₁ z₂ : Fin (m + 1) → ℝ) :
    constrainedLeastSquaresPoly p t (z₁ + z₂) =
      constrainedLeastSquaresPoly p t z₁ + constrainedLeastSquaresPoly p t z₂ := by
  have hols : olsPolyCoeff p t (z₁ + z₂) = olsPolyCoeff p t z₁ + olsPolyCoeff p t z₂ := by
    simp only [olsPolyCoeff_def, Matrix.mulVec_add]
  have hcls : clsPolyCoeff p t (z₁ + z₂) = clsPolyCoeff p t z₁ + clsPolyCoeff p t z₂ := by
    ext i
    simp only [clsPolyCoeff_def, hols, dotProduct_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [constrainedLeastSquaresPoly_def, hcls, Pi.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of `Polynomial.constrainedLeastSquaresPoly` in `z`. -/
theorem constrainedLeastSquaresPoly_smul {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ) (c : ℝ)
    (z : Fin (m + 1) → ℝ) :
    constrainedLeastSquaresPoly p t (c • z) = c • constrainedLeastSquaresPoly p t z := by
  have hols : olsPolyCoeff p t (c • z) = c • olsPolyCoeff p t z := by
    simp only [olsPolyCoeff_def, Matrix.mulVec_smul]
  have hcls : clsPolyCoeff p t (c • z) = c • clsPolyCoeff p t z := by
    ext i
    simp only [clsPolyCoeff_def, hols, dotProduct_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [constrainedLeastSquaresPoly_def, constrainedLeastSquaresPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcls, Pi.smul_apply, smul_eq_mul, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]

/-! ### Lebesgue stability, `O((b - a)^{p+1})` error bound, and quadratic benchmark -/

/-- Pointwise Lebesgue sum `∑ r, |(constrainedLeastSquaresPoly p t (Function.update 0 r 1)).eval s|`
of the anchor-constrained least-squares operator at `s : ℝ`. -/
noncomputable def clsLebesgueSum {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ) (s : ℝ) : ℝ :=
  ∑ r : Fin (m + 1), |(constrainedLeastSquaresPoly p t (Function.update 0 r 1)).eval s|

/-- Definitional formula for `Polynomial.clsLebesgueSum`. -/
theorem clsLebesgueSum_def {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ) (s : ℝ) :
    clsLebesgueSum p t s =
      ∑ r : Fin (m + 1), |(constrainedLeastSquaresPoly p t (Function.update 0 r 1)).eval s| := by
  rfl

/-- Pointwise evaluation formula for `Polynomial.clsLebesgueSum`. -/
theorem clsLebesgueSum_apply {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ) (s : ℝ) :
    clsLebesgueSum p t s =
      ∑ r : Fin (m + 1), |(constrainedLeastSquaresPoly p t (Function.update 0 r 1)).eval s| := by
  rfl

/-- The pointwise constrained least-squares Lebesgue sum is everywhere nonnegative. -/
theorem clsLebesgueSum_nonneg {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ) (s : ℝ) :
    0 ≤ clsLebesgueSum p t s :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem constrainedLeastSquaresPoly_zero_data {m : ℕ} (p : ℕ) (t : Fin (m + 1) → ℝ) :
    constrainedLeastSquaresPoly p t 0 = 0 := by
  simpa using constrainedLeastSquaresPoly_smul p t 0 0

private theorem constrainedLeastSquaresPoly_finset_sum {m : ℕ} {ι : Type*} (p : ℕ)
    (t : Fin (m + 1) → ℝ) (S : Finset ι) (v : ι → Fin (m + 1) → ℝ) :
    constrainedLeastSquaresPoly p t (∑ j ∈ S, v j) =
      ∑ j ∈ S, constrainedLeastSquaresPoly p t (v j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [constrainedLeastSquaresPoly_zero_data]
  | insert j S hj ih =>
      rw [Finset.sum_insert hj, constrainedLeastSquaresPoly_add, ih, Finset.sum_insert hj]

/-- **Pointwise Lebesgue stability of `Polynomial.constrainedLeastSquaresPoly`**: for every `s : ℝ`
and `z : Fin (m + 1) → ℝ`, `|(constrainedLeastSquaresPoly p t z).eval s|` is bounded by
`clsLebesgueSum p t s * ‖z‖`. -/
theorem abs_eval_constrainedLeastSquaresPoly_le {m : ℕ} (p : ℕ) (t z : Fin (m + 1) → ℝ) (s : ℝ) :
    |(constrainedLeastSquaresPoly p t z).eval s| ≤ clsLebesgueSum p t s * ‖z‖ := by
  have hz_eq : z = ∑ r : Fin (m + 1), z r • Function.update (0 : Fin (m + 1) → ℝ) r 1 := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro r _ hri
      simp [Function.update_of_ne hri.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have heval : (constrainedLeastSquaresPoly p t z).eval s =
      ∑ r : Fin (m + 1),
        z r * (constrainedLeastSquaresPoly p t (Function.update 0 r 1)).eval s := by
    conv_lhs => rw [hz_eq]
    rw [constrainedLeastSquaresPoly_finset_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [constrainedLeastSquaresPoly_smul, Polynomial.eval_smul, smul_eq_mul]
  calc |(constrainedLeastSquaresPoly p t z).eval s|
      = |∑ r : Fin (m + 1),
          z r * (constrainedLeastSquaresPoly p t (Function.update 0 r 1)).eval s| := by rw [heval]
    _ ≤ ∑ r : Fin (m + 1),
          |z r * (constrainedLeastSquaresPoly p t (Function.update 0 r 1)).eval s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin (m + 1),
          |(constrainedLeastSquaresPoly p t (Function.update 0 r 1)).eval s| * |z r| := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, mul_comm]
    _ ≤ ∑ r : Fin (m + 1),
          |(constrainedLeastSquaresPoly p t (Function.update 0 r 1)).eval s| * ‖z‖ := by
        gcongr with r
        simpa [Real.norm_eq_abs] using norm_le_pi_norm z r
    _ = clsLebesgueSum p t s * ‖z‖ := by
        rw [← Finset.sum_mul, clsLebesgueSum_apply]

/-- **Order-`(p + 1)` approximation error bound for anchor-constrained polynomial least squares**:
if `a < b`, `p ≤ m`, `t : Fin (m + 1) → ℝ` has pairwise distinct points in `Set.Icc a b`, and
`f : ℝ → ℝ` is `C^{p+1}` on `Set.Icc a b` with `|f^{(p+1)}| ≤ B` on `Set.Icc a b`, then for every
`s ∈ Set.Icc a b`,
`|f s - (constrainedLeastSquaresPoly p t (fun r ↦ f (t r))).eval s| ≤
  (1 + clsLebesgueSum p t s) * (B / (p + 1)!) * (b - a) ^ (p + 1)`. -/
theorem abs_sub_eval_constrainedLeastSquaresPoly_le {m p : ℕ} {a b B : ℝ} (hab : a < b)
    (hp : p ≤ m) {t : Fin (m + 1) → ℝ} (ht : Function.Injective t)
    (ht_mem : ∀ r, t r ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (p + 1) f (Set.Icc a b))
    (hB : ∀ u ∈ Set.Icc a b, |iteratedDerivWithin (p + 1) f (Set.Icc a b) u| ≤ B)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    |f s - (constrainedLeastSquaresPoly p t (fun r ↦ f (t r))).eval s| ≤
      (1 + clsLebesgueSum p t s) * (B / ((p + 1).factorial : ℝ)) * (b - a) ^ (p + 1) := by
  have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans (hB a (Set.left_mem_Icc.mpr hab.le))
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab.le
  let E : ℝ := (B / ((p + 1).factorial : ℝ)) * (b - a) ^ (p + 1)
  have hE_nonneg : 0 ≤ E := by positivity
  let ξ : Fin (p + 1) → ℝ := fun j ↦ t (Fin.castLE (Nat.succ_le_succ hp) j)
  have hξ_inj : Function.Injective ξ := ht.comp (Fin.castLE_injective _)
  have hξm : ∀ j, ξ j ∈ Set.Icc a b := fun j ↦ ht_mem _
  let L : ℝ[X] := Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j))
  have hL_deg : L ∈ Polynomial.degreeLE ℝ p := by
    have hlt : L.degree < (Finset.univ : Finset (Fin (p + 1))).card :=
      Lagrange.degree_interpolate_lt _ hξ_inj.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    refine Polynomial.mem_degreeLE.mpr ?_
    rcases eq_or_ne L 0 with hL0 | hL0
    · simp [hL0]
    · rw [Polynomial.degree_eq_natDegree hL0] at hlt ⊢
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt))
  have herr : ∀ x ∈ Set.Icc a b, |f x - L.eval x| ≤ E := fun x hx ↦ by
    obtain ⟨ζ, hζ_mem, hζ_eq⟩ :=
      Lagrange.exists_eval_sub_interpolate_eq hab hξ_inj hξm hf hx
    have hfac_pos : (0 : ℝ) < ((p + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hζ_eq, abs_mul, abs_div, abs_of_pos hfac_pos, Finset.abs_prod]
    have hprod : ∏ j : Fin (p + 1), |x - ξ j| ≤ (b - a) ^ (p + 1) := by
      calc ∏ j : Fin (p + 1), |x - ξ j|
          ≤ ∏ j : Fin (p + 1), (b - a) := by
            gcongr with j
            refine abs_le.mpr ⟨?_, ?_⟩
            · linarith [hx.1, (hξm j).2]
            · linarith [hx.2, (hξm j).1]
        _ = (b - a) ^ (p + 1) := by simp
    dsimp only [E]
    gcongr
    exact hB ζ hζ_mem
  let e : Fin (m + 1) → ℝ := fun r ↦ f (t r) - L.eval (t r)
  have hf_decomp : (fun r ↦ f (t r)) = (fun r ↦ L.eval (t r)) + e := by
    ext r
    simp [e]
  have hCLS_decomp :
      (constrainedLeastSquaresPoly p t (fun r ↦ f (t r))).eval s =
        L.eval s + (constrainedLeastSquaresPoly p t e).eval s := by
    rw [hf_decomp, constrainedLeastSquaresPoly_add,
      constrainedLeastSquaresPoly_reproduce hp ht hL_deg, Polynomial.eval_add]
  have he_norm : ‖e‖ ≤ E :=
    (pi_norm_le_iff_of_nonneg hE_nonneg).mpr fun r ↦ by
      simpa [Real.norm_eq_abs, e] using herr (t r) (ht_mem r)
  have hCLS_e : |(constrainedLeastSquaresPoly p t e).eval s| ≤ clsLebesgueSum p t s * E :=
    (abs_eval_constrainedLeastSquaresPoly_le p t e s).trans
      (mul_le_mul_of_nonneg_left he_norm (clsLebesgueSum_nonneg p t s))
  have hsub :
      f s - (constrainedLeastSquaresPoly p t (fun r ↦ f (t r))).eval s =
        (f s - L.eval s) - (constrainedLeastSquaresPoly p t e).eval s := by
    rw [hCLS_decomp]
    ring
  calc |f s - (constrainedLeastSquaresPoly p t (fun r ↦ f (t r))).eval s|
      = |(f s - L.eval s) - (constrainedLeastSquaresPoly p t e).eval s| := by rw [hsub]
    _ ≤ |f s - L.eval s| + |(constrainedLeastSquaresPoly p t e).eval s| := abs_sub _ _
    _ ≤ E + clsLebesgueSum p t s * E := add_le_add (herr s hs) hCLS_e
    _ = (1 + clsLebesgueSum p t s) * (B / ((p + 1).factorial : ℝ)) * (b - a) ^ (p + 1) := by
        ring

/-- **Concrete non-degenerate quadratic benchmark**: on the three-point backward grid `![0, -1, -2]`
with quadratic nodal values `![0, 1, 4]`, the unique anchor-constrained degree-`1` least-squares
polynomial is `-9 / 5 * X`. -/
theorem constrainedLeastSquaresPoly_one_three_points :
    constrainedLeastSquaresPoly 1 ![0, -1, -2] ![0, 1, 4] =
      Polynomial.C (-9 / 5 : ℝ) * Polynomial.X := by
  have ht_inj : Function.Injective (![0, -1, -2] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  symm
  rw [← isConstrainedLeastSquaresPoly_iff_eq (by omega : 1 ≤ 2) ht_inj]
  have hP₀_deg : Polynomial.C (-9 / 5 : ℝ) * Polynomial.X ∈ Polynomial.degreeLE ℝ 1 := by
    refine Polynomial.mem_degreeLE.mpr ?_
    simp
  refine ⟨hP₀_deg, by simp, fun Q hQ_deg hQ_anc ↦ ?_⟩
  have hQ_eq : Q = polyOfCoeff (fun i : Fin 2 ↦ Q.coeff (i : ℕ)) :=
    eq_polyOfCoeff_of_mem_degreeLE hQ_deg
  have hQ_eval_all : ∀ x : ℝ, Q.eval x = Q.coeff 0 + Q.coeff 1 * x := fun x ↦ by
    conv_lhs => rw [hQ_eq]
    rw [eval_polyOfCoeff, dotProduct, Fin.sum_univ_two]
    simp only [anchorBasisVec_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
    ring
  have hQ0 : Q.coeff 0 = 0 := by
    have h0 := hQ_anc
    rw [hQ_eval_all] at h0
    simpa using h0
  let t : Fin 3 → ℝ := ![0, -1, -2]
  let z : Fin 3 → ℝ := ![0, 1, 4]
  have ht0 : t 0 = 0 := rfl
  have ht1 : t 1 = -1 := rfl
  have ht2 : t 2 = -2 := rfl
  have hz0 : z 0 = 0 := rfl
  have hz1 : z 1 = 1 := rfl
  have hz2 : z 2 = 4 := rfl
  change discreteSqLoss t z (Polynomial.C (-9 / 5 : ℝ) * Polynomial.X) ≤ discreteSqLoss t z Q
  rw [discreteSqLoss_def, discreteSqLoss_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hQ_eval_all, hQ0, zero_add,
    ht0, ht1, ht2, hz0, hz1, hz2]
  have hsq : 0 ≤ 5 * (Q.coeff 1 + 9 / 5) ^ 2 := by positivity
  nlinarith

end Polynomial
