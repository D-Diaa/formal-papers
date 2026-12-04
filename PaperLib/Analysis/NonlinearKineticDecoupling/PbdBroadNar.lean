module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ScaleIteration

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Broad–Narrow Dichotomy, Determinant Stability, and Cap Bernstein Bounds

This module provides the geometric and analytic inputs for the Bourgain–Guth broad–narrow
induction on scales:

1. **Broad–narrow scale and determinant stability** (`broadScale`, `det_perturb_of_broadScale`):
   choosing `K = K₀ * max K₀ (4 * d! * d * K₀^d)` ensures `K₀ ∣ K`, `K₀² ≤ K`, and that
   `K₀^{-d}`-transversality of cap corners propagates to `(1/2) K₀^{-d}`-transversality across
   entire scale-`K` caps via Leibniz expansion.
2. **Broad–narrow dichotomy** (`broad_or_narrow_dichotomy`, `broad_or_narrow_caps`):
   elementary greedy Gram–Schmidt induction showing that any nonempty finite set of vectors in
   `ℝ^d` either contains a `(d + 1)`-tuple spanning a `d`-simplex of determinant `≥ δ^d` or lies
   in a `δ`-neighborhood of an affine hyperplane.
3. **Isotropic `K`-cube Bernstein bound** (`capBernsteinConst`, `lpc_cube_le_weightedL2_of_cap`):
   for `f` Fourier-supported in `paraboloidCap d K Ω`, bounds `∫_{B} ‖f‖^p` on any `K`-cube `B`
   by `C(d, E)^{p/2}` times the exact weighted `L²` average entering
   `global_multilinear_decoupling_of_scale`.

## Main declarations

* `MeasureTheory.broadScale`, `MeasureTheory.abs_prod_sub_prod_le_card_mul`,
  `MeasureTheory.abs_det_sub_det_le_factorial_mul`, `MeasureTheory.det_perturb_of_broadScale`.
* `MeasureTheory.broad_or_narrow_dichotomy`, `MeasureTheory.broad_or_narrow_caps`.
* `MeasureTheory.capBernsteinConst`, `MeasureTheory.capBernsteinConst_ne_top`,
  `MeasureTheory.norm_half_scale_sub_paraboloidLift_le`,
  `MeasureTheory.lpc_cube_le_weightedL2_of_cap`,
  `MeasureTheory.broad_cube_prod_le_multilinear_term`.
-/

open scoped BigOperators ENNReal NNReal FourierTransform InnerProductSpace Convolution
open MeasureTheory Set Filter

namespace MeasureTheory

@[expose] public section

/-! ### Broad–narrow scale and determinant perturbation -/

section BroadScaleAndDet

/-- Broad–narrow scale `K = K₀ * max K₀ (4 * d! * d * K₀^d)` divisible by `K₀`. -/
def broadScale (d K₀ : ℕ) : ℕ :=
  K₀ * max K₀ (4 * Nat.factorial d * d * K₀ ^ d)

/-- Definitional unfolding of `broadScale d K₀`. -/
lemma broadScale_def (d K₀ : ℕ) :
    broadScale d K₀ = K₀ * max K₀ (4 * Nat.factorial d * d * K₀ ^ d) := rfl

/-- The coarse scale `K₀` divides `broadScale d K₀`. -/
lemma dvd_broadScale (d K₀ : ℕ) : K₀ ∣ broadScale d K₀ :=
  dvd_mul_right K₀ _

/-- Positivity of `broadScale d K₀` whenever `1 ≤ K₀`. -/
lemma broadScale_pos {d K₀ : ℕ} (hK₀ : 1 ≤ K₀) : 1 ≤ broadScale d K₀ :=
  Nat.mul_pos hK₀ (lt_of_lt_of_le hK₀ (le_max_left _ _))

/-- Quadratic lower bound `K₀ ^ 2 ≤ broadScale d K₀`. -/
lemma sq_le_broadScale (d K₀ : ℕ) : K₀ ^ 2 ≤ broadScale d K₀ := by
  rw [sq, broadScale_def]
  exact Nat.mul_le_mul_left K₀ (le_max_left _ _)

/-- Lower bound `3 ≤ broadScale d K₀` whenever `3 ≤ K₀`. -/
lemma three_le_broadScale (d : ℕ) {K₀ : ℕ} (hK₀ : 3 ≤ K₀) : 3 ≤ broadScale d K₀ := by
  have hsq := sq_le_broadScale d K₀
  have h1 : 3 ≤ K₀ ^ 2 := by nlinarith
  exact h1.trans hsq

/-- Factorial-degree lower bound `4 * d! * d * K₀ ^ d ≤ broadScale d K₀` for `1 ≤ K₀`. -/
lemma four_mul_factorial_le_broadScale {d K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    4 * Nat.factorial d * d * K₀ ^ d ≤ broadScale d K₀ := by
  rw [broadScale_def]
  calc 4 * Nat.factorial d * d * K₀ ^ d
      = 1 * (4 * Nat.factorial d * d * K₀ ^ d) := (one_mul _).symm
    _ ≤ K₀ * max K₀ (4 * Nat.factorial d * d * K₀ ^ d) :=
        Nat.mul_le_mul hK₀ (le_max_right _ _)

/-- The quotient `broadScale d K₀ / K₀` is at least `1` whenever `1 ≤ K₀`. -/
lemma broadScale_div_pos {d K₀ : ℕ} (hK₀ : 1 ≤ K₀) : 1 ≤ broadScale d K₀ / K₀ := by
  rw [broadScale_def, Nat.mul_div_cancel_left _ hK₀]
  exact hK₀.trans (le_max_left _ _)

/-- Exact factorization `K₀ * (broadScale d K₀ / K₀) = broadScale d K₀`. -/
lemma mul_broadScale_div (d K₀ : ℕ) : K₀ * (broadScale d K₀ / K₀) = broadScale d K₀ :=
  Nat.mul_div_cancel' (dvd_broadScale d K₀)

/-- Telescoping product perturbation bound for factors in `[-1, 1]`. -/
lemma abs_prod_sub_prod_le_card_mul {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) (hdiff : ∀ i ∈ s, |b i - a i| ≤ δ) :
    |∏ i ∈ s, b i - ∏ i ∈ s, a i| ≤ (s.card : ℝ) * δ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hsplit : b x * ∏ i ∈ s, b i - a x * ∏ i ∈ s, a i =
        (b x - a x) * ∏ i ∈ s, b i + a x * (∏ i ∈ s, b i - ∏ i ∈ s, a i) := by ring
    rw [hsplit]
    have hpb : |∏ i ∈ s, b i| ≤ 1 := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |b i| ≤ ∏ _i ∈ s, (1 : ℝ) := by
            gcongr with i hi
            exact hb i (Finset.mem_insert_of_mem hi)
        _ = 1 := Finset.prod_const_one
    have hih := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi))
    have h1 : |(b x - a x) * ∏ i ∈ s, b i| ≤ δ := by
      rw [abs_mul]
      calc |b x - a x| * |∏ i ∈ s, b i|
          ≤ δ * 1 := mul_le_mul (hdiff x (Finset.mem_insert_self x s)) hpb (abs_nonneg _) hδ
        _ = δ := mul_one δ
    have h2 : |a x * (∏ i ∈ s, b i - ∏ i ∈ s, a i)| ≤ (s.card : ℝ) * δ := by
      rw [abs_mul]
      calc |a x| * |∏ i ∈ s, b i - ∏ i ∈ s, a i|
          ≤ 1 * ((s.card : ℝ) * δ) :=
            mul_le_mul (ha x (Finset.mem_insert_self x s)) hih (abs_nonneg _) zero_le_one
        _ = (s.card : ℝ) * δ := one_mul _
    calc |(b x - a x) * ∏ i ∈ s, b i + a x * (∏ i ∈ s, b i - ∏ i ∈ s, a i)|
        ≤ |(b x - a x) * ∏ i ∈ s, b i| + |a x * (∏ i ∈ s, b i - ∏ i ∈ s, a i)| := abs_add_le _ _
      _ ≤ δ + (s.card : ℝ) * δ := add_le_add h1 h2
      _ = ((s.card + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- Determinant perturbation bound for `d × d` matrices with entries in `[-1, 1]`. -/
lemma abs_det_sub_det_le_factorial_mul {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hA : ∀ i j, |A i j| ≤ 1) (hB : ∀ i j, |B i j| ≤ 1)
    (hdiff : ∀ i j, |B i j - A i j| ≤ δ) :
    |B.det - A.det| ≤ (Nat.factorial d : ℝ) * (d : ℝ) * δ := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      |Equiv.Perm.sign σ • ∏ i : Fin d, B (σ i) i -
          Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i| ≤ (d : ℝ) * δ := by
    intro σ
    rw [← smul_sub]
    have habs_sign : ∀ r : ℝ, |Equiv.Perm.sign σ • r| = |r| := fun r ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [habs_sign]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      abs_prod_sub_prod_le_card_mul (Finset.univ : Finset (Fin d)) hδ
        (fun i _ ↦ hA (σ i) i) (fun i _ ↦ hB (σ i) i) (fun i _ ↦ hdiff (σ i) i)
  calc |∑ σ : Equiv.Perm (Fin d),
          (Equiv.Perm.sign σ • ∏ i : Fin d, B (σ i) i -
            Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin d),
          |Equiv.Perm.sign σ • ∏ i : Fin d, B (σ i) i -
            Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (d : ℝ) * δ := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (Nat.factorial d : ℝ) * (d : ℝ) * δ := by
        simp [Fintype.card_perm, mul_assoc]

/-- **Determinant perturbation at `broadScale`**: if the lower corners of `d + 1` scale-`K` caps
(`K = broadScale d K₀`) have determinant `≥ K₀^{-d}`, then any choice of points inside those caps
has determinant `≥ (1/2) K₀^{-d}`. -/
theorem det_perturb_of_broadScale {d K₀ : ℕ} (hd : 1 ≤ d) (hK₀ : 1 ≤ K₀)
    (Ω : Fin (d + 1) → Fin d → Fin (broadScale d K₀))
    (hdet : ((K₀ : ℝ) ^ d)⁻¹ ≤
      |Matrix.det (fun i j : Fin d ↦ gridCapCenter (Ω j.succ) i - gridCapCenter (Ω 0) i)|)
    (u : Fin (d + 1) → Fin d → ℝ)
    (hu : ∀ j i, ((Ω j i : ℕ) : ℝ) / (broadScale d K₀ : ℝ) ≤ u j i ∧
      u j i ≤ (((Ω j i : ℕ) + 1 : ℕ) : ℝ) / (broadScale d K₀ : ℝ)) :
    ((K₀ : ℝ) ^ d)⁻¹ / 2 ≤
      |Matrix.det (fun i j : Fin d ↦ u j.succ i - u 0 i)| := by
  let K : ℕ := broadScale d K₀
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (broadScale_pos hK₀)
  have hK₀pos : (0 : ℝ) < K₀ := Nat.cast_pos.2 hK₀
  let A : Matrix (Fin d) (Fin d) ℝ :=
    fun i j ↦ gridCapCenter (Ω j.succ) i - gridCapCenter (Ω 0) i
  let B : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ u j.succ i - u 0 i
  have hgrid_unit : ∀ (j : Fin (d + 1)) (i : Fin d),
      0 ≤ gridCapCenter (Ω j) i ∧ gridCapCenter (Ω j) i ≤ 1 := fun j i ↦ by
    rw [gridCapCenter_apply]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hKpos.le, (div_le_one hKpos).2 ?_⟩
    exact_mod_cast (Ω j i).isLt.le
  have hu_unit : ∀ (j : Fin (d + 1)) (i : Fin d), 0 ≤ u j i ∧ u j i ≤ 1 := fun j i ↦ by
    have h1 := (hu j i).1
    have h2 := (hu j i).2
    have hlo : (0 : ℝ) ≤ ((Ω j i : ℕ) : ℝ) / (K : ℝ) := div_nonneg (Nat.cast_nonneg _) hKpos.le
    have hhi : (((Ω j i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
      rw [div_le_one hKpos]
      exact_mod_cast (Ω j i).isLt
    exact ⟨hlo.trans h1, h2.trans hhi⟩
  have hA : ∀ i j, |A i j| ≤ 1 := fun i j ↦ by
    have h1 := hgrid_unit j.succ i
    have h2 := hgrid_unit 0 i
    rw [abs_le]; constructor <;> linarith
  have hB : ∀ i j, |B i j| ≤ 1 := fun i j ↦ by
    have h1 := hu_unit j.succ i
    have h2 := hu_unit 0 i
    rw [abs_le]; constructor <;> linarith
  have hdiff : ∀ i j, |B i j - A i j| ≤ 2 * (K : ℝ)⁻¹ := fun i j ↦ by
    have hpt : ∀ (m : Fin (d + 1)), |u m i - gridCapCenter (Ω m) i| ≤ (K : ℝ)⁻¹ := fun m ↦ by
      have hm := hu m i
      rw [gridCapCenter_apply]
      have hhi : (((Ω m i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ) =
          ((Ω m i : ℕ) : ℝ) / (K : ℝ) + (K : ℝ)⁻¹ := by
        push_cast; rw [add_div, one_div]
      rw [hhi] at hm
      rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
    have hrew : B i j - A i j =
        (u j.succ i - gridCapCenter (Ω j.succ) i) - (u 0 i - gridCapCenter (Ω 0) i) := by
      simp only [A, B]; ring
    rw [hrew]
    calc |(u j.succ i - gridCapCenter (Ω j.succ) i) - (u 0 i - gridCapCenter (Ω 0) i)|
        ≤ |u j.succ i - gridCapCenter (Ω j.succ) i| + |u 0 i - gridCapCenter (Ω 0) i| :=
          abs_sub _ _
      _ ≤ (K : ℝ)⁻¹ + (K : ℝ)⁻¹ := add_le_add (hpt j.succ) (hpt 0)
      _ = 2 * (K : ℝ)⁻¹ := by ring
  have hpert := abs_det_sub_det_le_factorial_mul (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ)⁻¹)
    hA hB hdiff
  have hK_big : (4 * (Nat.factorial d : ℝ) * (d : ℝ) * (K₀ : ℝ) ^ d) ≤ (K : ℝ) := by
    exact_mod_cast four_mul_factorial_le_broadScale (d := d) hK₀
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hden_pos : (0 : ℝ) < 4 * (Nat.factorial d : ℝ) * (d : ℝ) * (K₀ : ℝ) ^ d := by positivity
  have herr_le : (Nat.factorial d : ℝ) * (d : ℝ) * (2 * (K : ℝ)⁻¹) ≤ ((K₀ : ℝ) ^ d)⁻¹ / 2 := by
    have hinv : (K : ℝ)⁻¹ ≤ (4 * (Nat.factorial d : ℝ) * (d : ℝ) * (K₀ : ℝ) ^ d)⁻¹ :=
      inv_anti₀ hden_pos hK_big
    calc (Nat.factorial d : ℝ) * (d : ℝ) * (2 * (K : ℝ)⁻¹)
        ≤ (Nat.factorial d : ℝ) * (d : ℝ) *
            (2 * (4 * (Nat.factorial d : ℝ) * (d : ℝ) * (K₀ : ℝ) ^ d)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv zero_le_two) (by positivity)
      _ = ((K₀ : ℝ) ^ d)⁻¹ / 2 := by
          field_simp [hfac_pos.ne', hd_pos.ne', (pow_pos hK₀pos d).ne']
          ring
  have htri : |A.det| - |B.det| ≤ |B.det - A.det| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub A.det B.det
  linarith [hdet, hpert, herr_le, htri]

end BroadScaleAndDet

/-! ### Greedy Gram–Schmidt broad–narrow dichotomy -/

section BroadNarrowDichotomy

/-- Partial greedy Gram–Schmidt induction step for `m ≤ d` vectors in `ℝ^d`. -/
private lemma broad_or_narrow_aux {d : ℕ} {α : Type*} (S : Finset α)
    (w : α → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ m : ℕ, m ≤ d →
      (∃ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 ∧ ∀ a ∈ S, |⟪w a, n⟫_ℝ| ≤ δ) ∨
      (∃ (b : Fin m → α) (e : Fin m → EuclideanSpace ℝ (Fin d)) (R : Matrix (Fin m) (Fin m) ℝ),
        (∀ j, b j ∈ S) ∧
        (∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) ∧
        R.IsUpperTriangular ∧
        (∀ j, δ ≤ |R j j|) ∧
        (∀ j, w (b j) = ∑ k : Fin m, R k j • e k))
  | 0, _ => Or.inr ⟨Fin.elim0, Fin.elim0, fun i _ ↦ Fin.elim0 i,
      fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | m + 1, hm1 => by
    have hm : m ≤ d := (Nat.le_succ m).trans hm1
    rcases broad_or_narrow_aux S w hδ m hm with hnarrow | ⟨b, e, R, hb, he, htri, hdiag, hrep⟩
    · exact Or.inl hnarrow
    let res : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ x - ∑ k : Fin m, ⟪x, e k⟫_ℝ • e k
    have hres_orth : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin m), ⟪res x, e i⟫_ℝ = 0 := by
      intro x i
      simp only [res, inner_sub_left, sum_inner, real_inner_smul_left]
      have hsum : ∑ k : Fin m, ⟪x, e k⟫_ℝ * ⟪e k, e i⟫_ℝ = ⟪x, e i⟫_ℝ := by
        simp_rw [he]
        simp
      rw [hsum, sub_self]
    have hres_norm_sq : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖res x‖ ^ 2 = ‖x‖ ^ 2 - ∑ k : Fin m, ⟪x, e k⟫_ℝ ^ 2 := by
      intro x
      have h1 : ⟪res x, res x⟫_ℝ = ⟪res x, x⟫_ℝ := by
        conv_lhs => arg 2; simp only [res]
        rw [inner_sub_right, inner_sum]
        have h0 : ∑ k : Fin m, ⟪res x, ⟪x, e k⟫_ℝ • e k⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [real_inner_smul_right, hres_orth x k, mul_zero]
        rw [h0, sub_zero]
      rw [← real_inner_self_eq_norm_sq, h1]
      simp only [res, inner_sub_left, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (e k) x, sq]
    by_cases hex : ∃ a ∈ S, δ < ‖res (w a)‖
    · -- Broad step: append normalized residual `e_new`
      obtain ⟨a₀, ha₀, hgt⟩ := hex
      right
      let r : ℝ := ‖res (w a₀)‖
      have hr : 0 < r := hδ.trans hgt
      let e_new : EuclideanSpace ℝ (Fin d) := r⁻¹ • res (w a₀)
      have he_new_norm : ‖e_new‖ = 1 := by
        simp only [e_new, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
        exact inv_mul_cancel₀ hr.ne'
      have he_new_self : ⟪e_new, e_new⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, he_new_norm, one_pow]
      have he_new_orth : ∀ k : Fin m, ⟪e_new, e k⟫_ℝ = 0 := fun k ↦ by
        simp only [e_new, real_inner_smul_left, hres_orth (w a₀) k, mul_zero]
      let b' : Fin (m + 1) → α := Fin.lastCases a₀ b
      let e' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.lastCases e_new e
      let R' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j ↦
        Fin.lastCases
          (Fin.lastCases r (fun _ ↦ (0 : ℝ)) j)
          (fun i' ↦ Fin.lastCases ⟪w a₀, e i'⟫_ℝ (fun j' ↦ R i' j') j)
          i
      refine ⟨b', e', R', ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases (by simp [b', ha₀]) (fun j' ↦ by simp [b', hb j']) j
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [e', he_new_norm]
        · simp [e', he_new_orth j', (Fin.castSucc_ne_last j').symm]
        · rw [real_inner_comm]; simp [e', he_new_orth i', Fin.castSucc_ne_last i']
        · simp only [e', Fin.lastCases_castSucc, he i' j', Fin.castSucc_inj]
      · intro i j hij
        refine Fin.lastCases (fun hlt ↦ ?_) (fun i' hlt ↦ ?_) i hij
        · refine Fin.lastCases (fun h ↦ (lt_irrefl _ h).elim) (fun j' _ ↦ ?_) j hlt
          simp [R']
        · refine Fin.lastCases (fun h ↦ ?_) (fun j' h ↦ ?_) j hlt
          · exact ((Fin.castSucc_lt_last i').not_gt h).elim
          · simp only [R', Fin.lastCases_castSucc]
            exact htri (Fin.castSucc_lt_castSucc_iff.1 h)
      · intro j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [R', Fin.lastCases_last, abs_of_pos hr]
          exact hgt.le
        · simp only [R', Fin.lastCases_castSucc]
          exact hdiag j'
      · intro j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · rw [Fin.sum_univ_castSucc]
          simp only [b', R', e', Fin.lastCases_last, Fin.lastCases_castSucc]
          have hsc : r • e_new = res (w a₀) := by
            simp only [e_new, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
          rw [hsc]
          simp only [res, add_sub_cancel]
        · rw [Fin.sum_univ_castSucc]
          simp only [b', R', e', Fin.lastCases_castSucc, Fin.lastCases_last, zero_smul, add_zero]
          exact hrep j'
    · -- Narrow step: all residuals are `≤ δ`, and trace identity yields unit `n ⊥ e_k`
      push Not at hex
      left
      have htrace : ∑ l : Fin d, ‖res (EuclideanSpace.single l (1 : ℝ))‖ ^ 2 =
          (d : ℝ) - (m : ℝ) := by
        simp_rw [hres_norm_sq]
        rw [Finset.sum_sub_distrib]
        have h1 : ∑ l : Fin d, ‖EuclideanSpace.single l (1 : ℝ)‖ ^ 2 = (d : ℝ) := by
          simp [PiLp.norm_single]
        have h2 : ∑ l : Fin d, ∑ k : Fin m,
            ⟪EuclideanSpace.single l (1 : ℝ), e k⟫_ℝ ^ 2 = (m : ℝ) := by
          rw [Finset.sum_comm]
          have hk : ∀ k : Fin m,
              ∑ l : Fin d, ⟪EuclideanSpace.single l (1 : ℝ), e k⟫_ℝ ^ 2 = 1 := fun k ↦ by
            have hcoord : ∀ l : Fin d, ⟪EuclideanSpace.single l (1 : ℝ), e k⟫_ℝ = e k l :=
              fun l ↦ by
                rw [real_inner_comm]
                simp [EuclideanSpace.inner_single_right]
            simp_rw [hcoord]
            have hnsq : ∑ l : Fin d, (e k l) ^ 2 = ‖e k‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp [Real.norm_eq_abs, sq_abs]
            have hek : ‖e k‖ ^ 2 = 1 := by
              have h0 := he k k
              rw [real_inner_self_eq_norm_sq] at h0
              simpa using h0
            rw [hnsq, hek]
          simp [hk]
        rw [h1, h2]
      have hpos_sum : 0 < ∑ l : Fin d, ‖res (EuclideanSpace.single l (1 : ℝ))‖ ^ 2 := by
        rw [htrace]
        have hlt : (m : ℝ) < (d : ℝ) := by exact_mod_cast (show m < d by omega)
        linarith
      have hex_l : ∃ l : Fin d, 0 < ‖res (EuclideanSpace.single l (1 : ℝ))‖ ^ 2 := by
        by_contra hall
        push Not at hall
        have hle : ∑ l : Fin d, ‖res (EuclideanSpace.single l (1 : ℝ))‖ ^ 2 ≤ 0 :=
          Finset.sum_nonpos fun l _ ↦ hall l
        linarith
      obtain ⟨l, hl⟩ := hex_l
      let u := res (EuclideanSpace.single l (1 : ℝ))
      have hu_pos : 0 < ‖u‖ := by
        by_contra hle
        push Not at hle
        have h0 : ‖u‖ = 0 := le_antisymm hle (norm_nonneg u)
        simp only [u] at h0
        rw [h0, sq, mul_zero] at hl
        exact lt_irrefl 0 hl
      let n : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
      have hn_norm : ‖n‖ = 1 := by
        simp only [n, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos]
        exact inv_mul_cancel₀ hu_pos.ne'
      have hn_orth : ∀ k : Fin m, ⟪e k, n⟫_ℝ = 0 := fun k ↦ by
        rw [real_inner_comm]
        simp only [n, u, real_inner_smul_left, hres_orth _ k, mul_zero]
      refine ⟨n, hn_norm, fun a ha ↦ ?_⟩
      have hinner_eq : ⟪w a, n⟫_ℝ = ⟪res (w a), n⟫_ℝ := by
        have hdecomp : w a = res (w a) + ∑ k : Fin m, ⟪w a, e k⟫_ℝ • e k := by
          simp only [res, sub_add_cancel]
        conv_lhs => rw [hdecomp]
        rw [inner_add_left, sum_inner]
        have h0 : ∑ k : Fin m, ⟪⟪w a, e k⟫_ℝ • e k, n⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [real_inner_smul_left, hn_orth k, mul_zero]
        rw [h0, add_zero]
      rw [hinner_eq]
      calc |⟪res (w a), n⟫_ℝ|
          ≤ ‖res (w a)‖ * ‖n‖ := abs_real_inner_le_norm _ _
        _ = ‖res (w a)‖ := by rw [hn_norm, mul_one]
        _ ≤ δ := hex a ha

/-- **Broad–narrow dichotomy** in `ℝ^d`: any nonempty finite set `S` of vectors either contains a
`(d + 1)`-tuple with simplex determinant `≥ δ^d`, or lies within distance `δ` of an affine
hyperplane through some point of `S`. -/
theorem broad_or_narrow_dichotomy {d : ℕ} {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (v : α → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    (∃ a : Fin (d + 1) → α, (∀ j, a j ∈ S) ∧
      δ ^ d ≤ |Matrix.det (fun i j : Fin d ↦ v (a j.succ) i - v (a 0) i)|) ∨
    (∃ a₀ ∈ S, ∃ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 ∧
      ∀ a ∈ S, |⟪v a - v a₀, n⟫_ℝ| ≤ δ) := by
  obtain ⟨a₀, ha₀⟩ := hS
  let w : α → EuclideanSpace ℝ (Fin d) := fun a ↦ v a - v a₀
  rcases broad_or_narrow_aux S w hδ d le_rfl with
      ⟨n, hn, hbd⟩ | ⟨b, e, R, hb, he, htri, hdiag, hrep⟩
  · exact Or.inr ⟨a₀, ha₀, n, hn, hbd⟩
  · left
    let a : Fin (d + 1) → α := Fin.cons a₀ b
    have ha : ∀ j : Fin (d + 1), a j ∈ S := Fin.cases ha₀ hb
    let M : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j ↦ v (a j.succ) i - v (a 0) i
    let E : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k ↦ e k i
    have hMER : M = E * R := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [M, E, Matrix.of_apply, a, Fin.cons_succ, Fin.cons_zero]
      have hcoord : v (b j) i - v a₀ i = (w (b j)) i := rfl
      rw [hcoord, hrep j]
      have hproj : (∑ k : Fin d, R k j • e k) i = ∑ k : Fin d, R k j * e k i := by
        simp [smul_eq_mul]
      rw [hproj]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hEtE : E.transpose * E = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext k₁ k₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply, E, Matrix.of_apply]
      have hdot : ∑ i : Fin d, e k₁ i * e k₂ i = ⟪e k₁, e k₂⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hdot, he k₁ k₂]
    have hE_det : |E.det| = 1 := by
      have hsq : E.det ^ 2 = 1 := by
        calc E.det ^ 2 = E.transpose.det * E.det := by rw [Matrix.det_transpose, sq]
          _ = (E.transpose * E).det := (Matrix.det_mul E.transpose E).symm
          _ = 1 := by rw [hEtE, Matrix.det_one]
      have h1 : |E.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsq, one_pow]
      exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 h1
    have hR_det : δ ^ d ≤ |R.det| := by
      rw [Matrix.det_of_isUpperTriangular htri, Finset.abs_prod]
      calc δ ^ d = ∏ _j : Fin d, δ := by simp
        _ ≤ ∏ j : Fin d, |R j j| := by
            gcongr with j _
            exact hdiag j
    refine ⟨a, ha, ?_⟩
    change δ ^ d ≤ |M.det|
    rw [hMER, Matrix.det_mul, abs_mul, hE_det, one_mul]
    exact hR_det

/-- **Broad–narrow dichotomy for `broadScale` caps**: any nonempty set `S` of scale-`K` caps
(`K = broadScale d K₀`) either contains a `(1/2) K₀^{-d}`-transverse `(d + 1)`-tuple across full
caps, or lies within a `K₀⁻¹`-slab around a unit-normal hyperplane through a point `x₀ ∈ [0, 1]^d`.
-/
theorem broad_or_narrow_caps {d K₀ : ℕ} (hd : 1 ≤ d) (hK₀ : 1 ≤ K₀)
    (S : Finset (Fin d → Fin (broadScale d K₀))) (hS : S.Nonempty) :
    (∃ Ω : Fin (d + 1) → Fin d → Fin (broadScale d K₀),
      (∀ j, Ω j ∈ S) ∧
      ∀ u : Fin (d + 1) → Fin d → ℝ,
        (∀ j i, ((Ω j i : ℕ) : ℝ) / (broadScale d K₀ : ℝ) ≤ u j i ∧
          u j i ≤ (((Ω j i : ℕ) + 1 : ℕ) : ℝ) / (broadScale d K₀ : ℝ)) →
        ((K₀ : ℝ) ^ d)⁻¹ / 2 ≤ |Matrix.det (fun i j : Fin d ↦ u j.succ i - u 0 i)|) ∨
    (∃ x₀ : EuclideanSpace ℝ (Fin d), (∀ i, 0 ≤ x₀ i ∧ x₀ i ≤ 1) ∧
      ∃ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 ∧
        ∀ Ω ∈ S, |⟪WithLp.toLp 2 (gridCapCenter Ω) - x₀, n⟫_ℝ| ≤ (K₀ : ℝ)⁻¹) := by
  have hK₀pos : (0 : ℝ) < K₀ := Nat.cast_pos.2 hK₀
  have hKpos : (0 : ℝ) < broadScale d K₀ := Nat.cast_pos.2 (broadScale_pos hK₀)
  let v : (Fin d → Fin (broadScale d K₀)) → EuclideanSpace ℝ (Fin d) :=
    fun Ω ↦ WithLp.toLp 2 (gridCapCenter Ω)
  rcases broad_or_narrow_dichotomy S hS v (inv_pos.2 hK₀pos) with
      ⟨Ω, hΩS, hdet⟩ | ⟨Ω₀, _, n, hn, hslab⟩
  · left
    rw [inv_pow] at hdet
    exact ⟨Ω, hΩS, det_perturb_of_broadScale hd hK₀ Ω hdet⟩
  · right
    refine ⟨v Ω₀, fun i ↦ ?_, n, hn, hslab⟩
    change 0 ≤ gridCapCenter Ω₀ i ∧ gridCapCenter Ω₀ i ≤ 1
    rw [gridCapCenter_apply]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hKpos.le, (div_le_one hKpos).2 ?_⟩
    exact_mod_cast (Ω₀ i).isLt.le

end BroadNarrowDichotomy

/-! ### Isotropic `K`-cube Bernstein bound for paraboloid caps -/

section CapBernstein

/-- Constant for `lpc_cube_le_weightedL2_of_cap`, independent of `K`, `Ω`, `c_B`, `f`, and `p`. -/
noncomputable def capBernsteinConst (d : ℕ) (E : ℝ) : ℝ≥0∞ :=
  capReproConst d E * ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) *
    ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E)

/-- Definitional unfolding of `capBernsteinConst d E`. -/
lemma capBernsteinConst_def (d : ℕ) (E : ℝ) :
    capBernsteinConst d E =
      capReproConst d E * ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) *
        ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) := rfl

/-- Finiteness of `capBernsteinConst d E` when the decay exponent satisfies `d + 1 < 2 * E`. -/
lemma capBernsteinConst_ne_top {d : ℕ} {E : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < 2 * E) :
    capBernsteinConst d E ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (capReproConst_ne_top hE) ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top

/-- Shifting `paraboloidCap d K Ω` by its corner `paraboloidLift (gridCapCenter Ω)` and scaling
isotropically by `K / 2` lands inside `closedBall 0 (d + 2)`. -/
lemma norm_half_scale_sub_paraboloidLift_le {d K : ℕ} (hK : 1 ≤ K) (Ω : Fin d → Fin K)
    {ξ : EuclideanSpace ℝ (Fin (d + 1))} (hξ : ξ ∈ paraboloidCap d K Ω) :
    ‖((K : ℝ) / 2) • (ξ - paraboloidLift (gridCapCenter Ω))‖ ≤ (d : ℝ) + 2 := by
  rw [mem_paraboloidCap_iff] at hξ
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hKge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  let c : Fin d → ℝ := gridCapCenter Ω
  let η : EuclideanSpace ℝ (Fin (d + 1)) := ((K : ℝ) / 2) • (ξ - paraboloidLift c)
  have hc_unit : ∀ i : Fin d, 0 ≤ c i ∧ c i ≤ 1 := fun i ↦ by
    simp only [c, gridCapCenter_apply]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hKpos.le, (div_le_one hKpos).2 ?_⟩
    exact_mod_cast (Ω i).isLt.le
  have hξ_unit : ∀ i : Fin d, 0 ≤ ξ (Fin.castSucc i) ∧ ξ (Fin.castSucc i) ≤ 1 := fun i ↦ by
    have h1 := (hξ.1 i).1
    have h2 := (hξ.1 i).2
    have hlo : (0 : ℝ) ≤ ((Ω i : ℕ) : ℝ) / (K : ℝ) := div_nonneg (Nat.cast_nonneg _) hKpos.le
    have hhi : (((Ω i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
      rw [div_le_one hKpos]
      exact_mod_cast (Ω i).isLt
    exact ⟨hlo.trans h1, h2.le.trans hhi⟩
  have hdiff_i : ∀ i : Fin d, |ξ (Fin.castSucc i) - c i| ≤ (K : ℝ)⁻¹ := fun i ↦ by
    have hi := hξ.1 i
    simp only [c, gridCapCenter_apply]
    have hhi : (((Ω i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ) =
        ((Ω i : ℕ) : ℝ) / (K : ℝ) + (K : ℝ)⁻¹ := by
      push_cast; rw [add_div, one_div]
    rw [hhi] at hi
    rw [abs_le]; constructor <;> linarith [hi.1, hi.2]
  have hη_i : ∀ i : Fin d, |η (Fin.castSucc i)| ≤ 1 / 2 := fun i ↦ by
    simp only [η, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, paraboloidLift_castSucc,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) / 2)]
    calc (K : ℝ) / 2 * |ξ (Fin.castSucc i) - c i|
        ≤ (K : ℝ) / 2 * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (hdiff_i i) (by positivity)
      _ = 1 / 2 := by field_simp [hKpos.ne']
  have hsum_sq_diff : |∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 - ∑ i : Fin d, (c i) ^ 2| ≤
      2 * (d : ℝ) * (K : ℝ)⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin d, ((ξ (Fin.castSucc i)) ^ 2 - (c i) ^ 2)|
        ≤ ∑ i : Fin d, |(ξ (Fin.castSucc i)) ^ 2 - (c i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, 2 * (K : ℝ)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          have hfac : (ξ (Fin.castSucc i)) ^ 2 - (c i) ^ 2 =
              (ξ (Fin.castSucc i) + c i) * (ξ (Fin.castSucc i) - c i) := by ring
          rw [hfac, abs_mul]
          have hadd : |ξ (Fin.castSucc i) + c i| ≤ 2 := by
            rw [abs_of_nonneg (by linarith [(hξ_unit i).1, (hc_unit i).1])]
            linarith [(hξ_unit i).2, (hc_unit i).2]
          exact mul_le_mul hadd (hdiff_i i) (abs_nonneg _) zero_le_two
      _ = 2 * (d : ℝ) * (K : ℝ)⁻¹ := by simp; ring
  have hdiff_last : |ξ (Fin.last d) - ∑ i : Fin d, (c i) ^ 2| ≤
      ((K : ℝ)⁻¹) ^ 2 + 2 * (d : ℝ) * (K : ℝ)⁻¹ := by
    have hsplit : ξ (Fin.last d) - ∑ i : Fin d, (c i) ^ 2 =
        (ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2) +
          (∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 - ∑ i : Fin d, (c i) ^ 2) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hξ.2 hsum_sq_diff)
  have hη_last : |η (Fin.last d)| ≤ (d : ℝ) + 1 / 2 := by
    simp only [η, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, paraboloidLift_last,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) / 2)]
    have hKinv : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hKge1
    calc (K : ℝ) / 2 * |ξ (Fin.last d) - ∑ i : Fin d, (c i) ^ 2|
        ≤ (K : ℝ) / 2 * (((K : ℝ)⁻¹) ^ 2 + 2 * (d : ℝ) * (K : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hdiff_last (by positivity)
      _ = (K : ℝ)⁻¹ / 2 + (d : ℝ) := by field_simp [hKpos.ne']
      _ ≤ 1 / 2 + (d : ℝ) := by linarith
      _ = (d : ℝ) + 1 / 2 := by ring
  change ‖η‖ ≤ (d : ℝ) + 2
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_castSucc]
  have hfirst : ∑ i : Fin d, ‖η (Fin.castSucc i)‖ ^ 2 ≤ (d : ℝ) / 4 := by
    calc ∑ i : Fin d, ‖η (Fin.castSucc i)‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (η (Fin.castSucc i))]) (hη_i i)
      _ = (d : ℝ) / 4 := by simp; ring
  have hlast : ‖η (Fin.last d)‖ ^ 2 ≤ ((d : ℝ) + 1 / 2) ^ 2 := by
    rw [Real.norm_eq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (η (Fin.last d)), Nat.cast_nonneg (α := ℝ) d]) hη_last
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- **Isotropic `K`-cube Bernstein bound**: for `f` Fourier-supported in `paraboloidCap d K Ω`,
the `L^p` integral of `f` on any `K`-cube `euclidCube c_B K` is bounded by `capBernsteinConst`
times the `K`-cube weighted `L²` average entering `global_multilinear_decoupling_of_scale`. -/
theorem lpc_cube_le_weightedL2_of_cap {d K : ℕ} (hK : 1 ≤ K) {E p : ℝ} (hE : 0 ≤ E) (hp : 0 ≤ p)
    (Ω : Fin d → Fin K) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : f ∈ fourierSupportedIn (paraboloidCap d K Ω))
    (c_B : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫⁻ x in euclidCube c_B (K : ℝ), ‖f x‖ₑ ^ p ≤
      capBernsteinConst d E ^ (p / 2) *
        ENNReal.ofReal ((K : ℝ) ^ (d + 1)) *
          (ENNReal.ofReal (((K : ℝ) ^ (d + 1))⁻¹) *
            ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight E c_B (K : ℝ) y) ^ (p / 2) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  let R : ℝ := (K : ℝ) / 2
  have hRpos : 0 < R := by positivity
  let ξ₀ : EuclideanSpace ℝ (Fin (d + 1)) := paraboloidLift (gridCapCenter Ω)
  let D_R : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    diagCLE (fun _ ↦ R) (fun _ ↦ hRpos.ne')
  have hD_apply : ∀ u : EuclideanSpace ℝ (Fin (d + 1)), D_R u = R • u := fun u ↦ by
    ext j; simp [D_R, diagCLE_apply]
  have hD_symm_apply : ∀ y : EuclideanSpace ℝ (Fin (d + 1)), D_R.symm y = R⁻¹ • y := fun y ↦ by
    ext j; simp [D_R, diagCLE_symm_apply]
  have hD_det : D_R.toLinearEquiv.toLinearMap.det = R ^ (d + 1) := by
    simp [D_R, diagCLE_det]
  have hD_map : Measure.map D_R.toHomeomorph.toMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) =
      ENNReal.ofReal ((R ^ (d + 1))⁻¹) • volume := by
    have h := map_cle_volume D_R
    rwa [hD_det, abs_of_pos (pow_pos hRpos (d + 1))] at h
  -- Modulate and rescale `f` into `closedBall 0 (d + 2)`
  let g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun u ↦ 𝐞 ⟪u, (-R) • ξ₀⟫_ℝ • f (D_R u)
  have hchar_cont :
      Continuous (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦ 𝐞 ⟪u, (-R) • ξ₀⟫_ℝ) :=
    Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
  have hg_int : Integrable g volume := by
    have hmem1 : MemLp (f ∘ ⇑D_R.toHomeomorph.toMeasurableEquiv) 1 volume := by
      have hc0 : ENNReal.ofReal ((R ^ (d + 1))⁻¹) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos hRpos (d + 1)))).ne'
      exact (memLp_comp_measurableEquiv_iff_of_map_eq_smul
        D_R.toHomeomorph.toMeasurableEquiv hc0 ENNReal.ofReal_ne_top hD_map).2
        (memLp_one_iff_integrable.2 hf.1)
    rw [← memLp_one_iff_integrable]
    exact hmem1.mono (hchar_cont.aestronglyMeasurable.smul hmem1.aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ by simp [g, Circle.norm_smul])
  have hg_supp : g ∈ fourierSupportedIn
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((d : ℝ) + 2)) := by
    refine ⟨hg_int, fun η hη ↦ ?_⟩
    have hF : 𝓕 g η = (R ^ (d + 1))⁻¹ • 𝓕 f (ξ₀ + R⁻¹ • η) := by
      change 𝓕 (fun u ↦ 𝐞 ⟪u, (-R) • ξ₀⟫_ℝ • (f ∘ D_R) u) η = _
      rw [TauCeti.fourier_fourierChar_smul, D_R.fourier_comp, hD_det,
        abs_of_pos (pow_pos hRpos (d + 1))]
      refine congrArg (fun z ↦ (R ^ (d + 1))⁻¹ • 𝓕 f z) ?_
      rw [diagCLE_symm_adjoint]
      change D_R.symm (η - (-R) • ξ₀) = ξ₀ + R⁻¹ • η
      rw [hD_symm_apply]
      ext j
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [hRpos.ne']
      ring
    rw [hF]
    have hnot : ξ₀ + R⁻¹ • η ∉ paraboloidCap d K Ω := by
      intro hmem
      apply hη
      rw [Metric.mem_closedBall, dist_zero_right]
      have hbd := norm_half_scale_sub_paraboloidLift_le hK Ω hmem
      have heq : ((K : ℝ) / 2) • (ξ₀ + R⁻¹ • η - paraboloidLift (gridCapCenter Ω)) = η := by
        simp only [ξ₀, add_sub_cancel_left]
        change R • (R⁻¹ • η) = η
        rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
      rwa [heq] at hbd
    rw [hf.2 _ hnot, smul_zero]
  -- Reproduce `g =ᵐ g ⋆ unitReproKernel d` and bound `‖g u‖ₑ²`
  have hg_ae : g =ᵐ[volume]
      g ⋆[ContinuousLinearMap.mul ℂ ℂ] (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :=
    ae_eq_convolution_of_fourier_eq_one Metric.isBounded_closedBall hg_supp (unitReproKernel d)
      (fun ξ hξ ↦ fourier_unitReproKernel_eq_one d hξ)
  have hconv_le : ∀ u : EuclideanSpace ℝ (Fin (d + 1)),
      ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) u‖ₑ ^ (2 : ℝ) ≤
        capReproConst d E * ∫⁻ v, ‖g v‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) u 1 v := by
    intro u
    have hC0 : 0 ≤ reproDecayConst d E := zero_le_one.trans (one_le_reproDecayConst d E)
    have hpt1 : ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) u‖ₑ ≤
        ENNReal.ofReal (reproDecayConst d E) * ∫⁻ v, ‖g v‖ₑ * pbdWeight (2 * E) u 1 v := by
      rw [convolution_def]
      calc ‖∫ v, g v * unitReproKernel d (u - v)‖ₑ
          ≤ ∫⁻ v, ‖g v * unitReproKernel d (u - v)‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ v, ENNReal.ofReal (reproDecayConst d E) *
              (‖g v‖ₑ * pbdWeight (2 * E) u 1 v) := by
            refine lintegral_mono fun v ↦ ?_
            rw [eNorm_mul]
            have hψ : ‖unitReproKernel d (u - v)‖ₑ ≤
                ENNReal.ofReal (reproDecayConst d E) * pbdWeight (2 * E) u 1 v := by
              rw [← ofReal_norm, polyWeight_def, ← ENNReal.ofReal_mul hC0, div_one, norm_sub_rev]
              exact ENNReal.ofReal_le_ofReal (norm_unitReproKernel_le d E (u - v))
            calc ‖g v‖ₑ * ‖unitReproKernel d (u - v)‖ₑ
                ≤ ‖g v‖ₑ * (ENNReal.ofReal (reproDecayConst d E) * pbdWeight (2 * E) u 1 v) :=
                  mul_le_mul_right hψ _
              _ = ENNReal.ofReal (reproDecayConst d E) * (‖g v‖ₑ * pbdWeight (2 * E) u 1 v) := by
                  ring
        _ = ENNReal.ofReal (reproDecayConst d E) * ∫⁻ v, ‖g v‖ₑ * pbdWeight (2 * E) u 1 v :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hhold := lintegral_mul_rpow_le (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (r := 2) one_le_two hg_int.aestronglyMeasurable.eNorm
      (measurable_polyWeight (2 * E) u zero_lt_one).aemeasurable
    have hw_int : ∫⁻ v, pbdWeight (2 * E) u 1 v ≤
        ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) * latticeSumConst (d + 1) (2 * E) := by
      simpa using lintegral_polyWeight_le (by linarith : 0 ≤ 2 * E) u zero_lt_one
    calc ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ]
            (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) u‖ₑ ^ (2 : ℝ)
        ≤ (ENNReal.ofReal (reproDecayConst d E) *
            ∫⁻ v, ‖g v‖ₑ * pbdWeight (2 * E) u 1 v) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hpt1 (by norm_num)
      _ = ENNReal.ofReal (reproDecayConst d E) ^ (2 : ℝ) *
            (∫⁻ v, ‖g v‖ₑ * pbdWeight (2 * E) u 1 v) ^ (2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ ≤ ENNReal.ofReal (reproDecayConst d E) ^ (2 : ℝ) *
            ((∫⁻ v, ‖g v‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) u 1 v) *
              (∫⁻ v, pbdWeight (2 * E) u 1 v) ^ ((2 : ℝ) - 1)) :=
          mul_le_mul_right hhold _
      _ ≤ ENNReal.ofReal (reproDecayConst d E) ^ (2 : ℝ) *
            ((∫⁻ v, ‖g v‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) u 1 v) *
              (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) *
                latticeSumConst (d + 1) (2 * E))) := by
          rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
          exact mul_le_mul_right (mul_le_mul_right hw_int _) _
      _ = capReproConst d E * ∫⁻ v, ‖g v‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) u 1 v := by
          change _ = ENNReal.ofReal (reproDecayConst d E) ^ (2 : ℝ) *
            (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) *
              latticeSumConst (d + 1) (2 * E)) * _
          ring
  -- Pull `hg_ae` back along `D_R.symm` to get a pointwise a.e. bound on `‖f x‖ₑ²`
  have hD_symm_map : Measure.map D_R.symm.toHomeomorph.toMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) =
      ENNReal.ofReal (R ^ (d + 1)) • volume := by
    have h := map_cle_volume D_R.symm
    have hdet : D_R.symm.toLinearEquiv.toLinearMap.det = (R ^ (d + 1))⁻¹ := by
      have hmul :
          D_R.toLinearEquiv.toLinearMap.det * D_R.symm.toLinearEquiv.toLinearMap.det = 1 := by
        rw [← LinearMap.det_comp]
        have hid : D_R.toLinearEquiv.toLinearMap.comp D_R.symm.toLinearEquiv.toLinearMap =
            LinearMap.id := by ext x; simp
        rw [hid, LinearMap.det_id]
      rw [hD_det] at hmul
      exact eq_inv_of_mul_eq_one_right hmul
    rwa [hdet, abs_of_pos (inv_pos.2 (pow_pos hRpos (d + 1))), inv_inv] at h
  have hqmp : QuasiMeasurePreserving D_R.symm volume volume := by
    refine ⟨D_R.symm.continuous.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_⟩
    have h' : Measure.map D_R.symm volume = ENNReal.ofReal (R ^ (d + 1)) • volume := hD_symm_map
    rw [h']; simp [h0]
  have hfa_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
      ‖f x‖ₑ ^ (2 : ℝ) ≤ capReproConst d E * ENNReal.ofReal ((R ^ (d + 1))⁻¹) *
        ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) x R y := by
    filter_upwards [hqmp.ae hg_ae] with x hx
    have hfx : ‖f x‖ₑ = ‖g (D_R.symm x)‖ₑ := by
      simp [g, Circle.eNorm_smul]
    have hcv : ∫⁻ v, ‖g v‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) (D_R.symm x) 1 v =
        ENNReal.ofReal ((R ^ (d + 1))⁻¹) *
          ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) x R y := by
      have hmap_int := lintegral_map_equiv
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
        (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
          ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) x R y)
        D_R.toHomeomorph.toMeasurableEquiv
      rw [hD_map, lintegral_smul_measure, smul_eq_mul] at hmap_int
      rw [hmap_int]
      refine lintegral_congr fun v ↦ ?_
      have hgv : ‖g v‖ₑ = ‖f (D_R v)‖ₑ := by simp [g, Circle.eNorm_smul]
      have hw : pbdWeight (2 * E) (D_R.symm x) 1 v = pbdWeight (2 * E) x R (D_R v) := by
        rw [polyWeight_def, polyWeight_def, div_one]
        congr 2
        have hsub : D_R v - x = R • (v - D_R.symm x) := by
          rw [hD_apply, hD_symm_apply, smul_sub, smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos, mul_div_cancel_left₀ _ hRpos.ne']
      rw [hgv, hw]; rfl
    rw [hfx, hx, mul_assoc, ← hcv]
    exact hconv_le (D_R.symm x)
  -- Upgrade to a uniform a.e. bound on `euclidCube c_B K` and integrate `p`-th power
  let A : ℝ≥0∞ := ENNReal.ofReal (((K : ℝ) ^ (d + 1))⁻¹) *
    ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight E c_B (K : ℝ) y
  have hcube_ae : ∀ᵐ x ∂(volume.restrict (euclidCube c_B (K : ℝ))),
      ‖f x‖ₑ ^ p ≤ (capBernsteinConst d E * A) ^ (p / 2) := by
    have hae_rest := ae_restrict_of_ae (s := euclidCube c_B (K : ℝ)) hfa_ae
    have hmem_ae : ∀ᵐ x ∂(volume.restrict (euclidCube c_B (K : ℝ))),
        x ∈ euclidCube c_B (K : ℝ) :=
      ae_restrict_mem (measurableSet_euclidCube c_B (K : ℝ))
    filter_upwards [hae_rest, hmem_ae] with x hx_bd hx_mem
    have hdist : ‖x - c_B‖ ≤ ((d + 1 : ℕ) : ℝ) * (K : ℝ) :=
      norm_sub_le_dim_mul_of_mem_euclidCube hKpos.le hx_mem
    have hRinv : ENNReal.ofReal ((R ^ (d + 1))⁻¹) =
        ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) * ENNReal.ofReal (((K : ℝ) ^ (d + 1))⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [R]
      rw [div_pow, inv_div, div_eq_mul_inv]
    have hint_le : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) x R y ≤
        ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
          ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight E c_B (K : ℝ) y := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      have hw : pbdWeight (2 * E) x R y ≤
          ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * pbdWeight E c_B (K : ℝ) y :=
        ((polyWeight_mono_exp (by linarith) x hRpos y).trans
          (polyWeight_mono_radius hE x hRpos (by simp only [R]; linarith) y)).trans
          (polyWeight_le_of_dist hE hKpos hdist y)
      calc ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) x R y
          ≤ ‖f y‖ₑ ^ (2 : ℝ) *
              (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * pbdWeight E c_B (K : ℝ) y) :=
            mul_le_mul_right hw _
        _ = ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              (‖f y‖ₑ ^ (2 : ℝ) * pbdWeight E c_B (K : ℝ) y) := by ring
    have hsq_bd : ‖f x‖ₑ ^ (2 : ℝ) ≤ capBernsteinConst d E * A := by
      calc ‖f x‖ₑ ^ (2 : ℝ)
          ≤ capReproConst d E * ENNReal.ofReal ((R ^ (d + 1))⁻¹) *
              ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) x R y := hx_bd
        _ ≤ capReproConst d E * ENNReal.ofReal ((R ^ (d + 1))⁻¹) *
              (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight E c_B (K : ℝ) y) :=
            mul_le_mul_right hint_le _
        _ = capBernsteinConst d E * A := by
            rw [hRinv, capBernsteinConst_def]
            simp only [A]; ring
    have hpow := ENNReal.rpow_le_rpow hsq_bd (by positivity : (0 : ℝ) ≤ p / 2)
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] at hpow
  calc ∫⁻ x in euclidCube c_B (K : ℝ), ‖f x‖ₑ ^ p
      ≤ ∫⁻ _x in euclidCube c_B (K : ℝ), (capBernsteinConst d E * A) ^ (p / 2) :=
        lintegral_mono_ae hcube_ae
    _ = (capBernsteinConst d E * A) ^ (p / 2) * ENNReal.ofReal ((K : ℝ) ^ (d + 1)) := by
        rw [setLIntegral_const, volume_euclidCube c_B hKpos.le]
    _ = capBernsteinConst d E ^ (p / 2) * ENNReal.ofReal ((K : ℝ) ^ (d + 1)) * A ^ (p / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring

/-- Multilinear cube geometric-mean bound turning `∏ j, (∫_B ‖g j‖^{p_c})^{1/(d+1)}` directly into
the exact weighted `L²` summand of `global_multilinear_decoupling_of_scale`. -/
theorem broad_cube_prod_le_multilinear_term {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) {E : ℝ}
    (hE : 0 ≤ E) (Ω : Fin (d + 1) → Fin d → Fin K)
    {g : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hg : ∀ j, g j ∈ fourierSupportedIn (paraboloidCap d K (Ω j)))
    (c_B : EuclideanSpace ℝ (Fin (d + 1))) :
    (∏ j : Fin (d + 1),
        ∫⁻ x in euclidCube c_B (K : ℝ), ‖g j x‖ₑ ^ paraboloidCritReal d) ^
          (1 / ((d + 1 : ℕ) : ℝ)) ≤
      capBernsteinConst d E ^ (paraboloidCritReal d / 2) *
        ENNReal.ofReal ((K : ℝ) ^ (d + 1)) *
          (∏ j : Fin (d + 1),
            ENNReal.ofReal (((K : ℝ) ^ (d + 1))⁻¹) *
              ∫⁻ y, ‖g j y‖ₑ ^ (2 : ℝ) * pbdWeight E c_B (K : ℝ) y) ^
            (ballInflationR d / (d : ℝ)) := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  set pc : ℝ := paraboloidCritReal d
  have hpc0 : 0 < pc := paraboloidCritReal_pos hd
  have hrd : ballInflationR d / (d : ℝ) = pc / (2 * ((d + 1 : ℕ) : ℝ)) := ballInflationR_div_eq hd
  let A : Fin (d + 1) → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal (((K : ℝ) ^ (d + 1))⁻¹) *
      ∫⁻ y, ‖g j y‖ₑ ^ (2 : ℝ) * pbdWeight E c_B (K : ℝ) y
  calc (∏ j : Fin (d + 1), ∫⁻ x in euclidCube c_B (K : ℝ), ‖g j x‖ₑ ^ pc) ^
          (1 / ((d + 1 : ℕ) : ℝ))
      ≤ (∏ j : Fin (d + 1),
          (capBernsteinConst d E ^ (pc / 2) * ENNReal.ofReal ((K : ℝ) ^ (d + 1)) *
            A j ^ (pc / 2))) ^ (1 / ((d + 1 : ℕ) : ℝ)) :=
        ENNReal.rpow_le_rpow
          (Finset.prod_le_prod fun j _ ↦
            lpc_cube_le_weightedL2_of_cap hK hE hpc0.le (Ω j) (hg j) c_B)
          (one_div_nonneg.2 hd1_pos.le)
    _ = ((capBernsteinConst d E ^ (pc / 2) * ENNReal.ofReal ((K : ℝ) ^ (d + 1))) ^ (d + 1) *
          (∏ j : Fin (d + 1), A j) ^ (pc / 2)) ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.prod_rpow_of_nonneg (by positivity)]
    _ = capBernsteinConst d E ^ (pc / 2) * ENNReal.ofReal ((K : ℝ) ^ (d + 1)) *
          (∏ j : Fin (d + 1), A j) ^ (ballInflationR d / (d : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hd1_pos.le),
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel hd1_pos.ne', ENNReal.rpow_one, hrd]
        congr 2; ring

end CapBernstein

end

end MeasureTheory
