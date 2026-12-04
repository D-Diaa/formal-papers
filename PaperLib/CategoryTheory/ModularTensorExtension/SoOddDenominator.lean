module

public import PaperLib.CategoryTheory.ModularTensorExtension.BosonCondensation
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Field.GeomSum

/-!
# Type-$B_r$ Weyl Denominator, Positivity, and Torus Expansion

Establishes the analytic foundations for affine $\mathfrak{so}_{2r+1}$ ($r \ge 2$, $k \ge 1$)
Kac--Peterson data:

1. Quantum dimensions `soOddQDim`, unit-circle norm of `soOddTwist`, and basic vacuum values.
2. The type-$B_r$ Weyl denominator determinant identity `det_sin_odd_mul_eq_prod`.
3. Strict positivity of `soOddSMatrixKP` on the vacuum row (`soOddSMatrixKP_unit_pos`) and of
   `soOddQDim` (`soOddQDim_pos`), plus vanishing on the alcove wall (`soOddWall_det_eq_zero`).
4. The parity-restricted discrete torus sum of products of two sine determinants
   (`sum_torus_soOddSinDet`).
-/

@[expose] public section

namespace CategoryTheory

open Polynomial
open scoped Matrix

/-! ### Quantum Dimension and Basic Invariants for $\mathfrak{so}_{2r+1}$ -/

/-- Quantum dimension $d_w = S_{0, w}$ for affine $\mathfrak{so}_{2r+1}$ at level $k$. -/
noncomputable def soOddQDim (r k : ℕ) (w : soOddAlcove r k) : ℝ :=
  soOddSMatrix r k (soOddUnit r k) w

lemma soOddQDim_def (r k : ℕ) (w : soOddAlcove r k) :
    soOddQDim r k w = soOddSMatrix r k (soOddUnit r k) w := rfl

/-- The vacuum ribbon twist of $\mathfrak{so}_{2r+1}$ equals $1$. -/
@[simp] theorem soOddTwist_unit (r k : ℕ) : soOddTwist r k (soOddUnit r k) = 1 := by
  simp [soOddTwist_def, soOddUnit_val]

/-- Every $\mathfrak{so}_{2r+1}$ Casimir twist lies on the unit circle. -/
@[simp] theorem norm_soOddTwist (r k : ℕ) (w : soOddAlcove r k) : ‖soOddTwist r k w‖ = 1 := by
  rw [soOddTwist_def]
  set num : ℝ :=
    ∑ a : Fin r, (w.1 a : ℝ) * ((w.1 a : ℝ) + 2 * (2 * (r : ℝ) - 2 * (a.1 : ℝ) - 1))
  set den : ℝ := 4 * ((k : ℝ) + 2 * (r : ℝ) - 1)
  have harg :
      Real.pi * Complex.I *
          (∑ a : Fin r, (w.1 a : ℂ) * ((w.1 a : ℂ) + 2 * (2 * (r : ℂ) - 2 * (a.1 : ℂ) - 1))) /
        (4 * ((k : ℂ) + 2 * (r : ℂ) - 1)) =
      (((Real.pi * num / den) : ℝ) : ℂ) * Complex.I := by
    simp only [num, den]
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Two strictly decreasing integer tuples on `Fin r` related by permutations share the same
permutation and are equal. -/
lemma strictAnti_perm_eq {r : ℕ} {f g : Fin r → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
    {σ τ : Equiv.Perm (Fin r)} (h : ∀ a : Fin r, f (σ a) = g (τ a)) : σ = τ ∧ f = g := by
  let π : Equiv.Perm (Fin r) := σ.symm.trans τ
  have hperm_eq : ∀ x : Fin r, f x = g (π x) := fun x ↦ by
    simpa [π] using h (σ.symm x)
  have hmono : StrictMono π := by
    intro x y hxy
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hgt
    · exact hxy.ne (π.injective hEq.symm)
    · have h1 := hf hxy
      have h2 := hg hgt
      have hx := hperm_eq x
      have hy := hperm_eq y
      omega
  have hid : ∀ x : Fin r, π x = x := by
    have hle_self : ∀ k : ℕ, ∀ x : Fin r, x.1 = k → (x : ℕ) ≤ (π x : ℕ) := by
      intro k
      induction k with
      | zero => intro x hx; omega
      | succ n ih =>
        intro x hx
        let y : Fin r := ⟨n, by omega⟩
        have hy : y < x := by change n < x.1; omega
        have h1 : n ≤ (π y : ℕ) := ih y rfl
        have h2 : (π y : ℕ) < (π x : ℕ) := hmono hy
        omega
    have hge_self : ∀ x : Fin r, (π x : ℕ) ≤ (x : ℕ) := by
      intro x
      by_contra hgt
      push Not at hgt
      have hlt : ∑ i : Fin r, (i : ℕ) < ∑ i : Fin r, (π i : ℕ) :=
        Finset.sum_lt_sum (fun i _ ↦ hle_self i.1 i rfl) ⟨x, Finset.mem_univ x, hgt⟩
      have heq : ∑ i : Fin r, (π i : ℕ) = ∑ i : Fin r, (i : ℕ) :=
        Fintype.sum_equiv π _ _ fun _ ↦ rfl
      omega
    intro x
    exact Fin.ext (le_antisymm (hge_self x) (hle_self x.1 x rfl))
  have hστ : σ = τ := Equiv.ext fun x ↦ by
    have := hid (σ x)
    simpa [π] using this.symm
  subst hστ
  refine ⟨rfl, funext fun x ↦ ?_⟩
  simpa [π] using hperm_eq x

/-! ### Type-$B_r$ Weyl Denominator Formula -/

/-- Monic Chebyshev-type polynomials `Q_n` satisfying
`sin ((2n + 1) θ) = sin θ * Q_n (2 cos (2 θ))`. -/
private noncomputable def oddSinPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + 1
  | n + 2 => X * oddSinPoly (n + 1) - oddSinPoly n

private lemma oddSinPoly_monic_and_deg :
    ∀ n : ℕ, (oddSinPoly n).Monic ∧ (oddSinPoly n).natDegree = n
  | 0 => ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  | 1 => ⟨Polynomial.monic_X_add_C 1, Polynomial.natDegree_X_add_C 1⟩
  | n + 2 => by
    have ⟨hm1, hd1⟩ := oddSinPoly_monic_and_deg (n + 1)
    have ⟨hm0, hd0⟩ := oddSinPoly_monic_and_deg n
    have hmul_monic : (X * oddSinPoly (n + 1)).Monic := Polynomial.monic_X.mul hm1
    have hmul_deg : (X * oddSinPoly (n + 1)).natDegree = n + 2 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm1.ne_zero,
        Polynomial.natDegree_X, hd1, add_comm]
    have hlt : (oddSinPoly n).degree < (X * oddSinPoly (n + 1)).degree := by
      rw [Polynomial.degree_eq_natDegree hm0.ne_zero,
        Polynomial.degree_eq_natDegree hmul_monic.ne_zero, hd0, hmul_deg]
      exact_mod_cast (by omega : n < n + 2)
    refine ⟨?_, ?_⟩
    · simpa [oddSinPoly] using hmul_monic.sub_of_left hlt
    · rw [oddSinPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hmul_deg]

private lemma sin_odd_mul_eq_oddSinPoly (n : ℕ) (θ : ℝ) :
    Real.sin ((2 * (n : ℝ) + 1) * θ) =
      Real.sin θ * (oddSinPoly n).eval (2 * Real.cos (2 * θ)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [oddSinPoly]
    | 1 =>
      simp only [oddSinPoly, Nat.cast_one, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      have h3 : (2 * (1 : ℝ) + 1) * θ = 2 * θ + θ := by ring
      rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
      ring
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      simp only [oddSinPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      have hsum :
          Real.sin ((2 * ((m + 2 : ℕ) : ℝ) + 1) * θ) +
            Real.sin ((2 * (m : ℝ) + 1) * θ) =
          2 * Real.cos (2 * θ) * Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * θ) := by
        have ha : (2 * ((m + 2 : ℕ) : ℝ) + 1) * θ =
            (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ + 2 * θ := by push_cast; ring
        have hb : (2 * (m : ℝ) + 1) * θ =
            (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ - 2 * θ := by push_cast; ring
        rw [ha, hb, Real.sin_add, Real.sin_sub]
        ring
      rw [h1, h0] at hsum
      linarith

private lemma sum_card_Ioi_fin (r : ℕ) :
    ∑ a : Fin r, (Finset.Ioi a).card = r * (r - 1) / 2 := by
  cases r with
  | zero => simp
  | succ n =>
    simp_rw [Fin.card_Ioi, Nat.add_sub_cancel]
    have hbij : (∑ i : Fin (n + 1), (n - i.1)) = ∑ j ∈ Finset.range (n + 1), j := by
      refine Finset.sum_bij (fun i _ ↦ n - i.1)
        (fun i _ ↦ by rw [Finset.mem_range]; omega)
        (fun a _ b _ h ↦ Fin.ext (by omega)) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      rw [Finset.mem_range] at hj
      exact ⟨⟨n - j, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    rw [hbij, Finset.sum_range_id, Nat.add_sub_cancel]

private lemma sign_revPerm (r : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : ℝ) = (-1 : ℝ) ^ (r * (r - 1) / 2) := by
  have hprod :
      ((Fin.revPerm (n := r)).sign : ℚ) =
        ∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
          ((Fin.revPerm b : ℚ) - (Fin.revPerm a : ℚ)) / ((b : ℚ) - (a : ℚ)) := by
    have hv := Matrix.det_vandermonde (fun a : Fin r ↦ (a : ℚ))
    have hv' := Matrix.det_vandermonde (fun a : Fin r ↦ ((Fin.revPerm a : Fin r) : ℚ))
    have hperm :
        Matrix.vandermonde (fun a : Fin r ↦ ((Fin.revPerm a : Fin r) : ℚ)) =
          (Matrix.vandermonde (fun a : Fin r ↦ (a : ℚ))).submatrix Fin.revPerm id := by
      ext a b; rfl
    have hdet := Matrix.det_permute (Fin.revPerm (n := r))
      (Matrix.vandermonde (fun a : Fin r ↦ (a : ℚ)))
    rw [← hperm, hv, hv'] at hdet
    have hne : (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hlt : i < j := Finset.mem_Ioi.mp hj
      have : (i.1 : ℚ) < (j.1 : ℚ) := Nat.cast_lt.mpr hlt
      linarith
    have hsign_eq : ((Fin.revPerm (n := r)).sign : ℚ) =
        (∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
          ((Fin.revPerm j : ℚ) - (Fin.revPerm i : ℚ))) /
        (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ))) :=
      (eq_div_iff hne).mpr hdet.symm
    rw [hsign_eq]
    simp_rw [← Finset.prod_div_distrib]
  have hratio :
      (∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
          ((Fin.revPerm b : ℚ) - (Fin.revPerm a : ℚ)) / ((b : ℚ) - (a : ℚ))) =
        (-1 : ℚ) ^ (r * (r - 1) / 2) := by
    have hterm : ∀ a : Fin r, ∀ b ∈ Finset.Ioi a,
        ((Fin.revPerm b : ℚ) - (Fin.revPerm a : ℚ)) / ((b : ℚ) - (a : ℚ)) = -1 := by
      intro a b hb
      have hlt : a < b := Finset.mem_Ioi.mp hb
      have hne' : ((b : ℚ) - (a : ℚ)) ≠ 0 := by
        have : (a.1 : ℚ) < (b.1 : ℚ) := Nat.cast_lt.mpr hlt
        linarith
      rw [div_eq_iff hne']
      simp only [Fin.revPerm_apply, Fin.val_rev]
      rw [Nat.cast_sub (by omega : b.1 + 1 ≤ r), Nat.cast_sub (by omega : a.1 + 1 ≤ r)]
      push_cast
      ring
    calc
      ∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
          ((Fin.revPerm b : ℚ) - (Fin.revPerm a : ℚ)) / ((b : ℚ) - (a : ℚ))
          = ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (-1 : ℚ) :=
            Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b hb ↦ hterm a b hb
      _ = (-1 : ℚ) ^ (∑ a : Fin r, (Finset.Ioi a).card) := by
            simp [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ = (-1 : ℚ) ^ (r * (r - 1) / 2) := by rw [sum_card_Ioi_fin]
  rw [hratio] at hprod
  have hinv : ((Fin.revPerm (n := r)).sign : ℤ) = (-1 : ℤ) ^ (r * (r - 1) / 2) := by
    exact_mod_cast hprod
  exact_mod_cast hinv

/-- **Type-$B_r$ Weyl denominator determinant identity**:
$$\det_{a, b < r} \sin\bigl((2r - 2b - 1)\theta_a\bigr) =
  (-1)^{r(r-1)/2} 2^{r(r-1)} \prod_a \sin\theta_a
  \prod_{a < b} \sin(\theta_a - \theta_b)\sin(\theta_a + \theta_b).$$ -/
theorem det_sin_odd_mul_eq_prod (r : ℕ) (θ : Fin r → ℝ) :
    Matrix.det (Matrix.of fun a b : Fin r ↦
      Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a)) =
    (-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r * (r - 1)) *
      (∏ a : Fin r, Real.sin (θ a)) *
      ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (Real.sin (θ a - θ b) * Real.sin (θ a + θ b)) := by
  set x : Fin r → ℝ := fun a ↦ 2 * Real.cos (2 * θ a)
  set P : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦ (oddSinPoly b.1).eval (x a)
  have hmat :
      Matrix.of (fun a b : Fin r ↦ Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a)) =
        Matrix.diagonal (fun a ↦ Real.sin (θ a)) * P.submatrix id Fin.revPerm := by
    ext a b
    simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.submatrix_apply, id_eq,
      Fin.revPerm_apply, Fin.val_rev, P, x]
    have hcoeff :
        (2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) = (2 * ((r - (b.1 + 1) : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega : b.1 + 1 ≤ r)]
      push_cast
      ring
    rw [hcoeff, sin_odd_mul_eq_oddSinPoly]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  have hsub : (P.submatrix id Fin.revPerm).det = (Fin.revPerm (n := r)).sign * P.det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
  rw [hsub]
  have hPdet : P.det = (Matrix.vandermonde x).det :=
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun i : Fin r ↦ oddSinPoly i.1)
      (fun i ↦ (oddSinPoly_monic_and_deg i.1).2)
      (fun i ↦ (oddSinPoly_monic_and_deg i.1).1)).symm
  rw [hPdet, Matrix.det_vandermonde]
  have hdiff : ∀ a b : Fin r,
      x b - x a = 4 * (Real.sin (θ a - θ b) * Real.sin (θ a + θ b)) := by
    intro a b
    simp only [x, Real.cos_two_mul', Real.sin_sub, Real.sin_add]
    have hca := Real.sin_sq_add_cos_sq (θ a)
    have hcb := Real.sin_sq_add_cos_sq (θ b)
    nlinarith [sq_nonneg (Real.sin (θ a)), sq_nonneg (Real.sin (θ b))]
  simp_rw [hdiff, Finset.prod_mul_distrib, Finset.prod_const]
  have h4pow :
      (∏ a : Fin r, (4 : ℝ) ^ (Finset.Ioi a).card) = (2 : ℝ) ^ (r * (r - 1)) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin,
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    congr 1
    have heven : 2 ∣ r * (r - 1) := by
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by rw [Nat.add_sub_cancel]; ring⟩
    exact Nat.mul_div_cancel' heven
  rw [h4pow, sign_revPerm]
  ring

/-! ### Positivity and Alcove-Wall Vanishing for $\mathfrak{so}_{2r+1}$ -/

lemma soOddTwiceShifted_bounds {r k : ℕ} (hr : 2 ≤ r) (w : soOddAlcove r k) :
    (∀ a : Fin r, 0 < soOddTwiceShifted r k w a) ∧
    (∀ a b : Fin r, a < b → soOddTwiceShifted r k w b < soOddTwiceShifted r k w a) ∧
    soOddTwiceShifted r k w ⟨0, by omega⟩ + soOddTwiceShifted r k w ⟨1, by omega⟩ ≤
      2 * ((k : ℤ) + 2 * (r : ℤ) - 1) - 2 := by
  have hw := w.2
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · simp only [soOddTwiceShifted_def]
    have h0 := (hw.2.1 a).1
    have ha : a.1 < r := a.2
    omega
  · simp only [soOddTwiceShifted_def]
    have hle := hw.2.2.1 a b hab.le
    have hlt : a.1 < b.1 := hab
    omega
  · simp only [soOddTwiceShifted_def]
    have h01 := hw.2.2.2 (by omega : 1 < r)
    omega

lemma soOddTwiceShifted_same_parity (r k : ℕ) (w : soOddAlcove r k) (a b : Fin r) :
    soOddTwiceShifted r k w a % 2 = soOddTwiceShifted r k w b % 2 := by
  simp only [soOddTwiceShifted_def]
  have h := w.2.1 a b
  omega

/-- Positivity of every entry in the vacuum row of `soOddSMatrixKP` for $r \ge 2$, $k \ge 1$. -/
theorem soOddSMatrixKP_unit_pos {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (w : soOddAlcove r k) :
    0 < soOddSMatrixKP r k (soOddUnit r k) w := by
  rw [soOddSMatrixKP_symm, soOddSMatrixKP_def]
  set m : ℝ := (k : ℝ) + 2 * (r : ℝ) - 1
  have hm_pos : 0 < m := by
    have : (4 : ℝ) ≤ m := by
      simp only [m]
      have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    linarith
  set θ : Fin r → ℝ := fun a ↦ Real.pi * (soOddTwiceShifted r k w a : ℝ) / (2 * m)
  have hdet_eq :
      Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (Real.pi * (soOddTwiceShifted r k w a : ℝ) *
          (soOddTwiceShifted r k (soOddUnit r k) b : ℝ) / (2 * m))) =
      Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a)) := by
    congr 1
    ext a b
    simp only [Matrix.of_apply, soOddTwiceShifted_def, soOddUnit_val, Pi.zero_apply, zero_add, θ]
    congr 1
    push_cast
    ring
  rw [hdet_eq, det_sin_odd_mul_eq_prod]
  have hsign : (-1 : ℝ) ^ (r * (r - 1) / 2) * (-1 : ℝ) ^ (r * (r - 1) / 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hrew :
      ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) / m ^ ((r : ℝ) / 2)) *
        ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r * (r - 1)) *
          (∏ a : Fin r, Real.sin (θ a)) *
          ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (Real.sin (θ a - θ b) * Real.sin (θ a + θ b))) =
      ((2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (r * (r - 1)) / m ^ ((r : ℝ) / 2)) *
        (∏ a : Fin r, Real.sin (θ a)) *
        ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (Real.sin (θ a - θ b) * Real.sin (θ a + θ b)) := by
    have hmul :
        ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) / m ^ ((r : ℝ) / 2)) *
          ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r * (r - 1))) =
        (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (r * (r - 1)) / m ^ ((r : ℝ) / 2) := by
      calc
        ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) / m ^ ((r : ℝ) / 2)) *
            ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r * (r - 1)))
            = ((-1 : ℝ) ^ (r * (r - 1) / 2) * (-1 : ℝ) ^ (r * (r - 1) / 2)) *
                ((2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (r * (r - 1)) / m ^ ((r : ℝ) / 2)) := by ring
        _ = (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (r * (r - 1)) / m ^ ((r : ℝ) / 2) := by
              rw [hsign, one_mul]
    calc
      ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) / m ^ ((r : ℝ) / 2)) *
          ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r * (r - 1)) *
            (∏ a : Fin r, Real.sin (θ a)) *
            ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (Real.sin (θ a - θ b) * Real.sin (θ a + θ b)))
          = (((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) / m ^ ((r : ℝ) / 2)) *
              ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r * (r - 1)))) *
              (∏ a : Fin r, Real.sin (θ a)) *
              ∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
                (Real.sin (θ a - θ b) * Real.sin (θ a + θ b)) := by ring
      _ = _ := by rw [hmul]
  rw [hrew]
  have ⟨hpos, hdec, hsum01⟩ := soOddTwiceShifted_bounds hr w
  have hm_int : (m : ℝ) = ((k : ℤ) + 2 * (r : ℤ) - 1 : ℤ) := by simp [m]
  have hθ_pos : ∀ a : Fin r, 0 < θ a := fun a ↦ by
    apply div_pos (mul_pos Real.pi_pos _) (by positivity)
    exact_mod_cast hpos a
  have hθ_sum_lt : ∀ a b : Fin r, a < b → θ a + θ b < Real.pi := by
    intro a b hab
    have hle0 : soOddTwiceShifted r k w a ≤ soOddTwiceShifted r k w ⟨0, by omega⟩ := by
      rcases eq_or_lt_of_le (show (⟨0, by omega⟩ : Fin r) ≤ a from Nat.zero_le a.1) with h0 | h0
      · rw [← h0]
      · exact (hdec _ _ h0).le
    have hle1 : soOddTwiceShifted r k w b ≤ soOddTwiceShifted r k w ⟨1, by omega⟩ := by
      have hb1 : (⟨1, by omega⟩ : Fin r) ≤ b := by
        change 1 ≤ b.1; have : a.1 < b.1 := hab; omega
      rcases eq_or_lt_of_le hb1 with h1 | h1
      · rw [← h1]
      · exact (hdec _ _ h1).le
    have hlt_int : soOddTwiceShifted r k w a + soOddTwiceShifted r k w b <
        2 * ((k : ℤ) + 2 * (r : ℤ) - 1) := by omega
    have hlt_real :
        (soOddTwiceShifted r k w a : ℝ) + (soOddTwiceShifted r k w b : ℝ) < 2 * m := by
      rw [hm_int]; exact_mod_cast hlt_int
    have hadd : θ a + θ b =
        Real.pi * ((soOddTwiceShifted r k w a : ℝ) + (soOddTwiceShifted r k w b : ℝ)) /
          (2 * m) := by
      simp only [θ]; ring
    rw [hadd, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hθ_lt_pi : ∀ a : Fin r, θ a < Real.pi := by
    intro a
    by_cases ha : a = ⟨0, by omega⟩
    · subst ha
      have h01 := hθ_sum_lt ⟨0, by omega⟩ ⟨1, by omega⟩ (by change (0 : ℕ) < 1; omega)
      linarith [hθ_pos ⟨1, by omega⟩]
    · have h0a : (⟨0, by omega⟩ : Fin r) < a :=
        lt_of_le_of_ne (show (⟨0, by omega⟩ : Fin r) ≤ a from Nat.zero_le a.1) (Ne.symm ha)
      have hsum := hθ_sum_lt ⟨0, by omega⟩ a h0a
      linarith [hθ_pos ⟨0, by omega⟩]
  refine mul_pos (mul_pos (div_pos (by positivity) (Real.rpow_pos_of_pos hm_pos _)) ?_) ?_
  · exact Finset.prod_pos fun a _ ↦ Real.sin_pos_of_pos_of_lt_pi (hθ_pos a) (hθ_lt_pi a)
  · refine Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b hb ↦ ?_
    have hab : a < b := Finset.mem_Ioi.mp hb
    have hsub_pos : 0 < θ a - θ b := by
      have hlt : (soOddTwiceShifted r k w b : ℝ) < (soOddTwiceShifted r k w a : ℝ) := by
        exact_mod_cast hdec a b hab
      have hsub : θ a - θ b =
          Real.pi * ((soOddTwiceShifted r k w a : ℝ) - (soOddTwiceShifted r k w b : ℝ)) /
            (2 * m) := by simp only [θ]; ring
      rw [hsub]
      exact div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
    exact mul_pos
      (Real.sin_pos_of_pos_of_lt_pi hsub_pos (by linarith [hθ_lt_pi a, hθ_pos b]))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_pos a, hθ_pos b]) (hθ_sum_lt a b hab))

/-- Positivity of $S^{\mathrm{KP}}_{0, 0}$ for $\mathfrak{so}_{2r+1}$ ($r \ge 2$, $k \ge 1$). -/
theorem soOddSMatrixKP_zero_zero_pos {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    0 < soOddSMatrixKP r k (soOddUnit r k) (soOddUnit r k) :=
  soOddSMatrixKP_unit_pos hr hk (soOddUnit r k)

/-- Nonvanishing of $S^{\mathrm{KP}}_{0, 0}$ for $\mathfrak{so}_{2r+1}$. -/
theorem soOddSMatrixKP_zero_zero_ne_zero {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    soOddSMatrixKP r k (soOddUnit r k) (soOddUnit r k) ≠ 0 :=
  (soOddSMatrixKP_zero_zero_pos hr hk).ne'

/-- Positivity of every quantum dimension $d_w$ for $\mathfrak{so}_{2r+1}$. -/
theorem soOddQDim_pos {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (w : soOddAlcove r k) :
    0 < soOddQDim r k w :=
  div_pos (soOddSMatrixKP_unit_pos hr hk w) (soOddSMatrixKP_zero_zero_pos hr hk)

/-- The vacuum quantum dimension of $\mathfrak{so}_{2r+1}$ equals $1$. -/
@[simp] theorem soOddQDim_unit {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    soOddQDim r k (soOddUnit r k) = 1 :=
  div_self (soOddSMatrixKP_zero_zero_ne_zero hr hk)

/-- Vacuum row of the normalized $\mathfrak{so}_{2r+1}$ $S$-matrix. -/
@[simp] theorem soOddSMatrix_unit_left (r k : ℕ) (w : soOddAlcove r k) :
    soOddSMatrix r k (soOddUnit r k) w = soOddQDim r k w := rfl

/-- Vacuum column of the normalized $\mathfrak{so}_{2r+1}$ $S$-matrix. -/
@[simp] theorem soOddSMatrix_unit_right (r k : ℕ) (w : soOddAlcove r k) :
    soOddSMatrix r k w (soOddUnit r k) = soOddQDim r k w := by
  rw [soOddSMatrix_symm, soOddSMatrix_unit_left]

/-- **Alcove-wall vanishing**: if a shifted weight $\mu : \mathrm{Fin}\, r \to \mathbb{Z}$ lies on
the affine wall $\mu_0 + \mu_1 = 2m$, its sine determinant with $2\rho$ vanishes. -/
theorem soOddWall_det_eq_zero {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (μ : Fin r → ℤ)
    (hwall : μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ = 2 * ((k : ℤ) + 2 * (r : ℤ) - 1)) :
    Matrix.det (Matrix.of fun a b : Fin r ↦
      Real.sin (Real.pi * (μ a : ℝ) * (2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) /
        (2 * ((k : ℝ) + 2 * (r : ℝ) - 1)))) = 0 := by
  set m : ℝ := (k : ℝ) + 2 * (r : ℝ) - 1
  have hm_pos : 0 < m := by
    have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [m]; linarith
  set θ : Fin r → ℝ := fun a ↦ Real.pi * (μ a : ℝ) / (2 * m)
  have hdet :
      Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (Real.pi * (μ a : ℝ) * (2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) / (2 * m))) =
      Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a)) := by
    congr 1; ext a b; simp only [Matrix.of_apply, θ]; congr 1; ring
  rw [hdet, det_sin_odd_mul_eq_prod]
  have hzero : Real.sin (θ ⟨0, by omega⟩ + θ ⟨1, by omega⟩) = 0 := by
    have hsum : θ ⟨0, by omega⟩ + θ ⟨1, by omega⟩ = Real.pi := by
      have hwR : (μ ⟨0, by omega⟩ : ℝ) + (μ ⟨1, by omega⟩ : ℝ) = 2 * m := by
        simp only [m]; exact_mod_cast hwall
      simp only [θ]
      calc Real.pi * (μ ⟨0, by omega⟩ : ℝ) / (2 * m) +
            Real.pi * (μ ⟨1, by omega⟩ : ℝ) / (2 * m)
          = Real.pi * ((μ ⟨0, by omega⟩ : ℝ) + (μ ⟨1, by omega⟩ : ℝ)) / (2 * m) := by ring
        _ = Real.pi * (2 * m) / (2 * m) := by rw [hwR]
        _ = Real.pi := by field_simp [hm_pos.ne']
    rw [hsum, Real.sin_pi]
  have hprod0 :
      (∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (Real.sin (θ a - θ b) * Real.sin (θ a + θ b))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin r)) ?_
    refine Finset.prod_eq_zero
      (Finset.mem_Ioi.mpr (by change (0 : ℕ) < 1; omega : (⟨0, by omega⟩ : Fin r) <
        ⟨1, by omega⟩)) ?_
    rw [hzero, mul_zero]
  rw [hprod0, mul_zero]

/-! ### Discrete Fourier Torus Expansion for $\mathfrak{so}_{2r+1}$ -/

/-- One-dimensional discrete parity-restricted cosine sum on `2m` points. -/
private lemma sum_cos_parity_mod {m : ℕ} (hm : 0 < m) (p : Fin 2) {C : ℤ}
    (hC : |C| < 4 * (m : ℤ)) :
    ∑ j ∈ Finset.range (2 * m),
      Real.cos (Real.pi * (C : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) =
    if C = 0 then 2 * (m : ℝ)
    else if C = 2 * (m : ℤ) ∨ C = -(2 * (m : ℤ)) then (-1 : ℝ) ^ p.1 * (2 * (m : ℝ))
    else 0 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2mC : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hmC
  by_cases hC0 : C = 0
  · subst hC0
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
  · by_cases hC2m : C = 2 * (m : ℤ) ∨ C = -(2 * (m : ℤ))
    · simp only [hC0, ↓reduceIte, hC2m]
      have hterm : ∀ j ∈ Finset.range (2 * m),
          Real.cos (Real.pi * (C : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) =
            (-1 : ℝ) ^ p.1 := by
        intro j _
        rcases hC2m with rfl | rfl
        · have harg : Real.pi * ((2 * (m : ℤ) : ℤ) : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) /
              (2 * (m : ℝ)) = (p.1 : ℝ) * Real.pi + (j : ℝ) * (2 * Real.pi) := by
            push_cast; field_simp [hmR.ne']; ring
          rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_nat_mul_pi]
        · have harg : Real.pi * ((-(2 * (m : ℤ)) : ℤ) : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) /
              (2 * (m : ℝ)) = -((p.1 : ℝ) * Real.pi + (j : ℝ) * (2 * Real.pi)) := by
            push_cast; field_simp [hmR.ne']; ring
          rw [harg, Real.cos_neg, Real.cos_add_nat_mul_two_pi, Real.cos_nat_mul_pi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    · simp only [hC0, hC2m, ↓reduceIte]
      set z : ℂ := Complex.exp (2 * Real.pi * (C : ℂ) / (2 * (m : ℂ)) * Complex.I) with hz
      have hz_ne : z ≠ 1 := by
        rw [hz, ne_eq, Complex.exp_eq_one_iff]
        rintro ⟨n, hn⟩
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
        have h1 : (C : ℂ) / (2 * (m : ℂ)) = (n : ℂ) := mul_left_cancel₀ h2piI <| by
          calc (2 * (Real.pi : ℂ) * Complex.I) * ((C : ℂ) / (2 * (m : ℂ)))
              = 2 * Real.pi * (C : ℂ) / (2 * (m : ℂ)) * Complex.I := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
        have h2 : C = n * (2 * (m : ℤ)) := by exact_mod_cast (div_eq_iff h2mC).mp h1
        have hn_ne0 : n ≠ 0 := fun h ↦ by rw [h, zero_mul] at h2; exact hC0 h2
        have hbound : |n| < 2 := by
          have habs : |C| = |n| * (2 * (m : ℤ)) := by
            rw [h2, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (m : ℤ))]
          nlinarith
        have hnb := abs_lt.mp hbound
        have hn_pm : n = 1 ∨ n = -1 := by omega
        rcases hn_pm with rfl | rfl
        · exact hC2m (Or.inl (by omega))
        · exact hC2m (Or.inr (by omega))
      have hzm : z ^ (2 * m) = 1 := by
        rw [hz, ← Complex.exp_nat_mul]
        have harg :
            ((2 * m : ℕ) : ℂ) * (2 * Real.pi * (C : ℂ) / (2 * (m : ℂ)) * Complex.I) =
              (C : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hmC]
        rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I C
      set w0 : ℂ := Complex.exp (Real.pi * (C : ℂ) * (p.1 : ℂ) / (2 * (m : ℂ)) * Complex.I)
      have hsumC : ∑ j ∈ Finset.range (2 * m), w0 * z ^ j = 0 := by
        rw [← Finset.mul_sum, geom_sum_eq hz_ne, hzm, sub_self, zero_div, mul_zero]
      have hre : (∑ j ∈ Finset.range (2 * m), w0 * z ^ j).re = 0 := by rw [hsumC]; rfl
      rw [Complex.re_sum] at hre
      convert hre using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have harg :
          Real.pi * (C : ℂ) * (p.1 : ℂ) / (2 * (m : ℂ)) * Complex.I +
            (j : ℂ) * (2 * Real.pi * (C : ℂ) / (2 * (m : ℂ)) * Complex.I) =
          (((Real.pi * (C : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma sum_sin_mul_sin_parity {m : ℕ} (hm : 0 < m) (p : Fin 2) {A B : ℤ}
    (hA0 : 0 < A) (hAm : A < 2 * (m : ℤ)) (hB0 : 0 < B) (hBm : B < 2 * (m : ℤ)) :
    ∑ j ∈ Finset.range (2 * m),
      Real.sin (Real.pi * (A : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) *
      Real.sin (Real.pi * (B : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) =
    (if A = B then (m : ℝ) else 0) -
      (if A + B = 2 * (m : ℤ) then (-1 : ℝ) ^ p.1 * (m : ℝ) else 0) := by
  have hrew : ∀ j ∈ Finset.range (2 * m),
      Real.sin (Real.pi * (A : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) *
        Real.sin (Real.pi * (B : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) =
      (1 / 2 : ℝ) *
        (Real.cos (Real.pi * ((A - B : ℤ) : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) -
         Real.cos (Real.pi * ((A + B : ℤ) : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) /
           (2 * (m : ℝ)))) := by
    intro j _
    have h1 : Real.pi * ((A - B : ℤ) : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ)) =
        Real.pi * (A : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ)) -
        Real.pi * (B : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ)) := by push_cast; ring
    have h2 : Real.pi * ((A + B : ℤ) : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ)) =
        Real.pi * (A : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ)) +
        Real.pi * (B : ℝ) * (2 * (j : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ)) := by push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsub := sum_cos_parity_mod hm p (C := A - B) (abs_lt.mpr ⟨by omega, by omega⟩)
  have hadd := sum_cos_parity_mod hm p (C := A + B) (abs_lt.mpr ⟨by omega, by omega⟩)
  rw [hsub, hadd]
  have h1 : ¬ (A - B = 2 * (m : ℤ) ∨ A - B = -(2 * (m : ℤ))) := by omega
  have h2 : A + B ≠ 0 := by omega
  have h3 : (A + B = 2 * (m : ℤ) ∨ A + B = -(2 * (m : ℤ))) ↔ A + B = 2 * (m : ℤ) := by omega
  have h4 : (A - B = 0) ↔ A = B := sub_eq_zero
  simp only [h1, h2, h3, h4, ↓reduceIte]
  split_ifs <;> ring

/-- Sine determinant on arbitrary integer vectors $\mu, y : \mathrm{Fin}\, r \to \mathbb{Z}$. -/
noncomputable def soOddSinDet (r m : ℕ) (μ y : Fin r → ℤ) : ℝ :=
  Matrix.det (Matrix.of fun a b : Fin r ↦
    Real.sin (Real.pi * (μ a : ℝ) * (y b : ℝ) / (2 * (m : ℝ))))

lemma soOddSinDet_def (r m : ℕ) (μ y : Fin r → ℤ) :
    soOddSinDet r m μ y = Matrix.det (Matrix.of fun a b : Fin r ↦
      Real.sin (Real.pi * (μ a : ℝ) * (y b : ℝ) / (2 * (m : ℝ)))) := rfl

/-- Full parity-restricted torus sum of products of two type-$B_r$ sine determinants. -/
theorem sum_torus_soOddSinDet {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (w v : soOddAlcove r k) :
    let m := k + 2 * r - 1
    ∑ p : Fin 2, ∑ j : Fin r → Fin (2 * m),
      soOddSinDet r m (soOddTwiceShifted r k w) (fun a ↦ 2 * ((j a).1 : ℤ) + (p.1 : ℤ)) *
      soOddSinDet r m (soOddTwiceShifted r k v) (fun a ↦ 2 * ((j a).1 : ℤ) + (p.1 : ℤ)) =
    if w = v then 2 * (Nat.factorial r : ℝ) * (m : ℝ) ^ r else 0 := by
  intro m
  have hm_pos : 0 < m := by omega
  set μ := soOddTwiceShifted r k w
  set ν := soOddTwiceShifted r k v
  have ⟨hμ0, hμdec, hμ01⟩ := soOddTwiceShifted_bounds hr w
  have ⟨hν0, hνdec, hν01⟩ := soOddTwiceShifted_bounds hr v
  have hμm : ∀ a : Fin r, μ a < 2 * (m : ℤ) := fun a ↦ by
    have h0 : μ a ≤ μ ⟨0, by omega⟩ := by
      rcases eq_or_lt_of_le (show (⟨0, by omega⟩ : Fin r) ≤ a from Nat.zero_le a.1) with h | h
      · rw [← h]
      · exact (hμdec _ _ h).le
    have h1 : 0 < μ ⟨1, by omega⟩ := hμ0 ⟨1, by omega⟩
    have h2 : μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ ≤ 2 * (m : ℤ) - 2 := by
      change soOddTwiceShifted r k w ⟨0, by omega⟩ + soOddTwiceShifted r k w ⟨1, by omega⟩ ≤ _
      omega
    omega
  have hνm : ∀ a : Fin r, ν a < 2 * (m : ℤ) := fun a ↦ by
    have h0 : ν a ≤ ν ⟨0, by omega⟩ := by
      rcases eq_or_lt_of_le (show (⟨0, by omega⟩ : Fin r) ≤ a from Nat.zero_le a.1) with h | h
      · rw [← h]
      · exact (hνdec _ _ h).le
    have h1 : 0 < ν ⟨1, by omega⟩ := hν0 ⟨1, by omega⟩
    have h2 : ν ⟨0, by omega⟩ + ν ⟨1, by omega⟩ ≤ 2 * (m : ℤ) - 2 := by
      change soOddTwiceShifted r k v ⟨0, by omega⟩ + soOddTwiceShifted r k v ⟨1, by omega⟩ ≤ _
      omega
    omega
  have hexpand (p : Fin 2) :
      ∑ j : Fin r → Fin (2 * m),
        soOddSinDet r m μ (fun a ↦ 2 * ((j a).1 : ℤ) + (p.1 : ℤ)) *
        soOddSinDet r m ν (fun a ↦ 2 * ((j a).1 : ℤ) + (p.1 : ℤ)) =
      ∑ σ : Equiv.Perm (Fin r), ∑ τ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ a : Fin r,
            ((if μ (σ a) = ν (τ a) then (m : ℝ) else 0) -
              (if μ (σ a) + ν (τ a) = 2 * (m : ℤ) then (-1 : ℝ) ^ p.1 * (m : ℝ) else 0)) := by
    simp only [soOddSinDet_def, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    calc
      ∑ j : Fin r → Fin (2 * m),
          (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ a : Fin r, Real.sin (Real.pi * (μ (σ a) : ℝ) *
              (((2 * ((j a).1 : ℤ) + (p.1 : ℤ)) : ℤ) : ℝ) / (2 * (m : ℝ)))) *
          (∑ τ : Equiv.Perm (Fin r), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
            ∏ a : Fin r, Real.sin (Real.pi * (ν (τ a) : ℝ) *
              (((2 * ((j a).1 : ℤ) + (p.1 : ℤ)) : ℤ) : ℝ) / (2 * (m : ℝ))))
          = ∑ j : Fin r → Fin (2 * m), ∑ σ : Equiv.Perm (Fin r), ∑ τ : Equiv.Perm (Fin r),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
              ∏ a : Fin r,
                (Real.sin (Real.pi * (μ (σ a) : ℝ) * (2 * ((j a).1 : ℝ) + (p.1 : ℝ)) /
                  (2 * (m : ℝ))) *
                 Real.sin (Real.pi * (ν (τ a) : ℝ) * (2 * ((j a).1 : ℝ) + (p.1 : ℝ)) /
                  (2 * (m : ℝ)))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
            push_cast
            rfl
      _ = ∑ σ : Equiv.Perm (Fin r), ∑ τ : Equiv.Perm (Fin r),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
            ∑ j : Fin r → Fin (2 * m),
              ∏ a : Fin r,
                (Real.sin (Real.pi * (μ (σ a) : ℝ) * (2 * ((j a).1 : ℝ) + (p.1 : ℝ)) /
                  (2 * (m : ℝ))) *
                 Real.sin (Real.pi * (ν (τ a) : ℝ) * (2 * ((j a).1 : ℝ) + (p.1 : ℝ)) /
                  (2 * (m : ℝ)))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ ↦ (Finset.mul_sum ..).symm
      _ = _ := by
            refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
            congr 1
            have hps :
                (∑ j : Fin r → Fin (2 * m),
                  ∏ a : Fin r,
                    (Real.sin (Real.pi * (μ (σ a) : ℝ) * (2 * ((j a).1 : ℝ) + (p.1 : ℝ)) /
                      (2 * (m : ℝ))) *
                     Real.sin (Real.pi * (ν (τ a) : ℝ) * (2 * ((j a).1 : ℝ) + (p.1 : ℝ)) /
                      (2 * (m : ℝ))))) =
                ∏ a : Fin r, ∑ x : Fin (2 * m),
                  Real.sin (Real.pi * (μ (σ a) : ℝ) * (2 * (x.1 : ℝ) + (p.1 : ℝ)) /
                    (2 * (m : ℝ))) *
                  Real.sin (Real.pi * (ν (τ a) : ℝ) * (2 * (x.1 : ℝ) + (p.1 : ℝ)) /
                    (2 * (m : ℝ))) :=
              (Fintype.prod_sum (fun (a : Fin r) (x : Fin (2 * m)) ↦
                Real.sin (Real.pi * (μ (σ a) : ℝ) * (2 * (x.1 : ℝ) + (p.1 : ℝ)) /
                  (2 * (m : ℝ))) *
                Real.sin (Real.pi * (ν (τ a) : ℝ) * (2 * (x.1 : ℝ) + (p.1 : ℝ)) /
                  (2 * (m : ℝ))))).symm
            rw [hps]
            refine Finset.prod_congr rfl fun a _ ↦ ?_
            have hfin : (∑ x : Fin (2 * m),
                Real.sin (Real.pi * (μ (σ a) : ℝ) * (2 * (x.1 : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) *
                Real.sin (Real.pi * (ν (τ a) : ℝ) * (2 * (x.1 : ℝ) + (p.1 : ℝ)) /
                  (2 * (m : ℝ)))) =
              ∑ x ∈ Finset.range (2 * m),
                Real.sin (Real.pi * (μ (σ a) : ℝ) * (2 * (x : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) *
                Real.sin (Real.pi * (ν (τ a) : ℝ) * (2 * (x : ℝ) + (p.1 : ℝ)) /
                  (2 * (m : ℝ))) :=
              Fin.sum_univ_eq_sum_range (fun x : ℕ ↦
                Real.sin (Real.pi * (μ (σ a) : ℝ) * (2 * (x : ℝ) + (p.1 : ℝ)) / (2 * (m : ℝ))) *
                Real.sin (Real.pi * (ν (τ a) : ℝ) * (2 * (x : ℝ) + (p.1 : ℝ)) /
                  (2 * (m : ℝ)))) (2 * m)
            rw [hfin]
            exact sum_sin_mul_sin_parity hm_pos p (hμ0 (σ a)) (hμm (σ a)) (hν0 (τ a)) (hνm (τ a))
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hcomm2 :
      (∑ σ : Equiv.Perm (Fin r), ∑ p : Fin 2, ∑ τ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ a : Fin r,
            ((if μ (σ a) = ν (τ a) then (m : ℝ) else 0) -
              (if μ (σ a) + ν (τ a) = 2 * (m : ℤ) then (-1 : ℝ) ^ p.1 * (m : ℝ) else 0))) =
      ∑ σ : Equiv.Perm (Fin r), ∑ τ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∑ p : Fin 2, ∏ a : Fin r,
            ((if μ (σ a) = ν (τ a) then (m : ℝ) else 0) -
              (if μ (σ a) + ν (τ a) = 2 * (m : ℤ) then (-1 : ℝ) ^ p.1 * (m : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ (Finset.mul_sum ..).symm
  rw [hcomm2]
  have hweq_of_all (σ τ : Equiv.Perm (Fin r)) (hall : ∀ a : Fin r, μ (σ a) = ν (τ a)) :
      w = v ∧ σ = τ := by
    obtain ⟨hστ, hμν⟩ := strictAnti_perm_eq hμdec hνdec hall
    refine ⟨?_, hστ⟩
    apply Subtype.ext; funext x
    have hx := congrFun hμν x
    simp only [soOddTwiceShifted_def] at hx
    omega
  have hinner (σ τ : Equiv.Perm (Fin r)) :
      (∑ p : Fin 2, ∏ a : Fin r,
        ((if μ (σ a) = ν (τ a) then (m : ℝ) else 0) -
          (if μ (σ a) + ν (τ a) = 2 * (m : ℤ) then (-1 : ℝ) ^ p.1 * (m : ℝ) else 0))) =
      if w = v ∧ σ = τ then 2 * (m : ℝ) ^ r else 0 := by
    have hatmost1 : ∀ a b : Fin r,
        μ (σ a) + ν (τ a) = 2 * (m : ℤ) → μ (σ b) + ν (τ b) = 2 * (m : ℤ) → a = b := by
      intro a b ha hb
      by_contra hab
      have hσne : σ a ≠ σ b := fun h ↦ hab (σ.injective h)
      have hτne : τ a ≠ τ b := fun h ↦ hab (τ.injective h)
      have hpair_lt (u : soOddAlcove r k) {x y : Fin r} (hxy : x ≠ y) :
          soOddTwiceShifted r k u x + soOddTwiceShifted r k u y < 2 * (m : ℤ) := by
        have ⟨_, hu_dec, hu_01⟩ := soOddTwiceShifted_bounds hr u
        rcases lt_or_gt_of_ne hxy with hlt | hlt
        · have hx0 : soOddTwiceShifted r k u x ≤ soOddTwiceShifted r k u ⟨0, by omega⟩ := by
            rcases eq_or_lt_of_le (show (⟨0, by omega⟩ : Fin r) ≤ x from Nat.zero_le x.1) with
              h0 | h0
            · rw [← h0]
            · exact (hu_dec _ _ h0).le
          have hy1 : soOddTwiceShifted r k u y ≤ soOddTwiceShifted r k u ⟨1, by omega⟩ := by
            have h1y : (⟨1, by omega⟩ : Fin r) ≤ y := by
              change 1 ≤ y.1; have : x.1 < y.1 := hlt; omega
            rcases eq_or_lt_of_le h1y with h1 | h1
            · rw [← h1]
            · exact (hu_dec _ _ h1).le
          omega
        · have hy0 : soOddTwiceShifted r k u y ≤ soOddTwiceShifted r k u ⟨0, by omega⟩ := by
            rcases eq_or_lt_of_le (show (⟨0, by omega⟩ : Fin r) ≤ y from Nat.zero_le y.1) with
              h0 | h0
            · rw [← h0]
            · exact (hu_dec _ _ h0).le
          have hx1 : soOddTwiceShifted r k u x ≤ soOddTwiceShifted r k u ⟨1, by omega⟩ := by
            have h1x : (⟨1, by omega⟩ : Fin r) ≤ x := by
              change 1 ≤ x.1; have : y.1 < x.1 := hlt; omega
            rcases eq_or_lt_of_le h1x with h1 | h1
            · rw [← h1]
            · exact (hu_dec _ _ h1).le
          omega
      have h1 := hpair_lt w hσne
      have h2 := hpair_lt v hτne
      change soOddTwiceShifted r k w (σ a) + soOddTwiceShifted r k v (τ a) = 2 * (m : ℤ) at ha
      change soOddTwiceShifted r k w (σ b) + soOddTwiceShifted r k v (τ b) = 2 * (m : ℤ) at hb
      omega
    by_cases hex : ∃ a : Fin r, μ (σ a) + ν (τ a) = 2 * (m : ℤ)
    · obtain ⟨a0, ha0⟩ := hex
      have hother : ∀ a : Fin r, a ≠ a0 → μ (σ a) + ν (τ a) ≠ 2 * (m : ℤ) :=
        fun a ha hEq ↦ ha (hatmost1 a a0 hEq ha0)
      by_cases heq0 : μ (σ a0) = ν (τ a0)
      · have hsum_p :
            (∑ p : Fin 2, ∏ a : Fin r,
              ((if μ (σ a) = ν (τ a) then (m : ℝ) else 0) -
                (if μ (σ a) + ν (τ a) = 2 * (m : ℤ) then (-1 : ℝ) ^ p.1 * (m : ℝ) else 0))) =
            2 * (m : ℝ) * ∏ a ∈ Finset.univ.erase a0,
              (if μ (σ a) = ν (τ a) then (m : ℝ) else 0) := by
          have hfac (p : Fin 2) :
              (∏ a : Fin r,
                ((if μ (σ a) = ν (τ a) then (m : ℝ) else 0) -
                  (if μ (σ a) + ν (τ a) = 2 * (m : ℤ) then (-1 : ℝ) ^ p.1 * (m : ℝ) else 0))) =
              ((m : ℝ) - (-1 : ℝ) ^ p.1 * (m : ℝ)) *
                ∏ a ∈ Finset.univ.erase a0, (if μ (σ a) = ν (τ a) then (m : ℝ) else 0) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
            simp only [ha0, ↓reduceIte]
            simp only [heq0, ↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun a ha ↦ ?_
            simp only [hother a (Finset.mem_erase.mp ha).1, ↓reduceIte, sub_zero]
          simp_rw [hfac]
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, pow_zero, one_mul, sub_self, zero_mul, zero_add,
            Fin.val_one, pow_one, neg_one_mul, sub_neg_eq_add]
          ring
        rw [hsum_p]
        by_cases hall : ∀ a : Fin r, μ (σ a) = ν (τ a)
        · have hprod : (∏ a ∈ Finset.univ.erase a0,
              (if μ (σ a) = ν (τ a) then (m : ℝ) else 0)) = (m : ℝ) ^ (r - 1) := by
            have h1 : (∏ a ∈ Finset.univ.erase a0,
                (if μ (σ a) = ν (τ a) then (m : ℝ) else 0)) =
                ∏ _a ∈ Finset.univ.erase a0, (m : ℝ) :=
              Finset.prod_congr rfl fun a _ ↦ by simp only [hall a, ↓reduceIte]
            rw [h1, Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_fin]
          have hweq := hweq_of_all σ τ hall
          rw [hprod]
          simp only [hweq.1, hweq.2, and_self, ↓reduceIte]
          have hr1 : 1 ≤ r := by omega
          calc 2 * (m : ℝ) * (m : ℝ) ^ (r - 1)
              = 2 * ((m : ℝ) ^ 1 * (m : ℝ) ^ (r - 1)) := by ring
            _ = 2 * (m : ℝ) ^ (1 + (r - 1)) := by rw [← pow_add]
            _ = 2 * (m : ℝ) ^ r := by rw [Nat.add_sub_of_le hr1]
        · push Not at hall
          obtain ⟨a1, ha1⟩ := hall
          have ha1_ne : a1 ≠ a0 := fun h ↦ ha1 (h ▸ heq0)
          have hzero : (∏ a ∈ Finset.univ.erase a0,
              (if μ (σ a) = ν (τ a) then (m : ℝ) else 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha1_ne, Finset.mem_univ a1⟩) (by simp [ha1])
          rw [hzero, mul_zero]
          have hnot : ¬ (w = v ∧ σ = τ) := by rintro ⟨rfl, rfl⟩; exact ha1 rfl
          simp [hnot]
      · have hnot : ¬ (w = v ∧ σ = τ) := by rintro ⟨rfl, rfl⟩; exact heq0 rfl
        simp only [hnot, ↓reduceIte]
        have hfac (p : Fin 2) :
            (∏ a : Fin r,
              ((if μ (σ a) = ν (τ a) then (m : ℝ) else 0) -
                (if μ (σ a) + ν (τ a) = 2 * (m : ℤ) then (-1 : ℝ) ^ p.1 * (m : ℝ) else 0))) =
            -((-1 : ℝ) ^ p.1 * (m : ℝ)) *
              ∏ a ∈ Finset.univ.erase a0, (if μ (σ a) = ν (τ a) then (m : ℝ) else 0) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
          simp only [ha0, ↓reduceIte]
          simp only [heq0, ↓reduceIte, zero_sub]
          congr 1
          refine Finset.prod_congr rfl fun a ha ↦ ?_
          simp only [hother a (Finset.mem_erase.mp ha).1, ↓reduceIte, sub_zero]
        simp_rw [hfac]
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, neg_neg]
        ring
    · push Not at hex
      have hfac (p : Fin 2) :
          (∏ a : Fin r,
            ((if μ (σ a) = ν (τ a) then (m : ℝ) else 0) -
              (if μ (σ a) + ν (τ a) = 2 * (m : ℤ) then (-1 : ℝ) ^ p.1 * (m : ℝ) else 0))) =
          ∏ a : Fin r, (if μ (σ a) = ν (τ a) then (m : ℝ) else 0) :=
        Finset.prod_congr rfl fun a _ ↦ by simp [hex a]
      simp_rw [hfac]
      rw [Fin.sum_univ_two]
      by_cases hall : ∀ a : Fin r, μ (σ a) = ν (τ a)
      · have hweq := hweq_of_all σ τ hall
        have h1 : (∏ a : Fin r, (if μ (σ a) = ν (τ a) then (m : ℝ) else 0)) =
            ∏ _a : Fin r, (m : ℝ) :=
          Finset.prod_congr rfl fun a _ ↦ by simp only [hall a, ↓reduceIte]
        rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp only [hweq.1, hweq.2, and_self, ↓reduceIte]
        ring
      · push Not at hall
        obtain ⟨a1, ha1⟩ := hall
        have hnot : ¬ (w = v ∧ σ = τ) := by rintro ⟨rfl, rfl⟩; exact ha1 rfl
        have hzero : (∏ a : Fin r, (if μ (σ a) = ν (τ a) then (m : ℝ) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a1) (by simp [ha1])
        simp [hnot, hzero]
  simp_rw [hinner]
  by_cases hwv : w = v
  · subst hwv
    simp only [true_and, ↓reduceIte]
    have hdiag : ∀ σ : Equiv.Perm (Fin r),
        (∑ τ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
            if σ = τ then 2 * (m : ℝ) ^ r else 0) =
        2 * (m : ℝ) ^ r := by
      intro σ
      rw [Finset.sum_eq_single σ]
      · simp only [↓reduceIte]
        have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsq, one_mul]
      · intro τ _ hτσ; simp [Ne.symm hτσ]
      · intro h; exact (h (Finset.mem_univ σ)).elim
    simp_rw [hdiag]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp [hwv]

end CategoryTheory
