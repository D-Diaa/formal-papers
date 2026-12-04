module

public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Analytic and Unitary Properties of Affine $\mathfrak{so}_{2r}$ Kac--Peterson Data

Proves the even-signed Weyl-group Leibniz expansion (`two_pow_cosDet_add_sinDet_eq_weylSum`),
the Chebyshev--Vandermonde Weyl denominator formula (`det_cos_mul_eq_vandermonde`), strict
positivity of vacuum entries `soEvenSMatrixKP r k (soEvenUnit r k) v`, affine wall vanishing,
and Hermitian unitarity of `soEvenSMatrixKP` and `soEvenSMatrix` for $r \ge 4$, $k \ge 1$.
-/

@[expose] public section

namespace CategoryTheory
open scoped BigOperators Matrix

/-! ### The Even-Signed Weyl Group $W(D_r)$ and Leibniz Expansion -/

/-- Even-signed permutation group $W(D_r)$ as pairs `(σ, s)` of a permutation `σ : Perm (Fin r)`
and a sign vector `s : Fin r → Bool` with evenly many `true` entries (interpreted as `-1`). -/
abbrev SoEvenWeyl (r : ℕ) : Type :=
  Equiv.Perm (Fin r) × { s : Fin r → Bool // Even (Finset.univ.filter fun a ↦ s a).card }

/-- Sign value `+1` (for `false`) or `-1` (for `true`) in `ℤ`. -/
def boolSign (b : Bool) : ℤ := if b then -1 else 1

@[simp] lemma boolSign_false : boolSign false = 1 := rfl
@[simp] lemma boolSign_true : boolSign true = -1 := rfl
@[simp] lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by cases b <;> rfl
@[simp] lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> decide
@[simp] lemma boolSign_xor (a b : Bool) :
    boolSign (xor a b) = boolSign a * boolSign b := by cases a <;> cases b <;> decide
lemma boolSign_ne_zero (b : Bool) : boolSign b ≠ 0 := by cases b <;> decide

/-- Product of `boolSign (s a)` over `Fin r` is `(-1) ^ #{a | s a}`. -/
lemma prod_boolSign_eq_neg_one_pow {r : ℕ} (s : Fin r → Bool) :
    ∏ a : Fin r, (boolSign (s a) : ℂ) = (-1 : ℂ) ^ (Finset.univ.filter fun a ↦ s a).card := by
  have h1 : ∀ a : Fin r, (boolSign (s a) : ℂ) = if s a then (-1 : ℂ) else 1 := fun a ↦ by
    cases s a <;> simp [boolSign]
  simp_rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- For an even-sign vector, `∏ a, boolSign (s a) = 1`. -/
lemma prod_boolSign_of_even {r : ℕ} {s : Fin r → Bool}
    (hs : Even (Finset.univ.filter fun a ↦ s a).card) :
    ∏ a : Fin r, (boolSign (s a) : ℂ) = 1 := by
  rw [prod_boolSign_eq_neg_one_pow, hs.neg_one_pow]

/-- For an odd-sign vector, `∏ a, boolSign (s a) = -1`. -/
lemma prod_boolSign_of_odd {r : ℕ} {s : Fin r → Bool}
    (hs : Odd (Finset.univ.filter fun a ↦ s a).card) :
    ∏ a : Fin r, (boolSign (s a) : ℂ) = -1 := by
  rw [prod_boolSign_eq_neg_one_pow, hs.neg_one_pow]

/-- Action of `g = (σ, s) ∈ W(D_r)` on integer vectors: `(g · y)_a = boolSign (s a) * y (σ a)`. -/
def soEvenWeylAct {r : ℕ} (g : SoEvenWeyl r) (y : Fin r → ℤ) (a : Fin r) : ℤ :=
  boolSign (g.2.1 a) * y (g.1 a)

@[simp] lemma soEvenWeylAct_apply {r : ℕ} (g : SoEvenWeyl r) (y : Fin r → ℤ) (a : Fin r) :
    soEvenWeylAct g y a = boolSign (g.2.1 a) * y (g.1 a) := rfl

/-- Alternating Weyl sum for $D_r$ on integer vectors `x, y : Fin r → ℤ` with denominator `2 m`. -/
noncomputable def soEvenWeylSum (r m : ℕ) (x y : Fin r → ℤ) : ℂ :=
  ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
    Complex.exp (-Complex.I * Real.pi *
      (∑ a : Fin r, (x a : ℂ) * (boolSign (g.2.1 a) : ℂ) * (y (g.1 a) : ℂ)) / (2 * (m : ℂ)))

lemma soEvenWeylSum_def (r m : ℕ) (x y : Fin r → ℤ) :
    soEvenWeylSum r m x y =
      ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
        Complex.exp (-Complex.I * Real.pi *
          (∑ a : Fin r, (x a : ℂ) * (boolSign (g.2.1 a) : ℂ) * (y (g.1 a) : ℂ)) /
            (2 * (m : ℂ))) := rfl

/-- Product expansion of `2 ^ r * det (cos θ) + (-2 * I) ^ r * det (sin θ)` into the
even-signed Weyl sum over `SoEvenWeyl r`. -/
theorem two_pow_cosDet_add_sinDet_eq_weylSum {r : ℕ} (θ : Fin r → Fin r → ℝ) :
    (2 : ℂ) ^ r * ((Matrix.det (Matrix.of fun a b : Fin r ↦ Real.cos (θ a b)) : ℝ) : ℂ) +
      (-2 * Complex.I) ^ r *
        ((Matrix.det (Matrix.of fun a b : Fin r ↦ Real.sin (θ a b)) : ℝ) : ℂ) =
    2 * ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
      Complex.exp (-Complex.I * ∑ a : Fin r, (boolSign (g.2.1 a) : ℂ) * (θ a (g.1 a) : ℂ)) := by
  classical
  have hcos : ∀ z : ℝ, (2 : ℂ) * (Real.cos z : ℂ) =
      ∑ b : Bool, Complex.exp (-Complex.I * (boolSign b : ℂ) * (z : ℂ)) := fun z ↦ by
    rw [Fintype.sum_bool, boolSign_true, boolSign_false]
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg, Complex.ofReal_cos,
      Complex.cos]
    ring_nf
  have hsin : ∀ z : ℝ, (-2 * Complex.I) * (Real.sin z : ℂ) =
      ∑ b : Bool, (boolSign b : ℂ) * Complex.exp (-Complex.I * (boolSign b : ℂ) * (z : ℂ)) :=
    fun z ↦ by
      rw [Fintype.sum_bool, boolSign_true, boolSign_false]
      simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg, one_mul, neg_mul,
        Complex.ofReal_sin, Complex.sin]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [Complex.I_ne_zero]
      ring_nf; rw [hI]; ring
  have hdetC : (2 : ℂ) ^ r *
        ((Matrix.det (Matrix.of fun a b : Fin r ↦ Real.cos (θ a b)) : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin r), ∑ s : Fin r → Bool, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        Complex.exp (-Complex.I * ∑ a : Fin r, (boolSign (s a) : ℂ) * (θ a (σ a) : ℂ)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply', Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod,
      Matrix.transpose_apply, Matrix.of_apply]
    have hpow : (2 : ℂ) ^ r = ∏ _ : Fin r, (2 : ℂ) := by simp
    rw [mul_left_comm, hpow, ← Finset.prod_mul_distrib]
    simp_rw [hcos, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1; rw [← Complex.exp_sum]
    exact congrArg Complex.exp (Finset.sum_congr rfl fun a _ ↦ by ring)
  have hdetS : (-2 * Complex.I) ^ r *
        ((Matrix.det (Matrix.of fun a b : Fin r ↦ Real.sin (θ a b)) : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin r), ∑ s : Fin r → Bool, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ a : Fin r, (boolSign (s a) : ℂ)) *
        Complex.exp (-Complex.I * ∑ a : Fin r, (boolSign (s a) : ℂ) * (θ a (σ a) : ℂ)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply', Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod,
      Matrix.transpose_apply, Matrix.of_apply]
    have hpow : (-2 * Complex.I) ^ r = ∏ _ : Fin r, (-2 * Complex.I) := by simp
    rw [mul_left_comm, hpow, ← Finset.prod_mul_distrib]
    simp_rw [hsin, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, mul_assoc]
    congr 2; exact congrArg Complex.exp (Finset.sum_congr rfl fun a _ ↦ by ring)
  rw [hdetC, hdetS, ← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  let P : (Fin r → Bool) → Prop := fun s ↦ Even (Finset.univ.filter fun a ↦ s a).card
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) P]
  have hodd : ∑ s ∈ Finset.univ.filter (fun s ↦ ¬ P s),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          Complex.exp (-Complex.I * ∑ a : Fin r, (boolSign (s a) : ℂ) * (θ a (σ a) : ℂ)) +
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ a : Fin r, (boolSign (s a) : ℂ)) *
          Complex.exp (-Complex.I * ∑ a : Fin r, (boolSign (s a) : ℂ) * (θ a (σ a) : ℂ))) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have ho : Odd (Finset.univ.filter fun a ↦ s a).card :=
      Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hs).2
    rw [prod_boolSign_of_odd ho]; ring
  rw [hodd, add_zero]
  refine Finset.sum_bij (fun s hs ↦ ⟨s, (Finset.mem_filter.mp hs).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun s _ ↦ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩) (fun s hs ↦ ?_)
  rw [prod_boolSign_of_even (Finset.mem_filter.mp hs).2]; ring

/-- Level-dependent denominator $m = k + 2r - 2$ for $\mathfrak{so}_{2r}$ at level $k$. -/
def soEvenModulus (r k : ℕ) : ℕ := k + 2 * r - 2

lemma soEvenModulus_def (r k : ℕ) : soEvenModulus r k = k + 2 * r - 2 := rfl

lemma soEvenModulus_pos {r k : ℕ} (hr : 4 ≤ r) : 0 < soEvenModulus r k := by
  rw [soEvenModulus_def]; omega

lemma soEvenModulus_cast_real {r k : ℕ} (hr : 4 ≤ r) :
    (soEvenModulus r k : ℝ) = (k : ℝ) + 2 * (r : ℝ) - 2 := by
  rw [soEvenModulus_def, Nat.cast_sub (by omega : 2 ≤ k + 2 * r)]; push_cast; ring

lemma soEvenModulus_cast_complex {r k : ℕ} (hr : 4 ≤ r) :
    (soEvenModulus r k : ℂ) = (k : ℂ) + 2 * (r : ℂ) - 2 := by
  rw [soEvenModulus_def, Nat.cast_sub (by omega : 2 ≤ k + 2 * r)]; push_cast; ring

/-- Exact Weyl-sum formula for the Kac--Peterson $S$-matrix `soEvenSMatrixKP`. -/
theorem soEvenSMatrixKP_eq_weylSum {r k : ℕ} (hr : 4 ≤ r) (w v : soEvenAlcove r k) :
    soEvenSMatrixKP r k w v =
      (Complex.I ^ (r * (r - 1)) /
        (2 * (((soEvenModulus r k : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ))) *
      soEvenWeylSum r (soEvenModulus r k)
        (soEvenTwiceShifted r k w) (soEvenTwiceShifted r k v) := by
  rw [soEvenSMatrixKP_def, soEvenCosDet_def, soEvenSinDet_def,
    two_pow_cosDet_add_sinDet_eq_weylSum, ← soEvenModulus_cast_real hr]
  have harg : ∀ g : SoEvenWeyl r,
      -Complex.I * ∑ a : Fin r, (boolSign (g.2.1 a) : ℂ) * (soEvenAngle r k w v a (g.1 a) : ℂ) =
      -Complex.I * Real.pi *
        (∑ a : Fin r, (soEvenTwiceShifted r k w a : ℂ) * (boolSign (g.2.1 a) : ℂ) *
          (soEvenTwiceShifted r k v (g.1 a) : ℂ)) / (2 * (soEvenModulus r k : ℂ)) := fun g ↦ by
    have hm : (soEvenModulus r k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (soEvenModulus_pos hr).ne'
    rw [Finset.mul_sum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [soEvenAngle_def, ← soEvenModulus_cast_real hr]
    push_cast; field_simp [hm]
  simp_rw [harg]
  change _ * (2 * soEvenWeylSum r (soEvenModulus r k) _ _) = _
  have hm : ((((soEvenModulus r k : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ)) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (soEvenModulus_pos hr)) _).ne'
  field_simp [hm]; ring

/-! ### Chebyshev--Vandermonde Weyl Denominator Formula and Positivity -/

private lemma sign_revPerm_cast_real (r : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : ℝ) = (-1 : ℝ) ^ (r * (r - 1) / 2) := by
  let V : Matrix (Fin r) (Fin r) ℝ := Matrix.vandermonde fun i : Fin r ↦ (i.1 : ℝ)
  have hV_pos : 0 < V.det := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b hb ↦ ?_
    have hab : a < b := Finset.mem_Ioi.mp hb
    exact sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hperm : (V.submatrix Fin.revPerm id).det =
      ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : ℝ) * V.det := by
    have h := Matrix.det_permute (Fin.revPerm (n := r)) V
    simpa [Matrix.submatrix, Units.smul_def] using h
  have hrevV : V.submatrix Fin.revPerm id =
      Matrix.vandermonde fun i : Fin r ↦ ((Fin.revPerm i).1 : ℝ) := by
    ext a b; simp [V, Matrix.vandermonde_apply]
  have hcalc : (V.submatrix Fin.revPerm id).det = (-1 : ℝ) ^ (r * (r - 1) / 2) * V.det := by
    rw [hrevV, Matrix.det_vandermonde, Matrix.det_vandermonde]
    have hneg : ∀ a : Fin r, ∏ b ∈ Finset.Ioi a,
          (((Fin.revPerm b).1 : ℝ) - ((Fin.revPerm a).1 : ℝ)) =
        ∏ b ∈ Finset.Ioi a,
          ((-1 : ℝ) * (((Fin.revPerm a).1 : ℝ) - ((Fin.revPerm b).1 : ℝ))) := fun a ↦
      Finset.prod_congr rfl fun _ _ ↦ by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    congr 1
    · congr 1
      have hcard : ∀ a : Fin r, (Finset.Ioi a).card = r - 1 - a.1 := fun a ↦ by
        rw [Fin.card_Ioi]
      simp_rw [hcard]
      have hrevsum : ∑ a : Fin r, (r - 1 - a.1) = ∑ a : Fin r, a.1 := by
        refine Fintype.sum_equiv Fin.revPerm _ _ fun a ↦ ?_
        simp only [Fin.revPerm_apply, Fin.val_rev]; omega
      rw [hrevsum, Fin.sum_univ_eq_sum_range (fun n ↦ n), Finset.sum_range_id]
    · rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ ↦ ⟨Fin.revPerm p.2, Fin.revPerm p.1⟩)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and,
          Fin.revPerm_apply, Fin.rev_lt_rev] at hp ⊢
        exact hp
      · cases p₁; cases p₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        obtain ⟨h2, h1⟩ := h
        exact Sigma.ext (Fin.revPerm.injective h1) (heq_of_eq (Fin.revPerm.injective h2))
      · refine ⟨⟨Fin.revPerm q.2, Fin.revPerm q.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and,
            Fin.revPerm_apply, Fin.rev_lt_rev] at hq ⊢
          exact hq
        · simp [Fin.revPerm_apply]
  exact mul_right_cancel₀ hV_pos.ne' (hperm.symm.trans hcalc)

/-- The determinant `det_{a, b} (cos ((r - 1 - a) * x b))` evaluates to the Chebyshev--Vandermonde
product `(-1) ^ (r*(r-1)/2) * 2 ^ ((r-1)*(r-2)/2) * ∏_{a < b} (cos (x b) - cos (x a))`. -/
theorem det_cos_mul_eq_vandermonde {r : ℕ} (x : Fin r → ℝ) :
    Matrix.det (Matrix.of fun a b : Fin r ↦ Real.cos (((r - 1 - a.1 : ℕ) : ℝ) * x b)) =
      (-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ ((r - 1) * (r - 2) / 2) *
        ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (Real.cos (x b) - Real.cos (x a)) := by
  let rev : Equiv.Perm (Fin r) := Fin.revPerm
  have hrev_val : ∀ a : Fin r, (r - 1 - (rev a).1 : ℕ) = a.1 := fun a ↦ by
    simp only [rev, Fin.revPerm_apply, Fin.val_rev]; omega
  let M₁ : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun a b ↦ Real.cos (((r - 1 - a.1 : ℕ) : ℝ) * x b)
  let M₂ : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun a b ↦ Real.cos ((a.1 : ℝ) * x b)
  have hM12 : M₁.submatrix rev id = M₂ := by
    ext a b; simp [M₁, M₂, hrev_val]
  have hdet12 : M₁.det = ((Equiv.Perm.sign rev : ℤ) : ℝ) * M₂.det := by
    have h : M₂.det = ((Equiv.Perm.sign rev : ℤ) : ℝ) * M₁.det := by
      have hp := Matrix.det_permute rev M₁
      rw [← hM12]
      simpa [Matrix.submatrix, Units.smul_def] using hp
    have hsq : ((Equiv.Perm.sign rev : ℤ) : ℝ) * ((Equiv.Perm.sign rev : ℤ) : ℝ) = 1 := by
      exact_mod_cast (by cases Int.units_eq_one_or (Equiv.Perm.sign rev) <;> simp_all :
        (Equiv.Perm.sign rev : ℤ) * (Equiv.Perm.sign rev : ℤ) = 1)
    rw [h, ← mul_assoc, hsq, one_mul]
  let L : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun a j ↦ (Polynomial.Chebyshev.T ℝ (a.1 : ℤ)).coeff j.1
  let V : Matrix (Fin r) (Fin r) ℝ := (Matrix.vandermonde fun b : Fin r ↦ Real.cos (x b))ᵀ
  have hM2 : M₂ = L * V := by
    ext a b
    simp only [M₂, L, V, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply]
    have hT := Polynomial.Chebyshev.T_real_cos (θ := x b) (n := (a.1 : ℤ))
    simp only [Int.cast_natCast] at hT
    rw [← hT, Polynomial.eval_eq_sum_range' (n := r)
      (by rw [Polynomial.Chebyshev.natDegree_T]; exact a.2)]
    rw [Fin.sum_univ_eq_sum_range fun j ↦
      (Polynomial.Chebyshev.T ℝ (a.1 : ℤ)).coeff j * Real.cos (x b) ^ j]
  have hL_tri : L.IsLowerTriangular := by
    intro a j hlt
    simp only [L, Matrix.of_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Polynomial.Chebyshev.natDegree_T]; exact hlt)
  have hL_det : L.det = (2 : ℝ) ^ ((r - 1) * (r - 2) / 2) := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    have hdiag : ∀ a : Fin r, L a a = (2 : ℝ) ^ (a.1 - 1) := fun a ↦ by
      simp only [L, Matrix.of_apply]
      have hlc := Polynomial.Chebyshev.leadingCoeff_T (R := ℝ) (a.1 : ℤ)
      rw [Polynomial.leadingCoeff, Polynomial.Chebyshev.natDegree_T] at hlc
      simpa using hlc
    simp_rw [hdiag, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ n - 1)]
    cases r with
    | zero => simp
    | succ r' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_sub, add_zero, Nat.add_sub_cancel]
      rw [Finset.sum_range_id]
      have hsub : r' + 1 - 2 = r' - 1 := by omega
      rw [hsub]
  have hV_det : V.det = ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (Real.cos (x b) - Real.cos (x a)) := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
  rw [show Matrix.det (Matrix.of fun a b : Fin r ↦ Real.cos (((r - 1 - a.1 : ℕ) : ℝ) * x b)) =
    M₁.det from rfl, hdet12, hM2, Matrix.det_mul, hL_det, hV_det, sign_revPerm_cast_real]
  ring

/-- Vacuum sine determinant vanishes identically because row `r - 1` has angle `0`. -/
theorem soEvenSinDet_unit_left {r k : ℕ} (hr : 0 < r) (v : soEvenAlcove r k) :
    soEvenSinDet r k (soEvenUnit r k) v = 0 := by
  rw [soEvenSinDet_def]
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨r - 1, by omega⟩ fun b ↦ ?_
  simp only [Matrix.of_apply, soEvenAngle_def, soEvenTwiceShifted_def, soEvenUnit_val,
    Pi.zero_apply, zero_add]
  have hzero : (r : ℤ) - 1 - ((r - 1 : ℕ) : ℤ) = 0 := by omega
  rw [hzero]; simp

/-- Vacuum cosine determinant evaluated via the Chebyshev--Vandermonde product formula. -/
theorem soEvenCosDet_unit_left {r k : ℕ} (hr : 4 ≤ r) (v : soEvenAlcove r k) :
    soEvenCosDet r k (soEvenUnit r k) v =
      (-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ ((r - 1) * (r - 2) / 2) *
        ∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
          (Real.cos (Real.pi * (soEvenTwiceShifted r k v b : ℝ) / (soEvenModulus r k : ℝ)) -
            Real.cos (Real.pi * (soEvenTwiceShifted r k v a : ℝ) / (soEvenModulus r k : ℝ))) := by
  rw [soEvenCosDet_def]
  have hmat : (Matrix.of fun a b : Fin r ↦ Real.cos (soEvenAngle r k (soEvenUnit r k) v a b)) =
      Matrix.of fun a b : Fin r ↦ Real.cos (((r - 1 - a.1 : ℕ) : ℝ) *
        (Real.pi * (soEvenTwiceShifted r k v b : ℝ) / (soEvenModulus r k : ℝ))) := by
    ext a b
    simp only [Matrix.of_apply, soEvenAngle_def, soEvenTwiceShifted_def, soEvenUnit_val,
      Pi.zero_apply, zero_add, ← soEvenModulus_cast_real hr]
    congr 1
    have hsub : ((r - 1 - a.1 : ℕ) : ℝ) = (r : ℝ) - 1 - (a.1 : ℝ) := by
      have ha : a.1 ≤ r - 1 := by omega
      rw [Nat.cast_sub ha, Nat.cast_sub (by omega : 1 ≤ r)]; simp
    rw [hsub]; push_cast; ring
  rw [hmat, det_cos_mul_eq_vandermonde]

/-- For every alcove weight `v`, the shifted coordinates satisfy `|s_b| < s_a` for `a < b` and
`s_0 + s_1 < 2 m`. -/
lemma soEvenTwiceShifted_bounds {r k : ℕ} (hr : 4 ≤ r) (v : soEvenAlcove r k) :
    (∀ a b : Fin r, a < b → |soEvenTwiceShifted r k v b| < soEvenTwiceShifted r k v a) ∧
    soEvenTwiceShifted r k v ⟨0, by omega⟩ + soEvenTwiceShifted r k v ⟨1, by omega⟩ <
      2 * (soEvenModulus r k : ℤ) := by
  have hv := (isSoEvenAlcove_iff r k v.1).mp v.2
  constructor
  · intro a b hab
    rw [soEvenTwiceShifted_def, soEvenTwiceShifted_def]
    have h1 := hv.2.2.1 a b hab
    have h2 : (a.1 : ℤ) < (b.1 : ℤ) := Nat.cast_lt.mpr hab
    have h3 : (b.1 : ℤ) ≤ (r : ℤ) - 1 := by omega
    rw [abs_lt]; constructor <;> linarith [abs_le.mp h1]
  · rw [soEvenTwiceShifted_def, soEvenTwiceShifted_def, soEvenModulus_def]
    have h4 := hv.2.2.2 (by omega : 1 < r)
    have hsub : ((k + 2 * r - 2 : ℕ) : ℤ) = (k : ℤ) + 2 * (r : ℤ) - 2 := by omega
    simp only [Nat.cast_zero, Nat.cast_one] at *
    rw [hsub]; linarith

/-- Every vacuum Kac--Peterson entry `soEvenSMatrixKP r k (soEvenUnit r k) v` is real and
strictly positive. -/
theorem soEvenSMatrixKP_unit_left_eq_real_pos {r k : ℕ} (hr : 4 ≤ r) (v : soEvenAlcove r k) :
    ∃ d : ℝ, 0 < d ∧ soEvenSMatrixKP r k (soEvenUnit r k) v = (d : ℂ) := by
  have hIpow : Complex.I ^ (r * (r - 1)) * ((-1 : ℂ) ^ (r * (r - 1) / 2)) = 1 := by
    have hev : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
      have h : Even (r * (r - 1)) := Nat.even_mul_pred_self r
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp h)
    calc Complex.I ^ (r * (r - 1)) * (-1 : ℂ) ^ (r * (r - 1) / 2)
        = (Complex.I ^ 2) ^ (r * (r - 1) / 2) * (-1 : ℂ) ^ (r * (r - 1) / 2) := by
          rw [← pow_mul, hev]
      _ = (-1 * -1 : ℂ) ^ (r * (r - 1) / 2) := by rw [Complex.I_sq, ← mul_pow]
      _ = 1 := by norm_num
  let x : Fin r → ℝ := fun a ↦
    Real.pi * (soEvenTwiceShifted r k v a : ℝ) / (soEvenModulus r k : ℝ)
  let P : ℝ := ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (Real.cos (x b) - Real.cos (x a))
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b hb ↦ ?_
    have hab : a < b := Finset.mem_Ioi.mp hb
    have hbnds := soEvenTwiceShifted_bounds hr v
    have hlt := hbnds.1 a b hab
    have hm_pos : (0 : ℝ) < (soEvenModulus r k : ℝ) := Nat.cast_pos.mpr (soEvenModulus_pos hr)
    have hs_pos : 0 < soEvenTwiceShifted r k v a := by
      have := abs_nonneg (soEvenTwiceShifted r k v b); omega
    have hsum_lt : soEvenTwiceShifted r k v a + |soEvenTwiceShifted r k v b| <
        2 * (soEvenModulus r k : ℤ) := by
      have h0 : soEvenTwiceShifted r k v a ≤ soEvenTwiceShifted r k v ⟨0, by omega⟩ := by
        rcases eq_or_lt_of_le (Nat.zero_le a.1) with ha0 | ha0
        · have : a = ⟨0, by omega⟩ := Fin.ext ha0.symm; rw [this]
        · exact le_of_lt ((abs_lt.mp (hbnds.1 ⟨0, by omega⟩ a ha0)).2)
      have h1 : |soEvenTwiceShifted r k v b| ≤ soEvenTwiceShifted r k v ⟨1, by omega⟩ := by
        rcases lt_trichotomy (1 : ℕ) b.1 with hb1 | hb1 | hb1
        · exact le_of_lt (hbnds.1 ⟨1, by omega⟩ b hb1)
        · have hb_eq : b = ⟨1, by omega⟩ := Fin.ext hb1.symm
          rw [hb_eq, abs_of_pos]
          have h12 := hbnds.1 ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          have hnn := abs_nonneg (soEvenTwiceShifted r k v ⟨2, by omega⟩); omega
        · omega
      linarith [hbnds.2]
    have hxa_pos : 0 < x a := by dsimp only [x]; positivity
    have hxb_lt : |x b| < x a := by
      dsimp only [x]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos, ← Int.cast_abs]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (Int.cast_lt.mpr hlt) Real.pi_pos) hm_pos
    have hsum_pi : x a + |x b| < 2 * Real.pi := by
      dsimp only [x]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos, ← Int.cast_abs,
        ← add_div, ← mul_add, div_lt_iff₀ hm_pos]
      have hcast2 : ((soEvenTwiceShifted r k v a + |soEvenTwiceShifted r k v b| : ℤ) : ℝ) <
          ((2 * (soEvenModulus r k : ℤ) : ℤ) : ℝ) := Int.cast_lt.mpr hsum_lt
      push_cast at hcast2
      rw [Int.cast_abs]
      nlinarith [Real.pi_pos]
    have hdiff : Real.cos (x b) - Real.cos (x a) =
        2 * Real.sin ((x a + |x b|) / 2) * Real.sin ((x a - |x b|) / 2) := by
      rw [← Real.cos_abs (x b), Real.cos_sub_cos]
      have h1 : (|x b| + x a) / 2 = (x a + |x b|) / 2 := by ring
      have h2 : (|x b| - x a) / 2 = -((x a - |x b|) / 2) := by ring
      rw [h1, h2, Real.sin_neg]; ring
    rw [hdiff]
    have hs1 : 0 < Real.sin ((x a + |x b|) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [abs_nonneg (x b)]) (by linarith)
    have hs2 : 0 < Real.sin ((x a - |x b|) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_nonneg (x b)])
    positivity
  refine ⟨(2 : ℝ) ^ r * (2 : ℝ) ^ ((r - 1) * (r - 2) / 2) * P /
      (4 * (soEvenModulus r k : ℝ) ^ ((r : ℝ) / 2)), ?_, ?_⟩
  · have hm_pos : (0 : ℝ) < (soEvenModulus r k : ℝ) ^ ((r : ℝ) / 2) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (soEvenModulus_pos hr)) _
    positivity
  · rw [soEvenSMatrixKP_def, soEvenSinDet_unit_left (by omega) v, Complex.ofReal_zero, mul_zero,
      add_zero, soEvenCosDet_unit_left hr v, ← soEvenModulus_cast_real hr]
    change Complex.I ^ (r * (r - 1)) / (4 * (((soEvenModulus r k : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ)) *
        ((2 : ℂ) ^ r * (((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ ((r - 1) * (r - 2) / 2) * P :
          ℝ) : ℂ)) = _
    push_cast
    have hmove : Complex.I ^ (r * (r - 1)) /
        (4 * (((soEvenModulus r k : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ)) *
        ((2 : ℂ) ^ r * ((-1 : ℂ) ^ (r * (r - 1) / 2) * (2 : ℂ) ^ ((r - 1) * (r - 2) / 2) *
          (P : ℂ))) =
        (Complex.I ^ (r * (r - 1)) * (-1 : ℂ) ^ (r * (r - 1) / 2)) *
          ((2 : ℂ) ^ r * (2 : ℂ) ^ ((r - 1) * (r - 2) / 2) * (P : ℂ) /
            (4 * (((soEvenModulus r k : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ))) := by ring
    rw [hmove, hIpow, one_mul]

/-- The vacuum entry `soEvenSMatrixKP r k (soEvenUnit r k) (soEvenUnit r k)` is nonzero. -/
theorem soEvenSMatrixKP_unit_unit_ne_zero {r k : ℕ} (hr : 4 ≤ r) :
    soEvenSMatrixKP r k (soEvenUnit r k) (soEvenUnit r k) ≠ 0 := by
  obtain ⟨d, hd, hEq⟩ := soEvenSMatrixKP_unit_left_eq_real_pos hr (soEvenUnit r k)
  rw [hEq]; exact Complex.ofReal_ne_zero.mpr hd.ne'

/-- Every normalized vacuum $S$-matrix entry `soEvenSMatrix r k (soEvenUnit r k) v` is real
and strictly positive. -/
theorem soEvenSMatrix_unit_left_eq_real_pos {r k : ℕ} (hr : 4 ≤ r) (v : soEvenAlcove r k) :
    ∃ d : ℝ, 0 < d ∧ soEvenSMatrix r k (soEvenUnit r k) v = (d : ℂ) := by
  obtain ⟨d₁, hd₁, h₁⟩ := soEvenSMatrixKP_unit_left_eq_real_pos hr v
  obtain ⟨d₀, hd₀, h₀⟩ := soEvenSMatrixKP_unit_left_eq_real_pos hr (soEvenUnit r k)
  refine ⟨d₁ / d₀, div_pos hd₁ hd₀, ?_⟩
  rw [soEvenSMatrix_def, h₁, h₀, Complex.ofReal_div]

/-! ### Weyl-Group Equivariance, Period Lattice, and Discrete Fourier Orthogonality -/

/-- Parity-homogeneous doubled weight lattice $2P(D_r) \subset \mathbb{Z}^r$. -/
def IsSoEvenLattice (r : ℕ) (x : Fin r → ℤ) : Prop :=
  ∀ a b : Fin r, x a % 2 = x b % 2

/-- Period sublattice $L_m = \{ y \in (2m\mathbb{Z})^r \mid \sum_a y_a / (2m) \text{ even} \}$. -/
def IsSoEvenPeriod (r m : ℕ) (x : Fin r → ℤ) : Prop :=
  (∀ a : Fin r, (2 * (m : ℤ)) ∣ x a) ∧ Even (∑ a : Fin r, x a / (2 * (m : ℤ)))

/-- Regularity predicate: no two distinct coordinates satisfy $x_a \equiv \pm x_b \pmod{2m}$. -/
def IsSoEvenReg (r m : ℕ) (x : Fin r → ℤ) : Prop :=
  ∀ a b : Fin r, a ≠ b → ¬ ((2 * (m : ℤ)) ∣ (x a - x b)) ∧ ¬ ((2 * (m : ℤ)) ∣ (x a + x b))

private lemma even_card_filter_iff_prod_eq_one {r : ℕ} (s : Fin r → Bool) :
    Even (Finset.univ.filter fun a ↦ s a).card ↔ ∏ a : Fin r, (boolSign (s a) : ℂ) = 1 := by
  rw [prod_boolSign_eq_neg_one_pow]
  constructor
  · intro h; exact h.neg_one_pow
  · intro h
    rcases Nat.even_or_odd (Finset.univ.filter fun a ↦ s a).card with he | ho
    · exact he
    · rw [ho.neg_one_pow] at h; norm_num at h

/-- Group multiplication on `SoEvenWeyl r` matching left action composition
`soEvenWeylAct (soEvenWeylMul g₁ g₂) y = soEvenWeylAct g₁ (soEvenWeylAct g₂ y)`. -/
def soEvenWeylMul {r : ℕ} (g₁ g₂ : SoEvenWeyl r) : SoEvenWeyl r :=
  ⟨g₂.1 * g₁.1, ⟨fun a ↦ xor (g₁.2.1 a) (g₂.2.1 (g₁.1 a)), by
    rw [even_card_filter_iff_prod_eq_one]
    have h1 : ∏ a : Fin r, (boolSign (xor (g₁.2.1 a) (g₂.2.1 (g₁.1 a))) : ℂ) =
        (∏ a : Fin r, (boolSign (g₁.2.1 a) : ℂ)) *
          (∏ a : Fin r, (boolSign (g₂.2.1 (g₁.1 a)) : ℂ)) := by
      simp_rw [boolSign_xor, Int.cast_mul, Finset.prod_mul_distrib]
    rw [h1, prod_boolSign_of_even g₁.2.2, one_mul,
      Equiv.prod_comp g₁.1 (fun a ↦ (boolSign (g₂.2.1 a) : ℂ)), prod_boolSign_of_even g₂.2.2]⟩⟩

/-- Group inverse on `SoEvenWeyl r`. -/
def soEvenWeylInv {r : ℕ} (g : SoEvenWeyl r) : SoEvenWeyl r :=
  ⟨g.1⁻¹, ⟨fun a ↦ g.2.1 (g.1⁻¹ a), by
    rw [even_card_filter_iff_prod_eq_one,
      Equiv.prod_comp g.1⁻¹ (fun a ↦ (boolSign (g.2.1 a) : ℂ)), prod_boolSign_of_even g.2.2]⟩⟩

lemma soEvenWeylAct_mul {r : ℕ} (g₁ g₂ : SoEvenWeyl r) (y : Fin r → ℤ) :
    soEvenWeylAct (soEvenWeylMul g₁ g₂) y = soEvenWeylAct g₁ (soEvenWeylAct g₂ y) := by
  ext a
  simp only [soEvenWeylAct_apply, soEvenWeylMul, boolSign_xor, Equiv.Perm.mul_apply, mul_assoc]

lemma soEvenWeylAct_inv_left {r : ℕ} (g : SoEvenWeyl r) (y : Fin r → ℤ) :
    soEvenWeylAct (soEvenWeylInv g) (soEvenWeylAct g y) = y := by
  ext a
  simp only [soEvenWeylAct_apply, soEvenWeylInv, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
    ← mul_assoc, boolSign_sq, one_mul]

lemma soEvenWeylAct_inv_right {r : ℕ} (g : SoEvenWeyl r) (y : Fin r → ℤ) :
    soEvenWeylAct g (soEvenWeylAct (soEvenWeylInv g) y) = y := by
  ext a
  simp only [soEvenWeylAct_apply, soEvenWeylInv, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    ← mul_assoc, boolSign_sq, one_mul]

lemma soEvenWeylMul_inv_right {r : ℕ} (g₁ g₂ : SoEvenWeyl r) :
    soEvenWeylMul (soEvenWeylMul g₁ g₂) (soEvenWeylInv g₂) = g₁ := by
  apply Prod.ext
  · simp [soEvenWeylMul, soEvenWeylInv]
  · apply Subtype.ext; ext a
    simp only [soEvenWeylMul, soEvenWeylInv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
    cases g₁.2.1 a <;> cases g₂.2.1 (g₁.1 a) <;> rfl

lemma soEvenWeylMul_inv_left {r : ℕ} (g₁ g₂ : SoEvenWeyl r) :
    soEvenWeylMul (soEvenWeylMul g₁ (soEvenWeylInv g₂)) g₂ = g₁ := by
  apply Prod.ext
  · simp [soEvenWeylMul, soEvenWeylInv]
  · apply Subtype.ext; ext a
    simp only [soEvenWeylMul, soEvenWeylInv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    cases g₁.2.1 a <;> cases g₂.2.1 (g₂.1.symm (g₁.1 a)) <;> rfl

/-- Adjointness of the $W(D_r)$ action with respect to the standard inner product. -/
lemma sum_mul_soEvenWeylAct {r : ℕ} (g : SoEvenWeyl r) (x y : Fin r → ℤ) :
    ∑ a : Fin r, (x a : ℂ) * (soEvenWeylAct g y a : ℂ) =
      ∑ b : Fin r, (soEvenWeylAct (soEvenWeylInv g) x b : ℂ) * (y b : ℂ) := by
  refine Fintype.sum_equiv g.1 _ _ fun a ↦ ?_
  simp only [soEvenWeylAct_apply, soEvenWeylInv, Int.cast_mul, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]
  ring

/-- The Weyl action preserves `IsSoEvenLattice`. -/
lemma isSoEvenLattice_weylAct {r : ℕ} (g : SoEvenWeyl r) {y : Fin r → ℤ}
    (hy : IsSoEvenLattice r y) : IsSoEvenLattice r (soEvenWeylAct g y) := by
  intro a b
  simp only [soEvenWeylAct_apply]
  have h1 := hy (g.1 a) (g.1 b)
  cases g.2.1 a <;> cases g.2.1 b <;> simp only [boolSign_false, boolSign_true, one_mul, neg_mul]
    <;> omega

/-- The Weyl action preserves `IsSoEvenPeriod`. -/
lemma isSoEvenPeriod_weylAct {r m : ℕ} (hm : 0 < m) (g : SoEvenWeyl r) {y : Fin r → ℤ}
    (hy : IsSoEvenPeriod r m y) : IsSoEvenPeriod r m (soEvenWeylAct g y) := by
  have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
  constructor
  · intro a
    rcases hy.1 (g.1 a) with ⟨q, hq⟩
    refine ⟨boolSign (g.2.1 a) * q, ?_⟩
    simp only [soEvenWeylAct_apply, hq]; ring
  · have hq : ∀ a : Fin r, soEvenWeylAct g y a / (2 * (m : ℤ)) =
        boolSign (g.2.1 a) * (y (g.1 a) / (2 * (m : ℤ))) := fun a ↦ by
      rcases hy.1 (g.1 a) with ⟨q, hq⟩
      have h1 : soEvenWeylAct g y a = (2 * (m : ℤ)) * (boolSign (g.2.1 a) * q) := by
        simp only [soEvenWeylAct_apply, hq]; ring
      rw [h1, hq, Int.mul_ediv_cancel_left _ hm0, Int.mul_ediv_cancel_left _ hm0]
    simp_rw [hq]
    have hdiff : Even (∑ a : Fin r, boolSign (g.2.1 a) * (y (g.1 a) / (2 * (m : ℤ))) -
        ∑ a : Fin r, y (g.1 a) / (2 * (m : ℤ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.even_sum _ fun a _ ↦ ?_
      cases g.2.1 a
      · simp [boolSign]
      · simp only [boolSign_true, neg_one_mul]
        refine ⟨-(y (g.1 a) / (2 * (m : ℤ))), by ring⟩
    have hsum_eq : ∑ a : Fin r, y (g.1 a) / (2 * (m : ℤ)) =
        ∑ b : Fin r, y b / (2 * (m : ℤ)) :=
      Equiv.sum_comp g.1 (fun b ↦ y b / (2 * (m : ℤ)))
    rw [hsum_eq] at hdiff
    obtain ⟨t₁, ht₁⟩ := hdiff
    obtain ⟨t₂, ht₂⟩ := hy.2
    exact ⟨t₁ + t₂, by linarith⟩

/-- Exponential pairing phase `exp (π i / (2m) * ∑ x_a y_a)` equals `1` when `x ∈ 2P` and
`y ∈ L_m`. -/
lemma exp_pairing_eq_one_of_period {r m : ℕ} (hm : 0 < m) {x y : Fin r → ℤ}
    (hx : IsSoEvenLattice r x) (hy : IsSoEvenPeriod r m y) :
    Complex.exp (Complex.I * Real.pi * (∑ a : Fin r, (x a : ℂ) * (y a : ℂ)) /
      (2 * (m : ℂ))) = 1 := by
  have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let q : Fin r → ℤ := fun a ↦ y a / (2 * (m : ℤ))
  have hyq : ∀ a : Fin r, y a = 2 * (m : ℤ) * q a := fun a ↦ by
    rcases hy.1 a with ⟨c, hc⟩
    dsimp only [q]; rw [hc, Int.mul_ediv_cancel_left _ hm0]
  have harg : Complex.I * Real.pi * (∑ a : Fin r, (x a : ℂ) * (y a : ℂ)) / (2 * (m : ℂ)) =
      ((∑ a : Fin r, x a * q a : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    have hsum : (∑ a : Fin r, (x a : ℂ) * (y a : ℂ)) =
        (2 * (m : ℂ)) * ((∑ a : Fin r, x a * q a : ℤ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hyq a]; push_cast; ring
    rw [hsum]; field_simp [hmC]
  rw [harg]
  have heven : Even (∑ a : Fin r, x a * q a) := by
    rcases r with _ | r'
    · simp
    · let p : ℤ := x ⟨0, Nat.succ_pos r'⟩ % 2
      have hdiff : Even (∑ a : Fin (r' + 1), x a * q a - p * ∑ a : Fin (r' + 1), q a) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.even_sum _ fun a _ ↦ ?_
        have hxa : x a % 2 = p := hx a ⟨0, Nat.succ_pos r'⟩
        have h2 : (2 : ℤ) ∣ (x a - p) := by omega
        rcases h2 with ⟨c, hc⟩
        refine ⟨c * q a, ?_⟩
        calc x a * q a - p * q a = (x a - p) * q a := by ring
          _ = 2 * c * q a := by rw [hc]
          _ = c * q a + c * q a := by ring
      obtain ⟨t₁, ht₁⟩ := hdiff
      obtain ⟨t₂, ht₂⟩ := hy.2
      exact ⟨t₁ + p * t₂, by dsimp only [q] at ht₁ ⊢; linear_combination ht₁ + p * ht₂⟩
  obtain ⟨k, hk⟩ := heven
  have h2k : ((∑ a : Fin r, x a * q a : ℤ) : ℂ) * (Real.pi * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hk]; push_cast; ring
  rw [h2k, Complex.exp_int_mul_two_pi_mul_I]

/-- Period-invariance of `soEvenWeylSum` in the second argument modulo `L_m`. -/
lemma soEvenWeylSum_congr_period {r m : ℕ} (hm : 0 < m) {x y₁ y₂ : Fin r → ℤ}
    (hx : IsSoEvenLattice r x) (hper : IsSoEvenPeriod r m (fun a ↦ y₁ a - y₂ a)) :
    soEvenWeylSum r m x y₁ = soEvenWeylSum r m x y₂ := by
  rw [soEvenWeylSum_def, soEvenWeylSum_def]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1
  have hsplit :
      -Complex.I * Real.pi *
          (∑ a : Fin r, (x a : ℂ) * (boolSign (g.2.1 a) : ℂ) * (y₁ (g.1 a) : ℂ)) /
          (2 * (m : ℂ)) =
        -Complex.I * Real.pi *
            (∑ a : Fin r, (x a : ℂ) * (boolSign (g.2.1 a) : ℂ) * (y₂ (g.1 a) : ℂ)) /
            (2 * (m : ℂ)) +
          -(Complex.I * Real.pi *
            (∑ a : Fin r, (x a : ℂ) *
              (soEvenWeylAct g (fun b ↦ y₁ b - y₂ b) a : ℂ)) / (2 * (m : ℂ))) := by
    have hsum : ∑ a : Fin r, (x a : ℂ) * (boolSign (g.2.1 a) : ℂ) * (y₁ (g.1 a) : ℂ) -
        ∑ a : Fin r, (x a : ℂ) * (boolSign (g.2.1 a) : ℂ) * (y₂ (g.1 a) : ℂ) =
        ∑ a : Fin r, (x a : ℂ) * (soEvenWeylAct g (fun b ↦ y₁ b - y₂ b) a : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [soEvenWeylAct_apply, Int.cast_mul, Int.cast_sub]; ring
    have hlin : ∑ a : Fin r, (x a : ℂ) * (boolSign (g.2.1 a) : ℂ) * (y₁ (g.1 a) : ℂ) =
        ∑ a : Fin r, (x a : ℂ) * (boolSign (g.2.1 a) : ℂ) * (y₂ (g.1 a) : ℂ) +
        ∑ a : Fin r, (x a : ℂ) * (soEvenWeylAct g (fun b ↦ y₁ b - y₂ b) a : ℂ) := by
      linear_combination hsum
    rw [hlin]; ring
  rw [hsplit, Complex.exp_add, Complex.exp_neg,
    exp_pairing_eq_one_of_period hm hx (isSoEvenPeriod_weylAct hm g hper), inv_one, mul_one]

/-- Weyl equivariance of `soEvenWeylSum` in the second argument:
`soEvenWeylSum r m x (g · y) = sign (g.1) * soEvenWeylSum r m x y`. -/
theorem soEvenWeylSum_weylAct {r m : ℕ} (x y : Fin r → ℤ) (g : SoEvenWeyl r) :
    soEvenWeylSum r m x (soEvenWeylAct g y) =
      ((Equiv.Perm.sign g.1 : ℤ) : ℂ) * soEvenWeylSum r m x y := by
  rw [soEvenWeylSum_def, soEvenWeylSum_def, Finset.mul_sum]
  refine Finset.sum_bij (fun h _ ↦ soEvenWeylMul h g)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun h₁ _ h₂ _ heq ↦ by
      have := congrArg (fun k ↦ soEvenWeylMul k (soEvenWeylInv g)) heq
      simpa only [soEvenWeylMul_inv_right] using this)
    (fun k _ ↦ ⟨soEvenWeylMul k (soEvenWeylInv g), Finset.mem_univ _,
      soEvenWeylMul_inv_left k g⟩)
    (fun h _ ↦ ?_)
  have hsign : ((Equiv.Perm.sign h.1 : ℤ) : ℂ) =
      ((Equiv.Perm.sign g.1 : ℤ) : ℂ) * ((Equiv.Perm.sign (soEvenWeylMul h g).1 : ℤ) : ℂ) := by
    have hmul : Equiv.Perm.sign (soEvenWeylMul h g).1 =
        Equiv.Perm.sign g.1 * Equiv.Perm.sign h.1 := by
      simp [soEvenWeylMul, map_mul]
    rw [hmul, Units.val_mul, Int.cast_mul, ← mul_assoc]
    have hsq : ((Equiv.Perm.sign g.1 : ℤ) : ℂ) * ((Equiv.Perm.sign g.1 : ℤ) : ℂ) = 1 := by
      exact_mod_cast (by cases Int.units_eq_one_or (Equiv.Perm.sign g.1) <;> simp_all :
        (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.1 : ℤ) = 1)
    rw [hsq, one_mul]
  have hsum : ∑ a : Fin r, (x a : ℂ) * (boolSign (h.2.1 a) : ℂ) *
        (soEvenWeylAct g y (h.1 a) : ℂ) =
      ∑ a : Fin r, (x a : ℂ) * (boolSign ((soEvenWeylMul h g).2.1 a) : ℂ) *
        (y ((soEvenWeylMul h g).1 a) : ℂ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [soEvenWeylAct_apply, soEvenWeylMul, boolSign_xor, Equiv.Perm.mul_apply,
      Int.cast_mul]
    ring
  rw [hsign, hsum, mul_assoc]

/-- Vanishing of `soEvenWeylSum` on every singular vector (including the affine alcove walls). -/
theorem soEvenWeylSum_eq_zero_of_not_reg {r m : ℕ} (hm : 0 < m) {x y : Fin r → ℤ}
    (hx : IsSoEvenLattice r x) (hreg : ¬ IsSoEvenReg r m y) :
    soEvenWeylSum r m x y = 0 := by
  unfold IsSoEvenReg at hreg
  push Not at hreg
  obtain ⟨a, b, hab, hdiv⟩ := hreg
  have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
  let η : Bool := if (2 * (m : ℤ)) ∣ (y a - y b) then false else true
  have hdiv_eta : (2 * (m : ℤ)) ∣ (boolSign η * y b - y a) := by
    dsimp only [η]
    split_ifs with h
    · simpa [boolSign] using dvd_neg.mpr h
    · have h2 : (2 * (m : ℤ)) ∣ (y a + y b) := hdiv h
      have heq : boolSign true * y b - y a = -(y a + y b) := by simp [boolSign]; ring
      rw [heq]; exact dvd_neg.mpr h2
  let s : Fin r → Bool := fun c ↦ if c = a ∨ c = b then η else false
  have hs_even : Even (Finset.univ.filter fun c ↦ s c).card := by
    cases hη : η
    · have hemp : (Finset.univ.filter fun c ↦ s c) = ∅ := by
        ext c; simp [s, hη]
      rw [hemp]; simp
    · have hpair : (Finset.univ.filter fun c ↦ s c) = {a, b} := by
        ext c; simp [s, hη]
      rw [hpair, Finset.card_pair hab]; exact ⟨1, rfl⟩
  let g : SoEvenWeyl r := ⟨Equiv.swap a b, ⟨s, hs_even⟩⟩
  have hsign : ((Equiv.Perm.sign g.1 : ℤ) : ℂ) = -1 := by
    simp [g, Equiv.Perm.sign_swap hab]
  have hper : IsSoEvenPeriod r m (fun c ↦ soEvenWeylAct g y c - y c) := by
    obtain ⟨q, hq⟩ := hdiv_eta
    have hval : ∀ c : Fin r, soEvenWeylAct g y c - y c =
        if c = a then 2 * (m : ℤ) * q
        else if c = b then 2 * (m : ℤ) * (-(boolSign η * q))
        else 0 := fun c ↦ by
      simp only [soEvenWeylAct_apply, g, s]
      by_cases hca : c = a
      · rw [hca]; simp only [true_or, ↓reduceIte, Equiv.swap_apply_left]; exact hq
      · by_cases hcb : c = b
        · rw [hcb]
          simp only [hab.symm, or_true, ↓reduceIte, Equiv.swap_apply_right]
          have h1 : boolSign η * y a - y b = -(boolSign η * (boolSign η * y b - y a)) := by
            cases η
            · simp
            · simp; ring
          rw [h1, hq]; ring
        · simp only [hca, hcb, or_self, ↓reduceIte, boolSign_false, one_mul,
            Equiv.swap_apply_of_ne_of_ne hca hcb, sub_self]
    constructor
    · intro c; dsimp only; rw [hval c]; split_ifs <;> simp
    · have hqval : ∀ c : Fin r, (soEvenWeylAct g y c - y c) / (2 * (m : ℤ)) =
          if c = a then q else if c = b then -(boolSign η * q) else 0 := fun c ↦ by
        rw [hval c]; split_ifs
        · exact Int.mul_ediv_cancel_left q hm0
        · exact Int.mul_ediv_cancel_left (-(boolSign η * q)) hm0
        · exact Int.zero_ediv _
      simp_rw [hqval]
      have hsum : ∑ c : Fin r, (if c = a then q else if c = b then -(boolSign η * q) else 0) =
          q - boolSign η * q := by
        have hrest : ∑ c ∈ Finset.univ.erase a, (if c = b then -(boolSign η * q) else 0) =
            -(boolSign η * q) := by
          rw [Finset.sum_ite_eq']
          simp [hab.symm]
        have hsplit : ∑ c : Fin r, (if c = a then q else if c = b then -(boolSign η * q) else 0) =
            q + ∑ c ∈ Finset.univ.erase a, (if c = b then -(boolSign η * q) else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          simp only [↓reduceIte]; congr 1
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hne : c ≠ a := (Finset.mem_erase.mp hc).1
          simp [hne]
        rw [hsplit, hrest]; ring
      rw [hsum]
      cases η
      · simp [boolSign]
      · exact ⟨q, by simp [boolSign]⟩
  have hneg : soEvenWeylSum r m x y = -soEvenWeylSum r m x y := by
    calc soEvenWeylSum r m x y
        = soEvenWeylSum r m x (soEvenWeylAct g y) :=
          (soEvenWeylSum_congr_period hm hx hper).symm
      _ = ((Equiv.Perm.sign g.1 : ℤ) : ℂ) * soEvenWeylSum r m x y :=
          soEvenWeylSum_weylAct x y g
      _ = -soEvenWeylSum r m x y := by rw [hsign]; ring
  have h2 : (2 : ℂ) * soEvenWeylSum r m x y = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)


lemma isSoEvenLattice_iff (r : ℕ) (x : Fin r → ℤ) :
    IsSoEvenLattice r x ↔ ∀ a b : Fin r, x a % 2 = x b % 2 := Iff.rfl

lemma isSoEvenPeriod_iff (r m : ℕ) (x : Fin r → ℤ) :
    IsSoEvenPeriod r m x ↔
      (∀ a : Fin r, (2 * (m : ℤ)) ∣ x a) ∧ Even (∑ a : Fin r, x a / (2 * (m : ℤ))) := Iff.rfl

lemma isSoEvenReg_iff (r m : ℕ) (x : Fin r → ℤ) :
    IsSoEvenReg r m x ↔
      ∀ a b : Fin r, a ≠ b →
        ¬ ((2 * (m : ℤ)) ∣ (x a - x b)) ∧ ¬ ((2 * (m : ℤ)) ∣ (x a + x b)) := Iff.rfl

@[simp] lemma soEvenWeylMul_fst {r : ℕ} (g₁ g₂ : SoEvenWeyl r) :
    (soEvenWeylMul g₁ g₂).1 = g₂.1 * g₁.1 := rfl

@[simp] lemma soEvenWeylMul_snd {r : ℕ} (g₁ g₂ : SoEvenWeyl r) (a : Fin r) :
    (soEvenWeylMul g₁ g₂).2.1 a = xor (g₁.2.1 a) (g₂.2.1 (g₁.1 a)) := rfl

@[simp] lemma soEvenWeylInv_fst {r : ℕ} (g : SoEvenWeyl r) :
    (soEvenWeylInv g).1 = g.1⁻¹ := rfl

@[simp] lemma soEvenWeylInv_snd {r : ℕ} (g : SoEvenWeyl r) (a : Fin r) :
    (soEvenWeylInv g).2.1 a = g.2.1 (g.1⁻¹ a) := rfl

end CategoryTheory
