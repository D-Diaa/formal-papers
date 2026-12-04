module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Order.PiLex

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.BilinearForm.Even.Henselian
import TauCeti.LinearAlgebra.BilinearForm.ValuationRing
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Henselian.Basic

/-!
# Gross--Keating Invariants of Nondegenerate `p`-Adic Quadratic Lattices

## Main declarations
* `QuadraticMap.grossKeating`, `QuadraticMap.grossKeatingSum`, `QuadraticMap.IsOptimalGKBasis`:
  Gross--Keating tuple `GK(L) : Fin n → ℤ`, sum `|GK(L)|`, and optimal `GL_n(ℤ_[p])` bases.
* `QuadraticMap.grossKeating_of_odd_prime`, `QuadraticMap.grossKeating_dyadic_nondiag`,
  `QuadraticMap.grossKeating_dyadic_diag`, `QuadraticMap.isRamifiedPadicDiscriminant_iff`:
  odd-prime and dyadic rank-2 Gross--Keating formulas and discriminant ramification criterion.
-/

@[expose] public section
noncomputable section
open Matrix
namespace QuadraticMap
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-! ### Section 1: Ultrametric norm, determinant, and `2`-adic helpers -/

private lemma padic_one_lt_real : (1 : ℝ) < (p : ℝ) :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
private lemma padic_pos_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
private lemma padic_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
private lemma norm_coe_padicInt_unit (u : ℤ_[p]ˣ) : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 :=
  PadicInt.norm_units u
private lemma coe_padicInt_unit_ne_zero (u : ℤ_[p]ˣ) : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h ↦ by
  have h1 := norm_coe_padicInt_unit u; rw [h, norm_zero] at h1; norm_num at h1
private lemma valuation_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    (hf : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i).valuation = ∑ i ∈ s, (f i).valuation := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Padic.valuation_mul
      (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma norm_le_zpow_iff {x : ℚ_[p]} {k : ℤ} :
    ‖x‖ ≤ (p : ℝ) ^ (-k) ↔ (x ≠ 0 → k ≤ x.valuation) := by
  by_cases hx : x = 0
  · simp [hx, zpow_nonneg (padic_pos_real (p := p)).le]
  · rw [Padic.norm_eq_zpow_neg_valuation hx, zpow_le_zpow_iff_right₀ (padic_one_lt_real (p := p))]
    simp [hx]
private lemma norm_sq_le_zpow_iff {x : ℚ_[p]} {m : ℤ} :
    ‖x‖ ^ 2 ≤ (p : ℝ) ^ (-m) ↔ (x ≠ 0 → m ≤ 2 * x.valuation) := by
  by_cases hx : x = 0
  · simp [hx, zpow_nonneg (padic_pos_real (p := p)).le]
  · rw [Padic.norm_eq_zpow_neg_valuation hx, ← zpow_natCast, ← zpow_mul,
      zpow_le_zpow_iff_right₀ (padic_one_lt_real (p := p))]
    simp only [hx, ne_eq, not_false_eq_true, true_implies]; omega
private lemma padic_norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (Padic.nonarchimedean _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
private lemma padic_norm_polar_le (q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p]) {C : ℝ}
    (hq : ∀ x, ‖q x‖ ≤ C) (x y : Fin n → ℤ_[p]) : ‖QuadraticMap.polar q x y‖ ≤ C := by
  rw [QuadraticMap.polar, sub_eq_add_neg, sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans
    (max_le (hq _) (by rw [norm_neg]; exact hq _))) (by rw [norm_neg]; exact hq _))
private lemma valuation_coe_padicInt_unit (u : ℤ_[p]ˣ) : (((u : ℤ_[p]) : ℚ_[p])).valuation = 0 := by
  have h1 := norm_coe_padicInt_unit u
  rw [Padic.norm_eq_zpow_neg_valuation (coe_padicInt_unit_ne_zero u), ← zpow_zero (p : ℝ)] at h1
  have := zpow_right_injective₀ (padic_pos_real (p := p)) (padic_one_lt_real (p := p)).ne' h1; omega
private lemma valuation_neg_padic (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  by_cases hx : x = 0; · simp [hx]
  have hnorm : ‖-x‖ = ‖x‖ := norm_neg x
  rw [Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hx),
    Padic.norm_eq_zpow_neg_valuation hx] at hnorm
  exact neg_inj.mp (zpow_right_injective₀ padic_pos_real padic_one_lt_real.ne' hnorm)
private def unitThree2 : ℤ_[2]ˣ :=
  ((PadicInt.isUnit_natCast_iff (p := 2) (n := 3)).mpr (by decide)).unit
private lemma unitThree2_val : (unitThree2 : ℤ_[2]) = 3 := by simp [unitThree2, IsUnit.unit_spec]
private lemma unitThree2_coe : ((unitThree2 : ℤ_[2]) : ℚ_[2]) = 3 := by
  rw [unitThree2_val]; exact_mod_cast PadicInt.coe_natCast 3
private lemma two_padic_ne_zero : (2 : ℚ_[2]) ≠ 0 := by norm_num
private lemma coe_two_padicInt : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
  exact_mod_cast PadicInt.coe_natCast (p := 2) 2
private lemma norm_two_padicInt : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
  change ‖((2 : ℤ_[2]) : ℚ_[2])‖ = (2 : ℝ)⁻¹
  rw [coe_two_padicInt, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]; norm_num
private lemma norm_two_zpow (a : ℤ) : ‖(2 : ℚ_[2]) ^ a‖ = (2 : ℝ) ^ (-a) := by
  rw [norm_zpow, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]; simp [inv_zpow']
private lemma val_two_zpow (a : ℤ) : ((2 : ℚ_[2]) ^ a).valuation = a := by
  rw [Padic.valuation_zpow, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.valuation_p]
  ring
private lemma val_unit_mul_two_zpow (u : ℤ_[2]ˣ) (a : ℤ) :
    (((u : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a).valuation = a := by
  rw [Padic.valuation_mul (coe_padicInt_unit_ne_zero u) (zpow_ne_zero a two_padic_ne_zero),
    valuation_coe_padicInt_unit u, zero_add, val_two_zpow]
private lemma two_dvd_iff_toZMod (x : ℤ_[2]) : (2 : ℤ_[2]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, PadicInt.toZMod_eq_zero_iff_dvd]
private lemma four_dvd_iff_toZModPow_two (x : ℤ_[2]) :
    (4 : ℤ_[2]) ∣ x ↔ PadicInt.toZModPow 2 x = 0 := by
  rw [show (4 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 2 by norm_num, PadicInt.toZModPow_eq_zero_iff_dvd 2 x]
private lemma norm_le_of_two_pow_dvd {x : ℤ_[2]} {k : ℕ} (h : (2 : ℤ_[2]) ^ k ∣ x) :
    ‖(x : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  rcases h with ⟨w, rfl⟩; rw [PadicInt.coe_mul, PadicInt.coe_pow, coe_two_padicInt, norm_mul,
    norm_pow, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
  exact (mul_le_of_le_one_right (by positivity) w.2).trans_eq
    (by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, inv_pow, ← zpow_natCast, zpow_neg])
private lemma toZModPow_two_unit_cases (u : ℤ_[2]ˣ) :
    PadicInt.toZModPow 2 (u : ℤ_[2]) = 1 ∨ PadicInt.toZModPow 2 (u : ℤ_[2]) = 3 := by
  have h2nz : PadicInt.toZMod (u : ℤ_[2]) ≠ 0 := fun h0 ↦
    PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp h0) u.isUnit
  rw [← PadicInt.cast_toZModPow_eq_toZMod (p := 2) (n := 2) (by decide)] at h2nz
  generalize PadicInt.toZModPow 2 (u : ℤ_[2]) = r at h2nz ⊢; revert r h2nz; decide
private lemma toZModPow_two_unit_sq (u : ℤ_[2]ˣ) : PadicInt.toZModPow 2 ((u : ℤ_[2]) ^ 2) = 1 := by
  rw [map_pow]; rcases toZModPow_two_unit_cases u with hr | hr <;> rw [hr] <;> decide
private lemma norm_det_le_of_entry_norm_sq_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ_[p])
    (a b : Fin m → ℤ) {S : ℤ} (hS : 2 * S ≤ ∑ i : Fin m, a i + ∑ j : Fin m, b j)
    (hM : ∀ i j : Fin m, ‖M i j‖ ^ 2 ≤ (p : ℝ) ^ (-(a i + b j))) : ‖M.det‖ ≤ (p : ℝ) ^ (-S) := by
  have hpz : ∀ {ι} (s : Finset ι) (f : ι → ℤ), ∏ i ∈ s, (p : ℝ) ^ f i = (p : ℝ) ^ ∑ i ∈ s, f i := by
    intro ι s f; classical induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ (padic_pos_real (p := p)).ne']
  rw [Matrix.det_apply]
  refine padic_norm_finset_sum_le _ _ (zpow_nonneg (padic_pos_real (p := p)).le _) fun σ _ ↦ ?_
  have hsgn : ‖((Equiv.Perm.sign σ : ℤ) : ℚ_[p])‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [Units.smul_def, zsmul_eq_mul, norm_mul, hsgn, one_mul]
  have hsq : ‖∏ i : Fin m, M (σ i) i‖ ^ 2 ≤ ((p : ℝ) ^ (-S)) ^ 2 := by
    rw [norm_prod, ← Finset.prod_pow]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ hM (σ i) i).trans ?_
    rw [hpz, ← zpow_natCast, ← zpow_mul, zpow_le_zpow_iff_right₀ (padic_one_lt_real (p := p))]
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ a, Nat.cast_ofNat]
    linarith
  nlinarith [norm_nonneg (∏ i : Fin m, M (σ i) i), zpow_nonneg (padic_pos_real (p := p)).le (-S)]
private lemma sum_le_sum_of_injective_monotone {m : ℕ} (hm : m ≤ n) {y : Fin n → ℤ}
    (hy : Monotone y) {φ : Fin m → Fin n} (hφ : Function.Injective φ) :
    ∑ r : Fin m, y (Fin.castLE hm r) ≤ ∑ r : Fin m, y (φ r) := by
  let S : Finset (Fin n) := Finset.univ.image φ
  let e : Fin m ≃o S :=
    S.orderIsoOfFin (by rw [Finset.card_image_of_injective _ hφ, Finset.card_fin])
  have hle : ∀ r : Fin m, Fin.castLE hm r ≤ (e r).1 := by
    rintro ⟨k, hk⟩; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_lt hk; have h1 : k ≤ (e ⟨k, hk'⟩).1.val := ih hk'
      have h2 := e.strictMono (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      change k + 1 ≤ (e ⟨k + 1, hk⟩).1.val; change (e ⟨k, hk'⟩).1.val < (e ⟨k + 1, hk⟩).1.val at h2
      omega
  rw [← Finset.sum_image (f := y) (fun _ _ _ _ h ↦ hφ h), show ∑ x ∈ S, y x = ∑ r, y (e r).1 by
    rw [← Finset.sum_attach S y]; exact (Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl).symm]
  exact Finset.sum_le_sum fun r _ ↦ hy (hle r)

/-! ### Section 2: Core definitions, basis-change API, and Gross--Keating invariants -/

/-- The `i`-th basis vector determined by `g ∈ GL_n(ℤ_[p])` (the `i`-th column of `g`). -/
def glBasisVec (g : GL (Fin n) ℤ_[p]) (i : Fin n) : Fin n → ℤ_[p] := g.1.col i
theorem glBasisVec_def (g : GL (Fin n) ℤ_[p]) (i : Fin n) : glBasisVec g i = g.1.col i := rfl
@[simp] theorem glBasisVec_apply (g : GL (Fin n) ℤ_[p]) (i k : Fin n) :
    glBasisVec g i k = g.1 k i := rfl
@[simp] theorem glBasisVec_one (i : Fin n) : glBasisVec (1 : GL (Fin n) ℤ_[p]) i = Pi.single i 1 :=
  funext fun k ↦ by simp [glBasisVec, Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
/-- The `ℤ_[p]`-linear automorphism of `Fin n → ℤ_[p]` induced by left multiplication by `g`. -/
def glLinearEquiv (g : GL (Fin n) ℤ_[p]) : (Fin n → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p]) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' g.1) (Matrix.toLin' g⁻¹.1)
    (by ext i j; simp [← Matrix.toLin'_mul]) (by ext i j; simp [← Matrix.toLin'_mul])
@[simp] theorem glLinearEquiv_apply (g : GL (Fin n) ℤ_[p]) (x : Fin n → ℤ_[p]) :
    glLinearEquiv g x = g.1.mulVec x := rfl
@[simp] theorem glLinearEquiv_symm (g : GL (Fin n) ℤ_[p]) :
    (glLinearEquiv g).symm = glLinearEquiv g⁻¹ := rfl
@[simp] theorem glLinearEquiv_one :
    glLinearEquiv (1 : GL (Fin n) ℤ_[p]) = LinearEquiv.refl ℤ_[p] _ := by ext x i; simp
@[simp] theorem glLinearEquiv_mul (g h : GL (Fin n) ℤ_[p]) :
    glLinearEquiv (g * h) = (glLinearEquiv h).trans (glLinearEquiv g) := by
  ext x i; simp [Matrix.mulVec_mulVec]
theorem glLinearEquiv_single (g : GL (Fin n) ℤ_[p]) (i : Fin n) :
    glLinearEquiv g (Pi.single i 1) = glBasisVec g i := by ext k; simp [glBasisVec]

section CoreAPI
variable (q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p])
private lemma polar_comp_gl_single (g : GL (Fin n) ℤ_[p]) (i j : Fin n) :
    QuadraticMap.polar (q.comp (glLinearEquiv g).toLinearMap) (Pi.single i 1) (Pi.single j 1) =
      QuadraticMap.polar q (glBasisVec g i) (glBasisVec g j) := by
  simp [QuadraticMap.polar, QuadraticMap.comp_apply, map_add, glBasisVec]
/-- Upper-triangular coefficients `b_{ii} = q(e_i)` and `b_{ij} = polar q e_i e_j` (`i ≠ j`). -/
def upperCoeff (i j : Fin n) : ℚ_[p] :=
  if i = j then q (Pi.single i 1) else QuadraticMap.polar q (Pi.single i 1) (Pi.single j 1)
theorem upperCoeff_def (i j : Fin n) : q.upperCoeff i j =
    if i = j then q (Pi.single i 1) else QuadraticMap.polar q (Pi.single i 1) (Pi.single j 1) := rfl
@[simp] theorem upperCoeff_self (i : Fin n) : q.upperCoeff i i = q (Pi.single i 1) := by
  simp [upperCoeff]
theorem upperCoeff_of_ne {i j : Fin n} (h : i ≠ j) :
    q.upperCoeff i j = QuadraticMap.polar q (Pi.single i 1) (Pi.single j 1) := by
  simp [upperCoeff, h]
theorem upperCoeff_comm (i j : Fin n) : q.upperCoeff i j = q.upperCoeff j i := by
  by_cases h : i = j <;> simp [upperCoeff, h, eq_comm, QuadraticMap.polar_comm]
@[simp] theorem upperCoeff_smul (c : ℚ_[p]) (i j : Fin n) :
    (c • q).upperCoeff i j = c * q.upperCoeff i j := by
  by_cases h : i = j <;> simp [upperCoeff, h, QuadraticMap.polar_smul]
/-- The half-Gram matrix `T(q)_{ij} = (1/2) (e_i, e_j)` of `q` in the standard basis. -/
def halfGramMatrix : Matrix (Fin n) (Fin n) ℚ_[p] :=
  Matrix.of fun i j ↦ (2 : ℚ_[p])⁻¹ * QuadraticMap.polar q (Pi.single i 1) (Pi.single j 1)
theorem halfGramMatrix_def : q.halfGramMatrix =
    Matrix.of fun i j ↦ (2 : ℚ_[p])⁻¹ * QuadraticMap.polar q (Pi.single i 1) (Pi.single j 1) := rfl
@[simp] theorem halfGramMatrix_apply (i j : Fin n) : q.halfGramMatrix i j =
    (2 : ℚ_[p])⁻¹ * QuadraticMap.polar q (Pi.single i 1) (Pi.single j 1) := rfl
theorem halfGramMatrix_diag (i : Fin n) : q.halfGramMatrix i i = q (Pi.single i 1) := by
  simp only [halfGramMatrix_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
  rw [inv_mul_cancel_left₀ (by norm_num : (2 : ℚ_[p]) ≠ 0)]
theorem halfGramMatrix_of_ne {i j : Fin n} (h : i ≠ j) :
    q.halfGramMatrix i j = (2 : ℚ_[p])⁻¹ * q.upperCoeff i j := by simp [upperCoeff_of_ne q h]
theorem two_mul_halfGramMatrix_apply (i j : Fin n) :
    2 * q.halfGramMatrix i j = QuadraticMap.polar q (Pi.single i 1) (Pi.single j 1) := by
  rw [halfGramMatrix_apply, mul_inv_cancel_left₀ (by norm_num : (2 : ℚ_[p]) ≠ 0)]
theorem halfGramMatrix_isSymm : q.halfGramMatrix.IsSymm := by
  ext i j; simp [Matrix.transpose_apply, QuadraticMap.polar_comm]
@[simp] theorem halfGramMatrix_smul (c : ℚ_[p]) :
    (c • q).halfGramMatrix = c • q.halfGramMatrix := by
  ext i j; simp [halfGramMatrix_apply, QuadraticMap.polar_smul, mul_left_comm]
theorem polar_eq_sum_halfGramMatrix (x y : Fin n → ℤ_[p]) :
    QuadraticMap.polar q x y =
      2 * ∑ i : Fin n, ∑ j : Fin n, (x i : ℚ_[p]) * q.halfGramMatrix i j * (y j : ℚ_[p]) := by
  have hbasis : ∀ v : Fin n → ℤ_[p], v = ∑ i, v i • Pi.single i (1 : ℤ_[p]) := fun v ↦ by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : QuadraticMap.polar q x y = ∑ i : Fin n, ∑ j : Fin n,
      (x i : ℚ_[p]) * ((y j : ℚ_[p]) * QuadraticMap.polar q (Pi.single i 1) (Pi.single j 1)) := by
    conv_lhs => rw [hbasis x, hbasis y]
    change q.polarBilin (∑ i, x i • Pi.single i 1) (∑ j, y j • Pi.single j 1) = _
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply,
      QuadraticMap.polarBilin_apply_apply]; rw [Finset.sum_comm]; rfl
  rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← two_mul_halfGramMatrix_apply]; ring
theorem apply_eq_sum_halfGramMatrix (x : Fin n → ℤ_[p]) :
    q x = ∑ i : Fin n, ∑ j : Fin n, (x i : ℚ_[p]) * q.halfGramMatrix i j * (x j : ℚ_[p]) :=
  mul_left_cancel₀ (by norm_num : (2 : ℚ_[p]) ≠ 0) (by
    simpa [QuadraticMap.polar_self, nsmul_eq_mul] using polar_eq_sum_halfGramMatrix q x x)
theorem apply_eq_sum_upperCoeff (x : Fin n → ℤ_[p]) :
    q x = ∑ i : Fin n, (x i : ℚ_[p]) ^ 2 * q.upperCoeff i i +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (x i : ℚ_[p]) * (x j : ℚ_[p]) * q.upperCoeff i j := by
  rw [apply_eq_sum_halfGramMatrix]
  let f : Fin n → Fin n → ℚ_[p] := fun i j ↦ (x i : ℚ_[p]) * q.halfGramMatrix i j * (x j : ℚ_[p])
  have hsplit : ∀ i : Fin n, ∑ j, f i j = (x i : ℚ_[p]) ^ 2 * q.upperCoeff i i +
      (∑ j, if i < j then f i j else 0) + (∑ j, if j < i then f i j else 0) := fun i ↦ by
    rw [show (x i : ℚ_[p]) ^ 2 * q.upperCoeff i i =
        ∑ j, if j = i then (x i : ℚ_[p]) ^ 2 * q.upperCoeff i i else 0 by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rcases lt_trichotomy j i with h | rfl | h
    · simp [ne_of_lt h, not_lt_of_gt h, h]
    · dsimp only [f]; rw [halfGramMatrix_diag, upperCoeff_self]; simp; ring
    · simp [ne_of_gt h, not_lt_of_gt h, h]
  change ∑ i, ∑ j, f i j = _; simp_rw [hsplit, Finset.sum_add_distrib, add_assoc]; congr 1
  rw [show ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, (if i < j then f i j else 0) by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · simp only [f, show q.halfGramMatrix j i = q.halfGramMatrix i j from
          congrFun (congrFun q.halfGramMatrix_isSymm i) j]; ring
      · rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with h
  · simp only [f, halfGramMatrix_of_ne q (ne_of_lt h)]
    field_simp [show (2 : ℚ_[p]) ≠ 0 by norm_num]; ring
  · simp
private lemma comp_gl_one : q.comp (glLinearEquiv (1 : GL (Fin n) ℤ_[p])).toLinearMap = q := by
  ext x; simp [QuadraticMap.comp_apply]
theorem halfGramMatrix_comp_gl (g : GL (Fin n) ℤ_[p]) :
    (q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix =
      (g.1.map (algebraMap ℤ_[p] ℚ_[p]))ᵀ * q.halfGramMatrix *
        (g.1.map (algebraMap ℤ_[p] ℚ_[p])) := by
  ext i j; rw [halfGramMatrix_apply, polar_comp_gl_single, polar_eq_sum_halfGramMatrix, ← mul_assoc,
    inv_mul_cancel₀ (by norm_num : (2 : ℚ_[p]) ≠ 0), one_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    PadicInt.algebraMap_apply, glBasisVec_apply, Finset.sum_mul]; rw [Finset.sum_comm]
theorem det_halfGramMatrix_comp_gl (g : GL (Fin n) ℤ_[p]) :
    (q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix.det =
      ((g.det : ℤ_[p]) : ℚ_[p]) ^ 2 * q.halfGramMatrix.det := by
  rw [halfGramMatrix_comp_gl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show (g.1.map (algebraMap ℤ_[p] ℚ_[p])).det = ((g.det : ℤ_[p]) : ℚ_[p]) from
      (RingHom.map_det (algebraMap ℤ_[p] ℚ_[p]) g.1).symm]; ring
theorem valuation_det_halfGramMatrix_comp_gl (g : GL (Fin n) ℤ_[p]) :
    ((q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix.det).valuation =
      q.halfGramMatrix.det.valuation := by
  rw [det_halfGramMatrix_comp_gl]; by_cases hdet : q.halfGramMatrix.det = 0
  · simp [hdet]
  · rw [Padic.valuation_mul (pow_ne_zero 2 (coe_padicInt_unit_ne_zero g.det)) hdet,
      Padic.valuation_pow, valuation_coe_padicInt_unit g.det, mul_zero, zero_add]
/-- A `ℤ_[p]`-lattice quadratic map is nondegenerate if its half-Gram matrix has nonzero det. -/
def IsNondegenerateLattice : Prop := q.halfGramMatrix.det ≠ 0
theorem isNondegenerateLattice_iff : q.IsNondegenerateLattice ↔ q.halfGramMatrix.det ≠ 0 := Iff.rfl
@[simp] theorem isNondegenerateLattice_comp_gl_iff (g : GL (Fin n) ℤ_[p]) :
    (q.comp (glLinearEquiv g).toLinearMap).IsNondegenerateLattice ↔ q.IsNondegenerateLattice := by
  rw [IsNondegenerateLattice, IsNondegenerateLattice, det_halfGramMatrix_comp_gl]
  exact mul_ne_zero_iff_left (pow_ne_zero 2 (coe_padicInt_unit_ne_zero g.det))
@[simp] theorem isNondegenerateLattice_smul_iff {c : ℚ_[p]} (hc : c ≠ 0) :
    (c • q).IsNondegenerateLattice ↔ q.IsNondegenerateLattice := by
  simp [IsNondegenerateLattice, pow_ne_zero n hc]
/-- A `ℤ_[p]`-lattice quadratic map is diagonalizable if it admits a `polar q`-orthogonal basis. -/
def IsDiagonalizableLattice : Prop :=
  ∃ g : GL (Fin n) ℤ_[p],
    ∀ i j : Fin n, i ≠ j → QuadraticMap.polar q (glBasisVec g i) (glBasisVec g j) = 0
theorem isDiagonalizableLattice_iff : q.IsDiagonalizableLattice ↔
    ∃ g : GL (Fin n) ℤ_[p],
      ∀ i j : Fin n, i ≠ j → QuadraticMap.polar q (glBasisVec g i) (glBasisVec g j) = 0 := Iff.rfl
@[simp] theorem isDiagonalizableLattice_comp_gl_iff (h : GL (Fin n) ℤ_[p]) :
    (q.comp (glLinearEquiv h).toLinearMap).IsDiagonalizableLattice ↔ q.IsDiagonalizableLattice := by
  have hcol : ∀ (a b : GL (Fin n) ℤ_[p]) (i : Fin n),
      glLinearEquiv a (glBasisVec b i) = glBasisVec (a * b) i := fun a b i ↦ by
    rw [← glLinearEquiv_single b i, ← glLinearEquiv_single (a * b) i, glLinearEquiv_mul]; rfl
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨h * g, fun i j hij ↦ by
      simpa only [QuadraticMap.polar, QuadraticMap.comp_apply, LinearEquiv.coe_coe, map_add,
        hcol h g] using hg i j hij⟩, fun ⟨g, hg⟩ ↦ ⟨h⁻¹ * g, fun i j hij ↦ by
      simpa only [QuadraticMap.polar, QuadraticMap.comp_apply, LinearEquiv.coe_coe, map_add,
        hcol h (h⁻¹ * g), mul_inv_cancel_left] using hg i j hij⟩⟩
@[simp] theorem isDiagonalizableLattice_smul_iff {c : ℚ_[p]} (hc : c ≠ 0) :
    (c • q).IsDiagonalizableLattice ↔ q.IsDiagonalizableLattice := by
  simp [IsDiagonalizableLattice, QuadraticMap.polar_smul, hc]
/-- Gross--Keating admissibility of `y : Fin n → ℤ`: monotone with `(y i + y j)/2 ≤ v_p(b_{ij})`. -/
def IsAdmissibleGKTuple (y : Fin n → ℤ) : Prop :=
  Monotone y ∧
    ∀ i j : Fin n, i ≤ j → q.upperCoeff i j ≠ 0 → y i + y j ≤ 2 * (q.upperCoeff i j).valuation
theorem isAdmissibleGKTuple_iff (y : Fin n → ℤ) : q.IsAdmissibleGKTuple y ↔
    Monotone y ∧ ∀ i j : Fin n, i ≤ j → q.upperCoeff i j ≠ 0 →
      y i + y j ≤ 2 * (q.upperCoeff i j).valuation := Iff.rfl
theorem isAdmissibleGKTuple_iff_forall (y : Fin n → ℤ) : q.IsAdmissibleGKTuple y ↔
    Monotone y ∧ ∀ i j : Fin n, q.upperCoeff i j ≠ 0 →
      y i + y j ≤ 2 * (q.upperCoeff i j).valuation := by
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ ?_, fun h i j _ hij ↦ h i j hij⟩
  rcases le_total i j with hle | hle
  · exact h i j hle hij
  · rw [add_comm, q.upperCoeff_comm i j]; exact h j i hle (by rwa [q.upperCoeff_comm])
theorem isAdmissibleGKTuple_iff_norm (y : Fin n → ℤ) : q.IsAdmissibleGKTuple y ↔
    Monotone y ∧ ∀ i j : Fin n, ‖q.upperCoeff i j‖ ^ 2 ≤ (p : ℝ) ^ (-(y i + y j)) := by
  rw [isAdmissibleGKTuple_iff_forall]; simp only [norm_sq_le_zpow_iff]
/-- The set `S(g)` of Gross--Keating admissible tuples with respect to the basis `g`. -/
def gkTupleSet (g : GL (Fin n) ℤ_[p]) : Set (Fin n → ℤ) :=
  {y | (q.comp (glLinearEquiv g).toLinearMap).IsAdmissibleGKTuple y}
theorem mem_gkTupleSet_iff (g : GL (Fin n) ℤ_[p]) (y : Fin n → ℤ) :
    y ∈ q.gkTupleSet g ↔ (q.comp (glLinearEquiv g).toLinearMap).IsAdmissibleGKTuple y := Iff.rfl
theorem gkTupleSet_comp_gl (g h : GL (Fin n) ℤ_[p]) :
    (q.comp (glLinearEquiv h).toLinearMap).gkTupleSet g = q.gkTupleSet (h * g) := by
  ext y; simp [gkTupleSet, show (q.comp (glLinearEquiv h).toLinearMap).comp
    (glLinearEquiv g).toLinearMap = q.comp (glLinearEquiv (h * g)).toLinearMap by
    ext x; simp [QuadraticMap.comp_apply, glLinearEquiv_mul]]
/-- The set `S(L) = ⋃ g, S(g)` of all Gross--Keating admissible tuples across all `ℤ_[p]`-bases. -/
def gkLatticeSet : Set (Fin n → ℤ) := ⋃ g : GL (Fin n) ℤ_[p], q.gkTupleSet g
theorem mem_gkLatticeSet_iff (y : Fin n → ℤ) :
    y ∈ q.gkLatticeSet ↔ ∃ g : GL (Fin n) ℤ_[p], y ∈ q.gkTupleSet g := by simp [gkLatticeSet]
theorem gkLatticeSet_comp_gl (h : GL (Fin n) ℤ_[p]) :
    (q.comp (glLinearEquiv h).toLinearMap).gkLatticeSet = q.gkLatticeSet := by
  ext y; simp only [mem_gkLatticeSet_iff, gkTupleSet_comp_gl]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨h * g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨h⁻¹ * g, by simpa using hg⟩⟩
theorem gkLatticeSet_nonempty : q.gkLatticeSet.Nonempty := by
  classical
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun ij ↦ q.upperCoeff ij.1 ij.2 ≠ 0
  refine ⟨fun _ ↦ if hS : S.Nonempty then S.inf' hS fun ij ↦ (q.upperCoeff ij.1 ij.2).valuation
    else 0, (mem_gkLatticeSet_iff q _).mpr ⟨1, ?_⟩⟩
  rw [mem_gkTupleSet_iff, comp_gl_one, isAdmissibleGKTuple_iff]
  refine ⟨fun _ _ _ ↦ le_rfl, fun i j _ hij ↦ ?_⟩
  have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hS : S.Nonempty := ⟨(i, j), hmem⟩
  have := Finset.inf'_le (f := fun ij : Fin n × Fin n ↦ (q.upperCoeff ij.1 ij.2).valuation) hmem
  simp only [hS, ↓reduceDIte]; dsimp only at this; omega
end CoreAPI

section GeneralGK
variable {q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p]}
/-- Universal sum bound: `∑ i, y i ≤ v_p(det (2 • halfGramMatrix q))` for `y ∈ S(L)`. -/
theorem sum_le_valuation_det_two_mul_halfGramMatrix (hq : q.IsNondegenerateLattice)
    {y : Fin n → ℤ} (hy : y ∈ q.gkLatticeSet) :
    ∑ i : Fin n, y i ≤ ((2 : ℚ_[p]) • q.halfGramMatrix).det.valuation := by
  obtain ⟨g, hg⟩ := (mem_gkLatticeSet_iff q y).mp hy; let q' := q.comp (glLinearEquiv g).toLinearMap
  have hdet_norm : ‖((2 : ℚ_[p]) • q'.halfGramMatrix).det‖ ≤ (p : ℝ) ^ (-∑ i : Fin n, y i) := by
    refine norm_det_le_of_entry_norm_sq_le _ y y (by omega) fun i j ↦ ?_
    have huc := ((isAdmissibleGKTuple_iff_norm q' y).mp hg).2 i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.smul_apply, smul_eq_mul, halfGramMatrix_diag, ← upperCoeff_self,
        norm_mul, mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (2 : ℤ_[p]).2)).trans
        huc
    · rw [Matrix.smul_apply, smul_eq_mul, halfGramMatrix_of_ne q' hij,
        mul_inv_cancel_left₀ (by norm_num : (2 : ℚ_[p]) ≠ 0)]; exact huc
  rw [show ((2 : ℚ_[p]) • q'.halfGramMatrix).det =
      ((g.det : ℤ_[p]) : ℚ_[p]) ^ 2 * ((2 : ℚ_[p]) • q.halfGramMatrix).det by
      simp only [Matrix.det_smul, Fintype.card_fin, q', det_halfGramMatrix_comp_gl]; ring,
    norm_mul, norm_pow, norm_coe_padicInt_unit g.det, one_pow, one_mul] at hdet_norm
  exact norm_le_zpow_iff.mp hdet_norm (by
    rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) hq)
/-- Every nondegenerate `ℤ_[p]`-lattice has a lexicographically greatest tuple in `S(L)`. -/
theorem exists_greatest_lex_gkLatticeSet (hq : q.IsNondegenerateLattice) :
    ∃ a ∈ q.gkLatticeSet, ∀ y ∈ q.gkLatticeSet, toLex y ≤ toLex a := by
  let B : ℤ := ((2 : ℚ_[p]) • q.halfGramMatrix).det.valuation
  have hind : ∀ k : ℕ, k ≤ n → ∃ a ∈ q.gkLatticeSet, ∀ y ∈ q.gkLatticeSet,
      (∃ i : Fin n, i.val < k ∧ (∀ j : Fin n, j < i → y j = a j) ∧ y i < a i) ∨
        (∀ i : Fin n, i.val < k → y i = a i) := by
    intro k; induction k with
    | zero => intro _; obtain ⟨y₀, hy₀⟩ := q.gkLatticeSet_nonempty
              exact ⟨y₀, hy₀, fun _ _ ↦ Or.inr fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hkn; obtain ⟨a, ha_mem, ha_opt⟩ := ih (Nat.le_of_succ_le hkn)
      let idx : Fin n := ⟨k, hkn⟩; let F1 : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < k
      let F2 : Finset (Fin n) := Finset.univ.filter fun i ↦ k ≤ i.val
      have hSk_bdd : BddAbove
          {v : ℤ | ∃ y ∈ q.gkLatticeSet, (∀ i : Fin n, i.val < k → y i = a i) ∧ y idx = v} := by
        refine ⟨max 0 (B - ∑ i ∈ F1, a i), fun v ⟨y, hy_mem, hy_pre, hv⟩ ↦ ?_⟩
        subst hv; obtain ⟨g, hg⟩ := (mem_gkLatticeSet_iff q y).mp hy_mem
        have hsplit : ∑ i : Fin n, y i = (∑ i ∈ F1, a i) + ∑ i ∈ F2, y i := by
          rw [show ∑ i ∈ F1, a i = ∑ i ∈ F1, y i from
              Finset.sum_congr rfl fun i hi ↦ (hy_pre i (Finset.mem_filter.mp hi).2).symm,
            ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
          congr 1; ext i; simp [lt_or_ge]
        have hsuf_ge : (F2.card : ℤ) * y idx ≤ ∑ i ∈ F2, y i := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun i hi ↦ hg.1 (show idx ≤ i from (Finset.mem_filter.mp hi).2)
        have hcard : (1 : ℤ) ≤ F2.card := by
          exact_mod_cast Finset.card_pos.mpr
            ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
        have hbound : (F2.card : ℤ) * y idx ≤ B - ∑ i ∈ F1, a i := by
          linarith [sum_le_valuation_det_two_mul_halfGramMatrix hq hy_mem]
        rcases le_or_gt (y idx) 0 with hle0 | hgt0
        · exact hle0.trans (le_max_left _ _)
        · exact ((le_mul_of_one_le_left hgt0.le hcard).trans hbound).trans (le_max_right _ _)
      obtain ⟨_, ⟨a', ha'_mem, ha'_pre, rfl⟩, hv_max⟩ :=
        Int.exists_greatest_of_bdd hSk_bdd ⟨a idx, a, ha_mem, fun _ _ ↦ rfl, rfl⟩
      refine ⟨a', ha'_mem, fun y hy_mem ↦ (ha_opt y hy_mem).elim
        (fun ⟨i, hik, hlt, hylt⟩ ↦ Or.inl ⟨i, Nat.lt_succ_of_lt hik,
          fun j hji ↦ by rw [hlt j hji, ha'_pre j (lt_trans hji hik)], by rwa [ha'_pre i hik]⟩)
        (fun heq ↦ (lt_or_eq_of_le (hv_max (y idx) ⟨y, hy_mem, heq, rfl⟩)).elim
          (fun hlt ↦ Or.inl ⟨idx, Nat.lt_succ_self k,
            fun j hji ↦ by rw [heq j hji, ha'_pre j hji], hlt⟩)
          (fun hidx_eq ↦ Or.inr fun i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
            (fun hlt' ↦ by rw [heq i hlt', ha'_pre i hlt'])
            (fun heq' ↦ by rw [show i = idx from Fin.ext heq', hidx_eq])))⟩
  obtain ⟨a, ha_mem, ha_opt⟩ := hind n le_rfl
  exact ⟨a, ha_mem, fun y hy_mem ↦ (ha_opt y hy_mem).elim
    (fun ⟨i, _, hpre, hlt⟩ ↦ le_of_lt ⟨i, hpre, hlt⟩)
    (fun heq ↦ by rw [show y = a from funext fun i ↦ heq i i.isLt])⟩
/-- The Gross--Keating invariant `GK(q) : Fin n → ℤ` (`0` if `q` is degenerate). -/
def grossKeating (q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p]) : Fin n → ℤ :=
  @dite _ q.IsNondegenerateLattice (Classical.propDecidable _)
    (fun hq ↦ (exists_greatest_lex_gkLatticeSet hq).choose) (fun _ ↦ 0)
theorem grossKeating_mem_gkLatticeSet (hq : q.IsNondegenerateLattice) :
    q.grossKeating ∈ q.gkLatticeSet := by
  simp only [grossKeating, hq, ↓reduceDIte]
  exact (exists_greatest_lex_gkLatticeSet hq).choose_spec.1
theorem toLex_le_grossKeating (hq : q.IsNondegenerateLattice) {y : Fin n → ℤ}
    (hy : y ∈ q.gkLatticeSet) : toLex y ≤ toLex q.grossKeating := by
  simp only [grossKeating, hq, ↓reduceDIte]
  exact (exists_greatest_lex_gkLatticeSet hq).choose_spec.2 y hy
theorem grossKeating_monotone (hq : q.IsNondegenerateLattice) : Monotone q.grossKeating :=
  let ⟨_, hg⟩ := (mem_gkLatticeSet_iff q _).mp (grossKeating_mem_gkLatticeSet hq); hg.1
theorem grossKeating_eq_of_isGreatest (hq : q.IsNondegenerateLattice) {a : Fin n → ℤ}
    (ha : a ∈ q.gkLatticeSet) (hmax : ∀ y ∈ q.gkLatticeSet, toLex y ≤ toLex a) :
    q.grossKeating = a :=
  toLex.injective (le_antisymm (hmax _ (grossKeating_mem_gkLatticeSet hq))
    (toLex_le_grossKeating hq ha))
/-- A `GL_n(ℤ_[p])`-basis `g` is optimal for `q` if `GK(q) ∈ S(g)`. -/
def IsOptimalGKBasis (q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p]) (g : GL (Fin n) ℤ_[p]) : Prop :=
  q.grossKeating ∈ q.gkTupleSet g
theorem isOptimalGKBasis_iff (q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p]) (g : GL (Fin n) ℤ_[p]) :
    q.IsOptimalGKBasis g ↔ q.grossKeating ∈ q.gkTupleSet g := Iff.rfl
theorem exists_isOptimalGKBasis (hq : q.IsNondegenerateLattice) :
    ∃ g : GL (Fin n) ℤ_[p], q.IsOptimalGKBasis g :=
  (mem_gkLatticeSet_iff q _).mp (grossKeating_mem_gkLatticeSet hq)
/-- The sum `|GK(L)| = ∑ i, GK(L)_i` of the Gross--Keating invariants. -/
def grossKeatingSum (q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p]) : ℤ := ∑ i, q.grossKeating i
theorem grossKeatingSum_def (q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p]) :
    q.grossKeatingSum = ∑ i, q.grossKeating i := rfl
theorem grossKeatingSum_le_valuation_det_two_mul (hq : q.IsNondegenerateLattice) :
    q.grossKeatingSum ≤ ((2 : ℚ_[p]) • q.halfGramMatrix).det.valuation :=
  sum_le_valuation_det_two_mul_halfGramMatrix hq (grossKeating_mem_gkLatticeSet hq)
/-- Invariance of Gross--Keating invariants under `GL_n(ℤ_[p])` change of basis. -/
theorem grossKeating_comp_gl (q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p]) (g : GL (Fin n) ℤ_[p]) :
    (q.comp (glLinearEquiv g).toLinearMap).grossKeating = q.grossKeating := by
  by_cases hq : q.IsNondegenerateLattice
  · refine grossKeating_eq_of_isGreatest ((isNondegenerateLattice_comp_gl_iff q g).mpr hq)
      (by rw [gkLatticeSet_comp_gl]; exact grossKeating_mem_gkLatticeSet hq)
      (fun y hy ↦ by rw [gkLatticeSet_comp_gl] at hy; exact toLex_le_grossKeating hq hy)
  · simp [grossKeating, hq, mt (isNondegenerateLattice_comp_gl_iff q g).mp hq]
theorem grossKeatingSum_comp_gl (q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p])
    (g : GL (Fin n) ℤ_[p]) :
    (q.comp (glLinearEquiv g).toLinearMap).grossKeatingSum = q.grossKeatingSum := by
  simp [grossKeatingSum, grossKeating_comp_gl]
private lemma gkLatticeSet_smul_eq (q : QuadraticMap ℤ_[p] (Fin n → ℤ_[p]) ℚ_[p])
    {c : ℚ_[p]} (hc : c ≠ 0) :
    (c • q).gkLatticeSet = (fun y : Fin n → ℤ ↦ fun i ↦ y i + c.valuation) '' q.gkLatticeSet := by
  have hcomp : ∀ g : GL (Fin n) ℤ_[p], (c • q).comp (glLinearEquiv g).toLinearMap =
      c • (q.comp (glLinearEquiv g).toLinearMap) := fun g ↦ by ext x; simp [QuadraticMap.comp_apply]
  ext z
  simp only [Set.mem_image, mem_gkLatticeSet_iff, mem_gkTupleSet_iff, isAdmissibleGKTuple_iff]
  refine ⟨fun ⟨g, hz_mono, hz_val⟩ ↦ ⟨fun i ↦ z i - c.valuation,
      ⟨g, fun i j hij ↦ sub_le_sub_right (hz_mono hij) _, fun i j hij hne ↦ by
        have hle := hz_val i j hij (by rw [hcomp, upperCoeff_smul]; exact mul_ne_zero hc hne)
        rw [hcomp, upperCoeff_smul, Padic.valuation_mul hc hne] at hle; dsimp only; omega⟩,
      funext fun i ↦ sub_add_cancel _ _⟩, fun ⟨y, ⟨g, hy_mono, hy_val⟩, hz⟩ ↦ ⟨g, fun i j hij ↦ by
      subst hz; dsimp only; have := hy_mono hij; omega, fun i j hij hne' ↦ by
      subst hz; rw [hcomp, upperCoeff_smul] at hne' ⊢; have hne := right_ne_zero_of_mul hne'
      rw [Padic.valuation_mul hc hne]; have := hy_val i j hij hne; dsimp only; omega⟩⟩
theorem grossKeating_smul (hq : q.IsNondegenerateLattice) {c : ℚ_[p]} (hc : c ≠ 0) :
    (c • q).grossKeating = fun i ↦ q.grossKeating i + c.valuation := by
  refine grossKeating_eq_of_isGreatest ((isNondegenerateLattice_smul_iff q hc).mpr hq)
    (by rw [gkLatticeSet_smul_eq q hc]
        exact ⟨q.grossKeating, grossKeating_mem_gkLatticeSet hq, rfl⟩) (fun z hz ↦ ?_)
  rw [gkLatticeSet_smul_eq q hc] at hz; rcases hz with ⟨y, hy, rfl⟩
  rcases eq_or_lt_of_le (toLex_le_grossKeating hq hy) with heq | ⟨i, hpre, hlt⟩
  · rw [toLex.injective heq]
  · exact le_of_lt ⟨i, fun j hji ↦ by simp only [Pi.toLex_apply] at hpre ⊢; rw [hpre j hji],
      by simp only [Pi.toLex_apply] at hlt ⊢; omega⟩
/-- Scaling `q` by `p^k` shifts every Gross--Keating invariant by `k`. -/
theorem grossKeating_zpow_smul (hq : q.IsNondegenerateLattice) (k : ℤ) :
    (((p : ℚ_[p]) ^ k) • q).grossKeating = fun i ↦ q.grossKeating i + k := by
  rw [grossKeating_smul hq (zpow_ne_zero k padic_ne_zero), Padic.valuation_zpow,
    Padic.valuation_p, mul_one]
/-- Scaling `q` by a `p`-adic unit leaves the Gross--Keating invariants unchanged. -/
theorem grossKeating_unit_smul (hq : q.IsNondegenerateLattice) (u : ℤ_[p]ˣ) :
    ((((u : ℤ_[p]) : ℚ_[p])) • q).grossKeating = q.grossKeating := by
  ext i; simp [grossKeating_smul hq (coe_padicInt_unit_ne_zero u), valuation_coe_padicInt_unit u]

/-! ### Section 3: Lemma `gk-inv-rk2` (a) — Minimal valuation of `q` -/

theorem isLeast_valuation_grossKeating_zero (hq : q.IsNondegenerateLattice) (hn : 0 < n) :
    IsLeast {v : ℤ | ∃ x : Fin n → ℤ_[p], q x ≠ 0 ∧ (q x).valuation = v}
      (q.grossKeating ⟨0, hn⟩) := by
  obtain ⟨g, hg⟩ := exists_isOptimalGKBasis hq
  let q' := q.comp (glLinearEquiv g).toLinearMap; let g0 : ℤ := q.grossKeating ⟨0, hn⟩
  have hle_all : ∀ x : Fin n → ℤ_[p], q x ≠ 0 → g0 ≤ (q x).valuation := fun x hqx ↦ by
    let c := (glLinearEquiv g).symm x
    have hadm := (isAdmissibleGKTuple_iff_forall q' q.grossKeating).mp hg
    have huc_le : ∀ i j : Fin n, ‖q'.upperCoeff i j‖ ≤ (p : ℝ) ^ (-g0) := fun i j ↦
      norm_le_zpow_iff.mpr fun hne ↦ by
        have := hadm.1 (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.val)
        have := hadm.1 (show (⟨0, hn⟩ : Fin n) ≤ j from Nat.zero_le j.val)
        have := hadm.2 i j hne; omega
    refine norm_le_zpow_iff.mp (by
      rw [show q x = q' c by simp [q', c, QuadraticMap.comp_apply], apply_eq_sum_upperCoeff]
      refine (Padic.nonarchimedean _ _).trans (max_le
        (padic_norm_finset_sum_le _ _ (zpow_nonneg (padic_pos_real (p := p)).le _) fun i _ ↦ by
          rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) (c i).2)).trans (huc_le i i))
        (padic_norm_finset_sum_le _ _ (zpow_nonneg (padic_pos_real (p := p)).le _) fun i _ ↦
          padic_norm_finset_sum_le _ _ (zpow_nonneg (padic_pos_real (p := p)).le _) fun j _ ↦ by
            rw [norm_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _)
              ((mul_le_of_le_one_left (norm_nonneg _) (c i).2).trans (c j).2)).trans
              (huc_le i j)))) hqx
  refine ⟨?_, fun v ⟨x, hqx, hv⟩ ↦ hv ▸ hle_all x hqx⟩
  by_contra hno; simp only [Set.mem_ofPred_eq, not_exists, not_and] at hno
  have hgt : ∀ x : Fin n → ℤ_[p], ‖q' x‖ ≤ (p : ℝ) ^ (-(g0 + 1)) := fun x ↦
    norm_le_zpow_iff.mpr fun hqx ↦ by
      have h1 := hle_all (glLinearEquiv g x) hqx; have h2 := hno (glLinearEquiv g x) hqx
      change g0 + 1 ≤ (q (glLinearEquiv g x)).valuation; omega
  exact not_lt_of_ge (toLex_le_grossKeating hq <| (mem_gkLatticeSet_iff q (fun _ ↦ g0 + 1)).mpr
      ⟨g, (isAdmissibleGKTuple_iff q' (fun _ ↦ g0 + 1)).mpr ⟨fun _ _ _ ↦ le_rfl, fun i j _ hne ↦ by
        have h1 : g0 + 1 ≤ (q'.upperCoeff i j).valuation := norm_le_zpow_iff.mp (by
          by_cases hij : i = j
          · subst hij; rw [upperCoeff_self]; exact hgt _
          · rw [upperCoeff_of_ne q' hij]; exact padic_norm_polar_le q' hgt _ _) hne
        omega⟩⟩)
    ⟨⟨0, hn⟩, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim, by change g0 < g0 + 1; omega⟩
/-- Lemma `gk-inv-rk2` (a): `GK(L)_0 = min_{x ∈ L, q x ≠ 0} v_p(q(x))`. -/
theorem grossKeating_zero_eq_sInf (hq : q.IsNondegenerateLattice) (hn : 0 < n) :
    q.grossKeating ⟨0, hn⟩ = sInf {v : ℤ | ∃ x : Fin n → ℤ_[p], q x ≠ 0 ∧ (q x).valuation = v} :=
  (isLeast_valuation_grossKeating_zero hq hn).csInf_eq.symm
/-- A nondegenerate `ℤ_[p]`-lattice of positive rank is `ℤ_[p]`-valued iff `0 ≤ GK(L)_0`. -/
theorem isIntegralLattice_iff_grossKeating_zero_nonneg (hq : q.IsNondegenerateLattice)
    (hn : 0 < n) : (∀ x : Fin n → ℤ_[p], ‖q x‖ ≤ 1) ↔ 0 ≤ q.grossKeating ⟨0, hn⟩ := by
  have hleast := isLeast_valuation_grossKeating_zero hq hn
  refine ⟨fun hint ↦ ?_, fun h0 x ↦ ?_⟩
  · obtain ⟨x, hqx, hv⟩ := hleast.1
    exact hv ▸ (norm_le_zpow_iff (p := p) (k := 0)).mp (by simpa using hint x) hqx
  · simpa using (norm_le_zpow_iff (p := p) (k := 0)).mpr fun hqx ↦ h0.trans (hleast.2 ⟨x, hqx, rfl⟩)

/-! ### Section 4: Lemma `gk-inv-rk2` (b) & Lemma `gk-dep-V` (a) — Odd prime `p ≠ 2` -/

/-- For `p ≠ 2`, every nondegenerate `ℤ_[p]`-lattice admits a sorted orthogonal `GL_n`-basis. -/
theorem exists_sorted_orthogonal_basis_of_odd (hp : p ≠ 2) (hq : q.IsNondegenerateLattice) :
    ∃ g : GL (Fin n) ℤ_[p],
      (∀ i j : Fin n, i ≠ j → QuadraticMap.polar q (glBasisVec g i) (glBasisVec g j) = 0) ∧
      (∀ i : Fin n, q (glBasisVec g i) ≠ 0) ∧
      Monotone (fun i : Fin n ↦ (q (glBasisVec g i)).valuation) := by
  let f : Fin n × Fin n → ℕ := fun ij ↦ (-(q.halfGramMatrix ij.1 ij.2).valuation).toNat
  let m : ℕ := Finset.univ.sup f
  have hsc : ∀ i j : Fin n, ‖(p : ℚ_[p]) ^ m * q.halfGramMatrix i j‖ ≤ 1 := fun i j ↦ by
    by_cases hij : q.halfGramMatrix i j = 0
    · rw [hij, mul_zero, norm_zero]; exact zero_le_one
    · rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul (pow_ne_zero _ padic_ne_zero) hij,
        Padic.valuation_pow, Padic.valuation_p, mul_one]
      linarith [Int.self_le_toNat (-(q.halfGramMatrix i j).valuation),
        Nat.cast_le (α := ℤ).mpr (Finset.le_sup (f := f) (Finset.mem_univ (i, j)))]
  let M : Matrix (Fin n) (Fin n) ℤ_[p] := Matrix.of fun i j ↦ ⟨_, hsc i j⟩
  let B : LinearMap.BilinForm ℤ_[p] (Fin n → ℤ_[p]) := Matrix.toBilin' M
  have hBsym : B.IsSymm := ⟨fun x y ↦ by
    simp only [B, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show M i j = M j i from PadicInt.ext <|
        congrArg ((p : ℚ_[p]) ^ m * ·) (congrFun (congrFun q.halfGramMatrix_isSymm j) i)]; ring⟩
  have hB_eval : ∀ x y : Fin n → ℤ_[p],
      ((B x y : ℤ_[p]) : ℚ_[p]) = (2 : ℚ_[p])⁻¹ * (p : ℚ_[p]) ^ m * QuadraticMap.polar q x y :=
    fun x y ↦ by
      rw [polar_eq_sum_halfGramMatrix, mul_comm (2 : ℚ_[p])⁻¹, mul_assoc,
        inv_mul_cancel_left₀ (by norm_num : (2 : ℚ_[p]) ≠ 0), Finset.mul_sum]
      simp only [B, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, PadicInt.coe_sum,
        PadicInt.coe_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        change (x i : ℚ_[p]) * (((p : ℚ_[p]) ^ m * q.halfGramMatrix i j) * (y j : ℚ_[p])) = _; ring
  obtain ⟨b0, hb0⟩ := hBsym.exists_orthogonal_basis_of_isUnit_two (PadicInt.isUnit_two hp)
  have hfin : Module.finrank ℤ_[p] (Fin n → ℤ_[p]) = n := Module.finrank_fin_fun ℤ_[p]
  let b1 := b0.reindex (finCongr hfin); let σ := Tuple.sort (fun i : Fin n ↦ (q (b1 i)).valuation)
  let b := b1.reindex σ.symm; let eStd := Pi.basisFun ℤ_[p] (Fin n)
  let g : GL (Fin n) ℤ_[p] := Matrix.GeneralLinearGroup.mk'' (eStd.toMatrix b) (by
    let eqv := eStd.equiv b (Equiv.refl (Fin n))
    rw [show eStd.toMatrix b = LinearMap.toMatrix eStd eStd eqv.toLinearMap by
      ext i j; simp [eqv, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]]
    exact LinearEquiv.isUnit_det eqv eStd eStd)
  have hgb : ∀ i : Fin n, glBasisVec g i = b i := fun i ↦ by
    ext k; simp [g, glBasisVec, eStd, Module.Basis.toMatrix_apply]
  have hortho : ∀ i j : Fin n, i ≠ j →
      QuadraticMap.polar q (glBasisVec g i) (glBasisVec g j) = 0 := fun i j hij ↦ by
    have hev := hB_eval (b i) (b j); have hBij : B (b i) (b j) = 0 := by
      simpa [b, b1] using hb0 fun heq ↦ hij (σ.injective ((finCongr hfin).symm.injective heq))
    rw [hBij, PadicInt.coe_zero] at hev; rw [hgb i, hgb j]
    exact (mul_eq_zero.mp hev.symm).resolve_left
      (mul_ne_zero (inv_ne_zero (by norm_num)) (pow_ne_zero m padic_ne_zero))
  exact ⟨g, hortho, fun i hi ↦ ((isNondegenerateLattice_comp_gl_iff q g).mpr hq) <|
    Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
      by_cases hij : i = j
      · subst hij; simpa [QuadraticMap.comp_apply, glBasisVec] using hi
      · rw [halfGramMatrix_apply, polar_comp_gl_single, hortho i j hij, mul_zero],
    fun i j hij ↦ by
      simpa [hgb, b, b1, σ] using Tuple.monotone_sort (fun i : Fin n ↦ (q (b1 i)).valuation) hij⟩
theorem isDiagonalizableLattice_of_odd (hp : p ≠ 2) (hq : q.IsNondegenerateLattice) :
    q.IsDiagonalizableLattice :=
  let ⟨g, hortho, _, _⟩ := exists_sorted_orthogonal_basis_of_odd hp hq; ⟨g, hortho⟩
private theorem partial_sum_le_of_diag_odd (hp : p ≠ 2) (hq : q.IsNondegenerateLattice)
    (hdiag : ∀ i j : Fin n, i ≠ j → QuadraticMap.polar q (Pi.single i 1) (Pi.single j 1) = 0)
    {y : Fin n → ℤ} (hy : y ∈ q.gkLatticeSet) {m : ℕ} (hm : m ≤ n) :
    ∑ r : Fin m, y (Fin.castLE hm r) ≤
      ∑ r : Fin m, (q (Pi.single (Fin.castLE hm r) 1)).valuation := by
  obtain ⟨g, hg⟩ := (mem_gkLatticeSet_iff q y).mp hy; let q' := q.comp (glLinearEquiv g).toLinearMap
  have hT'_norm : ∀ i j : Fin n, ‖q'.halfGramMatrix i j‖ ^ 2 ≤ (p : ℝ) ^ (-(y i + y j)) := by
    intro i j; have huc := ((isAdmissibleGKTuple_iff_norm q' y).mp hg).2 i j; by_cases hij : i = j
    · subst hij; simpa [halfGramMatrix_diag, upperCoeff_self] using huc
    · have h2norm : ‖(2 : ℚ_[p])‖ = 1 := by
        rw [show (2 : ℚ_[p]) = ((2 : ℤ_[p]) : ℚ_[p]) by norm_cast]
        exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_two hp)
      rw [halfGramMatrix_of_ne q' hij, norm_mul, norm_inv, h2norm, inv_one, one_mul]; exact huc
  let A := (g⁻¹.1.map (algebraMap ℤ_[p] ℚ_[p]))ᵀ; let B := g⁻¹.1.map (algebraMap ℤ_[p] ℚ_[p])
  have hT_eq : q.halfGramMatrix = A * q'.halfGramMatrix * B := by
    conv_lhs => rw [show q = q'.comp (glLinearEquiv g⁻¹).toLinearMap by
      ext x; simp [q', QuadraticMap.comp_apply]]
    exact halfGramMatrix_comp_gl q' g⁻¹
  let e : Fin m → Fin n := Fin.castLE hm; let S := q.halfGramMatrix.submatrix e e
  have hS_det_eq : S.det = ∏ r : Fin m, q (Pi.single (e r) 1) := by
    rw [show S = Matrix.diagonal (fun r : Fin m ↦ q (Pi.single (e r) 1)) by
      ext r s; by_cases hrs : r = s
      · subst hrs; simp [S, Matrix.submatrix_apply]
      · simp [S, Matrix.submatrix_apply, hrs, halfGramMatrix_apply,
          hdiag (e r) (e s) (fun h ↦ hrs (Fin.castLE_injective hm h))], Matrix.det_diagonal]
  have hne_diag : ∀ i : Fin n, q (Pi.single i 1) ≠ 0 := fun i hi ↦ hq <|
    Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
      by_cases hij : i = j
      · subst hij; simpa [halfGramMatrix_diag] using hi
      · simp [halfGramMatrix_apply, hdiag i j hij]
  have hS_det_expand : S.det = ∑ φ : Fin m → Fin n, ∑ ψ : Fin m → Fin n,
      (∏ r : Fin m, A (e r) (φ r)) * (∏ s : Fin m, B (ψ s) (e s)) *
        (Matrix.of fun r s : Fin m ↦ q'.halfGramMatrix (φ r) (ψ s)).det := by
    have hS_entry : ∀ r s : Fin m, S r s =
        ∑ ij : Fin n × Fin n, A (e r) ij.1 * q'.halfGramMatrix ij.1 ij.2 * B ij.2 (e s) :=
      fun r s ↦ by rw [Fintype.sum_prod_type]
                   simp only [S, Matrix.submatrix_apply, hT_eq, Matrix.mul_apply, Finset.sum_mul]
                   rw [Finset.sum_comm]
    rw [Matrix.det_apply]; simp_rw [hS_entry, show ∀ σ : Equiv.Perm (Fin m),
        ∏ r, ∑ ij : Fin n × Fin n, A (e (σ r)) ij.1 * q'.halfGramMatrix ij.1 ij.2 * B ij.2 (e r) =
          ∑ φ : Fin m → Fin n, ∑ ψ : Fin m → Fin n, (∏ r, A (e r) (φ r)) * (∏ s, B (ψ s) (e s)) *
            (∏ r, q'.halfGramMatrix (φ (σ r)) (ψ r)) from fun σ ↦ by
      rw [Fintype.prod_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv ⟨fun f ↦ (fun r ↦ (f (σ⁻¹ r)).1, fun r ↦ (f r).2),
        fun p r ↦ (p.1 (σ r), p.2 r), fun f ↦ by ext r <;> simp, fun p ↦ by ext r <;> simp⟩
        _ _ fun f ↦ ?_; simp only [Equiv.coe_fn_mk, Finset.prod_mul_distrib]
      rw [Fintype.prod_equiv σ (fun r ↦ A (e (σ r)) (f r).1) (fun r ↦ A (e r) (f (σ⁻¹ r)).1)
        (fun r ↦ by simp), show ∏ r, q'.halfGramMatrix (f r).1 (f r).2 =
        ∏ r, q'.halfGramMatrix (f (σ⁻¹ (σ r))).1 (f r).2 by simp]; ring, Finset.smul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [Matrix.det_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]; ring
  have hS_norm : ‖S.det‖ ≤ (p : ℝ) ^ (-∑ r : Fin m, y (e r)) := by
    rw [hS_det_expand]
    refine padic_norm_finset_sum_le _ _ (zpow_nonneg (padic_pos_real (p := p)).le _) fun φ _ ↦
      padic_norm_finset_sum_le _ _ (zpow_nonneg (padic_pos_real (p := p)).le _) fun ψ _ ↦ ?_
    by_cases hφ : Function.Injective φ
    · by_cases hψ : Function.Injective ψ
      · have hprod1 : ∀ f : Fin m → ℤ_[p], ‖∏ r : Fin m, (f r : ℚ_[p])‖ ≤ 1 := fun f ↦ by
          rw [norm_prod, ← Finset.prod_const_one]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ (f r).2
        rw [norm_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _)
          ((mul_le_of_le_one_left (norm_nonneg _) (hprod1 fun r ↦ g⁻¹.1 (φ r) (e r))).trans
            (hprod1 fun s ↦ g⁻¹.1 (ψ s) (e s)))).trans (norm_det_le_of_entry_norm_sq_le
          (Matrix.of fun r s : Fin m ↦ q'.halfGramMatrix (φ r) (ψ s))
          (fun r ↦ y (φ r)) (fun s ↦ y (ψ s)) (S := ∑ r : Fin m, y (e r))
          (by linarith [sum_le_sum_of_injective_monotone hm hg.1 hφ,
            sum_le_sum_of_injective_monotone hm hg.1 hψ]) (fun r s ↦ hT'_norm (φ r) (ψ s)))
      · obtain ⟨s₁, s₂, hψeq, hne⟩ : ∃ s₁ s₂, ψ s₁ = ψ s₂ ∧ s₁ ≠ s₂ := by
          simpa [Function.Injective] using hψ
        rw [Matrix.det_zero_of_column_eq hne fun r ↦ by simp [hψeq], mul_zero, norm_zero]
        exact zpow_nonneg (padic_pos_real (p := p)).le _
    · obtain ⟨r₁, r₂, hφeq, hne⟩ : ∃ r₁ r₂, φ r₁ = φ r₂ ∧ r₁ ≠ r₂ := by
        simpa [Function.Injective] using hφ
      rw [Matrix.det_zero_of_row_eq hne (funext fun s ↦ by simp [hφeq]), mul_zero, norm_zero]
      exact zpow_nonneg (padic_pos_real (p := p)).le _
  have hle := norm_le_zpow_iff.mp hS_norm
    (by rw [hS_det_eq]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hne_diag (e r))
  rwa [hS_det_eq, valuation_finset_prod _ _ fun r _ ↦ hne_diag (e r)] at hle
/-- Lemma `gk-inv-rk2` (b): for an odd prime `p ≠ 2` and any orthogonal `GL_n(ℤ_[p])`-basis `g`
sorted by increasing valuation of `q(e_i)`, `GK(q)_i = v_p(q(e_i))`. -/
theorem grossKeating_of_odd_prime (hp : p ≠ 2) (hq : q.IsNondegenerateLattice)
    (g : GL (Fin n) ℤ_[p])
    (hortho : ∀ i j : Fin n, i ≠ j → QuadraticMap.polar q (glBasisVec g i) (glBasisVec g j) = 0)
    (hmono : Monotone fun i : Fin n ↦ (q (glBasisVec g i)).valuation) :
    q.grossKeating = fun i : Fin n ↦ (q (glBasisVec g i)).valuation := by
  let q' := q.comp (glLinearEquiv g).toLinearMap
  have hdiag : ∀ i j : Fin n, i ≠ j →
      QuadraticMap.polar q' (Pi.single i 1) (Pi.single j 1) = 0 := fun i j hij ↦ by
    rw [polar_comp_gl_single, hortho i j hij]
  rw [← grossKeating_comp_gl q g]
  have hgoal : q'.grossKeating = fun i : Fin n ↦ (q' (Pi.single i 1)).valuation :=
    grossKeating_eq_of_isGreatest ((isNondegenerateLattice_comp_gl_iff q g).mpr hq)
      ((mem_gkLatticeSet_iff q' _).mpr ⟨1, by
        rw [mem_gkTupleSet_iff, comp_gl_one, isAdmissibleGKTuple_iff]
        refine ⟨by simpa [q', QuadraticMap.comp_apply, glBasisVec, glLinearEquiv_single] using
            hmono, fun i j _ hij ↦ ?_⟩; by_cases heq : i = j
        · subst heq; simp only [upperCoeff_self]; omega
        · exact (hij (by rw [upperCoeff_of_ne q' heq]; exact hdiag i j heq)).elim⟩)
      fun y hy ↦ by
        by_contra hlt; rw [not_le] at hlt; rcases hlt with ⟨k, hpre, hk⟩
        simp only [Pi.toLex_apply] at hpre hk
        have hps := partial_sum_le_of_diag_odd hp ((isNondegenerateLattice_comp_gl_iff q g).mpr hq)
          hdiag hy (Nat.succ_le_of_lt k.isLt)
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_congr rfl fun r _ ↦
            (hpre (Fin.castLE (Nat.succ_le_of_lt k.isLt) r.castSucc) r.isLt).symm,
          show Fin.castLE (Nat.succ_le_of_lt k.isLt) (Fin.last k.val) = k from Fin.ext rfl] at hps
        linarith
  simpa [q', QuadraticMap.comp_apply, glBasisVec, glLinearEquiv_single] using hgoal
/-- Lemma `gk-dep-V` (a): for an odd prime `p ≠ 2`, `|GK(L)| = v_p(det L)`. -/
theorem grossKeatingSum_eq_valuation_det_of_odd (hp : p ≠ 2) (hq : q.IsNondegenerateLattice) :
    q.grossKeatingSum = q.halfGramMatrix.det.valuation := by
  obtain ⟨g, hortho, hne, hmono⟩ := exists_sorted_orthogonal_basis_of_odd hp hq
  rw [grossKeatingSum_def, grossKeating_of_odd_prime hp hq g hortho hmono,
    ← valuation_det_halfGramMatrix_comp_gl q g,
    show (q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix =
      Matrix.diagonal (fun i : Fin n ↦ q (glBasisVec g i)) by
      ext i j; by_cases hij : i = j
      · subst hij; simp [QuadraticMap.comp_apply, glBasisVec]
      · simp [hij, halfGramMatrix_apply, polar_comp_gl_single, hortho i j hij],
    Matrix.det_diagonal, valuation_finset_prod _ _ fun i _ ↦ hne i]
end GeneralGK

/-! ### Section 5: Binary constructor and dyadic rank-2 classification (`p = 2, n = 2`) -/

/-- Explicit binary quadratic `ℤ_[p]`-lattice `q(x, y) = a x^2 + b x y + c y^2`. -/
def binaryLattice (a b c : ℚ_[p]) : QuadraticMap ℤ_[p] (Fin 2 → ℤ_[p]) ℚ_[p] where
  toFun x := a * (x 0 : ℚ_[p]) ^ 2 + b * (x 0 : ℚ_[p]) * (x 1 : ℚ_[p]) + c * (x 1 : ℚ_[p]) ^ 2
  toFun_smul r x := by change _ = ((r * r : ℤ_[p]) : ℚ_[p]) * _; simp [PadicInt.coe_mul]; ring
  exists_companion' := ⟨LinearMap.mk₂ ℤ_[p]
    (fun x y ↦ 2 * a * (x 0 : ℚ_[p]) * (y 0 : ℚ_[p]) +
      b * ((x 0 : ℚ_[p]) * (y 1 : ℚ_[p]) + (x 1 : ℚ_[p]) * (y 0 : ℚ_[p])) +
      2 * c * (x 1 : ℚ_[p]) * (y 1 : ℚ_[p]))
    (fun _ _ _ ↦ by simp [PadicInt.coe_add]; ring)
    (fun r _ _ ↦ by change _ = (r : ℚ_[p]) * _; simp [PadicInt.coe_mul]; ring)
    (fun _ _ _ ↦ by simp [PadicInt.coe_add]; ring)
    (fun r _ _ ↦ by change _ = (r : ℚ_[p]) * _; simp [PadicInt.coe_mul]; ring),
    fun _ _ ↦ by simp [PadicInt.coe_add]; ring⟩
@[simp] theorem binaryLattice_apply (a b c : ℚ_[p]) (x : Fin 2 → ℤ_[p]) :
    binaryLattice a b c x =
      a * (x 0 : ℚ_[p]) ^ 2 + b * (x 0 : ℚ_[p]) * (x 1 : ℚ_[p]) + c * (x 1 : ℚ_[p]) ^ 2 := rfl
theorem polar_binaryLattice (a b c : ℚ_[p]) (x y : Fin 2 → ℤ_[p]) :
    QuadraticMap.polar (binaryLattice a b c) x y = 2 * a * (x 0 : ℚ_[p]) * (y 0 : ℚ_[p]) +
      b * ((x 0 : ℚ_[p]) * (y 1 : ℚ_[p]) + (x 1 : ℚ_[p]) * (y 0 : ℚ_[p])) +
      2 * c * (x 1 : ℚ_[p]) * (y 1 : ℚ_[p]) := by
  simp only [QuadraticMap.polar, binaryLattice_apply, Pi.add_apply, PadicInt.coe_add]; ring
theorem halfGramMatrix_binaryLattice (a b c : ℚ_[p]) :
    (binaryLattice a b c).halfGramMatrix =
      Matrix.of ![![a, (2 : ℚ_[p])⁻¹ * b], ![(2 : ℚ_[p])⁻¹ * b, c]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [halfGramMatrix_apply, polar_binaryLattice]
theorem det_halfGramMatrix_binaryLattice (a b c : ℚ_[p]) :
    (binaryLattice a b c).halfGramMatrix.det = a * c - (4 : ℚ_[p])⁻¹ * b ^ 2 := by
  rw [halfGramMatrix_binaryLattice, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; field_simp [show (2 : ℚ_[p]) ≠ 0 by norm_num]; ring
theorem isNondegenerateLattice_binaryLattice_iff (a b c : ℚ_[p]) :
    (binaryLattice a b c).IsNondegenerateLattice ↔ a * c - (4 : ℚ_[p])⁻¹ * b ^ 2 ≠ 0 := by
  rw [IsNondegenerateLattice, det_halfGramMatrix_binaryLattice]

section DyadicRankTwo
variable {q : QuadraticMap ℤ_[2] (Fin 2 → ℤ_[2]) ℚ_[2]}
private def gl2OfMat (M : Matrix (Fin 2) (Fin 2) ℤ_[2]) (h : IsUnit M.det) : GL (Fin 2) ℤ_[2] :=
  Matrix.GeneralLinearGroup.mk'' M h
private lemma comp_gl2_eq_binaryLattice {q : QuadraticMap ℤ_[2] (Fin 2 → ℤ_[2]) ℚ_[2]}
    (g : GL (Fin 2) ℤ_[2]) {a b c : ℚ_[2]}
    (h : ∀ x y : ℤ_[2], q (x • glBasisVec g 0 + y • glBasisVec g 1) =
      a * (x : ℚ_[2]) ^ 2 + b * (x : ℚ_[2]) * (y : ℚ_[2]) + c * (y : ℚ_[2]) ^ 2) :
    q.comp (glLinearEquiv g).toLinearMap = binaryLattice a b c := by
  ext z; rw [QuadraticMap.comp_apply, LinearEquiv.coe_coe, show glLinearEquiv g z =
    z 0 • glBasisVec g 0 + z 1 • glBasisVec g 1 by
      conv_lhs => rw [show z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 by
        ext i; fin_cases i <;> simp]
      simp only [map_add, map_smul, glLinearEquiv_single], h, binaryLattice_apply]
private lemma isAdmissibleGKTuple_binaryLattice_of_norm {A B C : ℚ_[2]} {y₀ y₁ : ℤ}
    (hle : y₀ ≤ y₁) (hA : ‖A‖ ≤ (2 : ℝ) ^ (-y₀))
    (hB : ‖B‖ ^ 2 ≤ (2 : ℝ) ^ (-(y₀ + y₁))) (hC : ‖C‖ ≤ (2 : ℝ) ^ (-y₁)) :
    (binaryLattice A B C).IsAdmissibleGKTuple ![y₀, y₁] := by
  have hsq : ∀ {x : ℚ_[2]} {k : ℤ}, ‖x‖ ≤ (2 : ℝ) ^ (-k) → ‖x‖ ^ 2 ≤ ((2 : ℕ) : ℝ) ^ (-(k + k)) :=
    fun h ↦ (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by
      rw [← zpow_natCast, ← zpow_mul, show ((2 : ℕ) : ℝ) = 2 by norm_num]; congr 1
      simp only [Nat.cast_ofNat]; ring)
  refine (isAdmissibleGKTuple_iff_norm _ _).mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [hle] at hij ⊢, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · simpa [upperCoeff, binaryLattice_apply] using hsq hA
  · simpa [upperCoeff, polar_binaryLattice, show ((2 : ℕ) : ℝ) = 2 by norm_num] using hB
  · simpa [upperCoeff, polar_binaryLattice, add_comm, show ((2 : ℕ) : ℝ) = 2 by norm_num] using hB
  · simpa [upperCoeff, binaryLattice_apply] using hsq hC
private lemma le_grossKeating_fin2_one (hq : q.IsNondegenerateLattice) {a b : ℤ}
    (h0 : q.grossKeating 0 = a) (hmem : ![a, b] ∈ q.gkLatticeSet) : b ≤ q.grossKeating 1 := by
  rcases eq_or_lt_of_le (toLex_le_grossKeating hq hmem) with heq | ⟨i, _, hlt⟩
  · have := congrFun (toLex.injective heq) 1; simp at this; omega
  · fin_cases i <;> (dsimp [Pi.toLex_apply] at hlt; omega)
private lemma dyadic_anisotropic_x2_xy_y2 (x y : ℤ_[2])
    (h : (x : ℚ_[2]) ^ 2 + (x : ℚ_[2]) * (y : ℚ_[2]) + (y : ℚ_[2]) ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hz : x ^ 2 + x * y + y ^ 2 = 0 :=
    PadicInt.ext (by simpa [PadicInt.coe_add, PadicInt.coe_mul, sq] using h)
  by_contra hne; obtain ⟨i₀, q₀, w, hw1, hvw⟩ := PadicInt.exists_apply_eq_one_and_eq_smul ![x, y]
  have hq0 : q₀ ≠ 0 := fun h0 ↦ hne ⟨by simpa [h0] using congrFun hvw 0,
    by simpa [h0] using congrFun hvw 1⟩
  have hw0 : w 0 ^ 2 + w 0 * w 1 + w 1 ^ 2 = 0 := (mul_eq_zero.mp <| by
    have hx : x = q₀ * w 0 := congrFun hvw 0; have hy : y = q₀ * w 1 := congrFun hvw 1
    rw [hx, hy] at hz; linear_combination hz).resolve_left (pow_ne_zero 2 hq0)
  have hmod := congrArg PadicInt.toZMod hw0; simp only [map_add, map_pow, map_mul, map_zero] at hmod
  have h01 : PadicInt.toZMod (w 0) = 0 ∧ PadicInt.toZMod (w 1) = 0 := by
    revert hmod; generalize PadicInt.toZMod (w 0) = a; generalize PadicInt.toZMod (w 1) = b
    revert a b; decide
  fin_cases i₀ <;> (dsimp at hw1; have h1 := congrArg PadicInt.toZMod hw1; simp [h01] at h1)
private lemma diag_of_two_dvd_cross_left {a b c k : ℤ_[2]} (hk : b = 2 * k) (ha : IsUnit a) :
    (binaryLattice (a : ℚ_[2]) (b : ℚ_[2]) (c : ℚ_[2])).IsDiagonalizableLattice := by
  let t : ℤ_[2] := -((ha.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * k
  have h1q : 2 * (a : ℚ_[2]) * (t : ℚ_[2]) + (b : ℚ_[2]) = 0 := by
    simpa [PadicInt.coe_add, PadicInt.coe_mul, coe_two_padicInt, mul_assoc] using
      congrArg (fun z : ℤ_[2] ↦ (z : ℚ_[2])) (show 2 * (a * t) + b = 0 by
        rw [hk]; simp only [t, neg_mul, mul_neg, ← mul_assoc, IsUnit.mul_val_inv, one_mul]; ring)
  let g := gl2OfMat (Matrix.of ![![1, t], ![0, 1]]) (by simp [Matrix.det_fin_two])
  have h01 : QuadraticMap.polar (binaryLattice (a : ℚ_[2]) (b : ℚ_[2]) (c : ℚ_[2]))
      (glBasisVec g 0) (glBasisVec g 1) = 0 := by
    rw [polar_binaryLattice]; simp [g, gl2OfMat, glBasisVec]; linear_combination h1q
  exact ⟨g, fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact h01 | (rw [QuadraticMap.polar_comm]; exact h01)⟩

/-- Lemma `gk-inv-rk2` (c): normal form `2^e(x^2 + xy + y^2)` or `2^e xy` (nondiagonalizable). -/
theorem exists_basis_dyadic_nondiag (hq : q.IsNondegenerateLattice)
    (hnd : ¬ q.IsDiagonalizableLattice) :
    ∃ (e : ℤ) (g : GL (Fin 2) ℤ_[2]),
      ((∀ x : Fin 2 → ℤ_[2], x ≠ 0 → q x ≠ 0) ∧
        ∀ x y : ℤ_[2], q (x • glBasisVec g 0 + y • glBasisVec g 1) =
          (2 : ℚ_[2]) ^ e * ((x : ℚ_[2]) ^ 2 + (x : ℚ_[2]) * (y : ℚ_[2]) + (y : ℚ_[2]) ^ 2)) ∨
      ((∃ x : Fin 2 → ℤ_[2], x ≠ 0 ∧ q x = 0) ∧
        ∀ x y : ℤ_[2], q (x • glBasisVec g 0 + y • glBasisVec g 1) =
          (2 : ℚ_[2]) ^ e * ((x : ℚ_[2]) * (y : ℚ_[2]))) := by
  let e : ℤ := q.grossKeating 0; have hleast := isLeast_valuation_grossKeating_zero hq (by omega)
  let q' : QuadraticMap ℤ_[2] (Fin 2 → ℤ_[2]) ℚ_[2] := ((2 : ℚ_[2]) ^ (-e)) • q
  have hq'_norm : ∀ x : Fin 2 → ℤ_[2], ‖q' x‖ ≤ 1 := fun x ↦ by
    change ‖(2 : ℚ_[2]) ^ (-e) * q x‖ ≤ 1; rw [norm_mul, norm_two_zpow, neg_neg]
    have hqx : ‖q x‖ ≤ (2 : ℝ) ^ (-e) := norm_le_zpow_iff.mpr fun hne ↦ hleast.2 ⟨x, hne, rfl⟩
    exact (mul_le_mul_of_nonneg_left hqx (zpow_nonneg (by positivity) e)).trans_eq
      (by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero])
  let a : ℤ_[2] := ⟨q' (Pi.single 0 1), hq'_norm _⟩
  let b : ℤ_[2] :=
    ⟨QuadraticMap.polar q' (Pi.single 0 1) (Pi.single 1 1), padic_norm_polar_le q' hq'_norm _ _⟩
  let c : ℤ_[2] := ⟨q' (Pi.single 1 1), hq'_norm _⟩
  have hq'_bin : q' = binaryLattice (a : ℚ_[2]) (b : ℚ_[2]) (c : ℚ_[2]) := by
    ext z; rw [apply_eq_sum_upperCoeff, binaryLattice_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
    rw [hf0, hf1]; simp only [Finset.sum_singleton, Finset.sum_empty, add_zero, upperCoeff_self,
      upperCoeff_of_ne q' (by decide : (0 : Fin 2) ≠ 1)]
    change (z 0 : ℚ_[2]) ^ 2 * a + (z 1 : ℚ_[2]) ^ 2 * c + (z 0 : ℚ_[2]) * (z 1 : ℚ_[2]) * b = _
    ring
  have hb_unit : IsUnit b := by
    by_contra hnb; obtain ⟨k, hk⟩ := PadicInt.not_isUnit_iff_dvd.mp hnb
    have hnot_all : IsUnit a ∨ IsUnit c := by
      by_contra hnac; push Not at hnac; obtain ⟨x₀, hx₀_ne, hx₀_val⟩ := hleast.1
      have hq'x₀ : ‖q' x₀‖ = 1 := by
        change ‖(2 : ℚ_[2]) ^ (-e) * q x₀‖ = 1
        rw [norm_mul, norm_two_zpow, neg_neg, Padic.norm_eq_zpow_neg_valuation hx₀_ne,
          show (q x₀).valuation = e from hx₀_val, show ((2 : ℕ) : ℝ) = 2 by norm_num,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
      have hlt : ∀ u x y : ℤ_[2], ¬ IsUnit u → ‖(u : ℚ_[2]) * (x : ℚ_[2]) * (y : ℚ_[2])‖ < 1 := by
        intro u x y hu; rw [norm_mul, norm_mul]
        exact (mul_le_of_le_one_right (by positivity) y.2).trans_lt
          ((mul_le_of_le_one_right (norm_nonneg _) x.2).trans_lt (PadicInt.not_isUnit_iff.mp hu))
      have hlt1 : ‖q' x₀‖ < 1 := by
        rw [hq'_bin, binaryLattice_apply, pow_two, pow_two, ← mul_assoc, ← mul_assoc]
        exact (Padic.nonarchimedean _ _).trans_lt (max_lt
          ((Padic.nonarchimedean _ _).trans_lt (max_lt (hlt _ _ _ hnac.1) (hlt _ _ _ hnb)))
          (hlt _ _ _ hnac.2))
      linarith
    have hnd_bin : ¬ (binaryLattice (a : ℚ_[2]) b c).IsDiagonalizableLattice := by
      rwa [← hq'_bin, isDiagonalizableLattice_smul_iff q (zpow_ne_zero (-e) two_padic_ne_zero)]
    rcases hnot_all with ha | hc
    · exact hnd_bin (diag_of_two_dvd_cross_left (by exact_mod_cast hk) ha)
    · let sw := gl2OfMat (Matrix.of ![![0, 1], ![1, 0]]) (by simp [Matrix.det_fin_two])
      rw [← isDiagonalizableLattice_comp_gl_iff _ sw, comp_gl2_eq_binaryLattice sw
        (a := (c : ℚ_[2])) (b := (b : ℚ_[2])) (c := (a : ℚ_[2]))
        fun x y ↦ by simp [sw, gl2OfMat, glBasisVec, binaryLattice_apply]; ring] at hnd_bin
      exact hnd_bin (diag_of_two_dvd_cross_left (by exact_mod_cast hk) hc)
  let G : Matrix (Fin 2) (Fin 2) ℤ_[2] := Matrix.of ![![2 * a, b], ![b, 2 * c]]
  let B : LinearMap.BilinForm ℤ_[2] (Fin 2 → ℤ_[2]) := Matrix.toBilin' G
  have hB_eq : ∀ z w : Fin 2 → ℤ_[2],
      B z w = 2 * a * z 0 * w 0 + b * (z 0 * w 1 + z 1 * w 0) + 2 * c * z 1 * w 1 := fun z w ↦ by
    simp only [B, G, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hBsym : B.IsSymm := ⟨fun z w ↦ by rw [hB_eq, hB_eq]; ring⟩
  obtain ⟨u, v, huv, hcases⟩ := hBsym.exists_hyperbolic_or_exists_two_one_one_two
    (PadicInt.card_residueField 2)
    (fun z ↦ ⟨a * z 0 ^ 2 + b * z 0 * z 1 + c * z 1 ^ 2, by rw [hB_eq]; ring⟩)
    (x := Pi.single 0 1) (y := Pi.single 1 1) (by simpa [hB_eq] using hb_unit)
  let M : Matrix (Fin 2) (Fin 2) ℤ_[2] := Matrix.of fun i j ↦ if j = 0 then u i else v i
  have hMGM : Mᵀ * G * M = Matrix.of ![![B u u, 1], ![1, B v v]] := by
    ext i j; rw [show (Mᵀ * G * M) i j = B (M.col i) (M.col j) by
      simp only [B, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.col_apply, Fin.sum_univ_two]; ring]
    fin_cases i <;> fin_cases j <;>
      simp [show M.col 0 = u from rfl, show M.col 1 = v from rfl, huv, hBsym.eq]
  have hdet_unit : IsUnit M.det := by
    have h1 := congrArg Matrix.det hMGM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show (Matrix.of ![![B u u, 1], ![1, B v v]]).det = B u u * B v v - 1 by
        simp [Matrix.det_fin_two]] at h1
    refine isUnit_of_mul_isUnit_left (show IsUnit (M.det * (M.det * G.det)) by
      rw [show M.det * (M.det * G.det) = B u u * B v v - 1 by linear_combination h1]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; norm_num
      · rw [h1, h2, show (2 : ℤ_[2]) * 2 - 1 = (unitThree2 : ℤ_[2]) by
          rw [unitThree2_val]; norm_num]; exact unitThree2.isUnit)
  let g := gl2OfMat M hdet_unit
  have hg0 : glBasisVec g 0 = u := by ext k; simp [g, gl2OfMat, M, glBasisVec]
  have hg1 : glBasisVec g 1 = v := by ext k; simp [g, gl2OfMat, M, glBasisVec]
  have hBq : ∀ z, 2 * q z = (2 : ℚ_[2]) ^ e * ((B z z : ℤ_[2]) : ℚ_[2]) := fun z ↦ by
    rw [show ((B z z : ℤ_[2]) : ℚ_[2]) = 2 * q' z by
      rw [hB_eq, hq'_bin, binaryLattice_apply]
      simp [PadicInt.coe_add, PadicInt.coe_mul, coe_two_padicInt]; ring]
    change 2 * q z = (2 : ℚ_[2]) ^ e * (2 * ((2 : ℚ_[2]) ^ (-e) * q z))
    rw [← mul_assoc, mul_comm ((2 : ℚ_[2]) ^ e) 2, mul_assoc, ← mul_assoc ((2 : ℚ_[2]) ^ e),
      ← zpow_add₀ two_padic_ne_zero, add_neg_cancel, zpow_zero, one_mul]
  have hBlin : ∀ x y : ℤ_[2],
      B (x • u + y • v) (x • u + y • v) = x ^ 2 * B u u + 2 * x * y + y ^ 2 * B v v := fun x y ↦ by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hBsym.eq v u, huv]; ring
  refine ⟨e, g, hcases.elim (fun ⟨hu0, hv0⟩ ↦ Or.inr ⟨⟨u, fun h0 ↦ by
      rw [h0, map_zero, LinearMap.zero_apply] at huv; exact zero_ne_one huv,
      (mul_eq_zero.mp (by simpa [hu0] using hBq u)).resolve_left two_padic_ne_zero⟩, fun x y ↦ by
    rw [hg0, hg1]; have h := hBq (x • u + y • v); rw [hBlin, hu0, hv0] at h
    exact mul_left_cancel₀ two_padic_ne_zero (by rw [h]; simp [coe_two_padicInt]; ring)⟩)
    (fun ⟨hu2, hv2⟩ ↦ ?_)⟩
  have hform : ∀ x y : ℤ_[2], q (x • glBasisVec g 0 + y • glBasisVec g 1) =
      (2 : ℚ_[2]) ^ e * ((x : ℚ_[2]) ^ 2 + (x : ℚ_[2]) * (y : ℚ_[2]) + (y : ℚ_[2]) ^ 2) := by
    intro x y; rw [hg0, hg1]; have h := hBq (x • u + y • v); rw [hBlin, hu2, hv2] at h
    exact mul_left_cancel₀ two_padic_ne_zero (by rw [h]; simp [coe_two_padicInt]; ring)
  refine Or.inl ⟨fun z hz hqz ↦ ?_, hform⟩; let w := (glLinearEquiv g).symm z
  have hzeq : z = w 0 • glBasisVec g 0 + w 1 • glBasisVec g 1 := by
    simpa only [map_add, map_smul, glLinearEquiv_single] using
      ((glLinearEquiv g).apply_symm_apply z).symm.trans (congrArg (glLinearEquiv g)
        (show w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp))
  rw [hzeq, hform] at hqz
  obtain ⟨hc0, hc1⟩ := dyadic_anisotropic_x2_xy_y2 (w 0) (w 1)
    ((mul_eq_zero.mp hqz).resolve_left (zpow_ne_zero e two_padic_ne_zero))
  exact hz (by rw [hzeq, hc0, hc1, zero_smul, zero_smul, add_zero])
/-- Lemma `gk-inv-rk2` (c): nondiagonalizable normal form with scale `2^e` has `GK(L) = (e, e)`. -/
theorem grossKeating_dyadic_nondiag (hq : q.IsNondegenerateLattice) {e : ℤ} {g : GL (Fin 2) ℤ_[2]}
    (hform :
      (∀ x y : ℤ_[2], q (x • glBasisVec g 0 + y • glBasisVec g 1) =
        (2 : ℚ_[2]) ^ e * ((x : ℚ_[2]) ^ 2 + (x : ℚ_[2]) * (y : ℚ_[2]) + (y : ℚ_[2]) ^ 2)) ∨
      (∀ x y : ℤ_[2], q (x • glBasisVec g 0 + y • glBasisVec g 1) =
        (2 : ℚ_[2]) ^ e * ((x : ℚ_[2]) * (y : ℚ_[2])))) : q.grossKeating = ![e, e] := by
  let q' := q.comp (glLinearEquiv g).toLinearMap
  have hq'_bin : q' = binaryLattice ((2 : ℚ_[2]) ^ e) ((2 : ℚ_[2]) ^ e) ((2 : ℚ_[2]) ^ e) ∨
      q' = binaryLattice 0 ((2 : ℚ_[2]) ^ e) 0 := hform.imp
    (fun h ↦ comp_gl2_eq_binaryLattice g fun x y ↦ by rw [h]; ring)
    (fun h ↦ comp_gl2_eq_binaryLattice g fun x y ↦ by rw [h]; ring)
  have hmem : ![e, e] ∈ q.gkLatticeSet := (mem_gkLatticeSet_iff q _).mpr ⟨g, by
    have h2e_sq : ‖(2 : ℚ_[2]) ^ e‖ ^ 2 ≤ (2 : ℝ) ^ (-(e + e)) := le_of_eq (by
      rw [norm_two_zpow, ← zpow_natCast, ← zpow_mul]; congr 1; simp only [Nat.cast_ofNat]; ring)
    rcases hq'_bin with h | h <;> rw [mem_gkTupleSet_iff, show q.comp _ = q' from rfl, h]
    · exact isAdmissibleGKTuple_binaryLattice_of_norm le_rfl (by rw [norm_two_zpow]) h2e_sq
        (by rw [norm_two_zpow])
    · exact isAdmissibleGKTuple_binaryLattice_of_norm le_rfl (by rw [norm_zero]; positivity) h2e_sq
        (by rw [norm_zero]; positivity)⟩
  have hsum_ub : q.grossKeating 0 + q.grossKeating 1 ≤ 2 * e := by
    have hle := grossKeatingSum_le_valuation_det_two_mul
      ((isNondegenerateLattice_comp_gl_iff q g).mpr hq)
    have hdet_val : ((2 : ℚ_[2]) • q'.halfGramMatrix).det.valuation = 2 * e := by
      rw [Matrix.det_smul, Fintype.card_fin]
      rcases hq'_bin with h | h <;> rw [h, det_halfGramMatrix_binaryLattice]
      · rw [show (2 : ℚ_[2]) ^ 2 * ((2 : ℚ_[2]) ^ e * (2 : ℚ_[2]) ^ e -
            (4 : ℚ_[2])⁻¹ * ((2 : ℚ_[2]) ^ e) ^ 2) =
            ((unitThree2 : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ (2 * e) by
          rw [pow_two ((2 : ℚ_[2]) ^ e), ← zpow_add₀ two_padic_ne_zero,
            show e + e = 2 * e by ring, unitThree2_coe]; field_simp [two_padic_ne_zero]; ring,
          val_unit_mul_two_zpow]
      · rw [show (2 : ℚ_[2]) ^ 2 * (0 * 0 - (4 : ℚ_[2])⁻¹ * ((2 : ℚ_[2]) ^ e) ^ 2) =
            -((2 : ℚ_[2]) ^ (2 * e)) by
          rw [pow_two ((2 : ℚ_[2]) ^ e), ← zpow_add₀ two_padic_ne_zero, show e + e = 2 * e by ring]
          field_simp [two_padic_ne_zero]; ring, valuation_neg_padic, val_two_zpow]
    rw [grossKeatingSum_comp_gl, grossKeatingSum_def, Fin.sum_univ_two, hdet_val] at hle; exact hle
  have hmono := grossKeating_monotone hq (by decide : (0 : Fin 2) ≤ 1)
  have h0 : e ≤ q.grossKeating 0 := by
    rcases eq_or_lt_of_le (toLex_le_grossKeating hq hmem) with heq | ⟨i, hpre, hlt⟩
    · have := congrFun (toLex.injective heq) 0; simp at this; omega
    · fin_cases i
      · dsimp [Pi.toLex_apply] at hlt; omega
      · have := hpre 0 (by decide); dsimp [Pi.toLex_apply] at this; omega
  ext i; fin_cases i <;> simp <;> omega
/-- Lemma `gk-inv-rk2` (d): sorted orthogonal basis `u₁ 2^{a₁} x^2 + u₂ 2^{a₂} y^2` (`a₁ ≤ a₂`). -/
theorem exists_basis_dyadic_diag (hq : q.IsNondegenerateLattice) (hd : q.IsDiagonalizableLattice) :
    ∃ (g : GL (Fin 2) ℤ_[2]) (u₁ u₂ : ℤ_[2]ˣ) (a₁ a₂ : ℤ), a₁ ≤ a₂ ∧
      ∀ x y : ℤ_[2], q (x • glBasisVec g 0 + y • glBasisVec g 1) =
        ((u₁ : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a₁ * (x : ℚ_[2]) ^ 2 +
        ((u₂ : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a₂ * (y : ℚ_[2]) ^ 2 := by
  obtain ⟨g₀, hg₀⟩ := hd
  let swapGL := gl2OfMat (Matrix.of ![![0, 1], ![1, 0]]) (by simp [Matrix.det_fin_two])
  have hswap : glBasisVec (g₀ * swapGL) 0 = glBasisVec g₀ 1 ∧
      glBasisVec (g₀ * swapGL) 1 = glBasisVec g₀ 0 := ⟨by
    ext k; simp [glBasisVec, swapGL, gl2OfMat, Matrix.mul_apply, Fin.sum_univ_two], by
    ext k; simp [glBasisVec, swapGL, gl2OfMat, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have ⟨g, hortho, hle_val⟩ : ∃ g : GL (Fin 2) ℤ_[2],
      QuadraticMap.polar q (glBasisVec g 0) (glBasisVec g 1) = 0 ∧
      (q (glBasisVec g 0)).valuation ≤ (q (glBasisVec g 1)).valuation :=
    if hle : (q (glBasisVec g₀ 0)).valuation ≤ (q (glBasisVec g₀ 1)).valuation then
      ⟨g₀, hg₀ 0 1 (by decide), hle⟩
    else ⟨g₀ * swapGL, by rw [hswap.1, hswap.2]; exact hg₀ 1 0 (by decide),
      by rw [hswap.1, hswap.2]; omega⟩
  have hpol_g : ∀ x y : ℤ_[2], q (x • glBasisVec g 0 + y • glBasisVec g 1) =
      q (glBasisVec g 0) * (x : ℚ_[2]) ^ 2 + q (glBasisVec g 1) * (y : ℚ_[2]) ^ 2 := fun x y ↦ by
    have h1 := QuadraticMap.map_add q (x • glBasisVec g 0) (y • glBasisVec g 1)
    rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hortho, smul_zero, smul_zero,
      add_zero, QuadraticMap.map_smul, QuadraticMap.map_smul] at h1
    rw [h1]; change ((x * x : ℤ_[2]) : ℚ_[2]) * q (glBasisVec g 0) +
      ((y * y : ℤ_[2]) : ℚ_[2]) * q (glBasisVec g 1) = _; simp only [PadicInt.coe_mul]; ring
  have hdet_ne : q (glBasisVec g 0) * q (glBasisVec g 1) ≠ 0 := by
    have hnd := (isNondegenerateLattice_comp_gl_iff q g).mpr hq
    rw [comp_gl2_eq_binaryLattice g (a := q (glBasisVec g 0)) (b := 0) (c := q (glBasisVec g 1))
        (fun x y ↦ by rw [hpol_g]; ring), isNondegenerateLattice_binaryLattice_iff] at hnd
    simpa [zero_pow two_ne_zero] using hnd
  obtain ⟨u₁, hu₁⟩ := Padic.exists_eq_zpow_valuation_mul (left_ne_zero_of_mul hdet_ne)
  obtain ⟨u₂, hu₂⟩ := Padic.exists_eq_zpow_valuation_mul (right_ne_zero_of_mul hdet_ne)
  refine ⟨g, u₁, u₂, (q (glBasisVec g 0)).valuation, (q (glBasisVec g 1)).valuation, hle_val,
    fun x y ↦ by rw [hpol_g]; conv_lhs => rw [hu₁, hu₂]
                 rw [show ((2 : ℕ) : ℚ_[2]) = 2 by norm_num]; ring⟩
private lemma norm_sq_bound_of_term1 {u : ℤ_[2]ˣ} {a₁ a₂ m : ℤ} {x : ℤ_[2]}
    (hm : 2 * m - 1 ≤ a₂ - a₁)
    (h : ‖((u : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a₁ * (x : ℚ_[2]) ^ 2‖ ≤ (2 : ℝ) ^ (-a₂)) :
    ‖(x : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-m) :=
  norm_le_zpow_iff.mpr fun hne ↦ by
    have h1 := mul_ne_zero (coe_padicInt_unit_ne_zero u) (zpow_ne_zero a₁ two_padic_ne_zero)
    have hv := norm_le_zpow_iff.mp h (mul_ne_zero h1 (pow_ne_zero 2 hne))
    rw [Padic.valuation_mul h1 (pow_ne_zero 2 hne), val_unit_mul_two_zpow,
      Padic.valuation_pow] at hv; omega
/-- Lemma `gk-inv-rk2` (d): Gross--Keating invariant of a diagonalizable rank-2 `ℤ_[2]`-lattice. -/
theorem grossKeating_dyadic_diag {g : GL (Fin 2) ℤ_[2]} {u₁ u₂ : ℤ_[2]ˣ} {a₁ a₂ : ℤ} (ha : a₁ ≤ a₂)
    (hform : ∀ x y : ℤ_[2], q (x • glBasisVec g 0 + y • glBasisVec g 1) =
      ((u₁ : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a₁ * (x : ℚ_[2]) ^ 2 +
      ((u₂ : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a₂ * (y : ℚ_[2]) ^ 2) :
    q.grossKeating = if a₁ % 2 ≠ a₂ % 2 then ![a₁, a₂]
      else @ite _ ((4 : ℤ_[2]) ∣ (u₁ : ℤ_[2]) + u₂) (Classical.propDecidable _)
        ![a₁, a₂ + 2] ![a₁, a₂ + 1] := by
  have h1lt2 : (1 : ℝ) < 2 := by norm_num
  let c1 : ℚ_[2] := ((u₁ : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a₁
  let c2 : ℚ_[2] := ((u₂ : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a₂
  let q₀ := q.comp (glLinearEquiv g).toLinearMap
  have hq₀_eq : q₀ = binaryLattice c1 0 c2 :=
    comp_gl2_eq_binaryLattice g fun x y ↦ by rw [hform]; ring
  rw [← grossKeating_comp_gl q g]; change q₀.grossKeating = _
  have hc1_ne : c1 ≠ 0 :=
    mul_ne_zero (coe_padicInt_unit_ne_zero u₁) (zpow_ne_zero a₁ two_padic_ne_zero)
  have hc2_ne : c2 ≠ 0 :=
    mul_ne_zero (coe_padicInt_unit_ne_zero u₂) (zpow_ne_zero a₂ two_padic_ne_zero)
  have hq₀_nd : q₀.IsNondegenerateLattice := by
    rw [hq₀_eq, isNondegenerateLattice_binaryLattice_iff]
    simpa [zero_pow two_ne_zero] using mul_ne_zero hc1_ne hc2_ne
  have hc_norm : ∀ (u : ℤ_[2]ˣ) (a : ℤ),
      ‖((u : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a‖ = (2 : ℝ) ^ (-a) := fun u a ↦ by
    rw [norm_mul, norm_coe_padicInt_unit u, one_mul, norm_two_zpow]
  have hterm_le : ∀ (u : ℤ_[2]ˣ) (a : ℤ) (z : ℤ_[2]),
      ‖((u : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a * (z : ℚ_[2]) ^ 2‖ ≤ (2 : ℝ) ^ (-a) := fun u a z ↦ by
    rw [norm_mul, hc_norm, norm_pow]
    exact mul_le_of_le_one_right (zpow_nonneg (by positivity) _) (pow_le_one₀ (norm_nonneg _) z.2)
  have hμ0 : q₀.grossKeating 0 = a₁ := by
    have hleast := isLeast_valuation_grossKeating_zero hq₀_nd (by omega : 0 < 2)
    have h0 := hleast.2 ⟨Pi.single 0 1, by rw [hq₀_eq]; simpa [binaryLattice_apply] using hc1_ne,
      rfl⟩
    have hv0 : (q₀ (Pi.single 0 1)).valuation = a₁ := by
      rw [hq₀_eq]; simpa [binaryLattice_apply, c1] using val_unit_mul_two_zpow u₁ a₁
    obtain ⟨z, hzne, hzval⟩ := hleast.1
    have hge : a₁ ≤ (q₀ z).valuation := norm_le_zpow_iff.mp (by
      rw [hq₀_eq, binaryLattice_apply, zero_mul, zero_mul, add_zero,
        show ((2 : ℕ) : ℝ) = 2 by norm_num]
      exact (Padic.nonarchimedean _ _).trans (max_le (hterm_le u₁ a₁ (z 0))
        ((hterm_le u₂ a₂ (z 1)).trans (by rw [zpow_le_zpow_iff_right₀ h1lt2]; omega)))) hzne
    change q₀.grossKeating 0 ≤ _ at h0; change (q₀ z).valuation = q₀.grossKeating 0 at hzval; omega
  have hμ1_ge : a₂ ≤ q₀.grossKeating 1 :=
    le_grossKeating_fin2_one hq₀_nd hμ0 ((mem_gkLatticeSet_iff q₀ _).mpr ⟨1, by
      rw [mem_gkTupleSet_iff, comp_gl_one, hq₀_eq]
      exact isAdmissibleGKTuple_binaryLattice_of_norm ha (by rw [hc_norm])
        (by rw [norm_zero, zero_pow two_ne_zero]; positivity) (by rw [hc_norm])⟩)
  have hμ1_le2 : q₀.grossKeating 1 ≤ a₂ + 2 := by
    have hle := grossKeatingSum_le_valuation_det_two_mul hq₀_nd
    have hdet2 : ((2 : ℚ_[2]) • q₀.halfGramMatrix).det.valuation = a₁ + a₂ + 2 := by
      rw [Matrix.det_smul, Fintype.card_fin, hq₀_eq, det_halfGramMatrix_binaryLattice,
        show (2 : ℚ_[2]) ^ 2 * (c1 * c2 - (4 : ℚ_[2])⁻¹ * 0 ^ 2) =
          (((u₁ * u₂ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ (a₁ + a₂ + 2) by
          simp only [c1, c2, Units.val_mul, PadicInt.coe_mul, zpow_add₀ two_padic_ne_zero,
            zpow_ofNat]; ring, val_unit_mul_two_zpow]
    rw [grossKeatingSum_def, Fin.sum_univ_two, hμ0, hdet2] at hle; omega
  obtain ⟨h, hh_opt⟩ := exists_isOptimalGKBasis hq₀_nd
  let b11 : ℚ_[2] := (q₀.comp (glLinearEquiv h).toLinearMap).upperCoeff 1 1
  have hb11_eq : b11 = c1 * (h.1 0 1 : ℚ_[2]) ^ 2 + c2 * (h.1 1 1 : ℚ_[2]) ^ 2 := by
    dsimp only [b11]; rw [upperCoeff_self, QuadraticMap.comp_apply, LinearEquiv.coe_coe,
      glLinearEquiv_single, hq₀_eq, binaryLattice_apply]; simp [glBasisVec]
  have hb11_norm : ‖b11‖ ≤ (2 : ℝ) ^ (-q₀.grossKeating 1) := norm_le_zpow_iff.mpr fun hne ↦ by
    have h1 := ((isAdmissibleGKTuple_iff _ _).mp hh_opt).2 1 1 le_rfl hne
    change _ ≤ 2 * b11.valuation at h1; omega
  have hb_term1_le : ‖c1 * (h.1 0 1 : ℚ_[2]) ^ 2‖ ≤ (2 : ℝ) ^ (-a₂) := by
    rw [show c1 * (h.1 0 1 : ℚ_[2]) ^ 2 = b11 + -(c2 * (h.1 1 1 : ℚ_[2]) ^ 2) by rw [hb11_eq]; ring]
    exact (Padic.nonarchimedean _ _).trans (max_le
      (hb11_norm.trans (by rw [zpow_le_zpow_iff_right₀ h1lt2]; omega))
      (by rw [norm_neg]; exact hterm_le u₂ a₂ (h.1 1 1)))
  have hpow2 : ∀ lam : ℕ, a₂ = a₁ + 2 * lam →
      (2 : ℚ_[2]) ^ a₁ * (((2 : ℤ_[2]) : ℚ_[2]) ^ lam) ^ 2 = (2 : ℚ_[2]) ^ a₂ := fun lam hlam ↦ by
    rw [coe_two_padicInt, ← pow_mul, ← zpow_natCast, ← zpow_add₀ two_padic_ne_zero, hlam]
    congr 1; push_cast; ring
  have hcol1_not_both : ∀ (h2b : (2 : ℤ_[2]) ∣ h.1 0 1) (h2d : (2 : ℤ_[2]) ∣ h.1 1 1), False :=
    fun h2b h2d ↦ PadicInt.not_isUnit_iff_dvd.mpr (by
      change (2 : ℤ_[2]) ∣ h.1.det; rw [Matrix.det_fin_two]
      exact dvd_sub (dvd_mul_of_dvd_right h2d _) (dvd_mul_of_dvd_left h2b _)) h.det.isUnit
  have hshift_ge : ∀ (lam : ℕ) (k : ℤ), a₂ = a₁ + 2 * lam → (k = 1 ∨ k = 2) →
      ‖(((u₁ : ℤ_[2]) + u₂ : ℤ_[2]) : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-k) → a₂ + k ≤ q₀.grossKeating 1 := by
    intro lam k hlam hk hnorm_sum
    let gM :=
      gl2OfMat (Matrix.of ![![1, (2 : ℤ_[2]) ^ lam], ![0, 1]]) (by simp [Matrix.det_fin_two])
    refine le_grossKeating_fin2_one hq₀_nd hμ0 ((mem_gkLatticeSet_iff q₀ _).mpr ⟨gM, ?_⟩)
    rw [mem_gkTupleSet_iff, comp_gl2_eq_binaryLattice gM
      (a := c1) (b := ((u₁ : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ (a₁ + lam + 1))
      (c := (((u₁ : ℤ_[2]) + u₂ : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a₂) (fun x y ↦ by
        rw [hq₀_eq, binaryLattice_apply]
        simp [gM, gl2OfMat, glBasisVec, c1, c2, coe_two_padicInt, zpow_add₀ two_padic_ne_zero]
        have hp2 := hpow2 lam hlam; rw [coe_two_padicInt] at hp2
        linear_combination ((u₁ : ℤ_[2]) : ℚ_[2]) * (y : ℚ_[2]) ^ 2 * hp2)]
    refine isAdmissibleGKTuple_binaryLattice_of_norm (by omega) (by rw [hc_norm]) (by
      rw [hc_norm, ← zpow_natCast, ← zpow_mul, zpow_le_zpow_iff_right₀ h1lt2]
      simp only [Nat.cast_ofNat]; omega) (by
      rw [norm_mul, norm_two_zpow]
      exact (mul_le_mul_of_nonneg_right hnorm_sum (by positivity)).trans_eq
        (by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring))
  split_ifs with hpar h4
  · obtain ⟨lam, hlam⟩ : ∃ lam : ℕ, a₂ = a₁ + 2 * lam + 1 := ⟨((a₂ - a₁) / 2).toNat, by omega⟩
    have hb_norm : ‖(h.1 0 1 : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(lam + 1 : ℤ)) :=
      norm_sq_bound_of_term1 (by omega) hb_term1_le
    have hd_unit : IsUnit (h.1 1 1) := by_contra fun hnd ↦ hcol1_not_both
      (PadicInt.not_isUnit_iff_dvd.mp (PadicInt.not_isUnit_iff.mpr <| hb_norm.trans_lt
        (by rw [← zpow_zero (2 : ℝ), zpow_lt_zpow_iff_right₀ h1lt2]; omega)))
      (PadicInt.not_isUnit_iff_dvd.mp hnd)
    have h2norm : ‖c2 * (h.1 1 1 : ℚ_[2]) ^ 2‖ = (2 : ℝ) ^ (-a₂) := by
      rw [norm_mul, hc_norm, norm_pow,
        show ‖(h.1 1 1 : ℚ_[2])‖ = 1 from PadicInt.isUnit_iff.mp hd_unit, one_pow, mul_one]
    have hlt_term : ‖c1 * (h.1 0 1 : ℚ_[2]) ^ 2‖ < ‖c2 * (h.1 1 1 : ℚ_[2]) ^ 2‖ := by
      rw [h2norm, norm_mul, hc_norm, norm_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb_norm 2)
        (by positivity)).trans_lt (by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            zpow_lt_zpow_iff_right₀ h1lt2]; simp only [Nat.cast_ofNat]; omega)
    rw [hb11_eq, Padic.add_eq_max_of_ne (ne_of_lt hlt_term), max_eq_right hlt_term.le, h2norm,
      zpow_le_zpow_iff_right₀ h1lt2] at hb11_norm
    ext i; fin_cases i <;> simp [hμ0]; omega
  · obtain ⟨lam, hlam⟩ : ∃ lam : ℕ, a₂ = a₁ + 2 * lam := ⟨((a₂ - a₁) / 2).toNat, by omega⟩
    have hge2 := hshift_ge lam 2 hlam (Or.inr rfl)
      (norm_le_of_two_pow_dvd (x := (u₁ : ℤ_[2]) + u₂) (k := 2)
        (by rw [show (2 : ℤ_[2]) ^ 2 = 4 by norm_num]; exact h4))
    ext i; fin_cases i <;> simp [hμ0]; omega
  · obtain ⟨lam, hlam⟩ : ∃ lam : ℕ, a₂ = a₁ + 2 * lam := ⟨((a₂ - a₁) / 2).toNat, by omega⟩
    have hge1 := hshift_ge lam 1 hlam (Or.inl rfl)
      (norm_le_of_two_pow_dvd (x := (u₁ : ℤ_[2]) + u₂) (k := 1) (by
        rw [pow_one, two_dvd_iff_toZMod,
          ← PadicInt.cast_toZModPow_eq_toZMod (p := 2) (n := 2) (by decide), map_add]
        rcases toZModPow_two_unit_cases u₁ with h1 | h1 <;>
          rcases toZModPow_two_unit_cases u₂ with h2 | h2 <;> rw [h1, h2] <;> decide))
    have hle1 : q₀.grossKeating 1 ≤ a₂ + 1 := by
      by_contra hgt
      obtain ⟨b₀, hb₀⟩ : (2 : ℤ_[2]) ^ lam ∣ h.1 0 1 := PadicInt.dvd_of_norm_le (by
        rw [norm_pow, norm_two_padicInt, inv_pow, ← zpow_natCast, ← zpow_neg]
        exact norm_sq_bound_of_term1 (by omega) hb_term1_le)
      have h4_combo : (4 : ℤ_[2]) ∣ (u₁ : ℤ_[2]) * b₀ ^ 2 + (u₂ : ℤ_[2]) * h.1 1 1 ^ 2 := by
        apply PadicInt.dvd_of_norm_le
        rw [show (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 by norm_num, norm_pow, norm_two_padicInt,
          show ((2 : ℝ)⁻¹) ^ 2 = (2 : ℝ) ^ (-(2 : ℤ)) by norm_num]
        have hle2' : ‖b11‖ ≤ (2 : ℝ) ^ (-a₂) * (2 : ℝ) ^ (-(2 : ℤ)) := hb11_norm.trans (by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_le_zpow_iff_right₀ h1lt2]; omega)
        rw [show b11 = (2 : ℚ_[2]) ^ a₂ * (((u₁ : ℤ_[2]) * b₀ ^ 2 +
            (u₂ : ℤ_[2]) * h.1 1 1 ^ 2 : ℤ_[2]) : ℚ_[2]) by
          rw [hb11_eq, hb₀]; simp only [c1, c2, PadicInt.coe_add, PadicInt.coe_mul,
            PadicInt.coe_pow]
          linear_combination ((u₁ : ℤ_[2]) : ℚ_[2]) * (b₀ : ℚ_[2]) ^ 2 * hpow2 lam hlam,
          norm_mul, norm_two_zpow] at hle2'
        exact le_of_mul_le_mul_left hle2' (zpow_pos (by positivity) _)
      have h2_combo := dvd_trans (⟨2, by norm_num⟩ : (2 : ℤ_[2]) ∣ 4) h4_combo
      have hnb_sq : ∀ x : ℤ_[2], ¬ IsUnit x → (2 : ℤ_[2]) ∣ x ^ 2 := fun _ hx ↦
        dvd_pow (PadicInt.not_isUnit_iff_dvd.mp hx) two_ne_zero
      have hb₀_unit : IsUnit b₀ := by_contra fun hnb0 ↦ by
        have h2d2 := u₂.isUnit.dvd_mul_left.mp (show (2 : ℤ_[2]) ∣ (u₂ : ℤ_[2]) * h.1 1 1 ^ 2 by
          simpa [add_sub_cancel_left] using
            dvd_sub h2_combo (dvd_mul_of_dvd_right (hnb_sq _ hnb0) (u₁ : ℤ_[2])))
        rw [two_dvd_iff_toZMod, map_pow, sq_eq_zero_iff, ← two_dvd_iff_toZMod] at h2d2
        exact hcol1_not_both
          (hb₀ ▸ dvd_mul_of_dvd_right (PadicInt.not_isUnit_iff_dvd.mp hnb0) _) h2d2
      have hd_unit : IsUnit (h.1 1 1) := by_contra fun hnd ↦
        PadicInt.not_isUnit_iff_dvd.mpr (show (2 : ℤ_[2]) ∣ (u₁ : ℤ_[2]) * b₀ ^ 2 by
          simpa [add_sub_cancel_right] using
            dvd_sub h2_combo (dvd_mul_of_dvd_right (hnb_sq _ hnd) (u₂ : ℤ_[2])))
          (u₁.isUnit.mul (hb₀_unit.pow 2))
      have h4z := (four_dvd_iff_toZModPow_two _).mp h4_combo
      rw [map_add, map_mul, map_mul, show b₀ ^ 2 = (hb₀_unit.unit : ℤ_[2]) ^ 2 from rfl,
        toZModPow_two_unit_sq hb₀_unit.unit, show h.1 1 1 ^ 2 = (hd_unit.unit : ℤ_[2]) ^ 2 from rfl,
        toZModPow_two_unit_sq hd_unit.unit, mul_one, mul_one, ← map_add] at h4z
      exact h4 ((four_dvd_iff_toZModPow_two _).mpr h4z)
    ext i; fin_cases i <;> simp [hμ0]; omega
end DyadicRankTwo

/-! ### Section 6: Discriminant ramification, Lemma `gk-dep-V` (b), Remark `Q_L`, and witnesses -/

/-- A `p`-adic discriminant `d ∈ ℚ_[p]` is *ramified* (`ℚ_p(√d) / ℚ_p` ramified) if `d ≠ 0` and
`d` does not lie in the square class of any unramified unit `1 + 4 c ∈ ℤ_[p]ˣ`. -/
def IsRamifiedPadicDiscriminant (d : ℚ_[p]) : Prop :=
  d ≠ 0 ∧ ¬ ∃ (x : ℚ_[p]) (c : ℤ_[p]),
    x ≠ 0 ∧ IsUnit (1 + 4 * c) ∧ d = x ^ 2 * ((1 + 4 * c : ℤ_[p]) : ℚ_[p])
theorem isRamifiedPadicDiscriminant_def (d : ℚ_[p]) : IsRamifiedPadicDiscriminant d ↔
    d ≠ 0 ∧ ¬ ∃ (x : ℚ_[p]) (c : ℤ_[p]),
      x ≠ 0 ∧ IsUnit (1 + 4 * c) ∧ d = x ^ 2 * ((1 + 4 * c : ℤ_[p]) : ℚ_[p]) := Iff.rfl
theorem isRamifiedPadicDiscriminant_mul_sq {d s : ℚ_[p]} (hs : s ≠ 0) :
    IsRamifiedPadicDiscriminant (s ^ 2 * d) ↔ IsRamifiedPadicDiscriminant d := by
  rw [IsRamifiedPadicDiscriminant, IsRamifiedPadicDiscriminant,
    mul_ne_zero_iff_left (pow_ne_zero 2 hs)]
  refine and_congr_right fun _ ↦ not_congr ⟨fun ⟨x, c, hx, hu, heq⟩ ↦
      ⟨s⁻¹ * x, c, mul_ne_zero (inv_ne_zero hs) hx, hu, by
        rw [mul_pow, inv_pow, mul_assoc, ← heq, inv_mul_cancel_left₀ (pow_ne_zero 2 hs)]⟩,
    fun ⟨x, c, hx, hu, heq⟩ ↦ ⟨s * x, c, mul_ne_zero hs hx, hu, by rw [heq, mul_pow, mul_assoc]⟩⟩
theorem isRamifiedPadicDiscriminant_iff_of_odd (hp : p ≠ 2) {d : ℚ_[p]} (hd : d ≠ 0) :
    IsRamifiedPadicDiscriminant d ↔ d.valuation % 2 ≠ 0 := by
  simp only [IsRamifiedPadicDiscriminant, hd, ne_eq, not_false_eq_true, true_and]
  refine ⟨fun h heven ↦ h ?_, fun hodd ⟨x, c, hx, hu, heq⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := Padic.exists_eq_zpow_valuation_mul hd
    have h4u : IsUnit (4 : ℤ_[p]) :=
      (show (4 : ℤ_[p]) = 2 ^ 2 by norm_num) ▸ (PadicInt.isUnit_two hp).pow 2
    let c : ℤ_[p] := ((h4u.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((u : ℤ_[p]) - 1)
    have h14c : 1 + 4 * c = (u : ℤ_[p]) := by
      simp only [c, ← mul_assoc, IsUnit.mul_val_inv, one_mul, add_sub_cancel]
    exact ⟨(p : ℚ_[p]) ^ (d.valuation / 2), c, zpow_ne_zero _ padic_ne_zero, h14c ▸ u.isUnit, by
      rwa [h14c, ← zpow_natCast, ← zpow_mul, show d.valuation / 2 * (2 : ℕ) = d.valuation by omega]⟩
  · rw [heq, show ((1 + 4 * c : ℤ_[p]) : ℚ_[p]) = ((hu.unit : ℤ_[p]) : ℚ_[p]) from rfl,
      Padic.valuation_mul (pow_ne_zero 2 hx) (coe_padicInt_unit_ne_zero hu.unit),
      Padic.valuation_pow, valuation_coe_padicInt_unit hu.unit, add_zero, Nat.cast_ofNat] at hodd
    omega
theorem isRamifiedPadicDiscriminant_iff_dyadic {d : ℚ_[2]} (hd : d ≠ 0) {v : ℤ} {u : ℤ_[2]ˣ}
    (hdu : d = (2 : ℚ_[2]) ^ v * ((u : ℤ_[2]) : ℚ_[2])) :
    IsRamifiedPadicDiscriminant d ↔ v % 2 ≠ 0 ∨ ¬ (4 : ℤ_[2]) ∣ (u : ℤ_[2]) - 1 := by
  have hval_d : d.valuation = v := by rw [hdu, mul_comm, val_unit_mul_two_zpow]
  simp only [IsRamifiedPadicDiscriminant, hd, ne_eq, not_false_eq_true, true_and]
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun h ⟨x, c, hx, hu, heq⟩ ↦ ?_⟩
  · push Not at hnot; rcases hnot with ⟨heven, ⟨c, hc⟩⟩
    have h14c : 1 + 4 * c = (u : ℤ_[2]) := by linear_combination -hc
    exact h ⟨(2 : ℚ_[2]) ^ (v / 2), c, zpow_ne_zero _ two_padic_ne_zero, h14c ▸ u.isUnit, by
      rwa [h14c, ← zpow_natCast, ← zpow_mul, show v / 2 * (2 : ℕ) = v by omega]⟩
  · obtain ⟨s, hs⟩ := Padic.exists_eq_zpow_valuation_mul hx
    have hveq : v = 2 * x.valuation := by
      rw [← hval_d, heq, show ((1 + 4 * c : ℤ_[2]) : ℚ_[2]) = ((hu.unit : ℤ_[2]) : ℚ_[2]) from rfl,
        Padic.valuation_mul (pow_ne_zero 2 hx) (coe_padicInt_unit_ne_zero hu.unit),
        Padic.valuation_pow, valuation_coe_padicInt_unit hu.unit, add_zero, Nat.cast_ofNat]
    rcases h with hodd | hndvd
    · omega
    · have hu_eq : (u : ℤ_[2]) = (s : ℤ_[2]) ^ 2 * (1 + 4 * c) := PadicInt.ext <|
        mul_left_cancel₀ (zpow_ne_zero v two_padic_ne_zero) (by
          rw [← hdu, heq, hs, mul_pow, ← zpow_natCast, ← zpow_mul,
            show x.valuation * (2 : ℕ) = v by omega, show ((2 : ℕ) : ℚ_[2]) = 2 by norm_num,
            mul_assoc]; simp only [PadicInt.coe_mul, PadicInt.coe_pow])
      have hs2 : (4 : ℤ_[2]) ∣ (s : ℤ_[2]) ^ 2 - 1 := by
        rw [four_dvd_iff_toZModPow_two, map_sub, toZModPow_two_unit_sq s, map_one, sub_self]
      exact hndvd ((show (u : ℤ_[2]) - 1 = ((s : ℤ_[2]) ^ 2 - 1) + 4 * ((s : ℤ_[2]) ^ 2 * c) by
        rw [hu_eq]; ring) ▸ dvd_add hs2 (dvd_mul_right 4 _))
/-- The dyadic ramification defect `δ_{L,2}`: `1` if `ℚ_{L,2}` is ramified and `2` otherwise. -/
def dyadicRamificationDelta (q : QuadraticMap ℤ_[2] (Fin 2 → ℤ_[2]) ℚ_[2]) : ℤ :=
  @ite _ (IsRamifiedPadicDiscriminant (-q.halfGramMatrix.det)) (Classical.propDecidable _) 1 2
theorem dyadicRamificationDelta_def (q : QuadraticMap ℤ_[2] (Fin 2 → ℤ_[2]) ℚ_[2]) :
    q.dyadicRamificationDelta = @ite _ (IsRamifiedPadicDiscriminant (-q.halfGramMatrix.det))
      (Classical.propDecidable _) 1 2 := rfl
theorem dyadicRamificationDelta_comp_gl (q : QuadraticMap ℤ_[2] (Fin 2 → ℤ_[2]) ℚ_[2])
    (g : GL (Fin 2) ℤ_[2]) :
    (q.comp (glLinearEquiv g).toLinearMap).dyadicRamificationDelta = q.dyadicRamificationDelta := by
  rw [dyadicRamificationDelta_def, dyadicRamificationDelta_def, det_halfGramMatrix_comp_gl,
    ← mul_neg, isRamifiedPadicDiscriminant_mul_sq (coe_padicInt_unit_ne_zero g.det)]
/-- Lemma `gk-dep-V` (b): for `p = 2` and rank `2`, `|GK(L)| = 2 * ⌊v_2(det L) / 2⌋ + δ_{L,2}`. -/
theorem grossKeatingSum_dyadic_rank_two {q : QuadraticMap ℤ_[2] (Fin 2 → ℤ_[2]) ℚ_[2]}
    (hq : q.IsNondegenerateLattice) :
    q.grossKeatingSum = 2 * (q.halfGramMatrix.det.valuation / 2) + q.dyadicRamificationDelta := by
  classical by_cases hd : q.IsDiagonalizableLattice
  · obtain ⟨g, u₁, u₂, a₁, a₂, ha, hform⟩ := exists_basis_dyadic_diag hq hd
    rw [← grossKeatingSum_comp_gl q g, ← valuation_det_halfGramMatrix_comp_gl q g,
      ← dyadicRamificationDelta_comp_gl q g]
    have hdet : (q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix.det =
        (2 : ℚ_[2]) ^ (a₁ + a₂) * (((u₁ * u₂ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := by
      rw [comp_gl2_eq_binaryLattice g
          (a := ((u₁ : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a₁) (b := 0)
          (c := ((u₂ : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ a₂) (fun x y ↦ by rw [hform]; ring),
        det_halfGramMatrix_binaryLattice]
      simp only [zero_pow two_ne_zero, mul_zero, sub_zero, Units.val_mul, PadicInt.coe_mul,
        zpow_add₀ two_padic_ne_zero]; ring
    have hram := isRamifiedPadicDiscriminant_iff_dyadic
      (neg_ne_zero.mpr ((isNondegenerateLattice_comp_gl_iff q g).mpr hq)) (v := a₁ + a₂)
      (u := -(u₁ * u₂)) (by rw [hdet]; simp only [Units.val_neg, PadicInt.coe_neg]; ring)
    have h4_iff : (4 : ℤ_[2]) ∣ (-(u₁ * u₂ : ℤ_[2]ˣ) : ℤ_[2]) - 1 ↔
        (4 : ℤ_[2]) ∣ (u₁ : ℤ_[2]) + u₂ := by
      rw [four_dvd_iff_toZModPow_two, four_dvd_iff_toZModPow_two]
      simp only [Units.val_mul, map_sub, map_neg, map_mul, map_add, map_one]
      rcases toZModPow_two_unit_cases u₁ with h1 | h1 <;>
        rcases toZModPow_two_unit_cases u₂ with h2 | h2 <;> rw [h1, h2] <;> decide
    rw [grossKeatingSum_def, grossKeating_comp_gl, grossKeating_dyadic_diag ha hform,
      show (q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix.det.valuation = a₁ + a₂ by
        rw [hdet, mul_comm, val_unit_mul_two_zpow], dyadicRamificationDelta_def]
    split_ifs with hpar hr h4 hr' hr''
    all_goals try (simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; omega)
    · exact absurd (hram.mpr (Or.inl (by omega))) hr
    · exact absurd ((hram.mp hr').elim (fun h ↦ by omega) fun h ↦ absurd (h4_iff.mpr h4) h)
        not_false
    · exact absurd (hram.mpr (Or.inr (fun h ↦ h4 (h4_iff.mp h)))) hr''
  · obtain ⟨e, g, hnd_case⟩ := exists_basis_dyadic_nondiag hq hd
    rw [← grossKeatingSum_comp_gl q g, ← valuation_det_halfGramMatrix_comp_gl q g,
      ← dyadicRamificationDelta_comp_gl q g]
    have hdet_ne : (q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix.det ≠ 0 :=
      (isNondegenerateLattice_comp_gl_iff q g).mpr hq
    have ⟨hval_det, hnram⟩ :
        (q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix.det.valuation = 2 * e - 2 ∧
        ¬ IsRamifiedPadicDiscriminant
            (-(q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix.det) := by
      rcases hnd_case with ⟨_, hform⟩ | ⟨_, hform⟩
      · have hdet : (q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix.det =
            (2 : ℚ_[2]) ^ (2 * e - 2) * ((unitThree2 : ℤ_[2]) : ℚ_[2]) := by
          rw [comp_gl2_eq_binaryLattice g (a := (2 : ℚ_[2]) ^ e) (b := (2 : ℚ_[2]) ^ e)
              (c := (2 : ℚ_[2]) ^ e) (fun x y ↦ by rw [hform]; ring),
            det_halfGramMatrix_binaryLattice, unitThree2_coe, show 2 * e - 2 = e + e + (-2) by ring,
            zpow_add₀ two_padic_ne_zero, zpow_add₀ two_padic_ne_zero]
          field_simp [two_padic_ne_zero]; ring
        refine ⟨by rw [hdet, mul_comm, val_unit_mul_two_zpow], ?_⟩
        rw [isRamifiedPadicDiscriminant_iff_dyadic (neg_ne_zero.mpr hdet_ne) (v := 2 * e - 2)
          (u := -unitThree2) (by rw [hdet]; simp only [Units.val_neg, PadicInt.coe_neg]; ring)]
        push Not; exact ⟨by omega, ⟨-1, by simp [unitThree2_val]; ring⟩⟩
      · have hdet : (q.comp (glLinearEquiv g).toLinearMap).halfGramMatrix.det =
            -((2 : ℚ_[2]) ^ (2 * e - 2)) := by
          rw [comp_gl2_eq_binaryLattice g (a := 0) (b := (2 : ℚ_[2]) ^ e) (c := 0)
              (fun x y ↦ by rw [hform]; ring), det_halfGramMatrix_binaryLattice,
            show 2 * e - 2 = e + e + (-2) by ring, zpow_add₀ two_padic_ne_zero,
            zpow_add₀ two_padic_ne_zero]; field_simp [two_padic_ne_zero]; ring
        refine ⟨by rw [hdet, valuation_neg_padic, val_two_zpow], ?_⟩
        rw [isRamifiedPadicDiscriminant_iff_dyadic (neg_ne_zero.mpr hdet_ne) (v := 2 * e - 2)
          (u := 1) (by rw [hdet]; simp)]; push Not; exact ⟨by omega, by simp⟩
    rw [grossKeatingSum_def, grossKeating_comp_gl,
      grossKeating_dyadic_nondiag hq (hnd_case.imp And.right And.right), hval_det,
      dyadicRamificationDelta_def]
    simp only [hnram, ↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; omega
/-- Remark `Q_L`: for a nondegenerate rank-2 `ℤ_[p]`-lattice at ANY prime `p` (including `p = 2`),
`ℚ_p(√(disc L))` is ramified if and only if `GK(L)_0 ≢ GK(L)_1 (mod 2)`. -/
theorem isRamifiedPadicDiscriminant_iff {q : QuadraticMap ℤ_[p] (Fin 2 → ℤ_[p]) ℚ_[p]}
    (hq : q.IsNondegenerateLattice) :
    IsRamifiedPadicDiscriminant (-q.halfGramMatrix.det) ↔
      q.grossKeating 0 % 2 ≠ q.grossKeating 1 % 2 := by
  by_cases hp : p = 2
  · subst hp; have hsum := grossKeatingSum_dyadic_rank_two hq
    simp only [grossKeatingSum, Fin.sum_univ_two, dyadicRamificationDelta_def] at hsum
    by_cases hr : IsRamifiedPadicDiscriminant (-q.halfGramMatrix.det) <;>
      simp only [hr, ↓reduceIte] at hsum <;> simp only [hr, true_iff, false_iff, not_not] <;> omega
  · rw [isRamifiedPadicDiscriminant_iff_of_odd hp (neg_ne_zero.mpr hq), valuation_neg_padic,
      ← grossKeatingSum_eq_valuation_det_of_odd hp hq, grossKeatingSum_def, Fin.sum_univ_two]; omega

/-! ### Section 7: Concrete non-vacuity witnesses at `p = 3` and `p = 2` -/

/-- Non-vacuity witness at `p = 3`: `q(x, y) = x^2 + 3 y^2` has `GK = (0, 1)` and ramified disc. -/
theorem grossKeating_witness_padic_three :
    let q : QuadraticMap ℤ_[3] (Fin 2 → ℤ_[3]) ℚ_[3] := binaryLattice 1 0 3
    q.IsNondegenerateLattice ∧ q.grossKeating = ![0, 1] ∧
      IsRamifiedPadicDiscriminant (-q.halfGramMatrix.det) := by
  intro q
  have hnd : q.IsNondegenerateLattice := by rw [isNondegenerateLattice_binaryLattice_iff]; norm_num
  have hgk : q.grossKeating = ![0, 1] := by
    rw [grossKeating_of_odd_prime (p := 3) (by decide) hnd 1
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [q, polar_binaryLattice] at hij ⊢)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [q, binaryLattice_apply] at hij ⊢)]
    ext i; fin_cases i <;> simp [q, binaryLattice_apply]
  exact ⟨hnd, hgk, (isRamifiedPadicDiscriminant_iff hnd).mpr (by rw [hgk]; decide)⟩
/-- Non-vacuity witnesses at `p = 2`: `x y` has `GK = (0, 0)`, `x^2 + y^2` has `GK = (0, 1)`,
and `x^2 + 3 y^2` has `GK = (0, 2)`. -/
theorem grossKeating_witness_padic_two :
    (binaryLattice (p := 2) 0 1 0).grossKeating = ![0, 0] ∧
    (binaryLattice (p := 2) 1 0 1).grossKeating = ![0, 1] ∧
    (binaryLattice (p := 2) 1 0 3).grossKeating = ![0, 2] := by
  refine ⟨grossKeating_dyadic_nondiag (by rw [isNondegenerateLattice_binaryLattice_iff]; norm_num)
      (e := 0) (g := 1) (Or.inr fun x y ↦ by simp [binaryLattice_apply]), ?_, ?_⟩
  · have hn4 : ¬ (4 : ℤ_[2]) ∣ (1 : ℤ_[2]) + 1 := by
      rw [four_dvd_iff_toZModPow_two, map_add, map_one]; decide
    simpa [hn4] using grossKeating_dyadic_diag (q := binaryLattice (p := 2) 1 0 1) (g := 1)
      (u₁ := 1) (u₂ := 1) (a₁ := 0) (a₂ := 0) le_rfl (fun x y ↦ by simp [binaryLattice_apply])
  · simpa [show (4 : ℤ_[2]) ∣ (1 : ℤ_[2]) + unitThree2 from ⟨1, by rw [unitThree2_val]; norm_num⟩]
      using grossKeating_dyadic_diag (q := binaryLattice (p := 2) 1 0 3) (g := 1) (u₁ := 1)
        (u₂ := unitThree2) (a₁ := 0) (a₂ := 0) le_rfl
        (fun x y ↦ by simp [binaryLattice_apply, unitThree2_coe])

end QuadraticMap
end
