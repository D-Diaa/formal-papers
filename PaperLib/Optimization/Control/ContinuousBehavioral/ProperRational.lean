module

public import PaperLib.LinearAlgebra.Matrix.IsospectralReduction.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Proper Rational Functions, Polynomial Matrix Invertibility, and Row Completion

Algebraic infrastructure for proper rational functions over a field $K$ (extending
`PaperLib.RatFunc.IsProper` from `PaperLib.LinearAlgebra.Matrix.IsospectralReduction.Basic`),
proper rational transfer matrices, polynomial matrix invertibility over $K(X)$ versus
unimodularity over $K[X]$, vertical row stacking, full-row-rank square polynomial completion, and
$X^k$-scaling stability.

## Main declarations

- `PaperLib.RatFunc.isProper_iff_degree_le`, `PaperLib.RatFunc.isProper_iff_natDegree_le`,
  `PaperLib.RatFunc.isProper_div_iff`, `PaperLib.RatFunc.isProper_div_iff_natDegree`,
  `PaperLib.RatFunc.isProper_div_of_degree_le`, `PaperLib.RatFunc.isProper_div_of_natDegree_le`,
  `PaperLib.RatFunc.isProper_algebraMap_iff`, `PaperLib.RatFunc.IsProper.sum`.
- `PaperLib.Matrix.IsProperRatFunc`, `PaperLib.Matrix.isProperRatFunc_def`,
  `PaperLib.Matrix.isProperRatFunc_iff`, `PaperLib.Matrix.isProperRatFunc_zero`,
  `PaperLib.Matrix.isProperRatFunc_one`, `PaperLib.Matrix.IsProperRatFunc.add`,
  `PaperLib.Matrix.IsProperRatFunc.neg`, `PaperLib.Matrix.IsProperRatFunc.sub`,
  `PaperLib.Matrix.IsProperRatFunc.mul`, `PaperLib.Matrix.IsProperRatFunc.map_C`,
  `PaperLib.Matrix.isProperRatFunc_charmatrix_inv`,
  `PaperLib.Matrix.isProperRatFunc_c_mul_charmatrix_inv_mul_b_add_d`.
- `PaperLib.Matrix.IsPolyInvertible`, `PaperLib.Matrix.isPolyInvertible_def`,
  `PaperLib.Matrix.isPolyInvertible_iff_det_ne_zero`, `PaperLib.Matrix.ratInv`,
  `PaperLib.Matrix.ratInv_def`, `PaperLib.Matrix.ratInv_one`, `PaperLib.Matrix.mul_ratInv`,
  `PaperLib.Matrix.ratInv_mul`, `PaperLib.Matrix.IsPolyInvertible.one`,
  `PaperLib.Matrix.IsPolyInvertible.mul`, `PaperLib.Matrix.isPolyInvertible_mul_iff`,
  `PaperLib.Matrix.IsPolyInvertible.of_isUnit`, `PaperLib.Matrix.ratInv_mul_eq`,
  `PaperLib.Matrix.ratInv_mul_cancel_left`, `PaperLib.Matrix.isUnit_polyMatrix_iff_isUnit_det_C`.
- `PaperLib.Matrix.stackRows`, `PaperLib.Matrix.stackRows_def`, `PaperLib.Matrix.stackRows_apply`,
  `PaperLib.Matrix.stackRows_castAdd`, `PaperLib.Matrix.stackRows_natAdd`,
  `PaperLib.Matrix.stackRows_mul`, `PaperLib.Matrix.stackRows_map`,
  `PaperLib.Matrix.le_of_linearIndependent_row`,
  `PaperLib.Matrix.exists_invertible_stackRows_of_linearIndependent`,
  `PaperLib.Matrix.stackRows_smul_reindex_eq_diagonal_mul`,
  `PaperLib.Matrix.isPolyInvertible_stackRows_X_pow_smul`.
- Concrete witnesses over `ℝ`: `PaperLib.Matrix.isProper_witness_real`,
  `PaperLib.Matrix.not_isProper_witness_real`,
  `PaperLib.Matrix.isPolyInvertible_witness_unimodular_real`,
  `PaperLib.Matrix.isPolyInvertible_witness_non_unimodular_real`,
  `PaperLib.Matrix.not_isPolyInvertible_witness_singular_real`,
  `PaperLib.Matrix.row_completion_witness_real`.
-/

public section

open Polynomial

namespace PaperLib.RatFunc

section Proper
variable {K : Type*} [Field K]

/-- Characterization of properness in terms of `Polynomial.natDegree`. -/
theorem isProper_iff_natDegree_le (r : _root_.RatFunc K) :
    IsProper r ↔ r.num.natDegree ≤ r.denom.natDegree := by
  rw [isProper_def, _root_.RatFunc.intDegree]
  omega

/-- Characterization of properness in terms of `Polynomial.degree`. -/
@[grind =]
lemma isProper_iff_degree_le (r : _root_.RatFunc K) :
    IsProper r ↔ r.num.degree ≤ r.denom.degree := by
  by_cases hr : r = 0
  · subst hr
    simp
  · rw [isProper_iff_natDegree_le,
      Polynomial.degree_eq_natDegree (_root_.RatFunc.num_ne_zero hr),
      Polynomial.degree_eq_natDegree (_root_.RatFunc.denom_ne_zero r), Nat.cast_le]

/-- A fraction `g / h` with nonzero denominator polynomial `h` is proper if and only if
`g.degree ≤ h.degree`. -/
theorem isProper_div_iff {g h : K[X]} (hh : h ≠ 0) :
    IsProper (algebraMap K[X] (_root_.RatFunc K) g / algebraMap K[X] (_root_.RatFunc K) h) ↔
      g.degree ≤ h.degree := by
  set r : _root_.RatFunc K :=
    algebraMap K[X] (_root_.RatFunc K) g / algebraMap K[X] (_root_.RatFunc K) h
  by_cases hg : g = 0
  · subst hg
    have hr0 : r = 0 := by simp [r]
    simp [hr0]
  · have hr0 : r ≠ 0 :=
      div_ne_zero (_root_.RatFunc.algebraMap_ne_zero hg) (_root_.RatFunc.algebraMap_ne_zero hh)
    have hmul : r.num * h = g * r.denom := (_root_.RatFunc.num_mul_eq_mul_denom_iff hh).mpr rfl
    have hdeg := congrArg Polynomial.degree hmul
    rw [Polynomial.degree_mul, Polynomial.degree_mul,
      Polynomial.degree_eq_natDegree (_root_.RatFunc.num_ne_zero hr0),
      Polynomial.degree_eq_natDegree hh, Polynomial.degree_eq_natDegree hg,
      Polynomial.degree_eq_natDegree (_root_.RatFunc.denom_ne_zero r)] at hdeg
    norm_cast at hdeg
    rw [isProper_iff_natDegree_le, Polynomial.degree_eq_natDegree hg,
      Polynomial.degree_eq_natDegree hh, Nat.cast_le]
    omega

/-- Natural-degree characterization of properness for fractions `g / h` with `h ≠ 0`. -/
theorem isProper_div_iff_natDegree {g h : K[X]} (hh : h ≠ 0) :
    IsProper (algebraMap K[X] (_root_.RatFunc K) g / algebraMap K[X] (_root_.RatFunc K) h) ↔
      g.natDegree ≤ h.natDegree := by
  rw [isProper_div_iff hh]
  by_cases hg : g = 0
  · subst hg
    simp
  · rw [Polynomial.degree_eq_natDegree hg, Polynomial.degree_eq_natDegree hh, Nat.cast_le]

/-- A fraction `g / h` with `h ≠ 0` and `g.degree ≤ h.degree` is proper. -/
theorem isProper_div_of_degree_le {g h : K[X]} (hh : h ≠ 0) (hle : g.degree ≤ h.degree) :
    IsProper (algebraMap K[X] (_root_.RatFunc K) g / algebraMap K[X] (_root_.RatFunc K) h) :=
  (isProper_div_iff hh).mpr hle

/-- A fraction `g / h` with `h ≠ 0` and `g.natDegree ≤ h.natDegree` is proper. -/
theorem isProper_div_of_natDegree_le {g h : K[X]} (hh : h ≠ 0)
    (hle : g.natDegree ≤ h.natDegree) :
    IsProper (algebraMap K[X] (_root_.RatFunc K) g / algebraMap K[X] (_root_.RatFunc K) h) :=
  (isProper_div_iff_natDegree hh).mpr hle

/-- A polynomial viewed in `RatFunc K` is proper if and only if its degree is at most `0`. -/
theorem isProper_algebraMap_iff {p : K[X]} :
    IsProper (algebraMap K[X] (_root_.RatFunc K) p) ↔ p.degree ≤ 0 := by
  rw [isProper_iff_degree_le, _root_.RatFunc.num_algebraMap, _root_.RatFunc.denom_algebraMap,
    Polynomial.degree_one]

/-- Any finite sum of proper rational functions is proper. -/
theorem IsProper.sum {ι : Type*} {s : Finset ι} {f : ι → _root_.RatFunc K}
    (hf : ∀ i ∈ s, IsProper (f i)) : IsProper (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Proper

end PaperLib.RatFunc

namespace PaperLib.Matrix

section ProperMatrix

/-- A matrix of rational functions is proper if every entry is proper in `RatFunc K`. -/
@[expose] def IsProperRatFunc {m n K : Type*} [Field K]
    (M : _root_.Matrix m n (_root_.RatFunc K)) : Prop :=
  ∀ i j, PaperLib.RatFunc.IsProper (M i j)

/-- Definitional equation for `PaperLib.Matrix.IsProperRatFunc`. -/
theorem isProperRatFunc_def {m n K : Type*} [Field K]
    (M : _root_.Matrix m n (_root_.RatFunc K)) :
    IsProperRatFunc M = ∀ i j, PaperLib.RatFunc.IsProper (M i j) :=
  rfl

/-- Characterization of matrix properness entrywise. -/
@[grind =]
lemma isProperRatFunc_iff {m n K : Type*} [Field K]
    (M : _root_.Matrix m n (_root_.RatFunc K)) :
    IsProperRatFunc M ↔ ∀ i j, PaperLib.RatFunc.IsProper (M i j) :=
  Iff.rfl

@[simp]
lemma isProperRatFunc_zero {m n K : Type*} [Field K] :
    IsProperRatFunc (0 : _root_.Matrix m n (_root_.RatFunc K)) :=
  fun _ _ ↦ PaperLib.RatFunc.isProper_zero

@[simp]
lemma isProperRatFunc_one {n K : Type*} [DecidableEq n] [Field K] :
    IsProperRatFunc (1 : _root_.Matrix n n (_root_.RatFunc K)) := fun i j ↦ by
  by_cases hij : i = j <;> simp [_root_.Matrix.one_apply, hij]

/-- The sum of two proper rational matrices is proper. -/
theorem IsProperRatFunc.add {m n K : Type*} [Field K]
    {A B : _root_.Matrix m n (_root_.RatFunc K)}
    (hA : IsProperRatFunc A) (hB : IsProperRatFunc B) : IsProperRatFunc (A + B) :=
  fun i j ↦ (hA i j).add (hB i j)

/-- The negation of a proper rational matrix is proper. -/
theorem IsProperRatFunc.neg {m n K : Type*} [Field K]
    {A : _root_.Matrix m n (_root_.RatFunc K)}
    (hA : IsProperRatFunc A) : IsProperRatFunc (-A) :=
  fun i j ↦ (hA i j).neg

/-- The difference of two proper rational matrices is proper. -/
theorem IsProperRatFunc.sub {m n K : Type*} [Field K]
    {A B : _root_.Matrix m n (_root_.RatFunc K)}
    (hA : IsProperRatFunc A) (hB : IsProperRatFunc B) : IsProperRatFunc (A - B) :=
  fun i j ↦ (hA i j).sub (hB i j)

/-- The product of two conformable proper rational matrices is proper. -/
theorem IsProperRatFunc.mul {m n p K : Type*} [Fintype n] [Field K]
    {A : _root_.Matrix m n (_root_.RatFunc K)} {B : _root_.Matrix n p (_root_.RatFunc K)}
    (hA : IsProperRatFunc A) (hB : IsProperRatFunc B) : IsProperRatFunc (A * B) := by
  intro i j
  rw [_root_.Matrix.mul_apply]
  exact PaperLib.RatFunc.IsProper.sum fun k _ ↦ (hA i k).mul (hB k j)

/-- Any constant matrix over `K` mapped into `RatFunc K` is proper. -/
theorem IsProperRatFunc.map_C {m n K : Type*} [Field K] (M : _root_.Matrix m n K) :
    IsProperRatFunc (M.map (algebraMap K (_root_.RatFunc K))) := fun i j ↦ by
  simpa only [_root_.Matrix.map_apply, _root_.RatFunc.algebraMap_eq_C] using
    PaperLib.RatFunc.isProper_C (M i j)

private lemma charmatrix_entry_degree_le_one {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : _root_.Matrix n n K) (i j : n) : (_root_.Matrix.charmatrix A i j).degree ≤ 1 := by
  by_cases hij : i = j
  · subst hij
    rw [_root_.Matrix.charmatrix_apply_eq]
    exact (Polynomial.degree_sub_le _ _).trans
      (max_le (by rw [Polynomial.degree_X]) (Polynomial.degree_C_le.trans (by simp)))
  · simp only [_root_.Matrix.charmatrix, RingHom.mapMatrix_apply, _root_.Matrix.sub_apply,
      _root_.Matrix.scalar_apply, _root_.Matrix.diagonal_apply_ne _ hij, zero_sub,
      _root_.Matrix.map_apply, Polynomial.degree_neg]
    exact Polynomial.degree_C_le.trans (by simp)

/-- Every entry of `(Matrix.charmatrix A).adjugate` has degree strictly less than `|n|`. -/
theorem charmatrix_adjugate_degree_lt {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : _root_.Matrix n n K) (i j : n) :
    ((_root_.Matrix.charmatrix A).adjugate i j).degree < (Fintype.card n : WithBot ℕ) := by
  let B : _root_.Matrix n n K[X] := (_root_.Matrix.charmatrix A).updateRow j (Pi.single i 1)
  have hsign : ∀ (u : ℤˣ) (p : K[X]), (((u : ℤ) : K[X]) * p).degree ≤ p.degree := by
    intro u p
    rw [← Polynomial.C_eq_intCast]
    exact (Polynomial.degree_mul_le _ _).trans
      (by simpa using add_le_add (Polynomial.degree_C_le (a := ((u : ℤ) : K))) le_rfl)
  rw [_root_.Matrix.adjugate_apply, _root_.Matrix.det_apply']
  refine (Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe (Fintype.card n))).mpr fun σ _ ↦ ?_)
  refine (hsign (Equiv.Perm.sign σ) _).trans_lt ((Polynomial.degree_prod_le _ _).trans_lt ?_)
  have hmem : σ⁻¹ j ∈ (Finset.univ : Finset n) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem]
  have hzero : (B (σ (σ⁻¹ j)) (σ⁻¹ j)).degree ≤ 0 := by
    dsimp [B]
    rw [Equiv.apply_symm_apply, _root_.Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> simp
  have hrest :
      ∑ k ∈ Finset.univ.erase (σ⁻¹ j), (B (σ k) k).degree ≤
        ((Fintype.card n - 1 : ℕ) : WithBot ℕ) := by
    calc
      ∑ k ∈ Finset.univ.erase (σ⁻¹ j), (B (σ k) k).degree
          ≤ ∑ _k ∈ Finset.univ.erase (σ⁻¹ j), (1 : WithBot ℕ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hne : σ k ≠ j :=
              fun heq ↦ (Finset.mem_erase.mp hk).1 (σ.injective (by simpa using heq))
            dsimp [B]
            rw [_root_.Matrix.updateRow_ne hne]
            exact charmatrix_entry_degree_le_one A (σ k) k
      _ = ((Finset.univ.erase (σ⁻¹ j)).card : WithBot ℕ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card n - 1 : ℕ) : WithBot ℕ) := by
            rw [Finset.card_erase_of_mem hmem, Finset.card_univ]
  have hpos : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨i⟩
  calc
    (B (σ (σ⁻¹ j)) (σ⁻¹ j)).degree + ∑ k ∈ Finset.univ.erase (σ⁻¹ j), (B (σ k) k).degree
        ≤ 0 + ((Fintype.card n - 1 : ℕ) : WithBot ℕ) := add_le_add hzero hrest
    _ = ((Fintype.card n - 1 : ℕ) : WithBot ℕ) := zero_add _
    _ < (Fintype.card n : WithBot ℕ) := by exact_mod_cast Nat.sub_lt hpos Nat.one_pos

/-- The resolvent `(s I - A)⁻¹` over `RatFunc K` is proper for every square matrix `A`. -/
theorem isProperRatFunc_charmatrix_inv {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : _root_.Matrix n n K) :
    IsProperRatFunc ((_root_.Matrix.charmatrix A).map (algebraMap K[X] (_root_.RatFunc K)))⁻¹ := by
  intro i j
  let f : K[X] →+* _root_.RatFunc K := algebraMap K[X] (_root_.RatFunc K)
  let M : _root_.Matrix n n (_root_.RatFunc K) := (_root_.Matrix.charmatrix A).map f
  have hdet_ne : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have hM_det : M.det = f A.charpoly := by
    change (f.mapMatrix (_root_.Matrix.charmatrix A)).det = f (_root_.Matrix.charmatrix A).det
    exact (f.map_det (_root_.Matrix.charmatrix A)).symm
  have hadj : M.adjugate = (_root_.Matrix.charmatrix A).adjugate.map f := by
    change (f.mapMatrix (_root_.Matrix.charmatrix A)).adjugate =
      f.mapMatrix (_root_.Matrix.charmatrix A).adjugate
    exact (f.map_adjugate (_root_.Matrix.charmatrix A)).symm
  have hentry : M⁻¹ i j = f ((_root_.Matrix.charmatrix A).adjugate i j) / f A.charpoly := by
    rw [_root_.Matrix.inv_def, _root_.Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hM_det,
      hadj, _root_.Matrix.map_apply, inv_mul_eq_div]
  change PaperLib.RatFunc.IsProper (M⁻¹ i j)
  rw [hentry]
  refine PaperLib.RatFunc.isProper_div_of_degree_le hdet_ne ?_
  rw [_root_.Matrix.charpoly_degree_eq_dim]
  exact (charmatrix_adjugate_degree_lt A i j).le

/-- The state-space transfer matrix `C (s I - A)⁻¹ B + D` over `RatFunc K` is proper. -/
theorem isProperRatFunc_c_mul_charmatrix_inv_mul_b_add_d {n m p : ℕ} {K : Type*} [Field K]
    (A : _root_.Matrix (Fin n) (Fin n) K) (B : _root_.Matrix (Fin n) (Fin m) K)
    (C : _root_.Matrix (Fin p) (Fin n) K) (D : _root_.Matrix (Fin p) (Fin m) K) :
    IsProperRatFunc
      (C.map (algebraMap K (_root_.RatFunc K)) *
          ((_root_.Matrix.charmatrix A).map (algebraMap K[X] (_root_.RatFunc K)))⁻¹ *
          B.map (algebraMap K (_root_.RatFunc K)) +
        D.map (algebraMap K (_root_.RatFunc K))) :=
  (((IsProperRatFunc.map_C C).mul (isProperRatFunc_charmatrix_inv A)).mul
    (IsProperRatFunc.map_C B)).add (IsProperRatFunc.map_C D)

end ProperMatrix

section PolyInvertible

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- A square polynomial matrix `P` is invertible over `RatFunc K` if its image in
`Matrix n n (RatFunc K)` is a unit. -/
@[expose] def IsPolyInvertible (P : _root_.Matrix n n K[X]) : Prop :=
  IsUnit (P.map (algebraMap K[X] (_root_.RatFunc K)))

/-- Definitional equation for `PaperLib.Matrix.IsPolyInvertible`. -/
theorem isPolyInvertible_def (P : _root_.Matrix n n K[X]) :
    IsPolyInvertible P = IsUnit (P.map (algebraMap K[X] (_root_.RatFunc K))) :=
  rfl

/-- A square polynomial matrix is invertible over `RatFunc K` if and only if its determinant is
nonzero. -/
theorem isPolyInvertible_iff_det_ne_zero {P : _root_.Matrix n n K[X]} :
    IsPolyInvertible P ↔ P.det ≠ 0 := by
  let f : K[X] →+* _root_.RatFunc K := algebraMap K[X] (_root_.RatFunc K)
  have hdet : (P.map f).det = f P.det := by
    change (f.mapMatrix P).det = f P.det
    exact (f.map_det P).symm
  rw [isPolyInvertible_def, _root_.Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero,
    map_ne_zero_iff f (_root_.RatFunc.algebraMap_injective K)]

/-- The inverse of a polynomial matrix in `Matrix n n (RatFunc K)`. -/
@[expose] noncomputable def ratInv (P : _root_.Matrix n n K[X]) :
    _root_.Matrix n n (_root_.RatFunc K) :=
  (P.map (algebraMap K[X] (_root_.RatFunc K)))⁻¹

/-- Definitional equation for `PaperLib.Matrix.ratInv`. -/
theorem ratInv_def (P : _root_.Matrix n n K[X]) :
    ratInv P = (P.map (algebraMap K[X] (_root_.RatFunc K)))⁻¹ :=
  rfl

@[simp]
lemma ratInv_one : ratInv (1 : _root_.Matrix n n K[X]) = 1 := by
  rw [ratInv_def]
  have hmap : (1 : _root_.Matrix n n K[X]).map (algebraMap K[X] (_root_.RatFunc K)) = 1 :=
    (algebraMap K[X] (_root_.RatFunc K)).mapMatrix.map_one
  rw [hmap]
  exact _root_.Matrix.inv_eq_left_inv (_root_.Matrix.one_mul 1)

@[simp]
lemma mul_ratInv {P : _root_.Matrix n n K[X]} (hP : IsPolyInvertible P) :
    P.map (algebraMap K[X] (_root_.RatFunc K)) * ratInv P = 1 := by
  rw [ratInv_def]
  exact _root_.Matrix.mul_nonsing_inv _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hP)

@[simp]
lemma ratInv_mul {P : _root_.Matrix n n K[X]} (hP : IsPolyInvertible P) :
    ratInv P * P.map (algebraMap K[X] (_root_.RatFunc K)) = 1 := by
  rw [ratInv_def]
  exact _root_.Matrix.nonsing_inv_mul _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hP)

@[simp]
theorem IsPolyInvertible.one : IsPolyInvertible (1 : _root_.Matrix n n K[X]) := by
  rw [isPolyInvertible_iff_det_ne_zero, _root_.Matrix.det_one]
  exact one_ne_zero

/-- Products of polynomial-invertible matrices are polynomial-invertible. -/
theorem IsPolyInvertible.mul {P Q : _root_.Matrix n n K[X]} (hP : IsPolyInvertible P)
    (hQ : IsPolyInvertible Q) : IsPolyInvertible (P * Q) := by
  rw [isPolyInvertible_iff_det_ne_zero, _root_.Matrix.det_mul]
  exact mul_ne_zero (isPolyInvertible_iff_det_ne_zero.mp hP)
    (isPolyInvertible_iff_det_ne_zero.mp hQ)

/-- A product `P * Q` is invertible over `RatFunc K` if and only if both `P` and `Q` are. -/
theorem isPolyInvertible_mul_iff {P Q : _root_.Matrix n n K[X]} :
    IsPolyInvertible (P * Q) ↔ IsPolyInvertible P ∧ IsPolyInvertible Q := by
  simp only [isPolyInvertible_iff_det_ne_zero, _root_.Matrix.det_mul, mul_ne_zero_iff]

/-- Every unimodular polynomial matrix is invertible over `RatFunc K`. -/
theorem IsPolyInvertible.of_isUnit {U : _root_.Matrix n n K[X]} (hU : IsUnit U) :
    IsPolyInvertible U := by
  rw [isPolyInvertible_def]
  exact (RingHom.mapMatrix (algebraMap K[X] (_root_.RatFunc K))).isUnit_map hU

/-- Inversion of polynomial matrices reverses multiplication order. -/
theorem ratInv_mul_eq (M P : _root_.Matrix n n K[X]) :
    ratInv (M * P) = ratInv P * ratInv M := by
  let f : K[X] →+* _root_.RatFunc K := algebraMap K[X] (_root_.RatFunc K)
  have hmap : (M * P).map f = M.map f * P.map f := f.mapMatrix.map_mul M P
  rw [ratInv_def, ratInv_def, ratInv_def]
  change ((M * P).map f)⁻¹ = (P.map f)⁻¹ * (M.map f)⁻¹
  rw [hmap, _root_.Matrix.mul_inv_rev]

/-- Left-canceling a common polynomial-invertible factor `M` in `ratInv (M * P) * (M * Q)`. -/
theorem ratInv_mul_cancel_left {m : Type*} {M P : _root_.Matrix n n K[X]}
    {Q : _root_.Matrix n m K[X]} (hM : IsPolyInvertible M) (hP : IsPolyInvertible P) :
    ratInv (M * P) * (M * Q).map (algebraMap K[X] (_root_.RatFunc K)) =
      ratInv P * Q.map (algebraMap K[X] (_root_.RatFunc K)) := by
  let f : K[X] →+* _root_.RatFunc K := algebraMap K[X] (_root_.RatFunc K)
  have hMP : IsPolyInvertible (M * P) := hM.mul hP
  have hmapMP : (M * P).map f = M.map f * P.map f := f.mapMatrix.map_mul M P
  have hmapMQ : (M * Q).map f = M.map f * Q.map f := by
    ext i j
    simp [_root_.Matrix.mul_apply, map_sum, map_mul]
  have hmul : (M * P).map f * (ratInv P * Q.map f) = (M * Q).map f := by
    rw [hmapMP, _root_.Matrix.mul_assoc, ← _root_.Matrix.mul_assoc (P.map f), mul_ratInv hP,
      _root_.Matrix.one_mul, hmapMQ]
  calc
    ratInv (M * P) * (M * Q).map f
        = ratInv (M * P) * ((M * P).map f * (ratInv P * Q.map f)) := by rw [hmul]
    _ = (ratInv (M * P) * (M * P).map f) * (ratInv P * Q.map f) := by
          rw [_root_.Matrix.mul_assoc]
    _ = ratInv P * Q.map f := by rw [ratInv_mul hMP, _root_.Matrix.one_mul]

/-- A square polynomial matrix `U` over `K[X]` is unimodular if and only if its determinant is a
nonzero constant polynomial `Polynomial.C (c : K)` with `c : Kˣ`. -/
theorem isUnit_polyMatrix_iff_isUnit_det_C {U : _root_.Matrix n n K[X]} :
    IsUnit U ↔ ∃ c : Kˣ, U.det = Polynomial.C (c : K) := by
  rw [_root_.Matrix.isUnit_iff_isUnit_det, Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, hdet⟩
    exact ⟨hr.unit, hdet.symm⟩
  · rintro ⟨c, hdet⟩
    exact ⟨(c : K), c.isUnit, hdet.symm⟩

end PolyInvertible

section StackRows

/-- Vertically stack `M₁ : Matrix (Fin r₁) c R` above `M₂ : Matrix (Fin r₂) c R`. -/
@[expose] def stackRows {r₁ r₂ : ℕ} {c R : Type*} (M₁ : _root_.Matrix (Fin r₁) c R)
    (M₂ : _root_.Matrix (Fin r₂) c R) : _root_.Matrix (Fin (r₁ + r₂)) c R :=
  _root_.Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ M₁ i₁ j) (fun i₂ ↦ M₂ i₂ j) i

/-- Definitional equation for `PaperLib.Matrix.stackRows`. -/
theorem stackRows_def {r₁ r₂ : ℕ} {c R : Type*} (M₁ : _root_.Matrix (Fin r₁) c R)
    (M₂ : _root_.Matrix (Fin r₂) c R) :
    stackRows M₁ M₂ =
      _root_.Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ M₁ i₁ j) (fun i₂ ↦ M₂ i₂ j) i :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.stackRows`. -/
theorem stackRows_apply {r₁ r₂ : ℕ} {c R : Type*} (M₁ : _root_.Matrix (Fin r₁) c R)
    (M₂ : _root_.Matrix (Fin r₂) c R) (i : Fin (r₁ + r₂)) (j : c) :
    stackRows M₁ M₂ i j = Fin.addCases (fun i₁ ↦ M₁ i₁ j) (fun i₂ ↦ M₂ i₂ j) i :=
  rfl

@[simp, grind =]
lemma stackRows_castAdd {r₁ r₂ : ℕ} {c R : Type*} (M₁ : _root_.Matrix (Fin r₁) c R)
    (M₂ : _root_.Matrix (Fin r₂) c R) (i₁ : Fin r₁) (j : c) :
    stackRows M₁ M₂ (Fin.castAdd r₂ i₁) j = M₁ i₁ j := by
  rw [stackRows_apply, Fin.addCases_left]

@[simp, grind =]
lemma stackRows_natAdd {r₁ r₂ : ℕ} {c R : Type*} (M₁ : _root_.Matrix (Fin r₁) c R)
    (M₂ : _root_.Matrix (Fin r₂) c R) (i₂ : Fin r₂) (j : c) :
    stackRows M₁ M₂ (Fin.natAdd r₁ i₂) j = M₂ i₂ j := by
  rw [stackRows_apply, Fin.addCases_right]

/-- Right multiplication distributes over vertical row stacking. -/
theorem stackRows_mul {r₁ r₂ : ℕ} {c d R : Type*} [Fintype c] [NonUnitalNonAssocSemiring R]
    (M₁ : _root_.Matrix (Fin r₁) c R) (M₂ : _root_.Matrix (Fin r₂) c R) (Q : _root_.Matrix c d R) :
    stackRows M₁ M₂ * Q = stackRows (M₁ * Q) (M₂ * Q) := by
  ext i j
  induction i using Fin.addCases with
  | left i₁ => simp [_root_.Matrix.mul_apply]
  | right i₂ => simp [_root_.Matrix.mul_apply]

/-- Mapping a function entrywise commutes with vertical row stacking. -/
theorem stackRows_map {r₁ r₂ : ℕ} {c R S : Type*} (f : R → S) (M₁ : _root_.Matrix (Fin r₁) c R)
    (M₂ : _root_.Matrix (Fin r₂) c R) :
    (stackRows M₁ M₂).map f = stackRows (M₁.map f) (M₂.map f) := by
  ext i j
  induction i using Fin.addCases with
  | left i₁ => simp
  | right i₂ => simp

end StackRows

section RowCompletion

/-- If the rows of `M : Matrix (Fin r) (Fin p) R` over a commutative integral domain are linearly
independent, then `r ≤ p`. -/
theorem le_of_linearIndependent_row {R : Type*} [CommRing R] [IsDomain R] {r p : ℕ}
    (M : _root_.Matrix (Fin r) (Fin p) R) (hM : LinearIndependent R M.row) : r ≤ p := by
  obtain ⟨e, _⟩ := _root_.Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hM
  simpa using Fintype.card_le_of_injective e e.injective

/-- **Row completion over `K[X]`.** Any matrix `M : Matrix (Fin r) (Fin p) K[X]` with linearly
independent rows satisfies `r ≤ p` and can be completed by `p - r` rows `M'` to a square
polynomial-invertible matrix. -/
theorem exists_invertible_stackRows_of_linearIndependent {K : Type*} [Field K] {r p : ℕ}
    (M : _root_.Matrix (Fin r) (Fin p) K[X]) (hM : LinearIndependent K[X] M.row) :
    ∃ (h : r ≤ p) (M' : _root_.Matrix (Fin (p - r)) (Fin p) K[X]),
      IsPolyInvertible
        ((stackRows M M').reindex (finCongr (Nat.add_sub_cancel' h)) (Equiv.refl _)) := by
  classical
  obtain ⟨e, he⟩ := _root_.Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hM
  have hrp : r ≤ p := by simpa using Fintype.card_le_of_injective e e.injective
  let eSum : Fin r ≃ Set.range e := Equiv.ofInjective e e.injective
  have hcard_range : Fintype.card (Set.range e) = r := by
    rw [← Fintype.card_congr eSum, Fintype.card_fin]
  have hcard_compl : Fintype.card {x : Fin p // x ∉ Set.range e} = p - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_range]
  let eComp : Fin (p - r) ≃ {x : Fin p // x ∉ Set.range e} :=
    (finCongr hcard_compl.symm).trans (Fintype.equivFin {x : Fin p // x ∉ Set.range e}).symm
  let e' : Fin (p - r) → Fin p := fun i ↦ (eComp i).1
  let σ : Fin r ⊕ Fin (p - r) ≃ Fin p :=
    (Equiv.sumCongr eSum eComp).trans (Equiv.sumCompl (· ∈ Set.range e))
  let M' : _root_.Matrix (Fin (p - r)) (Fin p) K[X] :=
    _root_.Matrix.of fun i j ↦ if e' i = j then 1 else 0
  let P : _root_.Matrix (Fin p) (Fin p) K[X] :=
    (stackRows M M').reindex (finCongr (Nat.add_sub_cancel' hrp)) (Equiv.refl _)
  refine ⟨hrp, M', ?_⟩
  rw [isPolyInvertible_iff_det_ne_zero]
  let ρ : Fin r ⊕ Fin (p - r) ≃ Fin p :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrp))
  have hP_sub :
      P.submatrix ρ σ =
        _root_.Matrix.fromBlocks (M.submatrix id e) (M.submatrix id e') 0 1 := by
    ext i j
    rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
    · simp [P, ρ, σ, eSum, stackRows_castAdd]
    · simp [P, ρ, σ, e', stackRows_castAdd]
    · have hne : e' i₂ ≠ e j₁ := fun heq ↦ (eComp i₂).2 ⟨j₁, heq.symm⟩
      simp [P, ρ, σ, eSum, e', M', stackRows_natAdd, ite_eq_right hne]
    · have heq_iff : e' i₂ = e' j₂ ↔ i₂ = j₂ := by
        constructor
        · intro h
          exact eComp.injective (Subtype.ext h)
        · intro h
          rw [h]
      simp [P, ρ, σ, e', M', stackRows_natAdd, _root_.Matrix.one_apply, heq_iff]
  have hdet_eq :
      (P.submatrix ρ σ).det = Equiv.Perm.sign (σ.trans ρ.symm) * P.det := by
    have hrew : P.submatrix ρ σ = (P.submatrix ρ ρ).submatrix id (σ.trans ρ.symm) := by
      ext i j
      simp
    rw [hrew, ← _root_.Matrix.det_transpose, _root_.Matrix.transpose_submatrix,
      _root_.Matrix.det_permute, _root_.Matrix.det_transpose,
      _root_.Matrix.det_submatrix_equiv_self]
  have hsub_ne : (P.submatrix ρ σ).det ≠ 0 := by
    rw [hP_sub, _root_.Matrix.det_fromBlocks_zero₂₁, _root_.Matrix.det_one, mul_one]
    exact he
  intro hP0
  rw [hP0, mul_zero] at hdet_eq
  exact hsub_ne hdet_eq

/-- Scaling the bottom block of `stackRows M₁ M₁'` by `a` corresponds to left-multiplying by the
diagonal matrix with `1` on the first `r` entries and `a` on the remaining `p - r` entries. -/
theorem stackRows_smul_reindex_eq_diagonal_mul {r p : ℕ} {c R : Type*} [Semiring R]
    (hrp : r + (p - r) = p) (M₁ : _root_.Matrix (Fin r) c R)
    (M₁' : _root_.Matrix (Fin (p - r)) c R) (a : R) :
    (stackRows M₁ (a • M₁')).reindex (finCongr hrp) (Equiv.refl c) =
      _root_.Matrix.diagonal (fun i : Fin p ↦ if (i : ℕ) < r then (1 : R) else a) *
        (stackRows M₁ M₁').reindex (finCongr hrp) (Equiv.refl c) := by
  ext i j
  rw [_root_.Matrix.diagonal_mul, _root_.Matrix.reindex_apply, _root_.Matrix.reindex_apply,
    _root_.Matrix.submatrix_apply, _root_.Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.coe_refl, id_eq]
  by_cases hi : (i : ℕ) < r
  · have hsymm : (finCongr hrp).symm i = Fin.castAdd (p - r) ⟨i, hi⟩ := by
      ext
      rfl
    rw [hsymm, ite_eq_left hi, one_mul, stackRows_castAdd, stackRows_castAdd]
  · have hge : r ≤ (i : ℕ) := Nat.le_of_not_lt hi
    have hlt : (i : ℕ) - r < p - r := by omega
    have hsymm : (finCongr hrp).symm i = Fin.natAdd r ⟨(i : ℕ) - r, hlt⟩ := by
      ext
      dsimp
      omega
    rw [hsymm, ite_eq_right hi, stackRows_natAdd, stackRows_natAdd, _root_.Matrix.smul_apply,
      smul_eq_mul]

/-- **Scaling stability of row completion.** If `stackRows M₁ M₁'` (reindexed to `Fin p × Fin p`)
is polynomial-invertible, then scaling the bottom block by `Polynomial.X ^ k` preserves
polynomial invertibility for every `k : ℕ`. -/
theorem isPolyInvertible_stackRows_X_pow_smul {K : Type*} [Field K] {r p : ℕ}
    (hrp : r + (p - r) = p) {M₁ : _root_.Matrix (Fin r) (Fin p) K[X]}
    {M₁' : _root_.Matrix (Fin (p - r)) (Fin p) K[X]}
    (hP₀ : IsPolyInvertible ((stackRows M₁ M₁').reindex (finCongr hrp) (Equiv.refl _)))
    (k : ℕ) :
    IsPolyInvertible
      ((stackRows M₁ ((Polynomial.X : K[X]) ^ k • M₁')).reindex
        (finCongr hrp) (Equiv.refl _)) := by
  rw [stackRows_smul_reindex_eq_diagonal_mul hrp M₁ M₁' ((Polynomial.X : K[X]) ^ k)]
  refine IsPolyInvertible.mul ?_ hP₀
  rw [isPolyInvertible_iff_det_ne_zero, _root_.Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  intro i _
  by_cases hi : (i : ℕ) < r
  · simp [hi]
  · simp [hi, Polynomial.X_ne_zero]

end RowCompletion

section Witnesses

/-- Proper rational function witness over `ℝ`: `(X + 1) / (X - 1)` has equal numerator and
denominator degrees and is proper. -/
theorem isProper_witness_real :
    PaperLib.RatFunc.IsProper
      (algebraMap ℝ[X] (_root_.RatFunc ℝ) (Polynomial.X + 1) /
        algebraMap ℝ[X] (_root_.RatFunc ℝ) (Polynomial.X - 1)) := by
  have hden : (Polynomial.X - 1 : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  refine PaperLib.RatFunc.isProper_div_of_natDegree_le hden ?_
  have h1 : (Polynomial.X + (1 : ℝ[X])).natDegree = 1 := by compute_degree!
  have h2 : (Polynomial.X - (1 : ℝ[X])).natDegree = 1 := by compute_degree!
  rw [h1, h2]

/-- Non-proper rational function witness over `ℝ`: `(X ^ 2 + 1) / (X + 1)` has numerator degree
strictly exceeding denominator degree and fails `PaperLib.RatFunc.IsProper`. -/
theorem not_isProper_witness_real :
    ¬ PaperLib.RatFunc.IsProper
      (algebraMap ℝ[X] (_root_.RatFunc ℝ) (Polynomial.X ^ 2 + 1) /
        algebraMap ℝ[X] (_root_.RatFunc ℝ) (Polynomial.X + 1)) := by
  have hden : (Polynomial.X + 1 : ℝ[X]) ≠ 0 := Polynomial.X_add_C_ne_zero 1
  rw [PaperLib.RatFunc.isProper_div_iff_natDegree hden]
  have hnum_deg : (Polynomial.X ^ 2 + (1 : ℝ[X])).natDegree = 2 := by compute_degree!
  have hden_deg : (Polynomial.X + (1 : ℝ[X])).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  rw [hnum_deg, hden_deg]
  decide

/-- Unimodular `2 × 2` polynomial matrix witness over `ℝ`: `![![1, X], ![0, 1]]` is both a unit in
`Matrix (Fin 2) (Fin 2) ℝ[X]` and `IsPolyInvertible`. -/
theorem isPolyInvertible_witness_unimodular_real :
    let U : _root_.Matrix (Fin 2) (Fin 2) ℝ[X] :=
      _root_.Matrix.of ![![1, Polynomial.X], ![0, 1]]
    IsUnit U ∧ IsPolyInvertible U := by
  intro U
  have hdet : U.det = Polynomial.C ((1 : ℝˣ) : ℝ) := by
    rw [_root_.Matrix.det_fin_two]
    simp [U]
  have hunit : IsUnit U := isUnit_polyMatrix_iff_isUnit_det_C.mpr ⟨1, hdet⟩
  exact ⟨hunit, IsPolyInvertible.of_isUnit hunit⟩

/-- Non-unimodular `IsPolyInvertible` `2 × 2` witness over `ℝ`: `![![X, 1], ![0, X - 1]]` is
invertible over `RatFunc ℝ` yet is not unimodular over `ℝ[X]`. -/
theorem isPolyInvertible_witness_non_unimodular_real :
    let P : _root_.Matrix (Fin 2) (Fin 2) ℝ[X] :=
      _root_.Matrix.of ![![Polynomial.X, 1], ![0, Polynomial.X - 1]]
    IsPolyInvertible P ∧ ¬ IsUnit P := by
  intro P
  have hdet : P.det = Polynomial.X * (Polynomial.X - 1) := by
    rw [_root_.Matrix.det_fin_two]
    simp [P]
  have hdet_ne : P.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1)
  refine ⟨isPolyInvertible_iff_det_ne_zero.mpr hdet_ne, fun hunit ↦ ?_⟩
  obtain ⟨c, hc⟩ := isUnit_polyMatrix_iff_isUnit_det_C.mp hunit
  have hdeg_c : P.det.natDegree = 0 := by rw [hc, Polynomial.natDegree_C]
  have hdeg_P : P.det.natDegree = 2 := by
    have hdeg_mul : (Polynomial.X * (Polynomial.X - 1 : ℝ[X])).natDegree = 2 := by compute_degree!
    rw [hdet, hdeg_mul]
  omega

/-- Singular `2 × 2` witness over `ℝ`: `![![X, 1], ![X ^ 2, X]]` has zero determinant and is neither
`IsPolyInvertible` nor unimodular. -/
theorem not_isPolyInvertible_witness_singular_real :
    let S : _root_.Matrix (Fin 2) (Fin 2) ℝ[X] :=
      _root_.Matrix.of ![![Polynomial.X, 1], ![Polynomial.X ^ 2, Polynomial.X]]
    ¬ IsPolyInvertible S ∧ ¬ IsUnit S := by
  intro S
  have hdet : S.det = 0 := by
    rw [_root_.Matrix.det_fin_two]
    simp [S, pow_two]
  have hnot : ¬ IsPolyInvertible S := by
    rw [isPolyInvertible_iff_det_ne_zero, hdet]
    exact not_not.mpr rfl
  exact ⟨hnot, fun hunit ↦ hnot (IsPolyInvertible.of_isUnit hunit)⟩

/-- Nontrivial `1 × 2` row completion witness over `ℝ`: `M = ![![X, X ^ 2 + 1]]` has linearly
independent rows, is completed by `M' = ![![0, 1]]` to a non-unimodular `IsPolyInvertible`
`2 × 2` polynomial matrix, and remains `IsPolyInvertible` under `X ^ k`-scaling for all `k`. -/
theorem row_completion_witness_real :
    let M : _root_.Matrix (Fin 1) (Fin 2) ℝ[X] :=
      _root_.Matrix.of ![![Polynomial.X, Polynomial.X ^ 2 + 1]]
    let M' : _root_.Matrix (Fin 1) (Fin 2) ℝ[X] := _root_.Matrix.of ![![0, 1]]
    let hrp : 1 + (2 - 1) = 2 := rfl
    let P₀ : _root_.Matrix (Fin 2) (Fin 2) ℝ[X] :=
      (stackRows M M').reindex (finCongr hrp) (Equiv.refl _)
    LinearIndependent ℝ[X] M.row ∧
      IsPolyInvertible P₀ ∧
      ¬ IsUnit P₀ ∧
      ∀ k : ℕ, IsPolyInvertible
        ((stackRows M ((Polynomial.X : ℝ[X]) ^ k • M')).reindex
          (finCongr hrp) (Equiv.refl _)) := by
  intro M M' hrp P₀
  have hli : LinearIndependent ℝ[X] M.row := by
    rw [_root_.Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
    rw [_root_.Matrix.det_unique]
    exact Polynomial.X_ne_zero
  have hP₀_det : P₀.det = Polynomial.X := by
    rw [_root_.Matrix.det_fin_two]
    have h00 : P₀ 0 0 = Polynomial.X := by
      change stackRows M M' (Fin.castAdd 1 0) 0 = Polynomial.X
      rw [stackRows_castAdd]
      rfl
    have h01 : P₀ 0 1 = Polynomial.X ^ 2 + 1 := by
      change stackRows M M' (Fin.castAdd 1 0) 1 = Polynomial.X ^ 2 + 1
      rw [stackRows_castAdd]
      rfl
    have h10 : P₀ 1 0 = 0 := by
      change stackRows M M' (Fin.natAdd 1 0) 0 = 0
      rw [stackRows_natAdd]
      rfl
    have h11 : P₀ 1 1 = 1 := by
      change stackRows M M' (Fin.natAdd 1 0) 1 = 1
      rw [stackRows_natAdd]
      rfl
    rw [h00, h01, h10, h11]
    ring
  have hP₀_inv : IsPolyInvertible P₀ := by
    rw [isPolyInvertible_iff_det_ne_zero, hP₀_det]
    exact Polynomial.X_ne_zero
  have hP₀_not_unit : ¬ IsUnit P₀ := by
    intro hunit
    obtain ⟨c, hc⟩ := isUnit_polyMatrix_iff_isUnit_det_C.mp hunit
    have hdeg := congrArg Polynomial.natDegree hc
    rw [hP₀_det, Polynomial.natDegree_X, Polynomial.natDegree_C] at hdeg
    exact one_ne_zero hdeg
  exact ⟨hli, hP₀_inv, hP₀_not_unit, isPolyInvertible_stackRows_X_pow_smul hrp hP₀_inv⟩

end Witnesses

end PaperLib.Matrix
