module

public import PaperLib.Combinatorics.Configuration.SegreConic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Extension of `p`-Arcs and Parabola Characterization of Line Families in `PG(2, p)`

Every `p`-arc in `PG(2, p)` for a prime `p ≥ 5` extends to a `(p + 1)`-arc via a homogeneous
quartic envelope and double counting built on Segre's Lemma of Tangents. Dually, any family of `p`
or `p - 1` affine lines over `ZMod p` with distinct slopes and no three concurrent has
`y`-intercepts given by a quadratic polynomial (or, for `p - 1` lines on `(ZMod p)ˣ`, either a
quadratic parabola or a hyperbola `y₀ - m * x₀ + A₀ * m⁻¹`). All theorems are proved under
standard Lean axioms.

## Main declarations

- `Configuration.exists_extend_isProjectiveArc_card`
- `Configuration.exists_quadratic_of_no_three_concurrent_lines_all`
- `Configuration.exists_parabola_of_no_three_concurrent_lines_units`
-/

public section
namespace Configuration
open scoped Finset LinearAlgebra.Projectivization
open MvPolynomial
open Matrix (det of mulVec vecMul det_fin_three det_transpose mulVec_mulVec
  cons_val_zero cons_val_one cons_val_two head_cons tail_cons)
open Matrix.GeneralLinearGroup (mkOfDetNeZero)
open Projectivization (mk mk_rep mk_eq_mk_iff)
open Finset hiding smul_def
open Fin (sum_univ_three)
open Units (smul_def val_mk0)
/-! ### Part 1: Projective Geometry and Homogeneous Quartic Helpers -/

private abbrev V3 (R : Type*) := Fin 3 → R
private abbrev M3 (R : Type*) := Matrix (Fin 3) (Fin 3) R
private abbrev P3K (K : Type*) [Field K] := ℙ K (V3 K)
private abbrev PG2 (p : ℕ) [Fact p.Prime] := ℙ (ZMod p) (Fin 3 → ZMod p)
private abbrev P3 (p : ℕ) := MvPolynomial (Fin 3) (ZMod p)
private abbrev GL3 (K : Type*) [Field K] := Matrix.GeneralLinearGroup (Fin 3) K

section RingHelpers
variable {R : Type*} [CommRing R]

private lemma det_rows_fin3 (u v w : V3 R) : det (of ![u, v, w]) =
    (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 +
      (u 0 * v 1 - u 1 * v 0) * w 2 := by rw [det_fin_three]; simp; ring
private lemma det_swap12 {u v w : V3 R} (h : det ![u, v, w] ≠ 0) : det ![v, u, w] ≠ 0 := fun h0 ↦
  h (by change det (of ![_, _, _]) = 0 at h0 ⊢; rw [det_rows_fin3] at h0 ⊢; linear_combination -h0)
private lemma det_swap23 {u v w : V3 R} (h : det ![u, v, w] ≠ 0) : det ![u, w, v] ≠ 0 := fun h0 ↦
  h (by change det (of ![_, _, _]) = 0 at h0 ⊢; rw [det_rows_fin3] at h0 ⊢; linear_combination -h0)
private lemma dot_smul_left (c : R) (u v : V3 R) : ∑ i : Fin 3, (c • u) i * v i =
    c * ∑ i : Fin 3, u i * v i := by simp only [sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
private lemma dot_smul_right (c : R) (u v : V3 R) : ∑ i : Fin 3, u i * (c • v) i =
    c * ∑ i : Fin 3, u i * v i := by simp only [sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
private lemma dot_single_left (j : Fin 3) (v : V3 R) :
    ∑ i : Fin 3, Pi.single (M := fun _ : Fin 3 ↦ R) j 1 i * v i = v j := by
  fin_cases j <;> simp [sum_univ_three]
private def cross3 (u v : V3 R) : V3 R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
private lemma det_eq_dot_cross3 (u v w : V3 R) : det (of ![u, v, w]) =
    ∑ i : Fin 3, cross3 u v i * w i := by rw [det_rows_fin3, sum_univ_three]; simp [cross3]
private lemma dot_cross3_left (u v : V3 R) :
    ∑ i : Fin 3, cross3 u v i * u i = 0 := by rw [sum_univ_three]; simp [cross3]; ring
private lemma dot_cross3_right (u v : V3 R) :
    ∑ i : Fin 3, cross3 u v i * v i = 0 := by rw [sum_univ_three]; simp [cross3]; ring
private lemma dot_transpose_mulVec (M : M3 R) (v w : V3 R) :
    ∑ i : Fin 3, (M.transpose.mulVec v) i * w i = ∑ i : Fin 3, v i * (M.mulVec w) i := by
  change dotProduct (M.transpose.mulVec v) w = dotProduct v (M.mulVec w)
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
private noncomputable def substPoly (M : M3 R) :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  aeval fun i ↦ ∑ j : Fin 3, C (M i j) * X j
private lemma eval_substPoly (M : M3 R) (v : V3 R) (Φ : MvPolynomial (Fin 3) R) :
    eval v (substPoly M Φ) = eval (M.mulVec v) Φ :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (eval v).comp (substPoly M).toRingHom)
    (g := eval (M.mulVec v)) (fun _ ↦ by simp [substPoly])
    fun i ↦ by simp [substPoly, mulVec, dotProduct]) Φ
private lemma substPoly_comp (M N : M3 R) (Φ : MvPolynomial (Fin 3) R) :
    substPoly N (substPoly M Φ) = substPoly (M * N) Φ :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (substPoly N).comp (substPoly M))
    (g := substPoly (M * N)) fun i ↦ by
      simp only [AlgHom.comp_apply, substPoly, aeval_X, map_mul, aeval_C, algebraMap_eq,
        sum_univ_three, Matrix.mul_apply, map_add]; ring) Φ
private lemma isHomogeneous_substPoly (M : M3 R) {d : ℕ} {Φ : MvPolynomial (Fin 3) R}
    (hΦ : Φ.IsHomogeneous d) : (substPoly M Φ).IsHomogeneous d := by
  rw [as_sum Φ, map_sum]; refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hd : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hΦ (mem_support_iff.mp hm)
  rw [substPoly, aeval_monomial, algebraMap_eq]; refine IsHomogeneous.C_mul ?_ _
  rw [← hd, Finsupp.prod]; exact IsHomogeneous.prod m.support _ m fun i _ ↦ by
    simpa [one_mul] using (IsHomogeneous.sum _ _ _ fun j _ ↦
      (isHomogeneous_X R j).C_mul (M i j)).pow (m i)
private noncomputable def restrictPoly (Φ : MvPolynomial (Fin 3) R) (u w : V3 R) : Polynomial R :=
  aeval (fun i ↦ Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) Φ
private lemma eval_restrictPoly (Φ : MvPolynomial (Fin 3) R) (u w : V3 R) (t : R) :
    (restrictPoly Φ u w).eval t = eval (u + t • w) Φ :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (Polynomial.evalRingHom t).comp
    (aeval fun i ↦ Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X).toRingHom)
    (g := eval (u + t • w)) (fun _ ↦ by simp) fun i ↦ by simp; ring) Φ
private lemma coeff_mul_top {p q : Polynomial R} {m n : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) : (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne; rw [Finset.mem_antidiagonal] at hij
    rcases (show m < i ∨ n < j by by_contra h; push Not at h; exact hne (Prod.ext (by omega)
      (by omega))) with hi | hj
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hj), mul_zero]
  · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr rfl)).elim
private lemma natDegree_linear_pow_le (a b : R) (k : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).natDegree ≤ k ∧
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).coeff k = b ^ k := by
  have h1 : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp [show N ≠ 0 by omega, show N ≠ 1 by omega]
  induction k with
  | zero => simp
  | succ n ih =>
    exact ⟨by rw [pow_succ]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 h1),
      by rw [pow_succ, coeff_mul_top ih.1 h1, ih.2, pow_succ]; simp [Polynomial.coeff_C]⟩
private lemma fin3_sum_of_isHomogeneous {d : ℕ} {Φ : MvPolynomial (Fin 3) R}
    (hΦ : Φ.IsHomogeneous d) {m : Fin 3 →₀ ℕ} (hm : Φ.coeff m ≠ 0) : m 0 + m 1 + m 2 = d := by
  have h := hΦ hm; rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    sum_univ_three] at h; simpa using h
private lemma restrictPoly_deg_and_top {d : ℕ} {Φ : MvPolynomial (Fin 3) R}
    (hΦ : Φ.IsHomogeneous d) (u w : V3 R) :
    (restrictPoly Φ u w).natDegree ≤ d ∧ (restrictPoly Φ u w).coeff d = eval w Φ := by
  let L (i : Fin 3) := Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X
  have hterm : ∀ m ∈ Φ.support, (restrictPoly (monomial m (Φ.coeff m)) u w).natDegree ≤ d ∧
      (restrictPoly (monomial m (Φ.coeff m)) u w).coeff d = eval w (monomial m (Φ.coeff m)) :=
    fun m hm ↦ by
      have hsum := fin3_sum_of_isHomogeneous hΦ (mem_support_iff.mp hm)
      have h := fun i ↦ natDegree_linear_pow_le (u i) (w i) (m i)
      have h01 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add (h 0).1 (h 1).1)
      rw [show restrictPoly (monomial m (Φ.coeff m)) u w =
        Polynomial.C (Φ.coeff m) * (L 0 ^ m 0 * L 1 ^ m 1 * L 2 ^ m 2) by
        rw [restrictPoly, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three]; rfl]
      exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans
          (by rw [← hsum]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h01 (h 2).1)),
        by rw [Polynomial.coeff_C_mul, ← hsum, coeff_mul_top h01 (h 2).1,
          coeff_mul_top (h 0).1 (h 1).1, (h 0).2, (h 1).2, (h 2).2, eval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]⟩
  rw [show restrictPoly Φ u w = ∑ m ∈ Φ.support, restrictPoly (monomial m (Φ.coeff m)) u w by
        (conv_lhs => rw [as_sum Φ]); exact map_sum _ _ _,
      show eval w Φ = ∑ m ∈ Φ.support, eval w (monomial m (Φ.coeff m)) by
        (conv_lhs => rw [as_sum Φ]); exact map_sum _ _ _]
  exact ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ (hterm m hm).1, by
    rw [← Polynomial.lcoeff_apply, map_sum]; exact sum_congr rfl fun m hm ↦ (hterm m hm).2⟩
private noncomputable def detPoly (w t : V3 R) : MvPolynomial (Fin 3) R :=
  C (cross3 w t 0) * X 0 + C (cross3 w t 1) * X 1 + C (cross3 w t 2) * X 2
private lemma eval_detPoly_sq (w t v : V3 R) :
    (eval v (detPoly w t)) ^ 2 = (det (of ![w, v, t])) ^ 2 := by
  rw [show eval v (detPoly w t) = -det (of ![w, v, t]) by
    simp only [detPoly, map_add, map_mul, eval_C, eval_X, cross3, det_rows_fin3, cons_val_zero,
      cons_val_one, cons_val_two, head_cons, tail_cons]; ring, neg_sq]
private lemma isHomogeneous_detPoly (w t : V3 R) : (detPoly w t).IsHomogeneous 1 :=
  (((isHomogeneous_X R 0).C_mul _).add ((isHomogeneous_X R 1).C_mul _)).add
    ((isHomogeneous_X R 2).C_mul _)
end RingHelpers
section FieldHelpers
variable {K : Type*} [Field K]
private lemma exists_unit_smul_of_cross_zero {u v : V3 K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hdet : ∀ w : V3 K, det (of ![u, v, w]) = 0) : ∃ a : Kˣ, a • u = v := by
  have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [det_rows_fin3] using hdet ![1, 0, 0]
  have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [det_rows_fin3] using hdet ![0, 1, 0]
  have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [det_rows_fin3] using hdet ![0, 0, 1]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hrel : ∀ k : Fin 3, u j * v k = v j * u k := fun k ↦ by
    fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      (first | ring | linear_combination hc0 | linear_combination -hc0 | linear_combination hc1
             | linear_combination -hc1 | linear_combination hc2 | linear_combination -hc2)
  have hvj : v j ≠ 0 := fun h0 ↦ hv (funext fun k ↦
    (mul_eq_zero.mp (by rw [hrel k, h0, zero_mul])).resolve_left hj)
  refine ⟨Units.mk0 (v j / u j) (div_ne_zero hvj hj), funext fun k ↦ ?_⟩
  simp only [smul_def, Pi.smul_apply, smul_eq_mul, val_mk0]
  rw [div_mul_eq_mul_div, div_eq_iff hj]; linear_combination -hrel k
private lemma det_change_base {p v t w₁ w₂ : V3 K} (hv : ∑ i : Fin 3, v i * p i = 0)
    (ht : ∑ i : Fin 3, t i * p i = 0) : det (of ![w₁, v, t]) * (∑ i : Fin 3, w₂ i * p i) =
      det (of ![w₂, v, t]) * (∑ i : Fin 3, w₁ i * p i) := by
  simp only [sum_univ_three, det_rows_fin3] at hv ht ⊢
  linear_combination (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * (t 2 * hv - v 2 * ht) +
    (w₁ 0 * w₂ 2 - w₁ 2 * w₂ 0) * (-t 1 * hv + v 1 * ht) +
    (w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1) * (t 0 * hv - v 0 * ht)
private lemma mk_eq_of_eq {u v : V3 K} {hu : u ≠ 0} {hv : v ≠ 0} (h : u = v) :
    mk K u hu = mk K v hv := by subst h; rfl
private lemma exists_unit_smul_rep_mk {v : V3 K} (hv : v ≠ 0) :
    ∃ a : Kˣ, (mk K v hv).rep = a • v := by
  have h := mk_rep (mk K v hv); rw [mk_eq_mk_iff] at h; obtain ⟨a, ha⟩ := h; exact ⟨a, ha.symm⟩
private lemma det_mk_ne_zero_iff {u v w : V3 K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    det ![(mk K u hu).rep, (mk K v hv).rep, (mk K w hw).rep] ≠ 0 ↔ det (of ![u, v, w]) ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_unit_smul_rep_mk hu; obtain ⟨b, hb⟩ := exists_unit_smul_rep_mk hv
  obtain ⟨c, hc⟩ := exists_unit_smul_rep_mk hw; change det (of ![_, _, _]) ≠ 0 ↔ _
  rw [ha, hb, hc, show det (of ![a • u, b • v, c • w]) = (a : K) * b * c * det (of ![u, v, w]) by
    simp only [det_rows_fin3, smul_def, Pi.smul_apply, smul_eq_mul]; ring]
  simp [Units.ne_zero]
private lemma dot_mk_right_iff {v u : V3 K} (hu : u ≠ 0) :
    (∑ i : Fin 3, v i * (mk K u hu).rep i = 0) ↔ ∑ i : Fin 3, v i * u i = 0 := by
  obtain ⟨a, ha⟩ := exists_unit_smul_rep_mk hu
  rw [ha, smul_def, dot_smul_right]; simp [mul_eq_zero, a.ne_zero]
private lemma mulVec_ne_zero (A : GL3 K) {v : V3 K} (hv : v ≠ 0) : A.val.mulVec v ≠ 0 :=
  fun h ↦ hv (by have := congr_arg (mulVec A⁻¹.val) h; rw [mulVec_mulVec] at this; simpa using this)
private lemma eq_zero_of_det_mulVec {M : M3 K} (hd : M.det ≠ 0) {v : V3 K} (h : M.mulVec v = 0) :
    v = 0 := by by_contra hv; exact mulVec_ne_zero (mkOfDetNeZero M hd) hv h
private noncomputable def mapProj (A : GL3 K) (P : P3K K) : P3K K :=
  mk K (A.val.mulVec P.rep) (mulVec_ne_zero A P.rep_ne_zero)
private lemma mapProj_mk (A : GL3 K) {v : V3 K} (hv : v ≠ 0) :
    mapProj A (mk K v hv) = mk K (A.val.mulVec v) (mulVec_ne_zero A hv) := by
  obtain ⟨a, ha⟩ := exists_unit_smul_rep_mk hv
  rw [mapProj, mk_eq_mk_iff, ha]; exact ⟨a, by rw [Matrix.mulVec_smul]⟩
private lemma mapProj_inv (A : GL3 K) (P : P3K K) : mapProj A⁻¹ (mapProj A P) = P := by
  (conv_lhs => arg 2; rw [mapProj]); rw [mapProj_mk]
  exact (mk_eq_of_eq (by rw [mulVec_mulVec]; simp)).trans (mk_rep P)
private lemma mapProj_inv_right (A : GL3 K) (P : P3K K) : mapProj A (mapProj A⁻¹ P) = P := by
  simpa using mapProj_inv A⁻¹ P
private lemma mapProj_mul (A B : GL3 K) (P : P3K K) :
    mapProj (A * B) P = mapProj A (mapProj B P) := by
  (conv_rhs => arg 2; rw [mapProj]); rw [mapProj_mk, mapProj]
  exact mk_eq_of_eq (mulVec_mulVec _ _ _).symm
private lemma mapProj_injective (A : GL3 K) : Function.Injective (mapProj A) :=
  Function.LeftInverse.injective (mapProj_inv A)
private noncomputable def dualGL (A : GL3 K) : GL3 K := mkOfDetNeZero A⁻¹.val.transpose
    (by rw [det_transpose]; exact Matrix.GeneralLinearGroup.det_ne_zero _)
private lemma transpose_mul_dualGL (A : GL3 K) : A.val.transpose * (dualGL A).val = 1 := by
  change A.val.transpose * A⁻¹.val.transpose = 1; rw [← Matrix.transpose_mul]; simp
private lemma dot_dualGL_mulVec (A : GL3 K) (v w : V3 K) :
    ∑ i : Fin 3, ((dualGL A).val.mulVec v) i * (A.val.mulVec w) i = ∑ i : Fin 3, v i * w i := by
  change dotProduct (A⁻¹.val.transpose.mulVec v) (A.val.mulVec w) = dotProduct v w
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]; simp
private lemma dot_mapProj_eq_zero_iff (A : GL3 K) (L P : P3K K) :
    (∑ i : Fin 3, (mapProj (dualGL A) L).rep i * (mapProj A P).rep i = 0) ↔
      ∑ i : Fin 3, L.rep i * P.rep i = 0 := by
  obtain ⟨a, ha⟩ := exists_unit_smul_rep_mk (mulVec_ne_zero (dualGL A) L.rep_ne_zero)
  rw [mapProj, mapProj, dot_mk_right_iff, ha, smul_def, dot_smul_left, dot_dualGL_mulVec]
  simp [mul_eq_zero, a.ne_zero]
private lemma det_mapProj_ne_zero_iff (A : GL3 K) (P₁ P₂ P₃ : P3K K) :
    det ![(mapProj A P₁).rep, (mapProj A P₂).rep, (mapProj A P₃).rep] ≠ 0 ↔
      det ![P₁.rep, P₂.rep, P₃.rep] ≠ 0 := by
  rw [mapProj, mapProj, mapProj, det_mk_ne_zero_iff,
    show of ![A.val.mulVec P₁.rep, A.val.mulVec P₂.rep, A.val.mulVec P₃.rep] =
      of ![P₁.rep, P₂.rep, P₃.rep] * A.val.transpose by
      ext i j; fin_cases i <;> simp [mulVec, Matrix.mul_apply, dotProduct, mul_comm],
    Matrix.det_mul, det_transpose]
  exact mul_ne_zero_iff_right (Matrix.GeneralLinearGroup.det_ne_zero A)
private lemma cross3_rep_ne_zero {P Q : P3K K} (h : P ≠ Q) : cross3 P.rep Q.rep ≠ 0 := fun h0 ↦ by
  obtain ⟨a, ha⟩ := exists_unit_smul_of_cross_zero P.rep_ne_zero Q.rep_ne_zero fun w ↦ by
    rw [det_eq_dot_cross3, h0]; simp
  exact h (by rw [← mk_rep P, ← mk_rep Q, mk_eq_mk_iff]; exact ⟨a⁻¹, by rw [← ha, inv_smul_smul]⟩)
private noncomputable def secantLine {P Q : P3K K} (h : P ≠ Q) : P3K K :=
  mk K (cross3 P.rep Q.rep) (cross3_rep_ne_zero h)
private lemma secantLine_dot_left {P Q : P3K K} (h : P ≠ Q) :
    ∑ i : Fin 3, (secantLine h).rep i * P.rep i = 0 := by
  obtain ⟨u, hu⟩ := exists_unit_smul_rep_mk (cross3_rep_ne_zero h)
  rw [secantLine, hu, smul_def, dot_smul_left, dot_cross3_left, mul_zero]
private lemma secantLine_dot_right {P Q : P3K K} (h : P ≠ Q) :
    ∑ i : Fin 3, (secantLine h).rep i * Q.rep i = 0 := by
  obtain ⟨u, hu⟩ := exists_unit_smul_rep_mk (cross3_rep_ne_zero h)
  rw [secantLine, hu, smul_def, dot_smul_left, dot_cross3_right, mul_zero]
private lemma eq_secantLine_of_dot_zero {P Q L : P3K K} (h : P ≠ Q)
    (hP : ∑ i : Fin 3, L.rep i * P.rep i = 0) (hQ : ∑ i : Fin 3, L.rep i * Q.rep i = 0) :
    L = secantLine h := by
  rw [secantLine, ← mk_rep L, mk_eq_mk_iff]
  exact exists_unit_smul_of_cross_zero (cross3_rep_ne_zero h) L.rep_ne_zero fun w ↦ by
    rw [det_rows_fin3]; simp only [sum_univ_three] at hP hQ
    simp only [cross3, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
    linear_combination (w 0 * Q.rep 0 + w 1 * Q.rep 1 + w 2 * Q.rep 2) * hP -
      (w 0 * P.rep 0 + w 1 * P.rep 1 + w 2 * P.rep 2) * hQ
private lemma det_zero_iff_eq_of_dot_zero {P L T : P3K K} {w : V3 K}
    (hw : ∑ i : Fin 3, w i * P.rep i ≠ 0) (hL : ∑ i : Fin 3, L.rep i * P.rep i = 0)
    (hT : ∑ i : Fin 3, T.rep i * P.rep i = 0) : det (of ![w, L.rep, T.rep]) = 0 ↔ L = T := by
  refine ⟨fun hdet ↦ ?_, fun h ↦ by rw [h, det_rows_fin3]; ring⟩
  obtain ⟨a, ha⟩ := exists_unit_smul_of_cross_zero L.rep_ne_zero T.rep_ne_zero fun u ↦ by
    have h := det_change_base (w₁ := u) (w₂ := w) hL hT
    rw [hdet, zero_mul, show det (of ![u, L.rep, T.rep]) = det (of ![L.rep, T.rep, u]) by
      rw [det_rows_fin3, det_rows_fin3]; ring] at h; exact (mul_eq_zero.mp h).resolve_right hw
  rw [← mk_rep L, ← mk_rep T, mk_eq_mk_iff]; exact ⟨a⁻¹, by rw [← ha, inv_smul_smul]⟩
private lemma poly_eq_zero_of_card_roots_gt {q : Polynomial K} {d : ℕ} (hdeg : q.natDegree ≤ d)
    {R : Finset K} (hcard : d < R.card) (hroots : ∀ r ∈ R, q.eval r = 0) : q = 0 := by
  by_contra hne
  have hle : R.card ≤ q.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset R.nodup).mpr
    fun r hr ↦ (Polynomial.mem_roots hne).mpr (hroots r hr))
  have := (Polynomial.card_roots' q).trans hdeg; omega
end FieldHelpers
private noncomputable def e0 (p : ℕ) [Fact p.Prime] : PG2 p := mk (ZMod p) ![1, 0, 0] (by simp)
private noncomputable def e1 (p : ℕ) [Fact p.Prime] : PG2 p := mk (ZMod p) ![0, 1, 0] (by simp)
private noncomputable def e2 (p : ℕ) [Fact p.Prime] : PG2 p := mk (ZMod p) ![0, 0, 1] (by simp)
private noncomputable def e111 (p : ℕ) [Fact p.Prime] : PG2 p := mk (ZMod p) ![1, 1, 1] (by simp)
private lemma card_pg2 (p : ℕ) [Fact p.Prime] [Fintype (PG2 p)] :
    Fintype.card (PG2 p) = p ^ 2 + p + 1 := by
  have h := Projectivization.card (ZMod p) (V3 (ZMod p)); have hp2 := (Fact.out : p.Prime).two_le
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ZMod.card] at h
  have : (p ^ 2 + p + 1) * (p - 1) + 1 = p ^ 3 := by zify [show 1 ≤ p by omega]; ring
  rw [show p ^ 3 - 1 = (p ^ 2 + p + 1) * (p - 1) by omega] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) h.symm
private lemma card_dot_zero (p : ℕ) [Fact p.Prime] [Fintype (PG2 p)] (P : PG2 p) :
    (univ.filter fun L : PG2 p ↦ ∑ i : Fin 3, L.rep i * P.rep i = 0).card = p + 1 := by
  classical
  have h1 : IsProjectiveArc ({P} : Finset (PG2 p)) := isProjectiveArc_iff.mpr
    fun _ h1 _ h2 _ _ h12 _ _ ↦ (h12 ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
  rw [show (univ.filter fun L : PG2 p ↦ ∑ i : Fin 3, L.rep i * P.rep i = 0) = tangents {P} P by
      ext L; simp only [mem_filter, mem_univ, true_and, mem_tangents_iff, isArcTangentLine_iff]
      exact ⟨fun h ↦ ⟨h, fun Q hQ _ ↦ mem_singleton.mp hQ⟩, fun h ↦ h.1⟩,
    card_tangents_of_isProjectiveArc h1 (mem_singleton_self P), card_singleton]; omega
section ZModHelpers
variable {p : ℕ} [Fact p.Prime]
private lemma two_ne_zero_zmod (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := fun h ↦ by
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); omega
private lemma isProjectiveArc_image_mapProj (A : GL3 (ZMod p)) {S : Finset (PG2 p)}
    [DecidableEq (PG2 p)] : IsProjectiveArc (S.image (mapProj A)) ↔ IsProjectiveArc S := by
  simp only [isProjectiveArc_iff, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    (mapProj_injective A).ne_iff, det_mapProj_ne_zero_iff]
private lemma dot_e0_iff (v : V3 (ZMod p)) : (∑ i, v i * (e0 p).rep i = 0) ↔ v 0 = 0 := by
  rw [e0, dot_mk_right_iff]; simp [sum_univ_three]
private lemma dot_e1_iff (v : V3 (ZMod p)) : (∑ i, v i * (e1 p).rep i = 0) ↔ v 1 = 0 := by
  rw [e1, dot_mk_right_iff]; simp [sum_univ_three]
private lemma dot_e2_iff (v : V3 (ZMod p)) : (∑ i, v i * (e2 p).rep i = 0) ↔ v 2 = 0 := by
  rw [e2, dot_mk_right_iff]; simp [sum_univ_three]
private lemma dot_e111_iff (v : V3 (ZMod p)) :
    (∑ i, v i * (e111 p).rep i = 0) ↔ v 0 + v 1 + v 2 = 0 := by
  rw [e111, dot_mk_right_iff]; simp [sum_univ_three]
private lemma exists_mapProj_basis {P₁ P₂ P₃ : PG2 p} (hdet : det ![P₁.rep, P₂.rep, P₃.rep] ≠ 0) :
    ∃ B : GL3 (ZMod p), mapProj B P₁ = e0 p ∧ mapProj B P₂ = e1 p ∧ mapProj B P₃ = e2 p := by
  let B0 := mkOfDetNeZero (of ![P₁.rep, P₂.rep, P₃.rep]).transpose (by rwa [det_transpose])
  have hcol : ∀ (P : PG2 p) {u : V3 (ZMod p)} (hu : u ≠ 0), B0.val.mulVec u = P.rep →
      mapProj B0⁻¹ P = mk (ZMod p) u hu := fun P {_} hu h ↦ mapProj_injective B0 <| by
    rw [mapProj_inv_right, mapProj_mk]; exact ((mk_eq_of_eq h).trans (mk_rep P)).symm
  exact ⟨B0⁻¹,
    hcol P₁ (by simp) (by ext i; fin_cases i <;> simp [B0, mulVec, dotProduct, sum_univ_three]),
    hcol P₂ (by simp) (by ext i; fin_cases i <;> simp [B0, mulVec, dotProduct, sum_univ_three]),
    hcol P₃ (by simp) (by ext i; fin_cases i <;> simp [B0, mulVec, dotProduct, sum_univ_three])⟩
private lemma exists_mapProj_frame4 {P₁ P₂ P₃ P₄ : PG2 p}
    (h123 : det ![P₁.rep, P₂.rep, P₃.rep] ≠ 0) (h234 : det ![P₂.rep, P₃.rep, P₄.rep] ≠ 0)
    (h134 : det ![P₁.rep, P₃.rep, P₄.rep] ≠ 0) (h124 : det ![P₁.rep, P₂.rep, P₄.rep] ≠ 0) :
    ∃ A : GL3 (ZMod p), mapProj A P₁ = e0 p ∧ mapProj A P₂ = e1 p ∧ mapProj A P₃ = e2 p ∧
      mapProj A P₄ = e111 p := by
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_mapProj_basis h123; set Q := mapProj B P₄
  have hQne : ∀ {X Y : PG2 p} {u v : V3 (ZMod p)} (hu : u ≠ 0) (hv : v ≠ 0),
      mapProj B X = mk (ZMod p) u hu → mapProj B Y = mk (ZMod p) v hv →
      det ![X.rep, Y.rep, P₄.rep] ≠ 0 → det (of ![u, v, Q.rep]) ≠ 0 :=
    fun hu hv hX hY hd ↦ by
      have h := (det_mapProj_ne_zero_iff B _ _ P₄).mpr hd
      rwa [hX, hY, ← mk_rep (mapProj B P₄), det_mk_ne_zero_iff] at h
  have hQ0 : Q.rep 0 ≠ 0 := by simpa [det_rows_fin3] using hQne (by simp) (by simp) hB2 hB3 h234
  have hQ1 : Q.rep 1 ≠ 0 := by simpa [det_rows_fin3] using hQne (by simp) (by simp) hB1 hB3 h134
  have hQ2 : Q.rep 2 ≠ 0 := by simpa [det_rows_fin3] using hQne (by simp) (by simp) hB1 hB2 h124
  let D : GL3 (ZMod p) := mkOfDetNeZero
    !![(Q.rep 0)⁻¹, 0, 0; 0, (Q.rep 1)⁻¹, 0; 0, 0, (Q.rep 2)⁻¹]
    (by simp [det_fin_three, hQ0, hQ1, hQ2])
  have hDmv : ∀ v : V3 (ZMod p), D.val.mulVec v =
      ![(Q.rep 0)⁻¹ * v 0, (Q.rep 1)⁻¹ * v 1, (Q.rep 2)⁻¹ * v 2] := fun v ↦ by
    ext i; fin_cases i <;> simp [D, mulVec, dotProduct, sum_univ_three]
  refine ⟨D * B,
    by rw [mapProj_mul, hB1, e0, mapProj_mk, mk_eq_mk_iff]
       exact ⟨Units.mk0 _ (inv_ne_zero hQ0), funext fun i ↦ by rw [hDmv]; fin_cases i <;> simp⟩,
    by rw [mapProj_mul, hB2, e1, mapProj_mk, mk_eq_mk_iff]
       exact ⟨Units.mk0 _ (inv_ne_zero hQ1), funext fun i ↦ by rw [hDmv]; fin_cases i <;> simp⟩,
    by rw [mapProj_mul, hB3, e2, mapProj_mk, mk_eq_mk_iff]
       exact ⟨Units.mk0 _ (inv_ne_zero hQ2), funext fun i ↦ by rw [hDmv]; fin_cases i <;> simp⟩,
    by rw [mapProj_mul, show mapProj B P₄ = Q from rfl, e111, mapProj, mk_eq_mk_iff]
       exact ⟨1, funext fun i ↦ by rw [hDmv]; fin_cases i <;> simp [hQ0, hQ1, hQ2]⟩⟩
private noncomputable def lineForm (P : PG2 p) : P3 p :=
  C (P.rep 0) * X 0 + C (P.rep 1) * X 1 + C (P.rep 2) * X 2
private lemma eval_lineForm (v : V3 (ZMod p)) (P : PG2 p) :
    eval v (lineForm P) = ∑ i : Fin 3, v i * P.rep i := by simp [lineForm, sum_univ_three, mul_comm]
private lemma lineForm_ne_zero (P : PG2 p) : lineForm P ≠ 0 := fun h0 ↦
  P.rep_ne_zero (funext fun j ↦ by
    have h := congr_arg (eval (Pi.single j (1 : ZMod p))) h0
    rwa [eval_lineForm, map_zero, dot_single_left] at h)
private lemma coeff_eq_zero_of_eval_zero_coord (hp5 : 5 ≤ p) {Φ : P3 p} (hΦ : Φ.IsHomogeneous 4)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h0 : ∀ v : V3 (ZMod p), v i = 0 → eval v Φ = 0) :
    ∀ m : Fin 3 →₀ ℕ, m i = 0 → Φ.coeff m = 0 := by
  intro m hmi; by_contra hne; have hsum := fin3_sum_of_isHomogeneous hΦ hne
  let u : V3 (ZMod p) := Pi.single j 1; let w : V3 (ZMod p) := Pi.single k 1
  let q := restrictPoly Φ u w
  have hq0 : q = 0 := poly_eq_zero_of_card_roots_gt (restrictPoly_deg_and_top hΦ u w).1
    (R := univ) (by rw [card_univ, ZMod.card]; omega) fun t _ ↦ by
      rw [eval_restrictPoly]; exact h0 _ (by simp [u, w, Pi.single_eq_of_ne hij,
        Pi.single_eq_of_ne hik])
  have hterm : ∀ s : Fin 3 →₀ ℕ, restrictPoly (monomial s (Φ.coeff s)) u w =
        if s i = 0 then Polynomial.C (Φ.coeff s) * Polynomial.X ^ s k else 0 := fun s ↦ by
    rw [restrictPoly, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      show (univ : Finset (Fin 3)) = {i, j, k} by
        ext x; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all,
      prod_insert (by simp [hij, hik]), prod_insert (by simp [hjk]), prod_singleton]
    by_cases hsi : s i = 0 <;> simp [u, w, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik,
      Pi.single_eq_same, Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm, hsi, zero_pow]
  have hcoeff : q.coeff (m k) = Φ.coeff m := by
    rw [show q = ∑ s ∈ Φ.support, restrictPoly (monomial s (Φ.coeff s)) u w by
          dsimp only [q]; (conv_lhs => rw [as_sum Φ]); exact map_sum _ _ _,
        ← Polynomial.lcoeff_apply, map_sum, sum_eq_single m]
    · simp [Polynomial.lcoeff_apply, hterm m, hmi, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro s hs hsm; have hssum := fin3_sum_of_isHomogeneous hΦ (mem_support_iff.mp hs)
      rw [Polynomial.lcoeff_apply, hterm s]; split_ifs with hsi
      · have hsk : s k ≠ m k := fun heq ↦ hsm (Finsupp.ext fun x ↦ by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all <;> omega)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hsk.symm]
      · simp
    · exact fun hm' ↦ (hm' (mem_support_iff.mpr hne)).elim
  rw [hq0, Polynomial.coeff_zero] at hcoeff; exact hne hcoeff.symm
private lemma zero_on_coords_eq_mul (hp5 : 5 ≤ p) {Φ : P3 p} (hΦ : Φ.IsHomogeneous 4)
    (h0 : ∀ v : V3 (ZMod p), v 0 = 0 → eval v Φ = 0)
    (h1 : ∀ v : V3 (ZMod p), v 1 = 0 → eval v Φ = 0)
    (h2 : ∀ v : V3 (ZMod p), v 2 = 0 → eval v Φ = 0)
    (hsum : ∀ v : V3 (ZMod p), v 0 + v 1 + v 2 = 0 → eval v Φ = 0) :
    ∃ c : ZMod p, Φ = C c * (X 0 * X 1 * X 2 * (X 0 + X 1 + X 2)) := by
  let m (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c]
  have hsub : Φ.support ⊆ {m 2 1 1, m 1 2 1, m 1 1 2} := fun d hd ↦ by
    have hne := mem_support_iff.mp hd; have hds := fin3_sum_of_isHomogeneous hΦ hne
    have hnz : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
        (∀ v : V3 (ZMod p), v i = 0 → eval v Φ = 0) → d i ≠ 0 :=
      fun hij hik hjk hz h ↦ hne (coeff_eq_zero_of_eval_zero_coord hp5 hΦ hij hik hjk hz d h)
    have h0' := hnz (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) h0
    have h1' := hnz (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) h1
    have h2' := hnz (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) h2
    have hmk : ∀ {a b c}, d 0 = a → d 1 = b → d 2 = c → d = m a b c :=
      fun ha hb hc ↦ Finsupp.ext fun i ↦ by fin_cases i <;> simp [m, ha, hb, hc]
    simp only [mem_insert, mem_singleton]
    rcases (show (d 0 = 2 ∧ d 1 = 1 ∧ d 2 = 1) ∨ (d 0 = 1 ∧ d 1 = 2 ∧ d 2 = 1) ∨
        (d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 2) by omega) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      simp [hmk a b c]
  have hmon : ∀ a b c r, monomial (m a b c) r = C r * (X 0 ^ a * X 1 ^ b * X 2 ^ c : P3 p) :=
    fun a b c r ↦ by
      rw [show (X 0 ^ a * X 1 ^ b * X 2 ^ c : P3 p) = monomial (m a b c) 1 by
        simp only [X, monomial_pow, monomial_mul_monomial, one_pow, mul_one]
        exact congr_arg (monomial · (1 : ZMod p)) (Finsupp.ext fun i ↦ by fin_cases i <;> simp [m]),
        C_mul_monomial, mul_one]
  set c0 := Φ.coeff (m 2 1 1); set c1 := Φ.coeff (m 1 2 1); set c2 := Φ.coeff (m 1 1 2)
  have hmne : ∀ {a b c a' b' c'}, (a ≠ a' ∨ b ≠ b') → m a b c ≠ m a' b' c' := fun h e ↦
    h.elim (fun ha ↦ ha (by simpa [m] using DFunLike.congr_fun e 0))
      (fun hb ↦ hb (by simpa [m] using DFunLike.congr_fun e 1))
  have hPhi_eq : Φ = C c0 * (X 0 ^ 2 * X 1 * X 2) + C c1 * (X 0 * X 1 ^ 2 * X 2) +
      C c2 * (X 0 * X 1 * X 2 ^ 2) := by
    (conv_lhs => rw [as_sum Φ])
    rw [sum_subset hsub (fun d _ hd ↦ by simp [MvPolynomial.notMem_support_iff.mp hd]),
      sum_insert (by simp [hmne (a := 2) (a' := 1) (Or.inl (by decide))]),
      sum_insert (by simp [hmne (b := 2) (b' := 1) (Or.inr (by decide))]),
      sum_singleton, hmon 2 1 1, hmon 1 2 1, hmon 1 1 2]; ring
  have h2ne := two_ne_zero_zmod (p := p) hp5
  have h3ne : (3 : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)); omega
  have hv1 := hsum ![1, 1, -2] (by simp; ring); have hv2 := hsum ![1, 2, -3] (by simp; ring)
  rw [hPhi_eq] at hv1 hv2
  simp only [map_mul, map_add, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hv1 hv2
  have heq1 : c0 + c1 - 2 * c2 = 0 := (mul_eq_zero.mp (by
    linear_combination -hv1 : (2 : ZMod p) * (c0 + c1 - 2 * c2) = 0)).resolve_left h2ne
  have heq2 : c0 + 2 * c1 - 3 * c2 = 0 := (mul_eq_zero.mp (by
    linear_combination -hv2 : (6 : ZMod p) * (c0 + 2 * c1 - 3 * c2) = 0)).resolve_left
    (by convert mul_ne_zero h2ne h3ne; norm_num)
  exact ⟨c2, by rw [hPhi_eq, show c0 = c2 by linear_combination 2 * heq1 - heq2,
    show c1 = c2 by linear_combination heq2 - heq1]; ring⟩

/-! ### Part 2: Quartic Envelope and Extension of `p`-Arcs -/

private lemma zero_on_four_lines_eq_mul (hp5 : 5 ≤ p) {Φ : P3 p} (hΦ : Φ.IsHomogeneous 4)
    {Q₁ Q₂ Q₃ Q₄ : PG2 p} (h123 : det ![Q₁.rep, Q₂.rep, Q₃.rep] ≠ 0)
    (h234 : det ![Q₂.rep, Q₃.rep, Q₄.rep] ≠ 0) (h134 : det ![Q₁.rep, Q₃.rep, Q₄.rep] ≠ 0)
    (h124 : det ![Q₁.rep, Q₂.rep, Q₄.rep] ≠ 0)
    (hz1 : ∀ v, (∑ i, v i * Q₁.rep i = 0) → eval v Φ = 0)
    (hz2 : ∀ v, (∑ i, v i * Q₂.rep i = 0) → eval v Φ = 0)
    (hz3 : ∀ v, (∑ i, v i * Q₃.rep i = 0) → eval v Φ = 0)
    (hz4 : ∀ v, (∑ i, v i * Q₄.rep i = 0) → eval v Φ = 0) :
    ∃ c : ZMod p, Φ = C c * (lineForm Q₁ * lineForm Q₂ * lineForm Q₃ * lineForm Q₄) := by
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := exists_mapProj_frame4 h123 h234 h134 h124
  let Ψ := substPoly A.val.transpose Φ
  have hΨ_van : ∀ (Q P : PG2 p), mapProj A Q = P →
      (∀ v, (∑ i, v i * Q.rep i = 0) → eval v Φ = 0) →
      ∀ v, (∑ i, v i * P.rep i = 0) → eval v Ψ = 0 := fun Q P hAQ hz v hv ↦ by
    rw [eval_substPoly]; refine hz _ ?_; rw [dot_transpose_mulVec]
    obtain ⟨u, hu⟩ := exists_unit_smul_rep_mk (mulVec_ne_zero A Q.rep_ne_zero)
    rw [← hAQ, mapProj, hu, smul_def, dot_smul_right] at hv
    exact (mul_eq_zero.mp hv).resolve_left u.ne_zero
  obtain ⟨c0, hc0⟩ := zero_on_coords_eq_mul hp5 (isHomogeneous_substPoly _ hΦ)
    (fun v hv ↦ hΨ_van Q₁ (e0 p) hA1 hz1 v ((dot_e0_iff v).mpr hv))
    (fun v hv ↦ hΨ_van Q₂ (e1 p) hA2 hz2 v ((dot_e1_iff v).mpr hv))
    (fun v hv ↦ hΨ_van Q₃ (e2 p) hA3 hz3 v ((dot_e2_iff v).mpr hv))
    (fun v hv ↦ hΨ_van Q₄ (e111 p) hA4 hz4 v ((dot_e111_iff v).mpr hv))
  have hsubC : ∀ r : ZMod p, substPoly (dualGL A).val (C r) = C r :=
    fun r ↦ by rw [substPoly, aeval_C, algebraMap_eq]
  have hlin : ∀ (Q : PG2 p) {v : V3 (ZMod p)} (hv : v ≠ 0), mapProj A Q = mk (ZMod p) v hv →
      ∃ r : ZMod p, substPoly (dualGL A).val (C (v 0) * X 0 + C (v 1) * X 1 + C (v 2) * X 2) =
        C r * lineForm Q := fun Q {v} hv hAQ ↦ by
    rw [mapProj, mk_eq_mk_iff] at hAQ; rcases hAQ with ⟨u, hu⟩; refine ⟨(u : ZMod p)⁻¹, ?_⟩
    have hc : ∀ j : Fin 3, ∑ i, C (v i) * C ((dualGL A).val i j) =
        (C (u : ZMod p)⁻¹ * C (Q.rep j) : P3 p) := fun j ↦ by
      have hval : ∑ i, v i * (dualGL A).val i j = (u : ZMod p)⁻¹ * Q.rep j := by
        rw [show v = (u : ZMod p)⁻¹ • A.val.mulVec Q.rep by
            rw [← hu, smul_def, inv_smul_smul₀ u.ne_zero], dot_smul_left,
          show ∑ i, (A.val.mulVec Q.rep) i * (dualGL A).val i j =
            vecMul Q.rep (A.val.transpose * (dualGL A).val) j by
            simp [vecMul, Matrix.mul_apply, mulVec, dotProduct, sum_univ_three]; ring,
          transpose_mul_dualGL, Matrix.vecMul_one]
      simpa only [map_sum, map_mul] using congr_arg (C : ZMod p →+* P3 p) hval
    simp only [lineForm, substPoly, map_add, map_mul, aeval_C, aeval_X, algebraMap_eq,
      sum_univ_three]
    simp only [sum_univ_three] at hc; linear_combination hc 0 * X 0 + hc 1 * X 1 + hc 2 * X 2
  obtain ⟨r1, hr1⟩ := hlin Q₁ (v := ![1, 0, 0]) (by simp) hA1
  obtain ⟨r2, hr2⟩ := hlin Q₂ (v := ![0, 1, 0]) (by simp) hA2
  obtain ⟨r3, hr3⟩ := hlin Q₃ (v := ![0, 0, 1]) (by simp) hA3
  obtain ⟨r4, hr4⟩ := hlin Q₄ (v := ![1, 1, 1]) (by simp) hA4
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, map_zero, map_one,
    zero_mul, one_mul, add_zero, zero_add] at hr1 hr2 hr3 hr4
  refine ⟨c0 * r1 * r2 * r3 * r4, ?_⟩
  rw [← show substPoly (dualGL A).val Ψ = Φ by
    rw [substPoly_comp, transpose_mul_dualGL]
    exact DFunLike.congr_fun (MvPolynomial.algHom_ext (f := substPoly 1) (g := AlgHom.id _ _)
      fun i ↦ by fin_cases i <;> simp [substPoly, Matrix.one_apply]) Φ, show Ψ = _ from hc0]
  simp only [map_mul, hr1, hr2, hr3, hr4, hsubC]; ring
private lemma restrictPoly_deg_le_three {Φ : P3 p} (hΦ : Φ.IsHomogeneous 4)
    {u w : V3 (ZMod p)} (hw : eval w Φ = 0) : (restrictPoly Φ u w).natDegree ≤ 3 := by
  have hd := restrictPoly_deg_and_top hΦ u w
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
    by_cases h4 : N = 4
    · exact h4 ▸ hd.2.trans hw
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd.1 (by omega))
private lemma restrict_eq_zero_of_five_roots {Φ : P3 p} (hΦ : Φ.IsHomogeneous 4) {Q : PG2 p}
    {R : Finset (PG2 p)} (hcard : 5 ≤ R.card)
    (hR : ∀ L ∈ R, (∑ i, L.rep i * Q.rep i = 0) ∧ eval L.rep Φ = 0) :
    ∀ v : V3 (ZMod p), (∑ i, v i * Q.rep i = 0) → eval v Φ = 0 := by
  classical
  obtain ⟨L₁, hL1⟩ := card_pos.mp (by omega : 0 < R.card)
  obtain ⟨L₂, hL2e⟩ := card_pos.mp (by rw [card_erase_of_mem hL1]; omega)
  rcases mem_erase.mp hL2e with ⟨h21, hL2⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp Q.rep_ne_zero
  let e : V3 (ZMod p) := Pi.single j 1; let u := L₁.rep; let w := L₂.rep
  have heQ : ∑ i, e i * Q.rep i ≠ 0 := by rwa [dot_single_left]
  have hd0 : det (of ![e, u, w]) ≠ 0 :=
    mt (det_zero_iff_eq_of_dot_zero heQ (hR L₁ hL1).1 (hR L₂ hL2).1).mp h21.symm
  have hspan : ∀ v : V3 (ZMod p), (∑ i, v i * Q.rep i = 0) →
      det (of ![e, u, w]) • v = det (of ![e, v, w]) • u + det (of ![e, u, v]) • w := fun v hv ↦ by
    have hdet0 : det (of ![v, u, w]) = 0 := by
      by_contra hd; exact Q.rep_ne_zero (eq_zero_of_det_mulVec hd (funext fun k ↦ by
        fin_cases k <;> simp only [mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply] <;>
          (first | exact hv | exact (hR L₁ hL1).1 | exact (hR L₂ hL2).1)))
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hid : det (of ![e, u, w]) * v k - det (of ![v, u, w]) * e k =
        det (of ![e, v, w]) * u k + det (of ![e, u, v]) * w k := by
      fin_cases k <;> simp only [det_rows_fin3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
    rw [hdet0, zero_mul, sub_zero] at hid; exact hid
  let R0 := R.erase L₂; let α (v : V3 (ZMod p)) := det (of ![e, v, w])
  let f (L : PG2 p) := det (of ![e, u, L.rep]) / α L.rep
  have hα : ∀ L ∈ R0, α L.rep ≠ 0 := fun L hL ↦
    mt (det_zero_iff_eq_of_dot_zero heQ (hR L (mem_of_mem_erase hL)).1 (hR L₂ hL2).1).mp
      (mem_erase.mp hL).1
  have hcomb : ∀ v : V3 (ZMod p), (∑ i, v i * Q.rep i = 0) → α v ≠ 0 →
      v = (α v / det (of ![e, u, w])) • (u + (det (of ![e, u, v]) / α v) • w) := fun v hv ha ↦ by
    have hs := hspan v hv; simp only [α] at ha; ext k; have hk := congr_fun hs k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α] at hk ⊢
    field_simp [hd0, ha]; linear_combination hk
  have hf_inj : Set.InjOn f (R0 : Set _) := fun A hA B hB heq ↦ by
    have hA' := hcomb A.rep (hR A (mem_of_mem_erase hA)).1 (hα A hA)
    have hB' := hcomb B.rep (hR B (mem_of_mem_erase hB)).1 (hα B hB)
    rw [← mk_rep A, ← mk_rep B, mk_eq_mk_iff]
    refine ⟨Units.mk0 (α A.rep / α B.rep) (div_ne_zero (hα A hA) (hα B hB)), ?_⟩
    rw [smul_def, val_mk0]; (conv_lhs => arg 2; rw [hB']); (conv_rhs => rw [hA'])
    rw [smul_smul,
      show det (of ![e, u, B.rep]) / α B.rep = det (of ![e, u, A.rep]) / α A.rep from heq.symm]
    congr 1; field_simp [hd0, hα B hB]
  have hq0 : restrictPoly Φ u w = 0 := poly_eq_zero_of_card_roots_gt
    (restrictPoly_deg_le_three hΦ (hR L₂ hL2).2) (R := R0.image f)
    (by rw [card_image_of_injOn hf_inj, show R0 = R.erase L₂ from rfl,
      card_erase_of_mem hL2]; omega) fun r hr ↦ by
      rcases mem_image.mp hr with ⟨L, hL, rfl⟩
      have h0 := (hR L (mem_of_mem_erase hL)).2
      rw [hcomb L.rep (hR L (mem_of_mem_erase hL)).1 (hα L hL), hΦ.eval_smul,
        ← eval_restrictPoly] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 4 (div_ne_zero (hα L hL) hd0))
  intro v hv; by_cases ha : α v = 0
  · rw [show v = (det (of ![e, u, v]) / det (of ![e, u, w])) • w from funext fun k ↦ by
      have hk := congr_fun (hspan v hv) k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      rw [show det (of ![e, v, w]) = 0 from ha, zero_mul, zero_add] at hk
      field_simp [hd0]; linear_combination hk, hΦ.eval_smul, (hR L₂ hL2).2, mul_zero]
  · rw [hcomb v hv ha, hΦ.eval_smul, ← eval_restrictPoly, hq0, Polynomial.eval_zero, mul_zero]

private def MatchesAt (S : Finset (PG2 p)) (P : PG2 p) (Φ : P3 p) : Prop :=
  Φ.IsHomogeneous 4 ∧ ∃ (T₁ T₂ : PG2 p) (w : V3 (ZMod p)) (c : ZMod p),
    T₁ ≠ T₂ ∧ (∀ L, L ∈ tangents S P ↔ L = T₁ ∨ L = T₂) ∧ (∑ i, w i * P.rep i ≠ 0) ∧ c ≠ 0 ∧
    ∀ v : V3 (ZMod p), (∑ i, v i * P.rep i = 0) →
      eval v Φ = c * (det (of ![w, v, T₁.rep])) ^ 2 * (det (of ![w, v, T₂.rep])) ^ 2
private lemma matchesAt_of_eq_on {S : Finset (PG2 p)} {P : PG2 p} {Φ Ψ : P3 p}
    (h : MatchesAt S P Φ) (hΨ : Ψ.IsHomogeneous 4)
    (heq : ∀ v, (∑ i, v i * P.rep i = 0) → eval v Ψ = eval v Φ) : MatchesAt S P Ψ := by
  rcases h with ⟨-, T₁, T₂, w, c, hne, htan, hw, hc, hev⟩
  exact ⟨hΨ, T₁, T₂, w, c, hne, htan, hw, hc, fun v hv ↦ (heq v hv).trans (hev v hv)⟩
private lemma matchesAt_C_mul {S : Finset (PG2 p)} {P : PG2 p} {Φ : P3 p} (h : MatchesAt S P Φ)
    {r : ZMod p} (hr : r ≠ 0) : MatchesAt S P (C r * Φ) := by
  rcases h with ⟨hdeg, T₁, T₂, w, c, hne, htan, hw, hc, hev⟩
  exact ⟨hdeg.C_mul r, T₁, T₂, w, r * c, hne, htan, hw, mul_ne_zero hr hc,
    fun v hv ↦ by rw [map_mul, eval_C, hev v hv]; ring⟩
private lemma exists_tangentQuartic_matchesAt {S : Finset (PG2 p)} (hS : IsProjectiveArc S)
    (hcard : S.card = p) {P : PG2 p} (hP : P ∈ S) : ∃ Φ : P3 p, MatchesAt S P Φ := by
  classical
  obtain ⟨T₁, T₂, hne, htan⟩ := card_eq_two.mp
    (by rw [card_tangents_of_isProjectiveArc hS hP, hcard]; omega)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp P.rep_ne_zero; let w : V3 (ZMod p) := Pi.single j 1
  exact ⟨(detPoly w T₁.rep) ^ 2 * (detPoly w T₂.rep) ^ 2,
    ((isHomogeneous_detPoly w T₁.rep).pow 2).mul ((isHomogeneous_detPoly w T₂.rep).pow 2),
    T₁, T₂, w, 1, hne, fun L ↦ by rw [htan, mem_insert, mem_singleton],
    by rw [dot_single_left]; exact hj, one_ne_zero,
    fun v _ ↦ by rw [map_mul, map_pow, map_pow, eval_detPoly_sq, eval_detPoly_sq, one_mul]⟩
private lemma matchesAt_iff_isArcTangentLine {S : Finset (PG2 p)} {P L : PG2 p} {Φ : P3 p}
    (h : MatchesAt S P Φ) (hLP : ∑ i, L.rep i * P.rep i = 0) :
    eval L.rep Φ = 0 ↔ IsArcTangentLine S P L := by
  rcases h with ⟨-, T₁, T₂, w, c, -, htan, hw, hc, hev⟩
  have hT1 := (isArcTangentLine_iff.mp (mem_tangents_iff.mp ((htan T₁).mpr (Or.inl rfl)))).1
  have hT2 := (isArcTangentLine_iff.mp (mem_tangents_iff.mp ((htan T₂).mpr (Or.inr rfl)))).1
  rw [hev L.rep hLP, ← mem_tangents_iff, htan]
  simp only [mul_eq_zero, hc, false_or, sq_eq_zero_iff,
    det_zero_iff_eq_of_dot_zero hw hLP hT1, det_zero_iff_eq_of_dot_zero hw hLP hT2]
private lemma matchesAt_eval_secant_ne_zero {S : Finset (PG2 p)} {P Q : PG2 p} {Φ : P3 p}
    (h : MatchesAt S P Φ) (hQ : Q ∈ S) (hne : Q ≠ P) {v : V3 (ZMod p)} (hv : v ≠ 0)
    (hvP : ∑ i, v i * P.rep i = 0) (hvQ : ∑ i, v i * Q.rep i = 0) : eval v Φ ≠ 0 := by
  let L := mk (ZMod p) v hv; obtain ⟨u, hu⟩ := exists_unit_smul_rep_mk hv
  have hdot : ∀ R : PG2 p, (∑ i, v i * R.rep i = 0) → ∑ i, L.rep i * R.rep i = 0 := fun R hR ↦ by
    rw [show L.rep = u • v from hu, smul_def, dot_smul_left, hR, mul_zero]
  intro hev0
  exact hne ((isArcTangentLine_iff.mp ((matchesAt_iff_isArcTangentLine h (hdot P hvP)).mp (by
    rw [show L.rep = u • v from hu, smul_def, h.1.eval_smul, hev0, mul_zero]))).2 Q hQ
      (hdot Q hvQ))
private lemma matchesAt_eq_scale {S : Finset (PG2 p)} {P : PG2 p} {Φ₁ Φ₂ : P3 p}
    (h1 : MatchesAt S P Φ₁) (h2 : MatchesAt S P Φ₂) :
    ∃ r : ZMod p, r ≠ 0 ∧ ∀ v, (∑ i, v i * P.rep i = 0) → eval v Φ₁ = r * eval v Φ₂ := by
  rcases h1 with ⟨-, T₁, T₂, w₁, c₁, hne1, htan1, hw1, hc1, hev1⟩
  rcases h2 with ⟨-, U₁, U₂, w₂, c₂, -, htan2, hw2, hc2, hev2⟩
  have hT1 := (isArcTangentLine_iff.mp (mem_tangents_iff.mp ((htan1 T₁).mpr (Or.inl rfl)))).1
  have hT2 := (isArcTangentLine_iff.mp (mem_tangents_iff.mp ((htan1 T₂).mpr (Or.inr rfl)))).1
  have hpair : (U₁ = T₁ ∧ U₂ = T₂) ∨ (U₁ = T₂ ∧ U₂ = T₁) := by
    rcases (htan1 U₁).mp ((htan2 U₁).mpr (Or.inl rfl)) with rfl | rfl <;>
      rcases (htan1 U₂).mp ((htan2 U₂).mpr (Or.inr rfl)) with rfl | rfl
    · rcases (htan2 T₂).mp ((htan1 T₂).mpr (Or.inr rfl)) with h | h <;> exact (hne1 h.symm).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases (htan2 T₁).mp ((htan1 T₁).mpr (Or.inl rfl)) with h | h <;> exact (hne1 h).elim
  let s := (∑ i, w₁ i * P.rep i) / (∑ i, w₂ i * P.rep i)
  refine ⟨c₁ / c₂ * s ^ 4,
    mul_ne_zero (div_ne_zero hc1 hc2) (pow_ne_zero 4 (div_ne_zero hw1 hw2)), fun v hv ↦ ?_⟩
  have hd : ∀ {T : V3 (ZMod p)}, (∑ i, T i * P.rep i = 0) →
      det (of ![w₁, v, T]) = s * det (of ![w₂, v, T]) := fun hT ↦ by
    dsimp only [s]; rw [div_mul_eq_mul_div, eq_div_iff hw2]
    linear_combination det_change_base (w₁ := w₁) (w₂ := w₂) hv hT
  rw [hev1 v hv, hev2 v hv, hd hT1, hd hT2]
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp [hc2]
private lemma matchesAt_substPoly [DecidableEq (PG2 p)] (A : GL3 (ZMod p)) {S : Finset (PG2 p)}
    {P : PG2 p} {Φ : P3 p} (h : MatchesAt S P Φ) :
    MatchesAt (S.image (mapProj A)) (mapProj A P) (substPoly A.val.transpose Φ) := by
  rcases h with ⟨hdeg, T₁, T₂, w, c, hne, htan, hw, hc, hev⟩
  have htan' : ∀ L, L ∈ tangents (S.image (mapProj A)) (mapProj A P) ↔
      L = mapProj (dualGL A) T₁ ∨ L = mapProj (dualGL A) T₂ := fun L ↦ by
    rw [mem_tangents_iff, isArcTangentLine_iff, ← mapProj_inv_right (dualGL A) L,
      dot_mapProj_eq_zero_iff]
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      dot_mapProj_eq_zero_iff, (mapProj_injective A).eq_iff, ← isArcTangentLine_iff,
      ← mem_tangents_iff, htan, (mapProj_injective (dualGL A)).eq_iff]
  let D := (dualGL A).val; let w' := D.mulVec w
  obtain ⟨uP, huP⟩ := exists_unit_smul_rep_mk (mulVec_ne_zero A P.rep_ne_zero)
  obtain ⟨u1, hu1⟩ := exists_unit_smul_rep_mk (mulVec_ne_zero (dualGL A) T₁.rep_ne_zero)
  obtain ⟨u2, hu2⟩ := exists_unit_smul_rep_mk (mulVec_ne_zero (dualGL A) T₂.rep_ne_zero)
  have hdetA : D.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero _
  let scale := (u1 : ZMod p) ^ 2 * (u2 : ZMod p) ^ 2 * D.det ^ 4
  refine ⟨isHomogeneous_substPoly _ hdeg, mapProj (dualGL A) T₁, mapProj (dualGL A) T₂, w',
    c / scale, fun e ↦ hne (mapProj_injective _ e), htan', by
      rw [show (mapProj A P).rep = uP • A.val.mulVec P.rep from huP, smul_def, dot_smul_right,
        dot_dualGL_mulVec]; exact mul_ne_zero uP.ne_zero hw,
    div_ne_zero hc (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 u1.ne_zero) (pow_ne_zero 2 u2.ne_zero))
      (pow_ne_zero 4 hdetA)), fun v hv ↦ ?_⟩
  have hv' : ∑ i, (A.val.transpose.mulVec v) i * P.rep i = 0 := by
    rw [dot_transpose_mulVec]; rw [show (mapProj A P).rep = uP • A.val.mulVec P.rep from huP,
      smul_def, dot_smul_right] at hv; exact (mul_eq_zero.mp hv).resolve_left uP.ne_zero
  rw [eval_substPoly, hev _ hv']
  have hdet_tr : ∀ (T : PG2 p) (u : (ZMod p)ˣ), (mapProj (dualGL A) T).rep = u • D.mulVec T.rep →
      det (of ![w', v, (mapProj (dualGL A) T).rep]) =
        (u : ZMod p) * D.det * det (of ![w, A.val.transpose.mulVec v, T.rep]) := fun T u hu ↦ by
    have hvback : v = D.mulVec (A.val.transpose.mulVec v) := by
      rw [mulVec_mulVec, show D * A.val.transpose = 1 by
        change A⁻¹.val.transpose * A.val.transpose = 1; rw [← Matrix.transpose_mul]; simp,
        Matrix.one_mulVec]
    have hmat : of ![w', v, (mapProj (dualGL A) T).rep] =
        of ![w, A.val.transpose.mulVec v, u • T.rep] * D.transpose := by
      ext i j; fin_cases i
      · simp [w', D, mulVec, Matrix.mul_apply, dotProduct, mul_comm]
      · change v j = _; (conv_lhs => rw [hvback])
        simp [mulVec, Matrix.mul_apply, dotProduct, mul_comm]
      · change (mapProj (dualGL A) T).rep j = _
        rw [hu]; simp [D, smul_def, mulVec, Matrix.mul_apply, dotProduct, mul_sum, mul_comm,
          mul_left_comm]
    rw [hmat, Matrix.det_mul, det_transpose,
      show det (of ![w, A.val.transpose.mulVec v, u • T.rep]) =
        (u : ZMod p) * det (of ![w, A.val.transpose.mulVec v, T.rep]) by
        simp only [det_rows_fin3, smul_def, Pi.smul_apply, smul_eq_mul]; ring]; ring
  rw [hdet_tr T₁ u1 hu1, hdet_tr T₂ u2 hu2]; dsimp only [scale]
  field_simp [u1.ne_zero, u2.ne_zero, hdetA]
private lemma single_add_smul_ne_zero {j k : Fin 3} (hjk : j ≠ k) (a : ZMod p) :
    (Pi.single (M := fun _ : Fin 3 ↦ ZMod p) j 1 + (-a) • Pi.single k 1) ≠ 0 := fun h ↦ by
  have hj := congr_fun h j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (M := fun _ : Fin 3 ↦ ZMod p) hjk 1, mul_zero, add_zero] at hj
  exact one_ne_zero hj
private lemma det_sq_single {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : ZMod p) (u : (ZMod p)ˣ) (v : V3 (ZMod p)) :
    (det (of ![Pi.single (M := fun _ : Fin 3 ↦ ZMod p) i 1, v,
      u • (Pi.single j 1 + (-x) • Pi.single k 1)])) ^ 2 =
      (u : ZMod p) ^ 2 * (x * v j + v k) ^ 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim
           | (simp only [det_rows_fin3, smul_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
               Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.single_apply, Fin.reduceEq,
               ↓reduceIte]; ring))
private lemma tangents_coord_pair {S : Finset (PG2 p)} (hS : IsProjectiveArc S) (hcard : S.card = p)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {eI eJ eK : PG2 p} (heI : eI ∈ S) (heJ : eJ ∈ S) (heK : eK ∈ S)
    (hI : ∀ v : V3 (ZMod p), (∑ t, v t * eI.rep t = 0) ↔ v i = 0)
    (hJ : ∀ v : V3 (ZMod p), (∑ t, v t * eJ.rep t = 0) ↔ v j = 0)
    (hK : ∀ v : V3 (ZMod p), (∑ t, v t * eK.rep t = 0) ↔ v k = 0) :
    ∃ a b : ZMod p, a ≠ b ∧ a ≠ 0 ∧ b ≠ 0 ∧
      (∀ L, L ∈ tangents S eI ↔
        L = mk (ZMod p) _ (single_add_smul_ne_zero hjk a) ∨
        L = mk (ZMod p) _ (single_add_smul_ne_zero hjk b)) ∧
      MatchesAt S eI ((C a * X j + X k) ^ 2 * (C b * X j + X k) ^ 2) := by
  classical
  let mkL (a : ZMod p) : PG2 p := mk (ZMod p) _ (single_add_smul_ne_zero hjk a)
  obtain ⟨L₁, L₂, hne, htan⟩ := card_eq_two.mp
    (by rw [card_tangents_of_isProjectiveArc hS heI, hcard]; omega)
  have hmk : ∀ L ∈ tangents S eI, ∃ a : ZMod p, a ≠ 0 ∧ L = mkL a := fun L hL ↦ by
    have hL' := isArcTangentLine_iff.mp (mem_tangents_iff.mp hL)
    have hLj : L.rep j ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by
      simpa using (hJ (Pi.single j 1)).mp (hL'.2 eJ heJ ((hJ L.rep).mpr h0) ▸
        (hI _).mpr (Pi.single_eq_of_ne (M := fun _ : Fin 3 ↦ ZMod p) hij 1)))
    have hLk : L.rep k ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by
      simpa using (hK (Pi.single k 1)).mp (hL'.2 eK heK ((hK L.rep).mpr h0) ▸
        (hI _).mpr (Pi.single_eq_of_ne (M := fun _ : Fin 3 ↦ ZMod p) hik 1)))
    refine ⟨-L.rep k / L.rep j, div_ne_zero (neg_ne_zero.mpr hLk) hLj, ?_⟩
    rw [← mk_rep L, mk_eq_mk_iff]; refine ⟨Units.mk0 (L.rep j) hLj, funext fun t ↦ ?_⟩
    rcases (show t = i ∨ t = j ∨ t = k by simp only [Fin.ext_iff] at hij hik hjk ⊢; omega) with
      rfl | rfl | rfl
    · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, (hI L.rep).mp hL'.1]
    · simp [smul_def, Pi.single_eq_of_ne hjk]
    · simp [smul_def, Pi.single_eq_of_ne hjk.symm, mul_div_cancel₀ _ hLj]
  obtain ⟨a, ha, rfl⟩ := hmk L₁ (htan ▸ mem_insert_self _ _)
  obtain ⟨b, hb, rfl⟩ := hmk L₂ (htan ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨ua, hua⟩ := exists_unit_smul_rep_mk (single_add_smul_ne_zero hjk a)
  obtain ⟨ub, hub⟩ := exists_unit_smul_rep_mk (single_add_smul_ne_zero hjk b)
  have htan' : ∀ L, L ∈ tangents S eI ↔ L = mkL a ∨ L = mkL b :=
    fun L ↦ by rw [htan, mem_insert, mem_singleton]
  refine ⟨a, b, fun h ↦ hne (by rw [h]), ha, hb, htan',
    (((isHomogeneous_X _ j).C_mul a).add (isHomogeneous_X _ k) |>.pow 2).mul
      (((isHomogeneous_X _ j).C_mul b).add (isHomogeneous_X _ k) |>.pow 2),
    mkL a, mkL b, Pi.single i 1, ((ua : ZMod p) * ub)⁻¹ ^ 2, hne, htan',
    fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using (hI _).mp h),
    pow_ne_zero 2 (inv_ne_zero (mul_ne_zero ua.ne_zero ub.ne_zero)), fun v _ ↦ ?_⟩
  simp only [mkL, hua, hub, det_sq_single hij hik hjk, map_mul, map_pow, map_add, eval_C, eval_X]
  field_simp [ua.ne_zero, ub.ne_zero]
private lemma triangle_tangents_e012 {S : Finset (PG2 p)} (hS : IsProjectiveArc S)
    (hcard : S.card = p) (h0 : e0 p ∈ S) (h1 : e1 p ∈ S) (h2 : e2 p ∈ S) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ZMod p, a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₂ ≠ 0 ∧ b₂ ≠ 0 ∧ a₃ ≠ 0 ∧ b₃ ≠ 0 ∧
      (a₁ * b₁) * (a₂ * b₂) * (a₃ * b₃) = -1 ∧
      MatchesAt S (e0 p) ((C a₁ * X 1 + X 2) ^ 2 * (C b₁ * X 1 + X 2) ^ 2) ∧
      MatchesAt S (e1 p) ((X 0 + C a₂ * X 2) ^ 2 * (X 0 + C b₂ * X 2) ^ 2) ∧
      MatchesAt S (e2 p) ((C a₃ * X 0 + X 1) ^ 2 * (C b₃ * X 0 + X 1) ^ 2) := by
  obtain ⟨a₁, b₁, h1_ne, ha1, hb1, ht0, m0⟩ := tangents_coord_pair hS hcard (i := 0) (j := 1)
    (k := 2) (by decide) (by decide) (by decide) h0 h1 h2 dot_e0_iff dot_e1_iff dot_e2_iff
  obtain ⟨a₂, b₂, h2_ne, ha2, hb2, ht1, m1⟩ := tangents_coord_pair hS hcard (i := 1) (j := 2)
    (k := 0) (by decide) (by decide) (by decide) h1 h2 h0 dot_e1_iff dot_e2_iff dot_e0_iff
  obtain ⟨a₃, b₃, h3_ne, ha3, hb3, ht2, m2⟩ := tangents_coord_pair hS hcard (i := 2) (j := 0)
    (k := 1) (by decide) (by decide) (by decide) h2 h0 h1 dot_e2_iff dot_e0_iff dot_e1_iff
  have toT : ∀ {P L : PG2 p} {u v : V3 (ZMod p)} {hu hv}, (∀ L', L' ∈ tangents S P ↔
      L' = mk (ZMod p) u hu ∨ L' = mk (ZMod p) v hv) → (L = mk (ZMod p) u hu ∨ L = mk (ZMod p) v hv)
      → IsArcTangentLine S P L := fun h ht ↦ mem_tangents_iff.mp ((h _).mpr ht)
  have hseg := segre_lemma_of_tangents_card hS hcard h0 h1 h2 h1_ne h2_ne h3_ne
    (toT ht0 (Or.inl (mk_eq_of_eq (funext fun i ↦ by fin_cases i <;> simp))))
    (toT ht0 (Or.inr (mk_eq_of_eq (funext fun i ↦ by fin_cases i <;> simp))))
    (toT ht1 (Or.inl (mk_eq_of_eq (funext fun i ↦ by fin_cases i <;> simp))))
    (toT ht1 (Or.inr (mk_eq_of_eq (funext fun i ↦ by fin_cases i <;> simp))))
    (toT ht2 (Or.inl (mk_eq_of_eq (funext fun i ↦ by fin_cases i <;> simp))))
    (toT ht2 (Or.inr (mk_eq_of_eq (funext fun i ↦ by fin_cases i <;> simp))))
  exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, ha1, hb1, ha2, hb2, ha3, hb3, hseg, m0,
    by rwa [add_comm (C a₂ * X 2), add_comm (C b₂ * X 2)] at m1, m2⟩
private lemma matchesAt_ratio_eq {S : Finset (PG2 p)} (hS : IsProjectiveArc S)
    (hcard : S.card = p) {A B C : PG2 p} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hAB : A ≠ B)
    (hAC : A ≠ C) (hBC : B ≠ C) {Φ fC : P3 p} (mA : MatchesAt S A Φ) (mB : MatchesAt S B Φ)
    (mC : MatchesAt S C fC) {vCA vBC : V3 (ZMod p)} (hvCA_C : ∑ i, vCA i * C.rep i = 0)
    (hvCA_A : ∑ i, vCA i * A.rep i = 0) (hvBC_B : ∑ i, vBC i * B.rep i = 0)
    (hvBC_C : ∑ i, vBC i * C.rep i = 0) :
    eval vCA Φ * eval vBC fC = eval vBC Φ * eval vCA fC := by
  classical
  let vAB := cross3 A.rep B.rep
  suffices hseg : eval vCA Φ * eval vAB Φ * eval vBC fC = eval vAB Φ * eval vBC Φ * eval vCA fC from
    mul_right_cancel₀ (matchesAt_eval_secant_ne_zero mA hB hAB.symm (cross3_rep_ne_zero hAB)
      (dot_cross3_left _ _) (dot_cross3_right _ _)) (by linear_combination hseg)
  obtain ⟨M, hMA, hMB, hMC⟩ := exists_mapProj_basis
    ((isProjectiveArc_iff.mp hS) A hA B hB C hC hAB hAC hBC)
  let S' := S.image (mapProj M); have hS' := (isProjectiveArc_image_mapProj M).mpr hS
  have hc' : S'.card = p := by rw [card_image_of_injective _ (mapProj_injective M), hcard]
  have mA' : MatchesAt S' (e0 p) (substPoly M.val.transpose Φ) := hMA ▸ matchesAt_substPoly M mA
  have mB' : MatchesAt S' (e1 p) (substPoly M.val.transpose Φ) := hMB ▸ matchesAt_substPoly M mB
  have mC' : MatchesAt S' (e2 p) (substPoly M.val.transpose fC) := hMC ▸ matchesAt_substPoly M mC
  let wAB := (dualGL M).val.mulVec vAB; let wBC := (dualGL M).val.mulVec vBC
  let wCA := (dualGL M).val.mulVec vCA
  have hev_tr : ∀ (Ψ : P3 p) (v : V3 (ZMod p)),
      eval ((dualGL M).val.mulVec v) (substPoly M.val.transpose Ψ) = eval v Ψ := fun Ψ v ↦ by
    rw [eval_substPoly, mulVec_mulVec, transpose_mul_dualGL, Matrix.one_mulVec]
  rw [← hev_tr Φ vCA, ← hev_tr Φ vAB, ← hev_tr fC vBC, ← hev_tr Φ vBC, ← hev_tr fC vCA]
  have hdot_tr : ∀ (P : PG2 p) (v : V3 (ZMod p)), (∑ i, v i * P.rep i = 0) →
      ∑ i, ((dualGL M).val.mulVec v) i * (mapProj M P).rep i = 0 := fun P v hv ↦ by
    obtain ⟨u, hu⟩ := exists_unit_smul_rep_mk (mulVec_ne_zero M P.rep_ne_zero)
    rw [show (mapProj M P).rep = u • M.val.mulVec P.rep from hu, smul_def, dot_smul_right,
      dot_dualGL_mulVec, hv, mul_zero]
  change eval wCA _ * eval wAB _ * eval wBC _ = eval wAB _ * eval wBC _ * eval wCA _
  rw [show wAB = wAB 2 • ![0, 0, 1] from funext fun i ↦ by fin_cases i <;>
        simp [(dot_e0_iff wAB).mp (hMA ▸ hdot_tr A vAB (dot_cross3_left _ _)),
          (dot_e1_iff wAB).mp (hMB ▸ hdot_tr B vAB (dot_cross3_right _ _))],
    show wBC = wBC 0 • ![1, 0, 0] from funext fun i ↦ by fin_cases i <;>
        simp [(dot_e1_iff wBC).mp (hMB ▸ hdot_tr B vBC hvBC_B),
          (dot_e2_iff wBC).mp (hMC ▸ hdot_tr C vBC hvBC_C)],
    show wCA = wCA 1 • ![0, 1, 0] from funext fun i ↦ by fin_cases i <;>
        simp [(dot_e0_iff wCA).mp (hMA ▸ hdot_tr A vCA hvCA_A),
          (dot_e2_iff wCA).mp (hMC ▸ hdot_tr C vCA hvCA_C)]]
  simp only [mA'.1.eval_smul, mC'.1.eval_smul]
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, -, -, -, -, -, -, hseg, mF0, mF1, mF2⟩ := triangle_tangents_e012
    hS' hc' (hMA ▸ mem_image_of_mem _ hA) (hMB ▸ mem_image_of_mem _ hB)
      (hMC ▸ mem_image_of_mem _ hC)
  obtain ⟨r0, -, hr0⟩ := matchesAt_eq_scale mA' mF0
  obtain ⟨r1, -, hr1⟩ := matchesAt_eq_scale mB' mF1
  obtain ⟨r2, -, hr2⟩ := matchesAt_eq_scale mC' mF2
  conv_lhs => rw [hr0 ![0, 1, 0] ((dot_e0_iff _).mpr rfl), hr1 ![0, 0, 1] ((dot_e1_iff _).mpr rfl),
    hr2 ![1, 0, 0] ((dot_e2_iff _).mpr rfl)]
  conv_rhs => rw [hr0 ![0, 0, 1] ((dot_e0_iff _).mpr rfl), hr1 ![1, 0, 0] ((dot_e1_iff _).mpr rfl),
    hr2 ![0, 1, 0] ((dot_e2_iff _).mpr rfl)]
  simp only [map_mul, map_pow, map_add, eval_C, eval_X, cons_val_zero, cons_val_one, cons_val_two,
    head_cons, tail_cons]
  linear_combination (wCA 1 ^ 4 * wAB 2 ^ 4 * wBC 0 ^ 4 * r0 * r1 * r2) *
    (by rw [hseg]; ring : ((a₁ * b₁) * (a₂ * b₂) * (a₃ * b₃)) ^ 2 = 1)
private lemma exists_matchesAt_e012 {S : Finset (PG2 p)} (hS : IsProjectiveArc S)
    (hcard : S.card = p) (h0 : e0 p ∈ S) (h1 : e1 p ∈ S) (h2 : e2 p ∈ S) :
    ∃ Φ : P3 p, MatchesAt S (e0 p) Φ ∧ MatchesAt S (e1 p) Φ ∧ MatchesAt S (e2 p) Φ := by
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, ha1, hb1, ha2, hb2, -, -, hseg, m0, m1, m2⟩ :=
    triangle_tangents_e012 hS hcard h0 h1 h2
  let k1 : ZMod p := (a₂ * b₂)⁻¹ ^ 2; let k2 : ZMod p := (a₁ * b₁) ^ 2
  let Φ : P3 p := (C a₁ * X 1 + X 2) ^ 2 * (C b₁ * X 1 + X 2) ^ 2 +
    C k1 * ((X 0 + C a₂ * X 2) ^ 2 * (X 0 + C b₂ * X 2) ^ 2) +
    C k2 * ((C a₃ * X 0 + X 1) ^ 2 * (C b₃ * X 0 + X 1) ^ 2) -
    C k1 * X 0 ^ 4 - C k2 * X 1 ^ 4 - X 2 ^ 4
  have hΦ : Φ.IsHomogeneous 4 := ((((m0.1.add (m1.1.C_mul k1)).add (m2.1.C_mul k2)).sub
      ((isHomogeneous_X _ 0).pow 4 |>.C_mul k1)).sub
      ((isHomogeneous_X _ 1).pow 4 |>.C_mul k2)).sub ((isHomogeneous_X _ 2).pow 4)
  have hsq : k2 * (a₃ * b₃) ^ 2 = k1 := by
    dsimp only [k1, k2]; field_simp [ha2, hb2]
    linear_combination (by rw [hseg]; ring : ((a₁ * b₁) * (a₂ * b₂) * (a₃ * b₃)) ^ 2 = 1)
  exact ⟨Φ, matchesAt_of_eq_on m0 hΦ fun v hv ↦ by
      simp only [Φ, map_sub, map_add, map_mul, map_pow, eval_C, eval_X, (dot_e0_iff v).mp hv]
      dsimp only [k1, k2]; field_simp [ha2, hb2]; ring,
    matchesAt_of_eq_on (matchesAt_C_mul m1 (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero ha2 hb2)))) hΦ
      fun v hv ↦ by
        simp only [Φ, map_sub, map_add, map_mul, map_pow, eval_C, eval_X, (dot_e1_iff v).mp hv]
        linear_combination v 0 ^ 4 * hsq,
    matchesAt_of_eq_on (matchesAt_C_mul m2 (pow_ne_zero 2 (mul_ne_zero ha1 hb1))) hΦ fun v hv ↦ by
      simp only [Φ, map_sub, map_add, map_mul, map_pow, eval_C, eval_X, (dot_e2_iff v).mp hv]
      dsimp only [k1, k2]; ring⟩
private lemma exists_matchesAt_five (hp5 : 5 ≤ p) {S : Finset (PG2 p)} (hS : IsProjectiveArc S)
    (hcard : S.card = p) {P₁ P₂ P₃ P₄ P₅ : PG2 p} (h1 : P₁ ∈ S) (h2 : P₂ ∈ S) (h3 : P₃ ∈ S)
    (h4 : P₄ ∈ S) (h5 : P₅ ∈ S) (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h14 : P₁ ≠ P₄) (h15 : P₁ ≠ P₅)
    (h23 : P₂ ≠ P₃) (h24 : P₂ ≠ P₄) (h25 : P₂ ≠ P₅) (h34 : P₃ ≠ P₄) (h35 : P₃ ≠ P₅)
    (h45 : P₄ ≠ P₅) :
    ∃ Φ : P3 p, MatchesAt S P₁ Φ ∧ MatchesAt S P₂ Φ ∧ MatchesAt S P₃ Φ ∧ MatchesAt S P₄ Φ ∧
      MatchesAt S P₅ Φ := by
  classical
  have hS' := isProjectiveArc_iff.mp hS
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := exists_mapProj_frame4 (hS' P₁ h1 P₂ h2 P₃ h3 h12 h13 h23)
    (hS' P₂ h2 P₃ h3 P₄ h4 h23 h24 h34) (hS' P₁ h1 P₃ h3 P₄ h4 h13 h14 h34)
    (hS' P₁ h1 P₂ h2 P₄ h4 h12 h14 h24)
  let T := S.image (mapProj A); let Q := mapProj A P₅
  have hT := (isProjectiveArc_image_mapProj A).mpr hS
  have hcT : T.card = p := by rw [card_image_of_injective _ (mapProj_injective A), hcard]
  have he0 : e0 p ∈ T := hA1 ▸ mem_image_of_mem _ h1; have he1 : e1 p ∈ T :=
    hA2 ▸ mem_image_of_mem _ h2
  have he2 : e2 p ∈ T := hA3 ▸ mem_image_of_mem _ h3; have he4 : e111 p ∈ T :=
    hA4 ▸ mem_image_of_mem _ h4
  have hQ : Q ∈ T := mem_image_of_mem _ h5
  have hne : ∀ {X Y : PG2 p}, X ≠ Y → mapProj A X ≠ mapProj A Y :=
    fun h e ↦ h (mapProj_injective A e)
  have hD_van : ∀ {R P : PG2 p} {Φ f : P3 p} {u0 v : V3 (ZMod p)}, R ∈ T → P ∈ T → e0 p ≠ P →
      e0 p ≠ R → P ≠ R → MatchesAt T (e0 p) Φ → MatchesAt T P Φ → MatchesAt T R f →
      eval u0 f ≠ 0 → (∑ i, u0 i * R.rep i = 0) → (∑ i, u0 i * (e0 p).rep i = 0) →
      (∑ i, v i * P.rep i = 0) → (∑ i, v i * R.rep i = 0) →
      eval v (C (eval u0 Φ / eval u0 f) * f - Φ) = 0 :=
    fun hR hP h0P h0R hPR m0 mP mf hnz huR hu0 hvP hvR ↦ by
      have hr := matchesAt_ratio_eq hT hcT he0 hP hR h0P h0R hPR m0 mP mf huR hu0 hvP hvR
      simp only [map_sub, map_mul, eval_C]; field_simp [hnz]; linear_combination hr
  obtain ⟨Φ₀, m0, m1, m2⟩ := exists_matchesAt_e012 hT hcT he0 he1 he2
  obtain ⟨f4, mf4⟩ := exists_tangentQuartic_matchesAt hT hcT he4
  have hnz0 := matchesAt_eval_secant_ne_zero m0 he4 (hA1 ▸ hA4 ▸ hne h14).symm (v := ![0, 1, -1])
    (by simp) ((dot_e0_iff _).mpr rfl) ((dot_e111_iff _).mpr (by simp))
  have hnz4 := matchesAt_eval_secant_ne_zero mf4 he0 (hA1 ▸ hA4 ▸ hne h14) (v := ![0, 1, -1])
    (by simp) ((dot_e111_iff _).mpr (by simp)) ((dot_e0_iff _).mpr rfl)
  let D4 := C (eval ![0, 1, -1] Φ₀ / eval ![0, 1, -1] f4) * f4 - Φ₀
  have hD4 : D4.IsHomogeneous 4 := (mf4.1.C_mul _).sub m0.1
  have hD4_0 : eval ![0, 1, -1] D4 = 0 := by simp [D4, div_mul_cancel₀ _ hnz4]
  have hD4_1 : eval ![1, 0, -1] D4 = 0 := hD_van he4 he1 (hA1 ▸ hA2 ▸ hne h12) (hA1 ▸ hA4 ▸ hne h14)
    (hA2 ▸ hA4 ▸ hne h24) m0 m1 mf4 hnz4 ((dot_e111_iff _).mpr (by simp)) ((dot_e0_iff _).mpr rfl)
    ((dot_e1_iff _).mpr rfl) ((dot_e111_iff _).mpr (by simp))
  have hD4_2 : eval ![1, -1, 0] D4 = 0 := hD_van he4 he2 (hA1 ▸ hA3 ▸ hne h13) (hA1 ▸ hA4 ▸ hne h14)
    (hA3 ▸ hA4 ▸ hne h34) m0 m2 mf4 hnz4 ((dot_e111_iff _).mpr (by simp)) ((dot_e0_iff _).mpr rfl)
    ((dot_e2_iff _).mpr rfl) ((dot_e111_iff _).mpr (by simp))
  let q4 := restrictPoly D4 ![1, 0, -1] ![0, 1, -1]
  have hq4_eq : ∀ t : ZMod p, q4.eval t =
    q4.coeff 1 * t + q4.coeff 2 * t ^ 2 + q4.coeff 3 * t ^ 3 :=
    fun t ↦ by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (restrictPoly_deg_le_three hD4 hD4_0)
        (by omega : 3 < 4))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_restrictPoly,
        show eval (![1, 0, -1] + (0 : ZMod p) • ![0, 1, -1]) D4 = 0 by simpa using hD4_1]; ring
  have hq4_2 : q4.coeff 2 = q4.coeff 1 + q4.coeff 3 := by
    have h := hq4_eq (-1); rw [eval_restrictPoly, show (![1, 0, -1] : V3 (ZMod p)) +
      (-1 : ZMod p) • ![0, 1, -1] = ![1, -1, 0] by ext i; fin_cases i <;> simp, hD4_2] at h
    linear_combination -h
  have hX : ∀ i : Fin 3, (X i : P3 p).IsHomogeneous 1 := isHomogeneous_X (ZMod p)
  let corr : P3 p := X 0 * X 1 * X 2 * (C (-q4.coeff 1) * X 0 - C (q4.coeff 3) * X 1)
  let Φ₄ := Φ₀ + corr
  have hΦ₄ : Φ₄.IsHomogeneous 4 :=
    m0.1.add ((((hX 0).mul (hX 1)).mul (hX 2)).mul (((hX 0).C_mul _).sub ((hX 1).C_mul _)))
  have m40 := matchesAt_of_eq_on m0 hΦ₄ fun v hv ↦ by simp [Φ₄, corr, (dot_e0_iff v).mp hv]
  have m41 := matchesAt_of_eq_on m1 hΦ₄ fun v hv ↦ by simp [Φ₄, corr, (dot_e1_iff v).mp hv]
  have m42 := matchesAt_of_eq_on m2 hΦ₄ fun v hv ↦ by simp [Φ₄, corr, (dot_e2_iff v).mp hv]
  have m44 : MatchesAt T (e111 p) Φ₄ :=
    matchesAt_of_eq_on (matchesAt_C_mul mf4 (div_ne_zero hnz0 hnz4)) hΦ₄ fun v hv ↦ by
      have hv2 : v 2 = -(v 0 + v 1) := by linear_combination (dot_e111_iff v).mp hv
      suffices h : eval v D4 = eval v corr by
        simp only [D4, map_sub] at h; rw [map_add]; linear_combination -h
      by_cases hs : v 0 = 0
      · rw [show v = v 1 • ![0, 1, -1] from funext fun i ↦ by fin_cases i <;> simp [hs, hv2],
          hD4.eval_smul, hD4_0, mul_zero]; simp [corr]
      · have hv_eq : v = v 0 • ((![1, 0, -1] : V3 (ZMod p)) + (v 1 / v 0) • ![0, 1, -1]) :=
          funext fun i ↦ by fin_cases i <;> simp [mul_div_cancel₀ _ hs, hv2]; field_simp [hs]; ring
        rw [hv_eq, hD4.eval_smul, ← eval_restrictPoly, hq4_eq, hq4_2, ← hv_eq]
        simp only [corr, map_mul, map_sub, eval_C, eval_X, hv2]; field_simp [hs]; ring
  have hdetQ : ∀ {u v : V3 (ZMod p)} (hu : u ≠ 0) (hv : v ≠ 0) {X Y : PG2 p}, X ∈ S → Y ∈ S →
      X ≠ Y → X ≠ P₅ → Y ≠ P₅ → mapProj A X = mk (ZMod p) u hu → mapProj A Y = mk (ZMod p) v hv →
      det (of ![u, v, Q.rep]) ≠ 0 := fun {_ _} hu hv {_ _} hX hY hXY hX5 hY5 hAX hAY ↦ by
    have hd := (isProjectiveArc_iff.mp hT) _ (hAX ▸ mem_image_of_mem _ hX) _
      (hAY ▸ mem_image_of_mem _ hY) _ hQ (hAX ▸ hAY ▸ hne hXY) (hAX ▸ hne hX5) (hAY ▸ hne hY5)
    rwa [← mk_rep Q, det_mk_ne_zero_iff] at hd
  have hQ0 : Q.rep 0 ≠ 0 := by
    simpa [det_rows_fin3] using hdetQ (by simp) (by simp) h2 h3 h23 h25 h35 hA2 hA3
  have hQ1 : Q.rep 1 ≠ 0 := by
    simpa [det_rows_fin3] using hdetQ (by simp) (by simp) h1 h3 h13 h15 h35 hA1 hA3
  have hQ2 : Q.rep 2 ≠ 0 := by
    simpa [det_rows_fin3] using hdetQ (by simp) (by simp) h1 h2 h12 h15 h25 hA1 hA2
  have hQ12 : Q.rep 1 ≠ Q.rep 2 :=
    fun h ↦ hdetQ (by simp) (by simp) h1 h4 h14 h15 h45 hA1 hA4 (by simp [det_rows_fin3, h])
  have hQ02 : Q.rep 0 ≠ Q.rep 2 :=
    fun h ↦ hdetQ (by simp) (by simp) h2 h4 h24 h25 h45 hA2 hA4 (by simp [det_rows_fin3, h])
  have hQ01 : Q.rep 0 ≠ Q.rep 1 :=
    fun h ↦ hdetQ (by simp) (by simp) h3 h4 h34 h35 h45 hA3 hA4 (by simp [det_rows_fin3, h])
  obtain ⟨fQ, mfQ⟩ := exists_tangentQuartic_matchesAt hT hcT hQ
  let u1 : V3 (ZMod p) := ![0, -Q.rep 2, Q.rep 1]; let u2 : V3 (ZMod p) := ![-Q.rep 2, 0, Q.rep 0]
  have hu1Q : ∑ i, u1 i * Q.rep i = 0 := by simp [u1, sum_univ_three]; ring
  have hu2Q : ∑ i, u2 i * Q.rep i = 0 := by simp [u2, sum_univ_three]; ring
  have hu1ne : u1 ≠ 0 := fun h ↦ hQ2 (by simpa [u1] using congr_fun h 1)
  have hnz4' := matchesAt_eval_secant_ne_zero m40 hQ (hA1 ▸ hne h15).symm hu1ne
    ((dot_e0_iff _).mpr rfl) hu1Q
  have hnzQ := matchesAt_eval_secant_ne_zero mfQ he0 (hA1 ▸ hne h15) hu1ne hu1Q
    ((dot_e0_iff _).mpr rfl)
  let D := C (eval u1 Φ₄ / eval u1 fQ) * fQ - Φ₄
  have hD : D.IsHomogeneous 4 := (mfQ.1.C_mul _).sub hΦ₄
  have hD0 : eval u1 D = 0 := by simp [D, div_mul_cancel₀ _ hnzQ]
  let r2 := -Q.rep 1 / Q.rep 0; let r3 := (Q.rep 2 - Q.rep 1) / (Q.rep 0 - Q.rep 2)
  have hD1 : eval u2 D = 0 := hD_van hQ he1 (hA1 ▸ hA2 ▸ hne h12) (hA1 ▸ hne h15) (hA2 ▸ hne h25)
    m40 m41 mfQ hnzQ hu1Q ((dot_e0_iff _).mpr rfl) ((dot_e1_iff _).mpr rfl) hu2Q
  have hD2 : eval (u1 + r2 • u2) D = 0 := hD_van hQ he2 (hA1 ▸ hA3 ▸ hne h13) (hA1 ▸ hne h15)
    (hA3 ▸ hne h35) m40 m42 mfQ hnzQ hu1Q ((dot_e0_iff _).mpr rfl)
    ((dot_e2_iff _).mpr (by simp [u1, u2, r2, div_mul_cancel₀ _ hQ0]))
    (by simp [u1, u2, sum_univ_three]; ring)
  have hD3 : eval (u1 + r3 • u2) D = 0 := hD_van hQ he4 (hA1 ▸ hA4 ▸ hne h14) (hA1 ▸ hne h15)
    (hA4 ▸ hne h45) m40 m44 mfQ hnzQ hu1Q ((dot_e0_iff _).mpr rfl)
    ((dot_e111_iff _).mpr (by simp only [u1, u2, r3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
                              field_simp [sub_ne_zero.mpr hQ02]; ring))
    (by simp [u1, u2, sum_univ_three]; ring)
  obtain ⟨t0, -, ht0⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0, r2, r3} : Finset (ZMod p)).card < (univ : Finset (ZMod p)).card by
      rw [card_univ, ZMod.card]; have : ({0, r2, r3} : Finset (ZMod p)).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))); omega)
  simp only [mem_insert, mem_singleton, not_or] at ht0
  let G : P3 p := X 0 * X 1 * X 2 * (X 0 + X 1 + X 2)
  have hG : G.IsHomogeneous 4 :=
    (((hX 0).mul (hX 1)).mul (hX 2)).mul (((hX 0).add (hX 1)).add (hX 2))
  have hGt0 : eval (u1 + t0 • u2) G ≠ 0 := by
    simp only [G, u1, u2, map_mul, map_add, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, zero_add, mul_zero, add_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht0.1 (neg_ne_zero.mpr hQ2))
      (neg_ne_zero.mpr hQ2))
        (fun h ↦ ht0.2.1 (by dsimp only [r2]; rw [eq_div_iff hQ0]; linear_combination h)))
      (fun h ↦ ht0.2.2 (by
        dsimp only [r3]; rw [eq_div_iff (sub_ne_zero.mpr hQ02)]; linear_combination h))
  let c := eval (u1 + t0 • u2) D / eval (u1 + t0 • u2) G; let E := D - C c * G
  have hE : E.IsHomogeneous 4 := hD.sub (hG.C_mul c); have hE_u2 : eval u2 E = 0 := by
    simp [E, G, u2, hD1]
  have hq0 : restrictPoly E u1 u2 = 0 :=
    poly_eq_zero_of_card_roots_gt (restrictPoly_deg_le_three hE hE_u2) (R := {0, r2, r3, t0}) (by
      have hr23 : r2 ≠ r3 := fun h ↦ hQ01 (by
        dsimp only [r2, r3] at h; rw [div_eq_div_iff hQ0 (sub_ne_zero.mpr hQ02)] at h
        exact (mul_eq_zero.mp (by linear_combination -h :
          (Q.rep 0 - Q.rep 1) * Q.rep 2 = 0)).resolve_right hQ2 |> sub_eq_zero.mp)
      rw [card_insert_of_notMem (by simp [r2, r3, (div_ne_zero (neg_ne_zero.mpr hQ1) hQ0).symm,
          (div_ne_zero (sub_ne_zero.mpr hQ12.symm) (sub_ne_zero.mpr hQ02)).symm, Ne.symm ht0.1]),
        card_insert_of_notMem (by simp [hr23, Ne.symm ht0.2.1]),
        card_insert_of_notMem (by simp [Ne.symm ht0.2.2]), card_singleton]; omega)
    fun r hr ↦ by
      simp only [mem_insert, mem_singleton] at hr; rw [eval_restrictPoly]
      rcases hr with rfl | rfl | rfl | rfl
      · simp [E, G, u1, hD0]
      · simp only [E, G, map_sub, map_mul, map_add, eval_C, eval_X, hD2, u1, u2, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, cons_val_two, head_cons, tail_cons, r2,
            div_mul_cancel₀ _ hQ0]; ring
      · simp only [E, G, map_sub, map_mul, map_add, eval_C, eval_X, hD3, u1, u2, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val_two, head_cons,
          tail_cons, r3]; field_simp [sub_ne_zero.mpr hQ02]; ring
      · simp [E, c, div_mul_cancel₀ _ hGt0]
  let Φ₅ := Φ₄ + C c * G; have hΦ₅ : Φ₅.IsHomogeneous 4 := hΦ₄.add (hG.C_mul c)
  have mΦQ : MatchesAt T Q Φ₅ :=
    matchesAt_of_eq_on (matchesAt_C_mul mfQ (div_ne_zero hnz4' hnzQ)) hΦ₅ fun v hv ↦ by
      simp only [sum_univ_three] at hv
      suffices hE0 : eval v E = 0 by
        simp only [E, D, map_sub, map_mul, eval_C] at hE0
        simp only [Φ₅, map_add, map_mul, eval_C]; linear_combination -hE0
      by_cases hv1 : v 1 = 0
      · rw [show v = (-v 0 / Q.rep 2) • u2 from funext fun i ↦ by
            fin_cases i <;> simp [u2, hv1] <;> field_simp [hQ2]
            linear_combination hv - Q.rep 1 * hv1, hE.eval_smul, hE_u2, mul_zero]
      · rw [show v = (-v 1 / Q.rep 2) • (u1 + (v 0 / v 1) • u2) from funext fun i ↦ by
            fin_cases i <;> simp [u1, u2] <;> field_simp [hv1, hQ2]; linear_combination hv,
          hE.eval_smul, ← eval_restrictPoly, hq0, Polynomial.eval_zero, mul_zero]
  have pull : ∀ {X Y : PG2 p}, mapProj A X = Y → MatchesAt T Y Φ₅ →
      MatchesAt S X (substPoly A⁻¹.val.transpose Φ₅) := fun hXY mY ↦ by
    have h := matchesAt_substPoly A⁻¹ mY
    rwa [show T.image (mapProj A⁻¹) = S by ext R; simp [T, mem_image, mapProj_inv], ← hXY,
      mapProj_inv] at h
  exact ⟨substPoly A⁻¹.val.transpose Φ₅,
    pull hA1 (matchesAt_of_eq_on m40 hΦ₅ fun v hv ↦ by simp [Φ₅, G, (dot_e0_iff v).mp hv]),
    pull hA2 (matchesAt_of_eq_on m41 hΦ₅ fun v hv ↦ by simp [Φ₅, G, (dot_e1_iff v).mp hv]),
    pull hA3 (matchesAt_of_eq_on m42 hΦ₅ fun v hv ↦ by simp [Φ₅, G, (dot_e2_iff v).mp hv]),
    pull hA4 (matchesAt_of_eq_on m44 hΦ₅ fun v hv ↦ by simp [Φ₅, G, (dot_e111_iff v).mp hv]),
    pull rfl mΦQ⟩
private lemma exists_matchesAt_all (hp7 : 7 ≤ p) {S : Finset (PG2 p)} (hS : IsProjectiveArc S)
    (hcard : S.card = p) : ∃ Φ : P3 p, ∀ P ∈ S, MatchesAt S P Φ := by
  classical
  have hp5 : 5 ≤ p := by omega
  obtain ⟨P₁, h1⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨P₂, h2e⟩ := card_pos.mp (by rw [card_erase_of_mem h1]; omega)
  obtain ⟨P₃, h3e⟩ := card_pos.mp (by rw [card_erase_of_mem h2e, card_erase_of_mem h1]; omega)
  obtain ⟨P₄, h4e⟩ := card_pos.mp
    (by rw [card_erase_of_mem h3e, card_erase_of_mem h2e, card_erase_of_mem h1]; omega)
  obtain ⟨P₅, h5e⟩ := card_pos.mp (by rw [card_erase_of_mem h4e, card_erase_of_mem h3e,
    card_erase_of_mem h2e, card_erase_of_mem h1]; omega)
  simp only [mem_erase] at h2e h3e h4e h5e
  rcases h2e with ⟨h21, h2⟩; rcases h3e with ⟨h32, h31, h3⟩
  rcases h4e with ⟨h43, h42, h41, h4⟩; rcases h5e with ⟨h54, h53, h52, h51, h5⟩
  let v12 := cross3 P₁.rep P₂.rep
  have hnorm5 : ∀ {A B : PG2 p}, A ∈ S → B ∈ S → P₁ ≠ A → P₂ ≠ A → P₃ ≠ A → P₁ ≠ B → P₂ ≠ B →
      P₃ ≠ B → A ≠ B → ∃ Ψ : P3 p, eval v12 Ψ = 1 ∧ MatchesAt S P₁ Ψ ∧ MatchesAt S P₂ Ψ ∧
        MatchesAt S P₃ Ψ ∧ MatchesAt S A Ψ ∧ MatchesAt S B Ψ :=
    fun hA hB h1A h2A h3A h1B h2B h3B hAB ↦ by
      obtain ⟨Ψ₀, a1, a2, a3, aA, aB⟩ := exists_matchesAt_five hp5 hS hcard h1 h2 h3 hA hB
        h21.symm h31.symm h1A h1B h32.symm h2A h2B h3A h3B hAB
      have hnz := matchesAt_eval_secant_ne_zero a1 h2 h21 (cross3_rep_ne_zero h21.symm)
        (dot_cross3_left _ _) (dot_cross3_right _ _)
      have hc := inv_ne_zero hnz
      exact ⟨C (eval v12 Ψ₀)⁻¹ * Ψ₀, by rw [map_mul, eval_C, inv_mul_cancel₀ hnz],
        matchesAt_C_mul a1 hc, matchesAt_C_mul a2 hc, matchesAt_C_mul a3 hc,
        matchesAt_C_mul aA hc, matchesAt_C_mul aB hc⟩
  obtain ⟨Φ, hv12_0, m1, m2, m3, m4, m5⟩ :=
    hnorm5 h4 h5 h41.symm h42.symm h43.symm h51.symm h52.symm h53.symm h54.symm
  have hdiff4 : ∀ {Q : PG2 p}, Q ∈ S → P₁ ≠ Q → P₂ ≠ Q → P₃ ≠ Q → ∀ {Ψ₁ Ψ₂ : P3 p},
      (MatchesAt S P₁ Ψ₁ ∧ MatchesAt S P₂ Ψ₁ ∧ MatchesAt S P₃ Ψ₁ ∧ MatchesAt S Q Ψ₁) →
      (MatchesAt S P₁ Ψ₂ ∧ MatchesAt S P₂ Ψ₂ ∧ MatchesAt S P₃ Ψ₂ ∧ MatchesAt S Q Ψ₂) →
      eval v12 Ψ₁ = 1 → eval v12 Ψ₂ = 1 →
      ∃ c : ZMod p, Ψ₁ - Ψ₂ = C c * (lineForm P₁ * lineForm P₂ * lineForm P₃ * lineForm Q) := by
    rintro Q hQ h1Q h2Q h3Q Ψ₁ Ψ₂ ⟨a1, a2, a3, aQ⟩ ⟨b1, b2, b3, bQ⟩ hv1 hv2
    have heq_on : ∀ {R U : PG2 p}, U ∈ S → R ≠ U → MatchesAt S R Ψ₁ → MatchesAt S R Ψ₂ →
        eval (cross3 R.rep U.rep) Ψ₁ = eval (cross3 R.rep U.rep) Ψ₂ →
        ∀ v, (∑ i, v i * R.rep i = 0) → eval v (Ψ₁ - Ψ₂) = 0 := fun hU hRU mR1 mR2 hpt v hv ↦ by
      obtain ⟨r, -, hr⟩ := matchesAt_eq_scale mR1 mR2
      have hnz := matchesAt_eval_secant_ne_zero mR2 hU hRU.symm (cross3_rep_ne_zero hRU)
        (dot_cross3_left _ _) (dot_cross3_right _ _)
      have hr1 : r = 1 := mul_right_cancel₀ hnz (by rw [one_mul, ← hr _ (dot_cross3_left _ _), hpt])
      rw [map_sub, hr v hv, hr1, one_mul, sub_self]
    have hz1 := heq_on h2 h21.symm a1 b1 (hv1.trans hv2.symm); have hS' := isProjectiveArc_iff.mp hS
    exact zero_on_four_lines_eq_mul hp5 (a1.1.sub b1.1)
      (hS' P₁ h1 P₂ h2 P₃ h3 h21.symm h31.symm h32.symm) (hS' P₂ h2 P₃ h3 Q hQ h32.symm h2Q h3Q)
      (hS' P₁ h1 P₃ h3 Q hQ h31.symm h1Q h3Q) (hS' P₁ h1 P₂ h2 Q hQ h21.symm h1Q h2Q) hz1
      (heq_on h1 h21 a2 b2 (by rw [show cross3 P₂.rep P₁.rep = (-1 : ZMod p) • v12 by
        ext i; fin_cases i <;> simp [cross3, v12] <;> ring, a2.1.eval_smul, b2.1.eval_smul, hv1,
          hv2]))
      (heq_on h1 h31 a3 b3 (by simpa [map_sub, sub_eq_zero] using hz1 _ (dot_cross3_right _ _)))
      (heq_on h1 h1Q.symm aQ bQ (by
        simpa [map_sub, sub_eq_zero] using hz1 _ (dot_cross3_right _ _)))
  refine ⟨Φ, fun P₆ h6 ↦ ?_⟩
  by_cases h61 : P₆ = P₁; · exact h61 ▸ m1
  by_cases h62 : P₆ = P₂; · exact h62 ▸ m2
  by_cases h63 : P₆ = P₃; · exact h63 ▸ m3
  by_cases h64 : P₆ = P₄; · exact h64 ▸ m4
  by_cases h65 : P₆ = P₅; · exact h65 ▸ m5
  obtain ⟨Ψ46, hv12_46, n1, n2, n3, n4, n6⟩ :=
    hnorm5 h4 h6 h41.symm h42.symm h43.symm (Ne.symm h61) (Ne.symm h62) (Ne.symm h63) (Ne.symm h64)
  obtain ⟨Ψ56, hv12_56, k1, k2, k3, k5, k6⟩ :=
    hnorm5 h5 h6 h51.symm h52.symm h53.symm (Ne.symm h61) (Ne.symm h62) (Ne.symm h63) (Ne.symm h65)
  obtain ⟨d56, hd56⟩ :=
    hdiff4 h4 h41.symm h42.symm h43.symm ⟨m1, m2, m3, m4⟩ ⟨n1, n2, n3, n4⟩ hv12_0 hv12_46
  obtain ⟨d46, hd46⟩ :=
    hdiff4 h5 h51.symm h52.symm h53.symm ⟨m1, m2, m3, m5⟩ ⟨k1, k2, k3, k5⟩ hv12_0 hv12_56
  obtain ⟨d45, hd45⟩ := hdiff4 h6 (Ne.symm h61) (Ne.symm h62) (Ne.symm h63) ⟨n1, n2, n3, n6⟩
    ⟨k1, k2, k3, k6⟩ hv12_46 hv12_56
  have hlin0 : C d56 * lineForm P₄ - C d46 * lineForm P₅ + C d45 * lineForm P₆ = 0 :=
    (mul_eq_zero.mp (show (lineForm P₁ * lineForm P₂ * lineForm P₃) * _ = 0 by
      linear_combination -hd56 - hd45 + hd46)).resolve_left (mul_ne_zero
        (mul_ne_zero (lineForm_ne_zero P₁) (lineForm_ne_zero P₂)) (lineForm_ne_zero P₃))
  have hvec0 : vecMul ![d56, -d46, d45] (of ![P₄.rep, P₅.rep, P₆.rep]) = 0 := by
    ext j; have h := congr_arg (eval (Pi.single (M := fun _ : Fin 3 ↦ ZMod p) j 1)) hlin0
    simp only [map_add, map_sub, map_mul, eval_C, eval_lineForm, map_zero, dot_single_left] at h
    simp only [vecMul, dotProduct, sum_univ_three, Matrix.of_apply, cons_val_zero, cons_val_one,
      cons_val_two, head_cons, tail_cons, Pi.zero_apply]; linear_combination h
  have hd56_0 : d56 = 0 := by
    have hd : (of ![P₄.rep, P₅.rep, P₆.rep]).transpose.det ≠ 0 := by
      rw [det_transpose]; exact (isProjectiveArc_iff.mp hS) P₄ h4 P₅ h5 P₆ h6 h54.symm
        (Ne.symm h64) (Ne.symm h65)
    have h0 := congr_fun (eq_zero_of_det_mulVec hd (by rwa [Matrix.mulVec_transpose])) 0
    simpa only [cons_val_zero, Pi.zero_apply] using h0
  rwa [show Φ = Ψ46 from sub_eq_zero.mp (by rw [hd56, hd56_0, map_zero, zero_mul])]
end ZModHelpers

/-- Every `p`-arc in `PG(2, p)` for a prime `p ≥ 5` extends to a `(p + 1)`-arc. -/
theorem exists_extend_isProjectiveArc_card {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    [DecidableEq (ℙ (ZMod p) (Fin 3 → ZMod p))] {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))}
    (hS : IsProjectiveArc S) (hcard : S.card = p) :
    ∃ Q ∉ S, IsProjectiveArc (insert Q S) := by
  classical
  by_cases hp_eq5 : p = 5; · exact exists_extend_isProjectiveArc_of_card_five hp5 hS (by omega)
  have hp_prime : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    by_contra hlt; exact absurd ((show p = 6 by omega) ▸ hp_prime) (by decide)
  obtain ⟨Φ, hΦ_all⟩ := exists_matchesAt_all hp7 hS hcard
  obtain ⟨P₀, hP0⟩ := card_pos.mp (by omega : 0 < S.card)
  have : Fintype (PG2 p) := Fintype.ofFinite _
  let inc (L Q : PG2 p) : Prop := ∑ k : Fin 3, L.rep k * Q.rep k = 0
  have htan_iff : ∀ {P L : PG2 p}, L ∈ tangents S P ↔ inc L P ∧ ∀ Q ∈ S, inc L Q → Q = P :=
    fun {_ _} ↦ mem_tangents_iff.trans isArcTangentLine_iff
  have hcard1 : ∀ {s : Finset (PG2 p)} {x : PG2 p}, (∀ y, y ∈ s ↔ y = x) → s.card = 1 :=
    fun {s x} h ↦ by rw [show s = {x} by ext y; simpa using h y, card_singleton]
  let Tall : Finset (PG2 p) := S.biUnion (tangents S); let U : Finset (PG2 p) := univ \ S
  let ind (Q : PG2 p) : ℕ := (Tall.filter fun L ↦ inc L Q).card
  have htan2 : ∀ P ∈ S, (tangents S P).card = 2 := fun P hP ↦ by
    rw [card_tangents_of_isProjectiveArc hS hP, hcard]; omega
  have hdisj : Set.PairwiseDisjoint (S : Set _) (tangents S) := fun _ _ P₂ h2 h12 ↦
    disjoint_left.mpr fun L h1 h2' ↦ h12 ((htan_iff.mp h1).2 P₂ h2 (htan_iff.mp h2').1).symm
  have hTall_card : Tall.card = 2 * p := by
    rw [card_biUnion hdisj, sum_congr rfl htan2, sum_const, smul_eq_mul, hcard]; ring
  have hU_card : U.card = p ^ 2 + 1 := by
    rw [card_sdiff, inter_univ, card_univ, card_pg2, hcard]
    zify [show p ≤ p ^ 2 + p + 1 by nlinarith]; ring
  by_cases hex5 : ∃ Q ∈ U, 5 ≤ ind Q
  · obtain ⟨Q, hQU, h5⟩ := hex5
    have hQzero := restrict_eq_zero_of_five_roots (hΦ_all P₀ hP0).1 h5
      (R := Tall.filter fun L ↦ inc L Q) fun L hL ↦ by
        rcases mem_biUnion.mp (mem_filter.mp hL).1 with ⟨P, hPS, hLP⟩
        exact ⟨(mem_filter.mp hL).2, (matchesAt_iff_isArcTangentLine (hΦ_all P hPS)
          (htan_iff.mp hLP).1).mpr (mem_tangents_iff.mp hLP)⟩
    refine ⟨Q, (mem_sdiff.mp hQU).2, isProjectiveArc_iff.mpr fun A hA B hB C hC hAB hAC hBC ↦ ?_⟩
    have hnoQ : ∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ≠ P₂ → det ![Q.rep, P₁.rep, P₂.rep] ≠ 0 :=
      fun P₁ h1 P₂ h2 h12 hdet ↦ by
        have hLQ : inc (secantLine h12) Q := by
          dsimp only [inc]; obtain ⟨u, hu⟩ := exists_unit_smul_rep_mk (cross3_rep_ne_zero h12)
          rw [show (secantLine h12).rep = u • cross3 P₁.rep P₂.rep from hu, smul_def,
            dot_smul_left, ← det_eq_dot_cross3,
            show det (of ![P₁.rep, P₂.rep, Q.rep]) = det ![Q.rep, P₁.rep, P₂.rep] by
              change det (of ![_, _, _]) = det (of ![_, _, _])
              rw [det_rows_fin3, det_rows_fin3]; ring, hdet, mul_zero]
        exact h12 ((isArcTangentLine_iff.mp ((matchesAt_iff_isArcTangentLine (hΦ_all P₁ h1)
          (secantLine_dot_left h12)).mp (hQzero _ hLQ))).2 P₂ h2 (secantLine_dot_right h12)).symm
    simp only [mem_insert] at hA hB hC
    rcases hA with rfl | hAS <;> rcases hB with rfl | hBS <;> rcases hC with rfl | hCS <;>
      (first | exact (hAB rfl).elim | exact (hAC rfl).elim | exact (hBC rfl).elim
             | exact hnoQ B hBS C hCS hBC | exact det_swap12 (hnoQ A hAS C hCS hAC)
             | exact det_swap23 (det_swap12 (hnoQ A hAS B hBS hAB))
             | exact (isProjectiveArc_iff.mp hS) A hAS B hBS C hCS hAB hAC hBC)
  push Not at hex5
  have hind_13 : ∀ Q ∈ U, ind Q = 1 ∨ ind Q = 3 := fun Q hQU ↦ by
    let linesQ := univ.filter fun L : PG2 p ↦ inc L Q
    let cL (L : PG2 p) : ℕ := (S.filter fun P ↦ inc L P).card
    have hcL_le : ∀ L, cL L ≤ 2 := fun L ↦ by
      by_contra hgt; push Not at hgt
      obtain ⟨P₁, P₂, P₃, h1, h2, h3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hgt
      simp only [mem_filter] at h1 h2 h3
      exact L.rep_ne_zero (eq_zero_of_det_mulVec ((isProjectiveArc_iff.mp hS) P₁ h1.1 P₂ h2.1
        P₃ h3.1 h12 h13 h23) (funext fun j ↦ by
          fin_cases j <;> simp only [mulVec, dotProduct, Pi.zero_apply] <;>
            first | simpa [inc, mul_comm] using h1.2 | simpa [inc, mul_comm] using h2.2
                  | simpa [inc, mul_comm] using h3.2))
    have hcL_one : ∀ L, cL L = 1 ↔ L ∈ Tall := fun L ↦ ⟨fun h1 ↦ by
        obtain ⟨P, hP⟩ := card_eq_one.mp h1
        have hPf : P ∈ S.filter (fun P ↦ inc L P) := hP ▸ mem_singleton_self P
        exact mem_biUnion.mpr ⟨P, (mem_filter.mp hPf).1, htan_iff.mpr ⟨(mem_filter.mp hPf).2,
          fun R hRS hLR ↦ mem_singleton.mp (hP ▸ mem_filter.mpr ⟨hRS, hLR⟩)⟩⟩,
      fun hLT ↦ by
        rcases mem_biUnion.mp hLT with ⟨P, hPS, hLP⟩; have htan := htan_iff.mp hLP
        exact hcard1 (x := P) fun R ↦ ⟨fun h ↦ htan.2 R (mem_filter.mp h).1 (mem_filter.mp h).2,
          fun h ↦ h ▸ mem_filter.mpr ⟨hPS, htan.1⟩⟩⟩
    have hsum_S : ∑ L ∈ linesQ, cL L = p := by
      rw [show ∑ L ∈ linesQ, cL L = ∑ P ∈ S, (linesQ.filter fun L ↦ inc L P).card by
          simp only [cL, card_eq_sum_ones, sum_filter]; exact sum_comm,
        sum_congr rfl fun P hPS ↦ by
          have hPQ : P ≠ Q := fun h ↦ (mem_sdiff.mp hQU).2 (h ▸ hPS)
          exact hcard1 (x := secantLine hPQ) fun L ↦ by
            simp only [linesQ, mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨hLQ, hLP⟩ ↦ eq_secantLine_of_dot_zero hPQ hLP hLQ,
              fun h ↦ h ▸ ⟨secantLine_dot_right hPQ, secantLine_dot_left hPQ⟩⟩]; simp [hcard]
    have hpart : p = ind Q + 2 * (linesQ.filter fun L ↦ cL L = 2).card := by
      refine hsum_S.symm.trans ?_; rw [sum_congr rfl fun L _ ↦ show cL L =
          (if L ∈ Tall then 1 else 0) + 2 * (if cL L = 2 then 1 else 0) by
          have hle := hcL_le L; have h1 := hcL_one L
          by_cases hT : L ∈ Tall <;> simp only [hT, iff_true, iff_false] at h1 <;>
            by_cases h2 : cL L = 2 <;> simp [hT, h2] <;> omega,
        sum_add_distrib, ← mul_sum, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id,
        show linesQ.filter (· ∈ Tall) = Tall.filter fun L ↦ inc L Q by
          ext L; simp [linesQ, and_comm]]
    have hlt5 := hex5 Q hQU; rcases hp_prime.odd_of_ne_two (by omega) with ⟨m, hm⟩; omega
  have hsum_ind : ∑ Q ∈ U, ind Q = 2 * p ^ 2 := by
    rw [show ∑ Q ∈ U, ind Q = ∑ L ∈ Tall, (U.filter fun Q ↦ inc L Q).card by
        simp only [ind, card_eq_sum_ones, sum_filter]; exact sum_comm,
      sum_congr rfl fun L hL ↦ show (U.filter fun Q ↦ inc L Q).card = p by
        rcases mem_biUnion.mp hL with ⟨P, hPS, hLP⟩; have htan := htan_iff.mp hLP
        let ptsL := univ.filter fun Q : PG2 p ↦ inc L Q
        rw [show U.filter (fun Q ↦ inc L Q) = ptsL.erase P by
            ext Q; simp only [U, ptsL, mem_filter, mem_sdiff, mem_univ, true_and, mem_erase]
            exact ⟨fun ⟨hQn, hLQ⟩ ↦ ⟨fun h ↦ hQn (h ▸ hPS), hLQ⟩,
              fun ⟨hne, hLQ⟩ ↦ ⟨fun hQS ↦ hne (htan.2 Q hQS hLQ), hLQ⟩⟩,
          card_erase_of_mem (show P ∈ ptsL from mem_filter.mpr ⟨mem_univ _, htan.1⟩),
          show ptsL.card = p + 1 by
            convert card_dot_zero p L using 2; ext Q; simp [ptsL, inc, mul_comm]]; omega,
      sum_const, smul_eq_mul, hTall_card]; ring
  have hsum_pairs : ∑ Q ∈ U, ind Q * (ind Q - 1) = 4 * p ^ 2 - 4 * p := by
    rw [sum_congr rfl fun Q _ ↦ show ind Q * (ind Q - 1) =
        (Tall.offDiag.filter fun lp ↦ inc lp.1 Q ∧ inc lp.2 Q).card by
        let R := Tall.filter fun L ↦ inc L Q
        rw [show Tall.offDiag.filter (fun lp ↦ inc lp.1 Q ∧ inc lp.2 Q) = R.offDiag by
            ext ⟨L₁, L₂⟩; simp only [R, mem_offDiag, mem_filter]; tauto, offDiag_card,
          show R.card = ind Q from rfl]
        cases ind Q with | zero => simp | succ m => rw [Nat.add_sub_cancel, Nat.mul_succ,
          Nat.add_sub_cancel],
      show ∑ Q ∈ U, (Tall.offDiag.filter fun lp ↦ inc lp.1 Q ∧ inc lp.2 Q).card =
          ∑ lp ∈ Tall.offDiag, (U.filter fun Q ↦ inc lp.1 Q ∧ inc lp.2 Q).card by
        simp only [card_eq_sum_ones, sum_filter]; exact sum_comm]
    let sameP := S.biUnion fun P ↦ (tangents S P).offDiag
    have hterm : ∀ lp ∈ Tall.offDiag,
        (U.filter fun Q ↦ inc lp.1 Q ∧ inc lp.2 Q).card = if lp ∈ sameP then 0 else 1 := by
      rintro ⟨L₁, L₂⟩ hlp; rcases mem_offDiag.mp hlp with ⟨hL1, hL2, hne⟩; let R := secantLine hne
      have hR1 : inc L₁ R := by simpa [inc, mul_comm] using secantLine_dot_left hne
      have hR2 : inc L₂ R := by simpa [inc, mul_comm] using secantLine_dot_right hne
      have huniq : ∀ Q : PG2 p, inc L₁ Q → inc L₂ Q → Q = R := fun Q h1 h2 ↦
        eq_secantLine_of_dot_zero hne (by simpa [inc, mul_comm] using h1)
          (by simpa [inc, mul_comm] using h2)
      split_ifs with hmem
      · refine card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun Q hQU ⟨h1, h2⟩ ↦ ?_)
        rcases mem_biUnion.mp hmem with ⟨P, hPS, hP⟩; rcases mem_offDiag.mp hP with ⟨hp1, hp2, _⟩
        exact (mem_sdiff.mp hQU).2
          ((huniq Q h1 h2).trans (huniq P (htan_iff.mp hp1).1 (htan_iff.mp hp2).1).symm ▸ hPS)
      · have hRU : R ∈ U := mem_sdiff.mpr ⟨mem_univ _, fun hRS ↦ hmem (by
          rcases mem_biUnion.mp hL1 with ⟨_, _, hLP1⟩; rcases mem_biUnion.mp hL2 with ⟨_, _, hLP2⟩
          exact mem_biUnion.mpr ⟨R, hRS, mem_offDiag.mpr
            ⟨(htan_iff.mp hLP1).2 R hRS hR1 ▸ hLP1, (htan_iff.mp hLP2).2 R hRS hR2 ▸ hLP2, hne⟩⟩)⟩
        exact hcard1 (x := R) fun Q ↦ ⟨fun h ↦ huniq Q (mem_filter.mp h).2.1 (mem_filter.mp h).2.2,
          fun h ↦ h ▸ mem_filter.mpr ⟨hRU, hR1, hR2⟩⟩
    rw [sum_congr rfl hterm, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one,
      show (Tall.offDiag.filter (· ∉ sameP)).card = Tall.offDiag.card - sameP.card by
        rw [← card_sdiff_of_subset fun ⟨L₁, L₂⟩ h ↦ by
          rcases mem_biUnion.mp h with ⟨P, hPS, hP⟩; rcases mem_offDiag.mp hP with ⟨h1, h2, hne⟩
          exact mem_offDiag.mpr ⟨mem_biUnion.mpr ⟨P, hPS, h1⟩, mem_biUnion.mpr ⟨P, hPS, h2⟩, hne⟩]
        congr 1; ext x; simp [mem_sdiff], offDiag_card, hTall_card, show sameP.card = 2 * p by
        rw [card_biUnion fun P₁ h1 P₂ h2 h12 ↦ disjoint_left.mpr fun ⟨_, _⟩ ha hb ↦
            disjoint_left.mp (hdisj h1 h2 h12) (mem_offDiag.mp ha).1 (mem_offDiag.mp hb).1,
          sum_congr rfl fun P hP ↦ show ((tangents S P).offDiag).card = 2 by
            rw [offDiag_card, htan2 P hP], sum_const, smul_eq_mul, hcard]; ring]
    have hsq : 2 * p * (2 * p) = 4 * p ^ 2 := by ring
    omega
  have hrel : ∑ Q ∈ U, (ind Q * (ind Q - 1) + 3) = ∑ Q ∈ U, 3 * ind Q :=
    sum_congr rfl fun Q hQ ↦ by rcases hind_13 Q hQ with h | h <;> simp [h]
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hsum_pairs, hU_card, hsum_ind] at hrel
  zify [show 4 * p ≤ 4 * p ^ 2 by nlinarith] at hrel; nlinarith

/-! ### Part 3: Dual Parabola Characterizations of Concurrent-Free Line Families -/

private noncomputable def linePt {p : ℕ} [Fact p.Prime] (m c : ZMod p) : PG2 p :=
  mk (ZMod p) ![-m, 1, -c] (by simp)
private lemma linePt_inj {p : ℕ} [Fact p.Prime] {m₁ c₁ m₂ c₂ : ZMod p}
    (h : linePt m₁ c₁ = linePt m₂ c₂) : m₁ = m₂ ∧ c₁ = c₂ := by
  rw [linePt, linePt, mk_eq_mk_iff] at h; rcases h with ⟨u, hu⟩
  have h1 : (u : ZMod p) = 1 := by simpa [smul_def] using congr_fun hu 1
  exact ⟨by simpa [smul_def, h1] using (congr_fun hu 0).symm,
    by simpa [smul_def, h1] using (congr_fun hu 2).symm⟩
private lemma linePt_ne_e2 {p : ℕ} [Fact p.Prime] (m c : ZMod p) : linePt m c ≠ e2 p := fun h ↦ by
  rw [linePt, e2, mk_eq_mk_iff] at h; rcases h with ⟨u, hu⟩
  exact one_ne_zero (by simpa [smul_def] using (congr_fun hu 1).symm : (1 : ZMod p) = 0)
private lemma det_linePt_three {p : ℕ} [Fact p.Prime] (m₁ c₁ m₂ c₂ m₃ c₃ : ZMod p) :
    det (of ![![-m₁, 1, -c₁], ![-m₂, 1, -c₂], ![-m₃, 1, -c₃]]) =
      (m₁ - m₂) * c₃ + (m₂ - m₃) * c₁ + (m₃ - m₁) * c₂ := by rw [det_rows_fin3]; simp; ring
private lemma isProjectiveArc_insert_e2_linePt {p : ℕ} [Fact p.Prime] [DecidableEq (PG2 p)]
    (T : Finset (ZMod p)) (b : ZMod p → ZMod p)
    (hno3 : ∀ pt : ZMod p × ZMod p, #(T.filter fun m : ZMod p ↦ pt.2 = m * pt.1 + b m) ≤ 2) :
    IsProjectiveArc (insert (e2 p) (T.image fun m ↦ linePt m (b m))) := by
  rw [isProjectiveArc_iff]
  have hdet_e2 : ∀ m₁ m₂ : ZMod p, m₁ ≠ m₂ →
      det ![(e2 p).rep, (linePt m₁ (b m₁)).rep, (linePt m₂ (b m₂)).rep] ≠ 0 := fun m₁ m₂ hne ↦ by
    rw [e2, linePt, linePt, det_mk_ne_zero_iff, det_rows_fin3]; intro h0; apply hne
    simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons] at h0
    linear_combination -h0
  have hdet3 : ∀ m₁ ∈ T, ∀ m₂ ∈ T, ∀ m₃ ∈ T, m₁ ≠ m₂ → m₁ ≠ m₃ → m₂ ≠ m₃ →
      det ![(linePt m₁ (b m₁)).rep, (linePt m₂ (b m₂)).rep, (linePt m₃ (b m₃)).rep] ≠ 0 :=
    fun m₁ h1 m₂ h2 m₃ h3 h12 h13 h23 ↦ by
      rw [linePt, linePt, linePt, det_mk_ne_zero_iff, det_linePt_three]; intro h0
      let x := (b m₂ - b m₁) / (m₁ - m₂); let y := m₁ * x + b m₁; have hm12 := sub_ne_zero.mpr h12
      have hsub : ({m₁, m₂, m₃} : Finset (ZMod p)) ⊆ T.filter (fun m ↦ y = m * x + b m) :=
        fun m hm ↦ by
          simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨h1, rfl⟩
          · exact mem_filter.mpr ⟨h2, by dsimp only [y, x]; field_simp [hm12]; ring⟩
          · exact mem_filter.mpr ⟨h3, by
              dsimp only [y, x]; field_simp [hm12]; linear_combination -h0⟩
      have hcard3 : ({m₁, m₂, m₃} : Finset (ZMod p)).card = 3 := by
        rw [card_insert_of_notMem (by simp [h12, h13]), card_insert_of_notMem (by simp [h23]),
          card_singleton]
      have := (Finset.card_le_card hsub).trans (hno3 (x, y)); omega
  intro P₁ h1 P₂ h2 P₃ h3 h12 h13 h23; simp only [mem_insert, mem_image] at h1 h2 h3
  rcases h1 with rfl | ⟨m₁, hm1, rfl⟩ <;> rcases h2 with rfl | ⟨m₂, hm2, rfl⟩ <;>
    rcases h3 with rfl | ⟨m₃, hm3, rfl⟩ <;>
    (first | exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim
           | exact hdet_e2 m₂ m₃ (fun h ↦ h23 (by rw [h]))
           | exact det_swap12 (hdet_e2 m₁ m₃ (fun h ↦ h13 (by rw [h])))
           | exact det_swap23 (det_swap12 (hdet_e2 m₁ m₂ (fun h ↦ h12 (by rw [h]))))
           | exact hdet3 m₁ hm1 m₂ hm2 m₃ hm3 (fun h ↦ h12 (by rw [h]))
               (fun h ↦ h13 (by rw [h])) (fun h ↦ h23 (by rw [h])))
private lemma quad_mk_eq_zero_iff {K : Type*} [Field K] (M : M3 K) {v : V3 K} (hv : v ≠ 0) :
    dotProduct (mk K v hv).rep (M.mulVec (mk K v hv).rep) = 0 ↔ dotProduct v (M.mulVec v) = 0 := by
  obtain ⟨u, hu⟩ := exists_unit_smul_rep_mk hv
  rw [hu, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_def, smul_def,
    smul_eq_mul, smul_eq_mul]; simp [mul_eq_zero, u.ne_zero]
private lemma quad_linePt_eq {K : Type*} [CommRing K] {M : M3 K}
    (hSym : M.IsSymm) (h22 : M 2 2 = 0) (m c : K) :
    dotProduct ![-m, 1, -c] (M.mulVec ![-m, 1, -c]) =
      M 0 0 * m ^ 2 - 2 * M 0 1 * m + M 1 1 + 2 * c * (M 0 2 * m - M 1 2) := by
  simp only [dotProduct, mulVec, sum_univ_three, cons_val_zero, cons_val_one, cons_val_two,
    head_cons, tail_cons, hSym.apply 0 1, hSym.apply 0 2, hSym.apply 1 2, h22]; ring
private lemma conic_no_vertical_line {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {S : Finset (PG2 p)}
    (hS : IsProjectiveArc S) {M : M3 (ZMod p)} (hSym : M.IsSymm)
    (hconic : ∀ P : PG2 p, P ∈ S ↔ dotProduct P.rep (M.mulVec P.rep) = 0)
    (h22 : M 2 2 = 0) {m c : ZMod p} (hmc : linePt m c ∈ S) : M 0 2 * m - M 1 2 ≠ 0 := by
  intro hlin
  have hbase : M 0 0 * m ^ 2 - 2 * M 0 1 * m + M 1 1 = 0 := by
    have h0 := (quad_mk_eq_zero_iff M _).mp ((hconic (linePt m c)).mp hmc)
    rwa [quad_linePt_eq hSym h22, hlin, mul_zero, add_zero] at h0
  have hall : ∀ t : ZMod p, linePt m t ∈ S := fun t ↦ (hconic _).mpr ((quad_mk_eq_zero_iff M _).mpr
    (by rw [quad_linePt_eq hSym h22, hlin, hbase]; ring))
  have hdet := (isProjectiveArc_iff.mp hS) (linePt m 0) (hall 0) (linePt m 1) (hall 1)
    (linePt m 2) (hall 2) (fun h ↦ zero_ne_one (linePt_inj h).2)
    (fun h ↦ (two_ne_zero_zmod hp5).symm (linePt_inj h).2)
    (fun h ↦ zero_ne_one (by linear_combination (linePt_inj h).2 : (0 : ZMod p) = 1))
  rw [linePt, linePt, linePt, det_mk_ne_zero_iff, det_linePt_three] at hdet; exact hdet (by ring)
private lemma quad_params_of_M02_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {M : M3 (ZMod p)} (hSym : M.IsSymm) (hdetM : M.det ≠ 0) (h22 : M 2 2 = 0) (h02 : M 0 2 = 0) :
    ∃ (A₀ : (ZMod p)ˣ) (x₀ y₀ : ZMod p), ∀ m c : ZMod p,
      M 0 0 * m ^ 2 - 2 * M 0 1 * m + M 1 1 + 2 * c * (M 0 2 * m - M 1 2) = 0 →
      c = y₀ - m * x₀ - (A₀ : ZMod p) * m ^ 2 := by
  have h2ne := two_ne_zero_zmod hp5
  rw [show M.det = -M 0 0 * M 1 2 ^ 2 by
    rw [det_fin_three, hSym.apply 0 1, (hSym.apply 0 2).trans h02, hSym.apply 1 2, h02, h22]; ring]
    at hdetM
  have h00 : M 0 0 ≠ 0 := fun h ↦ hdetM (by rw [h]; ring)
  have h12 : M 1 2 ≠ 0 := fun h ↦ hdetM (by rw [h]; ring)
  refine ⟨Units.mk0 (-M 0 0 / (2 * M 1 2))
    (div_ne_zero (neg_ne_zero.mpr h00) (mul_ne_zero h2ne h12)),
    M 0 1 / M 1 2, M 1 1 / (2 * M 1 2), fun m c h0 ↦ ?_⟩
  rw [h02] at h0; simp only [val_mk0]; field_simp [h2ne, h12]; linear_combination -h0
private lemma card_insert_e2_linePt {p : ℕ} [Fact p.Prime] [DecidableEq (PG2 p)]
    (T : Finset (ZMod p)) (b : ZMod p → ZMod p) :
    (insert (e2 p) (T.image fun m ↦ linePt m (b m))).card = T.card + 1 := by
  rw [card_insert_of_notMem (by simpa [mem_image] using fun m _ ↦ linePt_ne_e2 m (b m)),
    card_image_of_injective _ fun _ _ h ↦ (linePt_inj h).1]

/-- If `p ≥ 5` is prime and `p` affine lines `y = m * x + b m` over `ZMod p` (one for each slope
`m : ZMod p`) have no three concurrent, then `b m` is a quadratic polynomial in `m` with nonzero
leading coefficient. -/
theorem exists_quadratic_of_no_three_concurrent_lines_all {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    [NeZero p] (b : ZMod p → ZMod p)
    (hno3 : ∀ pt : ZMod p × ZMod p,
      #((univ : Finset (ZMod p)).filter fun m : ZMod p ↦ pt.2 = m * pt.1 + b m) ≤ 2) :
    ∃ (A₀ : (ZMod p)ˣ) (x₀ y₀ : ZMod p),
      ∀ m : ZMod p, b m = y₀ - m * x₀ - (A₀ : ZMod p) * m ^ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S : Finset (PG2 p) := insert (e2 p) (univ.image fun m : ZMod p ↦ linePt m (b m))
  have hS := isProjectiveArc_insert_e2_linePt univ b hno3
  obtain ⟨M, hSym, hdetM, hconic⟩ := exists_smooth_conic_eq_of_isProjectiveArc_card_add_one
    (hp.odd_of_ne_two (by omega)) hS (by rw [card_insert_e2_linePt, card_univ, ZMod.card])
  have h22 : M 2 2 = 0 := by
    simpa [dotProduct, mulVec, sum_univ_three] using
      (quad_mk_eq_zero_iff M _).mp ((hconic (e2 p)).mp (mem_insert_self _ _))
  have h02 : M 0 2 = 0 := by
    by_contra he; exact conic_no_vertical_line hp5 hS hSym hconic h22
      (mem_insert_of_mem (mem_image_of_mem _ (mem_univ (M 1 2 / M 0 2))))
      (by rw [mul_div_cancel₀ _ he, sub_self])
  obtain ⟨A₀, x₀, y₀, hform⟩ := quad_params_of_M02_zero hp5 hSym hdetM h22 h02
  refine ⟨A₀, x₀, y₀, fun m ↦ hform m (b m) ?_⟩
  rw [← quad_linePt_eq hSym h22]; exact (quad_mk_eq_zero_iff M _).mp ((hconic (linePt m (b m))).mp
    (mem_insert_of_mem (mem_image_of_mem _ (mem_univ m))))

/-- If `p ≥ 5` is prime and `p - 1` affine lines `y = m * x + b m` over `ZMod p` (one for each
nonzero slope `m : (ZMod p)ˣ`) have no three concurrent, then `b m` is either quadratic in `m`
(`y₀ - m * x₀ - A₀ * m ^ 2`) or hyperbolic in `m` (`y₀ - m * x₀ - A₀ * m⁻¹`) for some
`A₀ : (ZMod p)ˣ` and `x₀, y₀ : ZMod p`. -/
theorem exists_parabola_of_no_three_concurrent_lines_units {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    [NeZero p] (b : (ZMod p)ˣ → ZMod p)
    (hno3 : ∀ pt : ZMod p × ZMod p, #((univ : Finset (ZMod p)ˣ).filter fun m : (ZMod p)ˣ ↦
        pt.2 = (m : ZMod p) * pt.1 + b m) ≤ 2) :
    ∃ (A₀ : (ZMod p)ˣ) (x₀ y₀ : ZMod p),
      (∀ m : (ZMod p)ˣ, b m = y₀ - (m : ZMod p) * x₀ - (A₀ : ZMod p) * (m : ZMod p) ^ 2) ∨
      (∀ m : (ZMod p)ˣ, b m = y₀ - (m : ZMod p) * x₀ - (A₀ : ZMod p) * (m : ZMod p)⁻¹) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have h2ne := two_ne_zero_zmod hp5
  let b' : ZMod p → ZMod p := fun x ↦ if hx : x = 0 then 0 else b (Units.mk0 x hx)
  let T : Finset (ZMod p) := univ.erase 0
  let S₀ : Finset (PG2 p) := insert (e2 p) (T.image fun m ↦ linePt m (b' m))
  have hb'_val : ∀ m : (ZMod p)ˣ, b' (m : ZMod p) = b m := fun m ↦ by simp [b', m.ne_zero]
  have hcard0 : S₀.card = p := by
    rw [card_insert_e2_linePt, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; omega
  have hS₀ : IsProjectiveArc S₀ := isProjectiveArc_insert_e2_linePt T b' fun pt ↦ by
    have hbij : #(T.filter fun m ↦ pt.2 = m * pt.1 + b' m) =
        #((univ : Finset (ZMod p)ˣ).filter fun (m : (ZMod p)ˣ) ↦ pt.2 = ↑m * pt.1 + b m) :=
      Finset.card_bij (fun m hm ↦ Units.mk0 m (mem_erase.mp (mem_filter.mp hm).1).1)
        (fun m hm ↦ mem_filter.mpr ⟨mem_univ _, by
          simpa [b', (mem_erase.mp (mem_filter.mp hm).1).1] using (mem_filter.mp hm).2⟩)
        (fun _ _ _ _ h ↦ by simpa using congr_arg Units.val h)
        (fun u hu ↦ ⟨(u : ZMod p), mem_filter.mpr ⟨mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩,
          by rw [hb'_val u]; exact (mem_filter.mp hu).2⟩, by ext; simp⟩)
    rw [hbij]; exact hno3 pt
  obtain ⟨Q, hQnot, hS⟩ := exists_extend_isProjectiveArc_card hp5 hS₀ hcard0
  obtain ⟨M, hSym, hdetM, hconic⟩ := exists_smooth_conic_eq_of_isProjectiveArc_card_add_one
    (hp.odd_of_ne_two (by omega)) hS (by rw [card_insert_of_notMem hQnot, hcard0])
  have h22 : M 2 2 = 0 := by
    simpa [dotProduct, mulVec, sum_univ_three] using
      (quad_mk_eq_zero_iff M _).mp ((hconic (e2 p)).mp (mem_insert_of_mem (mem_insert_self _ _)))
  have hmem_m : ∀ m : (ZMod p)ˣ, linePt (m : ZMod p) (b m) ∈ insert Q S₀ := fun m ↦ by
    rw [← hb'_val m]; exact mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem _ (mem_erase.mpr ⟨m.ne_zero, mem_univ _⟩)))
  have hquad_m : ∀ m : (ZMod p)ˣ, M 0 0 * (m : ZMod p) ^ 2 - 2 * M 0 1 * (m : ZMod p) + M 1 1 +
      2 * b m * (M 0 2 * (m : ZMod p) - M 1 2) = 0 := fun m ↦ by
    rw [← quad_linePt_eq hSym h22]
    exact (quad_mk_eq_zero_iff M _).mp ((hconic (linePt (m : ZMod p) (b m))).mp (hmem_m m))
  by_cases h02 : M 0 2 = 0
  · obtain ⟨A₀, x₀, y₀, hform⟩ := quad_params_of_M02_zero hp5 hSym hdetM h22 h02
    exact ⟨A₀, x₀, y₀, Or.inl fun m ↦ hform (m : ZMod p) (b m) (hquad_m m)⟩
  · have h12 : M 1 2 = 0 := by
      by_contra hf; exact conic_no_vertical_line hp5 hS hSym hconic h22
        (hmem_m (Units.mk0 (M 1 2 / M 0 2) (div_ne_zero hf h02)))
        (by simp [mul_div_cancel₀ _ h02])
    rw [show M.det = -M 1 1 * M 0 2 ^ 2 by
      rw [det_fin_three, hSym.apply 0 1, hSym.apply 0 2, (hSym.apply 1 2).trans h12, h12,
        h22]; ring] at hdetM
    have h11 : M 1 1 ≠ 0 := fun h ↦ hdetM (by rw [h]; ring)
    refine ⟨Units.mk0 (M 1 1 / (2 * M 0 2)) (div_ne_zero h11 (mul_ne_zero h2ne h02)),
      M 0 0 / (2 * M 0 2), M 0 1 / M 0 2, Or.inr fun m ↦ ?_⟩
    have hm := hquad_m m; rw [h12] at hm
    simp only [val_mk0]; field_simp [h2ne, h02, m.ne_zero]; linear_combination hm

end Configuration
