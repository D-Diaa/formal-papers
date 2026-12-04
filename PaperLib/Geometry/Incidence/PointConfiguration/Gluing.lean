module

public import PaperLib.Geometry.Incidence.PointConfiguration.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Projective Configuration Gluing, Pencil Cross-Ratios, and `(2n - 1)_4` Constructions

Reusable incidence-geometric gluing theorems for geometric `(n_k)` configurations `(P, L)` in
`ℙ K (Fin 3 → K)` over an infinite field `K`:

1. **Disjoint additive gluing**: any geometric `(n₁)_k` and `(n₂)_k` configurations over an
   infinite field `K` can be placed in general position via `γ ∈ PGL(Fin 3, K)` so that their
   point and line sets are disjoint and their union forms a geometric `(n₁ + n₂)_k` configuration
   (`PaperLib.PointConfiguration.exists_isGeomConfig_add`,
   `PaperLib.PointConfiguration.exists_isGeomConfig_add_pair`).
2. **Pencil cross-ratio invariance**: intersecting a pencil of four lines through `p` with a
   dual line `dualLine m` not passing through `p` preserves the projective cross-ratio
   (`PaperLib.PointConfiguration.lineCrossRatio_cross_dualLine_eq`).
3. **Cross-ratio gluing for `k = 4`**: given `(n₁)_4` and `(n₂)_4` configurations with a point
   `p₀ ∈ P₁` whose four incident lines have the same `lineCrossRatio` as the four points on a line
   `m₀ ∈ L₂`, projective alignment along `dualLine` and upper-triangular avoidance yield a
   geometric `(n₁ + n₂ - 1)_4` configuration
   (`PaperLib.PointConfiguration.exists_isGeomConfig_add_sub_one_of_crossRatio`).
4. **Self-dual `(2n - 1)_4` doubling**: gluing any nonempty `(n_4)` configuration with its dual
   `(L, P)` along a matching point–line cross-ratio yields a geometric `(2n - 1)_4` configuration
   (`PaperLib.PointConfiguration.exists_isGeomConfig_two_mul_sub_one`).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.PointConfiguration.exists_not_orthogonal_finset`
* `PaperLib.PointConfiguration.exists_isGeomConfig_add`,
  `PaperLib.PointConfiguration.exists_isGeomConfig_add_pair`
* `PaperLib.PointConfiguration.lineCrossRatio_cross_dualLine_eq`
* `PaperLib.PointConfiguration.exists_isGeomConfig_add_sub_one_of_crossRatio`
* `PaperLib.PointConfiguration.exists_isGeomConfig_two_mul_sub_one`

## References

* J. Bokowski and V. Pilaud, *Quasi-configurations: building blocks for point-line configurations*
  (2016), Ars Math. Contemp 10, 99-112.
* B. Grünbaum, *Configurations of Points and Lines* (2009), Graduate Studies in Mathematics 103.
-/

public section

open Finset Projectivization
open scoped LinearAlgebra.Projectivization Matrix MatrixGroups

namespace PaperLib.PointConfiguration

/-! ### 1. Finite Avoidance and Disjoint Additive Gluing -/

section FiniteAvoidanceAndAdd

private lemma quadPoly_ne_zero {K : Type*} [Field K] {a b c : K} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 ≠ 0 := by
  intro hp
  have h0 : a = 0 := by
    simpa [Polynomial.coeff_X, Polynomial.coeff_X_pow] using
      congrArg (fun p : Polynomial K ↦ p.coeff 0) hp
  have h1 : b = 0 := by
    simpa [Polynomial.coeff_X, Polynomial.coeff_X_pow] using
      congrArg (fun p : Polynomial K ↦ p.coeff 1) hp
  have h2 : c = 0 := by
    simpa [Polynomial.coeff_X, Polynomial.coeff_X_pow] using
      congrArg (fun p : Polynomial K ↦ p.coeff 2) hp
  rcases h with ha | hb | hc
  · exact ha h0
  · exact hb h1
  · exact hc h2

private lemma exists_avoid_poly_finset {K ι : Type*} [Field K] [Infinite K]
    (s : Finset ι) (f : ι → Polynomial K) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ t : K, ∀ i ∈ s, (f i).eval t ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (s.biUnion fun i ↦ (f i).roots.toFinset)
  refine ⟨t, fun i hi heval ↦ ht ?_⟩
  exact Finset.mem_biUnion.mpr
    ⟨i, hi, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hf i hi)).mpr heval)⟩

/-- Over an infinite field `K`, given any finite set `S` of points in `ℙ K (Fin 3 → K)`, there
exists a point `p` not orthogonal to any member of `S` (constructed on the rational normal curve
`[1 : t : t²]`). -/
theorem exists_not_orthogonal_finset {K : Type*} [Field K] [Infinite K]
    (S : Finset (ℙ K (Fin 3 → K))) :
    ∃ p : ℙ K (Fin 3 → K), ∀ s ∈ S, ¬ s.orthogonal p := by
  let poly : ℙ K (Fin 3 → K) → Polynomial K := fun s ↦
    Polynomial.C (s.rep 0) + Polynomial.C (s.rep 1) * Polynomial.X +
      Polynomial.C (s.rep 2) * Polynomial.X ^ 2
  have hne : ∀ s ∈ S, poly s ≠ 0 := fun s _ ↦ by
    apply quadPoly_ne_zero
    by_contra h0; push Not at h0
    apply s.rep_ne_zero
    ext i; fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2]
  obtain ⟨t, ht⟩ := exists_avoid_poly_finset S poly hne
  have hv : (![(1 : K), t, t ^ 2] : Fin 3 → K) ≠ 0 := fun h ↦
    one_ne_zero (α := K) (by simpa using congrFun h 0)
  refine ⟨mk K ![1, t, t ^ 2] hv, fun s hs horth ↦ ht s hs ?_⟩
  conv_lhs at horth => rw [← s.mk_rep]
  rw [orthogonal_mk s.rep_ne_zero hv] at horth
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_one] at horth
  simpa [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow] using horth

private noncomputable def gluingPolyMatrix (K : Type*) [Field K] :
    Matrix (Fin 3) (Fin 3) (Polynomial K) :=
  Matrix.of
    ![![1, Polynomial.X ^ 2, Polynomial.X ^ 4],
      ![Polynomial.X ^ 8, 1, Polynomial.X ^ 16],
      ![Polynomial.X ^ 32, Polynomial.X ^ 64, 1]]

private lemma gluingPolyMatrix_map_eval (K : Type*) [Field K] (t : K) :
    (Polynomial.evalRingHom t).mapMatrix (gluingPolyMatrix K) =
      Matrix.of ![![1, t ^ 2, t ^ 4], ![t ^ 8, 1, t ^ 16], ![t ^ 32, t ^ 64, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gluingPolyMatrix, RingHom.mapMatrix_apply]

private lemma gluingPolyMatrix_det_ne_zero (K : Type*) [Field K] :
    (gluingPolyMatrix K).det ≠ 0 := by
  intro hdet
  have hev := congrArg (Polynomial.evalRingHom (0 : K)) hdet
  rw [RingHom.map_det, gluingPolyMatrix_map_eval, map_zero] at hev
  have h1 : (Matrix.of ![![(1 : K), 0 ^ 2, 0 ^ 4], ![0 ^ 8, 1, 0 ^ 16],
      ![0 ^ 32, 0 ^ 64, 1]] : Matrix (Fin 3) (Fin 3) K).det = 1 := by
    rw [Matrix.det_fin_three]
    norm_num
  rw [h1] at hev
  exact one_ne_zero hev

private noncomputable def gluingMulPoly {K : Type*} [Field K] (w v : Fin 3 → K) : Polynomial K :=
  (Polynomial.C ∘ w) ⬝ᵥ ((gluingPolyMatrix K) *ᵥ (Polynomial.C ∘ v))

private noncomputable def gluingAdjPoly {K : Type*} [Field K] (w v : Fin 3 → K) : Polynomial K :=
  (Polynomial.C ∘ w) ⬝ᵥ ((gluingPolyMatrix K).adjugateᵀ *ᵥ (Polynomial.C ∘ v))

private lemma gluingMulPoly_eval {K : Type*} [Field K] (w v : Fin 3 → K) (t : K) :
    (gluingMulPoly w v).eval t =
      w ⬝ᵥ (((Polynomial.evalRingHom t).mapMatrix (gluingPolyMatrix K)) *ᵥ v) := by
  rw [gluingPolyMatrix_map_eval]
  simp only [gluingMulPoly, gluingPolyMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Function.comp_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]

private lemma gluingAdjPoly_eval {K : Type*} [Field K] (w v : Fin 3 → K) (t : K) :
    (gluingAdjPoly w v).eval t =
      w ⬝ᵥ (((Polynomial.evalRingHom t).mapMatrix (gluingPolyMatrix K)).adjugateᵀ *ᵥ v) := by
  have hadj : (Polynomial.evalRingHom t).mapMatrix (gluingPolyMatrix K).adjugateᵀ =
      ((Polynomial.evalRingHom t).mapMatrix (gluingPolyMatrix K)).adjugateᵀ := by
    rw [← RingHom.map_adjugate]
    ext i j
    simp [RingHom.mapMatrix_apply]
  have hentry : ∀ i j : Fin 3,
      Polynomial.eval t ((gluingPolyMatrix K).adjugateᵀ i j) =
        ((Polynomial.evalRingHom t).mapMatrix (gluingPolyMatrix K)).adjugateᵀ i j := fun i j ↦ by
    rw [← hadj]
    rfl
  change (Polynomial.evalRingHom t) (gluingAdjPoly w v) = _
  simp only [gluingAdjPoly, dotProduct, Matrix.mulVec, Fin.sum_univ_three, map_add, map_mul,
    Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C, hentry]

private lemma gluingMulPoly_ne_zero {K : Type*} [Field K] {w v : Fin 3 → K}
    (hw : w ≠ 0) (hv : v ≠ 0) : gluingMulPoly w v ≠ 0 := by
  intro hp
  have hexp : gluingMulPoly w v =
      Polynomial.C (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) +
        Polynomial.C (w 0 * v 1) * Polynomial.X ^ 2 +
        Polynomial.C (w 0 * v 2) * Polynomial.X ^ 4 +
        Polynomial.C (w 1 * v 0) * Polynomial.X ^ 8 +
        Polynomial.C (w 1 * v 2) * Polynomial.X ^ 16 +
        Polynomial.C (w 2 * v 0) * Polynomial.X ^ 32 +
        Polynomial.C (w 2 * v 1) * Polynomial.X ^ 64 := by
    simp only [gluingMulPoly, gluingPolyMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Function.comp_apply, Polynomial.C_add, Polynomial.C_mul]
    ring
  rw [hexp] at hp
  have hc0 : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 0) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    simpa using h
  have hc2 : w 0 * v 1 = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 2) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    simpa using h
  have hc4 : w 0 * v 2 = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 4) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    simpa using h
  have hc8 : w 1 * v 0 = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 8) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    simpa using h
  have hc16 : w 1 * v 2 = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 16) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    simpa using h
  have hc32 : w 2 * v 0 = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 32) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    simpa using h
  have hc64 : w 2 * v 1 = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 64) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    simpa using h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  fin_cases i
  · have hv1 : v 1 = 0 := (mul_eq_zero.mp hc2).resolve_left hi
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hc4).resolve_left hi
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j <;> assumption)
    rw [hv1, hv2, mul_zero, mul_zero, add_zero, add_zero] at hc0
    exact hv0 ((mul_eq_zero.mp hc0).resolve_left hi)
  · have hv0 : v 0 = 0 := (mul_eq_zero.mp hc8).resolve_left hi
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hc16).resolve_left hi
    have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun j ↦ by fin_cases j <;> assumption)
    rw [hv0, hv2, mul_zero, zero_add, mul_zero, add_zero] at hc0
    exact hv1 ((mul_eq_zero.mp hc0).resolve_left hi)
  · have hv0 : v 0 = 0 := (mul_eq_zero.mp hc32).resolve_left hi
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hc64).resolve_left hi
    have hv2 : v 2 ≠ 0 := fun h2 ↦ hv (funext fun j ↦ by fin_cases j <;> assumption)
    rw [hv0, hv1, mul_zero, mul_zero, zero_add, zero_add] at hc0
    exact hv2 ((mul_eq_zero.mp hc0).resolve_left hi)

private lemma gluingAdjPoly_ne_zero {K : Type*} [Field K] {w v : Fin 3 → K}
    (hw : w ≠ 0) (hv : v ≠ 0) : gluingAdjPoly w v ≠ 0 := by
  intro hp
  have hadj : (gluingPolyMatrix K).adjugate =
      Matrix.of
        ![![1 - Polynomial.X ^ 80, -(Polynomial.X ^ 2) + Polynomial.X ^ 68,
            Polynomial.X ^ 18 - Polynomial.X ^ 4],
          ![-(Polynomial.X ^ 8) + Polynomial.X ^ 48, 1 - Polynomial.X ^ 36,
            -(Polynomial.X ^ 16) + Polynomial.X ^ 12],
          ![Polynomial.X ^ 72 - Polynomial.X ^ 32, -(Polynomial.X ^ 64) + Polynomial.X ^ 34,
            1 - Polynomial.X ^ 10]] := by
    rw [gluingPolyMatrix, Matrix.adjugate_fin_three_of]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hexp : gluingAdjPoly w v =
      Polynomial.C (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) -
        Polynomial.C (w 0 * v 0) * Polynomial.X ^ 80 -
        Polynomial.C (w 1 * v 1) * Polynomial.X ^ 36 -
        Polynomial.C (w 2 * v 2) * Polynomial.X ^ 10 -
        Polynomial.C (w 1 * v 0) * Polynomial.X ^ 2 +
        Polynomial.C (w 1 * v 0) * Polynomial.X ^ 68 +
        Polynomial.C (w 2 * v 0) * Polynomial.X ^ 18 -
        Polynomial.C (w 2 * v 0) * Polynomial.X ^ 4 -
        Polynomial.C (w 0 * v 1) * Polynomial.X ^ 8 +
        Polynomial.C (w 0 * v 1) * Polynomial.X ^ 48 -
        Polynomial.C (w 2 * v 1) * Polynomial.X ^ 16 +
        Polynomial.C (w 2 * v 1) * Polynomial.X ^ 12 +
        Polynomial.C (w 0 * v 2) * Polynomial.X ^ 72 -
        Polynomial.C (w 0 * v 2) * Polynomial.X ^ 32 -
        Polynomial.C (w 1 * v 2) * Polynomial.X ^ 64 +
        Polynomial.C (w 1 * v 2) * Polynomial.X ^ 34 := by
    simp only [gluingAdjPoly, hadj, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Function.comp_apply, Polynomial.C_add, Polynomial.C_mul]
    ring
  rw [hexp] at hp
  have hc0 : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 0) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    simpa using h
  have hc2 : -(w 1 * v 0) = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 2) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    simpa using h
  have hc4 : -(w 2 * v 0) = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 4) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    simpa using h
  have hc8 : -(w 0 * v 1) = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 8) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    simpa using h
  have hc16 : -(w 2 * v 1) = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 16) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    simpa using h
  have hc32 : -(w 0 * v 2) = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 32) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    simpa using h
  have hc64 : -(w 1 * v 2) = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 64) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    simpa using h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  fin_cases i
  · have hv1 : v 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc8)).resolve_left hi
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc32)).resolve_left hi
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j <;> assumption)
    rw [hv1, hv2, mul_zero, mul_zero, add_zero, add_zero] at hc0
    exact hv0 ((mul_eq_zero.mp hc0).resolve_left hi)
  · have hv0 : v 0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc2)).resolve_left hi
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc64)).resolve_left hi
    have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun j ↦ by fin_cases j <;> assumption)
    rw [hv0, hv2, mul_zero, zero_add, mul_zero, add_zero] at hc0
    exact hv1 ((mul_eq_zero.mp hc0).resolve_left hi)
  · have hv0 : v 0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc4)).resolve_left hi
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc16)).resolve_left hi
    have hv2 : v 2 ≠ 0 := fun h2 ↦ hv (funext fun j ↦ by fin_cases j <;> assumption)
    rw [hv0, hv1, mul_zero, mul_zero, zero_add, zero_add] at hc0
    exact hv2 ((mul_eq_zero.mp hc0).resolve_left hi)

private lemma exists_ne_zero_dotProduct_eq_zero {K : Type*} [Field K] (u : Fin 3 → K) :
    ∃ w : Fin 3 → K, w ≠ 0 ∧ w ⬝ᵥ u = 0 := by
  by_cases hu0 : u 0 = 0
  · exact ⟨![1, 0, 0], fun h ↦ one_ne_zero (α := K) (by simpa using congrFun h 0),
      by simp [dotProduct, Fin.sum_univ_three, hu0]⟩
  · exact ⟨![-u 1, u 0, 0], fun h ↦ hu0 (by simpa using congrFun h 1),
      by simp [dotProduct, Fin.sum_univ_three]; ring⟩

private lemma inverseTranspose_gl_mulVec_dot_eq_zero_iff {K : Type*} [Field K]
    (g : GL (Fin 3) K) (w v : Fin 3 → K) :
    w ⬝ᵥ (((Matrix.GeneralLinearGroup.inverseTranspose g : GL (Fin 3) K) :
      Matrix (Fin 3) (Fin 3) K) *ᵥ v) = 0 ↔
      w ⬝ᵥ ((g : Matrix (Fin 3) (Fin 3) K).adjugateᵀ *ᵥ v) = 0 := by
  have hmul : (g : Matrix (Fin 3) (Fin 3) K).det •
      ((Matrix.GeneralLinearGroup.inverseTranspose g : GL (Fin 3) K) :
        Matrix (Fin 3) (Fin 3) K) =
      (g : Matrix (Fin 3) (Fin 3) K).adjugateᵀ := by
    rw [Matrix.GeneralLinearGroup.coe_inverseTranspose]
    have hinv : ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
        (g : Matrix (Fin 3) (Fin 3) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hadj : (g : Matrix (Fin 3) (Fin 3) K) * (g : Matrix (Fin 3) (Fin 3) K).adjugate =
        (g : Matrix (Fin 3) (Fin 3) K).det • (1 : Matrix (Fin 3) (Fin 3) K) :=
      Matrix.mul_adjugate _
    have ht1 : (g : Matrix (Fin 3) (Fin 3) K)ᵀ *
        ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
    have ht2 : (g : Matrix (Fin 3) (Fin 3) K).adjugateᵀ *
        (g : Matrix (Fin 3) (Fin 3) K)ᵀ =
        (g : Matrix (Fin 3) (Fin 3) K).det • (1 : Matrix (Fin 3) (Fin 3) K) := by
      simpa [Matrix.transpose_mul, Matrix.transpose_smul] using congrArg Matrix.transpose hadj
    calc (g : Matrix (Fin 3) (Fin 3) K).det •
          ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ
        = ((g : Matrix (Fin 3) (Fin 3) K).det • (1 : Matrix (Fin 3) (Fin 3) K)) *
            ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ := by
          rw [Matrix.smul_mul, Matrix.one_mul]
      _ = ((g : Matrix (Fin 3) (Fin 3) K).adjugateᵀ * (g : Matrix (Fin 3) (Fin 3) K)ᵀ) *
            ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ := by rw [ht2]
      _ = (g : Matrix (Fin 3) (Fin 3) K).adjugateᵀ := by
          rw [Matrix.mul_assoc, ht1, Matrix.mul_one]
  have hd : (g : Matrix (Fin 3) (Fin 3) K).det ≠ 0 := g.det_ne_zero
  have heq : (g : Matrix (Fin 3) (Fin 3) K).det *
      (w ⬝ᵥ (((Matrix.GeneralLinearGroup.inverseTranspose g : GL (Fin 3) K) :
        Matrix (Fin 3) (Fin 3) K) *ᵥ v)) =
      w ⬝ᵥ ((g : Matrix (Fin 3) (Fin 3) K).adjugateᵀ *ᵥ v) := by
    rw [← hmul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← heq, mul_eq_zero, or_iff_right hd]

private lemma isGeomConfig_union_of_disjoint {K : Type*} [Field K]
    [DecidableEq (ℙ K (Fin 3 → K))] {n₁ n₂ k : ℕ}
    {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))}
    (h₁ : IsGeomConfig n₁ k P₁ L₁) (h₂ : IsGeomConfig n₂ k P₂ L₂)
    (hdisjP : Disjoint P₁ P₂) (hdisjL : Disjoint L₁ L₂)
    (hcross12 : ∀ p ∈ P₁, ∀ l ∈ L₂, ¬ p.orthogonal l)
    (hcross21 : ∀ p ∈ P₂, ∀ l ∈ L₁, ¬ p.orthogonal l) :
    IsGeomConfig (n₁ + n₂) k (P₁ ∪ P₂) (L₁ ∪ L₂) := by
  classical
  obtain ⟨hP₁, hL₁, hdP₁, hdL₁⟩ := isGeomConfig_iff.mp h₁
  obtain ⟨hP₂, hL₂, hdP₂, hdL₂⟩ := isGeomConfig_iff.mp h₂
  refine isGeomConfig_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisjP, hP₁, hP₂]
  · rw [Finset.card_union_of_disjoint hdisjL, hL₁, hL₂]
  · intro p hp
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · have hflt : {l ∈ L₁ ∪ L₂ | p.orthogonal l} = {l ∈ L₁ | p.orthogonal l} := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hl, ho⟩ ↦ ⟨hl.elim id fun hl₂ ↦ False.elim (hcross12 p hp₁ l hl₂ ho), ho⟩,
          fun ⟨hl, ho⟩ ↦ ⟨Or.inl hl, ho⟩⟩
      rw [hflt, hdP₁ p hp₁]
    · have hflt : {l ∈ L₁ ∪ L₂ | p.orthogonal l} = {l ∈ L₂ | p.orthogonal l} := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hl, ho⟩ ↦ ⟨hl.elim (fun hl₁ ↦ False.elim (hcross21 p hp₂ l hl₁ ho)) id, ho⟩,
          fun ⟨hl, ho⟩ ↦ ⟨Or.inr hl, ho⟩⟩
      rw [hflt, hdP₂ p hp₂]
  · intro l hl
    rcases Finset.mem_union.mp hl with hl₁ | hl₂
    · have hflt : {p ∈ P₁ ∪ P₂ | p.orthogonal l} = {p ∈ P₁ | p.orthogonal l} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hp, ho⟩ ↦ ⟨hp.elim id fun hp₂ ↦ False.elim (hcross21 p hp₂ l hl₁ ho), ho⟩,
          fun ⟨hp, ho⟩ ↦ ⟨Or.inl hp, ho⟩⟩
      rw [hflt, hdL₁ l hl₁]
    · have hflt : {p ∈ P₁ ∪ P₂ | p.orthogonal l} = {p ∈ P₂ | p.orthogonal l} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hp, ho⟩ ↦ ⟨hp.elim (fun hp₁ ↦ False.elim (hcross12 p hp₁ l hl₂ ho)) id, ho⟩,
          fun ⟨hp, ho⟩ ↦ ⟨Or.inr hp, ho⟩⟩
      rw [hflt, hdL₂ l hl₂]

/-- **Disjoint additive gluing**: over any infinite field `K`, any two geometric configurations
`(P₁, L₁)` of type `(n₁)_k` and `(P₂, L₂)` of type `(n₂)_k` admit `γ : PGL(Fin 3, K)` making
`P₁` disjoint from `γ • P₂`, `L₁` disjoint from `inverseTranspose γ • L₂`, and the union a
geometric `(n₁ + n₂)_k` configuration. -/
theorem exists_isGeomConfig_add {K : Type*} [Field K] [Infinite K]
    [DecidableEq (ℙ K (Fin 3 → K))] {n₁ n₂ k : ℕ} {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))}
    (h₁ : IsGeomConfig n₁ k P₁ L₁) (h₂ : IsGeomConfig n₂ k P₂ L₂) :
    ∃ γ : PGL(Fin 3, K),
      Disjoint P₁ (P₂.image (γ • ·)) ∧
      Disjoint L₁ (L₂.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·)) ∧
      IsGeomConfig (n₁ + n₂) k
        (P₁ ∪ P₂.image (γ • ·))
        (L₁ ∪ L₂.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·)) := by
  classical
  let wP : ℙ K (Fin 3 → K) → Fin 3 → K := fun p ↦
    (exists_ne_zero_dotProduct_eq_zero p.rep).choose
  have hwP : ∀ p, wP p ≠ 0 ∧ wP p ⬝ᵥ p.rep = 0 := fun p ↦
    (exists_ne_zero_dotProduct_eq_zero p.rep).choose_spec
  let polys : Finset (Polynomial K) :=
    {(gluingPolyMatrix K).det} ∪
    (P₁ ×ˢ L₂).image (fun x ↦ gluingAdjPoly x.1.rep x.2.rep) ∪
    (L₁ ×ˢ P₂).image (fun x ↦ gluingMulPoly x.1.rep x.2.rep) ∪
    (P₁ ×ˢ P₂).image (fun x ↦ gluingMulPoly (wP x.1) x.2.rep) ∪
    (L₁ ×ˢ L₂).image (fun x ↦ gluingAdjPoly (wP x.1) x.2.rep)
  have hpolys : ∀ f ∈ polys, f ≠ 0 := fun f hf ↦ by
    simp only [polys, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_product] at hf
    rcases hf with (((rfl | ⟨⟨p₁, l₂⟩, _, rfl⟩) | ⟨⟨l₁, p₂⟩, _, rfl⟩) |
      ⟨⟨p₁, p₂⟩, _, rfl⟩) | ⟨⟨l₁, l₂⟩, _, rfl⟩
    · exact gluingPolyMatrix_det_ne_zero K
    · exact gluingAdjPoly_ne_zero p₁.rep_ne_zero l₂.rep_ne_zero
    · exact gluingMulPoly_ne_zero l₁.rep_ne_zero p₂.rep_ne_zero
    · exact gluingMulPoly_ne_zero (hwP p₁).1 p₂.rep_ne_zero
    · exact gluingAdjPoly_ne_zero (hwP l₁).1 l₂.rep_ne_zero
  obtain ⟨t, ht⟩ := exists_avoid_poly_finset polys id hpolys
  have hdet_eval : ((Polynomial.evalRingHom t).mapMatrix (gluingPolyMatrix K)).det ≠ 0 := by
    have h0 := ht (gluingPolyMatrix K).det (by simp [polys])
    rw [id_eq, ← Polynomial.coe_evalRingHom, RingHom.map_det] at h0
    exact h0
  let g : GL (Fin 3) K := Matrix.GeneralLinearGroup.mkOfDetNeZero
    ((Polynomial.evalRingHom t).mapMatrix (gluingPolyMatrix K)) hdet_eval
  let γ : PGL(Fin 3, K) := Matrix.ProjGenLinGroup.mk g
  have hdisjP : Disjoint P₁ (P₂.image (γ • ·)) := by
    refine Finset.disjoint_left.mpr fun p₁ hp₁ hmem ↦ ?_
    rcases Finset.mem_image.mp hmem with ⟨p₂, hp₂, heq⟩
    have hev := ht _ (by
      simp only [polys, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inr ⟨(p₁, p₂), ⟨hp₁, hp₂⟩, rfl⟩))
    apply hev
    rw [id_eq, gluingMulPoly_eval]
    have hsm : γ • p₂ = mk K ((g : Matrix (Fin 3) (Fin 3) K) *ᵥ p₂.rep)
        (smul_ne_zero_iff_ne g |>.2 p₂.rep_ne_zero) := by
      conv_lhs => rw [← p₂.mk_rep]
      dsimp only [γ]
      rw [PGL.mk_smul_mk]
      rfl
    have hp₁_orth : p₁.orthogonal (mk K (wP p₁) (hwP p₁).1) := by
      rw [orthogonal_comm]
      conv_rhs => rw [← p₁.mk_rep]
      rw [orthogonal_mk (hwP p₁).1 p₁.rep_ne_zero]
      exact (hwP p₁).2
    have hdot : (γ • p₂).orthogonal (mk K (wP p₁) (hwP p₁).1) := heq ▸ hp₁_orth
    rw [hsm, orthogonal_comm, orthogonal_mk (hwP p₁).1 _] at hdot
    exact hdot
  have hdisjL : Disjoint L₁ (L₂.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·)) := by
    refine Finset.disjoint_left.mpr fun l₁ hl₁ hmem ↦ ?_
    rcases Finset.mem_image.mp hmem with ⟨l₂, hl₂, heq⟩
    have hev := ht _ (by
      simp only [polys, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inr ⟨(l₁, l₂), ⟨hl₁, hl₂⟩, rfl⟩)
    apply hev
    rw [id_eq, gluingAdjPoly_eval]
    change wP l₁ ⬝ᵥ ((g : Matrix (Fin 3) (Fin 3) K).adjugateᵀ *ᵥ l₂.rep) = 0
    rw [← inverseTranspose_gl_mulVec_dot_eq_zero_iff g]
    have hsm : Matrix.ProjGenLinGroup.inverseTranspose γ • l₂ =
        mk K (((Matrix.GeneralLinearGroup.inverseTranspose g : GL (Fin 3) K) :
          Matrix (Fin 3) (Fin 3) K) *ᵥ l₂.rep)
          ((smul_ne_zero_iff_ne (Matrix.GeneralLinearGroup.inverseTranspose g)).2
            l₂.rep_ne_zero) := by
      conv_lhs => rw [← l₂.mk_rep]
      dsimp only [γ]
      rw [Matrix.ProjGenLinGroup.inverseTranspose_mk, PGL.mk_smul_mk]
      rfl
    have hl₁_orth : l₁.orthogonal (mk K (wP l₁) (hwP l₁).1) := by
      rw [orthogonal_comm]
      conv_rhs => rw [← l₁.mk_rep]
      rw [orthogonal_mk (hwP l₁).1 l₁.rep_ne_zero]
      exact (hwP l₁).2
    have hdot : (Matrix.ProjGenLinGroup.inverseTranspose γ • l₂).orthogonal
        (mk K (wP l₁) (hwP l₁).1) := heq ▸ hl₁_orth
    rw [hsm, orthogonal_comm, orthogonal_mk (hwP l₁).1 _] at hdot
    exact hdot
  have hcross12 : ∀ p₁ ∈ P₁, ∀ l' ∈ L₂.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·),
      ¬ p₁.orthogonal l' := by
    intro p₁ hp₁ l' hl' horth
    rcases Finset.mem_image.mp hl' with ⟨l₂, hl₂, rfl⟩
    have hev := ht _ (by
      simp only [polys, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(p₁, l₂), ⟨hp₁, hl₂⟩, rfl⟩))))
    apply hev
    rw [id_eq, gluingAdjPoly_eval]
    change p₁.rep ⬝ᵥ ((g : Matrix (Fin 3) (Fin 3) K).adjugateᵀ *ᵥ l₂.rep) = 0
    rw [← inverseTranspose_gl_mulVec_dot_eq_zero_iff g]
    conv_lhs at horth => rw [← p₁.mk_rep]
    conv_rhs at horth => rw [← l₂.mk_rep]
    dsimp only [γ] at horth
    rw [Matrix.ProjGenLinGroup.inverseTranspose_mk, PGL.mk_smul_mk, orthogonal_mk] at horth
    exact horth
  have hcross21 : ∀ p' ∈ P₂.image (γ • ·), ∀ l₁ ∈ L₁, ¬ p'.orthogonal l₁ := by
    intro p' hp' l₁ hl₁ horth
    rcases Finset.mem_image.mp hp' with ⟨p₂, hp₂, rfl⟩
    have hev := ht _ (by
      simp only [polys, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inl (Or.inr ⟨(l₁, p₂), ⟨hl₁, hp₂⟩, rfl⟩)))
    apply hev
    rw [id_eq, gluingMulPoly_eval]
    conv_lhs at horth => rw [← p₂.mk_rep]
    conv_rhs at horth => rw [← l₁.mk_rep]
    dsimp only [γ] at horth
    rw [PGL.mk_smul_mk, orthogonal_comm, orthogonal_mk] at horth
    exact horth
  exact ⟨γ, hdisjP, hdisjL,
    isGeomConfig_union_of_disjoint h₁ (h₂.pgl_smul γ) hdisjP hdisjL hcross12 hcross21⟩

/-- **Existence form of disjoint additive gluing**: over an infinite field `K`, geometric
`(n₁)_k` and `(n₂)_k` configurations yield a geometric `(n₁ + n₂)_k` configuration. -/
theorem exists_isGeomConfig_add_pair {K : Type*} [Field K] [Infinite K] {n₁ n₂ k : ℕ}
    {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))} (h₁ : IsGeomConfig n₁ k P₁ L₁)
    (h₂ : IsGeomConfig n₂ k P₂ L₂) :
    ∃ P L : Finset (ℙ K (Fin 3 → K)), IsGeomConfig (n₁ + n₂) k P L := by
  classical
  obtain ⟨_, _, _, hadd⟩ := exists_isGeomConfig_add h₁ h₂
  exact ⟨_, _, hadd⟩

end FiniteAvoidanceAndAdd

/-! ### 2. Pencil Cross-Ratio Invariance Along Dual Lines -/

section PencilCrossRatio

/-- Intersecting a four-line pencil `{ℓ 0, ℓ 1, ℓ 2, ℓ 3}` through `p` with any dual line
`dualLine m` not passing through `p` preserves `lineCrossRatio`. -/
theorem lineCrossRatio_cross_dualLine_eq {K : Type*} [Field K] [DecidableEq K]
    {p m : ℙ K (Fin 3 → K)} (hpm : ¬ p.orthogonal m) (ℓ : Fin 4 → ℙ K (Fin 3 → K))
    (hℓ : ∀ i, p.orthogonal (ℓ i)) :
    lineCrossRatio (finrank_submodule_dualLine m)
      (cross m (ℓ 0)) (cross m (ℓ 1)) (cross m (ℓ 2)) (cross m (ℓ 3)) =
      lineCrossRatio (finrank_submodule_dualLine p) (ℓ 0) (ℓ 1) (ℓ 2) (ℓ 3) := by
  have hm_ne : ∀ i : Fin 4, m ≠ ℓ i := fun i heq ↦ hpm (heq ▸ hℓ i)
  have hmem_p : ∀ i : Fin 4, ℓ i ∈ dualLine p := fun i ↦
    mem_dualLine_iff.mpr (orthogonal_comm.mp (hℓ i))
  have hmem_m : ∀ i : Fin 4, cross m (ℓ i) ∈ dualLine m := fun i ↦
    mem_dualLine_iff.mpr (cross_orthogonal_left (hm_ne i))
  let T : (dualLine p).submodule →ₗ[K] (dualLine m).submodule :=
    { toFun := fun u ↦ ⟨crossProduct m.rep u.1, by
        by_cases hc : crossProduct m.rep u.1 = 0
        · rw [hc]; exact Submodule.zero_mem _
        · rw [Subspace.mem_submodule_iff _ hc, mem_dualLine_iff]
          conv_rhs => rw [← m.mk_rep]
          rw [orthogonal_mk hc m.rep_ne_zero, dotProduct_comm, dot_self_cross]⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (crossProduct m.rep) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (crossProduct m.rep) c u.1) }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, hu⟩ hTu
    have hcr0 : crossProduct m.rep u = 0 := congrArg Subtype.val hTu
    by_cases hu0 : u = 0
    · exact Subtype.ext hu0
    · exfalso
      have hm_eq_u : m = mk K u hu0 := by
        conv_lhs => rw [← m.mk_rep]
        exact (mk_eq_mk_iff_crossProduct_eq_zero m.rep_ne_zero hu0).mpr hcr0
      have hu_p : (mk K u hu0).orthogonal p :=
        mem_dualLine_iff.mp ((Subspace.mem_submodule_iff (dualLine p) hu0).mp hu)
      exact hpm (orthogonal_comm.mp (hm_eq_u ▸ hu_p))
  have hfin : Module.finrank K (dualLine p).submodule =
      Module.finrank K (dualLine m).submodule := by
    rw [finrank_submodule_dualLine, finrank_submodule_dualLine]
  have : Module.Finite K (dualLine p).submodule :=
    Module.finite_of_finrank_eq_succ (finrank_submodule_dualLine p)
  have : Module.Finite K (dualLine m).submodule :=
    Module.finite_of_finrank_eq_succ (finrank_submodule_dualLine m)
  let e₁₂ : (dualLine p).submodule ≃ₗ[K] (dualLine m).submodule :=
    LinearEquiv.ofBijective T
      ⟨hT_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hT_inj⟩
  let e : (Fin 2 → K) ≃ₗ[K] (dualLine p).submodule :=
    (Module.finBasisOfFinrankEq K (dualLine p).submodule
      (finrank_submodule_dualLine p)).equivFun.symm
  let e' : (Fin 2 → K) ≃ₗ[K] (dualLine m).submodule := e.trans e₁₂
  have hpt : ∀ i : Fin 4,
      mapEquiv e'.symm ((Subspace.equivProjectivizationSubmodule (dualLine m)).symm
        ⟨cross m (ℓ i), hmem_m i⟩) =
      mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule (dualLine p)).symm
        ⟨ℓ i, hmem_p i⟩) := fun i ↦ by
    have hv_mem : (ℓ i).rep ∈ (dualLine p).submodule :=
      (Subspace.mem_submodule_iff (dualLine p) (ℓ i).rep_ne_zero).mpr (by simpa using hmem_p i)
    have hcr_ne : crossProduct m.rep (ℓ i).rep ≠ 0 := fun h0 ↦ hm_ne i <| by
      conv_lhs => rw [← m.mk_rep]
      conv_rhs => rw [← (ℓ i).mk_rep]
      exact (mk_eq_mk_iff_crossProduct_eq_zero m.rep_ne_zero (ℓ i).rep_ne_zero).mpr h0
    have hcr_eq : cross m (ℓ i) = mk K (crossProduct m.rep (ℓ i).rep) hcr_ne := by
      conv_lhs => rw [← m.mk_rep, ← (ℓ i).mk_rep]
      exact cross_mk_of_cross_ne_zero m.rep_ne_zero (ℓ i).rep_ne_zero hcr_ne
    have hli : (⟨crossProduct m.rep (ℓ i).rep, (T ⟨(ℓ i).rep, hv_mem⟩).2⟩ :
        (dualLine m).submodule) = e₁₂ ⟨(ℓ i).rep, hv_mem⟩ := rfl
    have hℓ_eq : (⟨ℓ i, hmem_p i⟩ : (dualLine p)) =
        ⟨mk K (ℓ i).rep (ℓ i).rep_ne_zero, by simpa using hmem_p i⟩ :=
      Subtype.ext (ℓ i).mk_rep.symm
    have hcr_sub : (⟨cross m (ℓ i), hmem_m i⟩ : (dualLine m)) =
        ⟨mk K (crossProduct m.rep (ℓ i).rep) hcr_ne, by simpa [← hcr_eq] using hmem_m i⟩ :=
      Subtype.ext hcr_eq
    rw [hcr_sub, hℓ_eq, Subspace.equivProjectivizationSubmodule_symm_mk,
      Subspace.equivProjectivizationSubmodule_symm_mk, mapEquiv_mk, mapEquiv_mk]
    congr 1
    change e.symm (e₁₂.symm _) = _
    rw [hli, e₁₂.symm_apply_apply]
  rw [lineCrossRatio_eq_crossRatio_of_linearEquiv (finrank_submodule_dualLine m) e'
      (hmem_m 0) (hmem_m 1) (hmem_m 2) (hmem_m 3),
    lineCrossRatio_eq_crossRatio_of_linearEquiv (finrank_submodule_dualLine p) e
      (hmem_p 0) (hmem_p 1) (hmem_p 2) (hmem_p 3),
    hpt 0, hpt 1, hpt 2, hpt 3]

end PencilCrossRatio

/-! ### 3. Cross-Ratio Gluing (`n₁ + n₂ - 1`) and `(2n - 1)_4` Self-Gluing -/

section CrossRatioGluing

private lemma mem_dualLine_coordProjPoint_two_iff {K : Type*} [Field K] (p : ℙ K (Fin 3 → K)) :
    p ∈ dualLine (coordProjPoint K 2) ↔ p.rep 2 = 0 := by
  conv_lhs => rw [← p.mk_rep]
  rw [mem_dualLine_iff, coordProjPoint_def, orthogonal_mk p.rep_ne_zero]
  simp [dotProduct, Pi.single_apply]

private lemma rep_coord_ne_zero_of_ne_coordProjPoint_two {K : Type*} [Field K]
    {l : ℙ K (Fin 3 → K)} (hl : l ≠ coordProjPoint K 2) : l.rep 0 ≠ 0 ∨ l.rep 1 ≠ 0 := by
  by_contra h0; push Not at h0
  apply hl
  conv_lhs => rw [← l.mk_rep]
  refine (mk_eq_mk_iff' K _ _ l.rep_ne_zero _).mpr ⟨l.rep 2, ?_⟩
  ext i; fin_cases i <;> simp [h0.1, h0.2]

private lemma exists_pgl_inverseTranspose_smul_eq_coordProjPoint {K : Type*} [Field K]
    (a : ℙ K (Fin 3 → K)) :
    ∃ τ : PGL(Fin 3, K), Matrix.ProjGenLinGroup.inverseTranspose τ • a = coordProjPoint K 2 := by
  let b := Module.finBasisOfFinrankEq K (dualLine a).submodule (finrank_submodule_dualLine a)
  obtain ⟨p_off, hp_off⟩ := exists_not_self_orthogonal a
  have hv2_not : p_off.rep ∉ (dualLine a).submodule := fun hmem ↦ hp_off <| by
    rw [orthogonal_comm, ← mem_dualLine_iff]
    simpa using (Subspace.mem_submodule_iff (dualLine a) p_off.rep_ne_zero).mp hmem
  let v : Fin 3 → Fin 3 → K := ![(b 0).1, (b 1).1, p_off.rep]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc2 : c 2 = 0 := by
      by_contra hc20
      apply hv2_not
      have hcomb : p_off.rep = (-(c 2)⁻¹ * c 0) • (b 0).1 + (-(c 2)⁻¹ * c 1) • (b 1).1 := by
        have hs : c 0 • (b 0).1 + c 1 • (b 1).1 + c 2 • p_off.rep = 0 := by
          simpa [v, Fin.sum_univ_three] using hc
        have hmul : (c 2)⁻¹ • (c 0 • (b 0).1 + c 1 • (b 1).1 + c 2 • p_off.rep) = 0 := by
          rw [hs, smul_zero]
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hc20, one_smul] at hmul
        ext j
        have hj := congrFun hmul j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        linear_combination hj
      rw [hcomb]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (b 0).2) (Submodule.smul_mem _ _ (b 1).2)
    have h01 : c 0 • b 0 + c 1 • b 1 = 0 := by
      apply Subtype.ext
      have hs : c 0 • (b 0).1 + c 1 • (b 1).1 + c 2 • p_off.rep = 0 := by
        simpa [v, Fin.sum_univ_three] using hc
      simpa [hc2] using hs
    have hc01 := Fintype.linearIndependent_iff.mp b.linearIndependent ![c 0, c 1] (by
      simpa [Fin.sum_univ_two] using h01)
    intro i; fin_cases i
    · exact hc01 0
    · exact hc01 1
    · exact hc2
  let B : Matrix (Fin 3) (Fin 3) K := (Matrix.of v)ᵀ
  have hdetBT : (Matrix.of v).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_row_iff_isUnit).mp hli)).ne_zero
  have hdetB : B.det ≠ 0 := by rwa [Matrix.det_transpose]
  let g : GL (Fin 3) K := Matrix.GeneralLinearGroup.mkOfDetNeZero B hdetB
  let τ : PGL(Fin 3, K) := Matrix.ProjGenLinGroup.mk g⁻¹
  have hsub : (τ • dualLine a).submodule ≤ (dualLine (coordProjPoint K 2)).submodule := by
    rw [submodule_projGenLinGroup_mk_smul, Submodule.map_le_iff_le_comap]
    intro x hx
    let c0 : K := b.repr ⟨x, hx⟩ 0
    let c1 : K := b.repr ⟨x, hx⟩ 1
    have hrep := b.sum_repr ⟨x, hx⟩
    have hx_eq : x = c0 • (b 0).1 + c1 • (b 1).1 := by
      have hval : x = (∑ i : Fin 2, (b.repr ⟨x, hx⟩) i • b i).1 :=
        (congrArg Subtype.val hrep).symm
      rw [hval, Fin.sum_univ_two]
      rfl
    have hBmul : B *ᵥ ![c0, c1, 0] = x := by
      calc B *ᵥ ![c0, c1, 0]
          = c0 • (b 0).1 + c1 • (b 1).1 := by
            ext i
            simp only [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
              Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, v,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ = x := hx_eq.symm
    have hginv : (DistribMulAction.toLinearEquiv K (Fin 3 → K) g⁻¹) x = ![c0, c1, 0] := by
      change ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ x = _
      calc ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ x
          = ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ (B *ᵥ ![c0, c1, 0]) := by
            rw [hBmul]
        _ = (((g⁻¹ : GL (Fin 3) K) * g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ
              ![c0, c1, 0] := by
            rw [Matrix.mulVec_mulVec]; rfl
        _ = ![c0, c1, 0] := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [Submodule.mem_comap]
    change (DistribMulAction.toLinearEquiv K (Fin 3 → K) g⁻¹) x ∈ _
    rw [hginv]
    by_cases h0 : (![c0, c1, (0 : K)] : Fin 3 → K) = 0
    · rw [h0]; exact Submodule.zero_mem _
    · rw [Subspace.mem_submodule_iff _ h0, mem_dualLine_coordProjPoint_two_iff]
      obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K ![c0, c1, 0] h0
      simpa using (congrFun hc 2).symm
  have hfin : Module.finrank K (τ • dualLine a).submodule =
      Module.finrank K (dualLine (coordProjPoint K 2)).submodule := by
    rw [finrank_submodule_pgl_smul, finrank_submodule_dualLine, finrank_submodule_dualLine]
  have hline : τ • dualLine a = dualLine (coordProjPoint K 2) :=
    Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq hsub hfin)
  rw [pgl_smul_dualLine'] at hline
  exact ⟨τ, dualLine_injective hline⟩

private def liftMat2To3 {K : Type*} [Zero K] [One K] (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![M 0 0, M 0 1, 0], ![M 1 0, M 1 1, 0], ![0, 0, 1]]

private lemma liftMat2To3_mul {K : Type*} [CommRing K] (M N : Matrix (Fin 2) (Fin 2) K) :
    liftMat2To3 M * liftMat2To3 N = liftMat2To3 (M * N) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [liftMat2To3, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma liftMat2To3_one {K : Type*} [Zero K] [One K] :
    liftMat2To3 (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liftMat2To3]

private lemma exists_pgl_coordProjPoint_of_lineCrossRatio_eq {K : Type*} [Field K]
    {q r : Fin 4 → ℙ K (Fin 3 → K)} (hq_inj : Function.Injective q)
    (hr_inj : Function.Injective r) (hq_mem : ∀ i, q i ∈ dualLine (coordProjPoint K 2))
    (hr_mem : ∀ i, r i ∈ dualLine (coordProjPoint K 2))
    (hcr : lineCrossRatio (finrank_submodule_dualLine (coordProjPoint K 2))
        (q 0) (q 1) (q 2) (q 3) =
      lineCrossRatio (finrank_submodule_dualLine (coordProjPoint K 2))
        (r 0) (r 1) (r 2) (r 3)) :
    ∃ σ : PGL(Fin 3, K),
      Matrix.ProjGenLinGroup.inverseTranspose σ • coordProjPoint K 2 = coordProjPoint K 2 ∧
      ∀ i : Fin 4, σ • q i = r i := by
  classical
  let eZ : (Fin 2 → K) ≃ₗ[K] (dualLine (coordProjPoint K 2)).submodule :=
    { toFun := fun u ↦ ⟨![u 0, u 1, 0], by
        by_cases hu : (![u 0, u 1, (0 : K)] : Fin 3 → K) = 0
        · rw [hu]; exact Submodule.zero_mem _
        · rw [Subspace.mem_submodule_iff _ hu, mem_dualLine_iff, coordProjPoint_def,
            orthogonal_mk hu]
          simp [dotProduct, Pi.single_apply]⟩
      invFun := fun v ↦ ![v.1 0, v.1 1]
      map_add' := fun u v ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      map_smul' := fun c u ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      left_inv := fun u ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun v ↦ by
        apply Subtype.ext
        have hv2 : v.1 2 = 0 := by
          by_cases hv0 : v.1 = 0
          · simp [hv0]
          · have hsingle : (Pi.single 2 (1 : K) : Fin 3 → K) ≠ 0 := fun h ↦
              one_ne_zero (α := K) (by simpa using congrFun h 2)
            have h0 : v.1 ⬝ᵥ Pi.single 2 (1 : K) = 0 := by
              rw [← orthogonal_mk hv0 hsingle, ← coordProjPoint_def]
              exact mem_dualLine_iff.mp ((Subspace.mem_submodule_iff _ hv0).mp v.2)
            simpa [dotProduct, Pi.single_apply] using h0
        ext i; fin_cases i <;> simp [hv2] }
  let toTwo (p : ℙ K (Fin 3 → K)) (hp : p ∈ dualLine (coordProjPoint K 2)) : ℙ K (Fin 2 → K) :=
    mapEquiv eZ.symm ((Subspace.equivProjectivizationSubmodule (dualLine (coordProjPoint K 2))).symm
      ⟨p, hp⟩)
  have htoTwo_inj : ∀ {p₁ p₂ : ℙ K (Fin 3 → K)} {hp₁ : p₁ ∈ dualLine (coordProjPoint K 2)}
      {hp₂ : p₂ ∈ dualLine (coordProjPoint K 2)}, toTwo p₁ hp₁ = toTwo p₂ hp₂ → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ h
    exact congrArg Subtype.val <|
      (Subspace.equivProjectivizationSubmodule _).symm.injective ((mapEquiv eZ.symm).injective h)
  let zq : Fin 4 → OnePoint K :=
    fun i ↦ (OnePoint.equivProjectivization K).symm (toTwo (q i) (hq_mem i))
  let zr : Fin 4 → OnePoint K :=
    fun i ↦ (OnePoint.equivProjectivization K).symm (toTwo (r i) (hr_mem i))
  have hzq_inj : Function.Injective zq := fun i j hij ↦
    hq_inj (htoTwo_inj ((OnePoint.equivProjectivization K).symm.injective hij))
  have hzr_inj : Function.Injective zr := fun i j hij ↦
    hr_inj (htoTwo_inj ((OnePoint.equivProjectivization K).symm.injective hij))
  have hcr_q : OnePoint.projCrossRatio (zq 0) (zq 1) (zq 2) (zq 3) =
      lineCrossRatio (finrank_submodule_dualLine (coordProjPoint K 2))
        (q 0) (q 1) (q 2) (q 3) := by
    rw [OnePoint.crossRatio_def,
      (OnePoint.equivProjectivization K).apply_symm_apply,
      (OnePoint.equivProjectivization K).apply_symm_apply,
      (OnePoint.equivProjectivization K).apply_symm_apply,
      (OnePoint.equivProjectivization K).apply_symm_apply,
      ← lineCrossRatio_eq_crossRatio_of_linearEquiv
          (finrank_submodule_dualLine (coordProjPoint K 2))
        eZ (hq_mem 0) (hq_mem 1) (hq_mem 2) (hq_mem 3)]
  have hcr_r : OnePoint.projCrossRatio (zr 0) (zr 1) (zr 2) (zr 3) =
      lineCrossRatio (finrank_submodule_dualLine (coordProjPoint K 2))
        (r 0) (r 1) (r 2) (r 3) := by
    rw [OnePoint.crossRatio_def,
      (OnePoint.equivProjectivization K).apply_symm_apply,
      (OnePoint.equivProjectivization K).apply_symm_apply,
      (OnePoint.equivProjectivization K).apply_symm_apply,
      (OnePoint.equivProjectivization K).apply_symm_apply,
      ← lineCrossRatio_eq_crossRatio_of_linearEquiv
          (finrank_submodule_dualLine (coordProjPoint K 2))
        eZ (hr_mem 0) (hr_mem 1) (hr_mem 2) (hr_mem 3)]
  obtain ⟨γ₂, hγ₂⟩ := (OnePoint.exists_pgl_smul_four_iff_crossRatio_eq
    (hzq_inj.ne (by decide)) (hzq_inj.ne (by decide)) (hzq_inj.ne (by decide))
    (hzr_inj.ne (by decide)) (hzr_inj.ne (by decide)) (hzr_inj.ne (by decide))).mpr
    (hcr_q.trans (hcr.trans hcr_r.symm))
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ₂
  have hA_two : ∀ i : Fin 4, A • toTwo (q i) (hq_mem i) = toTwo (r i) (hr_mem i) := fun i ↦ by
    have hsm : Matrix.ProjGenLinGroup.mk A • zq i = zr i := by
      fin_cases i <;> [exact hγ₂.1; exact hγ₂.2.1; exact hγ₂.2.2.1; exact hγ₂.2.2.2]
    rw [OnePoint.pglMk_smul] at hsm
    have heq := congrArg (OnePoint.equivProjectivization K) hsm
    rw [OnePoint.equivProjectivization_smul,
      (OnePoint.equivProjectivization K).apply_symm_apply,
      (OnePoint.equivProjectivization K).apply_symm_apply] at heq
    exact heq
  let gA : GL (Fin 3) K :=
    { val := liftMat2To3 (A : Matrix (Fin 2) (Fin 2) K)
      inv := liftMat2To3 ((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
      val_inv := by rw [liftMat2To3_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        liftMat2To3_one]
      inv_val := by rw [liftMat2To3_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        liftMat2To3_one] }
  let σ : PGL(Fin 3, K) := Matrix.ProjGenLinGroup.mk gA
  refine ⟨σ, ?_, fun i ↦ ?_⟩
  · rw [Matrix.ProjGenLinGroup.inverseTranspose_mk, coordProjPoint_def, PGL.mk_smul_mk]
    refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, ?_⟩
    rw [one_smul]
    change Pi.single 2 1 = ((Matrix.GeneralLinearGroup.inverseTranspose gA : GL (Fin 3) K) :
      Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 2 1
    rw [Matrix.GeneralLinearGroup.coe_inverseTranspose]
    ext j; fin_cases j <;>
      simp [gA, liftMat2To3, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.single_apply]
  · have hq2 : (q i).rep 2 = 0 := (mem_dualLine_coordProjPoint_two_iff _).mp (hq_mem i)
    have hr2 : (r i).rep 2 = 0 := (mem_dualLine_coordProjPoint_two_iff _).mp (hr_mem i)
    have hqi_sub : (⟨q i, hq_mem i⟩ : (dualLine (coordProjPoint K 2))) =
        ⟨mk K (q i).rep (q i).rep_ne_zero, by simpa using hq_mem i⟩ :=
      Subtype.ext (q i).mk_rep.symm
    have hri_sub : (⟨r i, hr_mem i⟩ : (dualLine (coordProjPoint K 2))) =
        ⟨mk K (r i).rep (r i).rep_ne_zero, by simpa using hr_mem i⟩ :=
      Subtype.ext (r i).mk_rep.symm
    have hvq : ![(q i).rep 0, (q i).rep 1] ≠ 0 := fun h0 ↦ (q i).rep_ne_zero <| by
      ext j; fin_cases j <;> [exact congrFun h0 0; exact congrFun h0 1; exact hq2]
    have hvr : ![(r i).rep 0, (r i).rep 1] ≠ 0 := fun h0 ↦ (r i).rep_ne_zero <| by
      ext j; fin_cases j <;> [exact congrFun h0 0; exact congrFun h0 1; exact hr2]
    have hq_two_eq : toTwo (q i) (hq_mem i) = mk K ![(q i).rep 0, (q i).rep 1] hvq := by
      dsimp [toTwo, mapEquiv]
      rw [hqi_sub, Subspace.equivProjectivizationSubmodule_symm_mk, Projectivization.map_mk]
      rfl
    have hr_two_eq : toTwo (r i) (hr_mem i) = mk K ![(r i).rep 0, (r i).rep 1] hvr := by
      dsimp [toTwo, mapEquiv]
      rw [hri_sub, Subspace.equivProjectivizationSubmodule_symm_mk, Projectivization.map_mk]
      rfl
    have hA_i := hA_two i
    rw [hq_two_eq, hr_two_eq, smul_mk] at hA_i
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp hA_i
    conv_lhs => rw [← (q i).mk_rep]
    conv_rhs => rw [← (r i).mk_rep]
    rw [PGL.mk_smul_mk]
    refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, ?_⟩
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    ext j; fin_cases j
    · simpa [gA, liftMat2To3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, hq2] using hc0
    · simpa [gA, liftMat2To3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, hq2] using hc1
    · simp [gA, liftMat2To3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hq2, hr2]

private def shearMat {K : Type*} [Field K] (t : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![1, 0, t], ![0, 1, t ^ 2], ![0, 0, 1]]

private def shearInvMat {K : Type*} [Field K] (t : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![1, 0, -t], ![0, 1, -(t ^ 2)], ![0, 0, 1]]

private def shearGL {K : Type*} [Field K] (t : K) : GL (Fin 3) K where
  val := shearMat t
  inv := shearInvMat t
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [shearMat, shearInvMat, Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [shearMat, shearInvMat, Matrix.mul_apply, Fin.sum_univ_three]

private def shearPGL {K : Type*} [Field K] (t : K) : PGL(Fin 3, K) :=
  Matrix.ProjGenLinGroup.mk (shearGL t)

private lemma shearPGL_smul_eq_of_mem_dualLine {K : Type*} [Field K] (t : K)
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ dualLine (coordProjPoint K 2)) :
    shearPGL t • p = p := by
  have hp2 : p.rep 2 = 0 := (mem_dualLine_coordProjPoint_two_iff p).mp hp
  conv_lhs => rw [← p.mk_rep]
  conv_rhs => rw [← p.mk_rep]
  rw [shearPGL, PGL.mk_smul_mk]
  refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  ext i; fin_cases i <;>
    simp [shearGL, shearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hp2]

private lemma inverseTranspose_shearPGL_smul_coordProjPoint {K : Type*} [Field K] (t : K) :
    Matrix.ProjGenLinGroup.inverseTranspose (shearPGL t) • coordProjPoint K 2 =
      coordProjPoint K 2 := by
  rw [shearPGL, Matrix.ProjGenLinGroup.inverseTranspose_mk, coordProjPoint_def, PGL.mk_smul_mk]
  refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  change Pi.single 2 1 = ((Matrix.GeneralLinearGroup.inverseTranspose (shearGL t) :
    GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 2 1
  rw [Matrix.GeneralLinearGroup.coe_inverseTranspose]
  ext i; fin_cases i <;>
    simp [shearGL, shearInvMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.single_apply]

private lemma exists_shear_avoid {K : Type*} [Field K] [Infinite K]
    (S_pts T_pts S_lines T_lines : Finset (ℙ K (Fin 3 → K)))
    (hS_pts : ∀ p ∈ S_pts, p ∉ dualLine (coordProjPoint K 2))
    (hT_pts : ∀ q ∈ T_pts, q ∉ dualLine (coordProjPoint K 2))
    (hS_lines : ∀ l ∈ S_lines, l ≠ coordProjPoint K 2)
    (hT_lines : ∀ l ∈ T_lines, l ≠ coordProjPoint K 2) :
    ∃ t : K,
      (∀ p ∈ S_pts, ∀ q ∈ T_pts, shearPGL t • q ≠ p) ∧
      (∀ q ∈ T_pts, ∀ l ∈ S_lines, ¬ (shearPGL t • q).orthogonal l) ∧
      (∀ p ∈ S_pts, ∀ l ∈ T_lines,
        ¬ p.orthogonal (Matrix.ProjGenLinGroup.inverseTranspose (shearPGL t) • l)) ∧
      (∀ l₁ ∈ S_lines, ∀ l₂ ∈ T_lines,
        Matrix.ProjGenLinGroup.inverseTranspose (shearPGL t) • l₂ ≠ l₁) := by
  classical
  let w_pt : ℙ K (Fin 3 → K) → Fin 3 → K := fun p ↦ ![-p.rep 2, 0, p.rep 0]
  let u_ln : ℙ K (Fin 3 → K) → Fin 3 → K := fun l ↦
    if l.rep 0 ≠ 0 then ![-l.rep 2, 0, l.rep 0] else ![0, -l.rep 2, l.rep 1]
  let polyMul : (Fin 3 → K) → (Fin 3 → K) → Polynomial K := fun w q ↦
    Polynomial.C (w ⬝ᵥ q) + Polynomial.C (w 0 * q 2) * Polynomial.X +
      Polynomial.C (w 1 * q 2) * Polynomial.X ^ 2
  let polyInvT : (Fin 3 → K) → (Fin 3 → K) → Polynomial K := fun u l ↦
    Polynomial.C (u ⬝ᵥ l) + Polynomial.C (-(u 2 * l 0)) * Polynomial.X +
      Polynomial.C (-(u 2 * l 1)) * Polynomial.X ^ 2
  let polys : Finset (Polynomial K) :=
    (T_pts ×ˢ S_lines).image (fun x ↦ polyMul x.2.rep x.1.rep) ∪
    (S_pts ×ˢ T_pts).image (fun x ↦ polyMul (w_pt x.1) x.2.rep) ∪
    (S_pts ×ˢ T_lines).image (fun x ↦ polyInvT x.1.rep x.2.rep) ∪
    (S_lines ×ˢ T_lines).image (fun x ↦ polyInvT (u_ln x.1) x.2.rep)
  have hpolys : ∀ f ∈ polys, f ≠ 0 := fun f hf ↦ by
    simp only [polys, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hf
    rcases hf with ((⟨⟨q, l⟩, ⟨hq, hl⟩, rfl⟩ | ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩) |
      ⟨⟨p, l⟩, ⟨hp, hl⟩, rfl⟩) | ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂⟩, rfl⟩
    · have hq2 : q.rep 2 ≠ 0 :=
        mt (mem_dualLine_coordProjPoint_two_iff q).mpr (hT_pts q hq)
      rcases rep_coord_ne_zero_of_ne_coordProjPoint_two (hS_lines l hl) with h0 | h1
      · exact quadPoly_ne_zero (Or.inr (Or.inl (mul_ne_zero h0 hq2)))
      · exact quadPoly_ne_zero (Or.inr (Or.inr (mul_ne_zero h1 hq2)))
    · have hp2 : p.rep 2 ≠ 0 :=
        mt (mem_dualLine_coordProjPoint_two_iff p).mpr (hS_pts p hp)
      have hq2 : q.rep 2 ≠ 0 :=
        mt (mem_dualLine_coordProjPoint_two_iff q).mpr (hT_pts q hq)
      exact quadPoly_ne_zero (Or.inr (Or.inl (mul_ne_zero (neg_ne_zero.mpr hp2) hq2)))
    · have hp2 : p.rep 2 ≠ 0 :=
        mt (mem_dualLine_coordProjPoint_two_iff p).mpr (hS_pts p hp)
      rcases rep_coord_ne_zero_of_ne_coordProjPoint_two (hT_lines l hl) with h0 | h1
      · exact quadPoly_ne_zero (Or.inr (Or.inl (neg_ne_zero.mpr (mul_ne_zero hp2 h0))))
      · exact quadPoly_ne_zero (Or.inr (Or.inr (neg_ne_zero.mpr (mul_ne_zero hp2 h1))))
    · have hu2 : u_ln l₁ 2 ≠ 0 := by
        dsimp [u_ln]
        rcases rep_coord_ne_zero_of_ne_coordProjPoint_two (hS_lines l₁ hl₁) with h0 | h1
        · simp [h0]
        · split_ifs with h0 <;> simp [h0, h1]
      rcases rep_coord_ne_zero_of_ne_coordProjPoint_two (hT_lines l₂ hl₂) with h0 | h1
      · exact quadPoly_ne_zero (Or.inr (Or.inl (neg_ne_zero.mpr (mul_ne_zero hu2 h0))))
      · exact quadPoly_ne_zero (Or.inr (Or.inr (neg_ne_zero.mpr (mul_ne_zero hu2 h1))))
  obtain ⟨t, ht⟩ := exists_avoid_poly_finset polys id hpolys
  have hev_mul : ∀ w q : Fin 3 → K,
      (polyMul w q).eval t = w ⬝ᵥ (shearMat t *ᵥ q) := fun w q ↦ by
    simp only [polyMul, shearMat, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hev_invT : ∀ u l : Fin 3 → K,
      (polyInvT u l).eval t =
        u ⬝ᵥ (((Matrix.GeneralLinearGroup.inverseTranspose (shearGL t) : GL (Fin 3) K) :
          Matrix (Fin 3) (Fin 3) K) *ᵥ l) := fun u l ↦ by
    have hinv : (((shearGL t)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = shearInvMat t := rfl
    rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, hinv]
    simp only [polyInvT, shearInvMat, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq heq
    have hp2 : p.rep 2 ≠ 0 := mt (mem_dualLine_coordProjPoint_two_iff p).mpr (hS_pts p hp)
    have hw_ne : w_pt p ≠ 0 := fun h0 ↦ hp2 <| by
      have h00 := congrFun h0 0; simpa [w_pt] using h00
    have hw_dot : w_pt p ⬝ᵥ p.rep = 0 := by
      simp [w_pt, dotProduct, Fin.sum_univ_three]; ring
    have hev := ht _ (by
      simp only [polys, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inl (Or.inr ⟨(p, q), ⟨hp, hq⟩, rfl⟩)))
    apply hev; rw [id_eq, hev_mul]
    have hdot_p : p.orthogonal (mk K (w_pt p) hw_ne) := by
      conv_lhs => rw [← p.mk_rep]
      rw [orthogonal_mk p.rep_ne_zero hw_ne, dotProduct_comm]
      exact hw_dot
    have hdot : (shearPGL t • q).orthogonal (mk K (w_pt p) hw_ne) := heq ▸ hdot_p
    conv_lhs at hdot => rw [← q.mk_rep]
    rw [shearPGL, PGL.mk_smul_mk, orthogonal_comm, orthogonal_mk hw_ne _] at hdot
    exact hdot
  · intro q hq l hl horth
    have hev := ht _ (by
      simp only [polys, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inl (Or.inl ⟨(q, l), ⟨hq, hl⟩, rfl⟩)))
    apply hev; rw [id_eq, hev_mul]
    conv_lhs at horth => rw [← q.mk_rep]
    conv_rhs at horth => rw [← l.mk_rep]
    rw [shearPGL, PGL.mk_smul_mk, orthogonal_comm, orthogonal_mk l.rep_ne_zero _] at horth
    exact horth
  · intro p hp l hl horth
    have hev := ht _ (by
      simp only [polys, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inr ⟨(p, l), ⟨hp, hl⟩, rfl⟩))
    apply hev; rw [id_eq, hev_invT]
    conv_lhs at horth => rw [← p.mk_rep]
    conv_rhs at horth => rw [← l.mk_rep]
    rw [shearPGL, Matrix.ProjGenLinGroup.inverseTranspose_mk, PGL.mk_smul_mk,
      orthogonal_mk p.rep_ne_zero _] at horth
    exact horth
  · intro l₁ hl₁ l₂ hl₂ heq
    have hu_ne : u_ln l₁ ≠ 0 := by
      dsimp [u_ln]
      split_ifs with h0
      · have h1 : l₁.rep 1 ≠ 0 :=
          (rep_coord_ne_zero_of_ne_coordProjPoint_two (hS_lines l₁ hl₁)).resolve_left
            (not_not.mpr h0)
        exact fun h ↦ h1 (by simpa using congrFun h 2)
      · exact fun h ↦ h0 (by simpa using congrFun h 2)
    have hu_dot : u_ln l₁ ⬝ᵥ l₁.rep = 0 := by
      dsimp [u_ln]; split_ifs <;> simp [dotProduct, Fin.sum_univ_three] <;> ring
    have hev := ht _ (by
      simp only [polys, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inr ⟨(l₁, l₂), ⟨hl₁, hl₂⟩, rfl⟩)
    apply hev; rw [id_eq, hev_invT]
    have hdot_l : (mk K (u_ln l₁) hu_ne).orthogonal l₁ := by
      conv_rhs => rw [← l₁.mk_rep]
      rw [orthogonal_mk hu_ne l₁.rep_ne_zero]
      exact hu_dot
    have hdot : (mk K (u_ln l₁) hu_ne).orthogonal
        (Matrix.ProjGenLinGroup.inverseTranspose (shearPGL t) • l₂) := heq ▸ hdot_l
    conv_rhs at hdot => rw [← l₂.mk_rep]
    rw [shearPGL, Matrix.ProjGenLinGroup.inverseTranspose_mk, PGL.mk_smul_mk,
      orthogonal_mk hu_ne _] at hdot
    exact hdot

/-- **Cross-ratio gluing for `k = 4`**: given geometric `(n₁)_4` and `(n₂)_4` configurations
`(P₁, L₁)` and `(P₂, L₂)` over an infinite field `K`, if a point `p₀ ∈ P₁` has four incident lines
`ℓ 0, ℓ 1, ℓ 2, ℓ 3 ∈ L₁` with the same `lineCrossRatio` as four points `q 0, q 1, q 2, q 3 ∈ P₂`
on a line `m₀ ∈ L₂`, then there exists a geometric `(n₁ + n₂ - 1)_4` configuration in
`ℙ K (Fin 3 → K)`. -/
theorem exists_isGeomConfig_add_sub_one_of_crossRatio {K : Type*} [Field K] [Infinite K]
    {n₁ n₂ : ℕ} {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))}
    (h₁ : IsGeomConfig n₁ 4 P₁ L₁) (h₂ : IsGeomConfig n₂ 4 P₂ L₂)
    {p₀ : ℙ K (Fin 3 → K)} (hp₀ : p₀ ∈ P₁)
    {ℓ : Fin 4 → ℙ K (Fin 3 → K)} (hℓ_inj : Function.Injective ℓ)
    (hℓ_mem : ∀ i, ℓ i ∈ L₁ ∧ p₀.orthogonal (ℓ i))
    {m₀ : ℙ K (Fin 3 → K)} (hm₀ : m₀ ∈ L₂)
    {q : Fin 4 → ℙ K (Fin 3 → K)} (hq_inj : Function.Injective q)
    (hq_mem : ∀ i, q i ∈ P₂ ∧ (q i).orthogonal m₀)
    (hcr : lineCrossRatio (finrank_submodule_dualLine p₀) (ℓ 0) (ℓ 1) (ℓ 2) (ℓ 3) =
      lineCrossRatio (finrank_submodule_dualLine m₀) (q 0) (q 1) (q 2) (q 3)) :
    ∃ P L : Finset (ℙ K (Fin 3 → K)), IsGeomConfig (n₁ + n₂ - 1) 4 P L := by
  classical
  obtain ⟨hP₁, hL₁, hdP₁, hdL₁⟩ := isGeomConfig_iff.mp h₁
  obtain ⟨hP₂, hL₂, hdP₂, hdL₂⟩ := isGeomConfig_iff.mp h₂
  have hl_inc_iff : ∀ l ∈ L₁, p₀.orthogonal l ↔ ∃ i : Fin 4, l = ℓ i := fun l hl ↦ by
    have hsub : Finset.univ.image ℓ ⊆ {x ∈ L₁ | p₀.orthogonal x} := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr (hℓ_mem i)
    have hcard_eq : (Finset.univ.image ℓ).card = {x ∈ L₁ | p₀.orthogonal x}.card := by
      rw [Finset.card_image_of_injective _ hℓ_inj, Finset.card_fin, hdP₁ p₀ hp₀]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    constructor
    · intro hpo
      have hx : l ∈ Finset.univ.image ℓ := heq ▸ Finset.mem_filter.mpr ⟨hl, hpo⟩
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact (hℓ_mem i).2
  have hq_inc_iff : ∀ x ∈ P₂, x.orthogonal m₀ ↔ ∃ i : Fin 4, x = q i := fun x hx ↦ by
    have hsub : Finset.univ.image q ⊆ {y ∈ P₂ | y.orthogonal m₀} := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr (hq_mem i)
    have hcard_eq : (Finset.univ.image q).card = {y ∈ P₂ | y.orthogonal m₀}.card := by
      rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin, hdL₂ m₀ hm₀]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    constructor
    · intro hxm
      have hy : x ∈ Finset.univ.image q := heq ▸ Finset.mem_filter.mpr ⟨hx, hxm⟩
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact (hq_mem i).2
  have hex_on_line : ∀ l : ℙ K (Fin 3 → K), ∃ x : ℙ K (Fin 3 → K), x.orthogonal l := fun l ↦ by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (dualLine l).submodule)
      (fun hb ↦ by have := finrank_submodule_dualLine l; rw [hb, finrank_bot] at this; omega)
    exact ⟨mk K v hv0, mem_dualLine_iff.mp ((Subspace.mem_submodule_iff _ hv0).mp hv)⟩
  let ptOnLine : ℙ K (Fin 3 → K) → ℙ K (Fin 3 → K) := fun l ↦ (hex_on_line l).choose
  have hptOnLine : ∀ l, (ptOnLine l).orthogonal l := fun l ↦ (hex_on_line l).choose_spec
  let S_avoid : Finset (ℙ K (Fin 3 → K)) :=
    P₁ ∪ L₁.image ptOnLine ∪ L₁.offDiag.image (fun x ↦ cross x.1 x.2)
  obtain ⟨m', hm'⟩ := exists_not_orthogonal_finset S_avoid
  have hm'_P₁ : ∀ p ∈ P₁, ¬ p.orthogonal m' := fun p hp ↦
    hm' p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hm'_p₀ : ¬ p₀.orthogonal m' := hm'_P₁ p₀ hp₀
  have hm'_L₁ : ∀ l ∈ L₁, m' ≠ l := fun l hl heq ↦
    hm' (ptOnLine l) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hl))) (heq ▸ hptOnLine l)
  have hm'_inter : ∀ l₁ ∈ L₁, ∀ l₂ ∈ L₁, l₁ ≠ l₂ → ¬ (cross l₁ l₂).orthogonal m' :=
    fun l₁ hl₁ l₂ hl₂ hne ↦ hm' (cross l₁ l₂) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(l₁, l₂), Finset.mem_offDiag.mpr ⟨hl₁, hl₂, hne⟩, rfl⟩))
  let r : Fin 4 → ℙ K (Fin 3 → K) := fun i ↦ cross m' (ℓ i)
  have hr_orth_m' : ∀ i : Fin 4, (r i).orthogonal m' := fun i ↦
    cross_orthogonal_left (hm'_L₁ (ℓ i) (hℓ_mem i).1)
  have hr_orth_self : ∀ i : Fin 4, (r i).orthogonal (ℓ i) := fun i ↦
    cross_orthogonal_right (hm'_L₁ (ℓ i) (hℓ_mem i).1)
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    have h1 : (r i).orthogonal (ℓ i) := hr_orth_self i
    have h2 : (r i).orthogonal (ℓ j) := hij ▸ hr_orth_self j
    have heq := Configuration.ofField.eq_or_eq_of_orthogonal h1 (hℓ_mem i).2 h2 (hℓ_mem j).2
    exact hℓ_inj (heq.resolve_left fun hrip ↦ hm'_p₀ (hrip ▸ hr_orth_m' i))
  have hr_not_P₁ : ∀ i : Fin 4, r i ∉ P₁ := fun i hi ↦ hm'_P₁ (r i) hi (hr_orth_m' i)
  have hr_orth_L₁_iff : ∀ i : Fin 4, ∀ l ∈ L₁, (r i).orthogonal l ↔ l = ℓ i := fun i l hl ↦ by
    refine ⟨fun horth ↦ ?_, fun heq ↦ heq ▸ hr_orth_self i⟩
    by_contra hne
    have hr_eq : r i = cross l (ℓ i) :=
      (mem_dualLine_and_mem_dualLine_iff_eq_cross hne).mp
        ⟨mem_dualLine_iff.mpr horth, mem_dualLine_iff.mpr (hr_orth_self i)⟩
    exact hm'_inter l hl (ℓ i) (hℓ_mem i).1 hne (hr_eq ▸ hr_orth_m' i)
  have hcr_r : lineCrossRatio (finrank_submodule_dualLine m') (r 0) (r 1) (r 2) (r 3) =
      lineCrossRatio (finrank_submodule_dualLine m₀) (q 0) (q 1) (q 2) (q 3) := by
    dsimp only [r]
    rw [lineCrossRatio_cross_dualLine_eq hm'_p₀ ℓ (fun i ↦ (hℓ_mem i).2), hcr]
  obtain ⟨τ₀, hτ₀⟩ := exists_pgl_inverseTranspose_smul_eq_coordProjPoint m₀
  obtain ⟨τ₁, hτ₁⟩ := exists_pgl_inverseTranspose_smul_eq_coordProjPoint m'
  have hq_mem' : ∀ i : Fin 4, τ₀ • q i ∈ dualLine (coordProjPoint K 2) := fun i ↦ by
    rw [← hτ₀, ← pgl_smul_dualLine', smul_mem_projGenLinGroup_smul_subspace_iff, mem_dualLine_iff]
    exact (hq_mem i).2
  have hr_mem' : ∀ i : Fin 4, τ₁ • r i ∈ dualLine (coordProjPoint K 2) := fun i ↦ by
    rw [← hτ₁, ← pgl_smul_dualLine', smul_mem_projGenLinGroup_smul_subspace_iff, mem_dualLine_iff]
    exact hr_orth_m' i
  have hcr_norm : lineCrossRatio (finrank_submodule_dualLine (coordProjPoint K 2))
        (τ₀ • q 0) (τ₀ • q 1) (τ₀ • q 2) (τ₀ • q 3) =
      lineCrossRatio (finrank_submodule_dualLine (coordProjPoint K 2))
        (τ₁ • r 0) (τ₁ • r 1) (τ₁ • r 2) (τ₁ • r 3) := by
    have h0 := lineCrossRatio_pgl_smul (finrank_submodule_dualLine m₀) τ₀ (q 0) (q 1) (q 2) (q 3)
      (hgL := by rw [pgl_smul_dualLine', hτ₀]; exact finrank_submodule_dualLine _)
    have h1 := lineCrossRatio_pgl_smul (finrank_submodule_dualLine m') τ₁ (r 0) (r 1) (r 2) (r 3)
      (hgL := by rw [pgl_smul_dualLine', hτ₁]; exact finrank_submodule_dualLine _)
    rw [lineCrossRatio_congr _ (finrank_submodule_dualLine (coordProjPoint K 2))
      (by rw [pgl_smul_dualLine', hτ₀])] at h0
    rw [lineCrossRatio_congr _ (finrank_submodule_dualLine (coordProjPoint K 2))
      (by rw [pgl_smul_dualLine', hτ₁])] at h1
    rw [h0, h1, ← hcr_r]
  obtain ⟨σ, hσ_m, hσ_pts⟩ := exists_pgl_coordProjPoint_of_lineCrossRatio_eq
    ((MulAction.injective τ₀).comp hq_inj) ((MulAction.injective τ₁).comp hr_inj)
    hq_mem' hr_mem' hcr_norm
  let S_pts := P₁.image (τ₁ • ·)
  let T_pts := (P₂.filter fun x ↦ ∀ i, x ≠ q i).image ((σ * τ₀) • ·)
  let S_lines := L₁.image (Matrix.ProjGenLinGroup.inverseTranspose τ₁ • ·)
  let T_lines := (L₂.erase m₀).image (Matrix.ProjGenLinGroup.inverseTranspose (σ * τ₀) • ·)
  have hS_pts : ∀ p ∈ S_pts, p ∉ dualLine (coordProjPoint K 2) := by
    intro p hp hmem
    rcases Finset.mem_image.mp hp with ⟨p₁, hp₁, rfl⟩
    rw [← hτ₁, ← pgl_smul_dualLine', smul_mem_projGenLinGroup_smul_subspace_iff,
      mem_dualLine_iff] at hmem
    exact hm'_P₁ p₁ hp₁ hmem
  have hT_pts : ∀ x ∈ T_pts, x ∉ dualLine (coordProjPoint K 2) := by
    intro x hx hmem
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_filter.mp hx₀ with ⟨hx₀P₂, hx₀_ne⟩
    have hdual : Matrix.ProjGenLinGroup.inverseTranspose (σ * τ₀) • m₀ = coordProjPoint K 2 := by
      rw [map_mul, mul_smul, hτ₀, hσ_m]
    rw [← hdual, ← pgl_smul_dualLine', smul_mem_projGenLinGroup_smul_subspace_iff,
      mem_dualLine_iff] at hmem
    rcases (hq_inc_iff x₀ hx₀P₂).mp hmem with ⟨i, rfl⟩
    exact hx₀_ne i rfl
  have hS_lines : ∀ l ∈ S_lines, l ≠ coordProjPoint K 2 := by
    intro l hl heq
    rcases Finset.mem_image.mp hl with ⟨l₁, hl₁, rfl⟩
    rw [← hτ₁] at heq
    exact hm'_L₁ l₁ hl₁ ((MulAction.injective _ heq).symm)
  have hT_lines : ∀ l ∈ T_lines, l ≠ coordProjPoint K 2 := by
    intro l hl heq
    rcases Finset.mem_image.mp hl with ⟨l₂, hl₂, rfl⟩
    have hdual : Matrix.ProjGenLinGroup.inverseTranspose (σ * τ₀) • m₀ = coordProjPoint K 2 := by
      rw [map_mul, mul_smul, hτ₀, hσ_m]
    rw [← hdual] at heq
    exact (Finset.mem_erase.mp hl₂).1 (MulAction.injective _ heq)
  obtain ⟨t, ht_pp, ht_pl, ht_lp, ht_ll⟩ :=
    exists_shear_avoid S_pts T_pts S_lines T_lines hS_pts hT_pts hS_lines hT_lines
  let γ : PGL(Fin 3, K) := τ₁⁻¹ * shearPGL t * σ * τ₀
  have hγ_q : ∀ i : Fin 4, γ • q i = r i := fun i ↦ by
    have hσ_i : σ • (τ₀ • q i) = τ₁ • r i := hσ_pts i
    dsimp only [γ]
    rw [mul_smul, mul_smul, mul_smul, hσ_i, shearPGL_smul_eq_of_mem_dualLine t (hr_mem' i),
      inv_smul_smul]
  have hγ_disjP : Disjoint (P₁.erase p₀) (P₂.image (γ • ·)) := by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    have hp₁P₁ := (Finset.mem_erase.mp hp₁).2
    rcases Finset.mem_image.mp hp₂ with ⟨x, hx, rfl⟩
    by_cases hx_q : ∃ i : Fin 4, x = q i
    · rcases hx_q with ⟨i, rfl⟩
      rw [hγ_q i] at hp₁P₁
      exact hr_not_P₁ i hp₁P₁
    · push Not at hx_q
      have h1 : τ₁ • (γ • x) ∈ S_pts := Finset.mem_image_of_mem _ hp₁P₁
      have h2 : (σ * τ₀) • x ∈ T_pts :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx_q⟩)
      apply ht_pp _ h1 _ h2
      change shearPGL t • (σ * τ₀) • x = τ₁ • ((τ₁⁻¹ * shearPGL t * σ * τ₀) • x)
      rw [mul_smul, mul_smul, mul_smul, mul_smul, smul_inv_smul]
  have hγ_disjL : Disjoint L₁ ((L₂.erase m₀).image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·))
    := by
    refine Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ ?_
    rcases Finset.mem_image.mp hl₂ with ⟨l₂, hl₂_mem, heq⟩
    have h1 : Matrix.ProjGenLinGroup.inverseTranspose τ₁ • l ∈ S_lines :=
      Finset.mem_image_of_mem _ hl₁
    have h2 : Matrix.ProjGenLinGroup.inverseTranspose (σ * τ₀) • l₂ ∈ T_lines :=
      Finset.mem_image_of_mem _ hl₂_mem
    apply ht_ll _ h1 _ h2
    rw [← heq]
    simp only [γ, map_mul, map_inv, mul_smul]
    rw [smul_inv_smul]
  have hcross_PL : ∀ p ∈ P₁.erase p₀,
      ∀ l' ∈ (L₂.erase m₀).image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·),
      ¬ p.orthogonal l' := by
    intro p hp l' hl' horth
    rcases Finset.mem_image.mp hl' with ⟨l₂, hl₂, rfl⟩
    have h1 : τ₁ • p ∈ S_pts := Finset.mem_image_of_mem _ (Finset.mem_erase.mp hp).2
    have h2 : Matrix.ProjGenLinGroup.inverseTranspose (σ * τ₀) • l₂ ∈ T_lines :=
      Finset.mem_image_of_mem _ hl₂
    apply ht_lp _ h1 _ h2
    have horth' : (τ₁ • p).orthogonal (Matrix.ProjGenLinGroup.inverseTranspose τ₁ •
        (Matrix.ProjGenLinGroup.inverseTranspose γ • l₂)) :=
      (orthogonal_pgl_smul_inverseTranspose τ₁ p _).mpr horth
    simpa only [γ, map_mul, map_inv, mul_smul, smul_inv_smul] using horth'
  have hcross_offQ_L : ∀ x ∈ P₂, (∀ i, x ≠ q i) → ∀ l ∈ L₁, ¬ (γ • x).orthogonal l := by
    intro x hx hx_ne l hl horth
    have h1 : (σ * τ₀) • x ∈ T_pts :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx_ne⟩)
    have h2 : Matrix.ProjGenLinGroup.inverseTranspose τ₁ • l ∈ S_lines :=
      Finset.mem_image_of_mem _ hl
    apply ht_pl _ h1 _ h2
    have horth' : (τ₁ • (γ • x)).orthogonal (Matrix.ProjGenLinGroup.inverseTranspose τ₁ • l) :=
      (orthogonal_pgl_smul_inverseTranspose τ₁ (γ • x) l).mpr horth
    simpa only [γ, mul_smul, smul_inv_smul] using horth'
  let P := (P₁.erase p₀) ∪ (P₂.image (γ • ·))
  let L := L₁ ∪ ((L₂.erase m₀).image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·))
  have hn₁ : 1 ≤ n₁ := by
    have := Finset.card_pos.mpr ⟨p₀, hp₀⟩; omega
  have hn₂ : 1 ≤ n₂ := by
    have := Finset.card_pos.mpr ⟨m₀, hm₀⟩; omega
  have hP_card : P.card = n₁ + n₂ - 1 := by
    rw [Finset.card_union_of_disjoint hγ_disjP, Finset.card_erase_of_mem hp₀, hP₁,
      Finset.card_image_of_injective _ (MulAction.injective γ), hP₂]
    omega
  have hL_card : L.card = n₁ + n₂ - 1 := by
    rw [Finset.card_union_of_disjoint hγ_disjL, hL₁,
      Finset.card_image_of_injective _ (MulAction.injective _),
      Finset.card_erase_of_mem hm₀, hL₂]
    omega
  refine ⟨P, L, isGeomConfig_iff.mpr ⟨hP_card, hL_card, ?_, ?_⟩⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · have hflt : {l ∈ L | p.orthogonal l} = {l ∈ L₁ | p.orthogonal l} := by
        ext l; simp only [L, Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hl, ho⟩ ↦ ⟨hl.elim id fun hl₂ ↦ False.elim (hcross_PL p hp₁ l hl₂ ho), ho⟩,
          fun ⟨hl, ho⟩ ↦ ⟨Or.inl hl, ho⟩⟩
      rw [hflt, hdP₁ p (Finset.mem_erase.mp hp₁).2]
    · rcases Finset.mem_image.mp hp₂ with ⟨x, hx, rfl⟩
      have hsplit : {l ∈ L | (γ • x).orthogonal l} =
          {l ∈ L₁ | (γ • x).orthogonal l} ∪
          {l ∈ (L₂.erase m₀).image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·) |
            (γ • x).orthogonal l} := by
        ext l; simp only [L, Finset.mem_filter, Finset.mem_union]; tauto
      have hdisj_flt : Disjoint {l ∈ L₁ | (γ • x).orthogonal l}
          {l ∈ (L₂.erase m₀).image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·) |
            (γ • x).orthogonal l} :=
        hγ_disjL.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard₂ :
          {l ∈ (L₂.erase m₀).image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·) |
            (γ • x).orthogonal l}.card = {l ∈ L₂.erase m₀ | x.orthogonal l}.card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ (MulAction.injective _)]
        exact congrArg Finset.card (Finset.filter_congr fun l _ ↦
          orthogonal_pgl_smul_inverseTranspose γ x l)
      rw [hsplit, Finset.card_union_of_disjoint hdisj_flt, hcard₂]
      by_cases hxm : x.orthogonal m₀
      · rcases (hq_inc_iff x hx).mp hxm with ⟨i, rfl⟩
        have hflt1 : {l ∈ L₁ | (γ • q i).orthogonal l} = {ℓ i} := by
          ext l; simp only [Finset.mem_filter, Finset.mem_singleton, hγ_q i]
          exact ⟨fun ⟨hl, ho⟩ ↦ (hr_orth_L₁_iff i l hl).mp ho,
            fun heq ↦ ⟨heq ▸ (hℓ_mem i).1, heq ▸ hr_orth_self i⟩⟩
        have hflt2 : {l ∈ L₂.erase m₀ | (q i).orthogonal l} =
            ({l ∈ L₂ | (q i).orthogonal l}).erase m₀ := by
          ext l; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        have hm₀_mem : m₀ ∈ {l ∈ L₂ | (q i).orthogonal l} :=
          Finset.mem_filter.mpr ⟨hm₀, (hq_mem i).2⟩
        rw [hflt1, Finset.card_singleton, hflt2, Finset.card_erase_of_mem hm₀_mem, hdP₂ (q i) hx]
      · have hne : ∀ i, x ≠ q i := fun i heq ↦ hxm (heq ▸ (hq_mem i).2)
        have hflt1 : {l ∈ L₁ | (γ • x).orthogonal l} = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro l hl; exact hcross_offQ_L x hx hne l (Finset.mem_filter.mp hl).1
            (Finset.mem_filter.mp hl).2
        have hflt2 : {l ∈ L₂.erase m₀ | x.orthogonal l} = {l ∈ L₂ | x.orthogonal l} := by
          ext l; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hl⟩, ho⟩ ↦ ⟨hl, ho⟩,
            fun ⟨hl, ho⟩ ↦ ⟨⟨fun heq ↦ hxm (heq ▸ ho), hl⟩, ho⟩⟩
        rw [hflt1, Finset.card_empty, zero_add, hflt2, hdP₂ x hx]
  · intro l hl
    rcases Finset.mem_union.mp hl with hl₁ | hl₂
    · have hsplit : {p ∈ P | p.orthogonal l} =
          {p ∈ P₁.erase p₀ | p.orthogonal l} ∪
          {p ∈ P₂.image (γ • ·) | p.orthogonal l} := by
        ext p; simp only [P, Finset.mem_filter, Finset.mem_union]; tauto
      have hdisj_flt : Disjoint {p ∈ P₁.erase p₀ | p.orthogonal l}
          {p ∈ P₂.image (γ • ·) | p.orthogonal l} :=
        hγ_disjP.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hsplit, Finset.card_union_of_disjoint hdisj_flt]
      by_cases hpl : p₀.orthogonal l
      · rcases (hl_inc_iff l hl₁).mp hpl with ⟨i, rfl⟩
        have hflt1 : {p ∈ P₁.erase p₀ | p.orthogonal (ℓ i)} =
            ({p ∈ P₁ | p.orthogonal (ℓ i)}).erase p₀ := by
          ext p; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        have hp₀_mem : p₀ ∈ {p ∈ P₁ | p.orthogonal (ℓ i)} :=
          Finset.mem_filter.mpr ⟨hp₀, (hℓ_mem i).2⟩
        have hflt2 : {p ∈ P₂.image (γ • ·) | p.orthogonal (ℓ i)} = {r i} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, ho⟩
            by_cases hx_q : ∃ j : Fin 4, x = q j
            · rcases hx_q with ⟨j, rfl⟩
              rw [hγ_q j] at ho ⊢
              have heq_l : ℓ i = ℓ j := (hr_orth_L₁_iff j (ℓ i) hl₁).mp ho
              rw [hℓ_inj heq_l]
            · push Not at hx_q
              exact False.elim (hcross_offQ_L x hx hx_q (ℓ i) hl₁ ho)
          · rintro rfl
            exact ⟨⟨q i, (hq_mem i).1, hγ_q i⟩, hr_orth_self i⟩
        rw [hflt1, Finset.card_erase_of_mem hp₀_mem, hdL₁ (ℓ i) hl₁, hflt2,
          Finset.card_singleton]
      · have hflt1 : {p ∈ P₁.erase p₀ | p.orthogonal l} = {p ∈ P₁ | p.orthogonal l} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hp⟩, ho⟩ ↦ ⟨hp, ho⟩,
            fun ⟨hp, ho⟩ ↦ ⟨⟨fun heq ↦ hpl (heq ▸ ho), hp⟩, ho⟩⟩
        have hflt2 : {p ∈ P₂.image (γ • ·) | p.orthogonal l} = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_img, ho⟩
          rcases Finset.mem_image.mp hp_img with ⟨x, hx, rfl⟩
          by_cases hx_q : ∃ i : Fin 4, x = q i
          · rcases hx_q with ⟨i, rfl⟩
            rw [hγ_q i] at ho
            exact hpl (((hr_orth_L₁_iff i l hl₁).mp ho) ▸ (hℓ_mem i).2)
          · push Not at hx_q
            exact hcross_offQ_L x hx hx_q l hl₁ ho
        rw [hflt1, hdL₁ l hl₁, hflt2, Finset.card_empty, add_zero]
    · rcases Finset.mem_image.mp hl₂ with ⟨l₂, hl₂_mem, rfl⟩
      have hflt : {p ∈ P | p.orthogonal (Matrix.ProjGenLinGroup.inverseTranspose γ • l₂)} =
          {p ∈ P₂.image (γ • ·) |
            p.orthogonal (Matrix.ProjGenLinGroup.inverseTranspose γ • l₂)} := by
        ext p; simp only [P, Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hp, ho⟩ ↦ ⟨hp.elim (fun hp₁ ↦ False.elim (hcross_PL p hp₁ _ hl₂ ho)) id, ho⟩,
          fun ⟨hp, ho⟩ ↦ ⟨Or.inr hp, ho⟩⟩
      rw [hflt, Finset.filter_image, Finset.card_image_of_injective _ (MulAction.injective γ)]
      have hcard₂ : {p ∈ P₂ | (γ • p).orthogonal
          (Matrix.ProjGenLinGroup.inverseTranspose γ • l₂)}.card =
          {p ∈ P₂ | p.orthogonal l₂}.card :=
        congrArg Finset.card (Finset.filter_congr fun p _ ↦
          orthogonal_pgl_smul_inverseTranspose γ p l₂)
      rw [hcard₂, hdL₂ l₂ (Finset.mem_erase.mp hl₂_mem).2]

/-- **Self-dual `(2n - 1)_4` doubling**: gluing any nonempty geometric `(n_4)` configuration
`(P, L)` with its dual `(L, P)` at a point `p₀ ∈ P` produces a geometric `(2n - 1)_4` configuration
over any infinite field `K`. -/
theorem exists_isGeomConfig_two_mul_sub_one {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (hn : 1 ≤ n) {P L : Finset (ℙ K (Fin 3 → K))} (h : IsGeomConfig n 4 P L) :
    ∃ P' L' : Finset (ℙ K (Fin 3 → K)), IsGeomConfig (2 * n - 1) 4 P' L' := by
  classical
  obtain ⟨hP, _, hdP, _⟩ := isGeomConfig_iff.mp h
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  let S := {l ∈ L | p₀.orthogonal l}
  have hS : Fintype.card S = 4 := by
    rw [Fintype.card_coe]; exact hdP p₀ hp₀
  let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq hS).symm
  let ℓ : Fin 4 → ℙ K (Fin 3 → K) := fun i ↦ (e i).1
  have hℓ_inj : Function.Injective ℓ := Subtype.coe_injective.comp e.injective
  have hℓ_mem : ∀ i, ℓ i ∈ L ∧ p₀.orthogonal (ℓ i) := fun i ↦ Finset.mem_filter.mp (e i).2
  have hq_mem : ∀ i, ℓ i ∈ L ∧ (ℓ i).orthogonal p₀ := fun i ↦
    ⟨(hℓ_mem i).1, orthogonal_comm.mp (hℓ_mem i).2⟩
  obtain ⟨P', L', hgl⟩ := exists_isGeomConfig_add_sub_one_of_crossRatio h h.dual hp₀ hℓ_inj hℓ_mem
    hp₀ hℓ_inj hq_mem rfl
  rw [← two_mul] at hgl
  exact ⟨P', L', hgl⟩

end CrossRatioGluing

end PaperLib.PointConfiguration
