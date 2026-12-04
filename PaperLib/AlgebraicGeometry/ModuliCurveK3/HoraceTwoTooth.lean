module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceTwoHyperplane.Primitives
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceTwoHyperplane.ToothLift
public import Mathlib.Algebra.CharZero.Infinite

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Last-Tooth Construction and Factorization for Two-Hyperplane Horace

Provides the degree-`(r + 2)` last tooth `stepTwoGlast k r` used in Case 2 of the Horace
induction (`r → r + 2`, `s → s + 1`, `2 * s = r`), together with its specialization at `ε = 0`,
nonvanishing weights, and the polynomial factorization `stepTwo_glast_eval_factor` separating
the two cross-term functionals `M₁, M₂` and the mixed term `b`.

## Main declarations

* `AlgebraicGeometry.evalQuadric_embedΛ_zero`: restriction of a quadric on `ℙ^{r+2}` to
  `Λ = {X_{r+1} = X_{r+2} = 0}`.
* `AlgebraicGeometry.horaceLinePtTwo1_eval_eq`, `AlgebraicGeometry.horaceLinePtTwo2_eval_eq`:
  specialization of the `L₁`- and `L₂`-branch families at `ε ≠ 0` onto the deformed spine
  `horaceSpineTwo k r`.
* `AlgebraicGeometry.stepTwoSlast`, `AlgebraicGeometry.stepTwoSlast_apply`,
  `AlgebraicGeometry.stepTwoSlast_ne_zero`, `AlgebraicGeometry.stepTwoSlast_injective`:
  spine attachment parameters on `R₀` for the last tooth.
* `AlgebraicGeometry.stepTwoAlast`, `AlgebraicGeometry.stepTwoAlast_apply`,
  `AlgebraicGeometry.stepTwoAlast_injective`: finite interpolation parameters for the last tooth.
* `AlgebraicGeometry.stepTwoElast`, `AlgebraicGeometry.stepTwoWlast`,
  `AlgebraicGeometry.stepTwoGlast`, `AlgebraicGeometry.stepTwoGlast_map_eval`,
  `AlgebraicGeometry.stepTwoElast_mulVec_wlast`, `AlgebraicGeometry.stepTwoElast_map_col_last`,
  `AlgebraicGeometry.stepTwoElast_map_col_r1`, `AlgebraicGeometry.stepTwoElast_map_col_r`,
  `AlgebraicGeometry.stepTwoElast_map_col_m`: polynomial frame, adjugate weights, and Lagrange
  curve matrix for the last tooth together with their column evaluations.
* `AlgebraicGeometry.vandermonde_last_dot_zero`, `AlgebraicGeometry.vandermonde_zero_dot_zero`:
  Vandermonde orthogonality vanishing lemmas on the `r` finite spine nodes.
* `AlgebraicGeometry.stepTwo_lastTooth_props`: central-fiber (`ε = 0`) frame invertibility,
  column formulas, weight relations, and nonvanishing determinant of `stepTwoGlast`.
* `AlgebraicGeometry.stepTwo_glast_eval_factor`: polynomial factorization of quadric evaluation
  along the central fiber of `stepTwoGlast` when the quadric vanishes on `Λ`, `L₁`, and `L₂`.
* `AlgebraicGeometry.embedΛ_spinePt_injective`, `AlgebraicGeometry.embedΛ_tp_injective`,
  `AlgebraicGeometry.snoc_of_injective`: injectivity helpers for extended spine and tooth
  parameter families.
-/

@[expose] public section

open scoped Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (eval_mulVec_poly eval_veroneseHom_poly)

section TwoHyperplaneTooth

/-- Restricting a quadric on `ℙ^{r+2}` to `Λ = {X_{r+1} = X_{r+2} = 0}` agrees with evaluating
its pulled-back quadric on `ℙ^r`. -/
theorem evalQuadric_embedΛ_zero {k : Type*} [Field k] {r : ℕ}
    (Q : Quadric k (r + 2)) (v : Fin (r + 1) → k) :
    evalQuadric Q (embedΛ v 0 0) =
      evalQuadric (fun p : Sym2 (Fin (r + 1)) ↦ Q (p.map fun a ↦ a.castSucc.castSucc)) v := by
  classical
  let f : Sym2 (Fin (r + 1)) → Sym2 (Fin (r + 3)) := Sym2.map fun a ↦ a.castSucc.castSucc
  have hf : Function.Injective f :=
    Sym2.map.injective ((Fin.castSucc_injective _).comp (Fin.castSucc_injective _))
  simp only [evalQuadric_def]
  symm
  calc
    ∑ p : Sym2 (Fin (r + 1)), Q (f p) *
        Sym2.lift ⟨fun a b ↦ v a * v b, fun _ _ ↦ mul_comm _ _⟩ p
        = ∑ p : Sym2 (Fin (r + 1)), Q (f p) *
            Sym2.lift ⟨fun a b ↦ embedΛ v 0 0 a * embedΛ v 0 0 b,
              fun _ _ ↦ mul_comm _ _⟩ (f p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          induction p using Sym2.ind with
          | _ a b => simp [f]
    _ = ∑ q ∈ Finset.univ.image f, Q q *
          Sym2.lift ⟨fun a b ↦ embedΛ v 0 0 a * embedΛ v 0 0 b,
            fun _ _ ↦ mul_comm _ _⟩ q := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hf h)]
    _ = ∑ q : Sym2 (Fin (r + 3)), Q q *
          Sym2.lift ⟨fun a b ↦ embedΛ v 0 0 a * embedΛ v 0 0 b,
            fun _ _ ↦ mul_comm _ _⟩ q := by
          refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
          induction q using Sym2.ind with
          | _ x y =>
            revert hq
            refine Fin.lastCases (fun _ ↦ by simp) (fun x1 ↦ ?_) x
            refine Fin.lastCases (fun _ ↦ by simp) (fun a ↦ ?_) x1
            refine Fin.lastCases (fun _ ↦ by simp) (fun y1 ↦ ?_) y
            refine Fin.lastCases (fun _ ↦ by simp) (fun b hq ↦ ?_) y1
            exact absurd (Finset.mem_image.mpr ⟨s(a, b), Finset.mem_univ _, rfl⟩) hq

/-- Evaluating the `L₁`-branch point `horaceLinePtTwo1 k r c` at `ε ≠ 0` lands on the deformed
spine `horaceSpineTwo k r` at parameter `(c * ε)⁻¹`. -/
theorem horaceLinePtTwo1_eval_eq {k : Type*} [Field k] {r : ℕ}
    {ε c : k} (hε : ε ≠ 0) (hc : c ≠ 0) :
    (fun d ↦ (horaceLinePtTwo1 k r c d).eval ε) =
      (ε⁻¹ * (c * ε) ^ (r + 2)) •
        ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec
          (veroneseHom (r + 2) 1 ((c * ε)⁻¹)) := by
  have hcε : c * ε ≠ 0 := mul_ne_zero hc hε
  have h := congrArg (fun v : Fin (r + 3) → k[X] ↦ fun d ↦ (v d).eval ε)
    (horaceLinePtTwo1_mul_X r c)
  have hR : (fun d ↦ ((horaceSpineTwo k r).mulVec
        (veroneseHom (r + 2) (Polynomial.C c * Polynomial.X) 1) d).eval ε) =
      ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) (c * ε) 1) := by
    rw [eval_mulVec_poly, eval_veroneseHom_poly]
    simp
  have hscale : veroneseHom (r + 2) (c * ε) 1 =
      (c * ε) ^ (r + 2) • veroneseHom (r + 2) 1 ((c * ε)⁻¹) := by
    have hs := veroneseHom_smul (r + 2) (c * ε) 1 ((c * ε)⁻¹)
    rwa [mul_one, mul_inv_cancel₀ hcε] at hs
  ext d
  have hd := congrFun (h.trans hR) d
  simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X] at hd
  rw [hscale, Matrix.mulVec_smul] at hd
  simp only [Pi.smul_apply, smul_eq_mul] at hd ⊢
  apply mul_left_cancel₀ hε
  rw [hd, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]

/-- Evaluating the `L₂`-branch point `horaceLinePtTwo2 k r d` at `ε ≠ 0` lands on the deformed
spine `horaceSpineTwo k r` at parameter `d * ε`. -/
theorem horaceLinePtTwo2_eval_eq {k : Type*} [Field k] {r : ℕ}
    {ε d : k} (hε : ε ≠ 0) :
    (fun i ↦ (horaceLinePtTwo2 k r d i).eval ε) =
      ε⁻¹ • ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec
        (veroneseHom (r + 2) 1 (d * ε)) := by
  have h := congrArg (fun v : Fin (r + 3) → k[X] ↦ fun i ↦ (v i).eval ε)
    (horaceLinePtTwo2_mul_X r d)
  have hR : (fun i ↦ ((horaceSpineTwo k r).mulVec
        (veroneseHom (r + 2) 1 (Polynomial.C d * Polynomial.X)) i).eval ε) =
      ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) 1 (d * ε)) := by
    rw [eval_mulVec_poly, eval_veroneseHom_poly]
    simp
  ext i
  have hi := congrFun (h.trans hR) i
  simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X] at hi ⊢
  apply mul_left_cancel₀ hε
  rw [hi, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]

/-- The `r` spine attachment parameters on `R₀` for the last tooth of two-hyperplane Horace. -/
noncomputable def stepTwoSlast (k : Type*) [Field k] (r : ℕ) : Fin r → k :=
  fun m ↦ (m.val : k) + 1

/-- The `r + 3` finite interpolation parameters for the last tooth of two-hyperplane Horace. -/
noncomputable def stepTwoAlast (k : Type*) [Field k] (r : ℕ) : Fin (r + 3) → k :=
  fun j ↦ (j.val : k)

/-- Coordinate formula for the spine attachment parameter `stepTwoSlast k r m`. -/
@[simp]
theorem stepTwoSlast_apply {k : Type*} [Field k] (r : ℕ) (m : Fin r) :
    stepTwoSlast k r m = (m.val : k) + 1 := rfl

/-- Coordinate formula for the finite interpolation parameter `stepTwoAlast k r j`. -/
@[simp]
theorem stepTwoAlast_apply {k : Type*} [Field k] (r : ℕ) (j : Fin (r + 3)) :
    stepTwoAlast k r j = (j.val : k) := rfl

/-- Polynomial frame matrix `E_last(X)` for the last tooth of two-hyperplane Horace. -/
noncomputable def stepTwoElast (k : Type*) [Field k] (r : ℕ) :
    Matrix (Fin (r + 3)) (Fin (r + 3)) k[X] :=
  Matrix.of fun d j ↦
    Fin.lastCases (horaceLinePtTwo2 k r 2 d)
      (fun j1 ↦ Fin.lastCases (horaceLinePtTwo1 k r 3 d)
        (fun j2 ↦ Fin.lastCases (horaceLinePtTwo1 k r 2 d)
          (fun m ↦ (Polynomial.C (stepTwoSlast k r m)⁻¹ •
            (horaceSpineTwo k r).mulVec
              (veroneseHom (r + 2) 1 (Polynomial.C (stepTwoSlast k r m)))) d) j2) j1) j

/-- Polynomial Lagrange weight vector `w_last(X)` targeting `horaceLinePtTwo2 k r 3` at `∞`. -/
noncomputable def stepTwoWlast (k : Type*) [Field k] (r : ℕ) : Fin (r + 3) → k[X] :=
  (stepTwoElast k r).adjugate.mulVec (horaceLinePtTwo2 k r 3)

/-- Polynomial curve matrix `G_last(X)` for the last tooth of two-hyperplane Horace. -/
noncomputable def stepTwoGlast (k : Type*) [Field k] (r : ℕ) :
    Matrix (Fin (r + 3)) (Fin (r + 3)) k[X] :=
  lagrangeCurveMat (r + 2) (stepTwoElast k r) (stepTwoWlast k r)
    (fun j ↦ Polynomial.C (stepTwoAlast k r j))

/-- Evaluating `stepTwoGlast k r` at `ε : k` gives the `lagrangeCurveMat` formed from the
evaluated frame `stepTwoElast`, weights `stepTwoWlast`, and nodes `stepTwoAlast`. -/
theorem stepTwoGlast_map_eval {k : Type*} [Field k] (r : ℕ) (ε : k) :
    (stepTwoGlast k r).map (Polynomial.eval ε) =
      lagrangeCurveMat (r + 2) ((stepTwoElast k r).map (Polynomial.eval ε))
        (fun j ↦ (stepTwoWlast k r j).eval ε) (stepTwoAlast k r) := by
  have h := lagrangeCurveMat_map (Polynomial.evalRingHom ε) (r + 2) (stepTwoElast k r)
    (stepTwoWlast k r) (fun j ↦ Polynomial.C (stepTwoAlast k r j))
  simpa only [stepTwoGlast, Polynomial.coe_evalRingHom, Polynomial.eval_C] using h

/-- Multiplying `stepTwoElast k r` by the adjugate weight vector `stepTwoWlast k r` yields
`(stepTwoElast k r).det • horaceLinePtTwo2 k r 3`. -/
theorem stepTwoElast_mulVec_wlast {k : Type*} [Field k] (r : ℕ) :
    (stepTwoElast k r).mulVec (stepTwoWlast k r) =
      (stepTwoElast k r).det • horaceLinePtTwo2 k r 3 := by
  rw [stepTwoWlast, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Evaluating column `Fin.last (r + 2)` of `stepTwoElast k r` at `ε : k` gives
`horaceLinePtTwo2 k r 2` evaluated at `ε`. -/
theorem stepTwoElast_map_col_last {k : Type*} [Field k] (r : ℕ) (ε : k) :
    ((stepTwoElast k r).map (Polynomial.eval ε)).col (Fin.last (r + 2)) =
      fun d ↦ (horaceLinePtTwo2 k r 2 d).eval ε := by
  ext d; simp [stepTwoElast, Matrix.col_apply]

/-- Evaluating column `(Fin.last (r + 1)).castSucc` of `stepTwoElast k r` at `ε : k` gives
`horaceLinePtTwo1 k r 3` evaluated at `ε`. -/
theorem stepTwoElast_map_col_r1 {k : Type*} [Field k] (r : ℕ) (ε : k) :
    ((stepTwoElast k r).map (Polynomial.eval ε)).col (Fin.last (r + 1)).castSucc =
      fun d ↦ (horaceLinePtTwo1 k r 3 d).eval ε := by
  ext d; simp [stepTwoElast, Matrix.col_apply]

/-- Evaluating column `(Fin.last r).castSucc.castSucc` of `stepTwoElast k r` at `ε : k` gives
`horaceLinePtTwo1 k r 2` evaluated at `ε`. -/
theorem stepTwoElast_map_col_r {k : Type*} [Field k] (r : ℕ) (ε : k) :
    ((stepTwoElast k r).map (Polynomial.eval ε)).col (Fin.last r).castSucc.castSucc =
      fun d ↦ (horaceLinePtTwo1 k r 2 d).eval ε := by
  ext d; simp [stepTwoElast, Matrix.col_apply]

/-- Evaluating column `m.castSucc.castSucc.castSucc` of `stepTwoElast k r` at `ε : k` gives the
rescaled deformed spine point at parameter `stepTwoSlast k r m`. -/
theorem stepTwoElast_map_col_m {k : Type*} [Field k] (r : ℕ) (ε : k) (m : Fin r) :
    ((stepTwoElast k r).map (Polynomial.eval ε)).col m.castSucc.castSucc.castSucc =
      (stepTwoSlast k r m)⁻¹ •
        ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec
          (veroneseHom (r + 2) 1 (stepTwoSlast k r m)) := by
  have h : (fun d ↦ ((horaceSpineTwo k r).mulVec
      (veroneseHom (r + 2) 1 (Polynomial.C (stepTwoSlast k r m))) d).eval ε) =
      ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec
        (veroneseHom (r + 2) 1 (stepTwoSlast k r m)) := by
    rw [eval_mulVec_poly, eval_veroneseHom_poly]
    simp
  ext d
  have hd := congrFun h d
  simp only [stepTwoElast, Matrix.col_apply, Matrix.map_apply, Matrix.of_apply,
    Fin.lastCases_castSucc, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hd]

/-- Every spine attachment parameter `stepTwoSlast k r m` is nonzero in characteristic `0`. -/
theorem stepTwoSlast_ne_zero {k : Type*} [Field k] [CharZero k] {r : ℕ} (m : Fin r) :
    stepTwoSlast k r m ≠ 0 := by
  simp only [stepTwoSlast]; exact_mod_cast Nat.succ_ne_zero m.val

/-- The spine attachment parameters `stepTwoSlast k r` are pairwise distinct in
characteristic `0`. -/
theorem stepTwoSlast_injective {k : Type*} [Field k] [CharZero k] {r : ℕ} :
    Function.Injective (stepTwoSlast k r) := fun a b h ↦ by
  simp only [stepTwoSlast] at h
  exact Fin.ext (Nat.cast_injective (add_right_cancel h))

/-- The finite interpolation parameters `stepTwoAlast k r` are pairwise distinct in
characteristic `0`. -/
theorem stepTwoAlast_injective {k : Type*} [Field k] [CharZero k] {r : ℕ} :
    Function.Injective (stepTwoAlast k r) := fun a b h ↦ by
  simp only [stepTwoAlast] at h
  exact Fin.ext (Nat.cast_injective h)

private theorem poly_pair_sum {k : Type*} [Field k] {r : ℕ}
    (P : k[X]) (hdeg : P.natDegree ≤ r)
    (c : Fin r → k) (cr : k) (s : Fin r → k) :
    (∑ m : Fin r, c m * P.eval (s m)) + cr * P.coeff r =
      ∑ d : Fin (r + 1), P.coeff d.val *
        ((∑ m : Fin r, c m * (s m) ^ d.val) +
          cr * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d) := by
  have hev : ∀ m : Fin r, P.eval (s m) = ∑ d : Fin (r + 1), P.coeff d.val * (s m) ^ d.val := by
    intro m
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
  have hsingle : ∑ d : Fin (r + 1), P.coeff d.val *
      (cr * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d) =
      cr * P.coeff r := by
    rw [Finset.sum_eq_single (Fin.last r)]
    · simp [mul_comm]
    · intro d _ hd; simp [Pi.single_eq_of_ne hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc
    (∑ m : Fin r, c m * P.eval (s m)) + cr * P.coeff r
        = (∑ m : Fin r, ∑ d : Fin (r + 1), c m * (P.coeff d.val * (s m) ^ d.val)) +
            ∑ d : Fin (r + 1), P.coeff d.val *
              (cr * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d) := by
          rw [hsingle]; congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hev m, Finset.mul_sum]
    _ = (∑ d : Fin (r + 1), ∑ m : Fin r, P.coeff d.val * (c m * (s m) ^ d.val)) +
          ∑ d : Fin (r + 1), P.coeff d.val *
            (cr * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ d : Fin (r + 1), P.coeff d.val *
          ((∑ m : Fin r, c m * (s m) ^ d.val) +
            cr * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Finset.mul_sum, ← mul_add]

private theorem poly_eq_zero_of_roots_slast {k : Type*} [Field k] [CharZero k] {r : ℕ}
    (P : k[X]) (hdeg : P ≠ 0 → P.natDegree < r)
    (hroots : ∀ m : Fin r, P.eval (stepTwoSlast k r m) = 0) : P = 0 := by
  classical
  by_contra hne
  have hlt := hdeg hne
  let S : Finset k := Finset.univ.image (stepTwoSlast k r)
  have hsub : S.val ⊆ P.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨m, _, rfl⟩
    exact (Polynomial.mem_roots hne).mpr (hroots m)
  have hcard_le : S.card ≤ P.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
  have hScard : S.card = r := by
    rw [Finset.card_image_of_injective _ stepTwoSlast_injective, Finset.card_univ, Fintype.card_fin]
  have hroot := Polynomial.card_roots' P
  omega

/-- A vector `v : Fin (r + 1) → k` with `v (Fin.last r) = 0` orthogonal to the `r` Veronese points
`veroneseHom r 1 (stepTwoSlast k r m)` must vanish identically. -/
theorem vandermonde_last_dot_zero {k : Type*} [Field k] [CharZero k] {r : ℕ}
    (v : Fin (r + 1) → k) (hv_last : v (Fin.last r) = 0)
    (hv_dots : ∀ m : Fin r, ∑ d : Fin (r + 1), v d * (stepTwoSlast k r m) ^ d.val = 0) :
    v = 0 := by
  let P : k[X] := ∑ d : Fin r, Polynomial.C (v d.castSucc) * Polynomial.X ^ d.val
  have hP0 : P = 0 := poly_eq_zero_of_roots_slast P
    (fun hne ↦ by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact absurd (by simp [P]) hne
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨hrpos, fun d _ ↦ ?_⟩
        calc
          (Polynomial.C (v d.castSucc) * Polynomial.X ^ d.val).natDegree
              ≤ (Polynomial.C (v d.castSucc)).natDegree + (Polynomial.X ^ d.val).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ 0 + d.val := by simp
          _ < r := by simp)
    (fun m ↦ by
      have h1 := hv_dots m
      rw [Fin.sum_univ_castSucc, hv_last, zero_mul, add_zero] at h1
      have hev : P.eval (stepTwoSlast k r m) =
          ∑ d : Fin r, v d.castSucc * (stepTwoSlast k r m) ^ d.val := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by simp
      exact hev.trans h1)
  ext d
  refine Fin.lastCases hv_last (fun l ↦ ?_) d
  have hc : (Polynomial.lcoeff k l.val) P = 0 := by rw [hP0, map_zero]
  rw [map_sum] at hc
  rw [Finset.sum_eq_single l] at hc
  · simpa [Polynomial.lcoeff_apply] using hc
  · intro m _ hm
    have hne : l.val ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A vector `v : Fin (r + 1) → k` with `v 0 = 0` orthogonal to the `r` Veronese points
`veroneseHom r 1 (stepTwoSlast k r m)` must vanish identically. -/
theorem vandermonde_zero_dot_zero {k : Type*} [Field k] [CharZero k] {r : ℕ}
    (v : Fin (r + 1) → k) (hv0 : v 0 = 0)
    (hv_dots : ∀ m : Fin r, ∑ d : Fin (r + 1), v d * (stepTwoSlast k r m) ^ d.val = 0) :
    v = 0 := by
  let P : k[X] := ∑ d : Fin r, Polynomial.C (v d.succ) * Polynomial.X ^ d.val
  have hP0 : P = 0 := poly_eq_zero_of_roots_slast P
    (fun hne ↦ by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact absurd (by simp [P]) hne
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨hrpos, fun d _ ↦ ?_⟩
        calc
          (Polynomial.C (v d.succ) * Polynomial.X ^ d.val).natDegree
              ≤ (Polynomial.C (v d.succ)).natDegree + (Polynomial.X ^ d.val).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ 0 + d.val := by simp
          _ < r := by simp)
    (fun m ↦ by
      have h1 := hv_dots m
      rw [Fin.sum_univ_succ, hv0, zero_mul, zero_add] at h1
      have hev : P.eval (stepTwoSlast k r m) =
          ∑ d : Fin r, v d.succ * (stepTwoSlast k r m) ^ d.val := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by simp
      have hfac : ∑ d : Fin r, v d.succ * (stepTwoSlast k r m) ^ (d.succ.val) =
          stepTwoSlast k r m * P.eval (stepTwoSlast k r m) := by
        rw [hev, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by
          rw [Fin.val_succ, pow_succ]; ring
      rw [hfac] at h1
      exact (mul_eq_zero.mp h1).resolve_left (stepTwoSlast_ne_zero m))
  ext d
  refine Fin.cases hv0 (fun l ↦ ?_) d
  have hc : (Polynomial.lcoeff k l.val) P = 0 := by rw [hP0, map_zero]
  rw [map_sum] at hc
  rw [Finset.sum_eq_single l] at hc
  · simpa [Polynomial.lcoeff_apply] using hc
  · intro m _ hm
    have hne : l.val ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Central-fiber (`ε = 0`) invertibility, column formulas, weight relations, and nonvanishing
determinant for `stepTwoElast`, `stepTwoWlast`, and `stepTwoGlast`. -/
theorem stepTwo_lastTooth_props (k : Type*) [Field k] [CharZero k] (r : ℕ) :
    let Elast0 := (stepTwoElast k r).map (Polynomial.eval 0)
    let wlast0 : Fin (r + 3) → k := fun j ↦ (stepTwoWlast k r j).eval 0
    Elast0.det ≠ 0 ∧
    (∀ m : Fin r, Elast0.col m.castSucc.castSucc.castSucc =
      embedΛ (veroneseHom r 1 (stepTwoSlast k r m)) 0 0) ∧
    Elast0.col (Fin.last r).castSucc.castSucc = embedΛ (Pi.single (Fin.last r) (1 : k)) 1 0 ∧
    Elast0.col (Fin.last (r + 1)).castSucc = embedΛ (Pi.single (Fin.last r) (2 : k)) 1 0 ∧
    Elast0.col (Fin.last (r + 2)) = embedΛ (Pi.single (0 : Fin (r + 1)) (1 : k)) 0 1 ∧
    wlast0 (Fin.last (r + 2)) = Elast0.det ∧
    wlast0 (Fin.last (r + 1)).castSucc = -wlast0 (Fin.last r).castSucc.castSucc ∧
    (∀ j : Fin (r + 3), wlast0 j ≠ 0) ∧
    (stepTwoGlast k r).det ≠ 0 := by
  intro Elast0 wlast0
  have hcol_m : ∀ m : Fin r, Elast0.col m.castSucc.castSucc.castSucc =
      embedΛ (veroneseHom r 1 (stepTwoSlast k r m)) 0 0 := by
    intro m; ext d
    simp only [Elast0, stepTwoElast, Matrix.col_apply, Matrix.map_apply, Matrix.of_apply,
      Fin.lastCases_castSucc, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rw [horaceSpineTwo_mulVec_veroneseHom]
    refine Fin.lastCases (by simp) (fun d1 ↦ Fin.lastCases (by simp) (fun l ↦ ?_) d1) d
    simp only [embedΛ_castSucc_castSucc, one_pow, one_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, zero_mul, sub_zero, mul_one, veroneseHom_apply]
    have hs := stepTwoSlast_ne_zero (k := k) m
    field_simp [hs]
  have hcol_r : Elast0.col (Fin.last r).castSucc.castSucc =
      embedΛ (Pi.single (Fin.last r) (1 : k)) 1 0 := by
    ext d
    have h := congrFun (horaceLinePtTwo1_eval_zero (k := k) r 2) d
    simpa [Elast0, stepTwoElast, Matrix.col_apply, show (2 : k) - 1 = 1 by norm_num] using h
  have hcol_r1 : Elast0.col (Fin.last (r + 1)).castSucc =
      embedΛ (Pi.single (Fin.last r) (2 : k)) 1 0 := by
    ext d
    have h := congrFun (horaceLinePtTwo1_eval_zero (k := k) r 3) d
    simpa [Elast0, stepTwoElast, Matrix.col_apply, show (3 : k) - 1 = 2 by norm_num] using h
  have hcol_r2 : Elast0.col (Fin.last (r + 2)) =
      embedΛ (Pi.single (0 : Fin (r + 1)) (1 : k)) 0 1 := by
    ext d
    have h := congrFun (horaceLinePtTwo2_eval_zero (k := k) r 2) d
    simpa [Elast0, stepTwoElast, Matrix.col_apply, show (2 : k) - 1 = 1 by norm_num] using h
  have hmulVec_split : ∀ v : Fin (r + 3) → k,
      Elast0.mulVec v =
        embedΛ
          (fun d : Fin (r + 1) ↦
            (∑ m : Fin r, v m.castSucc.castSucc.castSucc * (stepTwoSlast k r m) ^ d.val) +
            (v (Fin.last r).castSucc.castSucc + 2 * v (Fin.last (r + 1)).castSucc) *
              (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d +
            v (Fin.last (r + 2)) *
              (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (0 : Fin (r + 1)) (1 : k)) d)
          (v (Fin.last r).castSucc.castSucc + v (Fin.last (r + 1)).castSucc)
          (v (Fin.last (r + 2))) := by
    intro v; ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    have h0 : ∀ j : Fin (r + 3), Elast0 i j = Elast0.col j i := fun _ ↦ rfl
    simp only [h0, hcol_m, hcol_r, hcol_r1, hcol_r2]
    refine Fin.lastCases (by simp) (fun i1 ↦ Fin.lastCases (by simp) (fun d ↦ ?_) i1) i
    simp only [embedΛ_castSucc_castSucc, veroneseHom_apply, one_pow, one_mul]
    have hsum : ∑ m : Fin r, (stepTwoSlast k r m) ^ d.val * v m.castSucc.castSucc.castSucc =
        ∑ m : Fin r, v m.castSucc.castSucc.castSucc * (stepTwoSlast k r m) ^ d.val :=
      Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hsum]
    have h1 : (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (2 : k)) d =
        2 * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d := by
      by_cases hd : d = Fin.last r <;> simp [hd]
    rw [h1]; ring
  have hElast0_det : Elast0.det ≠ 0 := by
    by_contra hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [hmulVec_split] at hv0
    have hvr2 : v (Fin.last (r + 2)) = 0 := by
      simpa using congrFun hv0 (Fin.last (r + 2))
    have hvr1 : v (Fin.last (r + 1)).castSucc = -v (Fin.last r).castSucc.castSucc :=
      eq_neg_of_add_eq_zero_right (by simpa using congrFun hv0 (Fin.last (r + 1)).castSucc)
    have hΛ : ∀ d : Fin (r + 1),
        (∑ m : Fin r, v m.castSucc.castSucc.castSucc * (stepTwoSlast k r m) ^ d.val) +
          (-v (Fin.last r).castSucc.castSucc) *
            (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d = 0 := by
      intro d
      have hd := congrFun hv0 d.castSucc.castSucc
      simp only [embedΛ_castSucc_castSucc, Pi.zero_apply, hvr2, zero_mul, add_zero, hvr1] at hd
      convert hd using 2; ring
    have hvm0 : ∀ l : Fin r, v l.castSucc.castSucc.castSucc = 0 := by
      intro l
      let Pl : k[X] :=
        ∏ m ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (stepTwoSlast k r m))
      have hdeg_eq : Pl.natDegree = r - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hPl_r : Pl.coeff r = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by have := l.isLt; omega)
      have hpair := poly_pair_sum Pl (by omega) (fun m ↦ v m.castSucc.castSucc.castSucc)
        (-v (Fin.last r).castSucc.castSucc) (stepTwoSlast k r)
      have hrhs : ∑ d : Fin (r + 1), Pl.coeff d.val *
          ((∑ m : Fin r, v m.castSucc.castSucc.castSucc * (stepTwoSlast k r m) ^ d.val) +
            (-v (Fin.last r).castSucc.castSucc) *
              (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d) = 0 :=
        Finset.sum_eq_zero fun d _ ↦ by rw [hΛ d, mul_zero]
      rw [hrhs, hPl_r, mul_zero, add_zero] at hpair
      rw [Finset.sum_eq_single l] at hpair
      · have hPl_ne : Pl.eval (stepTwoSlast k r l) ≠ 0 := by
          rw [Polynomial.eval_prod]
          refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_ne_zero.mpr fun heq ↦
            (Finset.mem_erase.mp hm).1 (stepTwoSlast_injective heq).symm
        exact (mul_eq_zero.mp hpair).resolve_right hPl_ne
      · intro m _ hml
        have hroot : Pl.eval (stepTwoSlast k r m) = 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hml, Finset.mem_univ _⟩) (by simp)
        rw [hroot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hvr0 : v (Fin.last r).castSucc.castSucc = 0 := by
      have h := hΛ (Fin.last r)
      simp only [hvm0, zero_mul, Finset.sum_const_zero, zero_add, Pi.single_eq_same,
        mul_one, neg_eq_zero] at h
      exact h
    apply hv_ne; ext j
    refine Fin.lastCases hvr2 (fun j1 ↦
      Fin.lastCases (by rw [hvr1, hvr0, neg_zero]; rfl)
        (fun j2 ↦ Fin.lastCases hvr0 hvm0 j2) j1) j
  have hEw0 : Elast0.mulVec wlast0 =
      Elast0.det • embedΛ (Pi.single (0 : Fin (r + 1)) (2 : k)) 0 1 := by
    have h1 := congrArg (fun v : Fin (r + 3) → k[X] ↦ fun d ↦ (v d).eval 0)
      (stepTwoElast_mulVec_wlast (k := k) r)
    have hL := eval_mulVec_poly (stepTwoElast k r) (stepTwoWlast k r) 0
    have hdet : (stepTwoElast k r).det.eval 0 = Elast0.det :=
      RingHom.map_det (Polynomial.evalRingHom 0) (stepTwoElast k r)
    have hR : (fun d ↦ (((stepTwoElast k r).det • horaceLinePtTwo2 k r 3) d).eval 0) =
        Elast0.det • embedΛ (Pi.single (0 : Fin (r + 1)) (2 : k)) 0 1 := by
      ext d
      have h2 := congrFun (horaceLinePtTwo2_eval_zero (k := k) r 3) d
      simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, hdet]
      rw [h2, show (3 : k) - 1 = 2 by norm_num]
    exact hL.symm.trans (h1.trans hR)
  rw [hmulVec_split] at hEw0
  have hw_r2 : wlast0 (Fin.last (r + 2)) = Elast0.det := by
    simpa using congrFun hEw0 (Fin.last (r + 2))
  have hw_r1 : wlast0 (Fin.last (r + 1)).castSucc = -wlast0 (Fin.last r).castSucc.castSucc := by
    have h := congrFun hEw0 (Fin.last (r + 1)).castSucc
    simp only [embedΛ_last_castSucc, Pi.smul_apply, smul_eq_mul, mul_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hwΛ : ∀ d : Fin (r + 1),
      (∑ m : Fin r, wlast0 m.castSucc.castSucc.castSucc * (stepTwoSlast k r m) ^ d.val) +
        (-wlast0 (Fin.last r).castSucc.castSucc) *
          (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d =
      Elast0.det * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (0 : Fin (r + 1)) (1 : k)) d := by
    intro d
    have h := congrFun hEw0 d.castSucc.castSucc
    simp only [embedΛ_castSucc_castSucc, Pi.smul_apply, smul_eq_mul, hw_r2, hw_r1] at h
    have h2 : (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (0 : Fin (r + 1)) (2 : k)) d =
        2 * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (0 : Fin (r + 1)) (1 : k)) d := by
      by_cases hd : d = 0 <;> simp [hd]
    rw [h2] at h; linear_combination h
  have hpair_rhs : ∀ (P : k[X]),
      ∑ d : Fin (r + 1), P.coeff d.val *
        ((∑ m : Fin r, wlast0 m.castSucc.castSucc.castSucc * (stepTwoSlast k r m) ^ d.val) +
          (-wlast0 (Fin.last r).castSucc.castSucc) *
            (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d) =
      Elast0.det * P.eval 0 := fun P ↦ by
    have h1 : ∀ d : Fin (r + 1), P.coeff d.val *
        ((∑ m : Fin r, wlast0 m.castSucc.castSucc.castSucc * (stepTwoSlast k r m) ^ d.val) +
          (-wlast0 (Fin.last r).castSucc.castSucc) *
            (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) d) =
        P.coeff d.val * (Elast0.det *
          (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (0 : Fin (r + 1)) (1 : k)) d) :=
      fun d ↦ by rw [hwΛ d]
    rw [Finset.sum_congr rfl fun d _ ↦ h1 d, Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [Fin.val_zero, Pi.single_eq_same, Polynomial.coeff_zero_eq_eval_zero]
      ring
    · intro d _ hd; simp [Pi.single_eq_of_ne hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw_r_ne : wlast0 (Fin.last r).castSucc.castSucc ≠ 0 := by
    let P : k[X] := ∏ m : Fin r, (Polynomial.X - Polynomial.C (stepTwoSlast k r m))
    have hmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hdeg : P.natDegree = r := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_fin]
    have hpair := poly_pair_sum P (le_of_eq hdeg) (fun m ↦ wlast0 m.castSucc.castSucc.castSucc)
      (-wlast0 (Fin.last r).castSucc.castSucc) (stepTwoSlast k r)
    have hsum0 : ∑ m : Fin r, wlast0 m.castSucc.castSucc.castSucc * P.eval (stepTwoSlast k r m) =
        0 := Finset.sum_eq_zero fun m _ ↦ by
      have hroot : P.eval (stepTwoSlast k r m) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
      rw [hroot, mul_zero]
    have hPr : P.coeff r = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    rw [hsum0, zero_add, hPr, mul_one, hpair_rhs P] at hpair
    have hP0_ne : P.eval 0 ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
        neg_ne_zero]
      exact stepTwoSlast_ne_zero m
    intro h0; rw [h0, neg_zero] at hpair
    exact mul_ne_zero hElast0_det hP0_ne hpair.symm
  have hw_m_ne : ∀ l : Fin r, wlast0 l.castSucc.castSucc.castSucc ≠ 0 := by
    intro l
    let Pl : k[X] :=
      ∏ m ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (stepTwoSlast k r m))
    have hdeg_eq : Pl.natDegree = r - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hPl_r : Pl.coeff r = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by have := l.isLt; omega)
    have hpair := poly_pair_sum Pl (by omega) (fun m ↦ wlast0 m.castSucc.castSucc.castSucc)
      (-wlast0 (Fin.last r).castSucc.castSucc) (stepTwoSlast k r)
    rw [hPl_r, mul_zero, add_zero, hpair_rhs Pl] at hpair
    rw [Finset.sum_eq_single l] at hpair
    · have hPl0_ne : Pl.eval 0 ≠ 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
          neg_ne_zero]
        exact stepTwoSlast_ne_zero m
      intro h0; rw [h0, zero_mul] at hpair
      exact mul_ne_zero hElast0_det hPl0_ne hpair.symm
    · intro m _ hml
      have hroot : Pl.eval (stepTwoSlast k r m) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hml, Finset.mem_univ _⟩) (by simp)
      rw [hroot, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwlast0_ne : ∀ j : Fin (r + 3), wlast0 j ≠ 0 := fun j ↦
    Fin.lastCases (hw_r2.symm ▸ hElast0_det)
      (fun j1 ↦ Fin.lastCases (by rw [hw_r1]; exact neg_ne_zero.mpr hw_r_ne)
        (fun j2 ↦ Fin.lastCases hw_r_ne hw_m_ne j2) j1) j
  have hGlast0_det : ((stepTwoGlast k r).map (Polynomial.eval 0)).det ≠ 0 := by
    rw [stepTwoGlast_map_eval]
    exact lagrangeCurveMat_det_ne_zero (r + 2) _ _ _ hElast0_det hwlast0_ne
      stepTwoAlast_injective
  have hGlast_det : (stepTwoGlast k r).det ≠ 0 := by
    intro h0; apply hGlast0_det
    have hdet : ((stepTwoGlast k r).map (Polynomial.eval (0 : k))).det =
        (stepTwoGlast k r).det.eval 0 :=
      (RingHom.map_det (Polynomial.evalRingHom (0 : k)) (stepTwoGlast k r)).symm
    rw [hdet, h0, Polynomial.eval_zero]
  exact ⟨hElast0_det, hcol_m, hcol_r, hcol_r1, hcol_r2, hw_r2, hw_r1, hwlast0_ne, hGlast_det⟩

/-- Exact polynomial factorization of `evalQuadric Q (stepTwoGlast(0) *ᵥ veroneseHom (r+2) T 1)`
when `Q` vanishes on `Λ`, `L₁`, and `L₂`. -/
theorem stepTwo_glast_eval_factor {k : Type*} [Field k] [CharZero k] {r : ℕ}
    (Q : Quadric k (r + 2))
    (hΛ : ∀ a b : Fin (r + 1), Q s(a.castSucc.castSucc, b.castSucc.castSucc) = 0)
    (h11 : Q s((Fin.last (r + 1)).castSucc, (Fin.last (r + 1)).castSucc) = 0)
    (h22 : Q s(Fin.last (r + 2), Fin.last (r + 2)) = 0)
    (hM1_r : Q s((Fin.last r).castSucc.castSucc, (Fin.last (r + 1)).castSucc) = 0)
    (hM2_0 : Q s((0 : Fin (r + 1)).castSucc.castSucc, Fin.last (r + 2)) = 0) :
    let w0 : Fin (r + 3) → k := fun j ↦ (stepTwoWlast k r j).eval 0
    let M1 : Fin (r + 1) → k := fun a ↦ Q s(a.castSucc.castSucc, (Fin.last (r + 1)).castSucc)
    let M2 : Fin (r + 1) → k := fun a ↦ Q s(a.castSucc.castSucc, Fin.last (r + 2))
    let b : k := Q s((Fin.last (r + 1)).castSucc, Fin.last (r + 2))
    let PΛ : k[X] := ∏ m : Fin r, (Polynomial.X - Polynomial.C (m.val : k))
    let α1 : k := (r : k)
    let α2 : k := ((r + 1 : ℕ) : k)
    let β1 : k := ((r + 2 : ℕ) : k)
    let c1 : k := -w0 (Fin.last r).castSucc.castSucc
    let c2 : k := w0 (Fin.last (r + 2))
    let φ1 : k[X] :=
      (Polynomial.X - Polynomial.C β1) *
        (∑ m : Fin r, Polynomial.C (w0 m.castSucc.castSucc.castSucc *
          (∑ d : Fin (r + 1), M1 d * (stepTwoSlast k r m) ^ d.val)) *
          ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (l.val : k))) +
      Polynomial.C (w0 (Fin.last (r + 2)) * M1 0) * PΛ
    let φ2 : k[X] :=
      (Polynomial.X - Polynomial.C α1) * (Polynomial.X - Polynomial.C α2) *
        (∑ m : Fin r, Polynomial.C (w0 m.castSucc.castSucc.castSucc *
          (∑ d : Fin (r + 1), M2 d * (stepTwoSlast k r m) ^ d.val)) *
          ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (l.val : k))) +
      (Polynomial.C (w0 (Fin.last r).castSucc.castSucc) * (Polynomial.X - Polynomial.C α2) +
       Polynomial.C (2 * w0 (Fin.last (r + 1)).castSucc) * (Polynomial.X - Polynomial.C α1)) *
      Polynomial.C (M2 (Fin.last r)) * PΛ
    ∀ T : k,
      evalQuadric Q (((stepTwoGlast k r).map (Polynomial.eval 0)).mulVec
        (veroneseHom (r + 2) T 1)) =
      (PΛ * (Polynomial.X - Polynomial.C α1) * (Polynomial.X - Polynomial.C α2) *
        (Polynomial.X - Polynomial.C β1) *
        (Polynomial.C c1 * φ1 + Polynomial.C c2 * φ2 +
          Polynomial.C (b * c1 * c2) * PΛ)).eval T := by
  intro w0 M1 M2 b PΛ α1 α2 β1 c1 c2 φ1 φ2 T
  obtain ⟨_, hcol_m, hcol_r, hcol_r1, hcol_r2, _, hw_r1, _, _⟩ := stepTwo_lastTooth_props k r
  let Elast0 := (stepTwoElast k r).map (Polynomial.eval 0)
  rw [stepTwoGlast_map_eval, lagrangeCurveMat_mulVec_veroneseHom]
  simp only [mul_one]
  set v : Fin (r + 3) → k :=
    ∑ j : Fin (r + 3),
      (w0 j * ∏ i ∈ Finset.univ.erase j, (T - stepTwoAlast k r i)) • Elast0.col j
  have hprod_erase_r :
      ∏ i ∈ Finset.univ.erase ((Fin.last r).castSucc.castSucc : Fin (r + 3)),
        (T - stepTwoAlast k r i) = PΛ.eval T * (T - α2) * (T - β1) := by
    have hsub : Finset.univ.erase ((Fin.last r).castSucc.castSucc : Fin (r + 3)) =
        insert (Fin.last (r + 2)) (insert (Fin.last (r + 1)).castSucc
          (Finset.univ.image (fun m : Fin r ↦ m.castSucc.castSucc.castSucc))) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_image, true_and]
      refine Fin.lastCases (by simp [Fin.ext_iff]) (fun i1 ↦
        Fin.lastCases (by simp [Fin.ext_iff]) (fun i2 ↦
          Fin.lastCases (by simp) (fun m ↦ by
            constructor
            · intro _; right; right; exact ⟨m, rfl⟩
            · intro _; simp [Fin.ext_iff]; omega) i2) i1) i
    rw [hsub, Finset.prod_insert, Finset.prod_insert, Finset.prod_image]
    · simp only [PΛ, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, stepTwoAlast, Fin.val_last, Fin.val_castSucc, α2, β1]; ring
    · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.ext_iff] using hab)
    · simp
    · simp [eq_comm, Fin.castSucc_ne_last]
  have hprod_erase_r1 :
      ∏ i ∈ Finset.univ.erase ((Fin.last (r + 1)).castSucc : Fin (r + 3)),
        (T - stepTwoAlast k r i) = PΛ.eval T * (T - α1) * (T - β1) := by
    have hsub : Finset.univ.erase ((Fin.last (r + 1)).castSucc : Fin (r + 3)) =
        insert (Fin.last (r + 2)) (insert (Fin.last r).castSucc.castSucc
          (Finset.univ.image (fun m : Fin r ↦ m.castSucc.castSucc.castSucc))) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_image, true_and]
      refine Fin.lastCases (by simp [Fin.ext_iff]) (fun i1 ↦
        Fin.lastCases (by simp [eq_comm, Fin.castSucc_ne_last]) (fun i2 ↦
          Fin.lastCases (by simp [Fin.ext_iff]) (fun m ↦ by
            constructor
            · intro _; right; right; exact ⟨m, rfl⟩
            · intro _; simp [Fin.ext_iff]; omega) i2) i1) i
    rw [hsub, Finset.prod_insert, Finset.prod_insert, Finset.prod_image]
    · simp only [PΛ, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, stepTwoAlast, Fin.val_last, Fin.val_castSucc, α1, β1]; ring
    · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.ext_iff] using hab)
    · simp
    · simp [eq_comm, Fin.castSucc_ne_last]
  have hprod_erase_r2 :
      ∏ i ∈ Finset.univ.erase (Fin.last (r + 2) : Fin (r + 3)),
        (T - stepTwoAlast k r i) = PΛ.eval T * (T - α1) * (T - α2) := by
    have hsub : Finset.univ.erase (Fin.last (r + 2) : Fin (r + 3)) =
        insert (Fin.last (r + 1)).castSucc (insert (Fin.last r).castSucc.castSucc
          (Finset.univ.image (fun m : Fin r ↦ m.castSucc.castSucc.castSucc))) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_image, true_and]
      refine Fin.lastCases (by simp [eq_comm, Fin.castSucc_ne_last]) (fun i1 ↦
        Fin.lastCases (by simp [Fin.ext_iff]) (fun i2 ↦
          Fin.lastCases (by simp [Fin.ext_iff]) (fun m ↦ by
            constructor
            · intro _; right; right; exact ⟨m, rfl⟩
            · intro _; simp [Fin.ext_iff]; omega) i2) i1) i
    rw [hsub, Finset.prod_insert, Finset.prod_insert, Finset.prod_image]
    · simp only [PΛ, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, stepTwoAlast, Fin.val_last, Fin.val_castSucc, α1, α2]; ring
    · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.ext_iff] using hab)
    · simp
    · simp [eq_comm, Fin.castSucc_ne_last]
  have hprod_erase_m : ∀ m : Fin r,
      ∏ i ∈ Finset.univ.erase (m.castSucc.castSucc.castSucc : Fin (r + 3)),
        (T - stepTwoAlast k r i) =
      (∏ l ∈ Finset.univ.erase m, (T - (l.val : k))) * (T - α1) * (T - α2) * (T - β1) := by
    intro m
    have hsub : Finset.univ.erase (m.castSucc.castSucc.castSucc : Fin (r + 3)) =
        insert (Fin.last (r + 2)) (insert (Fin.last (r + 1)).castSucc
          (insert (Fin.last r).castSucc.castSucc
            ((Finset.univ.erase m).image (fun l : Fin r ↦ l.castSucc.castSucc.castSucc)))) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image]
      refine Fin.lastCases (by simp [Fin.ext_iff]; omega)
        (fun i1 ↦ Fin.lastCases (by simp [Fin.ext_iff]; omega)
          (fun i2 ↦ Fin.lastCases (by simp [Fin.ext_iff]; omega) (fun l ↦ by
            simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
            constructor
            · intro hne; right; right; right
              exact ⟨l, fun h ↦ hne (by simpa [Fin.ext_iff] using h), rfl⟩
            · rintro (h | h | h | ⟨l', hl', heq⟩)
              · omega
              · omega
              · omega
              · intro h'
                have hval : l'.val = l.val := by simpa [Fin.ext_iff] using heq
                have hval' : l.val = m.val := by simpa [Fin.ext_iff] using h'
                exact hl' (Fin.ext (by omega))) i2) i1) i
    rw [hsub, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_image]
    · simp only [stepTwoAlast, Fin.val_last, Fin.val_castSucc, α1, α2, β1]; ring
    · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.ext_iff] using hab)
    · simp
    · simp [eq_comm, Fin.castSucc_ne_last]
    · simp [eq_comm, Fin.castSucc_ne_last]
  have hv_idx1 : v (Fin.last (r + 1)).castSucc = c1 * PΛ.eval T * (T - β1) := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    dsimp only [Elast0]
    have hw_r1' : w0 (Fin.last (r + 1)).castSucc = -w0 (Fin.last r).castSucc.castSucc := hw_r1
    simp only [hcol_m, hcol_r, hcol_r1, hcol_r2, embedΛ_last_castSucc, mul_zero, mul_one,
      Finset.sum_const_zero, zero_add, add_zero, hprod_erase_r, hprod_erase_r1, hw_r1']
    have hα : α1 - α2 = -1 := by simp only [α1, α2, Nat.cast_add, Nat.cast_one]; ring
    simp only [c1]
    linear_combination w0 (Fin.last r).castSucc.castSucc * PΛ.eval T * (T - β1) * hα
  have hv_idx2 : v (Fin.last (r + 2)) = c2 * PΛ.eval T * (T - α1) * (T - α2) := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    dsimp only [Elast0]
    simp only [hcol_m, hcol_r, hcol_r1, hcol_r2, embedΛ_last, mul_zero, mul_one,
      Finset.sum_const_zero, zero_add, hprod_erase_r2, c2]
    ring
  have hv_body : ∀ a : Fin (r + 1), v a.castSucc.castSucc =
      (∑ m : Fin r, (w0 m.castSucc.castSucc.castSucc *
        ∏ i ∈ Finset.univ.erase m.castSucc.castSucc.castSucc, (T - stepTwoAlast k r i)) *
        (stepTwoSlast k r m) ^ a.val) +
      (w0 (Fin.last r).castSucc.castSucc *
        ∏ i ∈ Finset.univ.erase (Fin.last r).castSucc.castSucc, (T - stepTwoAlast k r i) +
       2 * w0 (Fin.last (r + 1)).castSucc *
        ∏ i ∈ Finset.univ.erase (Fin.last (r + 1)).castSucc, (T - stepTwoAlast k r i)) *
        (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) a +
      (w0 (Fin.last (r + 2)) *
        ∏ i ∈ Finset.univ.erase (Fin.last (r + 2)), (T - stepTwoAlast k r i)) *
        (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (0 : Fin (r + 1)) (1 : k)) a := by
    intro a
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    dsimp only [Elast0]
    simp only [hcol_m, hcol_r, hcol_r1, hcol_r2, embedΛ_castSucc_castSucc, veroneseHom_apply,
      one_pow, one_mul]
    have h2 : (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (2 : k)) a =
        2 * (Pi.single (M := fun _ : Fin (r + 1) ↦ k) (Fin.last r) (1 : k)) a := by
      by_cases ha : a = Fin.last r <;> simp [ha]
    rw [h2]; ring
  have hv_dot_gen : ∀ M : Fin (r + 1) → k,
      ∑ a : Fin (r + 1), M a * v a.castSucc.castSucc =
        (∑ m : Fin r, (w0 m.castSucc.castSucc.castSucc *
          ∏ i ∈ Finset.univ.erase m.castSucc.castSucc.castSucc, (T - stepTwoAlast k r i)) *
          (∑ a : Fin (r + 1), M a * (stepTwoSlast k r m) ^ a.val)) +
        (w0 (Fin.last r).castSucc.castSucc *
          ∏ i ∈ Finset.univ.erase (Fin.last r).castSucc.castSucc, (T - stepTwoAlast k r i) +
         2 * w0 (Fin.last (r + 1)).castSucc *
          ∏ i ∈ Finset.univ.erase (Fin.last (r + 1)).castSucc, (T - stepTwoAlast k r i)) *
          M (Fin.last r) +
        (w0 (Fin.last (r + 2)) *
          ∏ i ∈ Finset.univ.erase (Fin.last (r + 2)), (T - stepTwoAlast k r i)) * M 0 := by
    intro M
    simp_rw [hv_body, mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      · rw [Finset.sum_eq_single (Fin.last r)]
        · simp [mul_comm]
        · intro a _ ha; simp [Pi.single_eq_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single (0 : Fin (r + 1))]
      · simp [mul_comm]
      · intro a _ ha; simp [Pi.single_eq_of_ne ha]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hv_dot_M1 : ∑ a : Fin (r + 1), M1 a * v a.castSucc.castSucc =
      (T - α1) * (T - α2) * φ1.eval T := by
    rw [hv_dot_gen M1, show M1 (Fin.last r) = 0 from hM1_r, mul_zero, add_zero, hprod_erase_r2]
    simp_rw [hprod_erase_m]
    have hφ1_ev : φ1.eval T =
        (T - β1) * (∑ m : Fin r, (w0 m.castSucc.castSucc.castSucc *
          (∑ d : Fin (r + 1), M1 d * (stepTwoSlast k r m) ^ d.val)) *
          ∏ l ∈ Finset.univ.erase m, (T - (l.val : k))) +
        (w0 (Fin.last (r + 2)) * M1 0) * PΛ.eval T := by
      simp only [φ1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      congr 2
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [hφ1_ev, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ by ring
    · ring
  have hv_dot_M2 : ∑ a : Fin (r + 1), M2 a * v a.castSucc.castSucc =
      (T - β1) * φ2.eval T := by
    rw [hv_dot_gen M2, show M2 0 = 0 from hM2_0, mul_zero, add_zero,
      hprod_erase_r, hprod_erase_r1]
    simp_rw [hprod_erase_m]
    have hφ2_ev : φ2.eval T =
        (T - α1) * (T - α2) * (∑ m : Fin r, (w0 m.castSucc.castSucc.castSucc *
          (∑ d : Fin (r + 1), M2 d * (stepTwoSlast k r m) ^ d.val)) *
          ∏ l ∈ Finset.univ.erase m, (T - (l.val : k))) +
        (w0 (Fin.last r).castSucc.castSucc * (T - α2) +
         2 * w0 (Fin.last (r + 1)).castSucc * (T - α1)) *
        M2 (Fin.last r) * PΛ.eval T := by
      simp only [φ2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      congr 2
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [hφ2_ev, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ by ring
    · ring
  rw [evalQuadric_of_vanish_Λ Q hΛ h11 h22 v, hv_idx1, hv_idx2]
  change (c1 * PΛ.eval T * (T - β1)) * (∑ a : Fin (r + 1), M1 a * v a.castSucc.castSucc) +
      (c2 * PΛ.eval T * (T - α1) * (T - α2)) *
        (∑ a : Fin (r + 1), M2 a * v a.castSucc.castSucc) +
      b * (c1 * PΛ.eval T * (T - β1)) * (c2 * PΛ.eval T * (T - α1) * (T - α2)) = _
  rw [hv_dot_M1, hv_dot_M2]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Inserting two distinct parameters `c1 ≠ c2` disjoint from an injective family
`sp : Fin (r + 2) → k` via `embedΛ` and `Fin.snoc` produces an injective family on
`Fin (r + 4)`. -/
theorem embedΛ_spinePt_injective {k : Type*} {r : ℕ}
    {sp : Fin (r + 2) → k} (hsp_inj : Function.Injective sp)
    {c1 c2 : k} (hc12 : c1 ≠ c2)
    (hnot1 : ∀ j : Fin (r + 2), sp j ≠ c1) (hnot2 : ∀ j : Fin (r + 2), sp j ≠ c2) :
    Function.Injective
      (Fin.snoc (embedΛ (fun m : Fin (r + 1) ↦ sp m.castSucc) c1 c2)
        (sp (Fin.last (r + 1)))) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun a1 ↦ ?_) a
  · refine Fin.lastCases (fun _ ↦ rfl) (fun b1 ↦ ?_) b
    refine Fin.lastCases ?_ (fun b2 ↦ ?_) b1
    · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc, embedΛ_last] at h
      exact absurd h (hnot2 (Fin.last (r + 1)))
    · refine Fin.lastCases ?_ (fun l ↦ ?_) b2
      · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc, embedΛ_last_castSucc] at h
        exact absurd h (hnot1 (Fin.last (r + 1)))
      · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc, embedΛ_castSucc_castSucc] at h
        exact absurd (hsp_inj h).symm (Fin.castSucc_ne_last l)
  · refine Fin.lastCases ?_ (fun b1 ↦ ?_) b
    · refine Fin.lastCases ?_ (fun a2 ↦ ?_) a1
      · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc, embedΛ_last] at h
        exact absurd h.symm (hnot2 (Fin.last (r + 1)))
      · refine Fin.lastCases ?_ (fun l ↦ ?_) a2
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc, embedΛ_last_castSucc] at h
          exact absurd h.symm (hnot1 (Fin.last (r + 1)))
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc, embedΛ_castSucc_castSucc] at h
          exact absurd (hsp_inj h) (Fin.castSucc_ne_last l)
    · refine Fin.lastCases ?_ (fun a2 ↦ ?_) a1
      · refine Fin.lastCases (fun _ ↦ rfl) (fun b2 ↦ ?_) b1
        refine Fin.lastCases ?_ (fun l ↦ ?_) b2
        · intro h; simp only [Fin.snoc_castSucc, embedΛ_last, embedΛ_last_castSucc] at h
          exact absurd h.symm hc12
        · intro h; simp only [Fin.snoc_castSucc, embedΛ_last, embedΛ_castSucc_castSucc] at h
          exact absurd h.symm (hnot2 l.castSucc)
      · refine Fin.lastCases ?_ (fun b2 ↦ ?_) b1
        · refine Fin.lastCases ?_ (fun l ↦ ?_) a2
          · intro h; simp only [Fin.snoc_castSucc, embedΛ_last, embedΛ_last_castSucc] at h
            exact absurd h hc12
          · intro h; simp only [Fin.snoc_castSucc, embedΛ_last, embedΛ_castSucc_castSucc] at h
            exact absurd h (hnot2 l.castSucc)
        · refine Fin.lastCases ?_ (fun l1 ↦ ?_) a2
          · refine Fin.lastCases (fun _ ↦ rfl) (fun l2 ↦ ?_) b2
            intro h; simp only [Fin.snoc_castSucc, embedΛ_last_castSucc,
              embedΛ_castSucc_castSucc] at h
            exact absurd h.symm (hnot1 l2.castSucc)
          · refine Fin.lastCases ?_ (fun l2 ↦ ?_) b2
            · intro h; simp only [Fin.snoc_castSucc, embedΛ_last_castSucc,
                embedΛ_castSucc_castSucc] at h
              exact absurd h (hnot1 l1.castSucc)
            · intro h; simp only [Fin.snoc_castSucc, embedΛ_castSucc_castSucc] at h
              have := Fin.castSucc_injective _ (hsp_inj h)
              subst this; rfl

/-- Affinely rescaling an injective family `tp : Fin (r + 1) → k` avoiding `t1 ≠ t2` by
`t ↦ (t - t1) / (t2 - t1)` and adjoining `0` and `1` via `embedΛ` produces an injective family
on `Fin (r + 3)`. -/
theorem embedΛ_tp_injective {k : Type*} [Field k] {r : ℕ}
    {tp : Fin (r + 1) → k} (htp_inj : Function.Injective tp)
    {t1 t2 : k} (ht12 : t1 ≠ t2)
    (ht1 : ∀ m, tp m ≠ t1) (ht2 : ∀ m, tp m ≠ t2) :
    Function.Injective (embedΛ (fun m : Fin (r + 1) ↦ (tp m - t1) / (t2 - t1)) 0 1) := by
  have hd : t2 - t1 ≠ 0 := sub_ne_zero.mpr ht12.symm
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun a1 ↦ ?_) a
  · refine Fin.lastCases (fun _ ↦ rfl) (fun b1 ↦ ?_) b
    refine Fin.lastCases ?_ (fun l ↦ ?_) b1
    · intro h; simp only [embedΛ_last, embedΛ_last_castSucc] at h; exact absurd h one_ne_zero
    · intro h; simp only [embedΛ_last, embedΛ_castSucc_castSucc] at h
      have h1 := (div_eq_one_iff_eq hd).mp h.symm
      exact absurd (by linear_combination h1 : tp l = t2) (ht2 l)
  · refine Fin.lastCases ?_ (fun b1 ↦ ?_) b
    · refine Fin.lastCases ?_ (fun l ↦ ?_) a1
      · intro h; simp only [embedΛ_last, embedΛ_last_castSucc] at h
        exact absurd h.symm one_ne_zero
      · intro h; simp only [embedΛ_last, embedΛ_castSucc_castSucc] at h
        have h1 := (div_eq_one_iff_eq hd).mp h
        exact absurd (by linear_combination h1 : tp l = t2) (ht2 l)
    · refine Fin.lastCases ?_ (fun l1 ↦ ?_) a1
      · refine Fin.lastCases (fun _ ↦ rfl) (fun l2 ↦ ?_) b1
        intro h; simp only [embedΛ_last_castSucc, embedΛ_castSucc_castSucc] at h
        have h0 := (div_eq_zero_iff.mp h.symm).resolve_right hd
        exact absurd (sub_eq_zero.mp h0) (ht1 l2)
      · refine Fin.lastCases ?_ (fun l2 ↦ ?_) b1
        · intro h; simp only [embedΛ_last_castSucc, embedΛ_castSucc_castSucc] at h
          have h0 := (div_eq_zero_iff.mp h).resolve_right hd
          exact absurd (sub_eq_zero.mp h0) (ht1 l1)
        · intro h; simp only [embedΛ_castSucc_castSucc] at h
          have h1 := sub_left_inj.mp ((div_left_inj₀ hd).mp h)
          rw [htp_inj h1]

/-- Appending an element `c` not in the range of an injective function `f : Fin n → k` via
`Fin.snoc` yields an injective function on `Fin (n + 1)`. -/
theorem snoc_of_injective {k : Type*} {n : ℕ}
    {f : Fin n → k} (hf : Function.Injective f) {c : k} (hc : ∀ i, f i ≠ c) :
    Function.Injective (Fin.snoc f c) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a
  · refine Fin.lastCases (fun _ ↦ rfl) (fun b' h ↦ ?_) b
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd h.symm (hc b')
  · refine Fin.lastCases (fun h ↦ ?_) (fun b' h ↦ ?_) b
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h (hc a')
    · simp only [Fin.snoc_castSucc] at h
      rw [hf h]

end TwoHyperplaneTooth

end AlgebraicGeometry
