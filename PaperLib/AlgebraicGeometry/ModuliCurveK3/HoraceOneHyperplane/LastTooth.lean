module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.OneHyperplaneLift
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.PreComb

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination

/-!
# Shared One-Hyperplane Helpers and Odd-Step Last-Tooth Construction

Provides the quadric restriction, line-evaluation, and parameter-injectivity helpers shared by the
two one-hyperplane Horace inductive steps (`r → r + 1`), together with the explicit Lagrange
last-tooth family (`stepOddElast`, `stepOddWlast`, `stepOddGlast`) and its `ε = 0` nondegeneracy
properties (`stepOdd_lastTooth_props`) used in the odd step `(r, s) ↦ (r + 1, s + 1)`.

## Main declarations

* `AlgebraicGeometry.evalQuadric_resH_eq`, `AlgebraicGeometry.evalQuadric_snoc_zero_one`,
  `AlgebraicGeometry.mulVec_quadricEvalMat_eval_one`, `AlgebraicGeometry.horaceLinePtOne_eval_eq`,
  `AlgebraicGeometry.snoc_spinePt_injective`, `AlgebraicGeometry.snoc_shift_tp_injective`:
  evaluation and injectivity primitives for one-hyperplane Horace specialization.
* `AlgebraicGeometry.stepOddElast`, `AlgebraicGeometry.stepOddWlast`,
  `AlgebraicGeometry.stepOddGlast`: column matrix, Lagrange weights, and Lagrange curve matrix for
  the extra tooth in the odd one-hyperplane step.
* `AlgebraicGeometry.stepOddElast_def`, `AlgebraicGeometry.stepOddElast_apply_last`,
  `AlgebraicGeometry.stepOddElast_apply_castSucc`, `AlgebraicGeometry.stepOddWlast_def`,
  `AlgebraicGeometry.stepOddElast_mulVec_stepOddWlast`, `AlgebraicGeometry.stepOddGlast_def`,
  `AlgebraicGeometry.stepOddGlast_map`, `AlgebraicGeometry.stepOdd_lastTooth_props`: API and
  nondegeneracy properties of the odd-step last tooth.
-/

public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (eval_mulVec_poly eval_veroneseHom_poly)

section OneHyperplaneHelpers

/-- Evaluating the hyperplane restriction of a quadric `Q` at `v` equals evaluating `Q` at
`Fin.snoc v 0`. -/
theorem evalQuadric_resH_eq {k : Type*} [Field k] {r : ℕ}
    (Q : Quadric k (r + 1)) (v : Fin (r + 1) → k) :
    evalQuadric (fun p : Sym2 (Fin (r + 1)) ↦ Q (p.map Fin.castSucc)) v =
      evalQuadric Q (Fin.snoc v 0) := by
  simp only [evalQuadric_def]
  let emb : Sym2 (Fin (r + 1)) → Sym2 (Fin (r + 2)) := Sym2.map Fin.castSucc
  have hemb_inj : Function.Injective emb := Sym2.map.injective (Fin.castSucc_injective _)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    induction p using Sym2.ind with
    | _ a b => simp [emb, quadricEvalVec_mk]
  · intro p _ hp
    induction p using Sym2.ind with
    | _ x y =>
      revert hp
      refine Fin.lastCases ?_ ?_ x <;> refine Fin.lastCases ?_ ?_ y
      · intro _; simp [quadricEvalVec_mk]
      · intro b _; simp [quadricEvalVec_mk]
      · intro a _; simp [quadricEvalVec_mk]
      · intro a b hp
        exact absurd (Finset.mem_image.mpr ⟨s(b, a), Finset.mem_univ _, rfl⟩) hp

/-- Evaluating a quadric `Q` at `Fin.snoc 0 1` extracts its pure last-coordinate coefficient. -/
theorem evalQuadric_snoc_zero_one {k : Type*} [Field k] {r : ℕ}
    (Q : Quadric k (r + 1)) :
    evalQuadric Q (Fin.snoc 0 1) = Q s(Fin.last (r + 1), Fin.last (r + 1)) := by
  simp only [evalQuadric_def]
  rw [Finset.sum_eq_single s(Fin.last (r + 1), Fin.last (r + 1))]
  · simp [quadricEvalVec_mk]
  · intro p _ hp
    induction p using Sym2.ind with
    | _ x y =>
      revert hp
      refine Fin.lastCases ?_ ?_ x <;> refine Fin.lastCases ?_ ?_ y
      · intro hp; exact absurd rfl hp
      · intro b _; simp [quadricEvalVec_mk]
      · intro a _; simp [quadricEvalVec_mk]
      · intro a b _; simp [quadricEvalVec_mk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Evaluating a polynomial quadric-evaluation matrix at `ε` and multiplying by `Q` computes
`evalQuadric Q` on the `ε`-evaluated row vectors. -/
theorem mulVec_quadricEvalMat_eval_one {k : Type*} [Field k] {ι : Type*} {r : ℕ}
    (rowVec : ι → Fin (r + 1) → k[X]) (ε : k) (Q : Quadric k r) (idx : ι) :
    ((Matrix.of fun i p ↦ quadricEvalVec (rowVec i) p).map (Polynomial.eval ε)).mulVec Q idx =
      evalQuadric Q (fun d ↦ (rowVec idx d).eval ε) := by
  rw [evalQuadric_eq_dotProduct, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h := quadricEvalVec_map (Polynomial.evalRingHom ε) (rowVec idx) p
  change (quadricEvalVec (rowVec idx) p).eval ε =
    quadricEvalVec (fun d ↦ (rowVec idx d).eval ε) p at h
  simp only [Matrix.map_apply, Matrix.of_apply, h, mul_comm]

/-- For nonzero `ε` and `c`, evaluating `horaceLinePtOne k r c` at `ε` yields a nonzero scalar
multiple of the `ε`-specialized spine applied to `veroneseHom (r + 1) 1 (c * ε)⁻¹`. -/
theorem horaceLinePtOne_eval_eq {k : Type*} [Field k] {r : ℕ}
    {ε c : k} (hε : ε ≠ 0) (hc : c ≠ 0) :
    (fun d ↦ (horaceLinePtOne k r c d).eval ε) =
      (ε⁻¹ * (c * ε) ^ (r + 1)) •
        ((horaceSpineOne k r).map (Polynomial.eval ε)).mulVec
          (veroneseHom (r + 1) 1 ((c * ε)⁻¹)) := by
  have hcε : c * ε ≠ 0 := mul_ne_zero hc hε
  have h := congrArg (fun v : Fin (r + 2) → k[X] ↦ fun d ↦ (v d).eval ε)
    (horaceLinePtOne_mul_X r c)
  have hR : (fun d ↦ ((horaceSpineOne k r).mulVec
        (veroneseHom (r + 1) (Polynomial.C c * Polynomial.X) 1) d).eval ε) =
      ((horaceSpineOne k r).map (Polynomial.eval ε)).mulVec (veroneseHom (r + 1) (c * ε) 1) := by
    rw [eval_mulVec_poly, eval_veroneseHom_poly]
    simp
  have hscale : veroneseHom (r + 1) (c * ε) 1 =
      (c * ε) ^ (r + 1) • veroneseHom (r + 1) 1 ((c * ε)⁻¹) := by
    have hs := veroneseHom_smul (r + 1) (c * ε) 1 ((c * ε)⁻¹)
    rwa [mul_one, mul_inv_cancel₀ hcε] at hs
  ext d
  have hd := congrFun (h.trans hR) d
  simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X] at hd
  rw [hscale, Matrix.mulVec_smul] at hd
  simp only [Pi.smul_apply, smul_eq_mul] at hd ⊢
  apply mul_left_cancel₀ hε
  rw [hd]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]

/-- Inserting a fresh spine parameter `c` before the last entry of an injective `Fin (r + 2) → k`
tuple preserves injectivity. -/
theorem snoc_spinePt_injective {k : Type*} {r : ℕ}
    {sp : Fin (r + 2) → k} (hsp_inj : Function.Injective sp)
    {c : k} (hnot : ∀ j : Fin (r + 2), sp j ≠ c) :
    Function.Injective
      (Fin.snoc (Fin.snoc (fun m : Fin (r + 1) ↦ sp m.castSucc) c) (sp (Fin.last (r + 1)))) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a
  · refine Fin.lastCases (fun _ ↦ rfl) (fun b' ↦ ?_) b
    refine Fin.lastCases ?_ (fun l h ↦ ?_) b'
    · intro h
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h (hnot (Fin.last (r + 1)))
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd (hsp_inj h).symm (Fin.castSucc_ne_last l)
  · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · refine Fin.lastCases ?_ (fun l h ↦ ?_) a'
      · intro h
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h.symm (hnot (Fin.last (r + 1)))
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd (hsp_inj h) (Fin.castSucc_ne_last l)
    · refine Fin.lastCases ?_ (fun l₁ ↦ ?_) a'
      · refine Fin.lastCases (fun _ ↦ rfl) (fun l₂ h ↦ ?_) b'
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
        exact absurd h.symm (hnot l₂.castSucc)
      · refine Fin.lastCases ?_ (fun l₂ h ↦ ?_) b'
        · intro h
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd h (hnot l₁.castSucc)
        · simp only [Fin.snoc_castSucc] at h
          exact congrArg (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc_injective _ (hsp_inj h))

/-- Shifting an injective tuple `tp` by an avoided value `t` and appending `0` yields an injective
tuple. -/
theorem snoc_shift_tp_injective {k : Type*} [Field k] {r : ℕ}
    {tp : Fin (r + 1) → k} (htp_inj : Function.Injective tp)
    {t : k} (ht : ∀ m : Fin (r + 1), tp m ≠ t) :
    Function.Injective (Fin.snoc (fun m ↦ tp m - t) 0) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun l₁ ↦ ?_) a
  · refine Fin.lastCases (fun _ ↦ rfl) (fun l h ↦ ?_) b
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd h.symm (sub_ne_zero.mpr (ht l))
  · refine Fin.lastCases ?_ (fun l₂ h ↦ ?_) b
    · intro h
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h (sub_ne_zero.mpr (ht l₁))
    · simp only [Fin.snoc_castSucc] at h
      exact congrArg Fin.castSucc (htp_inj (sub_left_inj.mp h))

/-- Column matrix for the extra tooth in the odd one-hyperplane step. -/
noncomputable def stepOddElast (k : Type*) [Field k] (r : ℕ) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) k[X] :=
  Matrix.of fun d m ↦
    Fin.lastCases (horaceLinePtOne k r 2 d)
      (fun l ↦ (horaceSpineOne k r).mulVec
        (veroneseHom (r + 1) 1 (Polynomial.C (l.val : k))) d) m

/-- Definitional formula for `stepOddElast`. -/
theorem stepOddElast_def (k : Type*) [Field k] (r : ℕ) :
    stepOddElast k r =
      Matrix.of fun d m ↦
        Fin.lastCases (horaceLinePtOne k r 2 d)
          (fun l ↦ (horaceSpineOne k r).mulVec
            (veroneseHom (r + 1) 1 (Polynomial.C (l.val : k))) d) m := by
  rfl

@[simp]
theorem stepOddElast_apply_last (k : Type*) [Field k] (r : ℕ) (d : Fin (r + 2)) :
    stepOddElast k r d (Fin.last (r + 1)) = horaceLinePtOne k r 2 d := by
  simp [stepOddElast]

@[simp]
theorem stepOddElast_apply_castSucc (k : Type*) [Field k] (r : ℕ) (d : Fin (r + 2))
    (l : Fin (r + 1)) :
    stepOddElast k r d l.castSucc =
      (horaceSpineOne k r).mulVec (veroneseHom (r + 1) 1 (Polynomial.C (l.val : k))) d := by
  simp [stepOddElast]

/-- Lagrange weight vector for the extra tooth in the odd one-hyperplane step. -/
noncomputable def stepOddWlast (k : Type*) [Field k] (r : ℕ) : Fin (r + 2) → k[X] :=
  (stepOddElast k r).adjugate.mulVec (horaceLinePtOne k r 3)

/-- Definitional formula for `stepOddWlast`. -/
theorem stepOddWlast_def (k : Type*) [Field k] (r : ℕ) :
    stepOddWlast k r = (stepOddElast k r).adjugate.mulVec (horaceLinePtOne k r 3) := by
  rfl

/-- Applying `stepOddElast` to `stepOddWlast` yields `det(stepOddElast) • horaceLinePtOne k r 3`. -/
theorem stepOddElast_mulVec_stepOddWlast (k : Type*) [Field k] (r : ℕ) :
    (stepOddElast k r).mulVec (stepOddWlast k r) =
      (stepOddElast k r).det • horaceLinePtOne k r 3 := by
  simp only [stepOddWlast, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Lagrange curve matrix for the extra tooth in the odd one-hyperplane step. -/
noncomputable def stepOddGlast (k : Type*) [Field k] (r : ℕ) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) k[X] :=
  lagrangeCurveMat (r + 1) (stepOddElast k r) (stepOddWlast k r)
    (fun m ↦ Polynomial.C (m.val : k))

/-- Definitional formula for `stepOddGlast`. -/
theorem stepOddGlast_def (k : Type*) [Field k] (r : ℕ) :
    stepOddGlast k r =
      lagrangeCurveMat (r + 1) (stepOddElast k r) (stepOddWlast k r)
        (fun m ↦ Polynomial.C (m.val : k)) := by
  rfl

/-- Evaluating `stepOddGlast k r` at any scalar `t : k` commutes with `lagrangeCurveMat`. -/
theorem stepOddGlast_map (k : Type*) [Field k] (r : ℕ) (t : k) :
    (stepOddGlast k r).map (Polynomial.eval t) =
      lagrangeCurveMat (r + 1) ((stepOddElast k r).map (Polynomial.eval t))
        (fun m ↦ (stepOddWlast k r m).eval t) (fun m ↦ (m.val : k)) := by
  have h := lagrangeCurveMat_map (Polynomial.evalRingHom t) (r + 1) (stepOddElast k r)
    (stepOddWlast k r) (fun m ↦ Polynomial.C (m.val : k))
  change (stepOddGlast k r).map (Polynomial.eval t) =
    lagrangeCurveMat (r + 1) ((stepOddElast k r).map (Polynomial.eval t))
      (fun m ↦ (stepOddWlast k r m).eval t) (fun m ↦ (Polynomial.C (m.val : k)).eval t) at h
  simpa only [Polynomial.eval_C] using h

/-- Evaluation and nondegeneracy of the last-tooth matrix `stepOddGlast` at `X = 0` in the odd
one-hyperplane step. -/
theorem stepOdd_lastTooth_props {k : Type*} [Field k] [CharZero k] (r : ℕ) :
    (Matrix.of fun d (m : Fin (r + 1)) ↦ veroneseHom r 1 (m.val : k) d).det ≠ 0 ∧
      (∀ m : Fin (r + 1),
        (fun d ↦ ((horaceSpineOne k r).mulVec
            (veroneseHom (r + 1) 1 (Polynomial.C (m.val : k))) d).eval 0) =
          Fin.snoc (veroneseHom r 1 (m.val : k)) 0) ∧
      (∀ m : Fin (r + 2),
        ((stepOddElast k r).map (Polynomial.eval 0)) (Fin.last (r + 1)) m =
          if m = Fin.last (r + 1) then 1 else 0) ∧
      (∀ m : Fin (r + 2), (stepOddWlast k r m).eval 0 ≠ 0) ∧
      ((stepOddGlast k r).map (Polynomial.eval 0)).det ≠ 0 ∧
      (stepOddGlast k r).det ≠ 0 := by
  let slast : Fin (r + 1) → k := fun m ↦ (m.val : k)
  have hslast_inj : Function.Injective slast := fun a b h ↦ by
    dsimp only [slast] at h; exact Fin.ext (Nat.cast_injective h)
  let alast : Fin (r + 2) → k := fun m ↦ (m.val : k)
  have halast_inj : Function.Injective alast := fun a b h ↦ by
    dsimp only [alast] at h; exact Fin.ext (Nat.cast_injective h)
  let V : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.of fun d m ↦ veroneseHom r 1 (slast m) d
  have hV_det : V.det ≠ 0 := by
    have hV : V = (Matrix.vandermonde slast).transpose := by
      ext d m; simp [V, Matrix.vandermonde, veroneseHom_apply]
    rw [hV, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hslast_inj
  have hxlast0 : ∀ m : Fin (r + 1),
      (fun d ↦ ((horaceSpineOne k r).mulVec
          (veroneseHom (r + 1) 1 (Polynomial.C (m.val : k))) d).eval 0) =
        Fin.snoc (veroneseHom r 1 (m.val : k)) 0 := by
    intro m; ext d
    have h := congrFun (horaceSpineOne_mulVec_veroneseHom r 1 (Polynomial.C (m.val : k))) d
    rw [h]
    refine Fin.lastCases (by simp) (fun l ↦ by simp [veroneseHom_apply]) d
  let Elast0 : Matrix (Fin (r + 2)) (Fin (r + 2)) k := (stepOddElast k r).map (Polynomial.eval 0)
  have hElast0_lastRow : ∀ m : Fin (r + 2),
      Elast0 (Fin.last (r + 1)) m = if m = Fin.last (r + 1) then 1 else 0 := by
    intro m
    refine Fin.lastCases (by simp [Elast0, horaceLinePtOne_last]) (fun l ↦ ?_) m
    have hne : l.castSucc ≠ Fin.last (r + 1) := Fin.castSucc_ne_last l
    have h0 := congrFun (hxlast0 l) (Fin.last (r + 1))
    simpa [Elast0, hne] using h0
  have hElast0_det : Elast0.det = V.det := by
    have hsub : Elast0.submatrix Fin.castSucc Fin.castSucc = V := by
      ext d m
      have h0 := congrFun (hxlast0 m) d.castSucc
      simpa [Elast0, V, slast, Matrix.submatrix_apply] using h0
    rw [Matrix.det_succ_row Elast0 (Fin.last (r + 1)), Finset.sum_eq_single (Fin.last (r + 1))]
    · simp only [Fin.succAbove_last, hElast0_lastRow, ↓reduceIte, mul_one, hsub]
      have hpow : (-1 : k) ^ ((Fin.last (r + 1)).val + (Fin.last (r + 1)).val) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hpow, one_mul]
    · intro m _ hm; simp [hElast0_lastRow, hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hEwlast := stepOddElast_mulVec_stepOddWlast k r
  let wlast0 : Fin (r + 2) → k := fun m ↦ (stepOddWlast k r m).eval 0
  have hElast_eval_det : ((stepOddElast k r).det).eval 0 = V.det := by
    have h := RingHom.map_det (Polynomial.evalRingHom 0) (stepOddElast k r)
    simpa [Elast0, hElast0_det] using h
  have hEwlast0 : Elast0.mulVec wlast0 =
      V.det • Fin.snoc (Pi.single (Fin.last r) (2 : k)) 1 := by
    have h := congrArg (fun v : Fin (r + 2) → k[X] ↦ fun d ↦ (v d).eval 0) hEwlast
    have hL : (fun d ↦ ((stepOddElast k r).mulVec (stepOddWlast k r) d).eval 0) =
        Elast0.mulVec wlast0 :=
      eval_mulVec_poly (stepOddElast k r) (stepOddWlast k r) 0
    have hy30 : (fun d ↦ (horaceLinePtOne k r 3 d).eval 0) =
        Fin.snoc (Pi.single (Fin.last r) (2 : k)) 1 := by
      simpa [show (3 : k) - 1 = 2 by norm_num] using horaceLinePtOne_eval_zero r (3 : k)
    have hR : (fun d ↦ (((stepOddElast k r).det • horaceLinePtOne k r 3) d).eval 0) =
        V.det • Fin.snoc (Pi.single (Fin.last r) (2 : k)) 1 := by
      ext d; simp [hElast_eval_det, congrFun hy30 d]
    rw [← hL, h, hR]
  have hwlast0_last : wlast0 (Fin.last (r + 1)) = V.det := by
    have h := congrFun hEwlast0 (Fin.last (r + 1))
    simp only [Matrix.mulVec, dotProduct, hElast0_lastRow, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, Fin.snoc_last,
      smul_eq_mul, mul_one] at h
    exact h
  have hVwlast0 : V.mulVec (fun m : Fin (r + 1) ↦ wlast0 m.castSucc) =
      V.det • Pi.single (Fin.last r) (1 : k) := by
    ext d
    have h := congrFun hEwlast0 d.castSucc
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h
    have hy20 := congrFun (horaceLinePtOne_eval_zero r (2 : k)) d.castSucc
    have hlast_term : Elast0 d.castSucc (Fin.last (r + 1)) * wlast0 (Fin.last (r + 1)) =
        (Pi.single (Fin.last r) (1 : k) : Fin (r + 1) → k) d * V.det := by
      have h1 : Elast0 d.castSucc (Fin.last (r + 1)) =
          (Pi.single (Fin.last r) (1 : k) : Fin (r + 1) → k) d := by
        simpa [Elast0, show (2 : k) - 1 = 1 by norm_num] using hy20
      rw [h1, hwlast0_last]
    rw [hlast_term] at h
    have hsub : ∑ m : Fin (r + 1), Elast0 d.castSucc m.castSucc * wlast0 m.castSucc =
        V.det * (Pi.single (Fin.last r) (1 : k) : Fin (r + 1) → k) d := by
      by_cases hd : d = Fin.last r
      · subst hd
        simp only [Pi.smul_apply, Fin.snoc_castSucc, Pi.single_eq_same, smul_eq_mul, one_mul,
          mul_one] at h ⊢
        linear_combination h
      · simp only [Pi.smul_apply, Fin.snoc_castSucc, Pi.single_eq_of_ne hd, smul_eq_mul,
          zero_mul, mul_zero, add_zero] at h ⊢
        exact h
    have hE0 : ∀ m : Fin (r + 1), Elast0 d.castSucc m.castSucc = V d m := fun m ↦ by
      have h0 := congrFun (hxlast0 m) d.castSucc
      simpa [Elast0, V, slast] using h0
    simpa [Matrix.mulVec, dotProduct, hE0] using hsub
  have hwlast0_ne : ∀ m : Fin (r + 2), wlast0 m ≠ 0 := by
    intro m
    refine Fin.lastCases (by rwa [hwlast0_last]) (fun l hl ↦ ?_) m
    let Pl : k[X] := ∏ j ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (slast j))
    have hPl_monic : Pl.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (slast j)
    have hPl_deg : Pl.natDegree = r := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (slast j)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ l)]
    have hPl_eval : ∀ t : k, Pl.eval t = ∑ d : Fin (r + 1), Pl.coeff d.val * t ^ d.val :=
      fun t ↦ by
        rw [Polynomial.eval_eq_sum_range' (by omega : Pl.natDegree < r + 1),
          ← Fin.sum_univ_eq_sum_range (fun i ↦ Pl.coeff i * t ^ i) (r + 1)]
    have hsum : ∑ m' : Fin (r + 1), wlast0 m'.castSucc * Pl.eval (slast m') = V.det := by
      calc
        ∑ m' : Fin (r + 1), wlast0 m'.castSucc * Pl.eval (slast m')
            = ∑ m' : Fin (r + 1), ∑ d : Fin (r + 1),
                Pl.coeff d.val * (V d m' * wlast0 m'.castSucc) := by
              refine Finset.sum_congr rfl fun m' _ ↦ ?_
              rw [hPl_eval (slast m'), Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ ↦ by simp [V, veroneseHom_apply]; ring
        _ = ∑ d : Fin (r + 1), Pl.coeff d.val *
              ∑ m' : Fin (r + 1), V d m' * wlast0 m'.castSucc := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum ..).symm
        _ = ∑ d : Fin (r + 1), Pl.coeff d.val *
              (V.det * (Pi.single (Fin.last r) (1 : k) : Fin (r + 1) → k) d) := by
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              have h := congrFun hVwlast0 d
              simpa [Matrix.mulVec, dotProduct] using congrArg (Pl.coeff d.val * ·) h
        _ = Pl.coeff r * V.det := by
              rw [Finset.sum_eq_single (Fin.last r)]
              · simp
              · intro d _ hd; simp [hd]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = V.det := by
              rw [show Pl.coeff r = Pl.leadingCoeff by rw [Polynomial.leadingCoeff, hPl_deg],
                hPl_monic.leadingCoeff, one_mul]
    rw [Finset.sum_eq_single l] at hsum
    · rw [hl, zero_mul] at hsum; exact hV_det hsum.symm
    · intro j _ hjl
      have h0 : Pl.eval (slast j) = 0 := by
        simp only [Pl, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjl, Finset.mem_univ j⟩) (by simp)
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  have hGlast0_det : ((stepOddGlast k r).map (Polynomial.eval 0)).det ≠ 0 := by
    rw [stepOddGlast_map k r 0]
    exact lagrangeCurveMat_det_ne_zero (r + 1) Elast0 wlast0 alast
      (by rwa [hElast0_det]) hwlast0_ne halast_inj
  have hGlast_det : (stepOddGlast k r).det ≠ 0 := fun h0 ↦ hGlast0_det (by
    have h := RingHom.map_det (Polynomial.evalRingHom 0) (stepOddGlast k r)
    rw [h0, map_zero] at h; exact h.symm)
  exact ⟨hV_det, hxlast0, hElast0_lastRow, hwlast0_ne, hGlast0_det, hGlast_det⟩

end OneHyperplaneHelpers

end AlgebraicGeometry
