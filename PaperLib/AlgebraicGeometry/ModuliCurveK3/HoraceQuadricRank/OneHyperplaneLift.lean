module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.PreComb

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination

/-!
# One-Hyperplane Horace Degeneration and Tooth Lift

Constructs the one-hyperplane degenerating spine `horaceSpineOne`, the rescaled line-branch point
family `horaceLinePtOne`, the lifted polynomial tooth matrix `horaceLiftToothOne`, and the
hyperplane quadric decomposition `evalQuadric_of_vanish_H` used in the `r → r + 1` Horace
inductive steps for rational combs.

## Main declarations

* `AlgebraicGeometry.horaceSpineOne`, `AlgebraicGeometry.horaceSpineOne_det`,
  `AlgebraicGeometry.horaceSpineOne_mulVec_veroneseHom`: one-hyperplane degenerating spine matrix
  in `Mat_{(r+2)×(r+2)}(k[X])`, its determinant `X`, and its action on `veroneseHom (r + 1)`.
* `AlgebraicGeometry.horaceLinePtOne`, `AlgebraicGeometry.horaceLinePtOne_last`,
  `AlgebraicGeometry.horaceLinePtOne_castSucc`, `AlgebraicGeometry.horaceLinePtOne_mul_X`,
  `AlgebraicGeometry.horaceLinePtOne_eval_zero`: rescaled polynomial point on the line branch
  `L₀ = span(e_r, e_{r+1})`.
* `AlgebraicGeometry.horaceLiftToothOne`: lifted polynomial tooth matrix `G_i(X)` and rescaled
  line-sample vector `z_i(X)` for the one-hyperplane Horace step `r → r + 1`.
* `AlgebraicGeometry.evalQuadric_of_vanish_H`: decomposition of `evalQuadric Q v` when `Q`
  vanishes on `H = {X_{r+1} = 0}` and at `e_{r+1}`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (PreComb vandermonde_weight_ne_zero
  vandermonde_weight_pow_succ_sub_ne_zero)

section OneHyperplaneHorace

/-- The one-hyperplane degenerating spine `g₀(X) ∈ Mat_{(r+2)×(r+2)}(k[X])` splitting
`R₀(X)` into `D₀ ⊂ H = {X_{r+1} = 0}` and the line `L₀ = span(e_r, e_{r+1})`. -/
noncomputable def horaceSpineOne (k : Type*) [Field k] (r : ℕ) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) k[X] :=
  Matrix.of fun i j ↦
    if i.val = r + 1 then
      if j.val = r + 1 then Polynomial.X else 0
    else if j.val = i.val then 1
    else if j.val = i.val + 1 then -Polynomial.X
    else 0

/-- The determinant of the one-hyperplane degenerating spine `horaceSpineOne k r` equals `X`. -/
theorem horaceSpineOne_det (k : Type*) [Field k] (r : ℕ) :
    (horaceSpineOne k r).det = Polynomial.X := by
  have htri : (horaceSpineOne k r).BlockTriangular id := by
    intro i j hij
    change j.val < i.val at hij
    simp only [horaceSpineOne, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  rw [Matrix.det_of_isUpperTriangular htri]
  rw [Finset.prod_eq_single (Fin.last (r + 1))]
  · simp [horaceSpineOne]
  · intro i _ hi
    have hne : i.val ≠ r + 1 := fun h ↦ hi (Fin.ext h)
    simp [horaceSpineOne, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of the one-hyperplane degenerating spine `horaceSpineOne k r` on the degree-`(r + 1)`
homogeneous Veronese curve. -/
theorem horaceSpineOne_mulVec_veroneseHom {k : Type*} [Field k] (r : ℕ) (u v : k[X]) :
    (horaceSpineOne k r).mulVec (veroneseHom (r + 1) u v) =
      Fin.snoc
        (fun j : Fin (r + 1) ↦ u ^ (r - j.val) * v ^ j.val * (u - Polynomial.X * v))
        (Polynomial.X * v ^ (r + 1)) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last, Matrix.mulVec, dotProduct, horaceSpineOne, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.last (r + 1))]
    · simp [veroneseHom_apply]
    · intro j _ hj
      have hne : j.val ≠ r + 1 := fun h ↦ hj (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j
    simp only [Fin.snoc_castSucc, Matrix.mulVec, dotProduct, horaceSpineOne, Matrix.of_apply]
    have hjne : j.val ≠ r + 1 := by omega
    have hne_pair : j.castSucc ≠ j.succ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    rw [Finset.sum_eq_add j.castSucc j.succ hne_pair]
    · have hpow : u ^ (r + 1 - j.val) = u ^ (r - j.val) * u := by
        rw [← pow_succ, show r - j.val + 1 = r + 1 - j.val by omega]
      have hpow2 : r + 1 - (j.val + 1) = r - j.val := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, hjne, ↓reduceIte, Nat.add_eq_left,
        one_ne_zero, veroneseHom_apply, hpow2]
      rw [hpow, pow_succ]
      ring
    · intro m _ ⟨hm1, hm2⟩
      have h1 : m.val ≠ j.val := fun h ↦ hm1 (Fin.ext h)
      have h2 : m.val ≠ j.val + 1 := fun h ↦ hm2 (Fin.ext h)
      simp [hjne, h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Rescaled point `y(c)(X)` on the `L₀` branch satisfying
`X • y(c) = horaceSpineOne *ᵥ veroneseHom (r + 1) (C c * X) 1` and
`y(c)(0) = (c - 1) • e_r + e_{r+1}`. -/
noncomputable def horaceLinePtOne (k : Type*) [Field k] (r : ℕ) (c : k) :
    Fin (r + 2) → k[X] :=
  Fin.snoc
    (fun j : Fin (r + 1) ↦
      Polynomial.C (c ^ (r - j.val) * (c - 1)) * Polynomial.X ^ (r - j.val))
    1

/-- The last coordinate of `horaceLinePtOne k r c` is identically `1`. -/
@[simp]
theorem horaceLinePtOne_last (k : Type*) [Field k] (r : ℕ) (c : k) :
    horaceLinePtOne k r c (Fin.last (r + 1)) = 1 :=
  Fin.snoc_last _ _

/-- The `j.castSucc`-th coordinate of `horaceLinePtOne k r c` is
`C (c ^ (r - j) * (c - 1)) * X ^ (r - j)`. -/
@[simp]
theorem horaceLinePtOne_castSucc (k : Type*) [Field k] (r : ℕ) (c : k) (j : Fin (r + 1)) :
    horaceLinePtOne k r c j.castSucc =
      Polynomial.C (c ^ (r - j.val) * (c - 1)) * Polynomial.X ^ (r - j.val) :=
  Fin.snoc_castSucc _ _ j

/-- Scaling `horaceLinePtOne k r c` by `X` recovers the degenerating spine evaluated at
`(C c * X, 1)`. -/
theorem horaceLinePtOne_mul_X {k : Type*} [Field k] (r : ℕ) (c : k) :
    (Polynomial.X : k[X]) • horaceLinePtOne k r c =
      (horaceSpineOne k r).mulVec (veroneseHom (r + 1) (Polynomial.C c * Polynomial.X) 1) := by
  rw [horaceSpineOne_mulVec_veroneseHom]
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [horaceLinePtOne]
  · intro j
    simp only [Pi.smul_apply, smul_eq_mul, horaceLinePtOne, Fin.snoc_castSucc, one_pow, mul_one,
      mul_pow, map_mul, map_pow, map_sub, map_one]
    ring

/-- At `X = 0`, `horaceLinePtOne k r c` specializes to `(c - 1) • e_r + e_{r+1}`. -/
theorem horaceLinePtOne_eval_zero {k : Type*} [Field k] (r : ℕ) (c : k) :
    (fun i ↦ (horaceLinePtOne k r c i).eval 0) =
      Fin.snoc (Pi.single (Fin.last r) (c - 1)) 1 := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [horaceLinePtOne]
  · intro j
    simp only [horaceLinePtOne, Fin.snoc_castSucc, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hj : j = Fin.last r
    · subst hj; simp
    · have hne : r - j.val ≠ 0 := by
        have hlt := j.isLt
        have hval : j.val ≠ r := fun h ↦ hj (Fin.ext h)
        omega
      simp [zero_pow hne, Pi.single_eq_of_ne hj]

/-- Lifted polynomial tooth matrix `G_i(X)` for one-hyperplane Horace (`r → r + 1`),
together with its rescaled line-sample vector `z_i(X)` at `(X, 1)`. -/
theorem horaceLiftToothOne {k : Type*} [Field k] [Infinite k] {r s : ℕ}
    (C : PreComb k r s) (i : Fin s) (tq : k) (htq : ∀ m, C.toothParam i m ≠ tq) :
    ∃ (G : Matrix (Fin (r + 2)) (Fin (r + 2)) k[X])
      (z : Fin (r + 2) → k[X])
      (cD aL bL : k),
      G.det ≠ 0 ∧ cD ≠ 0 ∧ aL ≠ 0 ∧ bL ≠ 0 ∧
      (∀ ε : k, (G.map (Polynomial.eval ε)).det ≠ 0 →
        (∀ m : Fin (r + 1), ∃ c : k, c ≠ 0 ∧
          (G.map (Polynomial.eval ε)).mulVec (veroneseHom (r + 1) (C.toothParam i m - tq) 1) =
            c • ((horaceSpineOne k r).map (Polynomial.eval ε)).mulVec
                  (veroneseHom (r + 1) 1 (C.spinePt i m.castSucc))) ∧
        (∃ c : k, c ≠ 0 ∧
          (G.map (Polynomial.eval ε)).mulVec (veroneseHom (r + 1) 0 1) =
            c • (fun d ↦ (horaceLinePtOne k r 2 d).eval ε)) ∧
        (∃ c : k, c ≠ 0 ∧
          (G.map (Polynomial.eval ε)).mulVec (veroneseHom (r + 1) 1 0) =
            c • ((horaceSpineOne k r).map (Polynomial.eval ε)).mulVec
                  (veroneseHom (r + 1) 1 (C.spinePt i (Fin.last (r + 1)))))) ∧
      (∀ u v : k,
        (G.map (Polynomial.eval 0)).mulVec (veroneseHom (r + 1) u v) =
          (cD * u) • Fin.snoc ((C.tooth i).mulVec (veroneseHom r (u + tq * v) v)) 0) ∧
      ((Polynomial.X : k[X]) • z = G.mulVec (veroneseHom (r + 1) Polynomial.X 1)) ∧
      ((fun d ↦ (z d).eval 0) =
        aL • Fin.snoc ((C.tooth i).mulVec (veroneseHom r tq 1)) 0 +
          bL • Fin.snoc (Pi.single (Fin.last r) (1 : k)) 1) := by
  let g₀ := horaceSpineOne k r
  let x : Fin (r + 2) → Fin (r + 2) → k[X] :=
    fun j ↦ g₀.mulVec (veroneseHom (r + 1) 1 (Polynomial.C (C.spinePt i j)))
  let y2 : Fin (r + 2) → k[X] := horaceLinePtOne k r 2
  let E : Matrix (Fin (r + 2)) (Fin (r + 2)) k[X] :=
    Matrix.of fun d m ↦ Fin.lastCases (y2 d) (fun l ↦ x l.castSucc d) m
  let w : Fin (r + 2) → k[X] := E.adjugate.mulVec (x (Fin.last (r + 1)))
  let τ : Fin (r + 1) → k := fun m ↦ C.toothParam i m - tq
  have hτ_inj : Function.Injective τ := fun a b hab ↦
    C.toothParam_injective i (sub_left_inj.mp hab)
  have hτ_ne : ∀ m, τ m ≠ 0 := fun m ↦ sub_ne_zero.mpr (htq m)
  let aPoly : Fin (r + 2) → k[X] := Fin.snoc (fun m ↦ Polynomial.C (τ m)) 0
  let aK : Fin (r + 2) → k := Fin.snoc τ 0
  have haK_inj : Function.Injective aK := by
    intro u v huv
    revert huv
    refine Fin.lastCases ?_ ?_ u <;> refine Fin.lastCases ?_ ?_ v
    · intro _; rfl
    · intro l huv
      simp only [aK, Fin.snoc_last, Fin.snoc_castSucc] at huv
      exact absurd huv.symm (hτ_ne l)
    · intro l huv
      simp only [aK, Fin.snoc_last, Fin.snoc_castSucc] at huv
      exact absurd huv (hτ_ne l)
    · intro l₁ l₂ huv
      simp only [aK, Fin.snoc_castSucc] at huv
      exact congrArg Fin.castSucc (hτ_inj huv)
  let G : Matrix (Fin (r + 2)) (Fin (r + 2)) k[X] := lagrangeCurveMat (r + 1) E w aPoly
  -- Evaluate `x j`, `y2`, and `E` at `X = 0`.
  let V : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.of fun d m ↦ veroneseHom r 1 (C.spinePt i m.castSucc) d
  have hV : V =
      (Matrix.vandermonde (fun m : Fin (r + 1) ↦ C.spinePt i m.castSucc)).transpose := by
    ext d m; simp [V, Matrix.vandermonde, veroneseHom_apply]
  have hV_det : V.det ≠ 0 := by
    rw [hV, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr
      ((C.spinePt_injective i).comp (Fin.castSucc_injective _))
  have hx_eq : ∀ j : Fin (r + 2),
      x j = Fin.snoc
        (fun d : Fin (r + 1) ↦
          Polynomial.C (C.spinePt i j ^ d.val) * (1 - Polynomial.X * Polynomial.C (C.spinePt i j)))
        (Polynomial.X * Polynomial.C (C.spinePt i j ^ (r + 1))) := by
    intro j
    simp [x, g₀, horaceSpineOne_mulVec_veroneseHom, one_pow, one_mul, map_pow]
  have hx0 : ∀ j : Fin (r + 2),
      (fun d ↦ (x j d).eval 0) = Fin.snoc (veroneseHom r 1 (C.spinePt i j)) 0 := by
    intro j; ext d
    rw [hx_eq j]
    refine Fin.lastCases ?_ ?_ d
    · simp
    · intro l; simp [veroneseHom_apply]
  have hy20 : (fun d ↦ (y2 d).eval 0) = Fin.snoc (Pi.single (Fin.last r) (1 : k)) 1 := by
    have h := horaceLinePtOne_eval_zero r (2 : k)
    norm_num at h
    exact h
  let E0 : Matrix (Fin (r + 2)) (Fin (r + 2)) k := E.map (Polynomial.eval 0)
  have hE0_lastRow : ∀ m : Fin (r + 2),
      E0 (Fin.last (r + 1)) m = if m = Fin.last (r + 1) then 1 else 0 := by
    intro m
    refine Fin.lastCases ?_ ?_ m
    · simp [E0, E, y2, horaceLinePtOne]
    · intro l
      have hne : l.castSucc ≠ Fin.last (r + 1) := Fin.castSucc_ne_last l
      simp [E0, E, hne, hx_eq]
  have hE0_sub : ∀ d m : Fin (r + 1), E0 d.castSucc m.castSucc = V d m := by
    intro d m
    have h := congrFun (hx0 m.castSucc) d.castSucc
    simpa [E0, E, V] using h
  have hE0_det : E0.det = V.det := by
    rw [Matrix.det_succ_row E0 (Fin.last (r + 1))]
    rw [Finset.sum_eq_single (Fin.last (r + 1))]
    · have hsub : E0.submatrix (Fin.last (r + 1)).succAbove (Fin.last (r + 1)).succAbove = V := by
        ext d m
        simp [Fin.succAbove_last, hE0_sub]
      rw [hsub]
      simp [hE0_lastRow, ← two_mul, pow_mul]
    · intro m _ hm
      simp [hE0_lastRow, hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hE_eval_det : (E.det).eval 0 = V.det := by
    have h := RingHom.map_det (Polynomial.evalRingHom 0) E
    simpa [E0, hE0_det] using h
  -- Evaluate `E *ᵥ w = E.det • x_*` at `0`.
  have hEw : E.mulVec w = E.det • x (Fin.last (r + 1)) := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  let w0 : Fin (r + 1) → k := fun m ↦ (w m.castSucc).eval 0
  have hEw0 : E0.mulVec (fun m ↦ (w m).eval 0) =
      V.det • Fin.snoc (veroneseHom r 1 (C.spinePt i (Fin.last (r + 1)))) 0 := by
    have h := congrArg (fun v : Fin (r + 2) → k[X] ↦ fun d ↦ (v d).eval 0) hEw
    have hL : (fun d ↦ (E.mulVec w d).eval 0) = E0.mulVec (fun m ↦ (w m).eval 0) := by
      ext d
      change Polynomial.evalRingHom 0 (∑ m, E d m * w m) = _
      rw [map_sum]; simp [E0, Matrix.mulVec, dotProduct]
    have hR : (fun d ↦ ((E.det • x (Fin.last (r + 1))) d).eval 0) =
        V.det • Fin.snoc (veroneseHom r 1 (C.spinePt i (Fin.last (r + 1)))) 0 := by
      ext d; simp [hE_eval_det, congrFun (hx0 (Fin.last (r + 1))) d]
    rw [← hL, h, hR]
  have hw_last0 : (w (Fin.last (r + 1))).eval 0 = 0 := by
    have h := congrFun hEw0 (Fin.last (r + 1))
    simp only [Matrix.mulVec, dotProduct, hE0_lastRow, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, Fin.snoc_last,
      smul_zero] at h
    exact h
  have hVw0 : V.mulVec w0 = V.det • veroneseHom r 1 (C.spinePt i (Fin.last (r + 1))) := by
    ext d
    have h := congrFun hEw0 d.castSucc
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h
    simp only [hw_last0, mul_zero, add_zero, Pi.smul_apply, Fin.snoc_castSucc] at h
    simpa [Matrix.mulVec, dotProduct, w0, hE0_sub] using h
  -- Apply Vandermonde weight nonvanishing lemmas.
  have hVw0' :
      (Matrix.vandermonde (fun m : Fin (r + 1) ↦ C.spinePt i m.castSucc)).transpose.mulVec w0 =
        (Matrix.vandermonde (fun m : Fin (r + 1) ↦ C.spinePt i m.castSucc)).det •
          fun d : Fin (r + 1) ↦ C.spinePt i (Fin.last (r + 1)) ^ d.val := by
    ext d; simpa [hV, Matrix.det_transpose, veroneseHom_apply] using congrFun hVw0 d
  have hw0_ne := vandermonde_weight_ne_zero
    (fun m : Fin (r + 1) ↦ C.spinePt i m.castSucc)
    ((C.spinePt_injective i).comp (Fin.castSucc_injective _))
    (C.spinePt i (Fin.last (r + 1)))
    (fun m h ↦ Fin.castSucc_ne_last m (C.spinePt_injective i h))
    w0 hVw0'
  have hβ_ne := vandermonde_weight_pow_succ_sub_ne_zero
    (fun m : Fin (r + 1) ↦ C.spinePt i m.castSucc)
    ((C.spinePt_injective i).comp (Fin.castSucc_injective _))
    (C.spinePt i (Fin.last (r + 1)))
    (fun m h ↦ Fin.castSucc_ne_last m (C.spinePt_injective i h))
    w0 hVw0'
  -- Factor `w (Fin.last (r + 1)) = X * β` with `β = divX (w (Fin.last (r + 1)))`.
  let β : k[X] := (w (Fin.last (r + 1))).divX
  have hw_last_eq : w (Fin.last (r + 1)) = Polynomial.X * β := by
    have h := Polynomial.X_mul_divX_add (w (Fin.last (r + 1)))
    rw [Polynomial.coeff_zero_eq_eval_zero, hw_last0, map_zero, add_zero] at h
    exact h.symm
  have hβ0 : β.eval 0 =
      V.det * C.spinePt i (Fin.last (r + 1)) ^ (r + 1) -
        ∑ m : Fin (r + 1), w0 m * C.spinePt i m.castSucc ^ (r + 1) := by
    have hrow := congrFun hEw (Fin.last (r + 1))
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at hrow
    have hrow_L :
        ∑ m : Fin (r + 1), E (Fin.last (r + 1)) m.castSucc * w m.castSucc +
            E (Fin.last (r + 1)) (Fin.last (r + 1)) * w (Fin.last (r + 1)) =
        Polynomial.X * (∑ m : Fin (r + 1),
            Polynomial.C (C.spinePt i m.castSucc ^ (r + 1)) * w m.castSucc + β) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [E, Matrix.of_apply, Fin.lastCases_castSucc, hx_eq, Fin.snoc_last]
        ring
      · simp only [E, Matrix.of_apply, Fin.lastCases_last, y2, horaceLinePtOne_last, one_mul,
          hw_last_eq]
    have hrow_R :
        (E.det • x (Fin.last (r + 1))) (Fin.last (r + 1)) =
        Polynomial.X * (E.det * Polynomial.C (C.spinePt i (Fin.last (r + 1)) ^ (r + 1))) := by
      simp only [Pi.smul_apply, smul_eq_mul, hx_eq, Fin.snoc_last]
      ring
    have hrow' : Polynomial.X * (∑ m : Fin (r + 1),
          Polynomial.C (C.spinePt i m.castSucc ^ (r + 1)) * w m.castSucc + β) =
        Polynomial.X * (E.det * Polynomial.C (C.spinePt i (Fin.last (r + 1)) ^ (r + 1))) := by
      rw [← hrow_L, hrow, hrow_R]
    have hcancel := mul_left_cancel₀ Polynomial.X_ne_zero hrow'
    have hev := congrArg (Polynomial.eval 0) hcancel
    change Polynomial.evalRingHom 0 _ = Polynomial.evalRingHom 0 _ at hev
    rw [map_add, map_sum] at hev
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      hE_eval_det] at hev
    have : ∑ m : Fin (r + 1), C.spinePt i m.castSucc ^ (r + 1) * w0 m + β.eval 0 =
        V.det * C.spinePt i (Fin.last (r + 1)) ^ (r + 1) := by
      simpa [w0] using hev
    linear_combination this - (by
      refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _ :
        ∑ m : Fin (r + 1), C.spinePt i m.castSucc ^ (r + 1) * w0 m =
          ∑ m : Fin (r + 1), w0 m * C.spinePt i m.castSucc ^ (r + 1))
  have hβ0_ne : β.eval 0 ≠ 0 := by rwa [hβ0, hV, Matrix.det_transpose]
  -- Nonvanishing of `G.det` in `k[X]`.
  have hG_det : G.det ≠ 0 := by
    have hE_det_ne : E.det ≠ 0 := fun h0 ↦
      hV_det (by rw [← hE_eval_det, h0, Polynomial.eval_zero])
    have hw_ne : ∀ m : Fin (r + 2), w m ≠ 0 := by
      intro m
      refine Fin.lastCases ?_ ?_ m
      · rw [hw_last_eq]
        exact mul_ne_zero Polynomial.X_ne_zero (fun h0 ↦ hβ0_ne (by simp [h0]))
      · intro l hl
        exact hw0_ne l (by simp [w0, hl])
    have hL_det_ne : (lagrangeBasisMat (r + 1) aPoly).det ≠ 0 := by
      intro h0
      have hmap := RingHom.map_det (Polynomial.evalRingHom 0) (lagrangeBasisMat (r + 1) aPoly)
      change (Polynomial.evalRingHom 0) (lagrangeBasisMat (r + 1) aPoly).det =
          ((lagrangeBasisMat (r + 1) aPoly).map (Polynomial.evalRingHom 0)).det at hmap
      have haPoly0 : (fun m ↦ Polynomial.evalRingHom 0 (aPoly m)) = aK := by
        ext m; refine Fin.lastCases (by simp [aPoly, aK]) (fun l ↦ by simp [aPoly, aK]) m
      rw [lagrangeBasisMat_map, haPoly0, h0, map_zero] at hmap
      exact lagrangeBasisMat_det_ne_zero (r + 1) aK haK_inj hmap.symm
    simp only [G, lagrangeCurveMat_def, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero hE_det_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hw_ne m))
      hL_det_ne
  -- Identify the `X = 0` limit of `G` with `C.tooth i` via `eq_smul_lagrangeCurveMat`.
  let Tshift : Matrix (Fin 2) (Fin 2) k := !![1, tq; 0, 1]
  have hTdet : Tshift.det ≠ 0 := by simp [Tshift, Matrix.det_fin_two]
  have hTmul : ∀ u v : k,
      (symPowMat r Tshift).mulVec (veroneseHom r u v) = veroneseHom r (u + tq * v) v := by
    intro u v
    simpa [Tshift] using symPowMat_mulVec_veroneseHom r Tshift u v
  obtain ⟨cstar, hcstar_ne, hinf_i⟩ := C.hits_inf i
  have htooth_eq : C.tooth i * symPowMat r Tshift =
      (cstar * V.det⁻¹) • lagrangeCurveMat r V w0 τ := by
    refine eq_smul_lagrangeCurveMat r (C.tooth i * symPowMat r Tshift) V w0 τ hV_det hτ_inj
      (fun m ↦ ?_) ?_
    · obtain ⟨cm, _, hcm⟩ := C.hits_finite i m
      refine ⟨cm, ?_⟩
      rw [← Matrix.mulVec_mulVec, hTmul, show τ m + tq * 1 = C.toothParam i m by simp [τ], hcm]
      ext d; simp [V]
    · rw [← Matrix.mulVec_mulVec, hTmul, mul_zero, add_zero, hinf_i, hVw0, smul_smul]
      congr 1
      field_simp [hV_det]
  let cD : k := (cstar * V.det⁻¹)⁻¹
  have hcD_ne : cD ≠ 0 := inv_ne_zero (mul_ne_zero hcstar_ne (inv_ne_zero hV_det))
  have hlag_eq : lagrangeCurveMat r V w0 τ = cD • (C.tooth i * symPowMat r Tshift) := by
    rw [htooth_eq, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero hcstar_ne (inv_ne_zero hV_det)), one_smul]
  -- Define `z : Fin (r + 2) → k[X]` explicitly so `X • z = G *ᵥ veroneseHom (r + 1) X 1`.
  let z : Fin (r + 2) → k[X] :=
    ∑ m : Fin (r + 1),
      (w m.castSucc * ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (τ l))) •
        x m.castSucc +
    (β * ∏ l : Fin (r + 1), (Polynomial.X - Polynomial.C (τ l))) • y2
  have hXz : (Polynomial.X : k[X]) • z = G.mulVec (veroneseHom (r + 1) Polynomial.X 1) := by
    rw [show G = lagrangeCurveMat (r + 1) E w aPoly from rfl,
      lagrangeCurveMat_mulVec_veroneseHom, Fin.sum_univ_castSucc]
    have hterm1 :
        ∑ m : Fin (r + 1),
          (w m.castSucc * ∏ l ∈ Finset.univ.erase m.castSucc, (Polynomial.X - aPoly l * 1)) •
            E.col m.castSucc =
        (Polynomial.X : k[X]) • ∑ m : Fin (r + 1),
          (w m.castSucc * ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (τ l))) •
            x m.castSucc := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcol : E.col m.castSucc = x m.castSucc := by ext d; simp [E, Matrix.col_apply]
      have hprod : ∏ l ∈ Finset.univ.erase m.castSucc, (Polynomial.X - aPoly l * 1) =
          Polynomial.X * ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (τ l)) := by
        have hmem : Fin.last (r + 1) ∈ Finset.univ.erase m.castSucc :=
          Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last m).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        have haLast : Polynomial.X - aPoly (Fin.last (r + 1)) * 1 = Polynomial.X := by
          simp [aPoly]
        rw [haLast]
        congr 1
        refine (Finset.prod_bij (fun l _ ↦ l.castSucc) ?_ ?_ ?_ ?_).symm
        · intro l hl
          have hlm : l ≠ m := (Finset.mem_erase.mp hl).1
          exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last l,
            Finset.mem_erase.mpr ⟨fun h ↦ hlm (Fin.castSucc_injective _ h),
              Finset.mem_univ _⟩⟩
        · intro a _ b _ h; exact Fin.castSucc_injective _ h
        · intro b hb
          have hb1 : b ≠ Fin.last (r + 1) := (Finset.mem_erase.mp hb).1
          have hb2 : b ≠ m.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          refine ⟨b.castPred hb1, Finset.mem_erase.mpr ⟨fun h ↦ hb2 ?_, Finset.mem_univ _⟩,
            Fin.castSucc_castPred b hb1⟩
          rw [← h, Fin.castSucc_castPred]
        · intro l _; simp [aPoly]
      rw [hcol, hprod, smul_smul]
      congr 1; ring
    have hterm2 :
        (w (Fin.last (r + 1)) *
          ∏ l ∈ Finset.univ.erase (Fin.last (r + 1)), (Polynomial.X - aPoly l * 1)) •
            E.col (Fin.last (r + 1)) =
        (Polynomial.X : k[X]) •
          ((β * ∏ l : Fin (r + 1), (Polynomial.X - Polynomial.C (τ l))) • y2) := by
      have hcol : E.col (Fin.last (r + 1)) = y2 := by ext d; simp [E, Matrix.col_apply]
      have hprod : ∏ l ∈ Finset.univ.erase (Fin.last (r + 1)), (Polynomial.X - aPoly l * 1) =
          ∏ l : Fin (r + 1), (Polynomial.X - Polynomial.C (τ l)) := by
        refine (Finset.prod_bij (fun l _ ↦ l.castSucc) ?_ ?_ ?_ ?_).symm
        · intro l _; exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last l, Finset.mem_univ _⟩
        · intro a _ b _ h; exact Fin.castSucc_injective _ h
        · intro b hb
          have hb1 : b ≠ Fin.last (r + 1) := (Finset.mem_erase.mp hb).1
          exact ⟨b.castPred hb1, Finset.mem_univ _, Fin.castSucc_castPred b hb1⟩
        · intro l _; simp [aPoly]
      rw [hcol, hprod, hw_last_eq, smul_smul]
      congr 1; ring
    rw [hterm1, hterm2, ← smul_add]
  -- Evaluate `z` at `0`.
  let bL : k := β.eval 0 * ∏ l : Fin (r + 1), (-τ l)
  have hbL_ne : bL ≠ 0 := mul_ne_zero hβ0_ne
    (Finset.prod_ne_zero_iff.mpr fun l _ ↦ neg_ne_zero.mpr (hτ_ne l))
  refine ⟨G, z, cD, cD, bL, hG_det, hcD_ne, hcD_ne, hbL_ne, ?_, ?_, hXz, ?_⟩
  · -- Specialization at `ε` with `det G(ε) ≠ 0`.
    intro ε hGε
    have hGmap : G.map (Polynomial.eval ε) =
        lagrangeCurveMat (r + 1) (E.map (Polynomial.eval ε)) (fun m ↦ (w m).eval ε) aK := by
      have haε : (fun m ↦ (aPoly m).eval ε) = aK := by
        ext m; refine Fin.lastCases (by simp [aPoly, aK]) (fun l ↦ by simp [aPoly, aK]) m
      have h := lagrangeCurveMat_map (Polynomial.evalRingHom ε) (r + 1) E w aPoly
      change (G.map (Polynomial.eval ε)) =
        lagrangeCurveMat (r + 1) (E.map (Polynomial.eval ε))
          (fun m ↦ (w m).eval ε) (fun m ↦ (aPoly m).eval ε) at h
      rw [h, haε]
    have hwε_ne : ∀ m : Fin (r + 2), (w m).eval ε ≠ 0 := by
      rw [hGmap, lagrangeCurveMat_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hGε
      intro m hm
      apply hGε
      rw [Finset.prod_eq_zero (Finset.mem_univ m) hm, mul_zero, zero_mul]
    have hEε_det : (E.map (Polynomial.eval ε)).det ≠ 0 := by
      rw [hGmap, lagrangeCurveMat_def, Matrix.det_mul, Matrix.det_mul] at hGε
      exact left_ne_zero_of_mul (left_ne_zero_of_mul hGε)
    have hxε : ∀ j : Fin (r + 2),
        (fun d ↦ (x j d).eval ε) =
          ((horaceSpineOne k r).map (Polynomial.eval ε)).mulVec
            (veroneseHom (r + 1) 1 (C.spinePt i j)) := by
      intro j; ext d
      change Polynomial.evalRingHom ε
          (∑ m, g₀ d m * veroneseHom (r + 1) 1 (Polynomial.C (C.spinePt i j)) m) = _
      rw [map_sum]
      simp [g₀, Matrix.mulVec, dotProduct, veroneseHom_apply]
    refine ⟨fun m ↦ ?_, ?_, ?_⟩
    · refine ⟨(w m.castSucc).eval ε *
          ∏ l ∈ Finset.univ.erase m.castSucc, (aK m.castSucc - aK l),
        mul_ne_zero (hwε_ne m.castSucc) (Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (haK_inj h).symm), ?_⟩
      rw [hGmap, show C.toothParam i m - tq = aK m.castSucc by simp [aK, τ],
        lagrangeCurveMat_at_param]
      congr 1
      rw [← hxε m.castSucc]
      ext d; simp [E, Matrix.col_apply]
    · refine ⟨(w (Fin.last (r + 1))).eval ε *
          ∏ l ∈ Finset.univ.erase (Fin.last (r + 1)), (aK (Fin.last (r + 1)) - aK l),
        mul_ne_zero (hwε_ne (Fin.last (r + 1))) (Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (haK_inj h).symm), ?_⟩
      rw [hGmap, show (0 : k) = aK (Fin.last (r + 1)) by simp [aK], lagrangeCurveMat_at_param]
      congr 1
      ext d; simp [E, Matrix.col_apply, y2]
    · refine ⟨(E.map (Polynomial.eval ε)).det, hEε_det, ?_⟩
      rw [hGmap, lagrangeCurveMat_at_inf, ← hxε (Fin.last (r + 1))]
      have h := congrArg (fun v : Fin (r + 2) → k[X] ↦ fun d ↦ (v d).eval ε) hEw
      have hL : (fun d ↦ (E.mulVec w d).eval ε) =
          (E.map (Polynomial.eval ε)).mulVec (fun m ↦ (w m).eval ε) := by
        ext d
        change Polynomial.evalRingHom ε (∑ m, E d m * w m) = _
        rw [map_sum]; simp [Matrix.mulVec, dotProduct]
      have hR : (fun d ↦ ((E.det • x (Fin.last (r + 1))) d).eval ε) =
          (E.map (Polynomial.eval ε)).det • (fun d ↦ (x (Fin.last (r + 1)) d).eval ε) := by
        have hdet : E.det.eval ε = (E.map (Polynomial.eval ε)).det :=
          RingHom.map_det (Polynomial.evalRingHom ε) E
        ext d
        simp [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, hdet]
      rw [← hL, h, hR]
  · -- Limit of `G` at `X = 0` for fixed `(u, v)`.
    intro u v
    have hG0 : G.map (Polynomial.eval 0) =
        lagrangeCurveMat (r + 1) E0 (fun m ↦ (w m).eval 0) aK := by
      have ha0 : (fun m ↦ (aPoly m).eval 0) = aK := by
        ext m; refine Fin.lastCases (by simp [aPoly, aK]) (fun l ↦ by simp [aPoly, aK]) m
      have h := lagrangeCurveMat_map (Polynomial.evalRingHom 0) (r + 1) E w aPoly
      change (G.map (Polynomial.eval 0)) =
        lagrangeCurveMat (r + 1) E0 (fun m ↦ (w m).eval 0) (fun m ↦ (aPoly m).eval 0) at h
      rw [h, ha0]
    rw [hG0, lagrangeCurveMat_mulVec_veroneseHom, Fin.sum_univ_castSucc, hw_last0, zero_mul,
      zero_smul, add_zero]
    have hsum : ∑ m : Fin (r + 1),
          (w0 m * ∏ l ∈ Finset.univ.erase m.castSucc, (u - aK l * v)) • E0.col m.castSucc =
        u • Fin.snoc ((lagrangeCurveMat r V w0 τ).mulVec (veroneseHom r u v)) 0 := by
      rw [lagrangeCurveMat_mulVec_veroneseHom]
      ext d
      refine Fin.lastCases ?_ ?_ d
      · simp [hE0_lastRow, Fin.castSucc_ne_last, Matrix.col_apply]
      · intro j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hcol : E0.col m.castSucc j.castSucc = V.col m j := by
          simpa [Matrix.col_apply] using hE0_sub j m
        have hprod : ∏ l ∈ Finset.univ.erase m.castSucc, (u - aK l * v) =
            u * ∏ l ∈ Finset.univ.erase m, (u - τ l * v) := by
          have hmem : Fin.last (r + 1) ∈ Finset.univ.erase m.castSucc :=
            Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last m).symm, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ hmem]
          simp only [aK, Fin.snoc_last, zero_mul, sub_zero]
          congr 1
          refine (Finset.prod_bij (fun l _ ↦ l.castSucc) ?_ ?_ ?_ ?_).symm
          · intro l hl
            have hlm : l ≠ m := (Finset.mem_erase.mp hl).1
            exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last l,
              Finset.mem_erase.mpr ⟨fun h ↦ hlm (Fin.castSucc_injective _ h),
                Finset.mem_univ _⟩⟩
          · intro a _ b _ h; exact Fin.castSucc_injective _ h
          · intro b hb
            have hb1 : b ≠ Fin.last (r + 1) := (Finset.mem_erase.mp hb).1
            have hb2 : b ≠ m.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
            refine ⟨b.castPred hb1,
              Finset.mem_erase.mpr ⟨fun h ↦ hb2 ?_, Finset.mem_univ _⟩,
              Fin.castSucc_castPred b hb1⟩
            rw [← h, Fin.castSucc_castPred]
          · intro l _; simp
        rw [hcol, hprod]; ring
    change ∑ m : Fin (r + 1),
        (w0 m * ∏ l ∈ Finset.univ.erase m.castSucc, (u - aK l * v)) • E0.col m.castSucc = _
    rw [hsum, hlag_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hTmul]
    ext d
    refine Fin.lastCases (by simp) (fun j ↦ by simp; ring) d
  · -- Limit of `z` at `X = 0`.
    ext d
    have hz_eval : (z d).eval 0 =
        (∑ m : Fin (r + 1), (w0 m * ∏ l ∈ Finset.univ.erase m, (0 - τ l * 1)) *
            (x m.castSucc d).eval 0) +
          bL * (y2 d).eval 0 := by
      change Polynomial.evalRingHom 0 (z d) = _
      simp only [z, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum,
        map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
        Polynomial.eval_C, bL, w0]
      simp
    rw [hz_eval]
    have hfirst : ∑ m : Fin (r + 1),
          (w0 m * ∏ l ∈ Finset.univ.erase m, (0 - τ l * 1)) * (x m.castSucc d).eval 0 =
        (cD • Fin.snoc ((C.tooth i).mulVec (veroneseHom r tq 1)) 0) d := by
      have hlag0 := lagrangeCurveMat_mulVec_veroneseHom r V w0 τ 0 1
      rw [hlag_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hTmul, zero_add, mul_one] at hlag0
      refine Fin.lastCases ?_ ?_ d
      · simp only [Pi.smul_apply, Fin.snoc_last, smul_zero]
        exact Finset.sum_eq_zero fun m _ ↦ by
          have hx := congrFun (hx0 m.castSucc) (Fin.last (r + 1))
          simp only [Fin.snoc_last] at hx
          rw [hx, mul_zero]
      · intro j
        have h := congrFun hlag0 j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc] at h ⊢
        rw [h]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hx := congrFun (hx0 m.castSucc) j.castSucc
        simp only [Fin.snoc_castSucc] at hx
        simp [V, Matrix.col_apply, hx]
    rw [hfirst, congrFun hy20 d]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Decomposition of `evalQuadric Q v` on `Fin (r + 2) → k` when `Q` vanishes on the hyperplane
`H = {X_{r+1} = 0}` and at the basis point `e_{r+1}`. -/
theorem evalQuadric_of_vanish_H {k : Type*} [Field k] {r : ℕ}
    (Q : Quadric k (r + 1))
    (hH : ∀ a b : Fin (r + 1), Q s(a.castSucc, b.castSucc) = 0)
    (hlast : Q s(Fin.last (r + 1), Fin.last (r + 1)) = 0)
    (v : Fin (r + 2) → k) :
    evalQuadric Q v =
      v (Fin.last (r + 1)) *
        ∑ a : Fin (r + 1), Q s(a.castSucc, Fin.last (r + 1)) * v a.castSucc := by
  classical
  simp only [evalQuadric_def]
  let f : Fin (r + 1) → Sym2 (Fin (r + 2)) := fun a ↦ s(a.castSucc, Fin.last (r + 1))
  have hf_inj : Function.Injective f := by
    intro a b hab
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Fin.castSucc_injective _ h1
    · exact absurd h1 (Fin.castSucc_ne_last a)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [f, quadricEvalVec_mk]; ring
  · intro p _ hp
    induction p using Sym2.ind with
    | _ x y =>
      revert hp
      refine Fin.lastCases ?_ ?_ x
      · refine Fin.lastCases ?_ ?_ y
        · intro _; simp [hlast]
        · intro a hp
          exfalso
          exact hp (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [f, Sym2.eq_swap]⟩)
      · intro a
        refine Fin.lastCases ?_ ?_ y
        · intro hp
          exfalso
          exact hp (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        · intro b _; simp [hH]

end OneHyperplaneHorace

end AlgebraicGeometry
