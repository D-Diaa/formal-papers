module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.VeroneseQuadric

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Two-Hyperplane Horace Degeneration Primitives (`r → r + 2`)

Constructs the polynomial degeneration primitives for the two-hyperplane Horace step (`r → r + 2`):
the coordinate embedding `embedΛ` of `ℙʳ` into `ℙʳ⁺²`, the degenerating spine matrix
`horaceSpineTwo`, the two rescaled line-branch point families `horaceLinePtTwo1` and
`horaceLinePtTwo2`, and the codimension-2 quadric restriction identity `evalQuadric_of_vanish_Λ`.

## Main declarations

* `AlgebraicGeometry.embedΛ`, `AlgebraicGeometry.embedΛ_castSucc_castSucc`,
  `AlgebraicGeometry.embedΛ_last_castSucc`, `AlgebraicGeometry.embedΛ_last`: embedding of
  `Fin (r + 1) → R` with two extra coordinates into `Fin (r + 3) → R`.
* `AlgebraicGeometry.horaceSpineTwo`, `AlgebraicGeometry.horaceSpineTwo_det_ne_zero`,
  `AlgebraicGeometry.horaceSpineTwo_mulVec_veroneseHom`: two-hyperplane degenerating spine matrix
  in `Mat_{(r+3)×(r+3)}(k[X])`, its determinant nonvanishing, and its action on
  `veroneseHom (r + 2)`.
* `AlgebraicGeometry.horaceLinePtTwo1`, `AlgebraicGeometry.horaceLinePtTwo1_idx1`,
  `AlgebraicGeometry.horaceLinePtTwo1_idx2`, `AlgebraicGeometry.horaceLinePtTwo1_mul_X`,
  `AlgebraicGeometry.horaceLinePtTwo1_eval_zero`: rescaled polynomial point on the `L₁` branch.
* `AlgebraicGeometry.horaceLinePtTwo2`, `AlgebraicGeometry.horaceLinePtTwo2_idx1`,
  `AlgebraicGeometry.horaceLinePtTwo2_idx2`, `AlgebraicGeometry.horaceLinePtTwo2_mul_X`,
  `AlgebraicGeometry.horaceLinePtTwo2_eval_zero`: rescaled polynomial point on the `L₂` branch.
* `AlgebraicGeometry.evalQuadric_of_vanish_Λ`: decomposition of `evalQuadric Q v` when `Q`
  vanishes on `Λ = {X_{r+1} = X_{r+2} = 0}`, at `e_{r+1}`, and at `e_{r+2}`.
-/

@[expose] public section

namespace AlgebraicGeometry

open Polynomial

section TwoHyperplanePrimitives

/-- Embed a vector `v : Fin (r + 1) → R` together with two extra coordinates `(a, b)` into
`Fin (r + 3) → R`. -/
def embedΛ {R : Type*} {r : ℕ} (v : Fin (r + 1) → R) (a b : R) : Fin (r + 3) → R :=
  Fin.snoc (Fin.snoc v a) b

/-- Evaluating `embedΛ v a b` at an embedded index `j.castSucc.castSucc` recovers `v j`. -/
@[simp]
theorem embedΛ_castSucc_castSucc {R : Type*} {r : ℕ} (v : Fin (r + 1) → R) (a b : R)
    (j : Fin (r + 1)) :
    embedΛ v a b j.castSucc.castSucc = v j := by
  simp [embedΛ]

/-- Evaluating `embedΛ v a b` at the penultimate index `(Fin.last (r + 1)).castSucc` yields
`a`. -/
@[simp]
theorem embedΛ_last_castSucc {R : Type*} {r : ℕ} (v : Fin (r + 1) → R) (a b : R) :
    embedΛ v a b (Fin.last (r + 1)).castSucc = a := by
  simp [embedΛ]

/-- Evaluating `embedΛ v a b` at the last index `Fin.last (r + 2)` yields `b`. -/
@[simp]
theorem embedΛ_last {R : Type*} {r : ℕ} (v : Fin (r + 1) → R) (a b : R) :
    embedΛ v a b (Fin.last (r + 2)) = b := by
  simp [embedΛ]

/-- Polynomial spine degeneration matrix `g₀(X) ∈ M_{r+3}(k[X])` for two-hyperplane Horace
(`r → r + 2`): as `X → 0`, the degree-`(r + 2)` RNC degenerates to a degree-`r` RNC in
`Λ = {X_{r+1} = X_{r+2} = 0}` union the two lines
`L₁ = ⟨e_r, e_{r+1}⟩` and `L₂ = ⟨e_0, e_{r+2}⟩`. -/
noncomputable def horaceSpineTwo (k : Type*) [Field k] (r : ℕ) :
    Matrix (Fin (r + 3)) (Fin (r + 3)) k[X] :=
  Matrix.of fun i j ↦
    if i.val = r + 1 then
      if j.val = r + 2 then Polynomial.X else 0
    else if i.val = r + 2 then
      if j.val = 0 then Polynomial.X else 0
    else if j.val = i.val then -Polynomial.X
    else if j.val = i.val + 1 then 1 + Polynomial.X ^ 2
    else if j.val = i.val + 2 then -Polynomial.X
    else 0

/-- The two-hyperplane spine degeneration matrix `horaceSpineTwo k r` has nonzero determinant in
`k[X]`. -/
theorem horaceSpineTwo_det_ne_zero (k : Type*) [Field k] (r : ℕ) :
    (horaceSpineTwo k r).det ≠ 0 := by
  let d : Fin (r + 3) → k[X] := fun i ↦ if i.val ≤ r then 1 else Polynomial.X
  let h0 : Matrix (Fin (r + 3)) (Fin (r + 3)) k[X] :=
    Matrix.of fun i j ↦
      if i.val = r + 1 then
        if j.val = r + 2 then 1 else 0
      else if i.val = r + 2 then
        if j.val = 0 then 1 else 0
      else if j.val = i.val then -Polynomial.X
      else if j.val = i.val + 1 then 1 + Polynomial.X ^ 2
      else if j.val = i.val + 2 then -Polynomial.X
      else 0
  have hfac : horaceSpineTwo k r = Matrix.diagonal d * h0 := by
    ext i j
    simp only [horaceSpineTwo, h0, d, Matrix.diagonal_mul, Matrix.of_apply]
    have hi := i.isLt
    by_cases h1 : i.val = r + 1
    · simp only [h1, ↓reduceIte, show ¬ r + 1 ≤ r by omega]
      split_ifs <;> simp
    · by_cases h2 : i.val = r + 2
      · simp only [h2, ↓reduceIte, show ¬ r + 2 = r + 1 by omega, show ¬ r + 2 ≤ r by omega]
        split_ifs <;> simp
      · simp only [h1, h2, ↓reduceIte, show i.val ≤ r by omega, one_mul]
  have hh0_zero_det : (h0.map (Polynomial.eval 0)).det ≠ 0 := by
    by_contra hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    apply hv_ne
    ext j
    by_cases hj0 : j.val = 0
    · have h := congrFun hv0 (Fin.last (r + 2))
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin (r + 3))] at h
      · have hj_eq : j = 0 := Fin.ext hj0
        simpa [hj_eq, h0] using h
      · intro m _ hm
        simp [h0, hm]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · by_cases hjtop : j.val = r + 2
      · have h := congrFun hv0 (Fin.last (r + 1)).castSucc
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last (r + 2))] at h
        · have hj_eq : j = Fin.last (r + 2) := Fin.ext hjtop
          simpa [hj_eq, h0] using h
        · intro m _ hm
          have hmt : m.val ≠ r + 2 := fun he ↦ hm (Fin.ext he)
          simp [h0, hmt]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      · have hlt : j.val - 1 < r + 3 := by have := j.isLt; omega
        let idx : Fin (r + 3) := ⟨j.val - 1, hlt⟩
        have h := congrFun hv0 idx
        have hidx1 : idx.val ≠ r + 1 := by dsimp [idx]; have := j.isLt; omega
        have hidx2 : idx.val ≠ r + 2 := by dsimp [idx]; have := j.isLt; omega
        have hidx_succ : idx.val + 1 = j.val := by dsimp [idx]; omega
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] at h
        · have hne1 : j.val ≠ idx.val := by omega
          simpa [h0, hidx1, hidx2, hne1, hidx_succ] using h
        · intro m _ hm
          have hne : m.val ≠ idx.val + 1 := by
            intro he; exact hm (Fin.ext (by omega))
          simp only [Matrix.map_apply, h0, Matrix.of_apply, hidx1, hidx2, ↓reduceIte, hne]
          split_ifs <;> simp
        · intro hx; exact absurd (Finset.mem_univ _) hx
  have hh0_det : h0.det ≠ 0 := by
    intro h0z
    have hmap := RingHom.map_det (Polynomial.evalRingHom 0) h0
    rw [h0z, map_zero] at hmap
    exact hh0_zero_det hmap.symm
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) hh0_det
  dsimp only [d]
  split_ifs
  · exact one_ne_zero
  · exact Polynomial.X_ne_zero

/-- Action of `horaceSpineTwo k r` on a homogeneous Veronese vector `veroneseHom (r + 2) u v`
over `k[X]`, expressed in `embedΛ` coordinates. -/
theorem horaceSpineTwo_mulVec_veroneseHom {k : Type*} [Field k] (r : ℕ) (u v : k[X]) :
    (horaceSpineTwo k r).mulVec (veroneseHom (r + 2) u v) =
      embedΛ
        (fun j : Fin (r + 1) ↦
          u ^ (r - j.val) * v ^ j.val * (u - Polynomial.X * v) * (v - Polynomial.X * u))
        (Polynomial.X * v ^ (r + 2))
        (Polynomial.X * u ^ (r + 2)) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [embedΛ_last, Matrix.mulVec, dotProduct, horaceSpineTwo, Matrix.of_apply]
    rw [Finset.sum_eq_single (0 : Fin (r + 3))]
    · simp [veroneseHom_apply]
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i'
    refine Fin.lastCases ?_ ?_ i'
    · simp only [embedΛ_last_castSucc, Matrix.mulVec, dotProduct, horaceSpineTwo, Matrix.of_apply]
      rw [Finset.sum_eq_single (Fin.last (r + 2))]
      · simp [veroneseHom_apply]
      · intro j _ hj
        have hne : j.val ≠ r + 2 := fun h ↦ hj (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j
      simp only [embedΛ_castSucc_castSucc, Matrix.mulVec, dotProduct, horaceSpineTwo,
        Matrix.of_apply]
      have hj1 : j.val ≠ r + 1 := by omega
      have hj2 : j.val ≠ r + 2 := by omega
      let c0 : Fin (r + 3) := ⟨j.val, by omega⟩
      let c1 : Fin (r + 3) := ⟨j.val + 1, by omega⟩
      let c2 : Fin (r + 3) := ⟨j.val + 2, by omega⟩
      have hsub : ({c0, c1, c2} : Finset (Fin (r + 3))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · have h01 : c0 ∉ ({c1, c2} : Finset (Fin (r + 3))) := by
          simp [c0, c1, c2, Fin.ext_iff]
        have h12 : c1 ∉ ({c2} : Finset (Fin (r + 3))) := by
          simp [c1, c2, Fin.ext_iff]
        rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
        have he0 : r + 2 - j.val = (r - j.val) + 2 := by omega
        have he1 : r + 2 - (j.val + 1) = (r - j.val) + 1 := by omega
        have he2 : r + 2 - (j.val + 2) = r - j.val := by omega
        have h21 : j.val + 2 ≠ j.val + 1 := by omega
        simp only [c0, c1, c2, Fin.val_castSucc, hj1, hj2, ↓reduceIte, Nat.add_eq_left,
          one_ne_zero, OfNat.ofNat_ne_zero, h21, veroneseHom_apply, he0, he1, he2,
          pow_add, pow_one, pow_two]
        ring
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have hm0 : m.val ≠ j.val := fun h ↦ hm.1 (Fin.ext h)
        have hm1 : m.val ≠ j.val + 1 := fun h ↦ hm.2.1 (Fin.ext h)
        have hm2 : m.val ≠ j.val + 2 := fun h ↦ hm.2.2 (Fin.ext h)
        simp [hj1, hj2, hm0, hm1, hm2]

/-- Rescaled point `y₁(c)(X)` on the `L₁` branch satisfying
`X • y₁(c) = horaceSpineTwo *ᵥ veroneseHom (r + 2) (C c * X) 1` and
`y₁(c)(0) = embedΛ ((c - 1) • e_r) 1 0`. -/
noncomputable def horaceLinePtTwo1 (k : Type*) [Field k] (r : ℕ) (c : k) :
    Fin (r + 3) → k[X] :=
  embedΛ
    (fun j : Fin (r + 1) ↦
      Polynomial.C (c ^ (r - j.val) * (c - 1)) * Polynomial.X ^ (r - j.val) *
        (1 - Polynomial.C c * Polynomial.X ^ 2))
    1
    ((Polynomial.C c * Polynomial.X) ^ (r + 2))

/-- The `(r + 1)`-st coordinate of the `L₁`-branch point `horaceLinePtTwo1 k r c` is `1`. -/
@[simp]
theorem horaceLinePtTwo1_idx1 (k : Type*) [Field k] (r : ℕ) (c : k) :
    horaceLinePtTwo1 k r c (Fin.last (r + 1)).castSucc = 1 :=
  embedΛ_last_castSucc _ _ _

/-- The `(r + 2)`-nd coordinate of the `L₁`-branch point `horaceLinePtTwo1 k r c` is
`(C c * X) ^ (r + 2)`. -/
@[simp]
theorem horaceLinePtTwo1_idx2 (k : Type*) [Field k] (r : ℕ) (c : k) :
    horaceLinePtTwo1 k r c (Fin.last (r + 2)) = (Polynomial.C c * Polynomial.X) ^ (r + 2) :=
  embedΛ_last _ _ _

/-- Scaling `horaceLinePtTwo1 k r c` by `X` yields the image of
`veroneseHom (r + 2) (C c * X) 1` under `horaceSpineTwo k r`. -/
theorem horaceLinePtTwo1_mul_X {k : Type*} [Field k] (r : ℕ) (c : k) :
    (Polynomial.X : k[X]) • horaceLinePtTwo1 k r c =
      (horaceSpineTwo k r).mulVec (veroneseHom (r + 2) (Polynomial.C c * Polynomial.X) 1) := by
  rw [horaceSpineTwo_mulVec_veroneseHom]
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [horaceLinePtTwo1]
  · intro i'
    refine Fin.lastCases ?_ ?_ i'
    · simp [horaceLinePtTwo1]
    · intro j
      simp only [Pi.smul_apply, smul_eq_mul, horaceLinePtTwo1, embedΛ_castSucc_castSucc, one_pow,
        mul_one, mul_pow, map_mul, map_pow, map_sub, map_one]
      ring

/-- Evaluating `horaceLinePtTwo1 k r c` at `X = 0` gives the limit point
`embedΛ (Pi.single (Fin.last r) (c - 1)) 1 0` on `L₁`. -/
theorem horaceLinePtTwo1_eval_zero {k : Type*} [Field k] (r : ℕ) (c : k) :
    (fun i ↦ (horaceLinePtTwo1 k r c i).eval 0) =
      embedΛ (Pi.single (Fin.last r) (c - 1)) 1 0 := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [horaceLinePtTwo1, zero_pow (Nat.succ_ne_zero _)]
  · intro i'
    refine Fin.lastCases ?_ ?_ i'
    · simp [horaceLinePtTwo1]
    · intro j
      simp only [horaceLinePtTwo1, embedΛ_castSucc_castSucc, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_one]
      by_cases hj : j = Fin.last r
      · subst hj; simp
      · have hne : r - j.val ≠ 0 := by
          have := j.isLt
          have hval : j.val ≠ r := fun h ↦ hj (Fin.ext h)
          omega
        simp [zero_pow hne, Pi.single_eq_of_ne hj]

/-- Rescaled point `y₂(d)(X)` on the `L₂` branch satisfying
`X • y₂(d) = horaceSpineTwo *ᵥ veroneseHom (r + 2) 1 (C d * X)` and
`y₂(d)(0) = embedΛ ((d - 1) • e_0) 0 1`. -/
noncomputable def horaceLinePtTwo2 (k : Type*) [Field k] (r : ℕ) (d : k) :
    Fin (r + 3) → k[X] :=
  embedΛ
    (fun j : Fin (r + 1) ↦
      Polynomial.C (d ^ j.val * (d - 1)) * Polynomial.X ^ j.val *
        (1 - Polynomial.C d * Polynomial.X ^ 2))
    ((Polynomial.C d * Polynomial.X) ^ (r + 2))
    1

/-- The `(r + 1)`-st coordinate of the `L₂`-branch point `horaceLinePtTwo2 k r d` is
`(C d * X) ^ (r + 2)`. -/
@[simp]
theorem horaceLinePtTwo2_idx1 (k : Type*) [Field k] (r : ℕ) (d : k) :
    horaceLinePtTwo2 k r d (Fin.last (r + 1)).castSucc =
      (Polynomial.C d * Polynomial.X) ^ (r + 2) :=
  embedΛ_last_castSucc _ _ _

/-- The `(r + 2)`-nd coordinate of the `L₂`-branch point `horaceLinePtTwo2 k r d` is `1`. -/
@[simp]
theorem horaceLinePtTwo2_idx2 (k : Type*) [Field k] (r : ℕ) (d : k) :
    horaceLinePtTwo2 k r d (Fin.last (r + 2)) = 1 :=
  embedΛ_last _ _ _

/-- Scaling `horaceLinePtTwo2 k r d` by `X` yields the image of
`veroneseHom (r + 2) 1 (C d * X)` under `horaceSpineTwo k r`. -/
theorem horaceLinePtTwo2_mul_X {k : Type*} [Field k] (r : ℕ) (d : k) :
    (Polynomial.X : k[X]) • horaceLinePtTwo2 k r d =
      (horaceSpineTwo k r).mulVec (veroneseHom (r + 2) 1 (Polynomial.C d * Polynomial.X)) := by
  rw [horaceSpineTwo_mulVec_veroneseHom]
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [horaceLinePtTwo2]
  · intro i'
    refine Fin.lastCases ?_ ?_ i'
    · simp [horaceLinePtTwo2]
    · intro j
      simp only [Pi.smul_apply, smul_eq_mul, horaceLinePtTwo2, embedΛ_castSucc_castSucc, one_pow,
        one_mul, mul_one, mul_pow, map_mul, map_pow, map_sub, map_one]
      ring

/-- Evaluating `horaceLinePtTwo2 k r d` at `X = 0` gives the limit point
`embedΛ (Pi.single 0 (d - 1)) 0 1` on `L₂`. -/
theorem horaceLinePtTwo2_eval_zero {k : Type*} [Field k] (r : ℕ) (d : k) :
    (fun i ↦ (horaceLinePtTwo2 k r d i).eval 0) =
      embedΛ (Pi.single (0 : Fin (r + 1)) (d - 1)) 0 1 := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [horaceLinePtTwo2]
  · intro i'
    refine Fin.lastCases ?_ ?_ i'
    · simp [horaceLinePtTwo2, zero_pow (Nat.succ_ne_zero _)]
    · intro j
      simp only [horaceLinePtTwo2, embedΛ_castSucc_castSucc, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_one]
      by_cases hj : j = 0
      · subst hj; simp
      · have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [zero_pow hne, Pi.single_eq_of_ne hj]

/-- Decomposition of `evalQuadric Q v` on `Fin (r + 3) → k` when `Q` vanishes on
`Λ = {X_{r+1} = X_{r+2} = 0}`, at `e_{r+1}`, and at `e_{r+2}`. -/
theorem evalQuadric_of_vanish_Λ {k : Type*} [Field k] {r : ℕ}
    (Q : Quadric k (r + 2))
    (hΛ : ∀ a b : Fin (r + 1), Q s(a.castSucc.castSucc, b.castSucc.castSucc) = 0)
    (h11 : Q s((Fin.last (r + 1)).castSucc, (Fin.last (r + 1)).castSucc) = 0)
    (h22 : Q s(Fin.last (r + 2), Fin.last (r + 2)) = 0)
    (v : Fin (r + 3) → k) :
    evalQuadric Q v =
      v (Fin.last (r + 1)).castSucc *
        (∑ a : Fin (r + 1), Q s(a.castSucc.castSucc, (Fin.last (r + 1)).castSucc) *
          v a.castSucc.castSucc) +
      v (Fin.last (r + 2)) *
        (∑ a : Fin (r + 1), Q s(a.castSucc.castSucc, Fin.last (r + 2)) *
          v a.castSucc.castSucc) +
      Q s((Fin.last (r + 1)).castSucc, Fin.last (r + 2)) *
        v (Fin.last (r + 1)).castSucc * v (Fin.last (r + 2)) := by
  classical
  let idx1 : Fin (r + 3) := (Fin.last (r + 1)).castSucc
  let idx2 : Fin (r + 3) := Fin.last (r + 2)
  have h12_ne : idx1 ≠ idx2 := Fin.castSucc_ne_last _
  let f1 : Fin (r + 1) → Sym2 (Fin (r + 3)) := fun a ↦ s(a.castSucc.castSucc, idx1)
  let f2 : Fin (r + 1) → Sym2 (Fin (r + 3)) := fun a ↦ s(a.castSucc.castSucc, idx2)
  have hf1_inj : Function.Injective f1 := by
    intro a b hab
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Fin.castSucc_injective _ (Fin.castSucc_injective _ h1)
    · exact absurd h1 (by simp [idx1, Fin.ext_iff]; omega)
  have hf2_inj : Function.Injective f2 := by
    intro a b hab
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Fin.castSucc_injective _ (Fin.castSucc_injective _ h1)
    · exact absurd h1 (Fin.castSucc_ne_last _)
  let S1 : Finset (Sym2 (Fin (r + 3))) := Finset.univ.image f1
  let S2 : Finset (Sym2 (Fin (r + 3))) := Finset.univ.image f2
  let S : Finset (Sym2 (Fin (r + 3))) := insert s(idx1, idx2) (S1 ∪ S2)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨b, _, h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h12_ne.symm h2
    · exact Fin.castSucc_ne_last b (Fin.castSucc_injective _ h1)
  have hnot : s(idx1, idx2) ∉ S1 ∪ S2 := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨a, _, h⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact h12_ne h'
      · exact Fin.castSucc_ne_last _ h'
    · rcases Finset.mem_image.mp h2 with ⟨a, _, h⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact Fin.castSucc_ne_last a (Fin.castSucc_injective _ h')
      · exact h12_ne.symm h'
  simp only [evalQuadric_def]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_insert hnot, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ hf1_inj h),
      Finset.sum_image (fun a _ b _ h ↦ hf2_inj h),
      Finset.mul_sum, Finset.mul_sum]
    have hsum1 : ∑ a : Fin (r + 1), Q (f1 a) * quadricEvalVec v (f1 a) =
        ∑ a : Fin (r + 1), v idx1 * (Q s(a.castSucc.castSucc, idx1) * v a.castSucc.castSucc) :=
      Finset.sum_congr rfl fun a _ ↦ by simp [f1, quadricEvalVec_mk]; ring
    have hsum2 : ∑ a : Fin (r + 1), Q (f2 a) * quadricEvalVec v (f2 a) =
        ∑ a : Fin (r + 1), v idx2 * (Q s(a.castSucc.castSucc, idx2) * v a.castSucc.castSucc) :=
      Finset.sum_congr rfl fun a _ ↦ by simp [f2, quadricEvalVec_mk]; ring
    rw [hsum1, hsum2, quadricEvalVec_mk]
    ring
  · intro p _ hp
    induction p using Sym2.ind with
    | _ x y =>
      revert hp
      refine Fin.lastCases ?_ ?_ x
      · refine Fin.lastCases ?_ ?_ y
        · intro _; simp [h22]
        · intro y'
          refine Fin.lastCases ?_ ?_ y'
          · intro hp; exfalso
            exact hp (Finset.mem_insert.mpr (Or.inl (by simp [idx1, idx2, Sym2.eq_swap])))
          · intro b hp; exfalso
            exact hp (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by simp [f2, idx2, Sym2.eq_swap]⟩)))
      · intro x'
        refine Fin.lastCases ?_ ?_ x'
        · refine Fin.lastCases ?_ ?_ y
          · intro hp; exfalso
            exact hp (Finset.mem_insert.mpr (Or.inl rfl))
          · intro y'
            refine Fin.lastCases ?_ ?_ y'
            · intro _; simp [h11]
            · intro b hp; exfalso
              exact hp (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by
                  simp [f1, idx1, Sym2.eq_swap]⟩)))
        · intro a
          refine Fin.lastCases ?_ ?_ y
          · intro hp; exfalso
            exact hp (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)))
          · intro y'
            refine Fin.lastCases ?_ ?_ y'
            · intro hp; exfalso
              exact hp (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)))
            · intro b _; simp [hΛ]

end TwoHyperplanePrimitives

end AlgebraicGeometry
