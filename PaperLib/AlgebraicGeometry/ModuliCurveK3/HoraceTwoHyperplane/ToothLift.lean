module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.PreComb
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceTwoHyperplane.Primitives

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination

/-!
# Two-Hyperplane Horace Polynomial Tooth Lift (`r → r + 2`)

Constructs the lifted polynomial tooth matrix `G_i(X)` together with its two rescaled line-sample
vectors `z₁(X)` and `z₂(X)` for the two-hyperplane Horace inductive step (`r → r + 2`).

## Main declarations

* `AlgebraicGeometry.horaceLiftToothTwo`: given a rational comb `C : PreComb k r s` with nonzero
  spine parameters and two distinct tooth parameters `t₁ ≠ t₂` disjoint from the existing tooth
  parameters, constructs a nonsingular polynomial curve matrix `G ∈ Mat_{(r+3)×(r+3)}(k[X])`
  and rescaled line-sample vectors `z₁, z₂ : Fin (r + 3) → k[X]` specializing at `ε ≠ 0` to a
  tooth meeting the deformed spine `horaceSpineTwo` and the two line branches `horaceLinePtTwo1`,
  `horaceLinePtTwo2`, and at `ε = 0` to `C.tooth i` inside `Λ` together with the two limit
  line points.
-/

@[expose] public section

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (PreComb eval_mulVec_poly eval_veroneseHom_poly
  vandermonde_weight_ne_zero vandermonde_weight_pow_succ_sub_ne_zero
  vandermonde_weight_inv_sub_ne_zero)

open Polynomial

section TwoHyperplaneToothLift

/-- Helper product-splitting identity on `Fin (r + 3)` for `m.castSucc.castSucc`. -/
private theorem prod_erase_castSucc_castSucc {R : Type*} [CommRing R] {r : ℕ}
    (f : Fin (r + 3) → R) (m : Fin (r + 1)) :
    ∏ l ∈ Finset.univ.erase m.castSucc.castSucc, f l =
      f (Fin.last (r + 2)) * f (Fin.last (r + 1)).castSucc *
        ∏ l ∈ Finset.univ.erase m, f l.castSucc.castSucc := by
  have hmem2 : Fin.last (r + 2) ∈ Finset.univ.erase m.castSucc.castSucc :=
    Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last _).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hmem2]
  have hmem1 : (Fin.last (r + 1)).castSucc ∈
      (Finset.univ.erase m.castSucc.castSucc).erase (Fin.last (r + 2)) :=
    Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last _,
      Finset.mem_erase.mpr ⟨fun h ↦ Fin.castSucc_ne_last m (Fin.castSucc_injective _ h).symm,
        Finset.mem_univ _⟩⟩
  rw [← Finset.mul_prod_erase _ _ hmem1, mul_assoc]
  congr 2
  refine (Finset.prod_bij (fun l _ ↦ l.castSucc.castSucc) ?_ ?_ ?_ ?_).symm
  · intro l hl
    have hlm : l ≠ m := (Finset.mem_erase.mp hl).1
    refine Finset.mem_erase.mpr ⟨fun h ↦ Fin.castSucc_ne_last l (Fin.castSucc_injective _ h),
      Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last _,
        Finset.mem_erase.mpr ⟨fun h ↦
          hlm (Fin.castSucc_injective _ (Fin.castSucc_injective _ h)),
          Finset.mem_univ _⟩⟩⟩
  · intro a _ b _ h; exact Fin.castSucc_injective _ (Fin.castSucc_injective _ h)
  · intro b hb
    have hb1 : b ≠ (Fin.last (r + 1)).castSucc := (Finset.mem_erase.mp hb).1
    have hb2 : b ≠ Fin.last (r + 2) := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hb3 : b ≠ m.castSucc.castSucc :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2).1
    let b' : Fin (r + 2) := b.castPred hb2
    have hb'1 : b' ≠ Fin.last (r + 1) := fun h ↦ hb1 (by
      rw [← Fin.castSucc_castPred b hb2]; exact congrArg Fin.castSucc h)
    refine ⟨b'.castPred hb'1,
      Finset.mem_erase.mpr ⟨fun h ↦ hb3 ?_, Finset.mem_univ _⟩, ?_⟩
    · rw [← h, Fin.castSucc_castPred, Fin.castSucc_castPred]
    · rw [Fin.castSucc_castPred, Fin.castSucc_castPred]
  · intro _ _; rfl

/-- Helper product-splitting identity on `Fin (r + 3)` for `(Fin.last (r + 1)).castSucc`. -/
private theorem prod_erase_last_castSucc {R : Type*} [CommRing R] {r : ℕ}
    (f : Fin (r + 3) → R) :
    ∏ l ∈ Finset.univ.erase (Fin.last (r + 1)).castSucc, f l =
      f (Fin.last (r + 2)) * ∏ l : Fin (r + 1), f l.castSucc.castSucc := by
  have hmem2 : Fin.last (r + 2) ∈ Finset.univ.erase (Fin.last (r + 1)).castSucc :=
    Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last _).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hmem2]
  congr 1
  refine (Finset.prod_bij (fun l _ ↦ l.castSucc.castSucc) ?_ ?_ ?_ ?_).symm
  · intro l _
    exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last _,
      Finset.mem_erase.mpr ⟨fun h ↦ Fin.castSucc_ne_last l (Fin.castSucc_injective _ h),
        Finset.mem_univ _⟩⟩
  · intro a _ b _ h; exact Fin.castSucc_injective _ (Fin.castSucc_injective _ h)
  · intro b hb
    have hb2 : b ≠ Fin.last (r + 2) := (Finset.mem_erase.mp hb).1
    have hb1 : b ≠ (Fin.last (r + 1)).castSucc :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    let b' : Fin (r + 2) := b.castPred hb2
    have hb'1 : b' ≠ Fin.last (r + 1) := fun h ↦ hb1 (by
      rw [← Fin.castSucc_castPred b hb2]; exact congrArg Fin.castSucc h)
    exact ⟨b'.castPred hb'1, Finset.mem_univ _, by
      rw [Fin.castSucc_castPred, Fin.castSucc_castPred]⟩
  · intro _ _; rfl

/-- Helper product-splitting identity on `Fin (r + 3)` for `Fin.last (r + 2)`. -/
private theorem prod_erase_last_two {R : Type*} [CommRing R] {r : ℕ}
    (f : Fin (r + 3) → R) :
    ∏ l ∈ Finset.univ.erase (Fin.last (r + 2)), f l =
      f (Fin.last (r + 1)).castSucc * ∏ l : Fin (r + 1), f l.castSucc.castSucc := by
  have hmem1 : (Fin.last (r + 1)).castSucc ∈ Finset.univ.erase (Fin.last (r + 2)) :=
    Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last _, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hmem1]
  congr 1
  refine (Finset.prod_bij (fun l _ ↦ l.castSucc.castSucc) ?_ ?_ ?_ ?_).symm
  · intro l _
    exact Finset.mem_erase.mpr ⟨fun h ↦ Fin.castSucc_ne_last l (Fin.castSucc_injective _ h),
      Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last _, Finset.mem_univ _⟩⟩
  · intro a _ b _ h; exact Fin.castSucc_injective _ (Fin.castSucc_injective _ h)
  · intro b hb
    have hb1 : b ≠ (Fin.last (r + 1)).castSucc := (Finset.mem_erase.mp hb).1
    have hb2 : b ≠ Fin.last (r + 2) := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    let b' : Fin (r + 2) := b.castPred hb2
    have hb'1 : b' ≠ Fin.last (r + 1) := fun h ↦ hb1 (by
      rw [← Fin.castSucc_castPred b hb2]; exact congrArg Fin.castSucc h)
    exact ⟨b'.castPred hb'1, Finset.mem_univ _, by
      rw [Fin.castSucc_castPred, Fin.castSucc_castPred]⟩
  · intro _ _; rfl

/-- For a tooth `i` of a rational comb `C : PreComb k r s` over an infinite field `k` with nonzero
spine parameters and two distinct parameters `t1 ≠ t2` disjoint from `C.toothParam i`, constructs
a nonsingular polynomial tooth matrix `G ∈ Mat_{(r+3)×(r+3)}(k[X])` together with rescaled
line-sample vectors `z1` at `(X, 1)` and `z2` at `(1 + X, 1)` and nonzero limit scalars matching
the `ε ≠ 0` incidence relations with `horaceSpineTwo`, `horaceLinePtTwo1`, and `horaceLinePtTwo2`
and the `ε = 0` specialization to `C.tooth i` inside `Λ` and the two limit line points. -/
theorem horaceLiftToothTwo {k : Type*} [Field k] [Infinite k] {r s : ℕ}
    (C : PreComb k r s) (i : Fin s) (hsp : ∀ j, C.spinePt i j ≠ 0)
    (t1 t2 : k) (ht12 : t1 ≠ t2)
    (ht1 : ∀ m, C.toothParam i m ≠ t1) (ht2 : ∀ m, C.toothParam i m ≠ t2) :
    ∃ (G : Matrix (Fin (r + 3)) (Fin (r + 3)) k[X])
      (z1 z2 : Fin (r + 3) → k[X])
      (cD aL1 bL1 aL2 bL2 : k),
      G.det ≠ 0 ∧ cD ≠ 0 ∧ aL1 ≠ 0 ∧ bL1 ≠ 0 ∧ aL2 ≠ 0 ∧ bL2 ≠ 0 ∧
      (∀ ε : k, (G.map (Polynomial.eval ε)).det ≠ 0 →
        (∀ m : Fin (r + 1), ∃ c : k, c ≠ 0 ∧
          (G.map (Polynomial.eval ε)).mulVec
              (veroneseHom (r + 2) ((C.toothParam i m - t1) / (t2 - t1)) 1) =
            c • ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec
                  (veroneseHom (r + 2) 1 (C.spinePt i m.castSucc))) ∧
        (∃ c : k, c ≠ 0 ∧
          (G.map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) 0 1) =
            c • (fun d ↦ (horaceLinePtTwo1 k r 2 d).eval ε)) ∧
        (∃ c : k, c ≠ 0 ∧
          (G.map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) 1 1) =
            c • (fun d ↦ (horaceLinePtTwo2 k r 2 d).eval ε)) ∧
        (∃ c : k, c ≠ 0 ∧
          (G.map (Polynomial.eval ε)).mulVec (veroneseHom (r + 2) 1 0) =
            c • ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec
                  (veroneseHom (r + 2) 1 (C.spinePt i (Fin.last (r + 1)))))) ∧
      (∀ u v : k,
        (G.map (Polynomial.eval 0)).mulVec (veroneseHom (r + 2) u v) =
          (cD * u * (u - v)) •
            embedΛ ((C.tooth i).mulVec (veroneseHom r ((t2 - t1) * u + t1 * v) v)) 0 0) ∧
      ((Polynomial.X : k[X]) • z1 = G.mulVec (veroneseHom (r + 2) Polynomial.X 1)) ∧
      ((fun d ↦ (z1 d).eval 0) =
        aL1 • embedΛ ((C.tooth i).mulVec (veroneseHom r t1 1)) 0 0 +
          bL1 • embedΛ (Pi.single (Fin.last r) (1 : k)) 1 0) ∧
      ((Polynomial.X : k[X]) • z2 = G.mulVec (veroneseHom (r + 2) (1 + Polynomial.X) 1)) ∧
      ((fun d ↦ (z2 d).eval 0) =
        aL2 • embedΛ ((C.tooth i).mulVec (veroneseHom r t2 1)) 0 0 +
          bL2 • embedΛ (Pi.single (0 : Fin (r + 1)) (1 : k)) 0 1) := by
  let g₀ := horaceSpineTwo k r
  let sp := C.spinePt i
  let x : Fin (r + 2) → Fin (r + 3) → k[X] :=
    fun j ↦ Polynomial.C (sp j)⁻¹ • g₀.mulVec (veroneseHom (r + 2) 1 (Polynomial.C (sp j)))
  let y1 : Fin (r + 3) → k[X] := horaceLinePtTwo1 k r 2
  let y2 : Fin (r + 3) → k[X] := horaceLinePtTwo2 k r 2
  let E : Matrix (Fin (r + 3)) (Fin (r + 3)) k[X] :=
    Matrix.of fun d m ↦
      Fin.lastCases (y2 d) (fun m' ↦ Fin.lastCases (y1 d) (fun l ↦ x l.castSucc d) m') m
  let w : Fin (r + 3) → k[X] := E.adjugate.mulVec (x (Fin.last (r + 1)))
  have hdiff_ne : t2 - t1 ≠ 0 := sub_ne_zero.mpr ht12.symm
  let τ : Fin (r + 1) → k := fun m ↦ (C.toothParam i m - t1) / (t2 - t1)
  have hτ_inj : Function.Injective τ := fun a b hab ↦ by
    have h1 := (div_left_inj₀ hdiff_ne).mp hab
    exact C.toothParam_injective i (sub_left_inj.mp h1)
  have hτ_ne0 : ∀ m, τ m ≠ 0 := fun m ↦ div_ne_zero (sub_ne_zero.mpr (ht1 m)) hdiff_ne
  have hτ_ne1 : ∀ m, τ m ≠ 1 := fun m h1 ↦ by
    have := (div_eq_one_iff_eq hdiff_ne).mp h1
    exact ht2 m (by linear_combination this)
  let aPoly : Fin (r + 3) → k[X] := embedΛ (fun m ↦ Polynomial.C (τ m)) 0 1
  let aK : Fin (r + 3) → k := embedΛ τ 0 1
  have haK_inj : Function.Injective aK := by
    intro u v huv
    revert huv
    refine Fin.lastCases ?_ ?_ u
    · refine Fin.lastCases (fun _ ↦ rfl) (fun v' ↦ ?_) v
      refine Fin.lastCases ?_ ?_ v'
      · intro h; simp [aK] at h
      · intro l h
        simp only [aK, embedΛ_last, embedΛ_castSucc_castSucc] at h
        exact absurd h.symm (hτ_ne1 l)
    · intro u'
      refine Fin.lastCases ?_ ?_ u'
      · refine Fin.lastCases ?_ ?_ v
        · intro h; simp [aK] at h
        · intro v'
          refine Fin.lastCases (fun _ ↦ rfl) (fun l h ↦ ?_) v'
          simp only [aK, embedΛ_last_castSucc, embedΛ_castSucc_castSucc] at h
          exact absurd h.symm (hτ_ne0 l)
      · intro l₁
        refine Fin.lastCases ?_ ?_ v
        · intro h
          simp only [aK, embedΛ_last, embedΛ_castSucc_castSucc] at h
          exact absurd h (hτ_ne1 l₁)
        · intro v'
          refine Fin.lastCases ?_ ?_ v'
          · intro h
            simp only [aK, embedΛ_last_castSucc, embedΛ_castSucc_castSucc] at h
            exact absurd h (hτ_ne0 l₁)
          · intro l₂ h
            simp only [aK, embedΛ_castSucc_castSucc] at h
            exact congrArg (fun a : Fin (r + 1) ↦ a.castSucc.castSucc) (hτ_inj h)
  let G : Matrix (Fin (r + 3)) (Fin (r + 3)) k[X] := lagrangeCurveMat (r + 2) E w aPoly
  let V : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.of fun d m ↦ veroneseHom r 1 (sp m.castSucc) d
  have hVT : V = (Matrix.vandermonde (fun m : Fin (r + 1) ↦ sp m.castSucc)).transpose := by
    ext d m; simp [V, Matrix.vandermonde, veroneseHom_apply]
  have hV_det : V.det ≠ 0 := by
    rw [hVT, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr
      ((C.spinePt_injective i).comp (Fin.castSucc_injective _))
  have hx_eq : ∀ j : Fin (r + 2),
      x j = embedΛ
        (fun d : Fin (r + 1) ↦
          Polynomial.C (sp j ^ d.val) * (1 - Polynomial.X * Polynomial.C (sp j)) *
            (1 - Polynomial.X * Polynomial.C (sp j)⁻¹))
        (Polynomial.X * Polynomial.C (sp j ^ (r + 1)))
        (Polynomial.X * Polynomial.C (sp j)⁻¹) := by
    intro j
    have hmul := horaceSpineTwo_mulVec_veroneseHom r 1 (Polynomial.C (sp j))
    funext d
    simp only [x, g₀, hmul, Pi.smul_apply, smul_eq_mul]
    refine Fin.lastCases ?_ ?_ d
    · simp only [embedΛ_last, one_pow, mul_one]; ring
    · intro d'
      refine Fin.lastCases ?_ ?_ d'
      · simp only [embedΛ_last_castSucc, pow_succ, map_mul, map_pow]
        have hinv : (Polynomial.C (sp j)⁻¹ : k[X]) * Polynomial.C (sp j) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ (hsp j), map_one]
        linear_combination Polynomial.X * Polynomial.C (sp j) ^ (r + 1) * hinv
      · intro l
        simp only [embedΛ_castSucc_castSucc, one_pow, one_mul, mul_one, map_pow]
        have hinv : (Polynomial.C (sp j)⁻¹ : k[X]) * Polynomial.C (sp j) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ (hsp j), map_one]
        linear_combination Polynomial.C (sp j) ^ l.val *
          (1 - Polynomial.X * Polynomial.C (sp j)) * hinv
  have hx0 : ∀ j : Fin (r + 2),
      (fun d ↦ (x j d).eval 0) = embedΛ (veroneseHom r 1 (sp j)) 0 0 := by
    intro j; ext d
    rw [hx_eq j]
    refine Fin.lastCases (by simp) (fun d' ↦ ?_) d
    refine Fin.lastCases (by simp) (fun l ↦ by simp [veroneseHom_apply]) d'
  have hy10 : (fun d ↦ (y1 d).eval 0) = embedΛ (Pi.single (Fin.last r) (1 : k)) 1 0 := by
    have h := horaceLinePtTwo1_eval_zero r (2 : k); norm_num at h; exact h
  have hy20 : (fun d ↦ (y2 d).eval 0) = embedΛ (Pi.single (0 : Fin (r + 1)) (1 : k)) 0 1 := by
    have h := horaceLinePtTwo2_eval_zero r (2 : k); norm_num at h; exact h
  let E0 : Matrix (Fin (r + 3)) (Fin (r + 3)) k := E.map (Polynomial.eval 0)
  have hE0_row2 : ∀ m : Fin (r + 3),
      E0 (Fin.last (r + 2)) m = if m = Fin.last (r + 2) then 1 else 0 := by
    intro m
    refine Fin.lastCases (by simp [E0, E, y2]) (fun m' ↦ ?_) m
    refine Fin.lastCases ?_ ?_ m'
    · simp [E0, E, y1, zero_pow (Nat.succ_ne_zero _)]
    · intro l; simp [E0, E, hx_eq]
  have hE0_row1 : ∀ m : Fin (r + 3),
      E0 (Fin.last (r + 1)).castSucc m = if m = (Fin.last (r + 1)).castSucc then 1 else 0 := by
    intro m
    refine Fin.lastCases ?_ ?_ m
    · have hne : Fin.last (r + 2) ≠ (Fin.last (r + 1)).castSucc := (Fin.castSucc_ne_last _).symm
      simp [E0, E, hne, y2, zero_pow (Nat.succ_ne_zero _)]
    · intro m'
      refine Fin.lastCases (by simp [E0, E, y1]) (fun l ↦ ?_) m'
      have hne : l.castSucc.castSucc ≠ (Fin.last (r + 1)).castSucc :=
        fun h ↦ Fin.castSucc_ne_last l (Fin.castSucc_injective _ h)
      simp [E0, E, hne, hx_eq]
  have hE0_sub : ∀ d m : Fin (r + 1), E0 d.castSucc.castSucc m.castSucc.castSucc = V d m := by
    intro d m
    have h := congrFun (hx0 m.castSucc) d.castSucc.castSucc
    simpa [E0, E, V] using h
  have hE0_det : E0.det = V.det := by
    let E1 : Matrix (Fin (r + 2)) (Fin (r + 2)) k :=
      E0.submatrix (Fin.last (r + 2)).succAbove (Fin.last (r + 2)).succAbove
    have h1 : E0.det = E1.det := by
      rw [Matrix.det_succ_row E0 (Fin.last (r + 2)), Finset.sum_eq_single (Fin.last (r + 2))]
      · simp [E1, hE0_row2, ← two_mul, pow_mul]
      · intro m _ hm; simp [hE0_row2, hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hE1_last : ∀ m : Fin (r + 2),
        E1 (Fin.last (r + 1)) m = if m = Fin.last (r + 1) then 1 else 0 := by
      intro m
      simp only [E1, Matrix.submatrix_apply, Fin.succAbove_last, hE0_row1]
      by_cases hm : m = Fin.last (r + 1)
      · subst hm; simp
      · have hne : m.castSucc ≠ (Fin.last (r + 1)).castSucc :=
          fun h ↦ hm (Fin.castSucc_injective _ h)
        simp [hm, hne]
    rw [h1, Matrix.det_succ_row E1 (Fin.last (r + 1)), Finset.sum_eq_single (Fin.last (r + 1))]
    · have hsub : E1.submatrix (Fin.last (r + 1)).succAbove (Fin.last (r + 1)).succAbove = V := by
        ext d m; simp [E1, Fin.succAbove_last, hE0_sub]
      rw [hsub]; simp [hE1_last, ← two_mul, pow_mul]
    · intro m _ hm; simp [hE1_last, hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hE_eval_det : (E.det).eval 0 = V.det := by
    have h := RingHom.map_det (Polynomial.evalRingHom 0) E
    simpa [E0, hE0_det] using h
  have hEw : E.mulVec w = E.det • x (Fin.last (r + 1)) := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  let w0 : Fin (r + 1) → k := fun m ↦ (w m.castSucc.castSucc).eval 0
  have hEw0 : E0.mulVec (fun m ↦ (w m).eval 0) =
      V.det • embedΛ (veroneseHom r 1 (sp (Fin.last (r + 1)))) 0 0 := by
    have h := congrArg (fun v : Fin (r + 3) → k[X] ↦ fun d ↦ (v d).eval 0) hEw
    have hL := eval_mulVec_poly E w 0
    have hR : (fun d ↦ ((E.det • x (Fin.last (r + 1))) d).eval 0) =
        V.det • embedΛ (veroneseHom r 1 (sp (Fin.last (r + 1)))) 0 0 := by
      ext d; simp [hE_eval_det, congrFun (hx0 (Fin.last (r + 1))) d]
    rw [← hL, h, hR]
  have hw_idx2_0 : (w (Fin.last (r + 2))).eval 0 = 0 := by
    have h := congrFun hEw0 (Fin.last (r + 2))
    simp only [Matrix.mulVec, dotProduct, hE0_row2, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, embedΛ_last,
      smul_zero] at h
    exact h
  have hw_idx1_0 : (w (Fin.last (r + 1)).castSucc).eval 0 = 0 := by
    have h := congrFun hEw0 (Fin.last (r + 1)).castSucc
    simp only [Matrix.mulVec, dotProduct, hE0_row1, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, embedΛ_last_castSucc,
      smul_zero] at h
    exact h
  have hVw0 : V.mulVec w0 = V.det • veroneseHom r 1 (sp (Fin.last (r + 1))) := by
    ext d
    have h := congrFun hEw0 d.castSucc.castSucc
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [hw_idx2_0, hw_idx1_0, mul_zero, add_zero, Pi.smul_apply,
      embedΛ_castSucc_castSucc] at h
    simpa [Matrix.mulVec, dotProduct, w0, hE0_sub] using h
  have hVw0' :
      (Matrix.vandermonde (fun m : Fin (r + 1) ↦ sp m.castSucc)).transpose.mulVec w0 =
        (Matrix.vandermonde (fun m : Fin (r + 1) ↦ sp m.castSucc)).det •
          fun d : Fin (r + 1) ↦ sp (Fin.last (r + 1)) ^ d.val := by
    ext d; simpa [hVT, Matrix.det_transpose, veroneseHom_apply] using congrFun hVw0 d
  have hw0_ne := vandermonde_weight_ne_zero
    (fun m : Fin (r + 1) ↦ sp m.castSucc)
    ((C.spinePt_injective i).comp (Fin.castSucc_injective _))
    (sp (Fin.last (r + 1)))
    (fun m h ↦ Fin.castSucc_ne_last m (C.spinePt_injective i h))
    w0 hVw0'
  have hβ1_ne := vandermonde_weight_pow_succ_sub_ne_zero
    (fun m : Fin (r + 1) ↦ sp m.castSucc)
    ((C.spinePt_injective i).comp (Fin.castSucc_injective _))
    (sp (Fin.last (r + 1)))
    (fun m h ↦ Fin.castSucc_ne_last m (C.spinePt_injective i h))
    w0 hVw0'
  have hβ2_ne := vandermonde_weight_inv_sub_ne_zero
    (fun m : Fin (r + 1) ↦ sp m.castSucc)
    ((C.spinePt_injective i).comp (Fin.castSucc_injective _))
    (sp (Fin.last (r + 1)))
    (fun m h ↦ Fin.castSucc_ne_last m (C.spinePt_injective i h))
    (fun m ↦ hsp m.castSucc) (hsp (Fin.last (r + 1)))
    w0 hVw0'
  let β1 : k[X] := (w (Fin.last (r + 1)).castSucc).divX
  let β2 : k[X] := (w (Fin.last (r + 2))).divX
  have hw1_eq : w (Fin.last (r + 1)).castSucc = Polynomial.X * β1 := by
    have h := Polynomial.X_mul_divX_add (w (Fin.last (r + 1)).castSucc)
    rw [Polynomial.coeff_zero_eq_eval_zero, hw_idx1_0, map_zero, add_zero] at h
    exact h.symm
  have hw2_eq : w (Fin.last (r + 2)) = Polynomial.X * β2 := by
    have h := Polynomial.X_mul_divX_add (w (Fin.last (r + 2)))
    rw [Polynomial.coeff_zero_eq_eval_zero, hw_idx2_0, map_zero, add_zero] at h
    exact h.symm
  have hβ10 : β1.eval 0 =
      V.det * sp (Fin.last (r + 1)) ^ (r + 1) -
        ∑ m : Fin (r + 1), w0 m * sp m.castSucc ^ (r + 1) := by
    have hrow := congrFun hEw (Fin.last (r + 1)).castSucc
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hrow
    have hL :
        (∑ m : Fin (r + 1), E (Fin.last (r + 1)).castSucc m.castSucc.castSucc *
            w m.castSucc.castSucc) +
          E (Fin.last (r + 1)).castSucc (Fin.last (r + 1)).castSucc *
            w (Fin.last (r + 1)).castSucc +
          E (Fin.last (r + 1)).castSucc (Fin.last (r + 2)) * w (Fin.last (r + 2)) =
        Polynomial.X *
          ((∑ m : Fin (r + 1), Polynomial.C (sp m.castSucc ^ (r + 1)) * w m.castSucc.castSucc) +
            β1 + (Polynomial.C (2 : k) * Polynomial.X) ^ (r + 2) * β2) := by
      rw [mul_add, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [E, Matrix.of_apply, Fin.lastCases_castSucc, hx_eq, embedΛ_last_castSucc]
          ring
        · simp only [E, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, y1,
            horaceLinePtTwo1_idx1, one_mul, hw1_eq]
      · simp only [E, Matrix.of_apply, Fin.lastCases_last, y2, horaceLinePtTwo2_idx1, hw2_eq]
        ring
    have hR : (E.det • x (Fin.last (r + 1))) (Fin.last (r + 1)).castSucc =
        Polynomial.X * (E.det * Polynomial.C (sp (Fin.last (r + 1)) ^ (r + 1))) := by
      simp only [Pi.smul_apply, smul_eq_mul, hx_eq, embedΛ_last_castSucc]; ring
    have hcancel := mul_left_cancel₀ Polynomial.X_ne_zero (hL.symm.trans (hrow.trans hR))
    have hev := congrArg (Polynomial.evalRingHom 0) hcancel
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_pow (Nat.succ_ne_zero _),
      zero_mul, add_zero] at hev
    rw [hE_eval_det] at hev
    have hsum : ∑ m : Fin (r + 1), sp m.castSucc ^ (r + 1) * w0 m =
        ∑ m : Fin (r + 1), w0 m * sp m.castSucc ^ (r + 1) :=
      Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    have hev' : ∑ m : Fin (r + 1), sp m.castSucc ^ (r + 1) * w0 m + β1.eval 0 =
        V.det * sp (Fin.last (r + 1)) ^ (r + 1) := by
      change ∑ m : Fin (r + 1), sp m.castSucc ^ (r + 1) * w0 m + β1.eval 0 = _ at hev
      exact hev
    linear_combination hev' - hsum
  have hβ10_ne : β1.eval 0 ≠ 0 := by rwa [hβ10, hVT, Matrix.det_transpose]
  have hβ20 : β2.eval 0 =
      V.det * (sp (Fin.last (r + 1)))⁻¹ - ∑ m : Fin (r + 1), w0 m * (sp m.castSucc)⁻¹ := by
    have hrow := congrFun hEw (Fin.last (r + 2))
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hrow
    have hL :
        (∑ m : Fin (r + 1), E (Fin.last (r + 2)) m.castSucc.castSucc * w m.castSucc.castSucc) +
          E (Fin.last (r + 2)) (Fin.last (r + 1)).castSucc * w (Fin.last (r + 1)).castSucc +
          E (Fin.last (r + 2)) (Fin.last (r + 2)) * w (Fin.last (r + 2)) =
        Polynomial.X *
          ((∑ m : Fin (r + 1), Polynomial.C (sp m.castSucc)⁻¹ * w m.castSucc.castSucc) +
            (Polynomial.C (2 : k) * Polynomial.X) ^ (r + 2) * β1 + β2) := by
      rw [mul_add, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [E, Matrix.of_apply, Fin.lastCases_castSucc, hx_eq, embedΛ_last]
          ring
        · simp only [E, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, y1,
            horaceLinePtTwo1_idx2, hw1_eq]
          ring
      · simp only [E, Matrix.of_apply, Fin.lastCases_last, y2, horaceLinePtTwo2_idx2, one_mul,
          hw2_eq]
    have hR : (E.det • x (Fin.last (r + 1))) (Fin.last (r + 2)) =
        Polynomial.X * (E.det * Polynomial.C (sp (Fin.last (r + 1)))⁻¹) := by
      simp only [Pi.smul_apply, smul_eq_mul, hx_eq, embedΛ_last]; ring
    have hcancel := mul_left_cancel₀ Polynomial.X_ne_zero (hL.symm.trans (hrow.trans hR))
    have hev := congrArg (Polynomial.evalRingHom 0) hcancel
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_pow (Nat.succ_ne_zero _),
      zero_mul, add_zero] at hev
    rw [hE_eval_det] at hev
    have hsum : ∑ m : Fin (r + 1), (sp m.castSucc)⁻¹ * w0 m =
        ∑ m : Fin (r + 1), w0 m * (sp m.castSucc)⁻¹ :=
      Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    have hev' : ∑ m : Fin (r + 1), (sp m.castSucc)⁻¹ * w0 m + β2.eval 0 =
        V.det * (sp (Fin.last (r + 1)))⁻¹ := by
      change ∑ m : Fin (r + 1), (sp m.castSucc)⁻¹ * w0 m + β2.eval 0 = _ at hev
      exact hev
    linear_combination hev' - hsum
  have hβ20_ne : β2.eval 0 ≠ 0 := by rwa [hβ20, hVT, Matrix.det_transpose]
  have haPoly_eval : ∀ t : k, (fun m ↦ (aPoly m).eval t) = aK := by
    intro t; ext m
    refine Fin.lastCases (by simp [aPoly, aK]) (fun m' ↦ ?_) m
    refine Fin.lastCases (by simp [aPoly, aK]) (fun l ↦ by simp [aPoly, aK]) m'
  have hG_det : G.det ≠ 0 := by
    have hE_det_ne : E.det ≠ 0 := fun h0 ↦
      hV_det (by rw [← hE_eval_det, h0, Polynomial.eval_zero])
    have hw_ne : ∀ m : Fin (r + 3), w m ≠ 0 := by
      intro m
      refine Fin.lastCases ?_ ?_ m
      · rw [hw2_eq]
        exact mul_ne_zero Polynomial.X_ne_zero (fun h0 ↦ hβ20_ne (by simp [h0]))
      · intro m'
        refine Fin.lastCases ?_ ?_ m'
        · rw [hw1_eq]
          exact mul_ne_zero Polynomial.X_ne_zero (fun h0 ↦ hβ10_ne (by simp [h0]))
        · intro l hl; exact hw0_ne l (by simp [w0, hl])
    have hL_det_ne : (lagrangeBasisMat (r + 2) aPoly).det ≠ 0 := by
      intro h0
      have hmap := RingHom.map_det (Polynomial.evalRingHom 0) (lagrangeBasisMat (r + 2) aPoly)
      change (Polynomial.evalRingHom 0) (lagrangeBasisMat (r + 2) aPoly).det =
          ((lagrangeBasisMat (r + 2) aPoly).map (Polynomial.evalRingHom 0)).det at hmap
      rw [lagrangeBasisMat_map] at hmap
      change (Polynomial.evalRingHom 0) (lagrangeBasisMat (r + 2) aPoly).det =
          (lagrangeBasisMat (r + 2) (fun m ↦ (aPoly m).eval 0)).det at hmap
      rw [haPoly_eval 0, h0, map_zero] at hmap
      exact lagrangeBasisMat_det_ne_zero (r + 2) aK haK_inj hmap.symm
    simp only [G, lagrangeCurveMat_def, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero hE_det_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hw_ne m))
      hL_det_ne
  -- Identify `lagrangeCurveMat r V w0 τ` with `C.tooth i * symPowMat r Tshift`.
  let Tshift : Matrix (Fin 2) (Fin 2) k := !![t2 - t1, t1; 0, 1]
  have hTmul : ∀ u v : k,
      (symPowMat r Tshift).mulVec (veroneseHom r u v) =
        veroneseHom r ((t2 - t1) * u + t1 * v) v := by
    intro u v
    simpa [Tshift] using symPowMat_mulVec_veroneseHom r Tshift u v
  obtain ⟨cstar, hcstar_ne, hinf_i⟩ := C.hits_inf i
  have htooth_eq : C.tooth i * symPowMat r Tshift =
      ((t2 - t1) ^ r * cstar * V.det⁻¹) • lagrangeCurveMat r V w0 τ := by
    refine eq_smul_lagrangeCurveMat r (C.tooth i * symPowMat r Tshift) V w0 τ hV_det hτ_inj
      (fun m ↦ ?_) ?_
    · obtain ⟨cm, _, hcm⟩ := C.hits_finite i m
      refine ⟨cm, ?_⟩
      have harg : (t2 - t1) * τ m + t1 * 1 = C.toothParam i m := by
        dsimp [τ]; field_simp [hdiff_ne]; ring
      rw [← Matrix.mulVec_mulVec, hTmul, harg, hcm]
      ext d; simp [V, sp]
    · have hsc : veroneseHom r ((t2 - t1) * 1 + t1 * 0) 0 =
          (t2 - t1) ^ r • veroneseHom r 1 0 := by
        have := veroneseHom_smul r (t2 - t1) 1 0
        simpa using this
      rw [← Matrix.mulVec_mulVec, hTmul, hsc, Matrix.mulVec_smul, hinf_i, hVw0, smul_smul,
        smul_smul]
      congr 1; field_simp [hV_det]
  have hcD_denom_ne : (t2 - t1) ^ r * cstar * V.det⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero r hdiff_ne) hcstar_ne) (inv_ne_zero hV_det)
  let cD : k := ((t2 - t1) ^ r * cstar * V.det⁻¹)⁻¹
  have hcD_ne : cD ≠ 0 := inv_ne_zero hcD_denom_ne
  have hlag_eq : lagrangeCurveMat r V w0 τ = cD • (C.tooth i * symPowMat r Tshift) := by
    rw [htooth_eq, smul_smul, inv_mul_cancel₀ hcD_denom_ne, one_smul]
  -- Define `z1` so `X • z1 = G *ᵥ veroneseHom (r + 2) X 1`.
  let z1 : Fin (r + 3) → k[X] :=
    (∑ m : Fin (r + 1),
      (w m.castSucc.castSucc * (Polynomial.X - 1) *
        ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (τ l))) • x m.castSucc) +
    (β1 * (Polynomial.X - 1) * ∏ l : Fin (r + 1), (Polynomial.X - Polynomial.C (τ l))) • y1 +
    (β2 * Polynomial.X * ∏ l : Fin (r + 1), (Polynomial.X - Polynomial.C (τ l))) • y2
  have hXz1 : (Polynomial.X : k[X]) • z1 = G.mulVec (veroneseHom (r + 2) Polynomial.X 1) := by
    rw [show G = lagrangeCurveMat (r + 2) E w aPoly from rfl,
      lagrangeCurveMat_mulVec_veroneseHom, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ht1 :
        ∑ m : Fin (r + 1),
          (w m.castSucc.castSucc *
            ∏ l ∈ Finset.univ.erase m.castSucc.castSucc, (Polynomial.X - aPoly l * 1)) •
            E.col m.castSucc.castSucc =
        (Polynomial.X : k[X]) • ∑ m : Fin (r + 1),
          (w m.castSucc.castSucc * (Polynomial.X - 1) *
            ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (τ l))) •
              x m.castSucc := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcol : E.col m.castSucc.castSucc = x m.castSucc := by ext d; simp [E, Matrix.col_apply]
      rw [hcol, prod_erase_castSucc_castSucc]
      conv_rhs => rw [smul_smul]
      simp only [aPoly, embedΛ_last, embedΛ_last_castSucc, embedΛ_castSucc_castSucc,
        mul_one, sub_zero]
      congr 1; ring
    have ht2 :
        (w (Fin.last (r + 1)).castSucc *
          ∏ l ∈ Finset.univ.erase (Fin.last (r + 1)).castSucc, (Polynomial.X - aPoly l * 1)) •
          E.col (Fin.last (r + 1)).castSucc =
        (Polynomial.X : k[X]) •
          ((β1 * (Polynomial.X - 1) *
            ∏ l : Fin (r + 1), (Polynomial.X - Polynomial.C (τ l))) • y1) := by
      have hcol : E.col (Fin.last (r + 1)).castSucc = y1 := by ext d; simp [E, Matrix.col_apply]
      rw [hcol, prod_erase_last_castSucc, hw1_eq]
      conv_rhs => rw [smul_smul]
      simp only [aPoly, embedΛ_last, embedΛ_castSucc_castSucc, mul_one]
      congr 1; ring
    have ht3 :
        (w (Fin.last (r + 2)) *
          ∏ l ∈ Finset.univ.erase (Fin.last (r + 2)), (Polynomial.X - aPoly l * 1)) •
          E.col (Fin.last (r + 2)) =
        (Polynomial.X : k[X]) •
          ((β2 * Polynomial.X *
            ∏ l : Fin (r + 1), (Polynomial.X - Polynomial.C (τ l))) • y2) := by
      have hcol : E.col (Fin.last (r + 2)) = y2 := by ext d; simp [E, Matrix.col_apply]
      rw [hcol, prod_erase_last_two, hw2_eq]
      conv_rhs => rw [smul_smul]
      simp only [aPoly, embedΛ_last_castSucc, embedΛ_castSucc_castSucc, sub_zero, mul_one]
      congr 1; ring
    rw [ht1, ht2, ht3, ← smul_add, ← smul_add]
  -- Define `z2` so `X • z2 = G *ᵥ veroneseHom (r + 2) (1 + X) 1`.
  let z2 : Fin (r + 3) → k[X] :=
    (∑ m : Fin (r + 1),
      (w m.castSucc.castSucc * (1 + Polynomial.X) *
        ∏ l ∈ Finset.univ.erase m, (1 + Polynomial.X - Polynomial.C (τ l))) • x m.castSucc) +
    (β1 * Polynomial.X * ∏ l : Fin (r + 1), (1 + Polynomial.X - Polynomial.C (τ l))) • y1 +
    (β2 * (1 + Polynomial.X) *
      ∏ l : Fin (r + 1), (1 + Polynomial.X - Polynomial.C (τ l))) • y2
  have hXz2 : (Polynomial.X : k[X]) • z2 =
      G.mulVec (veroneseHom (r + 2) (1 + Polynomial.X) 1) := by
    rw [show G = lagrangeCurveMat (r + 2) E w aPoly from rfl,
      lagrangeCurveMat_mulVec_veroneseHom, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ht1 :
        ∑ m : Fin (r + 1),
          (w m.castSucc.castSucc *
            ∏ l ∈ Finset.univ.erase m.castSucc.castSucc, (1 + Polynomial.X - aPoly l * 1)) •
            E.col m.castSucc.castSucc =
        (Polynomial.X : k[X]) • ∑ m : Fin (r + 1),
          (w m.castSucc.castSucc * (1 + Polynomial.X) *
            ∏ l ∈ Finset.univ.erase m, (1 + Polynomial.X - Polynomial.C (τ l))) •
              x m.castSucc := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcol : E.col m.castSucc.castSucc = x m.castSucc := by ext d; simp [E, Matrix.col_apply]
      rw [hcol, prod_erase_castSucc_castSucc]
      conv_rhs => rw [smul_smul]
      simp only [aPoly, embedΛ_last, embedΛ_last_castSucc, embedΛ_castSucc_castSucc,
        mul_one, sub_zero, add_sub_cancel_left]
      congr 1; ring
    have ht2 :
        (w (Fin.last (r + 1)).castSucc *
          ∏ l ∈ Finset.univ.erase (Fin.last (r + 1)).castSucc,
            (1 + Polynomial.X - aPoly l * 1)) •
          E.col (Fin.last (r + 1)).castSucc =
        (Polynomial.X : k[X]) •
          ((β1 * Polynomial.X *
            ∏ l : Fin (r + 1), (1 + Polynomial.X - Polynomial.C (τ l))) • y1) := by
      have hcol : E.col (Fin.last (r + 1)).castSucc = y1 := by ext d; simp [E, Matrix.col_apply]
      rw [hcol, prod_erase_last_castSucc, hw1_eq]
      conv_rhs => rw [smul_smul]
      simp only [aPoly, embedΛ_last, embedΛ_castSucc_castSucc, mul_one,
        add_sub_cancel_left]
      congr 1; ring
    have ht3 :
        (w (Fin.last (r + 2)) *
          ∏ l ∈ Finset.univ.erase (Fin.last (r + 2)), (1 + Polynomial.X - aPoly l * 1)) •
          E.col (Fin.last (r + 2)) =
        (Polynomial.X : k[X]) •
          ((β2 * (1 + Polynomial.X) *
            ∏ l : Fin (r + 1), (1 + Polynomial.X - Polynomial.C (τ l))) • y2) := by
      have hcol : E.col (Fin.last (r + 2)) = y2 := by ext d; simp [E, Matrix.col_apply]
      rw [hcol, prod_erase_last_two, hw2_eq]
      conv_rhs => rw [smul_smul]
      simp only [aPoly, embedΛ_last_castSucc, embedΛ_castSucc_castSucc, sub_zero, mul_one]
      congr 1; ring
    rw [ht1, ht2, ht3, ← smul_add, ← smul_add]
  let aL1 : k := -cD
  let bL1 : k := β1.eval 0 * (-1) * ∏ l : Fin (r + 1), (-τ l)
  let aL2 : k := cD
  let bL2 : k := β2.eval 0 * ∏ l : Fin (r + 1), (1 - τ l)
  have haL1_ne : aL1 ≠ 0 := neg_ne_zero.mpr hcD_ne
  have hbL1_ne : bL1 ≠ 0 := mul_ne_zero (mul_ne_zero hβ10_ne (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun l _ ↦ neg_ne_zero.mpr (hτ_ne0 l))
  have hbL2_ne : bL2 ≠ 0 := mul_ne_zero hβ20_ne
    (Finset.prod_ne_zero_iff.mpr fun l _ ↦ sub_ne_zero.mpr (hτ_ne1 l).symm)
  refine ⟨G, z1, z2, cD, aL1, bL1, aL2, bL2, hG_det, hcD_ne, haL1_ne, hbL1_ne, hcD_ne, hbL2_ne,
    ?_, ?_, hXz1, ?_, hXz2, ?_⟩
  · -- Specialization at `ε` with `det G(ε) ≠ 0`.
    intro ε hGε
    have hGmap : G.map (Polynomial.eval ε) =
        lagrangeCurveMat (r + 2) (E.map (Polynomial.eval ε)) (fun m ↦ (w m).eval ε) aK := by
      have h := lagrangeCurveMat_map (Polynomial.evalRingHom ε) (r + 2) E w aPoly
      change G.map (Polynomial.eval ε) =
        lagrangeCurveMat (r + 2) (E.map (Polynomial.eval ε))
          (fun m ↦ (w m).eval ε) (fun m ↦ (aPoly m).eval ε) at h
      rw [h, haPoly_eval ε]
    have hwε_ne : ∀ m : Fin (r + 3), (w m).eval ε ≠ 0 := by
      rw [hGmap, lagrangeCurveMat_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hGε
      intro m hm; apply hGε
      rw [Finset.prod_eq_zero (Finset.mem_univ m) hm, mul_zero, zero_mul]
    have hEε_det : (E.map (Polynomial.eval ε)).det ≠ 0 := by
      rw [hGmap, lagrangeCurveMat_def, Matrix.det_mul, Matrix.det_mul] at hGε
      exact left_ne_zero_of_mul (left_ne_zero_of_mul hGε)
    have hxε : ∀ j : Fin (r + 2),
        (fun d ↦ (x j d).eval ε) =
          (sp j)⁻¹ • ((horaceSpineTwo k r).map (Polynomial.eval ε)).mulVec
            (veroneseHom (r + 2) 1 (sp j)) := by
      intro j; ext d
      have hmul := congrFun
        (eval_mulVec_poly g₀ (veroneseHom (r + 2) 1 (Polynomial.C (sp j))) ε) d
      rw [eval_veroneseHom_poly] at hmul
      simpa [x, g₀] using congrArg ((sp j)⁻¹ * ·) hmul
    refine ⟨fun m ↦ ?_, ?_, ?_, ?_⟩
    · refine ⟨(w m.castSucc.castSucc).eval ε *
          (∏ l ∈ Finset.univ.erase m.castSucc.castSucc, (aK m.castSucc.castSucc - aK l)) *
          (sp m.castSucc)⁻¹,
        mul_ne_zero (mul_ne_zero (hwε_ne m.castSucc.castSucc)
          (Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (haK_inj h).symm))
          (inv_ne_zero (hsp m.castSucc)), ?_⟩
      rw [hGmap,
        show veroneseHom (r + 2) ((C.toothParam i m - t1) / (t2 - t1)) 1 =
          veroneseHom (r + 2) (aK m.castSucc.castSucc) 1 by simp [aK, τ],
        lagrangeCurveMat_at_param]
      have hcol : (E.map (Polynomial.eval ε)).col m.castSucc.castSucc =
          fun d ↦ (x m.castSucc d).eval ε := by ext d; simp [E, Matrix.col_apply]
      rw [hcol, hxε m.castSucc, smul_smul]
    · refine ⟨(w (Fin.last (r + 1)).castSucc).eval ε *
          ∏ l ∈ Finset.univ.erase (Fin.last (r + 1)).castSucc,
            (aK (Fin.last (r + 1)).castSucc - aK l),
        mul_ne_zero (hwε_ne (Fin.last (r + 1)).castSucc)
          (Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (haK_inj h).symm), ?_⟩
      rw [hGmap,
        show veroneseHom (r + 2) (0 : k) 1 =
          veroneseHom (r + 2) (aK (Fin.last (r + 1)).castSucc) 1 by simp [aK],
        lagrangeCurveMat_at_param]
      congr 1; ext d; simp [E, Matrix.col_apply, y1]
    · refine ⟨(w (Fin.last (r + 2))).eval ε *
          ∏ l ∈ Finset.univ.erase (Fin.last (r + 2)), (aK (Fin.last (r + 2)) - aK l),
        mul_ne_zero (hwε_ne (Fin.last (r + 2)))
          (Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (haK_inj h).symm), ?_⟩
      rw [hGmap,
        show veroneseHom (r + 2) (1 : k) 1 =
          veroneseHom (r + 2) (aK (Fin.last (r + 2))) 1 by simp [aK],
        lagrangeCurveMat_at_param]
      congr 1; ext d; simp [E, Matrix.col_apply, y2]
    · refine ⟨(E.map (Polynomial.eval ε)).det * (sp (Fin.last (r + 1)))⁻¹,
        mul_ne_zero hEε_det (inv_ne_zero (hsp (Fin.last (r + 1)))), ?_⟩
      rw [hGmap, lagrangeCurveMat_at_inf, ← smul_smul, ← hxε (Fin.last (r + 1))]
      have h := congrArg (fun v : Fin (r + 3) → k[X] ↦ fun d ↦ (v d).eval ε) hEw
      have hL := eval_mulVec_poly E w ε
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
        lagrangeCurveMat (r + 2) E0 (fun m ↦ (w m).eval 0) aK := by
      have h := lagrangeCurveMat_map (Polynomial.evalRingHom 0) (r + 2) E w aPoly
      change G.map (Polynomial.eval 0) =
        lagrangeCurveMat (r + 2) E0 (fun m ↦ (w m).eval 0) (fun m ↦ (aPoly m).eval 0) at h
      rw [h, haPoly_eval 0]
    rw [hG0, lagrangeCurveMat_mulVec_veroneseHom, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      hw_idx2_0, hw_idx1_0, zero_mul, zero_mul, zero_smul, zero_smul, add_zero, add_zero]
    have hsum :
        ∑ m : Fin (r + 1),
          (w0 m * ∏ l ∈ Finset.univ.erase m.castSucc.castSucc, (u - aK l * v)) •
            E0.col m.castSucc.castSucc =
        (u * (u - v)) •
          embedΛ ((lagrangeCurveMat r V w0 τ).mulVec (veroneseHom r u v)) 0 0 := by
      rw [lagrangeCurveMat_mulVec_veroneseHom]
      ext d
      refine Fin.lastCases ?_ ?_ d
      · simp [hE0_row2, Fin.castSucc_ne_last, Matrix.col_apply]
      · intro d'
        refine Fin.lastCases ?_ ?_ d'
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embedΛ_last_castSucc, mul_zero]
          exact Finset.sum_eq_zero fun m _ ↦ by
            have hne : m.castSucc.castSucc ≠ (Fin.last (r + 1)).castSucc :=
              fun h ↦ Fin.castSucc_ne_last m (Fin.castSucc_injective _ h)
            simp [Matrix.col_apply, hE0_row1, hne]
        · intro j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embedΛ_castSucc_castSucc,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hcol : E0.col m.castSucc.castSucc j.castSucc.castSucc = V.col m j := by
            simpa [Matrix.col_apply] using hE0_sub j m
          rw [hcol, prod_erase_castSucc_castSucc]
          simp only [aK, embedΛ_last, embedΛ_last_castSucc, embedΛ_castSucc_castSucc, one_mul,
            zero_mul, sub_zero]
          ring
    change ∑ m : Fin (r + 1), (w0 m * ∏ l ∈ Finset.univ.erase m.castSucc.castSucc,
      (u - aK l * v)) • E0.col m.castSucc.castSucc = _
    rw [hsum, hlag_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hTmul]
    ext d
    refine Fin.lastCases (by simp) (fun d' ↦ ?_) d
    refine Fin.lastCases (by simp) (fun j ↦ by simp; ring) d'
  · -- Limit of `z1` at `X = 0`.
    ext d
    have hz1_ev : (z1 d).eval 0 =
        -(∑ m : Fin (r + 1),
          (w0 m * ∏ l ∈ Finset.univ.erase m, (0 - τ l * 1)) * (x m.castSucc d).eval 0) +
          bL1 * (y1 d).eval 0 := by
      change Polynomial.evalRingHom 0 (z1 d) = _
      simp only [z1, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum,
        map_mul, map_prod, map_sub, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X,
        Polynomial.eval_C, mul_zero, zero_mul, add_zero, zero_sub, mul_one, bL1, w0]
      rw [← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hz1_ev]
    have hfirst : ∑ m : Fin (r + 1),
          (w0 m * ∏ l ∈ Finset.univ.erase m, (0 - τ l * 1)) * (x m.castSucc d).eval 0 =
        (cD • embedΛ ((C.tooth i).mulVec (veroneseHom r t1 1)) 0 0) d := by
      have hlag0 := lagrangeCurveMat_mulVec_veroneseHom r V w0 τ 0 1
      rw [hlag_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hTmul, mul_zero, zero_add,
        mul_one] at hlag0
      refine Fin.lastCases ?_ ?_ d
      · simp only [Pi.smul_apply, embedΛ_last, smul_zero]
        exact Finset.sum_eq_zero fun m _ ↦ by
          have hx := congrFun (hx0 m.castSucc) (Fin.last (r + 2))
          simp only [embedΛ_last] at hx; rw [hx, mul_zero]
      · intro d'
        refine Fin.lastCases ?_ ?_ d'
        · simp only [Pi.smul_apply, embedΛ_last_castSucc, smul_zero]
          exact Finset.sum_eq_zero fun m _ ↦ by
            have hx := congrFun (hx0 m.castSucc) (Fin.last (r + 1)).castSucc
            simp only [embedΛ_last_castSucc] at hx; rw [hx, mul_zero]
        · intro j
          have h := congrFun hlag0 j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            embedΛ_castSucc_castSucc] at h ⊢
          rw [h]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hx := congrFun (hx0 m.castSucc) j.castSucc.castSucc
          simp only [embedΛ_castSucc_castSucc] at hx
          simp [V, Matrix.col_apply, hx]
    rw [hfirst, congrFun hy10 d]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aL1]
    ring
  · -- Limit of `z2` at `X = 0`.
    ext d
    have hz2_ev : (z2 d).eval 0 =
        (∑ m : Fin (r + 1),
          (w0 m * ∏ l ∈ Finset.univ.erase m, (1 - τ l * 1)) * (x m.castSucc d).eval 0) +
          bL2 * (y2 d).eval 0 := by
      change Polynomial.evalRingHom 0 (z2 d) = _
      simp only [z2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum,
        map_mul, map_prod, map_sub, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X,
        Polynomial.eval_C, add_zero, mul_zero, zero_mul, mul_one, bL2, w0]
    rw [hz2_ev]
    have hfirst : ∑ m : Fin (r + 1),
          (w0 m * ∏ l ∈ Finset.univ.erase m, (1 - τ l * 1)) * (x m.castSucc d).eval 0 =
        (cD • embedΛ ((C.tooth i).mulVec (veroneseHom r t2 1)) 0 0) d := by
      have hlag1 := lagrangeCurveMat_mulVec_veroneseHom r V w0 τ 1 1
      have harg : (t2 - t1) * 1 + t1 * 1 = t2 := by ring
      rw [hlag_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hTmul, harg] at hlag1
      refine Fin.lastCases ?_ ?_ d
      · simp only [Pi.smul_apply, embedΛ_last, smul_zero]
        exact Finset.sum_eq_zero fun m _ ↦ by
          have hx := congrFun (hx0 m.castSucc) (Fin.last (r + 2))
          simp only [embedΛ_last] at hx; rw [hx, mul_zero]
      · intro d'
        refine Fin.lastCases ?_ ?_ d'
        · simp only [Pi.smul_apply, embedΛ_last_castSucc, smul_zero]
          exact Finset.sum_eq_zero fun m _ ↦ by
            have hx := congrFun (hx0 m.castSucc) (Fin.last (r + 1)).castSucc
            simp only [embedΛ_last_castSucc] at hx; rw [hx, mul_zero]
        · intro j
          have h := congrFun hlag1 j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            embedΛ_castSucc_castSucc] at h ⊢
          rw [h]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hx := congrFun (hx0 m.castSucc) j.castSucc.castSucc
          simp only [embedΛ_castSucc_castSucc] at hx
          simp [V, Matrix.col_apply, hx]
    rw [hfirst, congrFun hy20 d]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aL2]

end TwoHyperplaneToothLift

end AlgebraicGeometry
