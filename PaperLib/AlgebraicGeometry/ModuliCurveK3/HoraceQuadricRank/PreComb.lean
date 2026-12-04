module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.LagrangeCurve
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.MatrixRank
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.VeroneseQuadric

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination

/-!
# Rational Combs, Base Case, and Horace Algebraic Primitives

Defines relaxed rational pre-combs `PreComb k r s` in `ℙʳ_k` (consisting of the standard Veronese
spine `R₀` and `s` degree-`r` rational normal curve teeth `Rᵢ`, each passing through `r + 2`
distinct finite points of `R₀`), their quadric kernel `PreComb.quadricKer`,
`GL₂`-reparametrizations along the spine (`PreComb.shiftSpine`), the base case `r = 2, s ≥ 1`
(`exists_preComb_r_eq_two`), and shared algebraic primitives for Horace degenerations: polynomial
evaluation compatibility, greedy parameter selection on rational normal curves, and
Vandermonde–Lagrange weight nonvanishing.

## Main declarations

* `PaperLib.AlgebraicGeometry.PreComb`: relaxed spine-and-teeth rational pre-comb in `ℙʳ_k`.
* `PaperLib.AlgebraicGeometry.PreComb.quadricKer`,
  `PaperLib.AlgebraicGeometry.PreComb.mem_quadricKer_iff`,
  `PaperLib.AlgebraicGeometry.PreComb.exists_not_mem_quadricKer`: subspace of quadrics vanishing on
  the spine and all teeth of a rational pre-comb, and witness that it is always a proper subspace.
* `PaperLib.AlgebraicGeometry.PreComb.shiftSpine`,
  `PaperLib.AlgebraicGeometry.PreComb.finrank_quadricKer_shiftSpine`,
  `PaperLib.AlgebraicGeometry.PreComb.exists_shiftSpine_ne_zero`: `GL₂` spine translation
  preserving quadric kernel dimension and avoiding `0` on the spine.
* `PaperLib.AlgebraicGeometry.exists_preComb_r_eq_two`,
  `PaperLib.AlgebraicGeometry.exists_preComb_r_two_s_zero_ne_bot`: base case `r = 2, s ≥ 1` with
  vanishing quadric kernel (`quadricKer = ⊥`) and `s = 0` sharpness witness via `X₀ X₂ - X₁²`.
* `PaperLib.AlgebraicGeometry.eval_mulVec_poly`,
  `PaperLib.AlgebraicGeometry.eval_veroneseHom_poly`: specialization of polynomial matrix-vector
  products and Veronese vectors over commutative semirings.
* `PaperLib.AlgebraicGeometry.exists_curve_param_of_functional`,
  `PaperLib.AlgebraicGeometry.exists_ne_zero_functional_vanishing`,
  `PaperLib.AlgebraicGeometry.exists_curve_params_linearIndependent`,
  `PaperLib.AlgebraicGeometry.exists_curve_params_annihilate`: greedy parameter selection on
  rational normal curves.
* `PaperLib.AlgebraicGeometry.vandermonde_sum_eval_eq`,
  `PaperLib.AlgebraicGeometry.vandermonde_weight_ne_zero`,
  `PaperLib.AlgebraicGeometry.vandermonde_weight_pow_succ_sub_ne_zero`,
  `PaperLib.AlgebraicGeometry.vandermonde_weight_inv_sub_ne_zero`: Lagrange polynomial evaluation,
  weight nonvanishing, and degree-`(r + 1)` / reciprocal defect nonvanishing for `r + 2` points
  via `Matrix.vandermonde`.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

section PreCombBasics

/-- A relaxed (possibly degenerate) spine-and-teeth rational pre-comb in `ℙʳ_k`: `R₀` is the
standard Veronese curve `veroneseHom r`, and each tooth `Rᵢ` (`i : Fin s`) is an invertible
degree-`r` rational normal curve parametrized by `tooth i` that passes through `r + 2` distinct
finite points `spinePt i j` of `R₀` (at `r + 1` distinct finite parameters `toothParam i m` and
`[1 : 0]`). Unlike `RationalComb`, `PreComb` intentionally allows coinciding teeth, teeth
coinciding with `R₀`, and extra or non-transverse intersections beyond the `r + 2` marked points
(as used in tooth-duplication Horace induction and parameter-space nonvanishing arguments). -/
structure PreComb (k : Type*) [Field k] (r s : ℕ) where
  /-- Matrix representing the `i`-th tooth rational normal curve. -/
  tooth : Fin s → Matrix (Fin (r + 1)) (Fin (r + 1)) k
  /-- Each tooth matrix is invertible. -/
  tooth_det_ne_zero : ∀ i, (tooth i).det ≠ 0
  /-- Distinct spine parameters where the `i`-th tooth intersects the spine `R₀`. -/
  spinePt : Fin s → Fin (r + 2) → k
  /-- The `r + 2` spine attachment points of each tooth are pairwise distinct. -/
  spinePt_injective : ∀ i, Function.Injective (spinePt i)
  /-- Distinct finite tooth parameters hitting the first `r + 1` spine points. -/
  toothParam : Fin s → Fin (r + 1) → k
  /-- The `r + 1` finite attachment parameters of each tooth are pairwise distinct. -/
  toothParam_injective : ∀ i, Function.Injective (toothParam i)
  /-- Each finite tooth parameter maps projectively to the corresponding spine point. -/
  hits_finite : ∀ (i : Fin s) (m : Fin (r + 1)),
    ∃ c : k, c ≠ 0 ∧
      (tooth i).mulVec (veroneseHom r (toothParam i m) 1) =
        c • veroneseHom r 1 (spinePt i m.castSucc)
  /-- The tooth parameter at infinity maps projectively to the last spine point. -/
  hits_inf : ∀ i : Fin s,
    ∃ c : k, c ≠ 0 ∧
      (tooth i).mulVec (veroneseHom r 1 0) =
        c • veroneseHom r 1 (spinePt i (Fin.last (r + 1)))

/-- The subspace of quadrics vanishing on the spine `R₀` and all teeth `Rᵢ` of a `PreComb`. -/
def PreComb.quadricKer {k : Type*} [Field k] {r s : ℕ} (C : PreComb k r s) :
    Submodule k (Quadric k r) :=
  curveQuadricKer (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) k) ⊓
    ⨅ i : Fin s, curveQuadricKer (C.tooth i)

/-- A quadric `Q` lies in `C.quadricKer` if and only if it vanishes on the standard Veronese
spine `R₀` and on every tooth rational normal curve `C.tooth i`. -/
@[grind =]
theorem PreComb.mem_quadricKer_iff {k : Type*} [Field k] {r s : ℕ} (C : PreComb k r s)
    (Q : Quadric k r) :
    Q ∈ C.quadricKer ↔
      (∀ u v : k, evalQuadric Q (veroneseHom r u v) = 0) ∧
      (∀ (i : Fin s) (u v : k), evalQuadric Q ((C.tooth i).mulVec (veroneseHom r u v)) = 0) := by
  simp [PreComb.quadricKer]

/-- The quadric kernel of any rational comb is a proper subspace: the quadric `X₀²` does not
vanish at `veroneseHom r 1 0` on the standard Veronese spine. -/
theorem PreComb.exists_not_mem_quadricKer {k : Type*} [Field k] {r s : ℕ}
    (C : PreComb k r s) :
    ∃ Q : Quadric k r, Q ∉ C.quadricKer := by
  classical
  refine ⟨Pi.single s(0, 0) 1, fun hQ ↦ ?_⟩
  have h0 := ((PreComb.mem_quadricKer_iff C _).mp hQ).1 1 0
  simp [evalQuadric_def, Pi.single_apply, ite_mul, quadricEvalVec_mk, veroneseHom_apply] at h0

/-- Applying `symPowMat r !![1, 0; c, 1]` shifts all spine attachment parameters by `+ c`
while preserving `finrank k C.quadricKer`. -/
noncomputable def PreComb.shiftSpine {k : Type*} [Field k] [Infinite k] {r s : ℕ}
    (C : PreComb k r s) (c : k) : PreComb k r s :=
  let A : Matrix (Fin 2) (Fin 2) k := !![1, 0; c, 1]
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) k := symPowMat r A
  have hAdet : A.det ≠ 0 := by simp [A, Matrix.det_fin_two]
  have hMdet : M.det ≠ 0 := symPowMat_det_ne_zero r A hAdet
  have hMvec : ∀ t : k, M.mulVec (veroneseHom r 1 t) = veroneseHom r 1 (c + t) := by
    intro t
    have h := symPowMat_mulVec_veroneseHom r A 1 t
    simpa [M, A] using h
  { tooth := fun i ↦ M * C.tooth i
    tooth_det_ne_zero := fun i ↦ by
      rw [Matrix.det_mul]
      exact mul_ne_zero hMdet (C.tooth_det_ne_zero i)
    spinePt := fun i j ↦ c + C.spinePt i j
    spinePt_injective := fun i a b hab ↦ C.spinePt_injective i (add_left_cancel hab)
    toothParam := C.toothParam
    toothParam_injective := C.toothParam_injective
    hits_finite := fun i m ↦ by
      obtain ⟨c₀, hc₀, heq⟩ := C.hits_finite i m
      refine ⟨c₀, hc₀, ?_⟩
      rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul, hMvec]
    hits_inf := fun i ↦ by
      obtain ⟨c₀, hc₀, heq⟩ := C.hits_inf i
      refine ⟨c₀, hc₀, ?_⟩
      rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul, hMvec] }

/-- Shifting spine parameters multiplies each tooth matrix on the left by
`symPowMat r !![1, 0; c, 1]`. -/
@[simp]
theorem PreComb.shiftSpine_tooth {k : Type*} [Field k] [Infinite k] {r s : ℕ}
    (C : PreComb k r s) (c : k) (i : Fin s) :
    (C.shiftSpine c).tooth i = symPowMat r !![1, 0; c, 1] * C.tooth i := by rfl

/-- Shifting spine parameters translates every spine attachment parameter by `+ c`. -/
@[simp]
theorem PreComb.shiftSpine_spinePt {k : Type*} [Field k] [Infinite k] {r s : ℕ}
    (C : PreComb k r s) (c : k) (i : Fin s) (j : Fin (r + 2)) :
    (C.shiftSpine c).spinePt i j = c + C.spinePt i j := by rfl

/-- Shifting spine parameters leaves the finite tooth parameters unchanged. -/
@[simp]
theorem PreComb.shiftSpine_toothParam {k : Type*} [Field k] [Infinite k] {r s : ℕ}
    (C : PreComb k r s) (c : k) (i : Fin s) (m : Fin (r + 1)) :
    (C.shiftSpine c).toothParam i m = C.toothParam i m := by rfl

/-- Shifting spine attachment parameters via `PreComb.shiftSpine` preserves `finrank` of the
quadric kernel. -/
theorem PreComb.finrank_quadricKer_shiftSpine {k : Type*} [Field k] [Infinite k] {r s : ℕ}
    (C : PreComb k r s) (c : k) :
    Module.finrank k (C.shiftSpine c).quadricKer = Module.finrank k C.quadricKer := by
  let A : Matrix (Fin 2) (Fin 2) k := !![1, 0; c, 1]
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) k := symPowMat r A
  have hAdet : A.det ≠ 0 := by simp [A, Matrix.det_fin_two]
  have hMdet : M.det ≠ 0 := symPowMat_det_ne_zero r A hAdet
  let e := pullbackQuadricEquiv M hMdet
  have hmap : Submodule.map e.toLinearMap (C.shiftSpine c).quadricKer = C.quadricKer := by
    ext Q
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨Q', hQ', rfl⟩
      rw [PreComb.mem_quadricKer_iff] at hQ' ⊢
      refine ⟨fun u v ↦ ?_, fun i u v ↦ ?_⟩
      · have h := hQ'.1 u (c * u + v)
        have hv : M.mulVec (veroneseHom r u v) = veroneseHom r u (c * u + v) := by
          simpa [M, A] using symPowMat_mulVec_veroneseHom r A u v
        simpa [e, evalQuadric_pullbackQuadric, hv] using h
      · have h := hQ'.2 i u v
        simpa [e, PreComb.shiftSpine, M, A, evalQuadric_pullbackQuadric,
          Matrix.mulVec_mulVec] using h
    · intro hQ
      refine ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩
      rw [PreComb.mem_quadricKer_iff] at hQ ⊢
      let Ainv : Matrix (Fin 2) (Fin 2) k := !![1, 0; -c, 1]
      have hAinv : A * Ainv = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ainv]
      have hMinv : M * symPowMat r Ainv = 1 := by
        rw [← symPowMat_mul, hAinv, symPowMat_one]
      have hM_inv_eq : M⁻¹ = symPowMat r Ainv := by
        have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet)
        calc
          M⁻¹ = M⁻¹ * (M * symPowMat r Ainv) := by rw [hMinv, Matrix.mul_one]
          _ = (M⁻¹ * M) * symPowMat r Ainv := by rw [Matrix.mul_assoc]
          _ = symPowMat r Ainv := by rw [h1, Matrix.one_mul]
      refine ⟨fun u v ↦ ?_, fun i u v ↦ ?_⟩
      · have hv : M⁻¹.mulVec (veroneseHom r u v) = veroneseHom r u (-c * u + v) := by
          rw [hM_inv_eq]
          simpa [Ainv] using symPowMat_mulVec_veroneseHom r Ainv u v
        have h := hQ.1 u (-c * u + v)
        simpa [e, evalQuadric_pullbackQuadric, hv] using h
      · have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet)
        have h := hQ.2 i u v
        simpa [e, PreComb.shiftSpine, M, A, evalQuadric_pullbackQuadric,
          Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h1, Matrix.one_mul] using h
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq e _).symm

/-- Every `PreComb` over an infinite field can be shifted so that all spine points are nonzero. -/
theorem PreComb.exists_shiftSpine_ne_zero {k : Type*} [Field k] [Infinite k] {r s : ℕ}
    (C : PreComb k r s) :
    ∃ C' : PreComb k r s,
      (∀ i j, C'.spinePt i j ≠ 0) ∧
      Module.finrank k C'.quadricKer = Module.finrank k C.quadricKer := by
  classical
  let S : Finset k := Finset.univ.image (fun p : Fin s × Fin (r + 2) ↦ -C.spinePt p.1 p.2)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset S
  refine ⟨C.shiftSpine c, fun i j h0 ↦ hc ?_, C.finrank_quadricKer_shiftSpine c⟩
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨i, j, (eq_neg_of_add_eq_zero_left (by simpa [PreComb.shiftSpine] using h0)).symm⟩

/-- Base case `r = 2, s ≥ 1`: there exists a relaxed rational pre-comb `C : PreComb k 2 s` in
`ℙ²_k` (built from the Veronese spine and `s` copies of a distinct smooth conic meeting it at
`4` points) with trivial quadric kernel `C.quadricKer = ⊥`
(so `Module.finrank k C.quadricKer = 0`). -/
theorem exists_preComb_r_eq_two {k : Type*} [Field k] [CharZero k] {s : ℕ} (hs : 1 ≤ s) :
    ∃ C : PreComb k 2 s, C.quadricKer = ⊥ := by
  let sp : Fin 4 → k := ![0, 1, 2, 3]
  let tp : Fin 3 → k := ![0, 1, 3]
  let e : Matrix (Fin 3) (Fin 3) k := Matrix.of fun d m ↦ veroneseHom 2 1 (sp m.castSucc) d
  let α : Fin 3 → k := ![1, -3, 3]
  let G : Matrix (Fin 3) (Fin 3) k := lagrangeCurveMat 2 e α tp
  have hsp_inj : Function.Injective sp := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [sp] at hij ⊢
  have htp_inj : Function.Injective tp := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [tp] at hij ⊢
  have he_det : e.det ≠ 0 := by
    have hV : e = (Matrix.vandermonde (fun m : Fin 3 ↦ sp m.castSucc)).transpose := by
      ext d m; simp [e, Matrix.vandermonde, veroneseHom_apply]
    rw [hV, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (hsp_inj.comp (Fin.castSucc_injective _))
  have hα_ne : ∀ m : Fin 3, α m ≠ 0 := by
    intro m; fin_cases m <;> simp [α]
  have hG_det : G.det ≠ 0 := lagrangeCurveMat_det_ne_zero 2 e α tp he_det hα_ne htp_inj
  have hcomb : e.mulVec α = veroneseHom 2 1 (sp (Fin.last 3)) := by
    ext d
    fin_cases d <;> simp [e, α, sp, Matrix.mulVec, dotProduct, veroneseHom_apply,
      Fin.sum_univ_three] <;> norm_num
  let C : PreComb k 2 s :=
    { tooth := fun _ ↦ G
      tooth_det_ne_zero := fun _ ↦ hG_det
      spinePt := fun _ ↦ sp
      spinePt_injective := fun _ ↦ hsp_inj
      toothParam := fun _ ↦ tp
      toothParam_injective := fun _ ↦ htp_inj
      hits_finite := fun _ m ↦ by
        refine ⟨α m * ∏ l ∈ Finset.univ.erase m, (tp m - tp l), ?_, ?_⟩
        · exact mul_ne_zero (hα_ne m) (Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (htp_inj h).symm)
        · exact lagrangeCurveMat_at_param 2 e α tp m
      hits_inf := fun _ ↦ ⟨1, one_ne_zero, by rw [lagrangeCurveMat_at_inf, hcomb, one_smul]⟩ }
  refine ⟨C, ?_⟩
  have hbot : C.quadricKer = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro Q hQ
    rw [PreComb.mem_quadricKer_iff] at hQ
    obtain ⟨h0, h1⟩ := hQ
    have hv0 := h0 1 0
    have hvinf := h0 0 1
    have hv1 := h0 1 1
    have hvm1 := h0 1 (-1)
    have hv2 := h0 1 2
    have hexpand : ∀ v : Fin 3 → k,
        evalQuadric Q v =
          Q s(0, 0) * (v 0 * v 0) + Q s(0, 1) * (v 0 * v 1) + Q s(0, 2) * (v 0 * v 2) +
          Q s(1, 1) * (v 1 * v 1) + Q s(1, 2) * (v 1 * v 2) + Q s(2, 2) * (v 2 * v 2) := by
      intro v
      simp only [evalQuadric_def]
      have huniv : (Finset.univ : Finset (Sym2 (Fin 3))) =
          {s(0, 0), s(0, 1), s(0, 2), s(1, 1), s(1, 2), s(2, 2)} := by decide
      rw [huniv]
      simp [Finset.sum_insert, quadricEvalVec_mk]
      ring
    rw [hexpand] at hv0 hvinf hv1 hvm1 hv2
    simp only [veroneseHom_apply, Fin.val_zero, Fin.val_one, Fin.val_two] at hv0 hvinf hv1 hvm1 hv2
    norm_num at hv0 hvinf hv1 hvm1 hv2
    have hq00 : Q s(0, 0) = 0 := hv0
    have hq22 : Q s(2, 2) = 0 := hvinf
    have hq01 : Q s(0, 1) = 0 := by
      have hsub : 2 * Q s(0, 1) + 2 * Q s(1, 2) = 0 := by linear_combination hv1 - hvm1
      have h4 : 2 * Q s(0, 1) + 4 * (Q s(0, 2) + Q s(1, 1)) + 8 * Q s(1, 2) = 0 := by
        linear_combination hv2 - hq00 - 16 * hq22
      have h2 : Q s(0, 2) + Q s(1, 1) = 0 := by
        linear_combination (hv1 + hvm1 - 2 * hq00 - 2 * hq22) / 2
      have h12 : Q s(1, 2) = 0 := by linear_combination (h4 - 4 * h2 - hsub) / 6
      linear_combination (hsub - 2 * h12) / 2
    have hq12 : Q s(1, 2) = 0 := by
      linear_combination (hv1 - hvm1 - 2 * hq01) / 2
    have hq11 : Q s(1, 1) = -Q s(0, 2) := by
      linear_combination (hv1 + hvm1 - 2 * hq00 - 2 * hq22) / 2
    have ht0 := h1 ⟨0, by omega⟩ 2 1
    have hvec : G.mulVec (veroneseHom 2 2 1) = ![11, 18, 30] := by
      rw [show G = lagrangeCurveMat 2 e α tp from rfl, lagrangeCurveMat_mulVec_veroneseHom]
      have he0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      have he1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
      have he2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      ext d
      rw [Fin.sum_univ_three, he0, he1, he2]
      fin_cases d <;>
        simp [e, α, tp, sp, veroneseHom_apply, Function.swap] <;>
        norm_num
    rw [show C.tooth ⟨0, by omega⟩ = G from rfl, hvec, hexpand] at ht0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ht0
    have hq02 : Q s(0, 2) = 0 := by
      have : 6 * Q s(0, 2) = 0 := by
        linear_combination ht0 - 121 * hq00 - 198 * hq01 - 324 * hq11 - 540 * hq12 - 900 * hq22
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hq11' : Q s(1, 1) = 0 := by rw [hq11, hq02, neg_zero]
    ext p
    have hp : p ∈ ({s(0, 0), s(0, 1), s(0, 2), s(1, 1), s(1, 2), s(2, 2)} :
        Finset (Sym2 (Fin 3))) := by
      have huniv : (Finset.univ : Finset (Sym2 (Fin 3))) =
          {s(0, 0), s(0, 1), s(0, 2), s(1, 1), s(1, 2), s(2, 2)} := by decide
      rw [← huniv]; exact Finset.mem_univ p
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hq00, hq01, hq02, hq11', hq12, hq22]
  exact hbot

/-- Sharpness of `s ≥ 1` in `exists_preComb_r_eq_two`: for `r = 2` and `s = 0`, the empty-teeth
rational comb on the smooth Veronese conic in `ℙ²_k` has nonzero quadric kernel, witnessed by
the defining conic equation `X₀ X₂ - X₁²`. -/
theorem exists_preComb_r_two_s_zero_ne_bot {k : Type*} [Field k] :
    ∃ (C : PreComb k 2 0) (Q : Quadric k 2), Q ≠ 0 ∧ Q ∈ C.quadricKer := by
  classical
  let C : PreComb k 2 0 :=
    { tooth := Fin.elim0
      tooth_det_ne_zero := fun i ↦ i.elim0
      spinePt := Fin.elim0
      spinePt_injective := fun i ↦ i.elim0
      toothParam := Fin.elim0
      toothParam_injective := fun i ↦ i.elim0
      hits_finite := fun i ↦ i.elim0
      hits_inf := fun i ↦ i.elim0 }
  let Q : Quadric k 2 := Pi.single s(0, 2) 1 - Pi.single s(1, 1) 1
  refine ⟨C, Q, ?_, ?_⟩
  · intro hQ0
    have h02 := congrFun hQ0 s(0, 2)
    simp [Q] at h02
  · rw [PreComb.mem_quadricKer_iff]
    refine ⟨fun u v ↦ ?_, fun i ↦ i.elim0⟩
    simp only [Q, evalQuadric_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      quadricEvalVec_mk, veroneseHom_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring

end PreCombBasics

section HoraceAlgebraicHelpers

/-- Evaluating `M *ᵥ v` at `t` for a polynomial matrix `M` and polynomial vector `v`. -/
theorem eval_mulVec_poly {R : Type*} [CommSemiring R] {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ R[X]) (v : κ → R[X]) (t : R) :
    (fun d ↦ (M.mulVec v d).eval t) =
      (M.map (Polynomial.eval t)).mulVec (fun j ↦ (v j).eval t) := by
  ext d
  change Polynomial.evalRingHom t (∑ j, M d j * v j) = _
  rw [map_sum]
  simp [Matrix.mulVec, dotProduct]

/-- Evaluating `veroneseHom r u v` coordinatewise at `t`. -/
theorem eval_veroneseHom_poly {R : Type*} [CommSemiring R] (r : ℕ) (u v : R[X]) (t : R) :
    (fun j ↦ (veroneseHom r u v j).eval t) = veroneseHom r (u.eval t) (v.eval t) := by
  ext j; simp [veroneseHom_apply]

/-- A nonzero linear functional on `k^{r+1}` does not vanish identically on any invertible
degree-`r` RNC; hence we can pick a parameter avoiding any finite set `S`. -/
theorem exists_curve_param_of_functional {k : Type*} [Field k] [Infinite k] {r : ℕ}
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hg : g.det ≠ 0)
    (φ : (Fin (r + 1) → k) →ₗ[k] k) (hφ : φ ≠ 0) (S : Finset k) :
    ∃ t : k, t ∉ S ∧ φ (g.mulVec (veroneseHom r t 1)) ≠ 0 := by
  let P : k[X] := ∑ j : Fin (r + 1), Polynomial.C (φ (g.col j)) * Polynomial.X ^ (r - j.val)
  have hP_eval : ∀ t : k, P.eval t = φ (g.mulVec (veroneseHom r t 1)) := by
    intro t
    have hmul : g.mulVec (veroneseHom r t 1) =
        ∑ j : Fin (r + 1), (t ^ (r - j.val)) • g.col j := by
      ext i
      simp [Matrix.mulVec, dotProduct, veroneseHom_apply, Matrix.col_apply, mul_comm]
    rw [hmul, map_sum]
    change Polynomial.evalRingHom t P = _
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X, map_smul, smul_eq_mul]
    ring
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hφ
    apply LinearMap.ext
    intro v
    have hcols : ∀ j : Fin (r + 1), φ (g.col j) = 0 := by
      intro j
      have hc := congrArg (fun p : k[X] ↦ p.coeff (r - j.val)) hP0
      rw [Polynomial.coeff_zero] at hc
      change (Polynomial.lcoeff k (r - j.val)) P = 0 at hc
      dsimp only [P] at hc
      rw [map_sum] at hc
      rw [Finset.sum_eq_single j] at hc
      · simpa [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
      · intro i _ hij
        have hne : r - j.val ≠ r - i.val := by
          intro heq; apply hij; ext; have := i.isLt; have := j.isLt; omega
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hv : v = g.mulVec (g⁻¹.mulVec v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
        Matrix.one_mulVec]
    have hv' : g.mulVec (g⁻¹.mulVec v) =
        ∑ j : Fin (r + 1), (g⁻¹.mulVec v j) • g.col j := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
    rw [hv, hv', map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hcols j]
  let Q : k[X] := P * ∏ a ∈ S, (Polynomial.X - Polynomial.C a)
  have hQ_ne : Q ≠ 0 := mul_ne_zero hP_ne (Finset.prod_ne_zero_iff.mpr fun a _ ↦
    Polynomial.X_sub_C_ne_zero a)
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_poly_ne_zero hQ_ne
  refine ⟨t, fun htS ↦ ht ?_, fun h0 ↦ ht ?_⟩
  · simp only [Q, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero htS (by simp), mul_zero]
  · simp [Q, Polynomial.eval_mul, hP_eval, h0]

/-- Any proper subspace `W ≠ ⊤` of a `k`-vector space `V` lies in the kernel of a nonzero
linear functional `φ : V →ₗ[k] k`. -/
theorem exists_ne_zero_functional_vanishing {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] (W : Submodule k V) (hW : W ≠ ⊤) :
    ∃ φ : V →ₗ[k] k, φ ≠ 0 ∧ ∀ w ∈ W, φ w = 0 := by
  obtain ⟨φ, hφ0, hker⟩ := W.exists_le_ker_of_lt_top hW.lt_top
  exact ⟨φ, hφ0, fun w hw ↦ hker hw⟩

/-- Greedy parameter selection on `s ≤ r` rational normal curves in `ℙʳ` producing `s + 1`
linearly independent vectors `{v₀, g₀(t₀), ..., g_{s-1}(t_{s-1})}`. -/
theorem exists_curve_params_linearIndependent {k : Type*} [Field k] [Infinite k] {r : ℕ}
    {s : ℕ} (hsr : s ≤ r)
    (g : Fin s → Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hg : ∀ i, (g i).det ≠ 0)
    (S : Fin s → Finset k) (v₀ : Fin (r + 1) → k) (hv₀ : v₀ ≠ 0) :
    ∃ t : Fin s → k, (∀ i, t i ∉ S i) ∧
      LinearIndependent k (Fin.cons v₀ (fun i ↦ (g i).mulVec (veroneseHom r (t i) 1))) := by
  cases s with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    rw [Fin.sum_univ_one] at hc
    simp only [Fin.cons_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hv₀
  | succ m =>
    obtain ⟨t', ht'S, hli'⟩ := exists_curve_params_linearIndependent (s := m) (by omega)
      (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc) (fun i ↦ S i.castSucc) v₀ hv₀
    let vecs' : Fin (m + 1) → (Fin (r + 1) → k) :=
      Fin.cons v₀ (fun i ↦ (g i.castSucc).mulVec (veroneseHom r (t' i) 1))
    let W : Submodule k (Fin (r + 1) → k) := Submodule.span k (Set.range vecs')
    have hW_dim : Module.finrank k W = m + 1 := by
      simpa [W, Fintype.card_fin] using finrank_span_eq_card hli'
    have hW_ne : W ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank k W = r + 1 := by
        rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
      omega
    obtain ⟨φ, hφ_ne, hφW⟩ := exists_ne_zero_functional_vanishing W hW_ne
    obtain ⟨tm, htmS, hφtm⟩ :=
      exists_curve_param_of_functional (g (Fin.last m)) (hg (Fin.last m)) φ hφ_ne (S (Fin.last m))
    let t : Fin (m + 1) → k := Fin.snoc t' tm
    refine ⟨t, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · simpa [t] using htmS
      · intro j; simpa [t] using ht'S j
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcons : Fin.cons v₀ (fun i : Fin (m + 1) ↦ (g i).mulVec (veroneseHom r (t i) 1)) =
          Fin.snoc (α := fun _ ↦ Fin (r + 1) → k) vecs'
            ((g (Fin.last m)).mulVec (veroneseHom r tm 1)) := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [t]
        · intro i
          refine Fin.cases ?_ ?_ i
          · simp [vecs']
          · intro l
            rw [Fin.snoc_castSucc, ← Fin.succ_castSucc]
            simp [vecs', t]
      rw [hcons, Fin.sum_univ_castSucc] at hc
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
      have hcm : c (Fin.last m.succ) = 0 := by
        have h0 := congrArg φ hc
        rw [map_add, map_sum, map_smul, map_zero] at h0
        have hsum0 : ∑ i : Fin (m + 1), φ (c i.castSucc • vecs' i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [map_smul, hφW (vecs' i) (Submodule.subset_span ⟨i, rfl⟩), smul_zero]
        rw [hsum0, zero_add, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_right hφtm
      rw [hcm, zero_smul, add_zero] at hc
      have hprev := (Fintype.linearIndependent_iff.mp hli') (fun i ↦ c i.castSucc) hc
      intro j
      refine Fin.lastCases hcm hprev j

/-- Greedy parameter selection on `s` rational normal curves annihilating any subspace
`Z ⊆ (k^{r+1})^*` of dimension `≤ s`. -/
theorem exists_curve_params_annihilate {k : Type*} [Field k] [Infinite k] {r : ℕ}
    {s : ℕ} (g : Fin s → Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (hg : ∀ i, (g i).det ≠ 0)
    (S : Fin s → Finset k) (Z : Submodule k ((Fin (r + 1) → k) →ₗ[k] k))
    (hZ : Module.finrank k Z ≤ s) :
    ∃ t : Fin s → k, (∀ i, t i ∉ S i) ∧
      ∀ φ ∈ Z, (∀ i : Fin s, φ ((g i).mulVec (veroneseHom r (t i) 1)) = 0) → φ = 0 := by
  cases s with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun φ hφ _ ↦ ?_⟩
    have hbot : Z = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hZ)
    rw [hbot, Submodule.mem_bot] at hφ
    exact hφ
  | succ m =>
    by_cases hZbot : Z = ⊥
    · obtain ⟨t, htS⟩ : ∃ t : Fin (m + 1) → k, ∀ i, t i ∉ S i :=
        ⟨fun i ↦ Classical.choose (Infinite.exists_notMem_finset (S i)),
          fun i ↦ Classical.choose_spec (Infinite.exists_notMem_finset (S i))⟩
      exact ⟨t, htS, fun φ hφ _ ↦ by rw [hZbot, Submodule.mem_bot] at hφ; exact hφ⟩
    · obtain ⟨ψ, hψZ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZbot
      obtain ⟨t0, ht0S, hψt0⟩ :=
        exists_curve_param_of_functional (g 0) (hg 0) ψ hψ0 (S 0)
      let v0 : Fin (r + 1) → k := (g 0).mulVec (veroneseHom r t0 1)
      let ev0 : ((Fin (r + 1) → k) →ₗ[k] k) →ₗ[k] k :=
        { toFun := fun φ ↦ φ v0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let Z' : Submodule k ((Fin (r + 1) → k) →ₗ[k] k) := Z ⊓ LinearMap.ker ev0
      have hZ'_lt : Z' < Z := lt_of_le_of_ne inf_le_left fun heq ↦ by
        have hmem : ψ ∈ Z' := heq.symm ▸ hψZ
        exact hψt0 hmem.2
      have hZ'_dim : Module.finrank k Z' ≤ m := by
        have hlt := Submodule.finrank_lt_finrank_of_lt hZ'_lt
        omega
      obtain ⟨t', ht'S, ht'ann⟩ := exists_curve_params_annihilate (s := m)
        (fun i ↦ g i.succ) (fun i ↦ hg i.succ) (fun i ↦ S i.succ) Z' hZ'_dim
      refine ⟨Fin.cons t0 t', fun i ↦ Fin.cases ht0S ht'S i, fun φ hφ hvan ↦ ?_⟩
      refine ht'ann φ ⟨hφ, ?_⟩ (fun i ↦ ?_)
      · simpa [ev0, v0] using hvan 0
      · simpa using hvan i.succ

/-- If `w : Fin (r + 1) → R` solves
`(Matrix.vandermonde s).transpose.mulVec w = c • (fun d : Fin (r + 1) ↦ sstar ^ d.val)`,
then `∑ m, w m * P.eval (s m) = c * P.eval sstar` for every polynomial `P : R[X]` of degree
at most `r`. -/
theorem vandermonde_sum_eval_eq {R : Type*} [CommRing R] {r : ℕ}
    (s : Fin (r + 1) → R) (sstar c : R) (w : Fin (r + 1) → R)
    (hw : (Matrix.vandermonde s).transpose.mulVec w = c • fun d : Fin (r + 1) ↦ sstar ^ d.val)
    (P : R[X]) (hP : P.natDegree ≤ r) :
    ∑ m : Fin (r + 1), w m * P.eval (s m) = c * P.eval sstar := by
  have hP_eq : ∀ t : R, P.eval t = ∑ d : Fin (r + 1), P.coeff d.val * t ^ d.val := by
    intro t
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), ← Fin.sum_univ_eq_sum_range]
  have hrow : ∀ d : Fin (r + 1),
      ∑ m : Fin (r + 1), w m * s m ^ d.val = c * sstar ^ d.val := by
    intro d
    have h := congrFun hw d
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using h
  calc
    ∑ m : Fin (r + 1), w m * P.eval (s m)
        = ∑ m : Fin (r + 1), ∑ d : Fin (r + 1), P.coeff d.val * (w m * s m ^ d.val) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hP_eq (s m), Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ d : Fin (r + 1), P.coeff d.val * ∑ m : Fin (r + 1), w m * s m ^ d.val := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ d : Fin (r + 1), P.coeff d.val * (c * sstar ^ d.val) := by
          refine Finset.sum_congr rfl fun d _ ↦ by rw [hrow d]
    _ = c * P.eval sstar := by
          rw [hP_eq sstar, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by ring

/-- Lagrange weights `w` solving
`(Matrix.vandermonde s).transpose.mulVec w = (Matrix.vandermonde s).det • (fun d ↦ sstar ^ d.val)`
for `r + 2` distinct points `s₀, ..., sᵣ, sstar` in `k` are all nonzero. -/
theorem vandermonde_weight_ne_zero {k : Type*} [Field k] {r : ℕ}
    (s : Fin (r + 1) → k) (hs : Function.Injective s)
    (sstar : k) (hsstar : ∀ m, s m ≠ sstar)
    (w : Fin (r + 1) → k)
    (hw : (Matrix.vandermonde s).transpose.mulVec w =
      (Matrix.vandermonde s).det • fun d : Fin (r + 1) ↦ sstar ^ d.val) :
    ∀ m : Fin (r + 1), w m ≠ 0 := by
  have hVdet : (Matrix.vandermonde s).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hs
  intro m
  let Pm : k[X] := ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (s l))
  have hPm_deg : Pm.natDegree ≤ r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C (s l)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ m)]
  have hev := vandermonde_sum_eval_eq s sstar (Matrix.vandermonde s).det w hw Pm hPm_deg
  rw [Finset.sum_eq_single m] at hev
  · intro hwm0
    rw [hwm0, zero_mul] at hev
    have hPm_star : Pm.eval sstar ≠ 0 := by
      simp only [Pm, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun l _ ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (hsstar l).symm
    exact mul_ne_zero hVdet hPm_star hev.symm
  · intro j _ hjm
    have h0 : Pm.eval (s j) = 0 := by
      simp only [Pm, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩) (by simp)
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- Degree-`(r + 1)` defect nonvanishing for Lagrange weights solving
`(Matrix.vandermonde s).transpose.mulVec w = (Matrix.vandermonde s).det • (fun d ↦ sstar ^ d.val)`.
-/
theorem vandermonde_weight_pow_succ_sub_ne_zero {k : Type*} [Field k] {r : ℕ}
    (s : Fin (r + 1) → k) (hs : Function.Injective s)
    (sstar : k) (hsstar : ∀ m, s m ≠ sstar)
    (w : Fin (r + 1) → k)
    (hw : (Matrix.vandermonde s).transpose.mulVec w =
      (Matrix.vandermonde s).det • fun d : Fin (r + 1) ↦ sstar ^ d.val) :
    (Matrix.vandermonde s).det * sstar ^ (r + 1) -
      ∑ m : Fin (r + 1), w m * s m ^ (r + 1) ≠ 0 := by
  have hVdet : (Matrix.vandermonde s).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hs
  let Q : k[X] := ∏ l : Fin (r + 1), (Polynomial.X - Polynomial.C (s l))
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C (s l)
  have hQ_deg : Q.natDegree = r + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C (s l)]
    simp
  have hQ_s : ∀ m : Fin (r + 1), Q.eval (s m) = 0 := fun m ↦ by
    simp only [Q, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
  have hQ_star : Q.eval sstar ≠ 0 := by
    simp only [Q, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun l _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (hsstar l).symm
  let P : k[X] := Q - Polynomial.X ^ (r + 1)
  have hP_deg : P.natDegree ≤ r := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · have hle : P.natDegree ≤ r + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by simp))
      have hne : P.natDegree ≠ r + 1 := by
        intro heq
        have hlc : P.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, heq]
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self]
          rw [← hQ_deg, ← Polynomial.leadingCoeff, hQ_monic.leadingCoeff, sub_self]
        exact hP0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
      omega
  have hev := vandermonde_sum_eval_eq s sstar (Matrix.vandermonde s).det w hw P hP_deg
  have hident : (Matrix.vandermonde s).det * sstar ^ (r + 1) -
      ∑ m : Fin (r + 1), w m * s m ^ (r + 1) = (Matrix.vandermonde s).det * Q.eval sstar := by
    have hL : ∑ m : Fin (r + 1), w m * P.eval (s m) =
        -∑ m : Fin (r + 1), w m * s m ^ (r + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by simp [P, hQ_s m]
    have hR : (Matrix.vandermonde s).det * P.eval sstar =
        (Matrix.vandermonde s).det * Q.eval sstar -
          (Matrix.vandermonde s).det * sstar ^ (r + 1) := by
      simp [P]; ring
    linear_combination hR + hev - hL
  rw [hident]
  exact mul_ne_zero hVdet hQ_star

/-- Reciprocal defect nonvanishing for Lagrange weights solving
`(Matrix.vandermonde s).transpose.mulVec w = (Matrix.vandermonde s).det • (fun d ↦ sstar ^ d.val)`
when all `r + 2` points are nonzero. -/
theorem vandermonde_weight_inv_sub_ne_zero {k : Type*} [Field k] {r : ℕ}
    (s : Fin (r + 1) → k) (hs : Function.Injective s)
    (sstar : k) (hsstar : ∀ m, s m ≠ sstar)
    (hs0 : ∀ m, s m ≠ 0) (hsstar0 : sstar ≠ 0)
    (w : Fin (r + 1) → k)
    (hw : (Matrix.vandermonde s).transpose.mulVec w =
      (Matrix.vandermonde s).det • fun d : Fin (r + 1) ↦ sstar ^ d.val) :
    (Matrix.vandermonde s).det * sstar⁻¹ -
      ∑ m : Fin (r + 1), w m * (s m)⁻¹ ≠ 0 := by
  have hVdet : (Matrix.vandermonde s).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hs
  let Q : k[X] := ∏ l : Fin (r + 1), (Polynomial.X - Polynomial.C (s l))
  have hQ_deg : Q.natDegree = r + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C (s l)]
    simp
  have hQ_s : ∀ m : Fin (r + 1), Q.eval (s m) = 0 := fun m ↦ by
    simp only [Q, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
  have hQ_star : Q.eval sstar ≠ 0 := by
    simp only [Q, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun l _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (hsstar l).symm
  let P : k[X] := Q.divX
  have hP_deg : P.natDegree ≤ r := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [Polynomial.coeff_divX]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hXP : ∀ t : k, t * P.eval t + Q.eval 0 = Q.eval t := by
    intro t
    have h := congrArg (Polynomial.eval t) (Polynomial.X_mul_divX_add Q)
    simpa [P, Polynomial.coeff_zero_eq_eval_zero] using h
  have hQ0 : Q.eval 0 ≠ 0 := by
    simp only [Q, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun l _ ↦ by simpa using hs0 l
  have hev := vandermonde_sum_eval_eq s sstar (Matrix.vandermonde s).det w hw P hP_deg
  have hL : ∑ m : Fin (r + 1), w m * P.eval (s m) =
      -Q.eval 0 * ∑ m : Fin (r + 1), w m * (s m)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := hXP (s m)
    rw [hQ_s m] at hm
    have hp : P.eval (s m) = -Q.eval 0 * (s m)⁻¹ := by
      field_simp [hs0 m]
      linear_combination hm
    rw [hp]; ring
  have hR : P.eval sstar = (Q.eval sstar - Q.eval 0) * sstar⁻¹ := by
    have h := hXP sstar
    field_simp [hsstar0]
    linear_combination h
  have hident : Q.eval 0 *
      ((Matrix.vandermonde s).det * sstar⁻¹ - ∑ m : Fin (r + 1), w m * (s m)⁻¹) =
      (Matrix.vandermonde s).det * Q.eval sstar * sstar⁻¹ := by
    linear_combination -hL + hev + (Matrix.vandermonde s).det * hR
  intro h0
  rw [h0, mul_zero] at hident
  exact mul_ne_zero (mul_ne_zero hVdet hQ_star) (inv_ne_zero hsstar0) hident.symm

end HoraceAlgebraicHelpers

end PaperLib.AlgebraicGeometry
