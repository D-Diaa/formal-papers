/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.IntegralOrder.EichlerCancellation

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.RingTheory.Semisimple.Trace.Form

/-!
# Witness and Sharpness Results for Eichler's Principal Left-Lattice Theorem

This module provides compiled non-degeneracy and hypothesis-sharpness witnesses over `ℚ` for
`IntegralOrder.eichler_leftLattice_principal_rat`
(`PaperLib.RingTheory.IntegralOrder.EichlerCancellation`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Non-degenerate joint-hypothesis witness in `M₂(ℚ)`**: `Λ = M₂(ℤ)` and the proper right
   translate `I = M₂(ℤ) · diag(1, 2)` satisfy every hypothesis of
   `IntegralOrder.eichler_leftLattice_principal_rat` with `I ≠ Λ`.
2. **Sharpness of fullness (`Submodule.IsFullLattice`)**: the nontrivial rank-`2` first-column
   submodule `I = span ℤ {E_{00}, E_{10}} ⊆ M₂(ℚ)` satisfies `I.IsLattice ℚ` and
   `M₂(ℤ) ≤ I.leftOrder`, yet fails `I.IsFullLattice ℚ` and is not of the form `M₂(ℤ) · u`.
3. **Sharpness of the Eichler condition (`IntegralOrder.SatisfiesEichlerCondition`)**: the
   definite rational quaternion algebra `ℍ[ℚ, -1, -11]` (discriminant `11`, type number `> 1`)
   fails `IntegralOrder.SatisfiesEichlerCondition` and admits an explicit maximal `ℤ`-order `Λ`
   and full left `Λ`-lattice `I` not of the form `Λ · u`.

## Main results

* `PaperLib.IntegralOrder.eichler_leftLattice_principal_rat_witness_matrix_two_rat`:
  non-degenerate joint-hypothesis witness in `Matrix (Fin 2) (Fin 2) ℚ`.
* `PaperLib.IntegralOrder.exists_not_leftLattice_principal_nonfull_matrix_two_rat`:
  sharpness countermodel showing `Submodule.IsFullLattice` cannot be weakened to `IsLattice`.
* `PaperLib.IntegralOrder.exists_not_leftLattice_principal_definite_quat_rat`:
  sharpness countermodel in `ℍ[ℚ, -1, -11]` showing `SatisfiesEichlerCondition` cannot be dropped.

## References

* M. Eichler, *Über die Idealklassenzahl hyperkomplexer Systeme*, Math. Z. 43 (1938), 481–494.
* I. Reiner, *Maximal Orders*, LMS Monographs 28, Oxford Univ. Press, 2003, §§33–34.
-/

public section

open Module Submodule

open scoped Pointwise _root_.Quaternion

namespace PaperLib.IntegralOrder

private lemma mem_map_mulRight_unit_iff {R E : Type*} [CommSemiring R] [Ring E] [Algebra R E]
    (M : Submodule R E) (u : Eˣ) (z : E) :
    z ∈ M.map (LinearMap.mulRight R (u : E)) ↔ z * (↑u⁻¹ : E) ∈ M := by
  refine ⟨?_, fun hz ↦ ⟨z * (↑u⁻¹ : E), hz, by simp [mul_assoc]⟩⟩
  rintro ⟨m, hm, rfl⟩; simpa [mul_assoc] using hm

/-- **Non-degenerate joint-hypothesis witness for `eichler_leftLattice_principal_rat`**: in
`A = Matrix (Fin 2) (Fin 2) ℚ`, the maximal `ℤ`-order `Λ = M_2(ℤ)` and the proper right translate
`I = M_2(ℤ) · diag(1, 2)` satisfy every hypothesis of
`IntegralOrder.eichler_leftLattice_principal_rat` with `I ≠ Λ`. -/
theorem eichler_leftLattice_principal_rat_witness_matrix_two_rat :
    _root_.IntegralOrder.SatisfiesEichlerCondition ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ∃ (Λ : Subalgebra ℤ (Matrix (Fin 2) (Fin 2) ℚ))
        (I : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ)),
        TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ ∧
        I.IsFullLattice ℚ ∧ Λ ≤ I.leftOrder ∧ I ≠ Subalgebra.toSubmodule Λ := by
  refine ⟨_root_.IntegralOrder.satisfiesEichlerCondition_matrix_of_ge_two
    (K := ℚ) (A := ℚ) (n := 2) le_rfl, ?_⟩
  let Λ := PaperLib.IntegralOrder.matrixOrder ℤ ℚ (Fin 2)
  let u := PaperLib.IntegralOrder.diagOneElemUnit ℤ ℚ (by decide : (2 : ℤ) ≠ 0)
  let I : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ) :=
    (Subalgebra.toSubmodule Λ).map (LinearMap.mulRight ℤ (u : Matrix (Fin 2) (Fin 2) ℚ))
  have hΛmax : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ :=
    PaperLib.IntegralOrder.matrixOrder_isMaximalOrder ℤ ℚ (Fin 2)
  have hΛfull : (Subalgebra.toSubmodule Λ).IsFullLattice ℚ :=
    TauCeti.IntegralOrder.isOrder_iff_isFullLattice.1 hΛmax.isOrder
  have hIfull : I.IsFullLattice ℚ := by
    have : I.IsLattice ℚ :=
      Submodule.IsLattice.of_fg ℚ ((Submodule.IsLattice.fg ℚ (Subalgebra.toSubmodule Λ)).map _)
    refine ⟨?_⟩
    have hset : (I : Set (Matrix (Fin 2) (Fin 2) ℚ)) =
        LinearMap.mulRight ℚ (u : Matrix (Fin 2) (Fin 2) ℚ) ''
          (Subalgebra.toSubmodule Λ : Set (Matrix (Fin 2) (Fin 2) ℚ)) := by
      ext Y; simp [I]
    rw [hset, ← LinearMap.map_span, hΛfull.span_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact fun Y ↦ ⟨Y * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℚ), by simp [mul_assoc]⟩
  have hIleft : Λ ≤ I.leftOrder := by
    rw [_root_.IntegralOrder.leftOrder_map_mulRight_unit, Subalgebra.leftOrder_toSubmodule]
  have hIne : I ≠ Subalgebra.toSubmodule Λ := fun heq ↦ by
    have hmem : Matrix.single (1 : Fin 2) 1 (1 : ℚ) ∈ I :=
      heq.symm ▸ PaperLib.IntegralOrder.single_one_mem_matrixOrder 1 1
    have hmul := (mem_map_mulRight_unit_iff (Subalgebra.toSubmodule Λ) u _).1 hmem
    obtain ⟨r, hr⟩ := (PaperLib.IntegralOrder.mem_matrixOrder_iff.1 hmul) 1 1
    have h11 : ((Matrix.single (1 : Fin 2) 1 (1 : ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
        (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℚ)) 1 1 = (2 : ℚ)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [u, Matrix.single, PaperLib.IntegralOrder.coe_diagOneElemUnit_inv_apply]
    rw [h11] at hr
    have h2 : (2 * r : ℤ) = 1 := by
      have hq : (r : ℚ) = (2 : ℚ)⁻¹ := by simpa using hr
      have hq2 : (2 * (r : ℚ)) = 1 := by rw [hq]; norm_num
      exact_mod_cast hq2
    omega
  exact ⟨Λ, I, hΛmax, hIfull, hIleft, hIne⟩

/-- **Sharpness of `IsFullLattice` in `M_2(ℚ)`**: the rank-`2` first-column `ℤ`-submodule
`I = span ℤ {E_{00}, E_{10}} ⊆ M_2(ℚ)` is a nontrivial `IsLattice ℚ` stable under left
multiplication by the maximal order `M_2(ℤ)`, yet fails `IsFullLattice ℚ` and is not a unit
translate `M_2(ℤ) · u`. -/
theorem exists_not_leftLattice_principal_nonfull_matrix_two_rat :
    ∃ (Λ : Subalgebra ℤ (Matrix (Fin 2) (Fin 2) ℚ))
      (I : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ)),
      TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ ∧
      Nontrivial I ∧ I.IsLattice ℚ ∧ ¬ I.IsFullLattice ℚ ∧ Λ ≤ I.leftOrder ∧
      ∀ u : (Matrix (Fin 2) (Fin 2) ℚ)ˣ,
        I ≠ (Subalgebra.toSubmodule Λ).map
          (LinearMap.mulRight ℤ (u : Matrix (Fin 2) (Fin 2) ℚ)) := by
  let Λ := PaperLib.IntegralOrder.matrixOrder ℤ ℚ (Fin 2)
  let E00 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let E10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  let I : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ) := span ℤ ({E00, E10} : Set _)
  have hcol1 : ∀ M ∈ I, M 0 1 = 0 ∧ M 1 1 = 0 := fun M hM ↦ by
    induction hM using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl <;> simp [E00, E10, Matrix.single]
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx.1, hy.1, hx.2, hy.2]
    | smul _ _ _ hx => simp [hx.1, hx.2]
  have hcol1_span : ∀ M ∈ span ℚ (I : Set (Matrix (Fin 2) (Fin 2) ℚ)), M 0 1 = 0 := fun M hM ↦ by
    induction hM using Submodule.span_induction with
    | mem x hx => exact (hcol1 x hx).1
    | zero => rfl
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [hx]
  have hIfg : I.FG := fg_span ((Set.finite_singleton E10).insert E00)
  have hInotFull : ¬ I.IsFullLattice ℚ := fun hfull ↦ by
    have h01 := hcol1_span (Matrix.single 0 1 (1 : ℚ)) (hfull.span_eq_top.symm ▸ mem_top)
    simp [Matrix.single] at h01
  have hInt : Nontrivial I := by
    refine ⟨⟨⟨0, I.zero_mem⟩, ⟨E00, subset_span (Set.mem_insert _ _)⟩, fun h ↦ ?_⟩⟩
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp [E00, Matrix.single] at h00
  have hIleft : Λ ≤ I.leftOrder := by
    intro X hX
    rw [Submodule.mem_leftOrder_iff]
    intro M hM
    induction hM using Submodule.span_induction with
    | mem Y hY =>
      rcases hY with rfl | rfl
      · obtain ⟨a, ha⟩ := (PaperLib.IntegralOrder.mem_matrixOrder_iff.1 hX) 0 0
        obtain ⟨b, hb⟩ := (PaperLib.IntegralOrder.mem_matrixOrder_iff.1 hX) 1 0
        have hEq : X * E00 = a • E00 + b • E10 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [E00, E10, Matrix.mul_apply, Matrix.single, ← ha, ← hb]
        rw [hEq]
        exact add_mem (smul_mem _ a (subset_span (Set.mem_insert _ _)))
          (smul_mem _ b (subset_span (Set.mem_insert_of_mem _ rfl)))
      · obtain ⟨a, ha⟩ := (PaperLib.IntegralOrder.mem_matrixOrder_iff.1 hX) 0 1
        obtain ⟨b, hb⟩ := (PaperLib.IntegralOrder.mem_matrixOrder_iff.1 hX) 1 1
        have hEq : X * E10 = a • E00 + b • E10 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [E00, E10, Matrix.mul_apply, Matrix.single, ← ha, ← hb]
        rw [hEq]
        exact add_mem (smul_mem _ a (subset_span (Set.mem_insert _ _)))
          (smul_mem _ b (subset_span (Set.mem_insert_of_mem _ rfl)))
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c _ _ hx => rw [mul_smul_comm]; exact I.smul_mem c hx
  refine ⟨Λ, I, PaperLib.IntegralOrder.matrixOrder_isMaximalOrder ℤ ℚ (Fin 2), hInt,
    Submodule.IsLattice.of_fg ℚ hIfg, hInotFull, hIleft, fun u heq ↦ ?_⟩
  have hu_mem : (u : Matrix (Fin 2) (Fin 2) ℚ) ∈ I := by
    rw [heq]
    exact ⟨1, (Subalgebra.mem_toSubmodule _).2 Λ.one_mem, by simp⟩
  have hcol := hcol1 (u : Matrix (Fin 2) (Fin 2) ℚ) hu_mem
  have h11 : ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) * (u : Matrix (Fin 2) (Fin 2) ℚ)) 1 1 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hcol.1, hcol.2]; simp
  rw [Units.inv_mul] at h11
  simp at h11

private lemma failsEichlerCondition_quat_neg_one {b : ℚ} (hb : 1 ≤ b)
    [Algebra.IsCentral ℚ ℍ[ℚ,(-1 : ℚ),(-b)]]
    [IsSimpleRing ℍ[ℚ,(-1 : ℚ),(-b)]] :
    _root_.IntegralOrder.FailsEichlerCondition ℚ ℍ[ℚ,(-1 : ℚ),(-b)] := by
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdeg : TauCeti.Algebra.deg ℚ ℍ[ℚ,(-1 : ℚ),(-b)] = 2 :=
    TauCeti.Algebra.deg_eq_of_finrank_eq_sq
      (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num)
  rw [_root_.IntegralOrder.failsEichlerCondition_iff_deg_and_not_isSplittingField]
  refine ⟨hdeg, fun w hws ↦ ?_⟩
  obtain ⟨m, ⟨e⟩⟩ :=
    (TauCeti.Algebra.isSplittingField_iff ℚ ℍ[ℚ,(-1 : ℚ),(-b)] w.Completion).1 hws
  have hm : m = 2 := by
    have hsq := TauCeti.Algebra.finrank_eq_sq_of_algEquiv_matrix
      ℚ ℍ[ℚ,(-1 : ℚ),(-b)] w.Completion e
    rw [_root_.QuaternionAlgebra.finrank_eq_four] at hsq; nlinarith
  subst hm
  let φ : w.Completion ≃+* ℝ :=
    NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (NumberField.IsTotallyReal.isReal w)
  let eBC := TauCeti.QuaternionAlgebra.baseChange ℚ w.Completion (-1 : ℚ) 0 (-b)
  let ψ : ℍ[w.Completion, algebraMap ℚ w.Completion (-1), algebraMap ℚ w.Completion 0,
      algebraMap ℚ w.Completion (-b)] →+* ℍ[ℝ,(-1 : ℝ),(-(b : ℝ))] :=
    { toFun q := ⟨φ q.re, φ q.imI, φ q.imJ, φ q.imK⟩
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp
      map_add' _ _ := by ext <;> simp
      map_mul' x y := by ext <;> simp }
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ _root_.QuaternionAlgebra.ext
    (φ.injective (congrArg _root_.QuaternionAlgebra.re hxy))
    (φ.injective (congrArg _root_.QuaternionAlgebra.imI hxy))
    (φ.injective (congrArg _root_.QuaternionAlgebra.imJ hxy))
    (φ.injective (congrArg _root_.QuaternionAlgebra.imK hxy))
  let E01 : Matrix (Fin 2) (Fin 2) w.Completion := Matrix.single 0 1 1
  have hE01_ne : E01 ≠ 0 := fun h ↦ by
    have h01 : E01 0 1 = 0 := by rw [h]; rfl
    simp [E01, Matrix.single] at h01
  have hE01_sq : E01 * E01 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E01, Matrix.mul_apply, Matrix.single]
  have h0_chain : ψ (eBC (e.symm 0)) = 0 :=
    (congrArg (fun x ↦ ψ (eBC x)) (map_zero e.symm)).trans
      ((congrArg ψ (map_zero eBC)).trans (map_zero ψ))
  let z : ℍ[ℝ,(-1 : ℝ),(-(b : ℝ))] := ψ (eBC (e.symm E01))
  have hz_ne : z ≠ 0 := fun hz ↦
    hE01_ne (e.symm.injective (eBC.injective (hψ_inj (hz.trans h0_chain.symm))))
  have hz_sq : z * z = 0 :=
    (by simp only [z, map_mul] : z * z = ψ (eBC (e.symm (E01 * E01)))).trans
      ((congrArg (fun M ↦ ψ (eBC (e.symm M))) hE01_sq).trans h0_chain)
  have hre : z.re ^ 2 - z.imI ^ 2 - (b : ℝ) * z.imJ ^ 2 - (b : ℝ) * z.imK ^ 2 = 0 := by
    have h0 := congrArg _root_.QuaternionAlgebra.re hz_sq
    simp only [_root_.QuaternionAlgebra.re_mul, _root_.QuaternionAlgebra.re_zero] at h0
    linarith
  have himI : 2 * z.re * z.imI = 0 := by
    have h0 := congrArg _root_.QuaternionAlgebra.imI hz_sq
    simp only [_root_.QuaternionAlgebra.imI_mul, _root_.QuaternionAlgebra.imI_zero] at h0
    linarith
  have himJ : 2 * z.re * z.imJ = 0 := by
    have h0 := congrArg _root_.QuaternionAlgebra.imJ hz_sq
    simp only [_root_.QuaternionAlgebra.imJ_mul, _root_.QuaternionAlgebra.imJ_zero] at h0
    linarith
  have himK : 2 * z.re * z.imK = 0 := by
    have h0 := congrArg _root_.QuaternionAlgebra.imK hz_sq
    simp only [_root_.QuaternionAlgebra.imK_mul, _root_.QuaternionAlgebra.imK_zero] at h0
    linarith
  have hzero : z.re = 0 ∧ z.imI = 0 ∧ z.imJ = 0 ∧ z.imK = 0 := by
    by_cases hr : z.re = 0
    · have himI_sq : z.imI ^ 2 = 0 := by
        nlinarith [sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK,
          mul_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ)) (sq_nonneg z.imJ),
          mul_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ)) (sq_nonneg z.imK)]
      have himJ_sq : z.imJ ^ 2 = 0 := by
        nlinarith [hbR, sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK,
          mul_nonneg (sub_nonneg.2 hbR) (sq_nonneg z.imJ),
          mul_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ)) (sq_nonneg z.imK)]
      have himK_sq : z.imK ^ 2 = 0 := by
        nlinarith [hbR, sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK,
          mul_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ)) (sq_nonneg z.imJ),
          mul_nonneg (sub_nonneg.2 hbR) (sq_nonneg z.imK)]
      exact ⟨hr, sq_eq_zero_iff.1 himI_sq, sq_eq_zero_iff.1 himJ_sq, sq_eq_zero_iff.1 himK_sq⟩
    · have hi : z.imI = 0 := (mul_eq_zero.1 himI).resolve_left (mul_ne_zero two_ne_zero hr)
      have hj : z.imJ = 0 := (mul_eq_zero.1 himJ).resolve_left (mul_ne_zero two_ne_zero hr)
      have hk : z.imK = 0 := (mul_eq_zero.1 himK).resolve_left (mul_ne_zero two_ne_zero hr)
      have hsq : z.re ^ 2 = 0 := by rw [hi, hj, hk] at hre; linarith
      exact absurd (sq_eq_zero_iff.1 hsq) hr
  exact hz_ne (_root_.QuaternionAlgebra.ext hzero.1 hzero.2.1 hzero.2.2.1 hzero.2.2.2)

private lemma isIntegral_re_two_and_norm_quat11 {x : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]}
    (hx : IsIntegral ℤ x) :
    (∃ a : ℤ, (a : ℚ) = 2 * x.re) ∧
      (∃ n : ℤ, (n : ℚ) = x.re ^ 2 + x.imI ^ 2 + 11 * x.imJ ^ 2 + 11 * x.imK ^ 2) := by
  by_cases him : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0
  · have hx_alg : x = algebraMap ℚ ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] x.re := by
      ext <;> simp [him.1, him.2.1, him.2.2]
    have hxre : IsIntegral ℤ x.re :=
      (isIntegral_algebraMap_iff (A := ℚ) (B := ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)])).1 (hx_alg ▸ hx)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxre
    have ha' : (a : ℚ) = x.re := by simpa using ha
    refine ⟨⟨2 * a, by push_cast; rw [ha']⟩, ⟨a ^ 2, ?_⟩⟩
    push_cast; rw [ha', him.1, him.2.1, him.2.2]; ring
  · obtain ⟨P, hPmon, hPx⟩ := hx
    let nrd : ℚ := x.re ^ 2 + x.imI ^ 2 + 11 * x.imJ ^ 2 + 11 * x.imK ^ 2
    let Q : Polynomial ℚ :=
      Polynomial.X ^ 2 + (-Polynomial.C (2 * x.re) * Polynomial.X + Polynomial.C nrd)
    have hQdeg : (-Polynomial.C (2 * x.re) * Polynomial.X + Polynomial.C nrd).degree <
        ((2 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have hneg : (-Polynomial.C (2 * x.re)).degree ≤ 0 := by
          rw [Polynomial.degree_neg]; exact Polynomial.degree_C_le
        calc (-Polynomial.C (2 * x.re)).degree + Polynomial.X.degree
            ≤ 0 + 1 := add_le_add hneg Polynomial.degree_X_le
          _ < 2 := by decide
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hQmon : Q.Monic := Polynomial.monic_X_pow_add hQdeg
    have hQnatDeg : Q.natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt]
      · simp
      · simpa [Polynomial.degree_X_pow] using hQdeg
    have hQx : Polynomial.aeval x Q = 0 := by
      simp only [Q, map_add, Polynomial.aeval_X, map_mul, map_neg, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, sq]
      ext <;> simp [nrd] <;> ring
    let R : Polynomial ℚ := P.map (algebraMap ℤ ℚ) %ₘ Q
    have hRdeg : R.degree < Q.degree := Polynomial.degree_modByMonic_lt _ hQmon
    have hR_lt : R.natDegree < 2 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · exact hQnatDeg ▸ (Polynomial.natDegree_lt_natDegree hR0 hRdeg)
    have hRx : Polynomial.aeval x R = 0 := by
      have hdiv := Polynomial.modByMonic_add_div (P.map (algebraMap ℤ ℚ)) Q
      have hP0 : Polynomial.aeval x (P.map (algebraMap ℤ ℚ)) = 0 := by
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, hPx]
      have h0 := congrArg (Polynomial.aeval x) hdiv
      rw [map_add, map_mul, hQx, zero_mul, add_zero] at h0
      exact h0.trans hP0
    have hR_eq : R = Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 hR_lt)
    have hc1 : R.coeff 1 = 0 := by
      rw [hR_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
        at hRx
      have hi := congrArg _root_.QuaternionAlgebra.imI hRx
      have hj := congrArg _root_.QuaternionAlgebra.imJ hRx
      have hk := congrArg _root_.QuaternionAlgebra.imK hRx
      simp only [Algebra.algebraMap_eq_smul_one, _root_.QuaternionAlgebra.imI_add,
        _root_.QuaternionAlgebra.imI_smul, _root_.QuaternionAlgebra.imI_one,
        _root_.QuaternionAlgebra.imJ_add, _root_.QuaternionAlgebra.imJ_smul,
        _root_.QuaternionAlgebra.imJ_one, _root_.QuaternionAlgebra.imK_add,
        _root_.QuaternionAlgebra.imK_smul, _root_.QuaternionAlgebra.imK_one,
        _root_.QuaternionAlgebra.imI_zero, _root_.QuaternionAlgebra.imJ_zero,
        _root_.QuaternionAlgebra.imK_zero] at hi hj hk
      by_contra hne
      exact him ⟨(mul_eq_zero.1 (by simpa using hi)).resolve_left hne,
        (mul_eq_zero.1 (by simpa using hj)).resolve_left hne,
        (mul_eq_zero.1 (by simpa using hk)).resolve_left hne⟩
    have hc0 : R.coeff 0 = 0 := by
      rw [hR_eq, hc1, map_zero, zero_mul, zero_add, Polynomial.aeval_C] at hRx
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg _root_.QuaternionAlgebra.re hRx
    have hR0 : R = 0 := by rw [hR_eq, hc1, hc0]; simp
    have hQdvd : Q ∣ P.map (algebraMap ℤ ℚ) := (Polynomial.modByMonic_eq_zero_iff_dvd hQmon).1 hR0
    let QC : Polynomial ℂ := Q.map (algebraMap ℚ ℂ)
    have hQCmon : QC.Monic := hQmon.map _
    have hQCnatDeg : QC.natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hQnatDeg]
    have hcard : QC.roots.card = 2 := by
      rw [← hQCnatDeg, ← Polynomial.splits_iff_card_roots]; exact IsAlgClosed.splits QC
    obtain ⟨α, β, hroots⟩ := Multiset.card_eq_two.1 hcard
    have int_of_root : ∀ γ ∈ QC.roots, IsIntegral ℤ γ := fun γ hγ ↦ by
      refine ⟨P, hPmon, ?_⟩
      have hroot : QC.IsRoot γ := (Polynomial.mem_roots hQCmon.ne_zero).1 hγ
      obtain ⟨S, hS⟩ := hQdvd
      have hSC := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hS
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ, Polynomial.map_mul] at hSC
      have h0 := congrArg (Polynomial.eval γ) hSC
      rw [Polynomial.eval_mul, hroot.eq_zero, zero_mul] at h0
      rw [← Polynomial.eval_map]; exact h0
    have hα_int : IsIntegral ℤ α := int_of_root α (by rw [hroots]; simp)
    have hβ_int : IsIntegral ℤ β := int_of_root β (by rw [hroots]; simp)
    have hprod :
        Polynomial.X ^ 2 + (-Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β)) =
          QC := by
      have hexp : (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) =
          Polynomial.X ^ 2 + (-Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β)) := by
        simp only [map_add, map_mul]; ring
      have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQCmon
        (hcard.trans hQCnatDeg.symm)
      rw [← hexp]; simpa [hroots, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton] using h
    have hsum_eq : α + β = algebraMap ℚ ℂ (2 * x.re) := by
      have h1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hprod
      have h1' : -β + -α = -(2 * (x.re : ℂ)) := by simpa [QC, Q, neg_mul] using h1
      rw [eq_ratCast]
      push_cast
      linear_combination -h1'
    have hmul_eq : α * β = algebraMap ℚ ℂ nrd := by
      have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hprod
      simpa [QC, Q, neg_mul] using h0
    exact ⟨IsIntegrallyClosed.isIntegral_iff.1
        ((isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 (hsum_eq ▸ hα_int.add hβ_int)),
      IsIntegrallyClosed.isIntegral_iff.1
        ((isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 (hmul_eq ▸ hα_int.mul hβ_int))⟩

private def maxOrderQuat11 : Subalgebra ℤ ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] where
  carrier := {x | ∃ a b c d : ℤ,
    x = ⟨(a : ℚ) + (c : ℚ) / 2, (b : ℚ) + (d : ℚ) / 2, (c : ℚ) / 2, (d : ℚ) / 2⟩}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
    refine ⟨a₁ * a₂ - b₁ * b₂ - 3 * c₁ * c₂ - 3 * d₁ * d₂ - b₂ * d₁,
      a₁ * b₂ + c₁ * b₂ + b₁ * a₂ + 3 * c₁ * d₂ - 3 * d₁ * c₂,
      a₁ * c₂ + c₁ * a₂ + c₁ * c₂ - b₁ * d₂ + d₁ * b₂,
      a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂ + d₁ * c₂, ?_⟩
    ext <;> simp <;> ring
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, by ext <;> simp <;> ring⟩
  algebraMap_mem' r := ⟨r, 0, 0, 0, by ext <;> simp⟩

private lemma isOrder_maxOrderQuat11 : TauCeti.IntegralOrder.IsOrder ℚ maxOrderQuat11 := by
  let bFun : (Fin 4 → ℤ) → maxOrderQuat11 := fun v ↦
    ⟨⟨(v 0 : ℚ) + (v 2 : ℚ) / 2, (v 1 : ℚ) + (v 3 : ℚ) / 2, (v 2 : ℚ) / 2, (v 3 : ℚ) / 2⟩,
      v 0, v 1, v 2, v 3, rfl⟩
  let f : (Fin 4 → ℤ) →ₗ[ℤ] maxOrderQuat11 :=
    { toFun := bFun
      map_add' _ _ := Subtype.ext (by ext <;> simp [bFun] <;> ring)
      map_smul' _ _ := Subtype.ext (by ext <;> simp [bFun, zsmul_eq_mul] <;> ring) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, a, b, c, d, rfl⟩; exact ⟨![a, b, c, d], Subtype.ext rfl⟩
  refine TauCeti.IntegralOrder.isOrder_iff.2
    ⟨Module.Finite.of_surjective f hf_surj, eq_top_iff.2 fun q _ ↦ ?_⟩
  let e₀ : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := 1
  let e₁ : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := ⟨0, 1, 0, 0⟩
  let e₂ : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := ⟨1 / 2, 0, 1 / 2, 0⟩
  let e₃ : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := ⟨0, 1 / 2, 0, 1 / 2⟩
  have h0 : e₀ ∈ maxOrderQuat11 := ⟨1, 0, 0, 0, by ext <;> simp [e₀]⟩
  have h1 : e₁ ∈ maxOrderQuat11 := ⟨0, 1, 0, 0, by ext <;> simp [e₁]⟩
  have h2 : e₂ ∈ maxOrderQuat11 := ⟨0, 0, 1, 0, by ext <;> simp [e₂]⟩
  have h3 : e₃ ∈ maxOrderQuat11 := ⟨0, 0, 0, 1, by ext <;> simp [e₃]⟩
  have hq : q = q.re • e₀ + q.imI • e₁ + q.imJ • ((2 : ℚ) • e₂ - e₀) +
      q.imK • ((2 : ℚ) • e₃ - e₁) := by ext <;> simp [e₀, e₁, e₂, e₃]
  rw [hq]
  exact add_mem (add_mem (add_mem (smul_mem _ _ (subset_span h0)) (smul_mem _ _ (subset_span h1)))
    (smul_mem _ _ (sub_mem (smul_mem _ _ (subset_span h2)) (subset_span h0))))
    (smul_mem _ _ (sub_mem (smul_mem _ _ (subset_span h3)) (subset_span h1)))

private lemma isMaximalOrder_maxOrderQuat11 :
    TauCeti.IntegralOrder.IsMaximalOrder ℚ maxOrderQuat11 := by
  refine TauCeti.IntegralOrder.isMaximalOrder_iff_maximal.2
    ⟨isOrder_maxOrderQuat11, fun Γ hΓ hle x hx ↦ ?_⟩
  let e₁ : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := ⟨0, 1, 0, 0⟩
  let e₂ : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := ⟨1 / 2, 0, 1 / 2, 0⟩
  let e₃ : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := ⟨0, 1 / 2, 0, 1 / 2⟩
  have he₁ : e₁ ∈ Γ := hle ⟨0, 1, 0, 0, by ext <;> simp [e₁]⟩
  have he₂ : e₂ ∈ Γ := hle ⟨0, 0, 1, 0, by ext <;> simp [e₂]⟩
  have he₃ : e₃ ∈ Γ := hle ⟨0, 0, 0, 1, by ext <;> simp [e₃]⟩
  obtain ⟨⟨y₀, hy₀⟩, ⟨n, hn⟩⟩ := isIntegral_re_two_and_norm_quat11 (hΓ.isIntegral hx)
  obtain ⟨⟨y₁', hy₁'⟩, -⟩ := isIntegral_re_two_and_norm_quat11 (hΓ.isIntegral (Γ.mul_mem he₁ hx))
  obtain ⟨⟨w₂, hw₂⟩, -⟩ := isIntegral_re_two_and_norm_quat11 (hΓ.isIntegral (Γ.mul_mem he₂ hx))
  obtain ⟨⟨w₃, hw₃⟩, -⟩ := isIntegral_re_two_and_norm_quat11 (hΓ.isIntegral (Γ.mul_mem he₃ hx))
  have hy₁ : ((-y₁' : ℤ) : ℚ) = 2 * x.imI := by
    have hre : (e₁ * x).re = -x.imI := by simp [e₁]
    rw [hre] at hy₁'; push_cast; linarith
  have hw₂_eq : (w₂ : ℚ) = x.re - 11 * x.imJ := by
    have hre : (e₂ * x).re = (x.re - 11 * x.imJ) / 2 := by simp [e₂]; ring
    rw [hre] at hw₂; linarith
  have hw₃_eq : (w₃ : ℚ) = -x.imI - 11 * x.imK := by
    have hre : (e₃ * x).re = (-x.imI - 11 * x.imK) / 2 := by simp [e₃]; ring
    rw [hre] at hw₃; linarith
  let y₁ : ℤ := -y₁'; let z₂ : ℤ := y₀ - 2 * w₂; let z₃ : ℤ := -y₁ - 2 * w₃
  have hz₂ : (z₂ : ℚ) = 22 * x.imJ := by push_cast [z₂]; linarith
  have hz₃ : (z₃ : ℚ) = 22 * x.imK := by push_cast [z₃]; linarith
  have hnorm_int : 11 * y₀ ^ 2 + 11 * y₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 = 44 * n := by
    have hq : (11 * (y₀ : ℚ) ^ 2 + 11 * (y₁ : ℚ) ^ 2 + (z₂ : ℚ) ^ 2 + (z₃ : ℚ) ^ 2 : ℚ) =
        44 * (n : ℚ) := by rw [hy₀, hy₁, hz₂, hz₃, hn]; ring
    exact_mod_cast hq
  have hmod11 : (z₂ ^ 2 + z₃ ^ 2) % 11 = 0 := by
    have hmul : z₂ ^ 2 + z₃ ^ 2 = 11 * (4 * n - y₀ ^ 2 - y₁ ^ 2) := by linarith
    rw [hmul, Int.mul_emod_right]
  have hfin11 : ∀ a b : Fin 11, (a.1 ^ 2 + b.1 ^ 2) % 11 = 0 → a.1 = 0 ∧ b.1 = 0 := by decide
  have hmod_pair : (z₂ % 11).toNat = 0 ∧ (z₃ % 11).toNat = 0 := by
    let a : Fin 11 := ⟨(z₂ % 11).toNat, by omega⟩
    let b : Fin 11 := ⟨(z₃ % 11).toNat, by omega⟩
    refine hfin11 a b ?_
    have hz : ((a.1 ^ 2 + b.1 ^ 2 : ℕ) : ℤ) % 11 = 0 := by
      have ha1 : (a.1 : ℤ) = z₂ % 11 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
      have hb1 : (b.1 : ℤ) = z₃ % 11 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
      push_cast; rw [ha1, hb1]
      calc ((z₂ % 11) ^ 2 + (z₃ % 11) ^ 2) % 11
          = (z₂ ^ 2 + z₃ ^ 2) % 11 := by
            simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
        _ = 0 := hmod11
    omega
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero (by omega : z₂ % 11 = 0)
  obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero (by omega : z₃ % 11 = 0)
  have hc_eq : (c : ℚ) = 2 * x.imJ := by
    have hq : ((11 * c : ℤ) : ℚ) = 22 * x.imJ := by rw [← hc]; exact hz₂
    push_cast at hq; linarith
  have hd_eq : (d : ℚ) = 2 * x.imK := by
    have hq : ((11 * d : ℤ) : ℚ) = 22 * x.imK := by rw [← hd]; exact hz₃
    push_cast at hq; linarith
  obtain ⟨a, ha⟩ : 2 ∣ (y₀ - c) := ⟨w₂ + 5 * c, by have : y₀ - 2 * w₂ = 11 * c := hc; linarith⟩
  obtain ⟨b, hb⟩ : 2 ∣ (y₁ - d) := ⟨-w₃ - 6 * d, by have : -y₁ - 2 * w₃ = 11 * d := hd; linarith⟩
  refine ⟨a, b, c, d, ?_⟩
  ext
  · have : (a : ℚ) + (c : ℚ) / 2 = x.re := by
      have ha' : (y₀ : ℚ) - (c : ℚ) = 2 * (a : ℚ) := by exact_mod_cast ha
      linarith [hy₀]
    exact this.symm
  · have : (b : ℚ) + (d : ℚ) / 2 = x.imI := by
      have hb' : (y₁ : ℚ) - (d : ℚ) = 2 * (b : ℚ) := by exact_mod_cast hb
      linarith [hy₁]
    exact this.symm
  · exact (by linarith [hc_eq] : x.imJ = (c : ℚ) / 2)
  · exact (by linarith [hd_eq] : x.imK = (d : ℚ) / 2)

/-- **Sharpness of `SatisfiesEichlerCondition` in `ℍ[ℚ, -1, -11]`**: there exists a
finite-dimensional central simple `ℚ`-algebra `A` (`ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]`) failing the
Eichler condition that admits a maximal `ℤ`-order `Λ` and a full left `Λ`-lattice `I` (connecting
`Λ` to a maximal order containing a primitive cube root of unity) not of the form `Λ · u` for any
unit `u : Aˣ`. -/
theorem exists_not_leftLattice_principal_definite_quat_rat :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A) (_ : Algebra.IsCentral ℚ A)
      (_ : IsSimpleRing A) (_ : FiniteDimensional ℚ A)
      (Λ : Subalgebra ℤ A) (I : Submodule ℤ A),
      _root_.IntegralOrder.FailsEichlerCondition ℚ A ∧
        TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ ∧
        I.IsFullLattice ℚ ∧ Λ ≤ I.leftOrder ∧
        ∀ u : Aˣ, I ≠ (Subalgebra.toSubmodule Λ).map (LinearMap.mulRight ℤ (u : A)) := by
  have hc : Algebra.IsCentral ℚ ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] :=
    TauCeti.QuaternionAlgebra.isCentral_of_j_sq_ne_zero_or_discr_ne_zero (Or.inl (by norm_num))
  have hs : IsSimpleRing ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] :=
    TauCeti.QuaternionAlgebra.isSimpleRing_of_j_sq_mul_discr_ne_zero
      (by rw [QuadraticAlgebra.discr_def]; norm_num)
  let _ : Algebra.IsCentral ℚ ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := hc
  let _ : IsSimpleRing ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := hs
  have _ : IsSemisimpleRing ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] :=
    have _ : IsArtinianRing ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] :=
      IsArtinianRing.of_finite ℚ ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]
    inferInstance
  let ω : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := ⟨-1 / 2, 1 / 4, 1 / 4, 0⟩
  have hω_sq : ω ^ 2 + ω + 1 = 0 := by ext <;> simp [ω, sq] <;> ring
  have hω_int : IsIntegral ℤ ω := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.X + 1, ?_, ?_⟩
    · have hdeg : (Polynomial.X + (1 : Polynomial ℤ)).degree < ((2 : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
          (lt_of_le_of_lt Polynomial.degree_X_le (by decide))
          (lt_of_le_of_lt Polynomial.degree_one_le (by decide)))
      simpa [add_assoc] using Polynomial.monic_X_pow_add (R := ℤ) hdeg
    · simpa [Polynomial.aeval_def] using hω_sq
  obtain ⟨Λ₂, hΛ₂, hωΛ₂⟩ := _root_.IntegralOrder.exists_isMaximalOrder_mem_of_isIntegral
    (R := ℤ) (F := ℚ) (E := ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)])
    TauCeti.nondegenerate_regularTraceForm hω_int
  let I : Submodule ℤ ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] :=
    Subalgebra.toSubmodule maxOrderQuat11 * Subalgebra.toSubmodule Λ₂
  have hΛ₁_le_I : Subalgebra.toSubmodule maxOrderQuat11 ≤ I := fun x hx ↦ by
    simpa only [mul_one] using mul_mem_mul hx ((Subalgebra.mem_toSubmodule Λ₂).2 Λ₂.one_mem)
  have : I.IsLattice ℚ := Submodule.IsLattice.of_fg ℚ
    ((Module.Finite.iff_fg.1 isOrder_maxOrderQuat11.finite).mul
      (Module.Finite.iff_fg.1 hΛ₂.isOrder.finite))
  have hIfull : I.IsFullLattice ℚ :=
    ⟨top_unique (isOrder_maxOrderQuat11.span_eq_top.symm.trans_le (span_mono hΛ₁_le_I))⟩
  have hIleft : maxOrderQuat11 ≤ I.leftOrder := by
    rw [Submodule.le_leftOrder_iff, ← mul_assoc]
    exact mul_le.2 fun x hx y hy ↦ mul_mem_mul
      (mul_le.2 (fun a ha b hb ↦ (Subalgebra.mem_toSubmodule _).2
        (maxOrderQuat11.mul_mem ha hb)) hx) hy
  have hIright : Λ₂ ≤ I.rightOrder := by
    rw [Submodule.le_rightOrder_iff, mul_assoc]
    exact mul_le.2 fun x hx y hy ↦ mul_mem_mul hx
      (mul_le.2 (fun a ha b hb ↦ (Subalgebra.mem_toSubmodule Λ₂).2 (Λ₂.mul_mem ha hb)) hy)
  refine ⟨ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)], inferInstance, inferInstance, hc, hs, inferInstance,
    maxOrderQuat11, I, failsEichlerCondition_quat_neg_one (b := (11 : ℚ)) (by norm_num),
    isMaximalOrder_maxOrderQuat11, hIfull, hIleft, fun u hu ↦ ?_⟩
  have hright_eq : I.rightOrder =
      maxOrderQuat11.map
        (((PaperLib.Units.conjAlgEquiv ℚ u⁻¹).restrictScalars ℤ).toAlgHom) := by
    rw [hu, _root_.IntegralOrder.rightOrder_toSubmodule_map_mulRight_unit]
    ext x; simp [PaperLib.Units.conjAlgEquiv_apply]
  have hω_conj :
      (u : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]) * ω * (↑u⁻¹ : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]) ∈
        maxOrderQuat11 := by
    have hmem := hright_eq ▸ hIright hωΛ₂
    obtain ⟨z, hz, hz_eq⟩ := Subalgebra.mem_map.1 hmem
    have hz_eq' : (↑u⁻¹ : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]) * z * u = ω := by
      simpa [PaperLib.Units.conjAlgEquiv_apply] using hz_eq
    have : z = (u : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]) * ω * (↑u⁻¹ : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]) := by
      rw [← hz_eq']; simp [mul_assoc]
    exact this ▸ hz
  obtain ⟨a, b, c, d, hz_eq⟩ := hω_conj
  let z : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] := (u : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]) * ω * ↑u⁻¹
  have hz_sq : z ^ 2 + z + 1 = 0 := by
    have hmul : z ^ 2 = (u : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]) * (ω ^ 2) * ↑u⁻¹ := by
      simp only [z, sq, mul_assoc, Units.inv_mul_cancel_left]
    calc z ^ 2 + z + 1
        = (u : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]) * (ω ^ 2 + ω + 1) * ↑u⁻¹ := by
          simp only [hmul, z, mul_add, add_mul, mul_one, Units.mul_inv]
      _ = 0 := by rw [hω_sq, mul_zero, zero_mul]
  have hre0 : z.re ^ 2 - z.imI ^ 2 - 11 * z.imJ ^ 2 - 11 * z.imK ^ 2 + z.re + 1 = 0 := by
    have h0 := congrArg _root_.QuaternionAlgebra.re hz_sq
    simp only [sq, _root_.QuaternionAlgebra.re_add, _root_.QuaternionAlgebra.re_mul,
      _root_.QuaternionAlgebra.re_one, _root_.QuaternionAlgebra.re_zero] at h0
    linarith
  have himI0 : (2 * z.re + 1) * z.imI = 0 := by
    have h0 := congrArg _root_.QuaternionAlgebra.imI hz_sq
    simp only [sq, _root_.QuaternionAlgebra.imI_add, _root_.QuaternionAlgebra.imI_mul,
      _root_.QuaternionAlgebra.imI_one, _root_.QuaternionAlgebra.imI_zero] at h0
    linarith
  have himJ0 : (2 * z.re + 1) * z.imJ = 0 := by
    have h0 := congrArg _root_.QuaternionAlgebra.imJ hz_sq
    simp only [sq, _root_.QuaternionAlgebra.imJ_add, _root_.QuaternionAlgebra.imJ_mul,
      _root_.QuaternionAlgebra.imJ_one, _root_.QuaternionAlgebra.imJ_zero] at h0
    linarith
  have himK0 : (2 * z.re + 1) * z.imK = 0 := by
    have h0 := congrArg _root_.QuaternionAlgebra.imK hz_sq
    simp only [sq, _root_.QuaternionAlgebra.imK_add, _root_.QuaternionAlgebra.imK_mul,
      _root_.QuaternionAlgebra.imK_one, _root_.QuaternionAlgebra.imK_zero] at h0
    linarith
  have h2re1 : 2 * z.re + 1 = 0 := by
    by_contra hne
    have hi : z.imI = 0 := (mul_eq_zero.1 himI0).resolve_left hne
    have hj : z.imJ = 0 := (mul_eq_zero.1 himJ0).resolve_left hne
    have hk : z.imK = 0 := (mul_eq_zero.1 himK0).resolve_left hne
    rw [hi, hj, hk] at hre0; nlinarith [sq_nonneg (2 * z.re + 1)]
  have hnorm3 : (2 * b + d) ^ 2 + 11 * c ^ 2 + 11 * d ^ 2 = 3 := by
    have hq : ((2 * b + d : ℤ) : ℚ) ^ 2 + 11 * (c : ℚ) ^ 2 + 11 * (d : ℚ) ^ 2 = 3 := by
      rw [congrArg _root_.QuaternionAlgebra.imI hz_eq,
        congrArg _root_.QuaternionAlgebra.imJ hz_eq,
        congrArg _root_.QuaternionAlgebra.imK hz_eq] at hre0
      have hre_val : z.re = -(1 / 2) := by linarith
      rw [hre_val] at hre0; push_cast; linarith
    exact_mod_cast hq
  have hc0 : c = 0 := by nlinarith [sq_nonneg (2 * b + d), sq_nonneg d]
  have ha_eq : 2 * a + 1 = 0 := by
    have hz_re := congrArg _root_.QuaternionAlgebra.re hz_eq
    dsimp only at hz_re
    have : 2 * ((a : ℚ) + (c : ℚ) / 2) + 1 = 0 := by linarith
    rw [hc0] at this; exact_mod_cast (by linarith : (2 * (a : ℚ) + 1 : ℚ) = 0)
  omega

end PaperLib.IntegralOrder
