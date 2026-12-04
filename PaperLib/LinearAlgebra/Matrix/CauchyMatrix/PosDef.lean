module

public import PaperLib.LinearAlgebra.Matrix.CauchyMatrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Positive Definiteness of Symmetric Real Cauchy Matrices

This module proves that every symmetric real Cauchy matrix `PaperLib.Matrix.cauchy x x` with
strictly positive nodes `x : ι → ℝ` is positive semidefinite (`PaperLib.Matrix.cauchy_posSemidef`),
and is strictly positive definite whenever `x` is injective (`PaperLib.Matrix.cauchy_posDef`), with
no finiteness restriction on `ι`.

The finite injective case `PaperLib.Matrix.cauchy_posDef_fin` follows immediately from Cauchy's
determinant positivity theorem (`PaperLib.Matrix.det_cauchy_pos`) and Sylvester's
leading-principal-minor criterion (`Matrix.IsHermitian.posDef_iff_leadingPrincipalMinor_pos`).
Arbitrary index types follow by restricting finitely supported test vectors to their finite
supports (and, in the semidefinite case, factoring through the finite image of `x`). All proofs use
only standard Lean axioms.

## Main results

* `PaperLib.Matrix.cauchy_posDef_fin`, `PaperLib.Matrix.cauchy_posDef`,
  `PaperLib.Matrix.cauchy_posDef_of_strictMono`
* `PaperLib.Matrix.cauchy_posSemidef`
* `PaperLib.Matrix.exists_cauchy_posDef_finTwo`,
  `PaperLib.Matrix.exists_cauchy_posSemidef_not_posDef_finTwo`,
  `PaperLib.Matrix.exists_cauchy_not_posSemidef_finTwo`

## References

* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007,
  doi:10.1515/9781400827787.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* M. Fiedler, *Notes on Hilbert and Cauchy matrices*, Linear Algebra and its Applications, 2009,
  doi:10.1016/j.laa.2009.08.014.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Positive definiteness and positive semidefiniteness of Cauchy matrices -/

section Positivity

/-- **Positive definiteness of finite symmetric Cauchy matrices**: for `x : Fin n → ℝ` strictly
positive and injective, `PaperLib.Matrix.cauchy x x` is positive definite. -/
theorem cauchy_posDef_fin {n : ℕ} {x : Fin n → ℝ} (hpos : ∀ i : Fin n, 0 < x i)
    (hinj : Function.Injective x) :
    (cauchy x x).PosDef := by
  rw [(cauchy_isHermitian x).posDef_iff_leadingPrincipalMinor_pos]
  intro p hp
  have hsub : (cauchy x x).leadingPrincipalSubmatrix hp =
      cauchy (x ∘ Fin.castLE hp) (x ∘ Fin.castLE hp) := rfl
  rw [leadingPrincipalMinor_def, hsub]
  exact det_cauchy_pos (fun i ↦ hpos (Fin.castLE hp i)) (hinj.comp (Fin.castLE_injective hp))

/-- **Positive definiteness of symmetric real Cauchy matrices**: for any index type `ι` and any
strictly positive injective family `x : ι → ℝ`, `PaperLib.Matrix.cauchy x x` is positive
definite. -/
theorem cauchy_posDef {ι : Type*} {x : ι → ℝ} (hpos : ∀ i : ι, 0 < x i)
    (hinj : Function.Injective x) :
    (cauchy x x).PosDef := by
  classical
  refine ⟨cauchy_isHermitian x, fun v hv ↦ ?_⟩
  let e : Fin v.support.card ≃ v.support := v.support.equivFin.symm
  let f : Fin v.support.card → ι := fun k ↦ (e k : ι)
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfin : (cauchy (x ∘ f) (x ∘ f)).PosDef :=
    cauchy_posDef_fin (fun k ↦ hpos (f k)) (hinj.comp hf_inj)
  let w : Fin v.support.card → ℝ := fun k ↦ v (f k)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv
    ext a
    by_cases ha : a ∈ v.support
    · have := congrFun hw0 (e.symm ⟨a, ha⟩)
      simpa [w, f] using this
    · exact Finsupp.notMem_support_iff.mp ha
  have hquad := hfin.dotProduct_mulVec_pos hw_ne
  have hsum_eq : v.sum (fun i vi ↦ v.sum fun j vj ↦ star vi * cauchy x x i j * vj) =
      star w ⬝ᵥ (cauchy (x ∘ f) (x ∘ f)) *ᵥ w := by
    simp only [Finsupp.sum, dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    have hs₁ (g : ι → ℝ) : ∑ i ∈ v.support, g i = ∑ k : Fin v.support.card, g (f k) := by
      rw [← Finset.sum_coe_sort v.support g]
      exact (Fintype.sum_equiv e (fun k ↦ g (f k)) (fun s ↦ g s.1) fun _ ↦ rfl).symm
    rw [hs₁]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hs₁]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [w, cauchy_apply]
    ring
  simpa only [hsum_eq] using hquad

/-- Positive definiteness of a symmetric real Cauchy matrix with strictly monotone positive nodes
on any linearly ordered index type. -/
theorem cauchy_posDef_of_strictMono {ι : Type*} [LinearOrder ι] {x : ι → ℝ}
    (hpos : ∀ i : ι, 0 < x i) (hx : StrictMono x) :
    (cauchy x x).PosDef :=
  cauchy_posDef hpos hx.injective

/-- **Positive semidefiniteness of symmetric real Cauchy matrices**: for any index type `ι` and
any strictly positive family `x : ι → ℝ` (allowing repeated nodes), `PaperLib.Matrix.cauchy x x` is
positive semidefinite. -/
theorem cauchy_posSemidef {ι : Type*} {x : ι → ℝ} (hpos : ∀ i : ι, 0 < x i) :
    (cauchy x x).PosSemidef := by
  classical
  refine TauCeti.posSemidef_of_support_posSemidef (fun i j ↦ cauchy x x i j)
    (cauchy_isHermitian x) fun v ↦ ?_
  let S : Finset ℝ := v.support.image x
  have hS_pd : (cauchy (Subtype.val : S → ℝ) Subtype.val).PosDef :=
    cauchy_posDef (fun y ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.2
      exact hi ▸ hpos i) Subtype.val_injective
  let mapS : v.support → S := fun i ↦ ⟨x i.1, Finset.mem_image_of_mem x i.2⟩
  have hsub : (_root_.Matrix.of fun i j : v.support ↦ cauchy x x i.1 j.1) =
      (cauchy (Subtype.val : S → ℝ) Subtype.val).submatrix mapS mapS := rfl
  rw [hsub]
  exact hS_pd.posSemidef.submatrix mapS

end Positivity

/-! ### 2. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active `Fin 2` witness: `cauchy ![1, 2] ![1, 2]` is positive definite over `ℝ`. -/
theorem exists_cauchy_posDef_finTwo :
    (cauchy ![(1 : ℝ), 2] ![1, 2]).PosDef :=
  cauchy_posDef_fin (fun i ↦ by fin_cases i <;> norm_num) (fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp at h ⊢)

/-- Sharpness witness for injectivity: `cauchy ![1, 1] ![1, 1]` is positive semidefinite over `ℝ`
but not positive definite (`v = ![1, -1]` is a nonzero null vector). -/
theorem exists_cauchy_posSemidef_not_posDef_finTwo :
    (cauchy ![(1 : ℝ), 1] ![1, 1]).PosSemidef ∧ ¬ (cauchy ![(1 : ℝ), 1] ![1, 1]).PosDef := by
  refine ⟨cauchy_posSemidef (fun i ↦ by fin_cases i <;> norm_num), fun hpd ↦ ?_⟩
  let v : Fin 2 → ℝ := ![1, -1]
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v] at this
  have hpos := hpd.dotProduct_mulVec_pos hv
  have hzero : star v ⬝ᵥ (cauchy ![(1 : ℝ), 1] ![1, 1]) *ᵥ v = 0 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      cauchy_apply, v, cons_val_zero, cons_val_one]
    norm_num
  linarith

/-- Sharpness witness for node positivity: `cauchy ![-1, 2] ![-1, 2]` is neither positive
semidefinite nor positive definite over `ℝ` because its `(0, 0)` diagonal entry is `-1 / 2`. -/
theorem exists_cauchy_not_posSemidef_finTwo :
    ¬ (cauchy ![(-1 : ℝ), 2] ![-1, 2]).PosSemidef ∧
      ¬ (cauchy ![(-1 : ℝ), 2] ![-1, 2]).PosDef := by
  have hnot_psd : ¬ (cauchy ![(-1 : ℝ), 2] ![-1, 2]).PosSemidef := by
    intro hpsd
    have hdiag := hpsd.diag_nonneg (i := 0)
    rw [cauchy_apply] at hdiag
    norm_num at hdiag
  exact ⟨hnot_psd, fun hpd ↦ hnot_psd hpd.posSemidef⟩

end Witnesses

end PaperLib.Matrix
