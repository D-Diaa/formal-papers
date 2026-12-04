/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.MvPolynomial.RealStability.WeylStability
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finset.Powerset

/-!
# Determinantal Real Stability and Mixed Rank-One Characteristic Polynomials

This module establishes the real stability of positive-semidefinite linear matrix pencils,
rank-one matrix determinant and differential-operator identities, and the real-rootedness of
Bernoulli-mixed rank-one determinantal characteristic polynomials, proved entirely under standard
Lean axioms.

## Main results

* `PaperLib.Matrix.PosSemidef.isRealStable_det_sum_smul`: for real symmetric positive-semidefinite
  matrices `A : σ → Matrix n n ℝ`, `(∑ j, X j • (A j).map C).det` is real-stable.
* `PaperLib.Matrix.det_one_add_vecMulVec`, `PaperLib.Matrix.det_add_smul_vecMulVec_of_isUnit`,
  `PaperLib.Matrix.derivative_det_add_X_smul_vecMulVec_of_isUnit`: rank-one determinant and Jacobi
  derivative identities.
* `PaperLib.Matrix.aeval_zero_one_add_pderiv_det_add_vecMulVec`: first-order differential
  evaluation identity for pairs of rank-one perturbations.
* `PaperLib.Matrix.monic_sum_bernoulli_det_add_vecMulVec`,
  `PaperLib.Matrix.degree_sum_bernoulli_det_add_vecMulVec`,
  `PaperLib.Matrix.PosSemidef.splits_sum_bernoulli_det_add_vecMulVec`: monicity, degree, and
  real-rootedness of Bernoulli-mixed rank-one determinantal characteristic polynomials.

## References

* A. Marcus, D. Spielman, and N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison-Singer problem*, Annals of Mathematics 182 (2015), 327--350,
  `doi:10.4007/annals.2015.182.1.8`.
* J. Borcea and P. Brändén, *The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving
  stability*, Inventiones Mathematicae 177 (2009), no. 3, 541--569,
  `doi:10.1007/s00222-009-0189-3`.
* D. G. Wagner, *Multivariate stable polynomials: theory and applications*, Bulletin of the
  American Mathematical Society 48 (2010), no. 1, 53--84, `doi:10.1090/s0273-0979-2010-01321-5`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  `doi:10.1093/oso/9780198534938.001.0001`.
* M. Marden, *Geometry of Polynomials*, American Mathematical Society, 1949,
  `doi:10.1090/surv/003`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Real Stability of Positive Semidefinite Matrix Pencils -/

section Pencils

/-- **Real Stability of Positive Semidefinite Matrix Pencils**: if `A : σ → Matrix n n ℝ` is a
family of real positive semidefinite matrices on a finite index type `n`, then the multivariate
determinantal polynomial `(∑ j : σ, X j • (A j).map C).det` is real-stable. -/
theorem PosSemidef.isRealStable_det_sum_smul {n σ : Type*} [Fintype n] [DecidableEq n]
    [Fintype σ] {A : σ → _root_.Matrix n n ℝ} (hA : ∀ j, (A j).PosSemidef) :
    (∑ j : σ,
      (_root_.MvPolynomial.X j : _root_.MvPolynomial σ ℝ) •
        (A j).map (_root_.MvPolynomial.C : ℝ →+* _root_.MvPolynomial σ ℝ)).det.IsRealStable := by
  let cR : ℝ →+* _root_.MvPolynomial σ ℝ := _root_.MvPolynomial.C
  let M : _root_.Matrix n n (_root_.MvPolynomial σ ℝ) :=
    ∑ j : σ, (_root_.MvPolynomial.X j : _root_.MvPolynomial σ ℝ) • (A j).map cR
  let P : _root_.MvPolynomial σ ℝ := M.det
  by_cases hP0 : P = 0
  · exact Or.inl hP0
  · refine Or.inr fun z₀ hz₀ h0 ↦ hP0 ?_
    have hmat_z0 : M.map (_root_.MvPolynomial.aeval z₀).toRingHom =
        ∑ j : σ, z₀ j • (A j).map (algebraMap ℝ ℂ) := by
      refine _root_.Matrix.ext fun i k ↦ ?_
      simp only [M, cR, _root_.Matrix.map_apply, _root_.Matrix.sum_apply,
        _root_.Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _root_.MvPolynomial.aeval z₀ (_root_.MvPolynomial.X j) *
        _root_.MvPolynomial.aeval z₀ (_root_.MvPolynomial.C (A j i k)) = _
      rw [_root_.MvPolynomial.aeval_X, _root_.MvPolynomial.aeval_C]
    have hdet_z0 : (∑ j : σ, z₀ j • (A j).map (algebraMap ℝ ℂ)).det = 0 := by
      rw [← hmat_z0, ← show _root_.MvPolynomial.aeval z₀ M.det =
        (M.map (_root_.MvPolynomial.aeval z₀).toRingHom).det from
        (_root_.MvPolynomial.aeval z₀).toRingHom.map_det M]
      exact h0
    obtain ⟨v, hv_ne, hv_ker⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hdet_z0
    let x : n → ℝ := fun i ↦ (v i).re
    let y : n → ℝ := fun i ↦ (v i).im
    have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! hxy0
      apply hv_ne
      ext i
      exact Complex.ext (by simpa [x] using congrFun hxy0.1 i)
        (by simpa [y] using congrFun hxy0.2 i)
    have hquad_real : ∀ j : σ,
        star v ⬝ᵥ ((A j).map (algebraMap ℝ ℂ) *ᵥ v) =
          ((x ⬝ᵥ (A j *ᵥ x) + y ⬝ᵥ (A j *ᵥ y) : ℝ) : ℂ) := fun j ↦ by
      have hsymm : ∀ i k : n, A j k i = A j i k := fun i k ↦ by
        have := congrFun (congrFun (hA j).isHermitian i) k
        simpa [conjTranspose_apply] using this
      have hexp_C : star v ⬝ᵥ ((A j).map (algebraMap ℝ ℂ) *ᵥ v) =
          ∑ i : n, ∑ k : n, star (v i) * (A j i k : ℂ) * v k := by
        simp only [dotProduct, mulVec, _root_.Matrix.map_apply, Complex.coe_algebraMap,
          Finset.mul_sum,
          Pi.star_apply, mul_assoc]
      have hexp_R : x ⬝ᵥ (A j *ᵥ x) + y ⬝ᵥ (A j *ᵥ y) =
          ∑ i : n, ∑ k : n, (x i * A j i k * x k + y i * A j i k * y k) := by
        simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, mul_assoc]
      have hv_split : ∀ i : n, v i = (x i : ℂ) + Complex.I * (y i : ℂ) := fun i ↦ by
        simp [x, y, mul_comm Complex.I]
      have hstar_split : ∀ i : n, star (v i) = (x i : ℂ) - Complex.I * (y i : ℂ) := fun i ↦ by
        rw [Complex.star_def, hv_split i, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_ofReal, Complex.conj_I]
        ring
      have hterm : ∀ i k : n,
          star (v i) * (A j i k : ℂ) * v k =
            ((x i * A j i k * x k + y i * A j i k * y k : ℝ) : ℂ) +
              Complex.I * ((x i * A j i k * y k - y i * A j i k * x k : ℝ) : ℂ) := fun i k ↦ by
        rw [hstar_split i, hv_split k]
        push_cast
        calc ((x i : ℂ) - Complex.I * (y i : ℂ)) * (A j i k : ℂ) *
              ((x k : ℂ) + Complex.I * (y k : ℂ))
            = (x i : ℂ) * (A j i k : ℂ) * (x k : ℂ) -
                Complex.I ^ 2 * ((y i : ℂ) * (A j i k : ℂ) * (y k : ℂ)) +
              Complex.I * ((x i : ℂ) * (A j i k : ℂ) * (y k : ℂ) -
                (y i : ℂ) * (A j i k : ℂ) * (x k : ℂ)) := by ring
          _ = _ := by rw [Complex.I_sq]; ring
      have hskew0 : (∑ i : n, ∑ k : n, (x i * A j i k * y k - y i * A j i k * x k)) = 0 := by
        simp only [Finset.sum_sub_distrib, sub_eq_zero]
        conv_rhs =>
          rw [Finset.sum_comm]
          arg 2; ext k; arg 2; ext i
          rw [hsymm k i]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp_C, hexp_R]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hskewC : (∑ x_1 : n, ∑ x_2 : n,
          ((x x_1 * A j x_1 x_2 * y x_2 - y x_1 * A j x_1 x_2 * x x_2 : ℝ) : ℂ)) = 0 := by
        exact_mod_cast hskew0
      rw [hskewC, mul_zero, add_zero]
      push_cast; simp_rw [Finset.sum_add_distrib]
    have hsum_quad : ∑ j : σ, z₀ j * ((x ⬝ᵥ (A j *ᵥ x) + y ⬝ᵥ (A j *ᵥ y) : ℝ) : ℂ) = 0 := by
      have h0_dot : star v ⬝ᵥ ((∑ j : σ, z₀ j • (A j).map (algebraMap ℝ ℂ)) *ᵥ v) = 0 := by
        rw [hv_ker, dotProduct_zero]
      have hlin : (∑ j : σ, z₀ j • (A j).map (algebraMap ℝ ℂ)) *ᵥ v =
          ∑ j : σ, z₀ j • ((A j).map (algebraMap ℝ ℂ) *ᵥ v) := by
        ext i
        simp only [mulVec, dotProduct, _root_.Matrix.sum_apply, _root_.Matrix.smul_apply,
          Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hlin, dotProduct_sum] at h0_dot
      rw [← h0_dot]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, hquad_real j]
    have hq_nn : ∀ j : σ, 0 ≤ x ⬝ᵥ (A j *ᵥ x) ∧ 0 ≤ y ⬝ᵥ (A j *ᵥ y) := fun j ↦
      ⟨by simpa using (hA j).dotProduct_mulVec_nonneg x,
       by simpa using (hA j).dotProduct_mulVec_nonneg y⟩
    have him_sum : ∑ j : σ, (z₀ j).im * (x ⬝ᵥ (A j *ᵥ x) + y ⬝ᵥ (A j *ᵥ y)) = 0 := by
      have := congrArg Complex.im hsum_quad
      simpa [Complex.im_sum] using this
    have hall_q0 : ∀ j : σ, x ⬝ᵥ (A j *ᵥ x) = 0 ∧ y ⬝ᵥ (A j *ᵥ y) = 0 := fun j ↦ by
      have hterm_nn : ∀ k ∈ (Finset.univ : Finset σ),
          0 ≤ (z₀ k).im * (x ⬝ᵥ (A k *ᵥ x) + y ⬝ᵥ (A k *ᵥ y)) := fun k _ ↦
        mul_nonneg (hz₀ k).le (add_nonneg (hq_nn k).1 (hq_nn k).2)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp him_sum j (Finset.mem_univ j)
      have hsum0 : x ⬝ᵥ (A j *ᵥ x) + y ⬝ᵥ (A j *ᵥ y) = 0 :=
        (mul_eq_zero.mp hj0).resolve_left (hz₀ j).ne'
      have h1 := (hq_nn j).1
      have h2 := (hq_nn j).2
      exact ⟨by linarith, by linarith⟩
    have hAx0 : ∀ j : σ, A j *ᵥ x = 0 := fun j ↦
      (hA j).dotProduct_mulVec_zero_iff.mp (by simpa using (hall_q0 j).1)
    have hAy0 : ∀ j : σ, A j *ᵥ y = 0 := fun j ↦
      (hA j).dotProduct_mulVec_zero_iff.mp (by simpa using (hall_q0 j).2)
    obtain ⟨w, hw_ne, hw_ker⟩ : ∃ w : n → ℝ, w ≠ 0 ∧ ∀ j : σ, A j *ᵥ w = 0 := by
      rcases hxy_ne with hx | hy
      · exact ⟨x, hx, hAx0⟩
      · exact ⟨y, hy, hAy0⟩
    refine _root_.MvPolynomial.funext fun r ↦ ?_
    have hev_r : _root_.MvPolynomial.eval r P = (∑ j : σ, r j • A j).det := by
      dsimp only [P, M, cR]
      rw [show _root_.MvPolynomial.eval r _ =
          (_root_.Matrix.map _ (_root_.MvPolynomial.eval r)).det from
        (_root_.MvPolynomial.eval r).map_det _]
      congr 1
      refine _root_.Matrix.ext fun i k ↦ ?_
      simp [_root_.Matrix.sum_apply]
    rw [hev_r]
    refine _root_.Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, ?_⟩
    ext i
    have hlin_r : ((∑ j : σ, r j • A j) *ᵥ w) i = ∑ j : σ, r j * (A j *ᵥ w) i := by
      simp only [mulVec, dotProduct, _root_.Matrix.sum_apply, _root_.Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hlin_r]
    simp [hw_ker]

end Pencils

/-! ### 2. Rank-One Determinantal Linearity and Differential Identities -/

section RankOneDeterminant

/-- Over any commutative ring `R`, `(1 + vecMulVec u v).det = 1 + v ⬝ᵥ u`. -/
theorem det_one_add_vecMulVec {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (u v : n → R) :
    ((1 : _root_.Matrix n n R) + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  let colOne (j₀ : n) : _root_.Matrix n n R :=
    _root_.Matrix.of fun i j ↦ if j = j₀ then u i else (1 : _root_.Matrix n n R) i j
  have hdet_colOne : ∀ j₀ : n, (colOne j₀).det = u j₀ := fun j₀ ↦ by
    rw [_root_.Matrix.det_apply']
    rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
        id_eq]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have herase : (∏ j ∈ Finset.univ.erase j₀, colOne j₀ j j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          simp [colOne, hne]
      rw [herase, mul_one]
      simp [colOne]
    · intro σ _ hσ1
      have hex_ne : ∃ k : n, k ≠ j₀ ∧ σ k ≠ k := by
        by_contra! hall
        apply hσ1
        ext k
        by_cases hk : k = j₀
        · subst hk
          simp only [Equiv.Perm.coe_one, id_eq]
          by_contra hne_j0
          have hfix := hall (σ k) hne_j0
          exact hne_j0 (σ.injective hfix)
        · exact hall k hk
      obtain ⟨k, hkj₀, hσk⟩ := hex_ne
      have h0 : (∏ i : n, colOne j₀ (σ i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k)
          (by simp [colOne, hkj₀, _root_.Matrix.one_apply, hσk])
      rw [h0, mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [_root_.Matrix.det_apply']
  have hprod_perm : ∀ σ : Equiv.Perm n,
      (∏ j : n, ((1 : _root_.Matrix n n R) + vecMulVec u v) (σ j) j) =
        ∑ S ∈ (Finset.univ : Finset n).powerset,
          (∏ j ∈ S, v j) * ∏ j : n,
            (if j ∈ S then u (σ j) else (1 : _root_.Matrix n n R) (σ j) j) := fun σ ↦ by
    have h1 : (∏ j : n, ((1 : _root_.Matrix n n R) + vecMulVec u v) (σ j) j) =
        ∏ j ∈ (Finset.univ : Finset n), (u (σ j) * v j + (1 : _root_.Matrix n n R) (σ j) j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [_root_.Matrix.add_apply, vecMulVec_apply]; ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← Finset.prod_sdiff (Finset.subset_univ S)]
    have hs1 : (∏ j ∈ S, (if j ∈ S then u (σ j) else (1 : _root_.Matrix n n R) (σ j) j)) =
        ∏ j ∈ S, u (σ j) := Finset.prod_congr rfl fun j hj ↦ by simp [hj]
    have hs2 : (∏ j ∈ Finset.univ \ S,
        (if j ∈ S then u (σ j) else (1 : _root_.Matrix n n R) (σ j) j)) =
        ∏ j ∈ Finset.univ \ S, (1 : _root_.Matrix n n R) (σ j) j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
    rw [hs1, hs2]; ring
  simp_rw [hprod_perm, Finset.mul_sum]
  rw [Finset.sum_comm]
  let colS (S : Finset n) : _root_.Matrix n n R :=
    _root_.Matrix.of fun i j ↦ if j ∈ S then u i else (1 : _root_.Matrix n n R) i j
  have hsum_det : (∑ S ∈ (Finset.univ : Finset n).powerset,
      ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : R) * ((∏ j ∈ S, v j) * ∏ j : n, colS S (σ j) j)) =
      ∑ S ∈ (Finset.univ : Finset n).powerset, (∏ j ∈ S, v j) * (colS S).det := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [_root_.Matrix.det_apply', Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  change (∑ S ∈ (Finset.univ : Finset n).powerset,
      ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : R) * ((∏ j ∈ S, v j) * ∏ j : n, colS S (σ j) j)) = _
  rw [hsum_det]
  have hle1 : (∑ S ∈ (Finset.univ : Finset n).powerset, (∏ j ∈ S, v j) * (colS S).det) =
      ∑ S ∈ (Finset.univ : Finset n).powerset.filter (fun S ↦ S.card ≤ 1),
        (∏ j ∈ S, v j) * (colS S).det := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot ↦ ?_).symm
    have hgt1 : 1 < S.card := by
      by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hS, Nat.not_lt.mp hle⟩)
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt1
    rw [_root_.Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [colS, hj₁, hj₂]), mul_zero]
  rw [hle1]
  have hpart : (Finset.univ : Finset n).powerset.filter (fun S ↦ S.card ≤ 1) =
      insert ∅ ((Finset.univ : Finset n).image fun j : n ↦ ({j} : Finset n)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_insert, Finset.mem_image, Finset.mem_univ]
    constructor
    · intro hcard
      by_cases h0 : S.card = 0
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · have h1 : S.card = 1 := by omega
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
        exact Or.inr ⟨j, hj.symm⟩
    · rintro (rfl | ⟨j, rfl⟩) <;> simp
  have hemp_not : (∅ : Finset n) ∉
      (Finset.univ : Finset n).image (fun j : n ↦ ({j} : Finset n)) := by simp
  rw [hpart, Finset.sum_insert hemp_not,
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ Finset.singleton_injective h)]
  have hcol_emp : colS ∅ = 1 := by ext i j; simp [colS]
  simp only [Finset.prod_empty, one_mul, hcol_emp, det_one, Finset.prod_singleton, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  have hcol_sing : colS {j₀} = colOne j₀ := by ext i j; simp [colS, colOne]
  rw [hcol_sing, hdet_colOne j₀]

/-- **Scaled Rank-One Matrix Determinant Identity**: for any invertible
matrix `A : Matrix n n R` over a commutative ring `R`, vectors `u, v : n → R`, and scalar `t : R`,
`(A + t • vecMulVec u v).det = A.det * (1 + t * (v ⬝ᵥ (A⁻¹ *ᵥ u)))`. -/
theorem det_add_smul_vecMulVec_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : _root_.Matrix n n R} (hA : IsUnit A) (u v : n → R) (t : R) :
    (A + t • vecMulVec u v).det = A.det * (1 + t * (v ⬝ᵥ (A⁻¹ *ᵥ u))) := by
  have hdet_u : IsUnit A.det := (_root_.Matrix.isUnit_iff_isUnit_det A).mp hA
  have hfac : A + t • vecMulVec u v = A * (1 + vecMulVec (t • (A⁻¹ *ᵥ u)) v) := by
    rw [mul_add, _root_.Matrix.mul_one]
    congr 1
    have hmul_vec : A * vecMulVec (t • (A⁻¹ *ᵥ u)) v = vecMulVec (A *ᵥ (t • (A⁻¹ *ᵥ u))) v := by
      ext i j
      simp only [_root_.Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul_vec, mulVec_smul, mulVec_mulVec, _root_.Matrix.mul_nonsing_inv A hdet_u, one_mulVec]
    ext i j; simp [vecMulVec_apply, smul_eq_mul, mul_assoc]
  rw [hfac, _root_.Matrix.det_mul, det_one_add_vecMulVec, dotProduct_smul, smul_eq_mul]

/-- **Jacobi's Rank-One Determinant Derivative Formula**: for an invertible matrix
`A : Matrix n n R`, the formal derivative with respect to `X` of `det(A + X • u vᵀ)` equals the
constant polynomial `C (A.det * (v ⬝ᵥ (A⁻¹ *ᵥ u)))`. -/
theorem derivative_det_add_X_smul_vecMulVec_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : _root_.Matrix n n R} (hA : IsUnit A) (u v : n → R) :
    _root_.Polynomial.derivative
      (A.map _root_.Polynomial.C +
        (_root_.Polynomial.X : _root_.Polynomial R) • (vecMulVec u v).map _root_.Polynomial.C).det =
      _root_.Polynomial.C (A.det * (v ⬝ᵥ (A⁻¹ *ᵥ u))) := by
  have hdet_poly :
      (A.map _root_.Polynomial.C +
        (_root_.Polynomial.X : _root_.Polynomial R) • (vecMulVec u v).map _root_.Polynomial.C).det =
      _root_.Polynomial.C A.det +
        _root_.Polynomial.X * _root_.Polynomial.C (A.det * (v ⬝ᵥ (A⁻¹ *ᵥ u))) := by
    have hsmul : (vecMulVec u v).map (_root_.Polynomial.C : R →+* _root_.Polynomial R) =
        vecMulVec (fun i ↦ _root_.Polynomial.C (u i)) (fun j ↦ _root_.Polynomial.C (v j)) := by
      ext i j; simp [vecMulVec_apply]
    have hone : A.map _root_.Polynomial.C + vecMulVec (fun i ↦ _root_.Polynomial.C (u i))
        (fun j ↦ _root_.Polynomial.C (v j)) = (A + vecMulVec u v).map _root_.Polynomial.C := by
      ext i j; simp [vecMulVec_apply]
    have hC1 : (A.map (_root_.Polynomial.C : R →+* _root_.Polynomial R)).det =
        _root_.Polynomial.C A.det :=
      ((_root_.Polynomial.C : R →+* _root_.Polynomial R).map_det A).symm
    have hC2 : ((A + vecMulVec u v).map (_root_.Polynomial.C : R →+* _root_.Polynomial R)).det =
        _root_.Polynomial.C (A + vecMulVec u v).det :=
      ((_root_.Polynomial.C : R →+* _root_.Polynomial R).map_det (A + vecMulVec u v)).symm
    rw [hsmul, det_add_smul_vecMulVec, hone, hC1, hC2]
    have h1 := det_add_smul_vecMulVec_of_isUnit hA u v 1
    rw [one_smul, one_mul, mul_add, mul_one] at h1
    have hsub : (A + vecMulVec u v).det - A.det = A.det * (v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
      linear_combination h1
    rw [← map_sub, hsub]
  rw [hdet_poly, _root_.Polynomial.derivative_add, _root_.Polynomial.derivative_C, zero_add,
    _root_.Polynomial.derivative_mul, _root_.Polynomial.derivative_X,
    _root_.Polynomial.derivative_C,
    one_mul, mul_zero, add_zero]

/-- **Unconditional Rank-One Determinantal Differential Identity**: for any
`B : Matrix n n (MvPolynomial σ R)` over a commutative ring `R` whose entries are annihilated by
`∂_u` and `∂_v` and fixed by `X_u ↦ 0, X_v ↦ 0` (with `u ≠ v`), applying
`1 + p • ∂_u + (1 - p) • ∂_v` to `det(B + X_u • a₁ a₂ᵀ + X_v • b₁ b₂ᵀ)` and setting `X_u = X_v = 0`
produces `p • det(B + a₁ a₂ᵀ) + (1 - p) • det(B + b₁ b₂ᵀ)`. -/
theorem aeval_zero_one_add_pderiv_det_add_vecMulVec {n σ R : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq σ] [CommRing R] {u v : σ} (huv : u ≠ v)
    (B : _root_.Matrix n n (_root_.MvPolynomial σ R))
    (hB_pd_u : ∀ i j, _root_.MvPolynomial.pderiv u (B i j) = 0)
    (hB_pd_v : ∀ i j, _root_.MvPolynomial.pderiv v (B i j) = 0)
    (hB_ev : ∀ i j,
      _root_.MvPolynomial.aeval
        (Function.update (Function.update _root_.MvPolynomial.X u 0) v 0) (B i j) =
        B i j)
    (a₁ a₂ b₁ b₂ : n → R) (p : R) :
    let Q := (B + (_root_.MvPolynomial.X u : _root_.MvPolynomial σ R) •
        (vecMulVec a₁ a₂).map _root_.MvPolynomial.C +
      (_root_.MvPolynomial.X v : _root_.MvPolynomial σ R) •
        (vecMulVec b₁ b₂).map _root_.MvPolynomial.C).det
    _root_.MvPolynomial.aeval (Function.update (Function.update _root_.MvPolynomial.X u 0) v 0)
      (Q + p • _root_.MvPolynomial.pderiv u Q + (1 - p) • _root_.MvPolynomial.pderiv v Q) =
      p • (B + (vecMulVec a₁ a₂).map _root_.MvPolynomial.C).det +
        (1 - p) • (B + (vecMulVec b₁ b₂).map _root_.MvPolynomial.C).det := by
  intro Q
  let A_a : _root_.Matrix n n (_root_.MvPolynomial σ R) :=
    (vecMulVec a₁ a₂).map _root_.MvPolynomial.C
  let A_b : _root_.Matrix n n (_root_.MvPolynomial σ R) :=
    (vecMulVec b₁ b₂).map _root_.MvPolynomial.C
  have hAa_eq : A_a = vecMulVec (fun i ↦ _root_.MvPolynomial.C (a₁ i))
      (fun j ↦ _root_.MvPolynomial.C (a₂ j)) := by ext i j; simp [A_a, vecMulVec_apply]
  have hAb_eq : A_b = vecMulVec (fun i ↦ _root_.MvPolynomial.C (b₁ i))
      (fun j ↦ _root_.MvPolynomial.C (b₂ j)) := by ext i j; simp [A_b, vecMulVec_apply]
  let d₀ := B.det
  let d_a := (B + A_a).det
  let d_b := (B + A_b).det
  let d_ab := (B + A_a + A_b).det
  have hQ_bilin : Q = d₀ + _root_.MvPolynomial.X u * (d_a - d₀) +
      _root_.MvPolynomial.X v * (d_b - d₀) +
      _root_.MvPolynomial.X u * _root_.MvPolynomial.X v * (d_ab - d_a - d_b + d₀) := by
    have h1 : Q = (B + (_root_.MvPolynomial.X u : _root_.MvPolynomial σ R) • A_a).det +
        _root_.MvPolynomial.X v *
          ((B + (_root_.MvPolynomial.X u : _root_.MvPolynomial σ R) • A_a + A_b).det -
          (B + (_root_.MvPolynomial.X u : _root_.MvPolynomial σ R) • A_a).det) := by
      change (B + (_root_.MvPolynomial.X u : _root_.MvPolynomial σ R) • A_a +
        (_root_.MvPolynomial.X v : _root_.MvPolynomial σ R) • A_b).det = _
      rw [hAb_eq, det_add_smul_vecMulVec, ← hAb_eq]
    have h2 : (B + (_root_.MvPolynomial.X u : _root_.MvPolynomial σ R) • A_a).det =
        d₀ + _root_.MvPolynomial.X u * (d_a - d₀) := by
      dsimp only [d₀, d_a]; rw [hAa_eq, det_add_smul_vecMulVec]
    have h3 : (B + (_root_.MvPolynomial.X u : _root_.MvPolynomial σ R) • A_a + A_b).det =
        d_b + _root_.MvPolynomial.X u * (d_ab - d_b) := by
      have hcomm : B + (_root_.MvPolynomial.X u : _root_.MvPolynomial σ R) • A_a + A_b =
          B + A_b + (_root_.MvPolynomial.X u : _root_.MvPolynomial σ R) • A_a := by
        ext i j; simp [add_right_comm]
      have hcomm1 : B + A_b + A_a = B + A_a + A_b := by
        ext i j; simp [add_right_comm]
      dsimp only [d_b, d_ab]
      rw [hcomm, ← hcomm1, hAa_eq, det_add_smul_vecMulVec]
    rw [h1, h2, h3]; ring
  let Z : _root_.MvPolynomial σ R →ₐ[R] _root_.MvPolynomial σ R :=
    _root_.MvPolynomial.aeval (Function.update (Function.update _root_.MvPolynomial.X u 0) v 0)
  let cHom : R →+* _root_.MvPolynomial σ R := _root_.MvPolynomial.C
  have hconst_det : ∀ C_m : _root_.Matrix n n R,
      _root_.MvPolynomial.pderiv u ((B + C_m.map cHom).det) = 0 ∧
      _root_.MvPolynomial.pderiv v ((B + C_m.map cHom).det) = 0 ∧
      Z ((B + C_m.map cHom).det) = (B + C_m.map cHom).det := fun C_m ↦ by
    have hpderiv_prod : ∀ {w : σ},
        (∀ i j, _root_.MvPolynomial.pderiv w (B i j) = 0) →
        ∀ (S : Finset n) (σ_p : Equiv.Perm n),
          _root_.MvPolynomial.pderiv w
            (∏ j ∈ S, (B + C_m.map cHom) (σ_p j) j) = 0 := by
      intro w hw S σ_p
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hjS ih =>
        rw [Finset.prod_insert hjS, _root_.MvPolynomial.pderiv_mul]
        have hj0 : _root_.MvPolynomial.pderiv w ((B + C_m.map cHom) (σ_p j) j) = 0 := by
          simp [cHom, hw]
        rw [hj0, ih, zero_mul, mul_zero, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [_root_.Matrix.det_apply', map_sum]
      refine Finset.sum_eq_zero fun σ_p _ ↦ ?_
      have hcast : (((Equiv.Perm.sign σ_p : ℤ) : _root_.MvPolynomial σ R)) =
          _root_.MvPolynomial.C ((Equiv.Perm.sign σ_p : ℤ) : R) := by simp
      rw [hcast, _root_.MvPolynomial.pderiv_C_mul, hpderiv_prod hB_pd_u Finset.univ σ_p, mul_zero]
    · rw [_root_.Matrix.det_apply', map_sum]
      refine Finset.sum_eq_zero fun σ_p _ ↦ ?_
      have hcast : (((Equiv.Perm.sign σ_p : ℤ) : _root_.MvPolynomial σ R)) =
          _root_.MvPolynomial.C ((Equiv.Perm.sign σ_p : ℤ) : R) := by simp
      rw [hcast, _root_.MvPolynomial.pderiv_C_mul, hpderiv_prod hB_pd_v Finset.univ σ_p, mul_zero]
    · rw [show Z (B + C_m.map cHom).det = ((B + C_m.map cHom).map Z.toRingHom).det from
        Z.toRingHom.map_det _]
      congr 1
      refine _root_.Matrix.ext fun i j ↦ ?_
      simp only [_root_.Matrix.map_apply, _root_.Matrix.add_apply, map_add]
      change Z (B i j) + Z (_root_.MvPolynomial.C (C_m i j)) =
        B i j + _root_.MvPolynomial.C (C_m i j)
      rw [hB_ev i j]
      simp [Z]
  have hd0 := hconst_det 0
  have h0_eq : B + (0 : _root_.Matrix n n R).map cHom = B := by
    refine _root_.Matrix.ext fun i j ↦ ?_; simp [cHom]
  rw [h0_eq] at hd0
  have hda := hconst_det (vecMulVec a₁ a₂)
  have hdb := hconst_det (vecMulVec b₁ b₂)
  have hdab : _root_.MvPolynomial.pderiv u d_ab = 0 ∧
      _root_.MvPolynomial.pderiv v d_ab = 0 ∧ Z d_ab = d_ab := by
    have hmap_add : A_a + A_b = (vecMulVec a₁ a₂ + vecMulVec b₁ b₂).map cHom := by
      refine _root_.Matrix.ext fun i j ↦ ?_; simp [A_a, A_b, cHom]
    simpa [d_ab, add_assoc, hmap_add] using hconst_det (vecMulVec a₁ a₂ + vecMulVec b₁ b₂)
  have hZu : Z (_root_.MvPolynomial.X u) = 0 := by
    dsimp only [Z]
    rw [_root_.MvPolynomial.aeval_X, Function.update_of_ne huv, Function.update_self]
  have hZv : Z (_root_.MvPolynomial.X v) = 0 := by
    dsimp only [Z]; rw [_root_.MvPolynomial.aeval_X, Function.update_self]
  have hd0_u : _root_.MvPolynomial.pderiv u d₀ = 0 := hd0.1
  have hd0_v : _root_.MvPolynomial.pderiv v d₀ = 0 := hd0.2.1
  have hd0_Z : Z d₀ = d₀ := hd0.2.2
  have hda_u : _root_.MvPolynomial.pderiv u d_a = 0 := hda.1
  have hda_v : _root_.MvPolynomial.pderiv v d_a = 0 := hda.2.1
  have hda_Z : Z d_a = d_a := hda.2.2
  have hdb_u : _root_.MvPolynomial.pderiv u d_b = 0 := hdb.1
  have hdb_v : _root_.MvPolynomial.pderiv v d_b = 0 := hdb.2.1
  have hdb_Z : Z d_b = d_b := hdb.2.2
  have hZQ : Z Q = d₀ := by
    rw [hQ_bilin]; simp only [map_add, map_mul, hZu, hZv, hd0_Z, zero_mul, add_zero]
  have hpdu_Q : Z (_root_.MvPolynomial.pderiv u Q) = d_a - d₀ := by
    rw [hQ_bilin]; simp only [_root_.MvPolynomial.pderiv_mul, _root_.MvPolynomial.pderiv_X_self,
      _root_.MvPolynomial.pderiv_X_of_ne huv.symm, hd0_u, hda_u, hdb_u, hdab.1,
      map_add, map_sub, map_mul, map_zero, map_one, hZv, hd0_Z, hda_Z]
    ring
  have hpdv_Q : Z (_root_.MvPolynomial.pderiv v Q) = d_b - d₀ := by
    rw [hQ_bilin]; simp only [_root_.MvPolynomial.pderiv_mul, _root_.MvPolynomial.pderiv_X_self,
      _root_.MvPolynomial.pderiv_X_of_ne huv, hd0_v, hda_v, hdb_v, hdab.2.1,
      map_add, map_sub, map_mul, map_zero, map_one, hZu, hd0_Z, hdb_Z]
    ring
  change Z (Q + p • _root_.MvPolynomial.pderiv u Q + (1 - p) • _root_.MvPolynomial.pderiv v Q) =
    p • d_a + (1 - p) • d_b
  rw [map_add, map_add, map_smul, map_smul, hZQ, hpdu_Q, hpdv_Q]
  simp only [Algebra.smul_def, map_sub, map_one]
  ring

end RankOneDeterminant

/-! ### 3. Mixed Rank-One Determinantal Real-Rootedness -/

section MixedRankOneRealRoots

private lemma sum_bernoulli_weights {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (p : m → R) :
    ∑ S ∈ (Finset.univ : Finset m).powerset,
      (∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i)) = 1 := by
  have h := (Finset.prod_add p (fun i ↦ 1 - p i) (Finset.univ : Finset m)).symm
  rw [h]
  exact Finset.prod_eq_one fun i _ ↦ by ring

private lemma det_X_smul_one_add_eq_charpoly_neg {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (M : _root_.Matrix n n R) :
    ((_root_.Polynomial.X : _root_.Polynomial R) •
        (1 : _root_.Matrix n n (_root_.Polynomial R)) + M.map _root_.Polynomial.C).det =
      (-M).charpoly := by
  rw [_root_.Matrix.charpoly, _root_.Matrix.charmatrix]
  congr 1; ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma monic_and_natDegree_sum_bernoulli {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : _root_.Matrix n n ℝ) (a b : m → n → ℝ) (p : m → ℝ) :
    let P := ∑ S ∈ (Finset.univ : Finset m).powerset,
      ((∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))) •
        ((_root_.Polynomial.X : _root_.Polynomial ℝ) •
            (1 : _root_.Matrix n n (_root_.Polynomial ℝ)) +
          (D + ∑ i ∈ S, vecMulVec (a i) (a i) +
            ∑ i ∈ Finset.univ \ S, vecMulVec (b i) (b i)).map _root_.Polynomial.C).det
    P.Monic ∧ P.natDegree = Fintype.card n := by
  intro P
  let q (S : Finset m) : _root_.Polynomial ℝ :=
    ((_root_.Polynomial.X : _root_.Polynomial ℝ) • (1 : _root_.Matrix n n (_root_.Polynomial ℝ)) +
      (D + ∑ i ∈ S, vecMulVec (a i) (a i) +
        ∑ i ∈ Finset.univ \ S, vecMulVec (b i) (b i)).map _root_.Polynomial.C).det
  let w (S : Finset m) : ℝ := (∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))
  have hq_monic : ∀ S : Finset m, (q S).Monic ∧ (q S).natDegree = Fintype.card n := fun S ↦ by
    dsimp only [q]; rw [det_X_smul_one_add_eq_charpoly_neg]
    exact ⟨_root_.Matrix.charpoly_monic _, _root_.Matrix.charpoly_natDegree_eq_dim _⟩
  have hcoeff_top : P.coeff (Fintype.card n) = 1 := by
    change (∑ S ∈ (Finset.univ : Finset m).powerset, w S • q S).coeff (Fintype.card n) = 1
    rw [_root_.Polynomial.finsetSum_coeff]
    have h1 : ∀ S ∈ (Finset.univ : Finset m).powerset,
        (w S • q S).coeff (Fintype.card n) = w S := fun S _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← (hq_monic S).2,
        _root_.Polynomial.coeff_natDegree,
        (hq_monic S).1.leadingCoeff, mul_one]
    rw [Finset.sum_congr rfl h1]
    exact sum_bernoulli_weights p
  have hdeg_le : P.natDegree ≤ Fintype.card n := by
    refine _root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    change (∑ S ∈ (Finset.univ : Finset m).powerset, w S • q S).coeff k = 0
    rw [_root_.Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      _root_.Polynomial.coeff_eq_zero_of_natDegree_lt ((hq_monic S).2.trans_lt hk), mul_zero]
  have hdeg_eq : P.natDegree = Fintype.card n :=
    le_antisymm hdeg_le
      (_root_.Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero))
  exact ⟨by rw [_root_.Polynomial.Monic, _root_.Polynomial.leadingCoeff, hdeg_eq]; exact hcoeff_top,
    hdeg_eq⟩

/-- **Monicity of Mixed Rank-One Characteristic Polynomials**: for any base matrix
`D : Matrix n n ℝ`, vector pairs `a, b : m → n → ℝ`, and weights `p : m → ℝ`, the Bernoulli-mixed
rank-one determinantal polynomial is monic. -/
theorem monic_sum_bernoulli_det_add_vecMulVec {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : _root_.Matrix n n ℝ) (a b : m → n → ℝ) (p : m → ℝ) :
    (∑ S ∈ (Finset.univ : Finset m).powerset,
      ((∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))) •
        ((_root_.Polynomial.X : _root_.Polynomial ℝ) •
            (1 : _root_.Matrix n n (_root_.Polynomial ℝ)) +
          (D + ∑ i ∈ S, vecMulVec (a i) (a i) +
            ∑ i ∈ Finset.univ \ S, vecMulVec (b i) (b i)).map _root_.Polynomial.C).det).Monic :=
  (monic_and_natDegree_sum_bernoulli D a b p).1

/-- **Exact Degree of Mixed Rank-One Characteristic Polynomials**: the Bernoulli-mixed rank-one
determinantal polynomial has exact degree `Fintype.card n`. -/
theorem degree_sum_bernoulli_det_add_vecMulVec {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : _root_.Matrix n n ℝ) (a b : m → n → ℝ) (p : m → ℝ) :
    (∑ S ∈ (Finset.univ : Finset m).powerset,
      ((∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))) •
        ((_root_.Polynomial.X : _root_.Polynomial ℝ) •
            (1 : _root_.Matrix n n (_root_.Polynomial ℝ)) +
          (D + ∑ i ∈ S, vecMulVec (a i) (a i) +
            ∑ i ∈ Finset.univ \ S, vecMulVec (b i) (b i)).map _root_.Polynomial.C).det).degree =
      (Fintype.card n : WithBot ℕ) := by
  obtain ⟨hmon, hnat⟩ := monic_and_natDegree_sum_bernoulli D a b p
  rw [_root_.Polynomial.degree_eq_natDegree hmon.ne_zero, hnat]

private noncomputable def mixedStageMat {n m : Type*} [DecidableEq n] [Fintype m] [DecidableEq m]
    (D : _root_.Matrix n n ℝ) (a b : m → n → ℝ) (U S : Finset m) :
    _root_.Matrix n n (_root_.MvPolynomial (Unit ⊕ (m ⊕ m)) ℝ) :=
  (_root_.MvPolynomial.X (Sum.inl ()) : _root_.MvPolynomial (Unit ⊕ (m ⊕ m)) ℝ) •
      (1 : _root_.Matrix n n (_root_.MvPolynomial (Unit ⊕ (m ⊕ m)) ℝ)) +
    (D + ∑ i ∈ S, vecMulVec (a i) (a i) +
      ∑ i ∈ U \ S, vecMulVec (b i) (b i)).map _root_.MvPolynomial.C +
    ∑ j ∈ Finset.univ \ U,
      ((_root_.MvPolynomial.X (Sum.inr (Sum.inl j)) : _root_.MvPolynomial (Unit ⊕ (m ⊕ m)) ℝ) •
          (vecMulVec (a j) (a j)).map _root_.MvPolynomial.C +
        (_root_.MvPolynomial.X (Sum.inr (Sum.inr j)) : _root_.MvPolynomial (Unit ⊕ (m ⊕ m)) ℝ) •
          (vecMulVec (b j) (b j)).map _root_.MvPolynomial.C)

private noncomputable def mixedStagePoly {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : _root_.Matrix n n ℝ) (a b : m → n → ℝ) (p : m → ℝ)
    (U : Finset m) : _root_.MvPolynomial (Unit ⊕ (m ⊕ m)) ℝ :=
  ∑ S ∈ U.powerset,
    ((∏ i ∈ S, p i) * (∏ i ∈ U \ S, (1 - p i))) • (mixedStageMat D a b U S).det

private lemma isRealStable_mixedStagePoly_empty {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {D : _root_.Matrix n n ℝ} (hD : D.PosSemidef)
    (a b : m → n → ℝ) (p : m → ℝ) :
    (mixedStagePoly D a b p ∅).IsRealStable := by
  let Ω := Unit ⊕ (m ⊕ m)
  let pencil : (Unit ⊕ Unit) ⊕ (m ⊕ m) → _root_.Matrix n n ℝ
    | Sum.inl (Sum.inl ()) => 1
    | Sum.inl (Sum.inr ()) => D
    | Sum.inr (Sum.inl i) => vecMulVec (a i) (a i)
    | Sum.inr (Sum.inr i) => vecMulVec (b i) (b i)
  have hpsd_vec : ∀ v : n → ℝ, (vecMulVec v v).PosSemidef := fun v ↦
    ⟨by ext i j; simp [vecMulVec_apply, mul_comm], fun x ↦ by
      have hsq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * vecMulVec v v i j * xj) =
          (x.sum fun i xi ↦ xi * v i) * (x.sum fun j xj ↦ xj * v j) := by
        simp only [star_trivial, vecMulVec_apply, Finsupp.sum_mul, Finsupp.mul_sum]
        exact Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ by ring
      rw [hsq]; exact mul_self_nonneg _⟩
  have hpencil_psd : ∀ k, (pencil k).PosSemidef := fun k ↦ by
    rcases k with (⟨⟩ | ⟨⟩) | (i | i)
    · exact _root_.Matrix.PosSemidef.one
    · exact hD
    · exact hpsd_vec (a i)
    · exact hpsd_vec (b i)
  have hmaster_rs := PosSemidef.isRealStable_det_sum_smul hpencil_psd
  let proj : (Unit ⊕ Unit) ⊕ (m ⊕ m) → Ω :=
    Sum.elim (Sum.elim (fun _ ↦ Sum.inl ()) (fun _ ↦ Sum.inl ())) Sum.inr
  have hinit_rs := PaperLib.MvPolynomial.IsRealStable.rename proj
    (PaperLib.MvPolynomial.IsRealStable.evalReal (Sum.inl (Sum.inr ())) 1 hmaster_rs)
  let φ : _root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ →ₐ[ℝ] _root_.MvPolynomial Ω ℝ :=
    (_root_.MvPolynomial.rename proj).comp
      (_root_.MvPolynomial.aeval (Function.update _root_.MvPolynomial.X (Sum.inl (Sum.inr ()))
        (_root_.MvPolynomial.C 1)))
  have hstage_empty : mixedStagePoly D a b p ∅ =
      φ (∑ k : (Unit ⊕ Unit) ⊕ (m ⊕ m),
        (_root_.MvPolynomial.X k : _root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ) •
          (pencil k).map
            (_root_.MvPolynomial.C :
              ℝ →+* _root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ)).det := by
    rw [show φ _ = (_root_.Matrix.map _ φ.toRingHom).det from φ.toRingHom.map_det _]
    dsimp only [mixedStagePoly, mixedStageMat]; rw [Finset.powerset_empty, Finset.sum_singleton]
    simp only [Finset.prod_empty, mul_one, one_smul, Finset.sdiff_empty, Finset.sum_empty,
      add_zero]
    congr 1
    refine _root_.Matrix.ext fun r c ↦ ?_
    have hsum_split : (∑ k : (Unit ⊕ Unit) ⊕ (m ⊕ m),
        (_root_.MvPolynomial.X k : _root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ) •
          (pencil k).map
            (_root_.MvPolynomial.C : ℝ →+* _root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ)) r c =
        _root_.MvPolynomial.X (Sum.inl (Sum.inl ())) *
            (1 : _root_.Matrix n n (_root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ)) r c +
          _root_.MvPolynomial.X (Sum.inl (Sum.inr ())) * _root_.MvPolynomial.C (D r c) +
          ∑ j : m, (_root_.MvPolynomial.X (Sum.inr (Sum.inl j)) *
              _root_.MvPolynomial.C (vecMulVec (a j) (a j) r c) +
            _root_.MvPolynomial.X (Sum.inr (Sum.inr j)) *
              _root_.MvPolynomial.C (vecMulVec (b j) (b j) r c)) := by
      rw [_root_.Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique,
        Fintype.sum_unique, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      by_cases hrc : r = c <;>
        simp [pencil, _root_.Matrix.one_apply, _root_.Matrix.smul_apply, smul_eq_mul, hrc]
    let P₀ := ∑ k : (Unit ⊕ Unit) ⊕ (m ⊕ m),
      (_root_.MvPolynomial.X k : _root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ) •
        (pencil k).map
          (_root_.MvPolynomial.C : ℝ →+* _root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ)
    have hrhs : (P₀.map φ.toRingHom) r c =
        φ ((∑ k : (Unit ⊕ Unit) ⊕ (m ⊕ m),
          (_root_.MvPolynomial.X k : _root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ) •
            (pencil k).map
              (_root_.MvPolynomial.C :
                ℝ →+* _root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ)) r c) := rfl
    rw [hrhs, hsum_split, map_add, map_add, map_mul, map_mul, map_sum]
    simp only [_root_.Matrix.add_apply, _root_.Matrix.sum_apply, _root_.Matrix.smul_apply,
      _root_.Matrix.map_apply,
      smul_eq_mul]
    have hφ_x : φ (_root_.MvPolynomial.X (Sum.inl (Sum.inl ()))) =
        _root_.MvPolynomial.X (Sum.inl ()) := by
      simp [φ, proj]
    have hφ_z : φ (_root_.MvPolynomial.X (Sum.inl (Sum.inr ()))) = 1 := by simp [φ]
    have hφ_u : ∀ j : m,
        φ (_root_.MvPolynomial.X (Sum.inr (Sum.inl j))) =
          _root_.MvPolynomial.X (Sum.inr (Sum.inl j)) :=
      fun j ↦ by simp [φ, proj]
    have hφ_v : ∀ j : m,
        φ (_root_.MvPolynomial.X (Sum.inr (Sum.inr j))) =
          _root_.MvPolynomial.X (Sum.inr (Sum.inr j)) :=
      fun j ↦ by simp [φ, proj]
    have hφ_C : ∀ val : ℝ, φ (_root_.MvPolynomial.C val) = _root_.MvPolynomial.C val :=
      fun val ↦ by simp [φ]
    have h1_rc : φ ((1 : _root_.Matrix n n (_root_.MvPolynomial ((Unit ⊕ Unit) ⊕ (m ⊕ m)) ℝ)) r c) =
        (1 : _root_.Matrix n n (_root_.MvPolynomial Ω ℝ)) r c := by
      by_cases hrc : r = c <;> simp [_root_.Matrix.one_apply, hrc]
    rw [hφ_x, hφ_z, h1_rc, hφ_C, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, map_mul, map_mul, hφ_u j, hφ_v j, hφ_C, hφ_C]
  rwa [hstage_empty]

private lemma mixedStageTerm_insert_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : _root_.Matrix n n ℝ) (a b : m → n → ℝ) (p : m → ℝ)
    {U S : Finset m} {i₀ : m} (hi₀U : i₀ ∉ U) (hSU : S ∈ U.powerset) :
    let u₀ : Unit ⊕ (m ⊕ m) := Sum.inr (Sum.inl i₀)
    let v₀ : Unit ⊕ (m ⊕ m) := Sum.inr (Sum.inr i₀)
    let Z₀ : _root_.MvPolynomial (Unit ⊕ (m ⊕ m)) ℝ →ₐ[ℝ] _root_.MvPolynomial (Unit ⊕ (m ⊕ m)) ℝ :=
      _root_.MvPolynomial.aeval (Function.update (Function.update _root_.MvPolynomial.X u₀ 0) v₀ 0)
    Z₀ (((∏ i ∈ S, p i) * (∏ i ∈ U \ S, (1 - p i))) • (mixedStageMat D a b U S).det +
      p i₀ • (((∏ i ∈ S, p i) * (∏ i ∈ U \ S, (1 - p i))) •
        _root_.MvPolynomial.pderiv u₀ (mixedStageMat D a b U S).det) +
      (1 - p i₀) • (((∏ i ∈ S, p i) * (∏ i ∈ U \ S, (1 - p i))) •
        _root_.MvPolynomial.pderiv v₀ (mixedStageMat D a b U S).det)) =
    ((∏ i ∈ insert i₀ S, p i) * (∏ i ∈ insert i₀ U \ insert i₀ S, (1 - p i))) •
      (mixedStageMat D a b (insert i₀ U) (insert i₀ S)).det +
    ((∏ i ∈ S, p i) * (∏ i ∈ insert i₀ U \ S, (1 - p i))) •
      (mixedStageMat D a b (insert i₀ U) S).det := by
  intro u₀ v₀ Z₀
  let Ω := Unit ⊕ (m ⊕ m)
  have huv_ne : u₀ ≠ v₀ := fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
  have hi₀S : i₀ ∉ S := fun h ↦ hi₀U (Finset.mem_powerset.mp hSU h)
  have hsdiff_eq : Finset.univ \ U = insert i₀ (Finset.univ \ insert i₀ U) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    by_cases hj : j = i₀
    · subst hj; simp [hi₀U]
    · simp [hj]
  have hi₀_not_rest : i₀ ∉ Finset.univ \ insert i₀ U := by simp
  let w_S : ℝ := (∏ i ∈ S, p i) * (∏ i ∈ U \ S, (1 - p i))
  let B_S : _root_.Matrix n n (_root_.MvPolynomial Ω ℝ) :=
    (_root_.MvPolynomial.X (Sum.inl ()) : _root_.MvPolynomial Ω ℝ) •
        (1 : _root_.Matrix n n (_root_.MvPolynomial Ω ℝ)) +
      (D + ∑ i ∈ S, vecMulVec (a i) (a i) +
        ∑ i ∈ U \ S, vecMulVec (b i) (b i)).map _root_.MvPolynomial.C +
      ∑ j ∈ Finset.univ \ insert i₀ U,
        ((_root_.MvPolynomial.X (Sum.inr (Sum.inl j)) : _root_.MvPolynomial Ω ℝ) •
            (vecMulVec (a j) (a j)).map _root_.MvPolynomial.C +
          (_root_.MvPolynomial.X (Sum.inr (Sum.inr j)) : _root_.MvPolynomial Ω ℝ) •
            (vecMulVec (b j) (b j)).map _root_.MvPolynomial.C)
  have hmat_split : mixedStageMat D a b U S =
      B_S + (_root_.MvPolynomial.X u₀ : _root_.MvPolynomial Ω ℝ) •
          (vecMulVec (a i₀) (a i₀)).map _root_.MvPolynomial.C +
        (_root_.MvPolynomial.X v₀ : _root_.MvPolynomial Ω ℝ) •
          (vecMulVec (b i₀) (b i₀)).map _root_.MvPolynomial.C := by
    dsimp only [mixedStageMat, B_S, u₀, v₀]
    rw [hsdiff_eq, Finset.sum_insert hi₀_not_rest]
    refine _root_.Matrix.ext fun r c ↦ ?_
    simp only [_root_.Matrix.add_apply, _root_.Matrix.map_apply, map_add]; ring
  have hBS_pd : ∀ w : Ω, w = u₀ ∨ w = v₀ → ∀ r c, _root_.MvPolynomial.pderiv w (B_S r c) = 0 :=
    fun w hw r c ↦ by
      dsimp only [B_S]
      simp only [_root_.Matrix.add_apply, _root_.Matrix.sum_apply, _root_.Matrix.smul_apply,
        smul_eq_mul, _root_.Matrix.map_apply, map_add, map_sum, _root_.MvPolynomial.pderiv_C,
        Finset.sum_const_zero,
        add_zero]
      have hxw : (Sum.inl () : Ω) ≠ w := by rcases hw with rfl | rfl <;> exact Sum.inl_ne_inr
      have hx0 : _root_.MvPolynomial.pderiv w
          ((_root_.MvPolynomial.X (Sum.inl ()) : _root_.MvPolynomial Ω ℝ) *
            (1 : _root_.Matrix n n (_root_.MvPolynomial Ω ℝ)) r c) = 0 := by
        by_cases hrc : r = c
        · subst hrc; simp [_root_.MvPolynomial.pderiv_X_of_ne hxw]
        · simp [hrc]
      rw [hx0, zero_add]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ i₀ := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ Finset.mem_insert_self i₀ U)
      have hu_ne : (Sum.inr (Sum.inl j) : Ω) ≠ w := by
        rcases hw with rfl | rfl
        · exact fun h ↦ hji (Sum.inl.inj (Sum.inr.inj h))
        · exact fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
      have hv_ne : (Sum.inr (Sum.inr j) : Ω) ≠ w := by
        rcases hw with rfl | rfl
        · exact fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h)
        · exact fun h ↦ hji (Sum.inr.inj (Sum.inr.inj h))
      rw [_root_.MvPolynomial.pderiv_mul, _root_.MvPolynomial.pderiv_X_of_ne hu_ne,
        _root_.MvPolynomial.pderiv_C, zero_mul, mul_zero, add_zero,
        _root_.MvPolynomial.pderiv_mul, _root_.MvPolynomial.pderiv_X_of_ne hv_ne,
        _root_.MvPolynomial.pderiv_C, zero_mul, mul_zero, add_zero, add_zero]
  have hBS_pdu : ∀ r c, _root_.MvPolynomial.pderiv u₀ (B_S r c) = 0 := hBS_pd u₀ (Or.inl rfl)
  have hBS_pdv : ∀ r c, _root_.MvPolynomial.pderiv v₀ (B_S r c) = 0 := hBS_pd v₀ (Or.inr rfl)
  have hBS_ev : ∀ r c, Z₀ (B_S r c) = B_S r c := fun r c ↦ by
    dsimp only [B_S]
    simp only [_root_.Matrix.add_apply, _root_.Matrix.sum_apply, _root_.Matrix.smul_apply,
      smul_eq_mul,
      _root_.Matrix.map_apply, map_add, map_sum, map_mul]
    have hZ_C : ∀ val : ℝ, Z₀ (_root_.MvPolynomial.C val) = _root_.MvPolynomial.C val :=
      fun val ↦ by simp [Z₀]
    have hx_ev : Z₀ (_root_.MvPolynomial.X (Sum.inl ())) = _root_.MvPolynomial.X (Sum.inl ()) := by
      simp [Z₀, u₀, v₀]
    have h1_ev : Z₀ ((1 : _root_.Matrix n n (_root_.MvPolynomial Ω ℝ)) r c) =
        (1 : _root_.Matrix n n (_root_.MvPolynomial Ω ℝ)) r c := by
      by_cases hrc : r = c <;> simp [_root_.Matrix.one_apply, hrc]
    rw [hx_ev, h1_ev, hZ_C]
    simp_rw [hZ_C]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i₀ := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ Finset.mem_insert_self i₀ U)
    have hu_u : (Sum.inr (Sum.inl j) : Ω) ≠ u₀ := fun h ↦ hji (Sum.inl.inj (Sum.inr.inj h))
    have hu_v : (Sum.inr (Sum.inl j) : Ω) ≠ v₀ := fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
    have hv_u : (Sum.inr (Sum.inr j) : Ω) ≠ u₀ := fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h)
    have hv_v : (Sum.inr (Sum.inr j) : Ω) ≠ v₀ := fun h ↦ hji (Sum.inr.inj (Sum.inr.inj h))
    simp [Z₀, _root_.MvPolynomial.aeval_X, hu_u, hu_v, hv_u, hv_v]
  have hpull : w_S • (mixedStageMat D a b U S).det +
      p i₀ • (w_S • _root_.MvPolynomial.pderiv u₀ (mixedStageMat D a b U S).det) +
      (1 - p i₀) • (w_S • _root_.MvPolynomial.pderiv v₀ (mixedStageMat D a b U S).det) =
      w_S • ((mixedStageMat D a b U S).det +
        p i₀ • _root_.MvPolynomial.pderiv u₀ (mixedStageMat D a b U S).det +
        (1 - p i₀) • _root_.MvPolynomial.pderiv v₀ (mixedStageMat D a b U S).det) := by
    module
  change Z₀ (w_S • (mixedStageMat D a b U S).det +
      p i₀ • (w_S • _root_.MvPolynomial.pderiv u₀ (mixedStageMat D a b U S).det) +
      (1 - p i₀) • (w_S • _root_.MvPolynomial.pderiv v₀ (mixedStageMat D a b U S).det)) = _
  rw [hpull, map_smul, hmat_split,
    aeval_zero_one_add_pderiv_det_add_vecMulVec huv_ne B_S hBS_pdu hBS_pdv hBS_ev
      (a i₀) (a i₀) (b i₀) (b i₀) (p i₀), smul_add, smul_smul, smul_smul]
  have hsdiff_ins_ins : insert i₀ U \ insert i₀ S = U \ S := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [hi₀U, hi₀S]
    · simp [hj]
  have hsdiff_ins_no : insert i₀ U \ S = insert i₀ (U \ S) := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [hi₀U, hi₀S]
    · simp [hj]
  have hi₀_not_US : i₀ ∉ U \ S := by simp [hi₀U]
  have hmat_a : B_S + (vecMulVec (a i₀) (a i₀)).map _root_.MvPolynomial.C =
      mixedStageMat D a b (insert i₀ U) (insert i₀ S) := by
    dsimp only [B_S, mixedStageMat]; rw [Finset.sum_insert hi₀S, hsdiff_ins_ins]
    refine _root_.Matrix.ext fun r c ↦ ?_
    simp only [_root_.Matrix.add_apply, _root_.Matrix.map_apply, map_add]; ring
  have hmat_b : B_S + (vecMulVec (b i₀) (b i₀)).map _root_.MvPolynomial.C =
      mixedStageMat D a b (insert i₀ U) S := by
    dsimp only [B_S, mixedStageMat]; rw [hsdiff_ins_no, Finset.sum_insert hi₀_not_US]
    refine _root_.Matrix.ext fun r c ↦ ?_
    simp only [_root_.Matrix.add_apply, _root_.Matrix.map_apply, map_add]; ring
  rw [hmat_a, hmat_b, Finset.prod_insert hi₀S, hsdiff_ins_ins, hsdiff_ins_no,
    Finset.prod_insert hi₀_not_US]
  congr 1 <;> (congr 1; dsimp [w_S]; ring)

/-- **Mixed Rank-One Determinantal Real-Rootedness**: for any real positive semidefinite matrix
`D : Matrix n n ℝ`, vector pairs `a, b : m → n → ℝ`, and probabilities `p : m → ℝ` with
`0 ≤ p i ≤ 1`, the Bernoulli-mixed characteristic polynomial
`∑_{S ⊆ m} (∏_{i ∈ S} p_i)(∏_{i ∉ S} (1 - p_i)) det(X I + D + ∑_{i ∈ S} a_i a_iᵀ +
∑_{i ∉ S} b_i b_iᵀ)` splits completely into linear factors over `ℝ` (all roots are real). -/
theorem PosSemidef.splits_sum_bernoulli_det_add_vecMulVec {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m]
    {D : _root_.Matrix n n ℝ} (hD : D.PosSemidef)
    (a b : m → n → ℝ) {p : m → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    (∑ S ∈ (Finset.univ : Finset m).powerset,
      ((∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))) •
        ((_root_.Polynomial.X : _root_.Polynomial ℝ) •
            (1 : _root_.Matrix n n (_root_.Polynomial ℝ)) +
          (D + ∑ i ∈ S, vecMulVec (a i) (a i) +
            ∑ i ∈ Finset.univ \ S, vecMulVec (b i) (b i)).map _root_.Polynomial.C).det).Splits := by
  let Ω := Unit ⊕ (m ⊕ m)
  have hstage_rs : ∀ U : Finset m, (mixedStagePoly D a b p U).IsRealStable := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact isRealStable_mixedStagePoly_empty hD a b p
    | insert i₀ U hi₀U ih =>
      let u₀ : Ω := Sum.inr (Sum.inl i₀)
      let v₀ : Ω := Sum.inr (Sum.inr i₀)
      have huv_ne : u₀ ≠ v₀ := fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
      have hp_sub : 0 ≤ 1 - p i₀ := sub_nonneg.mpr (hp1 i₀)
      have hstep1 :=
        PaperLib.MvPolynomial.IsRealStable.one_add_pderiv_add_pderiv u₀ v₀ (hp0 i₀) hp_sub ih
      have hstep2 := PaperLib.MvPolynomial.IsRealStable.evalZeroAt u₀
        (PaperLib.MvPolynomial.IsRealStable.evalZeroAt v₀ hstep1)
      let Z₀ : _root_.MvPolynomial Ω ℝ →ₐ[ℝ] _root_.MvPolynomial Ω ℝ :=
        _root_.MvPolynomial.aeval
          (Function.update (Function.update _root_.MvPolynomial.X u₀ 0) v₀ 0)
      have hseq_eq : ∀ R_p : _root_.MvPolynomial Ω ℝ,
          _root_.MvPolynomial.aeval (Function.update _root_.MvPolynomial.X u₀ 0)
            (_root_.MvPolynomial.aeval (Function.update _root_.MvPolynomial.X v₀ 0) R_p) =
            Z₀ R_p := fun R_p ↦ by
        have h :
            (_root_.MvPolynomial.aeval
              (Function.update (_root_.MvPolynomial.X : Ω → _root_.MvPolynomial Ω ℝ) u₀ 0)).comp
              (_root_.MvPolynomial.aeval (Function.update _root_.MvPolynomial.X v₀ 0)) = Z₀ :=
          _root_.MvPolynomial.algHom_ext fun w ↦ by
            by_cases hwu : w = u₀
            · subst hwu; simp [Z₀, huv_ne]
            · by_cases hwv : w = v₀
              · subst hwv; simp [Z₀]
              · simp [Z₀, hwu, hwv]
        exact AlgHom.congr_fun h R_p
      rw [hseq_eq] at hstep2
      have hZ_eq : Z₀ (mixedStagePoly D a b p U +
          p i₀ • _root_.MvPolynomial.pderiv u₀ (mixedStagePoly D a b p U) +
          (1 - p i₀) • _root_.MvPolynomial.pderiv v₀ (mixedStagePoly D a b p U)) =
          mixedStagePoly D a b p (insert i₀ U) := by
        dsimp only [mixedStagePoly]
        simp only [map_sum, Derivation.map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun S hSU ↦ mixedStageTerm_insert_eq D a b p hi₀U hSU,
          Finset.sum_add_distrib, Finset.powerset_insert]
        have hdisj : Disjoint U.powerset (U.powerset.image (insert i₀)) := by
          rw [Finset.disjoint_left]
          intro S hS hmem_im
          rcases Finset.mem_image.mp hmem_im with ⟨T, _, rfl⟩
          exact hi₀U (Finset.mem_powerset.mp hS (Finset.mem_insert_self i₀ T))
        rw [Finset.sum_union hdisj,
          Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦ by
            have h1 : i₀ ∉ T₁ := fun h ↦ hi₀U (Finset.mem_powerset.mp hT₁ h)
            have h2 : i₀ ∉ T₂ := fun h ↦ hi₀U (Finset.mem_powerset.mp hT₂ h)
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
              congrArg (fun A : Finset m ↦ A.erase i₀) heq),
          add_comm]
      rwa [← hZ_eq]
  have huniv_rs := hstage_rs Finset.univ
  let evX : _root_.MvPolynomial Ω ℝ →ₐ[ℝ] _root_.Polynomial ℝ :=
    _root_.MvPolynomial.aeval (fun _ : Ω ↦ (_root_.Polynomial.X : _root_.Polynomial ℝ))
  have haeval_eq : evX (mixedStagePoly D a b p Finset.univ) =
      ∑ S ∈ (Finset.univ : Finset m).powerset,
        ((∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))) •
          ((_root_.Polynomial.X : _root_.Polynomial ℝ) •
              (1 : _root_.Matrix n n (_root_.Polynomial ℝ)) +
            (D + ∑ i ∈ S, vecMulVec (a i) (a i) +
              ∑ i ∈ Finset.univ \ S, vecMulVec (b i) (b i)).map _root_.Polynomial.C).det := by
    dsimp only [mixedStagePoly, mixedStageMat]; rw [map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, Finset.sdiff_self, Finset.sum_empty, add_zero]
    congr 1
    rw [show evX _ = (_root_.Matrix.map _ evX.toRingHom).det from evX.toRingHom.map_det _]
    congr 1
    refine _root_.Matrix.ext fun r c ↦ ?_
    by_cases hrc : r = c <;> simp [evX, hrc]
  have hmon := monic_sum_bernoulli_det_add_vecMulVec D a b p
  have hsplits :=
    PaperLib.MvPolynomial.IsRealStable.splits_aeval_X huniv_rs
      (by rw [haeval_eq]; exact hmon.ne_zero)
  rwa [haeval_eq] at hsplits

/-! ### 4. Concrete `2 × 2` `[Nontrivial]` Witness -/

/-- Concrete `2 × 2` `[Nontrivial]` witness for `PosSemidef.splits_sum_bernoulli_det_add_vecMulVec`:
taking `D = 0`, `m = Unit`, `p () = 1 / 2`, `a () = ![1, 0]`, and `b () = ![0, 1]` yields a monic
degree-`2` real-rooted mixed characteristic polynomial `(X^2 + X) / 2 + (X^2 + X) / 2 = X(X + 1)`.
-/
private theorem splits_mixed_rank_one_fin2_witness :
    let D : _root_.Matrix (Fin 2) (Fin 2) ℝ := 0
    let a : Unit → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
    let b : Unit → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 1
    let p : Unit → ℝ := fun _ ↦ 1 / 2
    let P := ∑ S ∈ (Finset.univ : Finset Unit).powerset,
      ((∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))) •
        ((_root_.Polynomial.X : _root_.Polynomial ℝ) •
            (1 : _root_.Matrix (Fin 2) (Fin 2) (_root_.Polynomial ℝ)) +
          (D + ∑ i ∈ S, vecMulVec (a i) (a i) +
            ∑ i ∈ Finset.univ \ S, vecMulVec (b i) (b i)).map _root_.Polynomial.C).det
    P.Monic ∧ P.degree = (2 : WithBot ℕ) ∧ P.Splits := by
  intro D a b p P
  refine ⟨monic_sum_bernoulli_det_add_vecMulVec D a b p, ?_,
    PosSemidef.splits_sum_bernoulli_det_add_vecMulVec _root_.Matrix.PosSemidef.zero a b
      (fun _ ↦ by norm_num [p]) (fun _ ↦ by norm_num [p])⟩
  simpa [P] using degree_sum_bernoulli_det_add_vecMulVec D a b p

end MixedRankOneRealRoots

end PaperLib.Matrix
