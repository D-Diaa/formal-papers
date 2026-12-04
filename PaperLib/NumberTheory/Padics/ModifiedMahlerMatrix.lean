/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Padics.ModifiedMahlerBasis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Modified Mahler Transition Matrices `B` and `Y` and Valuation Estimates

This module constructs the Mahler-to-modified-Mahler transition matrix `B = (B_{m, n})` over
`ℤ_[p]` and the monomial-to-modified-Mahler matrix `Y = (Y_{m, n})` over `ℚ`, proving Banach
orthonormality of `{modifiedMahlerMap p n}` and sharp `p`-adic valuation lower bounds on `Y` and
`Y⁻¹` under standard Lean axioms:

1. **Mahler-to-modified-Mahler transition matrix `B` and Banach orthonormality**
   (`PadicInt.isUnit_factorial_mul_leadingCoeff_modifiedMahlerPoly`,
   `PadicInt.mahlerToModifiedEntry`, `PadicInt.mahlerToModifiedMatrix`,
   `PadicInt.norm_sum_modifiedMahlerMap`, `PadicInt.dense_span_modifiedMahlerMap`,
   `PadicInt.norm_upperTriangular_mul_le_refinedHalo`).
2. **Monomial-to-modified-Mahler transition matrix `Y` and its inverse `Y⁻¹`**
   (`PadicInt.modifiedMahlerCoeffEntry`, `PadicInt.modifiedMahlerCoeffMatrix`,
   `PadicInt.padicValRat_modifiedMahlerCoeffEntry_ge`,
   `PadicInt.padicValRat_modifiedMahlerCoeffInv_ge`).

## Main declarations

* `PadicInt.isUnit_factorial_mul_leadingCoeff_modifiedMahlerPoly`,
  `PadicInt.mahlerToModifiedEntry`, `PadicInt.mahlerToModifiedMatrix`,
  `PadicInt.norm_sum_modifiedMahlerMap`, `PadicInt.dense_span_modifiedMahlerMap`,
  `PadicInt.norm_upperTriangular_mul_le_refinedHalo`.
* `PadicInt.modifiedMahlerCoeffEntry`, `PadicInt.modifiedMahlerCoeffMatrix`,
  `PadicInt.padicValRat_modifiedMahlerCoeffEntry_ge`,
  `PadicInt.padicValRat_modifiedMahlerCoeffInv_ge`.
-/

public section

open Filter Polynomial
open scoped BigOperators fwdDiff Nat NNReal Topology

namespace PadicInt

/-! ### 3. Mahler-to-modified-Mahler matrix `B`, orthonormality, and upper-triangular bounds -/

/-- `n ! * (modifiedMahlerPoly p n).leadingCoeff` has `p`-adic valuation `0` in `ℚ`, hence unit
norm in `ℚ_[p]`. -/
theorem padicValRat_factorial_mul_leadingCoeff_modifiedMahlerPoly {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValRat p ((n ! : ℚ) * (modifiedMahlerPoly p n).leadingCoeff) = 0 := by
  have hp : p.Prime := Fact.out
  have hfac_ne : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [modifiedMahlerPoly_leadingCoeff hp.two_le n,
    padicValRat.mul hfac_ne (inv_ne_zero (pow_ne_zero _ hp_ne)),
    padicValRat.self_pow_inv, padicValRat.of_nat,
    ← Nat.factorization_def (n !) hp, factorization_factorial_eq_modifiedMahlerExp hp n]
  ring

theorem isUnit_factorial_mul_leadingCoeff_modifiedMahlerPoly (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(((n ! : ℚ) * (modifiedMahlerPoly p n).leadingCoeff : ℚ) : ℚ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  set q : ℚ := (n ! : ℚ) * (modifiedMahlerPoly p n).leadingCoeff
  have hq_ne : q ≠ 0 := by
    dsimp [q]
    rw [modifiedMahlerPoly_leadingCoeff hp.two_le n]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)))
  have hx_ne : (q : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
  rw [Padic.norm_eq_zpow_neg_valuation hx_ne, Padic.valuation_ratCast,
    padicValRat_factorial_mul_leadingCoeff_modifiedMahlerPoly n, neg_zero, zpow_zero]

/-- `(m, n)`-entry `B_{m, n} = (Δ_1^m m_n)(0) ∈ ℤ_[p]` of the change-of-basis matrix from the
classical Mahler basis to the modified Mahler basis. -/
noncomputable def mahlerToModifiedEntry (p : ℕ) [Fact p.Prime] (m n : ℕ) : ℤ_[p] :=
  Δ_[1]^[m] (modifiedMahlerMap p n) 0

@[simp]
theorem mahlerToModifiedEntry_eq (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    mahlerToModifiedEntry p m n = Δ_[1]^[m] (modifiedMahlerMap p n) 0 := by
  rfl

theorem coe_mahlerToModifiedEntry_eq_ratCast (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    ((mahlerToModifiedEntry p m n : ℤ_[p]) : ℚ_[p]) =
      ((Δ_[1]^[m] (modifiedMahlerPoly p n).eval (0 : ℚ) : ℚ) : ℚ_[p]) := by
  unfold mahlerToModifiedEntry
  rw [fwdDiff_iter_eq_sum_shift (1 : ℤ_[p]) (modifiedMahlerMap p n) m 0,
    fwdDiff_iter_eq_sum_shift (1 : ℚ) (modifiedMahlerPoly p n).eval m 0]
  simp_rw [zsmul_eq_mul]
  change algebraMap ℤ_[p] ℚ_[p] _ = algebraMap ℚ ℚ_[p] _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul]
  have hk_zp : (0 : ℤ_[p]) + k • (1 : ℤ_[p]) = (k : ℤ_[p]) := by simp
  have hk_q : (0 : ℚ) + k • (1 : ℚ) = (k : ℚ) := by simp
  rw [hk_zp, hk_q]
  have hval : algebraMap ℤ_[p] ℚ_[p] (modifiedMahlerMap p n (k : ℤ_[p])) =
      algebraMap ℚ ℚ_[p] ((modifiedMahlerPoly p n).eval (k : ℚ)) := by
    change ((modifiedMahlerMap p n (k : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
      (((modifiedMahlerPoly p n).eval (k : ℚ) : ℚ) : ℚ_[p])
    rw [coe_modifiedMahlerMap_eq_aeval, Polynomial.aeval_def, Polynomial.eval_eq_sum_range,
      Polynomial.eval₂_eq_sum_range]
    push_cast
    rfl
  rw [hval]
  congr 1

/-- Upper triangularity of `B`: `B_{m, n} = 0` whenever `n < m`. -/
theorem mahlerToModifiedEntry_eq_zero_of_lt (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : n < m) :
    mahlerToModifiedEntry p m n = 0 := by
  have hp : p.Prime := Fact.out
  have hdeg : (modifiedMahlerPoly p n).natDegree < m := by
    rw [modifiedMahlerPoly_natDegree hp.two_le n]
    exact hmn
  apply PadicInt.coe_inj.mp
  rw [coe_mahlerToModifiedEntry_eq_ratCast,
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg, Pi.zero_apply]
  simp

/-- Diagonal unit property `B_{n, n} ∈ ℤ_[p]ˣ`. -/
theorem isUnit_mahlerToModifiedEntry_diag (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsUnit (mahlerToModifiedEntry p n n) := by
  have hp : p.Prime := Fact.out
  rw [PadicInt.isUnit_iff, ← PadicInt.norm_coe, coe_mahlerToModifiedEntry_eq_ratCast]
  have hdeg := modifiedMahlerPoly_natDegree hp.two_le n
  have happly : Δ_[1]^[n] (modifiedMahlerPoly p n).eval (0 : ℚ) =
      (n ! : ℚ) * (modifiedMahlerPoly p n).leadingCoeff := by
    have h1 := congrFun (modifiedMahlerPoly p n).fwdDiff_iter_degree_eq_factorial (0 : ℚ)
    dsimp at h1
    rw [hdeg] at h1
    rw [h1, mul_comm]
  rw [happly]
  exact isUnit_factorial_mul_leadingCoeff_modifiedMahlerPoly p n

/-- Finite Mahler expansion `m_n = ∑_{m ≤ n} B_{m, n} • mahler m` in `C(ℤ_[p], ℤ_[p])`. -/
theorem modifiedMahlerMap_eq_sum_mahler (p : ℕ) [Fact p.Prime] (n : ℕ) :
    modifiedMahlerMap p n =
      ∑ m ∈ Finset.range (n + 1), mahlerToModifiedEntry p m n • (mahler m : C(ℤ_[p], ℤ_[p])) := by
  have hsum := PadicInt.hasSum_mahler (E := ℤ_[p]) (modifiedMahlerMap p n)
  have hvan : ∀ m ∉ Finset.range (n + 1),
      (mahlerTerm (Δ_[1]^[m] (modifiedMahlerMap p n) 0) m : C(ℤ_[p], ℤ_[p])) = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    have h0 : Δ_[1]^[m] (modifiedMahlerMap p n) 0 = 0 :=
      mahlerToModifiedEntry_eq_zero_of_lt p (by omega)
    ext x
    simp [mahlerTerm_apply, h0]
  rw [← hsum.tsum_eq, tsum_eq_sum hvan]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ext x
  simp [mahlerTerm_apply, mahlerToModifiedEntry]
  ring

/-- Upper-triangular `N × N` truncation `B_N ∈ M_N(ℤ_[p])` of `(B_{m, n})`. -/
noncomputable def mahlerToModifiedMatrix (p : ℕ) [Fact p.Prime] (N : ℕ) :
    Matrix (Fin N) (Fin N) ℤ_[p] :=
  Matrix.of fun m n ↦ mahlerToModifiedEntry p m.1 n.1

theorem mahlerToModifiedMatrix_apply (p : ℕ) [Fact p.Prime] (N : ℕ) (m n : Fin N) :
    mahlerToModifiedMatrix p N m n = mahlerToModifiedEntry p m.1 n.1 := by
  rfl

theorem isUpperTriangular_mahlerToModifiedMatrix (p : ℕ) [Fact p.Prime] (N : ℕ) :
    (mahlerToModifiedMatrix p N).IsUpperTriangular := by
  intro m n hnm
  exact mahlerToModifiedEntry_eq_zero_of_lt p hnm

theorem isUnit_det_mahlerToModifiedMatrix (p : ℕ) [Fact p.Prime] (N : ℕ) :
    IsUnit (mahlerToModifiedMatrix p N).det := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_mahlerToModifiedMatrix p N)]
  refine Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i _ ↦ ?_
  exact isUnit_mahlerToModifiedEntry_diag p i.1

/-- General lemma: the nonsingular inverse of an upper-triangular matrix over a commutative ring
with unit diagonal entries is again upper triangular with inverse diagonal entries. -/
theorem isUpperTriangular_nonsing_inv {R : Type*} [CommRing R] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) R} (hup : M.IsUpperTriangular)
    (hdiag : ∀ i : Fin N, IsUnit (M i i)) :
    M⁻¹.IsUpperTriangular ∧ ∀ i : Fin N, M i i * M⁻¹ i i = 1 := by
  have hdet : IsUnit M.det := by
    rw [Matrix.det_of_isUpperTriangular hup]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i _ ↦ hdiag i
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hinv_up : ∀ d : ℕ, ∀ i j : Fin N, N - 1 - i.1 = d → j < i → M⁻¹ i j = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hd hij
      have h0 : (M * M⁻¹) i j = 0 := by
        rw [hmul, Matrix.one_apply_ne (ne_of_gt hij)]
      rw [Matrix.mul_apply] at h0
      have hsplit : ∑ k : Fin N, M i k * M⁻¹ k j =
          M i i * M⁻¹ i j + ∑ k ∈ Finset.univ.erase i, M i k * M⁻¹ k j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have herase : ∑ k ∈ Finset.univ.erase i, M i k * M⁻¹ k j = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : k ≠ i := (Finset.mem_erase.mp hk).1
        rcases lt_or_gt_of_ne hne with hki | hik
        · rw [hup hki, zero_mul]
        · have hk_d : N - 1 - k.1 < d := by
            have := i.2; have := k.2; change i.1 < k.1 at hik; omega
          rw [ih (N - 1 - k.1) hk_d k j rfl (hij.trans hik), mul_zero]
      rw [hsplit, herase, add_zero] at h0
      rcases hdiag i with ⟨u, hu⟩
      rw [← hu] at h0
      have h0' := congrArg (((u⁻¹ : Rˣ) : R) * ·) h0
      simpa [← mul_assoc] using h0'
  have hup_inv : M⁻¹.IsUpperTriangular := fun i j hij ↦ hinv_up (N - 1 - i.1) i j rfl hij
  refine ⟨hup_inv, fun i ↦ ?_⟩
  have h1 : (M * M⁻¹) i i = 1 := by rw [hmul, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have hsplit : ∑ k : Fin N, M i k * M⁻¹ k i =
      M i i * M⁻¹ i i + ∑ k ∈ Finset.univ.erase i, M i k * M⁻¹ k i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have herase : ∑ k ∈ Finset.univ.erase i, M i k * M⁻¹ k i = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with hki | hik
    · rw [hup hki, zero_mul]
    · rw [hup_inv hik, mul_zero]
  rwa [hsplit, herase, add_zero] at h1

theorem isUpperTriangular_mahlerToModifiedMatrix_inv (p : ℕ) [Fact p.Prime] (N : ℕ) :
    (mahlerToModifiedMatrix p N)⁻¹.IsUpperTriangular :=
  (isUpperTriangular_nonsing_inv (isUpperTriangular_mahlerToModifiedMatrix p N)
    (fun i ↦ isUnit_mahlerToModifiedEntry_diag p i.1)).1

private lemma mahler_eq_sum_modifiedMahlerMap_fin (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (mahler k : C(ℤ_[p], ℤ_[p])) =
      ∑ n : Fin (k + 1),
        (mahlerToModifiedMatrix p (k + 1))⁻¹ n ⟨k, Nat.lt_succ_self k⟩ •
          modifiedMahlerMap p n.1 := by
  set N := k + 1
  set B := mahlerToModifiedMatrix p N
  have hdet := isUnit_det_mahlerToModifiedMatrix p N
  have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  let hk0 : Fin N := ⟨k, Nat.lt_succ_self k⟩
  calc
    (mahler k : C(ℤ_[p], ℤ_[p]))
      = ∑ m : Fin N, (if m.1 = k then (1 : ℤ_[p]) else 0) • (mahler m.1 : C(ℤ_[p], ℤ_[p])) := by
        rw [Finset.sum_eq_single hk0]
        · simp [hk0]
        · intro m _ hm
          have hmk : m.1 ≠ k := fun h ↦ hm (Fin.ext h)
          simp [hmk]
        · intro h; exact False.elim (h (Finset.mem_univ hk0))
    _ = ∑ m : Fin N, (∑ n : Fin N, mahlerToModifiedEntry p m.1 n.1 * B⁻¹ n hk0) •
          (mahler m.1 : C(ℤ_[p], ℤ_[p])) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hentry : ∑ n : Fin N, mahlerToModifiedEntry p m.1 n.1 * B⁻¹ n hk0 =
            (B * B⁻¹) m hk0 := rfl
        rw [hentry, hmul, Matrix.one_apply]
        simp [hk0, Fin.ext_iff]
    _ = ∑ n : Fin N, B⁻¹ n hk0 •
          (∑ m : Fin N, mahlerToModifiedEntry p m.1 n.1 • (mahler m.1 : C(ℤ_[p], ℤ_[p]))) := by
        simp_rw [Finset.sum_smul, mul_comm (mahlerToModifiedEntry p _ _), mul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.smul_sum]
    _ = ∑ n : Fin N, B⁻¹ n hk0 • modifiedMahlerMap p n.1 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        congr 1
        rw [modifiedMahlerMap_eq_sum_mahler p n.1, Fin.sum_univ_eq_sum_range
          (fun m ↦ mahlerToModifiedEntry p m n.1 • (mahler m : C(ℤ_[p], ℤ_[p]))) N]
        have hle : n.1 + 1 ≤ N := by omega
        rw [← Finset.sum_range_add_sum_Ico _ hle]
        have htail : ∑ m ∈ Finset.Ico (n.1 + 1) N,
            mahlerToModifiedEntry p m n.1 • (mahler m : C(ℤ_[p], ℤ_[p])) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          rw [mahlerToModifiedEntry_eq_zero_of_lt p (by omega), zero_smul]
        rw [htail, add_zero]

/-- Finite Banach orthonormality of `{modifiedMahlerMap p n}`: for every `N : ℕ` and
`c : ℕ → ℤ_[p]`, `‖∑_{n < N} c n • modifiedMahlerMap p n‖ = sup_{n < N} ‖c n‖`. -/
theorem norm_sum_modifiedMahlerMap (p : ℕ) [Fact p.Prime] (N : ℕ) (c : ℕ → ℤ_[p]) :
    ‖∑ n ∈ Finset.range N, c n • modifiedMahlerMap p n‖₊ =
      (Finset.range N).sup (fun n ↦ ‖c n‖₊) := by
  set f : C(ℤ_[p], ℤ_[p]) := ∑ n ∈ Finset.range N, c n • modifiedMahlerMap p n
  -- Rewrite `f` in the Mahler basis via `B_N`:
  set B := mahlerToModifiedMatrix p N
  set d : Fin N → ℤ_[p] := fun m ↦ ∑ n : Fin N, mahlerToModifiedEntry p m.1 n.1 * c n.1
  have hf_eq : f = ∑ m : Fin N, d m • (mahler m.1 : C(ℤ_[p], ℤ_[p])) := by
    dsimp [f, d]
    simp_rw [Finset.sum_smul, mul_comm (mahlerToModifiedEntry p _ _), mul_smul]
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun n ↦ c n • modifiedMahlerMap p n) N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [modifiedMahlerMap_eq_sum_mahler p n.1,
      Fin.sum_univ_eq_sum_range
        (fun m ↦ mahlerToModifiedEntry p m n.1 • (mahler m : C(ℤ_[p], ℤ_[p]))) N,
      ← Finset.sum_range_add_sum_Ico _ (by omega : n.1 + 1 ≤ N)]
    have htail : ∑ m ∈ Finset.Ico (n.1 + 1) N,
        mahlerToModifiedEntry p m n.1 • (mahler m : C(ℤ_[p], ℤ_[p])) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      rw [mahlerToModifiedEntry_eq_zero_of_lt p (by omega), zero_smul]
    rw [htail, add_zero]
  -- Mahler basis isometry gives `‖f‖₊ = sup_{m : Fin N} ‖d m‖₊`:
  have hnorm_f : ‖f‖₊ = Finset.univ.sup (fun m : Fin N ↦ ‖d m‖₊) := by
    apply le_antisymm
    · rw [hf_eq, ← NNReal.coe_le_coe, coe_nnNorm]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m hm ↦ ?_
      have h1 : ‖d m • (mahler m.1 : C(ℤ_[p], ℤ_[p]))‖ = ‖d m‖ := by
        have heq : d m • (mahler m.1 : C(ℤ_[p], ℤ_[p])) = mahlerTerm (d m) m.1 := by
          ext x; simp [mahlerTerm_apply]; ring
        rw [heq, norm_mahlerTerm]
      rw [h1]
      exact_mod_cast Finset.le_sup (f := fun j : Fin N ↦ ‖d j‖₊) hm
    · refine Finset.sup_le fun m _ ↦ ?_
      have hdm : Δ_[1]^[m.1] f 0 = d m := by
        rw [hf_eq, ContinuousMap.coe_sum, fwdDiff_iter_finsetSum]
        simp only [Finset.sum_apply]
        have hterm : ∀ j : Fin N, Δ_[1]^[m.1] (d j • (mahler j.1 : C(ℤ_[p], ℤ_[p]))) 0 =
            if j = m then d m else 0 := by
          intro j
          have hchoose : Δ_[1]^[m.1] (mahler j.1 : C(ℤ_[p], ℤ_[p])) 0 =
              if m.1 = j.1 then 1 else 0 := by
            rw [fwdDiff_iter_eq_sum_shift]
            have hnat : ∑ k ∈ Finset.range (m.1 + 1),
                ((-1 : ℤ) ^ (m.1 - k) * (m.1.choose k : ℤ)) •
                  mahler j.1 ((0 : ℤ_[p]) + k • 1) =
                ((Δ_[1]^[m.1] (fun k : ℕ ↦ (k.choose j.1 : ℤ)) 0 : ℤ) : ℤ_[p]) := by
              rw [fwdDiff_iter_eq_sum_shift]
              push_cast
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hk : (0 : ℤ_[p]) + k • (1 : ℤ_[p]) = (k : ℤ_[p]) := by simp
              rw [hk, mahler_natCast_eq]
              simp [zsmul_eq_mul]
            rw [hnat, fwdDiff_iter_choose_zero]
            split_ifs <;> simp
          have hsmul : Δ_[1]^[m.1] (d j • (mahler j.1 : C(ℤ_[p], ℤ_[p]))) 0 =
              d j * Δ_[1]^[m.1] (mahler j.1 : C(ℤ_[p], ℤ_[p])) 0 := by
            rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [smul_eq_mul, zsmul_eq_mul]
            ring
          rw [hsmul, hchoose]
          split_ifs with h1 h2 h2
          · subst h2; ring
          · exact False.elim (h2 (Fin.ext h1.symm))
          · subst h2; exact False.elim (h1 rfl)
          · ring
        simp_rw [hterm]
        simp
      rw [← hdm, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
      exact IsUltrametricDist.norm_fwdDiff_iter_apply_le 1 f 0 m.1
  -- Since `B` and `B⁻¹` have entries in `ℤ_[p]` (`‖·‖₊ ≤ 1`), `sup ‖d m‖₊ = sup ‖c n‖₊`:
  rw [hnorm_f]
  have hsup_range : (Finset.range N).sup (fun n ↦ ‖c n‖₊) =
      Finset.univ.sup (fun n : Fin N ↦ ‖c n.1‖₊) := by
    apply le_antisymm
    · refine Finset.sup_le fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      exact Finset.le_sup (f := fun j : Fin N ↦ ‖c j.1‖₊) (Finset.mem_univ ⟨n, hn⟩)
    · refine Finset.sup_le fun n _ ↦ ?_
      exact Finset.le_sup (f := fun j ↦ ‖c j‖₊) (Finset.mem_range.mpr n.2)
  rw [hsup_range]
  apply le_antisymm
  · refine Finset.sup_le fun m _ ↦ ?_
    dsimp [d]
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ ↦ ?_
    calc
      ‖mahlerToModifiedEntry p m.1 n.1 * c n.1‖
        = ‖mahlerToModifiedEntry p m.1 n.1‖ * ‖c n.1‖ := norm_mul _ _
      _ ≤ 1 * ‖c n.1‖ := mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = ‖c n.1‖ := one_mul _
      _ ≤ ↑(Finset.univ.sup (fun j : Fin N ↦ ‖c j.1‖₊)) := by
          exact_mod_cast Finset.le_sup (f := fun j : Fin N ↦ ‖c j.1‖₊) (Finset.mem_univ n)
  · have hdet := isUnit_det_mahlerToModifiedMatrix p N
    have hinv_mul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
    refine Finset.sup_le fun n _ ↦ ?_
    have hcn : c n.1 = ∑ m : Fin N, B⁻¹ n m * d m := by
      dsimp [d]
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin N,
          (∑ m : Fin N, B⁻¹ n m * mahlerToModifiedEntry p m.1 j.1) * c j.1 =
            if n = j then c n.1 else 0 := by
        intro j
        have hmat : ∑ m : Fin N, B⁻¹ n m * mahlerToModifiedEntry p m.1 j.1 =
            (B⁻¹ * B) n j := rfl
        rw [hmat, hinv_mul, Matrix.one_apply]
        split_ifs with hnj <;> simp [hnj]
      simp_rw [← Finset.sum_mul, h1]
      simp
    rw [hcn, ← NNReal.coe_le_coe, coe_nnNorm]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m _ ↦ ?_
    calc
      ‖B⁻¹ n m * d m‖ = ‖B⁻¹ n m‖ * ‖d m‖ := norm_mul _ _
      _ ≤ 1 * ‖d m‖ := mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = ‖d m‖ := one_mul _
      _ ≤ ↑(Finset.univ.sup (fun j : Fin N ↦ ‖d j‖₊)) := by
          exact_mod_cast Finset.le_sup (f := fun j : Fin N ↦ ‖d j‖₊) (Finset.mem_univ m)

/-- Dense `ℤ_[p]`-linear span of `{modifiedMahlerMap p n | n : ℕ}` in `C(ℤ_[p], ℤ_[p])`. -/
theorem dense_span_modifiedMahlerMap (p : ℕ) [Fact p.Prime] :
    Dense (Submodule.span ℤ_[p] (Set.range (modifiedMahlerMap p)) : Set C(ℤ_[p], ℤ_[p])) := by
  have hmahler := PadicInt.dense_span_mahler (p := p) (R := ℤ_[p])
  refine hmahler.mono ?_
  rw [SetLike.coe_subset_coe, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have h1 : (mahler k : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], ℤ_[p])) = mahler k := by
    ext x; simp
  dsimp only
  rw [SetLike.mem_coe, h1, mahler_eq_sum_modifiedMahlerMap_fin p k]
  exact Submodule.sum_mem _ fun n _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n.1, rfl⟩)

/-- Left-multiplying a matrix `Q` over an ultrametric `ℤ_[p]`-normed algebra `R` by an
upper-triangular `ℤ_[p]`-matrix `U` preserves refined `D(m, n) + m - ⌊n / p⌋` norm bounds. -/
theorem norm_upperTriangular_mul_le_refinedHalo {p : ℕ} [Fact p.Prime] {R : Type*}
    [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [NormOneClass R]
    [IsUltrametricDist R] {N : ℕ} (U : Matrix (Fin N) (Fin N) ℤ_[p]) (hU : U.IsUpperTriangular)
    (Q : Matrix (Fin N) (Fin N) R)
    (hQ : ∀ ℓ n : Fin N,
      ‖Q ℓ n‖ ≤ (p : ℝ) ^ (- ((ℓ.1 : ℤ) - (n.1 / p : ℤ) + (shiftedCarryCount p ℓ.1 n.1 : ℤ)))) :
    ∀ m n : Fin N,
      ‖(U.map (algebraMap ℤ_[p] R) * Q) m n‖ ≤
        (p : ℝ) ^ (- ((m.1 : ℤ) - (n.1 / p : ℤ) + (shiftedCarryCount p m.1 n.1 : ℤ))) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  intro m n
  rw [Matrix.mul_apply]
  have hnonneg : (0 : ℝ) ≤
      (p : ℝ) ^ (- ((m.1 : ℤ) - (n.1 / p : ℤ) + (shiftedCarryCount p m.1 n.1 : ℤ))) :=
    zpow_nonneg (by positivity) _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hnonneg fun ℓ _ ↦ ?_
  rw [Matrix.map_apply]
  by_cases hlt : ℓ < m
  · rw [hU hlt, map_zero, zero_mul, norm_zero]
    exact hnonneg
  · push Not at hlt
    have hmℓ : m.1 ≤ ℓ.1 := hlt
    have hmono := shiftedCarryCount_add_mono hp.two_le hmℓ n.1
    have hexp_le :
        - ((ℓ.1 : ℤ) - (n.1 / p : ℤ) + (shiftedCarryCount p ℓ.1 n.1 : ℤ)) ≤
          - ((m.1 : ℤ) - (n.1 / p : ℤ) + (shiftedCarryCount p m.1 n.1 : ℤ)) := by
      omega
    have halg_le : ‖algebraMap ℤ_[p] R (U m ℓ)‖ ≤ 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (norm_smul_le (U m ℓ) (1 : R)).trans
        (by rw [norm_one, mul_one]; exact PadicInt.norm_le_one _)
    calc
      ‖algebraMap ℤ_[p] R (U m ℓ) * Q ℓ n‖
        ≤ ‖algebraMap ℤ_[p] R (U m ℓ)‖ * ‖Q ℓ n‖ := norm_mul_le _ _
      _ ≤ 1 * ‖Q ℓ n‖ := mul_le_mul_of_nonneg_right halg_le (norm_nonneg _)
      _ = ‖Q ℓ n‖ := one_mul _
      _ ≤ (p : ℝ) ^ (- ((ℓ.1 : ℤ) - (n.1 / p : ℤ) + (shiftedCarryCount p ℓ.1 n.1 : ℤ))) :=
          hQ ℓ n
      _ ≤ (p : ℝ) ^ (- ((m.1 : ℤ) - (n.1 / p : ℤ) + (shiftedCarryCount p m.1 n.1 : ℤ))) :=
          zpow_le_zpow_right₀ hp1 hexp_le

/-! ### 4. Monomial-to-modified-Mahler matrix `Y`, its inverse, and Iwahori Möbius estimate -/

/-- `(m, n)`-entry `Y_{m, n} = coeff m (modifiedMahlerPoly p n) ∈ ℚ`. -/
noncomputable def modifiedMahlerCoeffEntry (p m n : ℕ) : ℚ :=
  (modifiedMahlerPoly p n).coeff m

theorem modifiedMahlerCoeffEntry_eq (p m n : ℕ) :
    modifiedMahlerCoeffEntry p m n = (modifiedMahlerPoly p n).coeff m := by
  rfl

theorem modifiedMahlerCoeffEntry_eq_zero_of_lt {p : ℕ} (hp : 2 ≤ p) {m n : ℕ} (hmn : n < m) :
    modifiedMahlerCoeffEntry p m n = 0 := by
  unfold modifiedMahlerCoeffEntry
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (by rwa [modifiedMahlerPoly_natDegree hp n])

theorem modifiedMahlerCoeffEntry_eq_zero_of_not_dvd {p : ℕ} (hp : 2 ≤ p) {m n : ℕ}
    (hndvd : ¬ ((p - 1) ∣ (n - m))) :
    modifiedMahlerCoeffEntry p m n = 0 := by
  by_cases hlt : n < m
  · exact modifiedMahlerCoeffEntry_eq_zero_of_lt hp hlt
  · push Not at hlt
    by_contra hne
    have hmod := modifiedMahlerPoly_coeff_modeq hp n m hne
    exact hndvd ((Nat.modEq_iff_dvd' hlt).mp hmod)

/-- Truncated `N × N` matrix `Y_N ∈ M_N(ℚ)` with `(m, n)`-entry `Y_{m, n}`. -/
noncomputable def modifiedMahlerCoeffMatrix (p N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun m n ↦ modifiedMahlerCoeffEntry p m.1 n.1

theorem modifiedMahlerCoeffMatrix_apply (p N : ℕ) (m n : Fin N) :
    modifiedMahlerCoeffMatrix p N m n = modifiedMahlerCoeffEntry p m.1 n.1 := by
  rfl

theorem isUpperTriangular_modifiedMahlerCoeffMatrix {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    (modifiedMahlerCoeffMatrix p N).IsUpperTriangular := by
  intro m n hnm
  exact modifiedMahlerCoeffEntry_eq_zero_of_lt hp hnm

private def HasYPrimeBound (p N : ℕ) (P : Polynomial ℚ) : Prop :=
  (∀ m : ℕ, P.coeff m ≠ 0 → m ≤ N) ∧
    ∀ m : ℕ, m ≤ N → P.coeff m ≠ 0 →
      -(((N - m) / (p ^ 2 - p) : ℕ) : ℤ) - (((m / p)!).factorization p : ℤ) ≤
        padicValRat p (P.coeff m)

private lemma hasYPrimeBound_zero (p N : ℕ) : HasYPrimeBound p N 0 :=
  ⟨fun _ h ↦ False.elim (h (by simp)), fun _ _ h ↦ False.elim (h (by simp))⟩

private lemma hasYPrimeBound_add {p N : ℕ} [Fact p.Prime] {P Q : Polynomial ℚ}
    (hP : HasYPrimeBound p N P) (hQ : HasYPrimeBound p N Q) :
    HasYPrimeBound p N (P + Q) := by
  refine ⟨fun m hm ↦ ?_, fun m hm hne ↦ ?_⟩
  · rw [coeff_add] at hm
    by_cases hp0 : P.coeff m = 0
    · rw [hp0, zero_add] at hm; exact hQ.1 m hm
    · exact hP.1 m hp0
  · rw [coeff_add] at hne ⊢
    by_cases hp0 : P.coeff m = 0
    · rw [hp0, zero_add] at hne ⊢; exact hQ.2 m hm hne
    · by_cases hq0 : Q.coeff m = 0
      · rw [hq0, add_zero] at hne ⊢; exact hP.2 m hm hne
      · exact (le_min (hP.2 m hm hp0) (hQ.2 m hm hq0)).trans
          (padicValRat.min_le_padicValRat_add hne)

private lemma hasYPrimeBound_smul_of_nonneg {p N : ℕ} [Fact p.Prime] {c : ℚ}
    (hc : c = 0 ∨ 0 ≤ padicValRat p c) {P : Polynomial ℚ} (hP : HasYPrimeBound p N P) :
    HasYPrimeBound p N (C c * P) := by
  rcases eq_or_ne c 0 with rfl | hc_ne
  · simpa using hasYPrimeBound_zero p N
  · have hc_ge : 0 ≤ padicValRat p c := hc.resolve_left hc_ne
    refine ⟨fun m hm ↦ ?_, fun m hm hne ↦ ?_⟩
    · rw [coeff_C_mul] at hm
      exact hP.1 m (right_ne_zero_of_mul hm)
    · rw [coeff_C_mul] at hne ⊢
      have hPm_ne := right_ne_zero_of_mul hne
      rw [padicValRat.mul hc_ne hPm_ne]
      linarith [hP.2 m hm hPm_ne]

private lemma hasYPrimeBound_mul {p N₁ N₂ : ℕ} [Fact p.Prime] {P₁ P₂ : Polynomial ℚ}
    (hP₁ : HasYPrimeBound p N₁ P₁) (hP₂ : HasYPrimeBound p N₂ P₂) :
    HasYPrimeBound p (N₁ + N₂) (P₁ * P₂) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun m hm ↦ ?_, fun m hm hne ↦ ?_⟩
  · rw [coeff_mul] at hm
    obtain ⟨ab, hab_mem, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have h1 := hP₁.1 ab.1 (left_ne_zero_of_mul hab_ne)
    have h2 := hP₂.1 ab.2 (right_ne_zero_of_mul hab_ne)
    have hsum := Finset.mem_antidiagonal.mp hab_mem
    omega
  · rw [coeff_mul] at hne ⊢
    -- Bound finite sum by Ultrametric min over nonzero summands:
    set B := -(((N₁ + N₂ - m) / (p ^ 2 - p) : ℕ) : ℤ) - (((m / p)!).factorization p : ℤ)
      with hB_def
    have hterm : ∀ ab ∈ Finset.antidiagonal m,
        P₁.coeff ab.1 * P₂.coeff ab.2 ≠ 0 → B ≤ padicValRat p (P₁.coeff ab.1 * P₂.coeff ab.2) := by
      intro ab hab hmul_ne
      have ha_ne := left_ne_zero_of_mul hmul_ne
      have hb_ne := right_ne_zero_of_mul hmul_ne
      have ha_le := hP₁.1 ab.1 ha_ne
      have hb_le := hP₂.1 ab.2 hb_ne
      have hab_eq := Finset.mem_antidiagonal.mp hab
      rw [padicValRat.mul ha_ne hb_ne]
      have hv1 := hP₁.2 ab.1 ha_le ha_ne
      have hv2 := hP₂.2 ab.2 hb_le hb_ne
      have hdiv_sub :
          (N₁ - ab.1) / (p ^ 2 - p) + (N₂ - ab.2) / (p ^ 2 - p) ≤
            (N₁ + N₂ - m) / (p ^ 2 - p) := by
        have hsum_sub : (N₁ - ab.1) + (N₂ - ab.2) = N₁ + N₂ - m := by omega
        rw [← hsum_sub]
        set K := p ^ 2 - p
        by_cases hK : K = 0
        · simp [hK]
        · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
          rw [Nat.le_div_iff_mul_le hK_pos, add_mul]
          have := Nat.div_mul_le_self (N₁ - ab.1) K
          have := Nat.div_mul_le_self (N₂ - ab.2) K
          linarith
      have hfac_sub :
          ((ab.1 / p)!).factorization p + ((ab.2 / p)!).factorization p ≤
            ((m / p)!).factorization p := by
        set u := ab.1 / p
        set v := ab.2 / p
        have huv_le : u + v ≤ m / p := by
          rw [← hab_eq]
          have := Nat.div_mul_le_self ab.1 p
          have := Nat.div_mul_le_self ab.2 p
          rw [Nat.le_div_iff_mul_le hp.pos, add_mul]
          dsimp [u, v]
          linarith
        have hdvd1 : u ! * v ! ∣ (u + v)! :=
          ⟨(u + v).choose u, by
            have h := (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right u v)).symm
            rw [Nat.add_sub_cancel_left] at h
            linarith⟩
        have hdvd2 : (u + v)! ∣ (m / p)! := Nat.factorial_dvd_factorial huv_le
        have hle := (Nat.factorization_le_iff_dvd
          (mul_ne_zero (Nat.factorial_ne_zero u) (Nat.factorial_ne_zero v))
          (Nat.factorial_ne_zero (m / p))).mpr (dvd_trans hdvd1 hdvd2) p
        rwa [Nat.factorization_mul (Nat.factorial_ne_zero u) (Nat.factorial_ne_zero v),
          Finsupp.coe_add, Pi.add_apply] at hle
      rw [hB_def]
      have hdiv_z :
          (((N₁ - ab.1) / (p ^ 2 - p) : ℕ) : ℤ) + (((N₂ - ab.2) / (p ^ 2 - p) : ℕ) : ℤ) ≤
            (((N₁ + N₂ - m) / (p ^ 2 - p) : ℕ) : ℤ) := by
        exact_mod_cast hdiv_sub
      have hfac_z :
          (((ab.1 / p)!).factorization p : ℤ) + (((ab.2 / p)!).factorization p : ℤ) ≤
            (((m / p)!).factorization p : ℤ) := by
        exact_mod_cast hfac_sub
      linarith
    -- Induction on finite sum for `padicValRat`:
    revert hne hterm
    generalize Finset.antidiagonal m = S
    induction S using Finset.induction_on with
    | empty => intro hne; exact False.elim (hne (by simp))
    | @insert x s hxs ih =>
      intro hne hterm
      rw [Finset.sum_insert hxs] at hne ⊢
      by_cases hx0 : P₁.coeff x.1 * P₂.coeff x.2 = 0
      · rw [hx0, zero_add] at hne ⊢
        exact ih hne fun y hy ↦ hterm y (Finset.mem_insert_of_mem hy)
      · by_cases hs0 : ∑ y ∈ s, P₁.coeff y.1 * P₂.coeff y.2 = 0
        · rw [hs0, add_zero]
          exact hterm x (Finset.mem_insert_self x s) hx0
        · have h1 := hterm x (Finset.mem_insert_self x s) hx0
          have h2 := ih hs0 fun y hy ↦ hterm y (Finset.mem_insert_of_mem hy)
          exact (le_min h1 h2).trans (padicValRat.min_le_padicValRat_add hne)

private lemma hasYPrimeBound_pow {p N : ℕ} [Fact p.Prime] {P : Polynomial ℚ}
    (hP : HasYPrimeBound p N P) :
    ∀ k : ℕ, HasYPrimeBound p (k * N) (P ^ k)
  | 0 => by
    refine ⟨fun m hm ↦ ?_, fun m hm hne ↦ ?_⟩
    · rw [pow_zero, coeff_one] at hm
      split_ifs at hm with h0
      · subst h0; simp
      · exact False.elim (hm rfl)
    · rw [pow_zero, coeff_one] at hne ⊢
      split_ifs at hne with h0
      · subst h0; simp
      · exact False.elim (hne rfl)
  | k + 1 => by
    have heq : (k + 1) * N = k * N + N := by ring
    rw [heq, pow_succ]
    exact hasYPrimeBound_mul (hasYPrimeBound_pow hP k) hP

private lemma hasYPrimeBound_fermatScaled {p : ℕ} [Fact p.Prime] (i : ℕ) :
    HasYPrimeBound p (p ^ i) (C ((p : ℚ) ^ (p ^ i / p)) * fermatIterPoly p i) := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hp_q_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  induction i with
  | zero =>
    have hdiv0 : 1 / p = 0 := Nat.div_eq_of_lt hp2
    simp only [hdiv0, pow_zero, map_one, one_mul, fermatIterPoly_zero]
    refine ⟨fun m hm ↦ ?_, fun m hm hne ↦ ?_⟩
    · rw [coeff_X] at hm
      split_ifs at hm with h1
      · subst h1; simp
      · exact False.elim (hm rfl)
    · rw [coeff_X] at hne ⊢
      split_ifs at hne with h1
      · subst h1
        have h1p : 1 / p = 0 := Nat.div_eq_of_lt hp2
        simp [h1p]
      · exact False.elim (hne rfl)
  | succ i ih =>
    set F := C ((p : ℚ) ^ (p ^ i / p)) * fermatIterPoly p i
    have hF_modeq : ∀ m, F.coeff m ≠ 0 → m ≡ 1 [MOD (p - 1)] ∧ 1 ≤ m := by
      intro m hm
      rw [coeff_C_mul] at hm
      exact fermatIterPoly_coeff_modeq hp2 i m (right_ne_zero_of_mul hm)
    have hdiv_succ : p ^ (i + 1) / p = p ^ i := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hdiv_succ, fermatIterPoly_succ]
    -- Rewrite `p^(p^i) * f_{i+1}` in terms of `F`:
    have hexp_split : p * (p ^ i / p) ≤ p ^ i := Nat.mul_div_le (p ^ i) p
    set e := p ^ i - p * (p ^ i / p)
    have hpi_eq : p ^ i = p * (p ^ i / p) + e := by omega
    have hpoly_id :
        C ((p : ℚ) ^ (p ^ i)) * ((fermatIterPoly p i ^ p - fermatIterPoly p i) * C (p : ℚ)⁻¹) =
          C ((p : ℚ) ^ e * (p : ℚ)⁻¹) * F ^ p +
            -(C ((p : ℚ) ^ (p ^ i - p ^ i / p - 1)) * F) := by
      dsimp [F]
      rw [mul_pow, ← C_pow, ← pow_mul]
      by_cases hi0 : i = 0
      · subst hi0
        have h1p : 1 / p = 0 := Nat.div_eq_of_lt hp2
        have he1 : e = 1 := by dsimp [e]; simp [h1p]
        simp only [pow_zero, h1p, he1, pow_one, Nat.sub_zero, Nat.sub_self, C_1, one_mul]
        ext m
        simp only [coeff_C_mul, coeff_mul_C, coeff_sub, coeff_add, coeff_neg]
        field_simp
        ring
      · have hpi_div : p ^ i / p = p ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ hp.pos]
        have he0 : e = 0 := by
          dsimp [e]
          rw [hpi_div, mul_comm, ← pow_succ, show i - 1 + 1 = i by omega, Nat.sub_self]
        have hsub_exp : (p ^ i - p ^ i / p - 1) + p ^ i / p + 1 = p ^ i := by
          rw [hpi_div]
          have hp_pow_pos : 1 ≤ p ^ (i - 1) := Nat.one_le_pow _ _ hp.pos
          have : p ^ (i - 1) + 1 ≤ p ^ i := by
            conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
            nlinarith
          omega
        rw [he0, pow_zero, one_mul]
        ext m
        simp only [coeff_C_mul, coeff_mul_C, coeff_sub, coeff_add, coeff_neg]
        have hpow_cancel :
            (p : ℚ) ^ (p ^ i - p ^ i / p - 1) * (p : ℚ) ^ (p ^ i / p) =
              (p : ℚ) ^ (p ^ i) * (p : ℚ)⁻¹ := by
          calc
            (p : ℚ) ^ (p ^ i - p ^ i / p - 1) * (p : ℚ) ^ (p ^ i / p)
              = (p : ℚ) ^ ((p ^ i - p ^ i / p - 1) + p ^ i / p) * ((p : ℚ) * (p : ℚ)⁻¹) := by
                rw [← pow_add, mul_inv_cancel₀ hp_q_ne, mul_one]
            _ = (p : ℚ) ^ ((p ^ i - p ^ i / p - 1) + p ^ i / p + 1) * (p : ℚ)⁻¹ := by
                rw [pow_succ]; ring
            _ = (p : ℚ) ^ (p ^ i) * (p : ℚ)⁻¹ := by rw [hsub_exp]
        rw [← mul_assoc ((p : ℚ) ^ (p ^ i - p ^ i / p - 1)), hpow_cancel]
        have hpmul : p ^ i / p * p = p ^ i := by
          rw [hpi_div, ← pow_succ, show i - 1 + 1 = i by omega]
        rw [hpmul]
        ring
    rw [hpoly_id]
    by_cases hi0 : i = 0
    · subst hi0
      have h1p : 1 / p = 0 := Nat.div_eq_of_lt hp2
      have he1 : e = 1 := by dsimp [e]; simp [h1p]
      have hF : F = X := by dsimp [F]; simp [h1p]
      rw [Nat.zero_add, pow_one]
      simp only [he1, hF, h1p, pow_zero, pow_one, mul_inv_cancel₀ hp_q_ne, Nat.sub_zero,
        Nat.sub_self, map_one, one_mul]
      -- Directly check `X ^ p - X` for `N = p`:
      refine ⟨fun m hm ↦ ?_, fun m hm hne ↦ ?_⟩
      · rw [← sub_eq_add_neg, coeff_sub, coeff_X_pow, coeff_X] at hm
        by_cases hmp : m = p
        · omega
        · by_cases hm1 : m = 1
          · omega
          · exfalso
            apply hm
            have h1m : 1 ≠ m := Ne.symm hm1
            simp [hmp, h1m]
      · rw [← sub_eq_add_neg, coeff_sub, coeff_X_pow, coeff_X] at hne ⊢
        by_cases hmp : m = p
        · subst m
          have h1p_ne : 1 ≠ p := by omega
          simp [h1p_ne, Nat.div_self hp.pos]
        · by_cases hm1 : m = 1
          · subst m
            have h1_ne_p : (1 : ℕ) ≠ p := by omega
            have hdiv0 : (p - 1) / (p ^ 2 - p) = 0 := by
              apply Nat.div_eq_of_lt
              have hK : p ^ 2 - p = p * (p - 1) := by
                have hp1_le := hp.one_le
                have hp_sq : p ≤ p ^ 2 := by nlinarith
                zify [hp1_le, hp_sq]; ring
              rw [hK]
              exact lt_mul_of_one_lt_left (by omega) hp.one_lt
            have h1p0 : 1 / p = 0 := Nat.div_eq_of_lt hp2
            simp [h1_ne_p, hdiv0, h1p0]
          · exfalso
            apply hne
            have h1m : 1 ≠ m := Ne.symm hm1
            simp [hmp, h1m]
    · -- Case `i ≥ 1`:
      have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hpi_div : p ^ i / p = p ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ hp.pos]
      have he0 : e = 0 := by
        dsimp [e]
        rw [hpi_div, mul_comm, ← pow_succ, show i - 1 + 1 = i by omega, Nat.sub_self]
      rw [he0, pow_zero, one_mul]
      -- Second summand `-(C (p ^ ...) * F)` satisfies `HasYPrimeBound p (p ^ (i + 1))`:
      have hsecond : HasYPrimeBound p (p ^ (i + 1))
          (-(C ((p : ℚ) ^ (p ^ i - p ^ i / p - 1)) * F)) := by
        set E := p ^ i - p ^ i / p - 1
        refine ⟨fun m hm ↦ ?_, fun m hm hne ↦ ?_⟩
        · rw [coeff_neg, neg_ne_zero, coeff_C_mul] at hm
          have hm_le := ih.1 m (right_ne_zero_of_mul hm)
          have : p ^ i ≤ p ^ (i + 1) := Nat.pow_le_pow_right hp.pos (by omega)
          omega
        · rw [coeff_neg, neg_ne_zero, coeff_C_mul] at hne
          rw [coeff_neg, padicValRat.neg, coeff_C_mul]
          have hFm_ne := right_ne_zero_of_mul hne
          have hm_le := ih.1 m hFm_ne
          rw [padicValRat.mul (pow_ne_zero _ hp_q_ne) hFm_ne, padicValRat.pow,
            padicValRat.self hp.one_lt, mul_one]
          have hih := ih.2 m hm_le hFm_ne
          have hmono_div : (p ^ i - m) / (p ^ 2 - p) ≤ (p ^ (i + 1) - m) / (p ^ 2 - p) :=
            Nat.div_le_div_right
              (Nat.sub_le_sub_right (Nat.pow_le_pow_right hp.pos (Nat.le_succ i)) m)
          have hmono_z :
              (((p ^ i - m) / (p ^ 2 - p) : ℕ) : ℤ) ≤
                (((p ^ (i + 1) - m) / (p ^ 2 - p) : ℕ) : ℤ) := by
            exact_mod_cast hmono_div
          have hE_nonneg : (0 : ℤ) ≤ (E : ℤ) := Nat.cast_nonneg E
          linarith
      -- First summand `C p⁻¹ * F ^ p`: induct over monomials of `F` using `(A + B)^p`!
      have hbinom_step : ∀ A B : Polynomial ℚ,
          HasYPrimeBound p (p ^ i) A → HasYPrimeBound p (p ^ i) B →
          HasYPrimeBound p (p ^ (i + 1)) (C (p : ℚ)⁻¹ * A ^ p) →
          HasYPrimeBound p (p ^ (i + 1)) (C (p : ℚ)⁻¹ * B ^ p) →
          HasYPrimeBound p (p ^ (i + 1)) (C (p : ℚ)⁻¹ * (A + B) ^ p) := by
        intro A B hA hB hAp hBp
        have hexpand : C (p : ℚ)⁻¹ * (A + B) ^ p =
            C (p : ℚ)⁻¹ * A ^ p + C (p : ℚ)⁻¹ * B ^ p +
              ∑ k ∈ Finset.Ico 1 p,
                C ((p.choose k : ℚ) * (p : ℚ)⁻¹) * (A ^ k * B ^ (p - k)) := by
          rw [Commute.add_pow (Commute.all A B) p, Finset.sum_range_succ,
            Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
          have hsplit0 : ∑ k ∈ Finset.range p, A ^ k * B ^ (p - k) * ↑(p.choose k) =
              B ^ p + ∑ k ∈ Finset.Ico 1 p, A ^ k * B ^ (p - k) * ↑(p.choose k) := by
            have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
              ext x; simp [Finset.mem_range, Finset.mem_Ico]; omega
            rw [hrange, Finset.sum_insert (by simp)]
            simp
          rw [hsplit0, mul_add, mul_add, Finset.mul_sum]
          have hsum_eq :
              ∑ k ∈ Finset.Ico 1 p, C (p : ℚ)⁻¹ * (A ^ k * B ^ (p - k) * ↑(p.choose k)) =
                ∑ k ∈ Finset.Ico 1 p,
                  C ((p.choose k : ℚ) * (p : ℚ)⁻¹) * (A ^ k * B ^ (p - k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [C_mul, ← map_natCast C]
            ring
          rw [hsum_eq]
          ring
        rw [hexpand]
        refine hasYPrimeBound_add (hasYPrimeBound_add hAp hBp) ?_
        -- Induction over `Finset.Ico 1 p`:
        have hmid : ∀ k ∈ Finset.Ico 1 p,
            HasYPrimeBound p (p ^ (i + 1))
              (C ((p.choose k : ℚ) * (p : ℚ)⁻¹) * (A ^ k * B ^ (p - k))) := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hdvd : p ∣ p.choose k := by
            have hnot_dvd_fac : ∀ t < p, ¬ p ∣ t ! := by
              intro t
              induction t with
              | zero =>
                intro _ h
                rw [Nat.factorial_zero] at h
                have := Nat.le_of_dvd Nat.one_pos h
                omega
              | succ t iht =>
                intro hlt
                rw [Nat.factorial_succ]
                exact mt hp.dvd_mul.mp (by
                  push Not
                  exact ⟨fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega), iht (by omega)⟩)
            have h1 : p.choose k * (k ! * (p - k)!) = p ! := by
              rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk.2.le]
            have hpfac : p ∣ p ! := Nat.dvd_factorial hp.pos le_rfl
            rw [← h1] at hpfac
            have hnot1 : ¬ p ∣ k ! := hnot_dvd_fac k hk.2
            have hnot2 : ¬ p ∣ (p - k)! := hnot_dvd_fac (p - k) (by omega)
            exact (hp.dvd_mul.mp hpfac).resolve_right
              (mt hp.dvd_mul.mp (by push Not; exact ⟨hnot1, hnot2⟩))
          rcases hdvd with ⟨u, hu⟩
          have hc_eq : (p.choose k : ℚ) * (p : ℚ)⁻¹ = (u : ℚ) := by
            rw [hu]; push_cast; field_simp [hp_q_ne]
          rw [hc_eq]
          have hpow_eq : p ^ (i + 1) = k * p ^ i + (p - k) * p ^ i := by
            rw [pow_succ', ← add_mul, Nat.add_sub_of_le hk.2.le]
          rw [hpow_eq]
          refine hasYPrimeBound_smul_of_nonneg (Or.inr (by simp)) ?_
          exact hasYPrimeBound_mul (hasYPrimeBound_pow hA k) (hasYPrimeBound_pow hB (p - k))
        clear hexpand
        revert hmid
        generalize Finset.Ico 1 p = I
        intro hmid
        induction I using Finset.induction_on with
        | empty => simpa using hasYPrimeBound_zero p (p ^ (i + 1))
        | @insert k s hks ihs =>
          rw [Finset.sum_insert hks]
          exact hasYPrimeBound_add (hmid k (Finset.mem_insert_self k s))
            (ihs fun j hj ↦ hmid j (Finset.mem_insert_of_mem hj))
      -- Check single monomial `C (F.coeff r) * X ^ r`:
      have hmono_step : ∀ r ∈ (Finset.range (p ^ i + 1)).filter (fun r ↦ F.coeff r ≠ 0),
          HasYPrimeBound p (p ^ i) (C (F.coeff r) * X ^ r) ∧
            HasYPrimeBound p (p ^ (i + 1)) (C (p : ℚ)⁻¹ * (C (F.coeff r) * X ^ r) ^ p) := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rcases hr with ⟨hr_lt, hr_ne⟩
        have hr_le : r ≤ p ^ i := by omega
        obtain ⟨hr_mod, hr_pos⟩ := hF_modeq r hr_ne
        refine ⟨⟨fun m hm ↦ ?_, fun m _ hne ↦ ?_⟩, ?_⟩
        · rw [coeff_C_mul, coeff_X_pow] at hm
          split_ifs at hm with hmr
          · subst m; exact hr_le
          · exact False.elim (hm (mul_zero _))
        · rw [coeff_C_mul, coeff_X_pow] at hne ⊢
          split_ifs at hne ⊢ with hmr
          · subst m; rw [mul_one]; exact ih.2 r hr_le hr_ne
          · exact False.elim (hne (mul_zero _))
        · have hpow_m : C (p : ℚ)⁻¹ * (C (F.coeff r) * X ^ r) ^ p =
              C ((p : ℚ)⁻¹ * F.coeff r ^ p) * X ^ (r * p) := by
            rw [mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, ← C_mul]
          rw [hpow_m]
          refine ⟨fun m hm ↦ ?_, fun m _ hne ↦ ?_⟩
          · rw [coeff_C_mul, coeff_X_pow] at hm
            split_ifs at hm with hmrp
            · subst m
              rw [pow_succ]
              exact Nat.mul_le_mul_right p hr_le
            · exact False.elim (hm (mul_zero _))
          · rw [coeff_C_mul, coeff_X_pow] at hne ⊢
            split_ifs at hne ⊢ with hmrp
            · subst m
              rw [mul_one, padicValRat.mul (inv_ne_zero hp_q_ne) (pow_ne_zero p hr_ne),
                padicValRat.inv, padicValRat.self hp.one_lt, padicValRat.pow]
              have hih_r := ih.2 r hr_le hr_ne
              have hrp_div : (r * p) / p = r := Nat.mul_div_cancel r hp.pos
              rw [hrp_div]
              by_cases hr_ge_p : p ≤ r
              · have hfac_r := mul_factorization_factorial_div_add_one_le hp hr_ge_p
                have hdiv_p : (p ^ (i + 1) - r * p) / (p ^ 2 - p) ≥
                    p * ((p ^ i - r) / (p ^ 2 - p)) := by
                  have hsub_mul : p ^ (i + 1) - r * p = p * (p ^ i - r) := by
                    rw [pow_succ, ← Nat.sub_mul, mul_comm]
                  rw [hsub_mul]
                  set K := p ^ 2 - p
                  have hK_pos : 0 < K := Nat.sub_pos_of_lt (by nlinarith)
                  rw [ge_iff_le, Nat.le_div_iff_mul_le hK_pos]
                  calc
                    p * ((p ^ i - r) / K) * K = p * (((p ^ i - r) / K) * K) := by ring
                    _ ≤ p * (p ^ i - r) := Nat.mul_le_mul_left p (Nat.div_mul_le_self _ K)
                have hfac_rz :
                    (p : ℤ) * (((r / p)!).factorization p : ℤ) + 1 ≤
                      ((r !).factorization p : ℤ) := by
                  exact_mod_cast hfac_r
                have hdiv_pz :
                    (p : ℤ) * (((p ^ i - r) / (p ^ 2 - p) : ℕ) : ℤ) ≤
                      (((p ^ (i + 1) - r * p) / (p ^ 2 - p) : ℕ) : ℤ) := by
                  exact_mod_cast hdiv_p
                nlinarith
              · push Not at hr_ge_p
                have hr1 : r = 1 := by
                  have : r % (p - 1) = 1 % (p - 1) := hr_mod
                  rcases eq_or_lt_of_le (by omega : r ≤ p - 1) with rfl | hlt_p1
                  · rw [Nat.mod_self] at this
                    by_cases hp3 : p = 2
                    · omega
                    · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
                  · rwa [Nat.mod_eq_of_lt hlt_p1, Nat.mod_eq_of_lt (by omega)] at this
                subst hr1
                simp only [one_mul, Nat.factorial_one, Nat.factorization_one, Finsupp.coe_zero,
                  Pi.zero_apply, Nat.cast_zero, sub_zero]
                have h1p0 : 1 / p = 0 := Nat.div_eq_of_lt hp2
                rw [h1p0] at hih_r
                simp only [Nat.factorial_zero, Nat.factorization_one, Finsupp.coe_zero,
                  Pi.zero_apply, Nat.cast_zero, sub_zero] at hih_r
                have hid_div : p * ((p ^ i - 1) / (p ^ 2 - p)) + 1 =
                    (p ^ (i + 1) - p) / (p ^ 2 - p) := by
                  have hp1_le : 1 ≤ p := hp.one_le
                  have hK : p ^ 2 - p = p * (p - 1) := by
                    have hp_le_sq : p ≤ p ^ 2 := by nlinarith
                    zify [hp1_le, hp_le_sq]; ring
                  have hrhs : (p ^ (i + 1) - p) / (p ^ 2 - p) = (p ^ i - 1) / (p - 1) := by
                    have hnum : p ^ (i + 1) - p = p * (p ^ i - 1) := by
                      have hpi1 : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
                      have hpip : p ≤ p ^ i * p := by nlinarith
                      rw [pow_succ]; zify [hpi1, hpip]; ring
                    rw [hK, hnum, Nat.mul_div_mul_left _ _ hp.pos]
                  have hK' : p ^ 2 - p = (p - 1) * p := by rw [hK, mul_comm]
                  rw [hrhs, hK', ← Nat.div_div_eq_div_mul]
                  have hmod1 : ((p ^ i - 1) / (p - 1)) % p = 1 := by
                    have hgeom : (p - 1) * (∑ j ∈ Finset.range i, p ^ j) = p ^ i - 1 := by
                      clear * - hp
                      induction i with
                      | zero => simp
                      | succ k ihk =>
                        rw [Finset.sum_range_succ, mul_add, ihk, pow_succ]
                        have h1 := Nat.one_le_pow k p hp.pos
                        have h2 : 1 ≤ p ^ k * p := Nat.mul_pos h1 hp.pos
                        have hp1_le := hp.one_le
                        zify [hp1_le, h1, h2]; ring
                    have hq_eq : (p ^ i - 1) / (p - 1) = ∑ j ∈ Finset.range i, p ^ j := by
                      rw [← hgeom, Nat.mul_div_cancel_left _ (by omega)]
                    rw [hq_eq, show i = (i - 1) + 1 by omega, Finset.sum_range_succ']
                    simp only [pow_zero]
                    have hdvd_sum : p ∣ ∑ k ∈ Finset.range (i - 1), p ^ (k + 1) :=
                      Finset.dvd_sum fun k _ ↦ dvd_pow_self p (by omega)
                    rcases hdvd_sum with ⟨c, hc⟩
                    rw [hc, add_comm, mul_comm p c, Nat.add_mul_mod_self_right,
                      Nat.mod_eq_of_lt hp2]
                  have hdiv_mod := (Nat.div_add_mod ((p ^ i - 1) / (p - 1)) p).symm
                  rw [hmod1] at hdiv_mod
                  linarith
                have hid_div_z :
                    (p : ℤ) * (((p ^ i - 1) / (p ^ 2 - p) : ℕ) : ℤ) + 1 =
                      (((p ^ (i + 1) - p) / (p ^ 2 - p) : ℕ) : ℤ) := by
                  exact_mod_cast hid_div
                nlinarith
            · exact False.elim (hne (mul_zero _))
      -- Assemble `F = ∑ r ∈ S, C (F.coeff r) * X ^ r`:
      have hF_sum : F =
          ∑ r ∈ (Finset.range (p ^ i + 1)).filter (fun r ↦ F.coeff r ≠ 0),
            C (F.coeff r) * X ^ r := by
        ext m
        have hcoeff_sum : ∀ (T : Finset ℕ),
            (∑ r ∈ T, C (F.coeff r) * X ^ r).coeff m =
              ∑ r ∈ T, (C (F.coeff r) * X ^ r).coeff m := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a s has ihs => rw [Finset.sum_insert has, coeff_add, ihs, Finset.sum_insert has]
        rw [hcoeff_sum]
        simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hm_ne : F.coeff m = 0
        · rw [hm_ne]
          symm
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          split_ifs with hmr
          · subst m; exact hm_ne
          · rfl
        · have hm_le := ih.1 m hm_ne
          have hmem : m ∈ (Finset.range (p ^ i + 1)).filter (fun r ↦ F.coeff r ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_ne⟩
          rw [Finset.sum_eq_single m]
          · simp
          · intro r _ hrm; simp [Ne.symm hrm]
          · intro h; exact False.elim (h hmem)
      have hfirst : HasYPrimeBound p (p ^ (i + 1)) (C (p : ℚ)⁻¹ * F ^ p) := by
        rw [hF_sum]
        set S := (Finset.range (p ^ i + 1)).filter (fun r ↦ F.coeff r ≠ 0)
        have hS_ind : ∀ T ⊆ S,
            HasYPrimeBound p (p ^ i) (∑ r ∈ T, C (F.coeff r) * X ^ r) ∧
              HasYPrimeBound p (p ^ (i + 1))
                (C (p : ℚ)⁻¹ * (∑ r ∈ T, C (F.coeff r) * X ^ r) ^ p) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            intro _
            rw [Finset.sum_empty, zero_pow hp.ne_zero, mul_zero]
            exact ⟨hasYPrimeBound_zero _ _, hasYPrimeBound_zero _ _⟩
          | @insert r T hrT ihT =>
            intro hsub
            have hr_in : r ∈ S := hsub (Finset.mem_insert_self r T)
            have hT_sub : T ⊆ S := fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
            obtain ⟨hr1, hr2⟩ := hmono_step r hr_in
            obtain ⟨hT1, hT2⟩ := ihT hT_sub
            rw [Finset.sum_insert hrT]
            exact ⟨hasYPrimeBound_add hr1 hT1, hbinom_step _ _ hr1 hT1 hr2 hT2⟩
        exact (hS_ind S (Finset.Subset.refl S)).2
      exact hasYPrimeBound_add hfirst hsecond

/-- Valuation lower bound `(3.2.7)` on `Y_{m, n}`: whenever `m ≤ n` and `Y_{m, n} ≠ 0`,
`-v_p(m!) + ⌊m / p⌋ - ⌊n / p⌋ - ⌊(n - m) / (p^2 - p)⌋ ≤ padicValRat p (Y_{m, n})`. -/
theorem padicValRat_modifiedMahlerCoeffEntry_ge {p : ℕ} [Fact p.Prime] {m n : ℕ}
    (hmn : m ≤ n) (hne : modifiedMahlerCoeffEntry p m n ≠ 0) :
    -((m !).factorization p : ℤ) + (m / p : ℤ) - (n / p : ℤ) -
        (((n - m) / (p ^ 2 - p) : ℕ) : ℤ) ≤
      padicValRat p (modifiedMahlerCoeffEntry p m n) := by
  have hp : p.Prime := Fact.out
  have hp_q_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  -- Assemble `p ^ (n / p) * m_n(z)` as a product of scaled Fermat powers:
  have hprod_eq : C ((p : ℚ) ^ (n / p)) * modifiedMahlerPoly p n =
      ∏ i ∈ Finset.range (n + 1),
        (C ((p : ℚ) ^ (p ^ i / p)) * fermatIterPoly p i) ^ ((n / p ^ i) % p) := by
    rw [modifiedMahlerPoly_eq]
    -- `n / p = ∑_{i ≤ n} ((n / p^i) % p) * (p^i / p)` because `i = 0` has `1 / p = 0`:
    have hdiv_sum : n / p =
        ∑ i ∈ Finset.range (n + 1), ((n / p ^ i) % p) * (p ^ i / p) := by
      rw [Finset.sum_range_succ']
      have h1p : p ^ 0 / p = 0 := Nat.div_eq_of_lt hp.two_le
      rw [h1p, mul_zero, add_zero]
      -- Sum of digits of `n / p`:
      have hnp : ∑ i ∈ Finset.range n, ((n / p ^ (i + 1)) % p) * (p ^ (i + 1) / p) =
          ∑ i ∈ Finset.range ((n / p) + 1), (((n / p) / p ^ i) % p) * p ^ i := by
        have h1 : ∀ i : ℕ, ((n / p ^ (i + 1)) % p) * (p ^ (i + 1) / p) =
            (((n / p) / p ^ i) % p) * p ^ i := fun i ↦ by
          rw [pow_succ', Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hp.pos]
        simp_rw [h1]
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hle_np : n / p + 1 ≤ n := by
            have := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
            omega
          rw [← Finset.sum_range_add_sum_Ico _ hle_np]
          have htail : ∑ i ∈ Finset.Ico (n / p + 1) n, (((n / p) / p ^ i) % p) * p ^ i = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [Finset.mem_Ico] at hi
            rw [Nat.div_eq_of_lt (lt_pow_of_two_le hp.two_le (n / p) (by omega)),
              Nat.zero_mod, zero_mul]
          rw [htail, add_zero]
      rw [hnp]
      -- `∑_{i ≤ q} ((q / p^i) % p) * p^i = q` is degree of `modifiedMahlerPoly p (n / p)`:
      have hdeg := modifiedMahlerPoly_natDegree hp.two_le (n / p)
      rw [modifiedMahlerPoly_eq] at hdeg
      rw [natDegree_prod _ _ (fun i _ ↦ pow_ne_zero _ (fermatIterPoly_ne_zero hp.two_le i))] at hdeg
      simp_rw [natDegree_pow, fermatIterPoly_natDegree hp.two_le] at hdeg
      exact hdeg.symm
    rw [hdiv_sum]
    induction (Finset.range (n + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a s has ihs =>
      rw [Finset.sum_insert has, Finset.prod_insert has, Finset.prod_insert has, pow_add, C_mul,
        mul_pow, ← C_pow, ← pow_mul, mul_comm ((n / p ^ a) % p) (p ^ a / p)]
      calc
        C ((p : ℚ) ^ (p ^ a / p * ((n / p ^ a) % p))) *
            C ((p : ℚ) ^ ∑ x ∈ s, ((n / p ^ x) % p) * (p ^ x / p)) *
            (fermatIterPoly p a ^ ((n / p ^ a) % p) *
              ∏ x ∈ s, fermatIterPoly p x ^ ((n / p ^ x) % p))
          = (C ((p : ℚ) ^ (p ^ a / p * ((n / p ^ a) % p))) *
              fermatIterPoly p a ^ ((n / p ^ a) % p)) *
              (C ((p : ℚ) ^ ∑ x ∈ s, ((n / p ^ x) % p) * (p ^ x / p)) *
                ∏ x ∈ s, fermatIterPoly p x ^ ((n / p ^ x) % p)) := by ring
        _ = _ := by rw [ihs]
  have hbound : HasYPrimeBound p n (C ((p : ℚ) ^ (n / p)) * modifiedMahlerPoly p n) := by
    have hn_deg : n = ∑ i ∈ Finset.range (n + 1), ((n / p ^ i) % p) * p ^ i := by
      have hdeg := modifiedMahlerPoly_natDegree hp.two_le n
      rw [modifiedMahlerPoly_eq] at hdeg
      rw [natDegree_prod _ _ (fun i _ ↦ pow_ne_zero _ (fermatIterPoly_ne_zero hp.two_le i))] at hdeg
      simp_rw [natDegree_pow, fermatIterPoly_natDegree hp.two_le] at hdeg
      exact hdeg.symm
    rw [hprod_eq]
    conv_lhs => rw [hn_deg]
    induction (Finset.range (n + 1)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      simpa using hasYPrimeBound_pow (hasYPrimeBound_zero p 0) 0
    | @insert a s has ihs =>
      rw [Finset.sum_insert has, Finset.prod_insert has]
      exact hasYPrimeBound_mul
        (hasYPrimeBound_pow (hasYPrimeBound_fermatScaled a) ((n / p ^ a) % p)) ihs
  have hcm_ne : (C ((p : ℚ) ^ (n / p)) * modifiedMahlerPoly p n).coeff m ≠ 0 := by
    rw [coeff_C_mul, ← modifiedMahlerCoeffEntry_eq p m n]
    exact mul_ne_zero (pow_ne_zero _ hp_q_ne) hne
  have hv := hbound.2 m hmn hcm_ne
  rw [coeff_C_mul, ← modifiedMahlerCoeffEntry_eq p m n,
    padicValRat.mul (pow_ne_zero _ hp_q_ne) hne, padicValRat.pow,
    padicValRat.self hp.one_lt, mul_one] at hv
  have hfac_m := factorization_factorial_eq_div_add hp m
  have hfac_z : ((m !).factorization p : ℤ) =
      ((m / p : ℕ) : ℤ) + (((m / p)!).factorization p : ℤ) := by
    exact_mod_cast hfac_m
  change -((m !).factorization p : ℤ) + ((m / p : ℕ) : ℤ) - ((n / p : ℕ) : ℤ) -
      (((n - m) / (p ^ 2 - p) : ℕ) : ℤ) ≤ padicValRat p (modifiedMahlerCoeffEntry p m n)
  linarith

/-- Valuation lower bound `(3.2.8)` and upper triangularity for `(Y_N)⁻¹`. -/
theorem padicValRat_modifiedMahlerCoeffInv_ge {p : ℕ} [Fact p.Prime] (N : ℕ) :
    (modifiedMahlerCoeffMatrix p N)⁻¹.IsUpperTriangular ∧
      ∀ m n : Fin N, m ≤ n → (modifiedMahlerCoeffMatrix p N)⁻¹ m n ≠ 0 →
        ((n.1 !).factorization p : ℤ) + (m.1 / p : ℤ) - (n.1 / p : ℤ) -
            (((n.1 - m.1) / (p ^ 2 - p) : ℕ) : ℤ) ≤
          padicValRat p ((modifiedMahlerCoeffMatrix p N)⁻¹ m n) := by
  have hp : p.Prime := Fact.out
  set Y := modifiedMahlerCoeffMatrix p N
  have hup_Y : Y.IsUpperTriangular := isUpperTriangular_modifiedMahlerCoeffMatrix hp.two_le N
  have hdiag_Y : ∀ i : Fin N, IsUnit (Y i i) := by
    intro i
    change IsUnit ((modifiedMahlerPoly p i.1).coeff i.1)
    have hc_eq :
        (modifiedMahlerPoly p i.1).coeff i.1 = (modifiedMahlerPoly p i.1).leadingCoeff := by
      rw [← Polynomial.coeff_natDegree]
      congr 1
      exact (modifiedMahlerPoly_natDegree hp.two_le i.1).symm
    rw [hc_eq, modifiedMahlerPoly_leadingCoeff hp.two_le i.1]
    exact Ne.isUnit (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)))
  obtain ⟨hup_inv, hdiag_mul⟩ := isUpperTriangular_nonsing_inv hup_Y hdiag_Y
  have hdet : IsUnit Y.det := by
    rw [Matrix.det_of_isUpperTriangular hup_Y]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i _ ↦ hdiag_Y i
  have hmul : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hdet
  refine ⟨hup_inv, ?_⟩
  -- Strong induction on `n.1 - m.1`:
  suffices hind : ∀ d : ℕ, ∀ m n : Fin N, n.1 - m.1 = d → m ≤ n → Y⁻¹ m n ≠ 0 →
      ((n.1 !).factorization p : ℤ) + (m.1 / p : ℤ) - (n.1 / p : ℤ) -
          (((n.1 - m.1) / (p ^ 2 - p) : ℕ) : ℤ) ≤
        padicValRat p (Y⁻¹ m n) from
    fun m n hmn hne ↦ hind (n.1 - m.1) m n rfl hmn hne
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro m n hd hmn hne
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · -- Diagonal case `m = n`: `Y m m * Y⁻¹ m m = 1`, `v_p(m! * Y m m) = 0`:
      have h1 := hdiag_mul m
      have hY_ne : Y m m ≠ 0 := left_ne_zero_of_mul_eq_one h1
      have hv_prod : padicValRat p (Y m m * Y⁻¹ m m) = 0 := by rw [h1]; simp
      rw [padicValRat.mul hY_ne hne] at hv_prod
      have hv_Y : padicValRat p ((m.1 ! : ℚ) * Y m m) = 0 := by
        change padicValRat p ((m.1 ! : ℚ) * (modifiedMahlerPoly p m.1).coeff m.1) = 0
        have hc_eq :
            (modifiedMahlerPoly p m.1).coeff m.1 = (modifiedMahlerPoly p m.1).leadingCoeff := by
          rw [← Polynomial.coeff_natDegree]
          congr 1
          exact (modifiedMahlerPoly_natDegree hp.two_le m.1).symm
        rw [hc_eq]
        exact padicValRat_factorial_mul_leadingCoeff_modifiedMahlerPoly m.1
      rw [padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m.1)) hY_ne,
        padicValRat.of_nat, ← Nat.factorization_def (m.1 !) hp] at hv_Y
      simp only [Nat.sub_self, Nat.zero_div, Nat.cast_zero, sub_zero]
      linarith
    · -- Off-diagonal case `m < n`: `Y m m * Y⁻¹ m n = - ∑_{m < k ≤ n} Y m k * Y⁻¹ k n`
      have h0 : (Y * Y⁻¹) m n = 0 := by
        rw [hmul, Matrix.one_apply_ne (ne_of_lt hlt)]
      rw [Matrix.mul_apply] at h0
      have hsplit : ∑ k : Fin N, Y m k * Y⁻¹ k n =
          Y m m * Y⁻¹ m n + ∑ k ∈ Finset.univ.erase m, Y m k * Y⁻¹ k n :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
      rw [hsplit] at h0
      have heq_neg : Y m m * Y⁻¹ m n = - ∑ k ∈ Finset.univ.erase m, Y m k * Y⁻¹ k n :=
        eq_neg_of_add_eq_zero_left h0
      have hYmm_ne : Y m m ≠ 0 := left_ne_zero_of_mul_eq_one (hdiag_mul m)
      have hv_Ymm : padicValRat p (Y m m) = -((m.1 !).factorization p : ℤ) := by
        have hv0 : padicValRat p ((m.1 ! : ℚ) * Y m m) = 0 := by
          change padicValRat p ((m.1 ! : ℚ) * (modifiedMahlerPoly p m.1).coeff m.1) = 0
          have hc_eq :
              (modifiedMahlerPoly p m.1).coeff m.1 = (modifiedMahlerPoly p m.1).leadingCoeff := by
            rw [← Polynomial.coeff_natDegree]
            congr 1
            exact (modifiedMahlerPoly_natDegree hp.two_le m.1).symm
          rw [hc_eq]
          exact padicValRat_factorial_mul_leadingCoeff_modifiedMahlerPoly m.1
        rw [padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m.1)) hYmm_ne,
          padicValRat.of_nat, ← Nat.factorization_def (m.1 !) hp] at hv0
        linarith
      have hprod_ne : Y m m * Y⁻¹ m n ≠ 0 := mul_ne_zero hYmm_ne hne
      have hsum_ne : ∑ k ∈ Finset.univ.erase m, Y m k * Y⁻¹ k n ≠ 0 := by
        intro hs0; rw [hs0, neg_zero] at heq_neg; exact hprod_ne heq_neg
      set B : ℤ := -((m.1 !).factorization p : ℤ) + ((n.1 !).factorization p : ℤ) +
          (m.1 / p : ℤ) - (n.1 / p : ℤ) - (((n.1 - m.1) / (p ^ 2 - p) : ℕ) : ℤ) with hB_def
      have hterm_ge : ∀ k ∈ Finset.univ.erase m, Y m k * Y⁻¹ k n ≠ 0 →
          B ≤ padicValRat p (Y m k * Y⁻¹ k n) := by
        intro k hk hmul_ne
        have hne_km : k ≠ m := (Finset.mem_erase.mp hk).1
        have hYmk_ne := left_ne_zero_of_mul hmul_ne
        have hYkn_ne := right_ne_zero_of_mul hmul_ne
        have hmk : m < k := by
          rcases lt_or_gt_of_ne hne_km with hkm | hmk
          · exact False.elim (hYmk_ne (hup_Y hkm))
          · exact hmk
        have hkn : k ≤ n := by
          by_contra hnk; push Not at hnk
          exact hYkn_ne (hup_inv hnk)
        have hv1 := padicValRat_modifiedMahlerCoeffEntry_ge (le_of_lt hmk) hYmk_ne
        have hv2 := ih (n.1 - k.1) (by change m.1 < k.1 at hmk; change k.1 ≤ n.1 at hkn; omega)
          k n rfl hkn hYkn_ne
        rw [padicValRat.mul hYmk_ne hYkn_ne]
        have hdiv_add :
            (k.1 - m.1) / (p ^ 2 - p) + (n.1 - k.1) / (p ^ 2 - p) ≤
              (n.1 - m.1) / (p ^ 2 - p) := by
          have hsum_sub : (k.1 - m.1) + (n.1 - k.1) = n.1 - m.1 := by
            change m.1 < k.1 at hmk; change k.1 ≤ n.1 at hkn; omega
          rw [← hsum_sub]
          set K := p ^ 2 - p
          have hK_pos : 0 < K := Nat.sub_pos_of_lt (by have := hp.two_le; nlinarith)
          rw [Nat.le_div_iff_mul_le hK_pos, add_mul]
          have := Nat.div_mul_le_self (k.1 - m.1) K
          have := Nat.div_mul_le_self (n.1 - k.1) K
          linarith
        have hdiv_z :
            (((k.1 - m.1) / (p ^ 2 - p) : ℕ) : ℤ) + (((n.1 - k.1) / (p ^ 2 - p) : ℕ) : ℤ) ≤
              (((n.1 - m.1) / (p ^ 2 - p) : ℕ) : ℤ) := by
          exact_mod_cast hdiv_add
        change B ≤ padicValRat p (modifiedMahlerCoeffEntry p m.1 k.1) + padicValRat p (Y⁻¹ k n)
        rw [hB_def]
        linarith
      -- Apply finite-sum ultrametric lower bound:
      have hsum_ge : B ≤ padicValRat p (∑ k ∈ Finset.univ.erase m, Y m k * Y⁻¹ k n) := by
        revert hsum_ne hterm_ge
        generalize Finset.univ.erase m = S
        induction S using Finset.induction_on with
        | empty => intro h0; exact False.elim (h0 (by simp))
        | @insert k s hks ihs =>
          intro h0 htg
          rw [Finset.sum_insert hks] at h0 ⊢
          by_cases hk0 : Y m k * Y⁻¹ k n = 0
          · rw [hk0, zero_add] at h0 ⊢
            exact ihs h0 fun j hj ↦ htg j (Finset.mem_insert_of_mem hj)
          · by_cases hs0 : ∑ j ∈ s, Y m j * Y⁻¹ j n = 0
            · rw [hs0, add_zero]
              exact htg k (Finset.mem_insert_self k s) hk0
            · exact (le_min (htg k (Finset.mem_insert_self k s) hk0)
                (ihs hs0 fun j hj ↦ htg j (Finset.mem_insert_of_mem hj))).trans
                (padicValRat.min_le_padicValRat_add h0)
      have hv_lhs : padicValRat p (Y m m * Y⁻¹ m n) =
          padicValRat p (∑ k ∈ Finset.univ.erase m, Y m k * Y⁻¹ k n) := by
        rw [heq_neg, padicValRat.neg]
      rw [padicValRat.mul hYmm_ne hne, hv_Ymm] at hv_lhs
      rw [hB_def] at hsum_ge
      linarith

end PadicInt
