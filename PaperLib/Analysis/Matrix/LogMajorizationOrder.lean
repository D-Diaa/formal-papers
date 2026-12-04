module

public import PaperLib.Analysis.Matrix.WeakLogMajorization

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Rpow

/-!
# Matrix Weak Log-Majorization: Loewner Monotonicity, Compound-Matrix Criterion, and Trace Bounds

Building on `Matrix.IsWeaklyLogMajorizedBy` ($A \prec_{w\log} B$) from
`PaperLib.Analysis.Matrix.WeakLogMajorization`, this module establishes determinant-equality
upgrading to full log-majorization, nonnegative real power preservation (including exponent zero),
Loewner-order monotonicity ($0 \le A \le B \implies A \prec_{w\log} B$), the compound-matrix
spectral operator-norm criterion without determinant equality, and spectral-norm and trace
dominance over any `RCLike` field `𝕜`, proved under standard Lean axioms.

## Main declarations

- `Matrix.IsLogMajorizedBy.isWeaklyLogMajorizedBy`,
  `Matrix.IsWeaklyLogMajorizedBy.isLogMajorizedBy_of_det_eq`: dot-notation bridge from full matrix
  log-majorization to weak log-majorization and converse upgrade under `A.det = B.det`.
- `Matrix.IsWeaklyLogMajorizedBy.rpow_of_nonneg`: preservation of `Matrix.IsWeaklyLogMajorizedBy`
  under arbitrary nonnegative real powers `0 ≤ r`.
- `Matrix.PosSemidef.isWeaklyLogMajorizedBy_of_le`,
  `Matrix.PosSemidef.isWeaklyLogMajorizedBy_of_l2_opNorm_compoundMatrix_le`: Loewner-order
  monotonicity (`0 ≤ A ≤ B → IsWeaklyLogMajorizedBy A B`) and compound-matrix spectral-norm
  criterion without determinant equality.
- `Matrix.IsWeaklyLogMajorizedBy.l2_opNorm_le`,
  `Matrix.IsWeaklyLogMajorizedBy.re_trace_le`,
  `Matrix.IsWeaklyLogMajorizedBy.trace_le`: Euclidean operator-norm and trace dominance.
- `Matrix.exists_loewner_isWeaklyLogMajorizedBy_not_isLogMajorizedBy_fin_two`: concrete `Fin 2`
  positive and negative witnesses separating Loewner-induced weak log-majorization from full
  log-majorization and testing orientation asymmetry.
-/

public section

noncomputable section

open Finset
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

section WeakLogMajorizationOrder

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Full matrix log-majorization `IsLogMajorizedBy A B` implies weak log-majorization
`IsWeaklyLogMajorizedBy A B`. -/
theorem IsLogMajorizedBy.isWeaklyLogMajorizedBy {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B) :
    IsWeaklyLogMajorizedBy A B :=
  IsWeaklyLogMajorizedBy.of_isLogMajorizedBy h

/-- Weak log-majorization together with determinant equality upgrades to full matrix
log-majorization `IsLogMajorizedBy A B`. -/
theorem IsWeaklyLogMajorizedBy.isLogMajorizedBy_of_det_eq {A B : Matrix n n 𝕜}
    (h : IsWeaklyLogMajorizedBy A B) (hdet : A.det = B.det) :
    IsLogMajorizedBy A B :=
  isLogMajorizedBy_iff.mpr ⟨h.posSemidef_left, h.posSemidef_right,
    h.eigenvalues₀_isLogMajorizedBy, hdet⟩

/-- Nonnegative real matrix powers preserve `Matrix.IsWeaklyLogMajorizedBy`. -/
theorem IsWeaklyLogMajorizedBy.rpow_of_nonneg {A B : Matrix n n 𝕜}
    (h : IsWeaklyLogMajorizedBy A B) {r : ℝ} (hr : 0 ≤ r) :
    IsWeaklyLogMajorizedBy (A ^ r) (B ^ r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [CFC.rpow_zero A h.posSemidef_left.nonneg, CFC.rpow_zero B h.posSemidef_right.nonneg]
    exact PosDef.one.posSemidef.isWeaklyLogMajorizedBy_refl
  · exact h.rpow hr_pos

/-- Loewner dominance between positive semidefinite matrices (`0 ≤ A ≤ B`) implies weak
log-majorization `IsWeaklyLogMajorizedBy A B`. -/
theorem PosSemidef.isWeaklyLogMajorizedBy_of_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hab : A ≤ B) : IsWeaklyLogMajorizedBy A B := by
  have hB : B.PosSemidef := nonneg_iff_posSemidef.mp (hA.nonneg.trans hab)
  have hC : (B - A).PosSemidef := Matrix.le_iff.mp hab
  have heig_le : ∀ i : Fin (Fintype.card n),
      hA.isHermitian.eigenvalues₀ i ≤ hB.isHermitian.eigenvalues₀ i := fun i ↦ by
    let j : Fin (Fintype.card n) :=
      ⟨Fintype.card n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) zero_lt_one⟩
    have hw := hA.isHermitian.le_eigenvalues₀_add hC.isHermitian (i := i) (j := j) (k := i)
      (by have := i.isLt; dsimp [j]; omega)
    have hsum_eq : (hA.isHermitian.add hC.isHermitian).eigenvalues₀ =
        hB.isHermitian.eigenvalues₀ :=
      (hA.isHermitian.add hC.isHermitian).eigenvalues₀_eq_of_charpoly_eq hB.isHermitian
        (congrArg Matrix.charpoly (add_sub_cancel A B))
    rw [congrFun hsum_eq i] at hw
    linarith [hC.eigenvalues₀_nonneg j]
  exact isWeaklyLogMajorizedBy_iff.mpr ⟨hA, hB, TauCeti.isLogMajorizedBy_iff.mpr
    ⟨hA.isHermitian.eigenvalues₀_antitone, hB.isHermitian.eigenvalues₀_antitone,
      hA.eigenvalues₀_nonneg, hB.eigenvalues₀_nonneg,
      fun k ↦ Finset.prod_le_prod₀ (fun i _ ↦ hA.eigenvalues₀_nonneg i) fun i _ ↦ heig_le i⟩⟩

/-- **Compound-matrix operator-norm criterion for weak log-majorization**: positive semidefinite
`m × m` matrices satisfying `‖compoundMatrix k A‖ ≤ ‖compoundMatrix k B‖` for all `k ≤ m` satisfy
`IsWeaklyLogMajorizedBy A B`, with no determinant equality requirement. -/
theorem PosSemidef.isWeaklyLogMajorizedBy_of_l2_opNorm_compoundMatrix_le {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hnorm : ∀ k, k ≤ m → ∀ [DecidableEq (Fin k ↪o Fin m)],
      ‖compoundMatrix k A‖ ≤ ‖compoundMatrix k B‖) :
    IsWeaklyLogMajorizedBy A B := by
  classical
  refine isWeaklyLogMajorizedBy_iff.mpr ⟨hA, hB, TauCeti.isLogMajorizedBy_iff.mpr
    ⟨hA.isHermitian.eigenvalues₀_antitone, hB.isHermitian.eigenvalues₀_antitone,
      hA.eigenvalues₀_nonneg, hB.eigenvalues₀_nonneg, fun k ↦ ?_⟩⟩
  have hprod_eq : ∀ {M : Matrix (Fin m) (Fin m) 𝕜} (hM : M.PosSemidef) {k : ℕ} (hk : k ≤ m),
      (∏ j : Fin (Fintype.card (Fin m)) with j.val < k, hM.isHermitian.eigenvalues₀ j) =
        ∏ i : Fin k, hM.isHermitian.eigenvalues₀
          (Fin.castLE (by simpa [Fintype.card_fin] using hk) i) := fun {M} hM {k} hk ↦ by
    have hk' : k ≤ Fintype.card (Fin m) := by simpa [Fintype.card_fin] using hk
    have hmap := Finset.prod_map Finset.univ (Fin.castLEEmb hk') hM.isHermitian.eigenvalues₀
    simp only [Fin.castLEEmb_apply] at hmap
    rw [← hmap]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  by_cases hk : k ≤ m
  · rw [hprod_eq hA hk, hprod_eq hB hk, ← hA.l2_opNorm_compoundMatrix hk,
      ← hB.l2_opNorm_compoundMatrix hk]
    exact hnorm k hk
  · have hfilter : ∀ {M : Matrix (Fin m) (Fin m) 𝕜} (hM : M.PosSemidef),
        (∏ j : Fin (Fintype.card (Fin m)) with j.val < k, hM.isHermitian.eigenvalues₀ j) =
          ∏ i : Fin m, hM.isHermitian.eigenvalues₀
            (Fin.castLE (by simp [Fintype.card_fin]) i) := fun hM ↦ by
      rw [Finset.filter_true_of_mem fun j _ ↦ by
        have := j.isLt; simp [Fintype.card_fin] at this; omega]
      exact Fintype.prod_equiv (finCongr (Fintype.card_fin m))
        (fun j ↦ hM.isHermitian.eigenvalues₀ j)
        (fun i ↦ hM.isHermitian.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_fin]) i))
        fun j ↦ rfl
    rw [hfilter hA, hfilter hB, ← hA.l2_opNorm_compoundMatrix le_rfl,
      ← hB.l2_opNorm_compoundMatrix le_rfl]
    exact hnorm m le_rfl

/-- Matrix weak log-majorization implies Euclidean operator-norm dominance `‖A‖ ≤ ‖B‖`. -/
theorem IsWeaklyLogMajorizedBy.l2_opNorm_le {A B : Matrix n n 𝕜}
    (h : IsWeaklyLogMajorizedBy A B) : ‖A‖ ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim A 0, Subsingleton.elim B 0]
  · rw [h.posSemidef_left.l2_opNorm_eq_eigenvalues₀_zero,
      h.posSemidef_right.l2_opNorm_eq_eigenvalues₀_zero]
    have h1 := h.prod_eigenvalues₀_le 1
    have h0 : ∀ v : Fin (Fintype.card n) → ℝ,
        (∏ j : Fin (Fintype.card n) with j.val < 1, v j) = v ⟨0, Fintype.card_pos⟩ := fun v ↦ by
      refine Finset.prod_eq_single (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n))
        (fun j hj hne ↦ ?_) (fun hnot ↦ absurd (by simp) hnot)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact absurd (Fin.ext (Nat.lt_one_iff.mp hj)) hne
    rwa [h0, h0] at h1

/-- Matrix weak log-majorization implies `RCLike.re A.trace ≤ RCLike.re B.trace`. -/
theorem IsWeaklyLogMajorizedBy.re_trace_le {A B : Matrix n n 𝕜} (h : IsWeaklyLogMajorizedBy A B) :
    RCLike.re A.trace ≤ RCLike.re B.trace := by
  have htr : ∀ {M : Matrix n n 𝕜} (hM : M.IsHermitian),
      RCLike.re M.trace = ∑ i : Fin (Fintype.card n), hM.eigenvalues₀ i := fun hM ↦ by
    rw [hM.trace_eq_sum_eigenvalues, map_sum]
    simp only [RCLike.ofReal_re]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
      fun i ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm).symm
  rw [htr h.posSemidef_left.isHermitian, htr h.posSemidef_right.isHermitian]
  exact h.eigenvalues₀_isLogMajorizedBy.sum_map_le (ψ := id) (fun _ _ _ _ huv ↦ huv) convexOn_exp

/-- Matrix weak log-majorization implies `A.trace ≤ B.trace` in the scalar order on `𝕜`. -/
theorem IsWeaklyLogMajorizedBy.trace_le {A B : Matrix n n 𝕜} (h : IsWeaklyLogMajorizedBy A B) :
    A.trace ≤ B.trace := by
  have him : ∀ {M : Matrix n n 𝕜}, M.IsHermitian → RCLike.im M.trace = 0 := fun hM ↦ by
    rw [hM.trace_eq_sum_eigenvalues, map_sum]
    simp
  rw [RCLike.le_iff_re_im]
  exact ⟨h.re_trace_le,
    by rw [him h.posSemidef_left.isHermitian, him h.posSemidef_right.isHermitian]⟩

end WeakLogMajorizationOrder

section WitnessFinTwo

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Concrete `Fin 2` positive and negative benchmark witnesses for Loewner-induced weak
log-majorization: `1 ≤ (2 : ℝ) • 1` yields `IsWeaklyLogMajorizedBy 1 ((2 : ℝ) • 1)`, while
`¬ IsLogMajorizedBy 1 ((2 : ℝ) • 1)` (distinct determinants) and
`¬ IsWeaklyLogMajorizedBy ((2 : ℝ) • 1) 1` (strict trace dominance). -/
theorem exists_loewner_isWeaklyLogMajorizedBy_not_isLogMajorizedBy_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := (2 : ℝ) • 1
    A ≤ B ∧ IsWeaklyLogMajorizedBy A B ∧ ¬ IsLogMajorizedBy A B ∧ ¬ IsWeaklyLogMajorizedBy B A := by
  intro A B
  have hA : A.PosDef := PosDef.one
  have hBA_eq : B = A + A := two_smul ℝ A
  have hle : A ≤ B := by
    rw [Matrix.le_iff, hBA_eq, add_sub_cancel_right]
    exact hA.posSemidef
  have hwAB : IsWeaklyLogMajorizedBy A B := hA.posSemidef.isWeaklyLogMajorizedBy_of_le hle
  have hnot_log : ¬ IsLogMajorizedBy A B := by
    intro hlog
    have hdet := hlog.det_eq
    have hB_diag : B = diagonal (fun _ : Fin 2 ↦ (2 : 𝕜)) := by
      ext i j
      rw [hBA_eq, Matrix.add_apply]
      by_cases hij : i = j <;> simp [A, hij, one_add_one_eq_two]
    have hdetA : A.det = 1 := det_one
    have hdetB : B.det = 4 := by
      rw [hB_diag, det_diagonal]
      norm_num
    rw [hdetA, hdetB] at hdet
    exact absurd (congrArg RCLike.re hdet) (by norm_num)
  have hnot_wBA : ¬ IsWeaklyLogMajorizedBy B A := by
    intro hwBA
    have htr := hwBA.re_trace_le
    have htrA : RCLike.re A.trace = 2 := by simp [A]
    have htrB : RCLike.re B.trace = 4 := by
      rw [hBA_eq, trace_add, map_add, htrA]
      norm_num
    linarith
  exact ⟨hle, hwAB, hnot_log, hnot_wBA⟩

end WitnessFinTwo

end Matrix
