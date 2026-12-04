module

public import PaperLib.KnotTheory.JonesPolynomial.TorusLinks
public import PaperLib.KnotTheory.TristramLevine.TorusProfile.Diagonalization
public import PaperLib.KnotTheory.Unknotting.MurasugiNakanishiBound.MurasugiSignatureBound

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm
import PaperLib.KnotTheory.TristramLevine.TorusProfile.Evaluations
import TauCeti.KnotTheory.BraidWord.FreeCancellation.SeifertMatrix
import TauCeti.KnotTheory.BraidWord.SeifertMatrix.Equivalence

/-!
# Exact Torus-Knot Unknotting Formula `u(T(2, 2k + 1)) = k`

Establishes the exact braid and Seifert unknotting formula
`u_b(T(2, 2k + 1)) = u_S((torusBraidWord (2 * k + 1)).integralSeifertMatrix) = k` on top of
the canonical `TauCeti.MarkovBraid.twoStrand`, `TauCeti.BraidWord.torusBraidWord`, and
`TauCeti.BraidWord.integralSeifertMatrix` carriers and `MurasugiSignatureBound` under standard Lean
axioms.

## Main results (in `PaperLib.KnotTheory.ConcordanceUnknotLegend`)

- `braidUnknottingNumber_twoStrand_odd` and `seifertUnknottingNumber_torusBraidWord_odd`: exact
  unknotting numbers `u_b(T(2, 2k + 1))` and
  `u_S((torusBraidWord (2 * k + 1)).integralSeifertMatrix)`.

## References

- K. Murasugi, *On a certain numerical invariant of link types*, Trans. Amer. Math. Soc. **117**
  (1965), 387–422.
- J. Milnor, *Singular Points of Complex Hypersurfaces*, Annals of Mathematics Studies **61**,
  Princeton University Press, 1968.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open Matrix TauCeti TauCeti.KnotTheory PaperLib
open IntegralSquareMatrix (SEquivalent)
open PaperLib.MarkovBraid (toMarkovQuotient)

/-! ### Exact Torus-Knot Unknotting Formula `u(T(2, 2k + 1)) = k` -/

private def skewTridiag (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j ↦ if (i : ℕ) + 1 = j then (-1 : ℤ) else if (j : ℕ) + 1 = i then 1 else 0

private lemma det_skewTridiag_twoMul (k : ℕ) : (skewTridiag (2 * k)).det = 1 := by
  induction k with
  | zero => simp [skewTridiag]
  | succ k ih =>
    have hsub0 : Fin.succAbove (1 : Fin ((2 * k + 1) + 1)) 0 = 0 :=
      Fin.succAbove_of_castSucc_lt 1 0 (by simp)
    have hsub : ((skewTridiag ((2 * k + 1) + 1)).submatrix Fin.succ
        (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ = skewTridiag (2 * k) := by
      ext a b; have hb := Fin.succAbove_of_lt_succ 1 b.succ (Fin.lt_def.mpr (by simp))
      simp [submatrix_apply, Fin.succAbove_zero, hb, skewTridiag, Fin.val_succ]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, det_succ_row_zero, Finset.sum_eq_single 1
        (fun _ _ hj ↦ by simp [skewTridiag, show (1 : ℕ) ≠ _ from fun h ↦ hj (Fin.ext h.symm)])
        (by simp), show skewTridiag ((2 * k + 1) + 1) 0 1 = -1 from by simp [skewTridiag],
      Fin.val_one, pow_one, show (-1 : ℤ) * -1 * ((skewTridiag ((2 * k + 1) + 1)).submatrix
        Fin.succ (Fin.succAbove 1)).det = ((skewTridiag ((2 * k + 1) + 1)).submatrix Fin.succ
        (Fin.succAbove 1)).det by ring, det_succ_column_zero, Finset.sum_eq_single 0
        (fun i _ hi ↦ by simp [submatrix_apply, hsub0, show skewTridiag ((2 * k + 1) + 1)
          i.succ 0 = 0 by simp [skewTridiag, hi]]) (by simp), hsub, ih]; simp [skewTridiag, hsub0]

/-- **Exact braid unknotting number of `(2, 2k + 1)`-torus knot**: `u_b(T(2, 2k + 1)) = k`. -/
theorem braidUnknottingNumber_twoStrand_odd (k : ℕ) :
    braidUnknottingNumber (toMarkovQuotient (MarkovBraid.twoStrand (2 * k + 1 : ℤ))) = k := by
  refine le_antisymm ?_ ?_
  · induction k with
    | zero =>
      rw [show toMarkovQuotient (MarkovBraid.twoStrand (2 * (0 : ℕ) + 1 : ℤ)) =
          toMarkovQuotient ⟨0, 1⟩ by
        rw [MarkovBraid.twoStrand_def, MarkovBraid.toMarkovQuotient_eq_iff]
        simpa using markovEquiv_sigma_last_one_one]
      simp
    | succ k ih =>
      refine (IsBraidCrossingChange.braidUnknottingNumber_le ((isBraidCrossingChange_iff _ _).mpr
        ⟨1, [], ((0 : Fin 1), (1 : ℤˣ)) :: BraidWord.torusBraidWord (2 * k + 1), 0, 1,
          ?_, ?_⟩)).trans ((add_le_add ih (le_refl 1)).trans_eq (by simp))
      · congr 2; rw [MarkovBraid.twoStrand_def]
        simp only [List.nil_append, BraidWord.toBraid_cons, BraidWord.toBraid_torusBraidWord,
          Units.val_one, zpow_one]
        rw [show (2 * ((k + 1 : ℕ) : ℤ) + 1) = (1 + (1 + ((2 * k + 1 : ℕ) : ℤ))) by omega,
          _root_.zpow_add, _root_.zpow_add, zpow_one, zpow_natCast]
      · congr 2; rw [MarkovBraid.twoStrand_def]
        simp only [List.nil_append, BraidWord.toBraid_cons, BraidWord.toBraid_torusBraidWord,
          Units.val_neg, Units.val_one,
          show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
        rw [_root_.zpow_neg_one, _root_.zpow_one, ← mul_assoc, inv_mul_cancel, one_mul]
  · have hsig := half_natAbs_signature_le_braidUnknottingNumber
      (toMarkovQuotient (MarkovBraid.twoStrand (2 * k + 1 : ℤ))) (-1)
    rw [MarkovQuotient.tristramLevineSignature_toMarkovQuotient,
      show (2 * (k : ℤ) + 1 : ℤ) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; rfl,
      PaperLib.KnotTheory.TristramLevine.tristramLevineSignature_twoStrand_neg_one (by omega),
      show (2 * k + 1 - 1 : ℕ) = 2 * k by omega, Int.natAbs_neg, Int.natAbs_natCast,
      show 2 * k / 2 = k by omega] at hsig
    exact hsig

/-- **Exact Seifert unknotting number of `(2, 2k + 1)`-torus knot**: `u_S(T(2, 2k + 1)) = k`. -/
theorem seifertUnknottingNumber_torusBraidWord_odd (k : ℕ) :
    seifertUnknottingNumber (BraidWord.torusBraidWord (2 * k + 1)).integralSeifertMatrix = k := by
  have hknot : ∀ j, (BraidWord.torusBraidWord (2 * j + 1)).integralSeifertMatrix.IsKnotSeifertMatrix
      := fun j ↦ by
    let e := BraidWord.seifertLoopsTorusBraidWordEquiv (2 * j + 1)
    have hse := (BraidWord.sEquivalent_submatrix_integralSeifertMatrix
      (BraidWord.torusBraidWord (2 * j + 1)) e).isKnotSeifertMatrix_iff.mp
    refine hse ?_
    rw [IntegralSquareMatrix.isKnotSeifertMatrix_iff,
      BraidWord.submatrix_seifertMatrix_torusBraidWord, isKnotSeifertMatrix_iff]
    change (BraidWord.torusTwoSeifertMatrix (2 * j) -
      (BraidWord.torusTwoSeifertMatrix (2 * j))ᵀ).det = 1
    rw [show BraidWord.torusTwoSeifertMatrix (2 * j) -
        (BraidWord.torusTwoSeifertMatrix (2 * j))ᵀ = skewTridiag (2 * j) by
      ext a b; simp only [Matrix.sub_apply, Matrix.transpose_apply,
        BraidWord.torusTwoSeifertMatrix_apply, skewTridiag, of_apply]
      by_cases hij : a = b
      · subst hij; simp
      · have hne : b ≠ a := Ne.symm hij
        simp only [hij, hne, ↓reduceIte]
        split_ifs <;> omega, det_skewTridiag_twoMul j]
  refine le_antisymm ?_ ?_
  · induction k with
    | zero =>
      have : IsEmpty (Fin (1 - 1)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
      have : IsEmpty (BraidWord.torusBraidWord 1).seifertLoops :=
        (BraidWord.seifertLoopsTorusBraidWordEquiv 1).symm.isEmpty
      rw [Nat.cast_zero, le_zero_iff, seifertUnknottingNumber_eq_zero_iff]
      rcases hbm : (BraidWord.torusBraidWord (2 * 0 + 1)).integralSeifertMatrix with ⟨n, M⟩
      obtain rfl : n = 0 := (congrArg Sigma.fst hbm).symm.trans (by
        rw [BraidWord.fst_integralSeifertMatrix, ← Fintype.card_coe, Fintype.card_eq_zero])
      rw [show M = 0 from ext fun i ↦ Fin.elim0 i]
    | succ k ih =>
      let Wk := BraidWord.torusBraidWord (2 * k + 1)
      let v : BraidWord 2 := ((0 : Fin 1), (1 : ℤˣ)) :: Wk
      let w' : BraidWord 2 := ((0 : Fin 1), -(1 : ℤˣ)) :: v
      obtain ⟨ι, P, ξ, hPdet, hPeq⟩ :=
        TauCeti.BraidWord.exists_seifertMatrix_insert_congr_enlargeColumn ([] : BraidWord 2) Wk 0
          ⟨((0 : Fin 1), (1 : ℤˣ)), by simp [Wk, BraidWord.torusBraidWord_def, List.replicate_succ],
            rfl⟩
      obtain ⟨m, e₁, e₂, vec, heq⟩ :=
        exists_seifertMatrixFin_flipLetter_eq_add_vecMulVec ([] : BraidWord 2) v 0 1
      refine (IsSeifertCrossingChange.seifertUnknottingNumber_le
        ((isSeifertCrossingChange_iff _ _).mpr ⟨hknot (k + 1), hknot k, m, _, _,
          vec, 1, Or.inl rfl, ?_, ?_, by simpa using heq⟩)).trans
        ((add_le_add ih (le_refl 1)).trans_eq (by simp))
      · rw [show BraidWord.torusBraidWord (2 * (k + 1) + 1) = ((0 : Fin 1), (1 : ℤˣ)) :: v by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]; rfl]
        exact (BraidWord.sEquivalent_submatrix_integralSeifertMatrix _ e₁).symm
      · have hW : SEquivalent Wk.integralSeifertMatrix w'.integralSeifertMatrix :=
          (BraidWord.sEquivalent_integralSeifertMatrix_of_enlargeColumn ι P ξ hPdet
            (by simpa [List.nil_append] using hPeq)).symm
        exact hW.trans (BraidWord.sEquivalent_submatrix_integralSeifertMatrix w' e₂).symm
  · have hsig := half_natAbs_signature_le_seifertUnknottingNumber
      (BraidWord.torusBraidWord (2 * k + 1)).integralSeifertMatrix (-1)
    have hsig_eq : tristramLevineSignature
        ((BraidWord.torusBraidWord (2 * k + 1)).integralSeifertMatrix.2.map ((↑) : ℤ → ℝ)) (-1) =
        -(2 * (k : ℤ)) := by
      rw [BraidWord.integralSeifertMatrix_def, ← submatrix_map]
      have hsub : tristramLevineSignature
          (((BraidWord.torusBraidWord (2 * k + 1)).seifertMatrix.map ((↑) : ℤ → ℝ)).submatrix
            (BraidWord.torusBraidWord (2 * k + 1)).seifertLoopsFinEquiv
            (BraidWord.torusBraidWord (2 * k + 1)).seifertLoopsFinEquiv) (-1) =
          tristramLevineSignature
            ((BraidWord.torusBraidWord (2 * k + 1)).seifertMatrix.map ((↑) : ℤ → ℝ)) (-1) :=
        tristramLevineSignature_submatrix_equiv_self
          (BraidWord.torusBraidWord (2 * k + 1)).seifertLoopsFinEquiv.symm _ (-1)
      rw [hsub]
      have hb : (⟨1, (BraidWord.torusBraidWord (2 * k + 1)).toBraid⟩ : MarkovBraid) =
          MarkovBraid.twoStrand (2 * k + 1 : ℤ) := by
        rw [MarkovBraid.twoStrand_def, BraidWord.toBraid_torusBraidWord,
          show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      rw [← MarkovBraid.tristramLevineSignature_mk _ (-1), hb,
        show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; rfl,
        PaperLib.KnotTheory.TristramLevine.tristramLevineSignature_twoStrand_neg_one (by omega)]
      omega
    rw [hsig_eq, Int.natAbs_neg,
      show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
      Int.natAbs_natCast, show 2 * k / 2 = k by omega] at hsig
    exact hsig

end PaperLib.KnotTheory.ConcordanceUnknotLegend
