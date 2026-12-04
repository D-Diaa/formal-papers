/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.TristramLevine.ClosedBraid.Basic
public import PaperLib.KnotTheory.JonesPolynomial.TorusLinks

import PaperLib.KnotTheory.TristramLevine.ClosedBraid.Operations
import PaperLib.KnotTheory.TristramLevine.TorusProfile.Diagonalization

/-!
# Exact Unit-Circle Evaluations, Jumps, and Averaged Signatures of Two-Strand Torus Braids

Using the Toeplitz unitary diagonalization from
`PaperLib.KnotTheory.TristramLevine.TorusProfile.Diagonalization`, this module establishes the
exact unit-circle step-function formulas for the Tristram--Levine signature and nullity of all
two-strand torus braids `TauCeti.MarkovBraid.twoStrand m = ⟨1, σ₀^m⟩` (`1 ≤ m`), Murasugi
specializations at `ω = -1`, complete classification of signature jumps on `Circle`, global
agreement of averaged and unaveraged signatures for odd `m`, and the `-1 ≠ 0` parity separation
at `ω = 1` for even `m`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.TristramLevine.torusTwoPosCount`,
  `PaperLib.KnotTheory.TristramLevine.torusTwoZeroCount`: strict and equality threshold counts
  `N_>^{(m)}(ω)` and `N_=^{(m)}(ω)` for `2 j < m` on `Circle`.
* `PaperLib.KnotTheory.TristramLevine.torusTwoRoot`: upper-semicircle Alexander roots
  `ω_j^+(m) = exp(i (m - 2j) π / m)` of `twoStrand m`.

## Main results

* `PaperLib.KnotTheory.TristramLevine.torusTwoZeroCount_le_one`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineSignature_twoStrand_zero`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineNullity_twoStrand_of_ne_one`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineSignature_twoStrand_of_ne_one`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineNullity_twoStrand_neg_one`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineSignature_twoStrand_neg_one`: exact threshold
  step-function formulas on `Circle \ {1}` and Murasugi specializations at `ω = -1`.
* `PaperLib.KnotTheory.TristramLevine.re_torusTwoRoot`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineNullity_twoStrand_torusTwoRoot`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineSignature_twoStrand_torusTwoRoot`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineLeftLim_twoStrand_torusTwoRoot`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineRightLim_twoStrand_torusTwoRoot`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineJump_twoStrand_torusTwoRoot`,
  `PaperLib.KnotTheory.TristramLevine.averagedTristramLevineSignature_twoStrand_torusTwoRoot`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineJump_twoStrand_torusTwoRoot_inv`,
  `PaperLib.KnotTheory.TristramLevine.averagedTristramLevineSignature_twoStrand_torusTwoRoot_inv`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineJump_twoStrand_eq_zero_of_ne_torusTwoRoot`,
  `PaperLib.KnotTheory.TristramLevine.averagedTristramLevineSignature_twoStrand_eq_of_ne_one`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineRightLim_twoStrand_one`,
  `PaperLib.KnotTheory.TristramLevine.tristramLevineLeftLim_twoStrand_one`,
  `PaperLib.KnotTheory.TristramLevine.averagedTristramLevineSignature_twoStrand_one`,
  `PaperLib.KnotTheory.TristramLevine.averagedTristramLevineSignature_twoStrand_odd_eq`,
  `PaperLib.KnotTheory.TristramLevine.averagedTristramLevineSignature_twoStrand_even_one`: jump
  classification on `Circle`, parity split at `ω = 1`, global agreement for odd `m`, and `-1 ≠ 0`
  separation for even `m`.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Springer-Verlag, New York, Chapters 6 and 8, ISBN 0-387-98254-X.
* A. G. Tristram, *Some cobordism invariants for links* (1969), Math. Proc. Cambridge Philos. Soc.
  66, 251--264.
* J. Levine, *Knot cobordism groups in codimension two* (1969), Comment. Math. Helv. 44, 229--244.
* K. Murasugi, *On a certain numerical invariant of link types* (1965), Trans. Amer. Math. Soc.
  117, 387--422.

## Tags

knot theory, torus braid, Tristram--Levine signature, nullity, averaged signature
-/

public section

namespace PaperLib.KnotTheory.TristramLevine

open Filter Topology TauCeti
open TauCeti.MarkovBraid BraidGroup BraidWord KnotTheory
open scoped Finset Matrix ComplexConjugate Real

/-! ### 1. Threshold counts and exact step-function formulas for signature and nullity -/

/-- Threshold count `N_>^{(m)}(ω)` of indices `j ∈ Fin (m - 1)` (representing `j' = j + 1`) with
`2 (j + 1) < m` and `Re(ω) > -cos(2 (j + 1) π / m)`. -/
noncomputable def torusTwoPosCount (m : ℕ) (ω : Circle) : ℕ := by
  classical exact #{j : Fin (m - 1) |
    2 * (j.val + 1) < m ∧ -Real.cos ((2 * (j.val + 1) : ℕ) * Real.pi / m) < (ω : ℂ).re}

/-- Defining cardinality formula for `PaperLib.KnotTheory.TristramLevine.torusTwoPosCount`. -/
theorem torusTwoPosCount_def (m : ℕ) (ω : Circle) [DecidablePred fun j : Fin (m - 1) ↦
    2 * (j.val + 1) < m ∧ -Real.cos ((2 * (j.val + 1) : ℕ) * Real.pi / m) < (ω : ℂ).re] :
    torusTwoPosCount m ω = #{j : Fin (m - 1) |
      2 * (j.val + 1) < m ∧ -Real.cos ((2 * (j.val + 1) : ℕ) * Real.pi / m) < (ω : ℂ).re} := by
  rw [torusTwoPosCount]; congr!

/-- Threshold count `N_=^{(m)}(ω)` of indices `j ∈ Fin (m - 1)` (representing `j' = j + 1`) with
`2 (j + 1) < m` and `Re(ω) = -cos(2 (j + 1) π / m)`. -/
noncomputable def torusTwoZeroCount (m : ℕ) (ω : Circle) : ℕ := by
  classical exact #{j : Fin (m - 1) |
    2 * (j.val + 1) < m ∧ (ω : ℂ).re = -Real.cos ((2 * (j.val + 1) : ℕ) * Real.pi / m)}

/-- Defining cardinality formula for `PaperLib.KnotTheory.TristramLevine.torusTwoZeroCount`. -/
theorem torusTwoZeroCount_def (m : ℕ) (ω : Circle) [DecidablePred fun j : Fin (m - 1) ↦
    2 * (j.val + 1) < m ∧ (ω : ℂ).re = -Real.cos ((2 * (j.val + 1) : ℕ) * Real.pi / m)] :
    torusTwoZeroCount m ω = #{j : Fin (m - 1) |
      2 * (j.val + 1) < m ∧ (ω : ℂ).re = -Real.cos ((2 * (j.val + 1) : ℕ) * Real.pi / m)} := by
  rw [torusTwoZeroCount]; congr!

private lemma re_circle_exp (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private lemma card_filter_val_lt {N b : ℕ} (hb : b ≤ N) :
    #(Finset.univ.filter fun k : Fin N ↦ k.val < b) = b := by
  have hbij : (Finset.univ.filter fun k : Fin N ↦ k.val < b) =
      (Finset.univ : Finset (Fin b)).map (Fin.castLEEmb hb) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma neg_cos_strictMono_torus {m a b : ℕ} (hb : 2 * (b + 1) < m) (hab : a < b) :
    -Real.cos ((2 * (a + 1) : ℕ) * Real.pi / m) <
      -Real.cos ((2 * (b + 1) : ℕ) * Real.pi / m) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  refine neg_lt_neg (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
  · rw [div_le_iff₀ hm_pos]
    have : ((2 * (b + 1) : ℕ) : ℝ) ≤ m := by exact_mod_cast hb.le
    nlinarith [Real.pi_pos]
  · refine div_lt_div_of_pos_right ?_ hm_pos
    have : ((2 * (a + 1) : ℕ) : ℝ) < (2 * (b + 1) : ℕ) := by exact_mod_cast (by omega)
    nlinarith [Real.pi_pos]

private lemma torusTwoZeroCount_eq_zero_of_ne {m : ℕ} {ω : Circle}
    (hne : ∀ k : Fin (m - 1), 2 * (k.val + 1) < m →
      (ω : ℂ).re ≠ -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m)) :
    torusTwoZeroCount m ω = 0 := by
  classical
  rw [torusTwoZeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ ⟨hk_lt, hk_re⟩
  exact hne k hk_lt hk_re

private lemma torusTwoPosCount_eq_of_threshold {m b : ℕ} {ω : Circle}
    (hb_le : b ≤ m - 1) (hb_half : ∀ k : Fin (m - 1), k.val < b → 2 * (k.val + 1) < m)
    (hbelow : ∀ k : Fin (m - 1), k.val < b →
      -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m) < (ω : ℂ).re)
    (habove : ∀ k : Fin (m - 1), 2 * (k.val + 1) < m → b ≤ k.val →
      (ω : ℂ).re ≤ -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m)) :
    torusTwoPosCount m ω = b := by
  classical
  have hfilt : Finset.univ.filter (fun k : Fin (m - 1) ↦ 2 * (k.val + 1) < m ∧
      -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m) < (ω : ℂ).re) =
      Finset.univ.filter (fun k : Fin (m - 1) ↦ k.val < b) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hk_m, hk_re⟩ ↦ ?_, fun hk_lt ↦ ⟨hb_half k hk_lt, hbelow k hk_lt⟩⟩
    by_contra hge
    linarith [habove k hk_m (not_lt.mp hge)]
  rw [torusTwoPosCount_def]
  exact (congrArg Finset.card hfilt).trans (card_filter_val_lt hb_le)

/-- For every `m` and every `ω : Circle`, `torusTwoZeroCount m ω ≤ 1`. -/
theorem torusTwoZeroCount_le_one (m : ℕ) (ω : Circle) : torusTwoZeroCount m ω ≤ 1 := by
  classical
  rw [torusTwoZeroCount_def, Finset.card_le_one]
  intro j₁ hj₁ j₂ hj₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · linarith [neg_cos_strictMono_torus hj₂.1 hlt]
  · linarith [neg_cos_strictMono_torus hj₁.1 hgt]

private lemma torusTwoEigenvalue_chord_setup {m : ℕ} {ω : Circle} (hω : ω ≠ 1) (j : Fin (m - 1)) :
    ∃ c θ : ℝ, 0 < c ∧
      torusTwoEigenvalue m ω j = 4 * c * (Real.cos θ - c) ∧
      2 * (Real.cos θ + c) * (Real.cos θ - c) =
        (ω : ℂ).re + Real.cos ((2 * (j.val + 1) : ℕ) * Real.pi / m) ∧
      (2 * (j.val + 1) < m → 0 < Real.cos θ) ∧
      (¬ 2 * (j.val + 1) < m → Real.cos θ ≤ 0) := by
  have hm2 : 2 ≤ m := by have := j.isLt; omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hne : (1 : ℂ) - (ω : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hω (Circle.ext h.symm)
  set c : ℝ := ‖(1 : ℂ) - (ω : ℂ)‖ / 2
  set θ : ℝ := ((j.val + 1 : ℕ) : ℝ) * Real.pi / m
  have hsq := Complex.norm_sub_one_sq_eq_of_norm_eq_one ω.norm_coe
  rw [norm_sub_rev (ω : ℂ) 1] at hsq
  have h2θ : ((2 * (j.val + 1) : ℕ) : ℝ) * Real.pi / m = 2 * θ := by
    simp only [θ]; push_cast; ring
  refine ⟨c, θ, half_pos (norm_pos_iff.mpr hne), torusTwoEigenvalue_def m ω j, ?_, ?_, ?_⟩
  · rw [h2θ]
    linarith [Real.cos_two_mul θ, show 4 * c ^ 2 = ‖(1 : ℂ) - (ω : ℂ)‖ ^ 2 by simp only [c]; ring]
  · intro hlt
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : (0 : ℝ) < θ := by simp only [θ]; positivity
      linarith [Real.pi_pos]
    · simp only [θ]; rw [div_lt_div_iff₀ hm_pos two_pos]
      have : ((j.val + 1 : ℕ) : ℝ) * 2 < m := by exact_mod_cast (by omega : (j.val + 1) * 2 < m)
      nlinarith [Real.pi_pos]
  · intro hge
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    · simp only [θ]; rw [le_div_iff₀ hm_pos]
      have : (m : ℝ) ≤ 2 * ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith [Real.pi_pos]
    · simp only [θ]; rw [div_le_iff₀ hm_pos]
      have : ((j.val + 1 : ℕ) : ℝ) ≤ m := by have := j.isLt; exact_mod_cast (by omega)
      nlinarith [Real.pi_pos]

private lemma torusTwoEigenvalue_pos_iff {m : ℕ} {ω : Circle} (hω : ω ≠ 1) (j : Fin (m - 1)) :
    0 < torusTwoEigenvalue m ω j ↔
      2 * (j.val + 1) < m ∧ -Real.cos ((2 * (j.val + 1) : ℕ) * Real.pi / m) < (ω : ℂ).re := by
  obtain ⟨c, θ, hc, heig, hfac, hpos, hnonpos⟩ := torusTwoEigenvalue_chord_setup hω j
  rw [heig, mul_pos_iff_of_pos_left (by positivity)]
  by_cases hlt : 2 * (j.val + 1) < m
  · have hsum : 0 < 2 * (Real.cos θ + c) := by linarith [hpos hlt]
    simp only [hlt, true_and]
    constructor <;> intro h <;> nlinarith
  · simp only [hlt, false_and, iff_false]; linarith [hnonpos hlt]

private lemma torusTwoEigenvalue_eq_zero_iff {m : ℕ} {ω : Circle} (hω : ω ≠ 1) (j : Fin (m - 1)) :
    torusTwoEigenvalue m ω j = 0 ↔
      2 * (j.val + 1) < m ∧ (ω : ℂ).re = -Real.cos ((2 * (j.val + 1) : ℕ) * Real.pi / m) := by
  obtain ⟨c, θ, hc, heig, hfac, hpos, hnonpos⟩ := torusTwoEigenvalue_chord_setup hω j
  rw [heig, mul_eq_zero, or_iff_right (by positivity)]
  by_cases hlt : 2 * (j.val + 1) < m
  · have hsum : 0 < 2 * (Real.cos θ + c) := by linarith [hpos hlt]
    simp only [hlt, true_and]
    constructor <;> intro h <;> nlinarith
  · simp only [hlt, false_and, iff_false]; linarith [hnonpos hlt]

private lemma twoStrand_nat_eq (m : ℕ) :
    twoStrand (m : ℤ) = ⟨1, (torusBraidWord m).toBraid⟩ := by
  rw [twoStrand_def, toBraid_torusBraidWord, zpow_natCast]

private lemma isUnit_det_conjTranspose_torusTwoUnitary {m : ℕ} {ω : Circle} (hω : ω ≠ 1) :
    IsUnit (torusTwoUnitary m ω)ᴴ.det := by
  rw [Matrix.det_conjTranspose]
  exact (isUnit_det_torusTwoUnitary hω).star

private lemma conjTranspose_torusTwoUnitary_congr {m : ℕ} {ω : Circle} (hω : ω ≠ 1) :
    (torusTwoUnitary m ω)ᴴ *
        tristramLevineForm ((torusTwoSeifertMatrix (m - 1)).map ((↑) : ℤ → ℝ)) (ω : ℂ) *
        ((torusTwoUnitary m ω)ᴴ)ᴴ =
      (Matrix.diagonal (torusTwoEigenvalue m ω)).map ((↑) : ℝ → ℂ) := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    conjTranspose_torusTwoUnitary_mul_tristramLevineForm (m := m) hω

/-- For the trivial zero-crossing braid `twoStrand 0`, the Tristram--Levine signature vanishes
identically for all `ω : ℂ`. -/
@[simp] theorem tristramLevineSignature_twoStrand_zero (ω : ℂ) :
    (twoStrand 0).tristramLevineSignature ω = 0 := by
  have h0 : twoStrand 0 = ⟨1, (torusBraidWord 0).toBraid⟩ := twoStrand_nat_eq 0
  rw [h0, tristramLevineSignature_mk,
    ← TauCeti.KnotTheory.tristramLevineSignature_submatrix_equiv_self
      (seifertLoopsTorusBraidWordEquiv 0).symm,
    Equiv.symm_symm, Matrix.submatrix_map, submatrix_seifertMatrix_torusBraidWord]
  have hz : (torusTwoSeifertMatrix (0 - 1)).map ((↑) : ℤ → ℝ) = 0 :=
    Matrix.ext fun i _ ↦ Fin.elim0 i
  rw [hz, TauCeti.KnotTheory.tristramLevineSignature_zero_matrix]

/-- **Exact nullity step formula for two-strand torus braids** away from `ω = 1`:
`(twoStrand m).tristramLevineNullity ω = torusTwoZeroCount m ω` for `1 ≤ m`. -/
theorem tristramLevineNullity_twoStrand_of_ne_one {m : ℕ} (hm : 1 ≤ m) {ω : Circle} (hω : ω ≠ 1) :
    (twoStrand (m : ℤ)).tristramLevineNullity (ω : ℂ) = torusTwoZeroCount m ω := by
  classical
  have hωc : (ω : ℂ) ≠ 1 := fun h ↦ hω (Circle.ext h)
  rw [twoStrand_nat_eq,
    tristramLevineNullity_mk_of_usesAllLevels (usesAllLevels_torusBraidWord hm) hωc,
    ← TauCeti.KnotTheory.tristramLevineNullity_submatrix_equiv_self
      (seifertLoopsTorusBraidWordEquiv m).symm,
    Equiv.symm_symm, Matrix.submatrix_map, submatrix_seifertMatrix_torusBraidWord,
    TauCeti.KnotTheory.tristramLevineNullity_def]
  have hPH := isUnit_det_conjTranspose_torusTwoUnitary (m := m) hω
  have hPHH : IsUnit ((torusTwoUnitary m ω)ᴴ)ᴴ.det := by
    rw [Matrix.conjTranspose_conjTranspose]; exact isUnit_det_torusTwoUnitary hω
  rw [← Matrix.nullity_congr hPH hPHH, conjTranspose_torusTwoUnitary_congr hω,
    Matrix.diagonal_map (by simp), Matrix.nullity_diagonal, torusTwoZeroCount_def]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Complex.ofReal_eq_zero,
    torusTwoEigenvalue_eq_zero_iff hω]

/-- **Exact signature step formula for two-strand torus braids** away from `ω = 1` (`1 ≤ m`):
`(twoStrand m).tristramLevineSignature ω = 2 * N_>^{(m)}(ω) + N_=^{(m)}(ω) - (m - 1)`. -/
theorem tristramLevineSignature_twoStrand_of_ne_one {m : ℕ} (hm : 1 ≤ m) {ω : Circle}
    (hω : ω ≠ 1) :
    (twoStrand (m : ℤ)).tristramLevineSignature (ω : ℂ) =
      2 * (torusTwoPosCount m ω : ℤ) + (torusTwoZeroCount m ω : ℤ) - ((m : ℤ) - 1) := by
  classical
  -- Step 1: Reduce to the diagonalized Toeplitz matrix via unitary congruence.
  rw [twoStrand_nat_eq, tristramLevineSignature_mk,
    ← TauCeti.KnotTheory.tristramLevineSignature_submatrix_equiv_self
      (seifertLoopsTorusBraidWordEquiv m).symm,
    Equiv.symm_symm, Matrix.submatrix_map, submatrix_seifertMatrix_torusBraidWord,
    TauCeti.KnotTheory.tristramLevineSignature_def]
  rw [(isHermitian_tristramLevineForm _ _).signature_eq_of_congr_diagonal
    (isUnit_det_conjTranspose_torusTwoUnitary hω) (conjTranspose_torusTwoUnitary_congr hω)]
  -- Step 2: Identify the positive and zero eigenvalue sets with `torusTwoPosCount` and `ZeroCount`.
  set P : Finset (Fin (m - 1)) :=
    Finset.univ.filter fun j ↦ 0 < torusTwoEigenvalue m ω j
  set Z : Finset (Fin (m - 1)) :=
    Finset.univ.filter fun j ↦ torusTwoEigenvalue m ω j = 0
  have hP_card : #P = torusTwoPosCount m ω := by
    rw [torusTwoPosCount_def]; congr 1; ext j
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, torusTwoEigenvalue_pos_iff hω]
  have hZ_card : #Z = torusTwoZeroCount m ω := by
    rw [torusTwoZeroCount_def]; congr 1; ext j
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, torusTwoEigenvalue_eq_zero_iff hω]
  rw [← hP_card, ← hZ_card]
  -- Step 3: Sum the `±1, 0` signs across `Fin (m - 1)` to obtain `2 * #P + #Z - (m - 1)`.
  have hterm (j : Fin (m - 1)) :
      (if 0 < torusTwoEigenvalue m ω j then (1 : ℤ)
       else if torusTwoEigenvalue m ω j < 0 then -1 else 0) =
      2 * (if j ∈ P then (1 : ℤ) else 0) + (if j ∈ Z then (1 : ℤ) else 0) - 1 := by
    simp only [P, Z, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy 0 (torusTwoEigenvalue m ω j) with hpos | hzero | hneg
    · have hne0 : torusTwoEigenvalue m ω j ≠ 0 := hpos.ne'
      simp [hpos, hne0]
    · have h0 : torusTwoEigenvalue m ω j = 0 := hzero.symm
      simp [h0]
    · have hnp : ¬ 0 < torusTwoEigenvalue m ω j := not_lt_of_gt hneg
      have hne0 : torusTwoEigenvalue m ω j ≠ 0 := hneg.ne
      simp [hneg, hnp, hne0]
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

private lemma cos_two_mul_succ_pi_div_lt_one {m : ℕ} {j : Fin (m - 1)}
    (hlt : 2 * (j.val + 1) < m) : Real.cos ((2 * (j.val + 1) : ℕ) * Real.pi / m) < 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [← Real.cos_zero]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
  rw [div_le_iff₀ hm_pos]
  have : ((2 * (j.val + 1) : ℕ) : ℝ) ≤ m := by exact_mod_cast hlt.le
  nlinarith [Real.pi_pos]

/-- At `ω = -1`, `(twoStrand m).tristramLevineNullity (-1) = 0` for `1 ≤ m`. -/
theorem tristramLevineNullity_twoStrand_neg_one {m : ℕ} (hm : 1 ≤ m) :
    (twoStrand (m : ℤ)).tristramLevineNullity (-1) = 0 := by
  have hcoe : ((-1 : Circle) : ℂ) = -1 := rfl
  rw [← hcoe, tristramLevineNullity_twoStrand_of_ne_one hm (Circle.neg_ne_self 1)]
  refine torusTwoZeroCount_eq_zero_of_ne fun j hj hre ↦ ?_
  rw [hcoe, Complex.neg_re, Complex.one_re] at hre
  linarith [cos_two_mul_succ_pi_div_lt_one hj]

/-- **Classical Murasugi signature of two-strand torus braids**:
`(twoStrand m).tristramLevineSignature (-1) = -(m - 1)` for `1 ≤ m`. -/
theorem tristramLevineSignature_twoStrand_neg_one {m : ℕ} (hm : 1 ≤ m) :
    (twoStrand (m : ℤ)).tristramLevineSignature (-1) = -((m - 1 : ℕ) : ℤ) := by
  have hcoe : ((-1 : Circle) : ℂ) = -1 := rfl
  rw [← hcoe, tristramLevineSignature_twoStrand_of_ne_one hm (Circle.neg_ne_self 1)]
  have hZ : torusTwoZeroCount m (-1) = 0 := by
    rw [← tristramLevineNullity_twoStrand_of_ne_one hm (Circle.neg_ne_self 1), hcoe,
      tristramLevineNullity_twoStrand_neg_one hm]
  have hP : torusTwoPosCount m (-1) = 0 :=
    torusTwoPosCount_eq_of_threshold (Nat.zero_le _) (fun k hk ↦ by omega)
      (fun k hk ↦ by omega) fun k hk_m _ ↦ by
        rw [hcoe, Complex.neg_re, Complex.one_re]
        linarith [cos_two_mul_succ_pi_div_lt_one hk_m]
  rw [hP, hZ]; omega

/-! ### 2. Jumps, averaged signatures, and parity split at `ω = 1` -/

/-- Upper-semicircle Alexander root `ω_j^+ = exp(i (m - 2j) π / m) : Circle` of `twoStrand m`
for `1 ≤ j` and `2 j < m`. -/
noncomputable def torusTwoRoot (m j : ℕ) : Circle :=
  Circle.exp (((m : ℝ) - 2 * (j : ℝ)) * Real.pi / m)

/-- Defining formula for `PaperLib.KnotTheory.TristramLevine.torusTwoRoot`. -/
theorem torusTwoRoot_def (m j : ℕ) :
    torusTwoRoot m j = Circle.exp (((m : ℝ) - 2 * (j : ℝ)) * Real.pi / m) := by
  rw [torusTwoRoot]

/-- Real part of `torusTwoRoot m j`: `Re(ω_j^+) = -cos(2 j π / m)` when `1 ≤ m`. -/
theorem re_torusTwoRoot {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (torusTwoRoot m j : ℂ).re = -Real.cos ((2 * j : ℕ) * Real.pi / m) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [torusTwoRoot_def, re_circle_exp,
    show ((m : ℝ) - 2 * (j : ℝ)) * Real.pi / m = Real.pi - ((2 * j : ℕ) : ℝ) * Real.pi / m by
      push_cast; field_simp [hm_pos.ne'],
    Real.cos_pi_sub]

private lemma neg_cos_two_mul_pi_div_eq_cos {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    -Real.cos ((2 * r : ℕ) * Real.pi / m) =
      Real.cos (((m : ℝ) - 2 * (r : ℝ)) * Real.pi / m) := by
  simpa only [torusTwoRoot_def, re_circle_exp] using (re_torusTwoRoot hm r).symm

private lemma torusTwoAngle_mem_Ioo {m j : ℕ} (hj1 : 1 ≤ j) (hjm : 2 * j < m) :
    0 < ((m : ℝ) - 2 * (j : ℝ)) * Real.pi / m ∧
      ((m : ℝ) - 2 * (j : ℝ)) * Real.pi / m < Real.pi := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  refine ⟨div_pos ?_ hm_pos, (div_lt_iff₀ hm_pos).mpr ?_⟩
  · have : (2 * (j : ℝ)) < m := by exact_mod_cast hjm
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    nlinarith [Real.pi_pos]

private lemma torusTwoRoot_ne_one {m j : ℕ} (hj1 : 1 ≤ j) (hjm : 2 * j < m) :
    torusTwoRoot m j ≠ 1 := by
  obtain ⟨hθ_pos, hθ_lt⟩ := torusTwoAngle_mem_Ioo hj1 hjm
  rw [torusTwoRoot_def]
  exact Circle.exp_ne_one_of_pos_of_lt_two_pi hθ_pos (by linarith [Real.pi_pos])

private lemma posCount_at_re_lt {m j₀ : ℕ} (hj1 : 1 ≤ j₀) (hjm : 2 * j₀ < m) {ω : Circle}
    (hre_gt : -Real.cos ((2 * j₀ : ℕ) * Real.pi / m) < (ω : ℂ).re)
    (hre_lt : ∀ k : Fin (m - 1), 2 * (k.val + 1) < m → j₀ < k.val + 1 →
      (ω : ℂ).re < -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m)) :
    torusTwoPosCount m ω = j₀ ∧ torusTwoZeroCount m ω = 0 := by
  have hbelow (k : Fin (m - 1)) (hk : k.val < j₀) :
      -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m) < (ω : ℂ).re := by
    rcases eq_or_lt_of_le (by omega : k.val + 1 ≤ j₀) with heq | hlt
    · rwa [heq]
    · have hmono := neg_cos_strictMono_torus (m := m) (a := k.val) (b := j₀ - 1) (by omega)
        (by omega)
      rw [show j₀ - 1 + 1 = j₀ by omega] at hmono
      linarith
  refine ⟨torusTwoPosCount_eq_of_threshold (by omega) (fun _ hk ↦ by omega) hbelow
    (fun k hk_m hge ↦ (hre_lt k hk_m (by omega)).le), ?_⟩
  refine torusTwoZeroCount_eq_zero_of_ne fun k hk_m ↦ ?_
  rcases lt_or_ge k.val j₀ with hk_lt | hk_ge
  · exact (hbelow k hk_lt).ne'
  · exact (hre_lt k hk_m (by omega)).ne

private lemma posCount_at_re_gt {m j₀ : ℕ} (hj1 : 1 ≤ j₀) (hjm : 2 * j₀ < m) {ω : Circle}
    (hre_lt : (ω : ℂ).re < -Real.cos ((2 * j₀ : ℕ) * Real.pi / m))
    (hre_gt : ∀ k : Fin (m - 1), k.val + 1 < j₀ →
      -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m) < (ω : ℂ).re) :
    torusTwoPosCount m ω = j₀ - 1 ∧ torusTwoZeroCount m ω = 0 := by
  have habove (k : Fin (m - 1)) (hk_m : 2 * (k.val + 1) < m) (hge : j₀ - 1 ≤ k.val) :
      (ω : ℂ).re < -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m) := by
    rcases eq_or_lt_of_le (by omega : j₀ ≤ k.val + 1) with heq | hgt
    · rwa [← heq]
    · have hmono := neg_cos_strictMono_torus (m := m) (a := j₀ - 1) (b := k.val) hk_m
        (by omega)
      rw [show j₀ - 1 + 1 = j₀ by omega] at hmono
      linarith
  refine ⟨torusTwoPosCount_eq_of_threshold (by omega) (fun _ hk ↦ by omega)
    (fun k hk ↦ hre_gt k (by omega)) (fun k hk_m hge ↦ (habove k hk_m hge).le), ?_⟩
  refine torusTwoZeroCount_eq_zero_of_ne fun k hk_m ↦ ?_
  rcases lt_or_ge k.val (j₀ - 1) with hk_lt | hk_ge
  · exact (hre_gt k (by omega)).ne'
  · exact (habove k hk_m hk_ge).ne

/-- At each root `torusTwoRoot m j` (`1 ≤ j`, `2 j < m`),
`(twoStrand m).tristramLevineNullity = 1`. -/
theorem tristramLevineNullity_twoStrand_torusTwoRoot {m j : ℕ} (hj1 : 1 ≤ j) (hjm : 2 * j < m) :
    (twoStrand (m : ℤ)).tristramLevineNullity (torusTwoRoot m j : ℂ) = 1 := by
  have hm1 : 1 ≤ m := by omega
  rw [tristramLevineNullity_twoStrand_of_ne_one hm1 (torusTwoRoot_ne_one hj1 hjm)]
  have hle := torusTwoZeroCount_le_one m (torusTwoRoot m j)
  classical
  have hpos : 0 < torusTwoZeroCount m (torusTwoRoot m j) := by
    rw [torusTwoZeroCount_def, Finset.card_pos]
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, show j - 1 + 1 = j by omega]
    exact ⟨hjm, re_torusTwoRoot hm1 j⟩
  omega

/-- At each root `torusTwoRoot m j` (`1 ≤ j`, `2 j < m`),
`(twoStrand m).tristramLevineSignature = 2 j - m`. -/
theorem tristramLevineSignature_twoStrand_torusTwoRoot {m j : ℕ} (hj1 : 1 ≤ j) (hjm : 2 * j < m) :
    (twoStrand (m : ℤ)).tristramLevineSignature (torusTwoRoot m j : ℂ) = 2 * (j : ℤ) - m := by
  have hm1 : 1 ≤ m := by omega
  rw [tristramLevineSignature_twoStrand_of_ne_one hm1 (torusTwoRoot_ne_one hj1 hjm)]
  have hZ : torusTwoZeroCount m (torusTwoRoot m j) = 1 := by
    rw [← tristramLevineNullity_twoStrand_of_ne_one hm1 (torusTwoRoot_ne_one hj1 hjm),
      tristramLevineNullity_twoStrand_torusTwoRoot hj1 hjm]
  have hP : torusTwoPosCount m (torusTwoRoot m j) = j - 1 := by
    refine torusTwoPosCount_eq_of_threshold (by omega) (fun _ hk ↦ by omega) ?_ ?_
    · intro k hk
      rw [re_torusTwoRoot hm1 j]
      have hmono := neg_cos_strictMono_torus (m := m) (a := k.val) (b := j - 1) (by omega) hk
      rwa [show j - 1 + 1 = j by omega] at hmono
    · intro k hk_m hge
      rw [re_torusTwoRoot hm1 j]
      rcases eq_or_lt_of_le (by omega : j ≤ k.val + 1) with heq | hgt
      · rw [heq]
      · have hmono := neg_cos_strictMono_torus (m := m) (a := j - 1) (b := k.val) hk_m
          (by omega)
        rw [show j - 1 + 1 = j by omega] at hmono
        exact hmono.le
  rw [hP, hZ]; omega

/-- Clockwise limit at `torusTwoRoot m j`: `σ_{ω_j^+}^-(twoStrand m) = 2 j - m + 1`. -/
theorem tristramLevineLeftLim_twoStrand_torusTwoRoot {m j : ℕ} (hj1 : 1 ≤ j) (hjm : 2 * j < m) :
    (twoStrand (m : ℤ)).tristramLevineLeftLim (torusTwoRoot m j) = 2 * (j : ℤ) - m + 1 := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  set θ₀ : ℝ := ((m : ℝ) - 2 * (j : ℝ)) * Real.pi / m
  obtain ⟨hθ_pos, hθ_lt⟩ := torusTwoAngle_mem_Ioo hj1 hjm
  set δ : ℝ := min θ₀ (2 * Real.pi / m)
  have hδ_pos : 0 < δ := lt_min hθ_pos (by positivity)
  refine tristramLevineLeftLim_eq_of_eventually ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ_pos)] with t ht
  -- Step 1: Rotate `torusTwoRoot m j` clockwise by `t ∈ (-δ, 0)` into `(0, θ₀)`.
  have ht_gt : -θ₀ < t := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1
  have ht_step : -(2 * Real.pi / m) < t := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1
  have ht_neg : t < 0 := ht.2
  rw [torusTwoRoot_def, ← Circle.exp_add]
  have hne1 : Circle.exp (θ₀ + t) ≠ 1 :=
    Circle.exp_ne_one_of_pos_of_lt_two_pi (by linarith) (by linarith [Real.pi_pos])
  rw [tristramLevineSignature_twoStrand_of_ne_one hm1 hne1]
  -- Step 2: Pin `Re(exp (θ₀ + t))` strictly between the `j`-th and `(j + 1)`-th thresholds.
  have hre_gt : -Real.cos ((2 * j : ℕ) * Real.pi / m) < (Circle.exp (θ₀ + t) : ℂ).re := by
    rw [neg_cos_two_mul_pi_div_eq_cos hm1 j, re_circle_exp]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hθ_lt.le (by linarith)
  have hre_lt : ∀ k : Fin (m - 1), 2 * (k.val + 1) < m → j < k.val + 1 →
      (Circle.exp (θ₀ + t) : ℂ).re < -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m) := by
    intro k hk_m hk_gt
    rw [neg_cos_two_mul_pi_div_eq_cos hm1 (k.val + 1), re_circle_exp]
    set θ_k : ℝ := ((m : ℝ) - 2 * ((k.val + 1 : ℕ) : ℝ)) * Real.pi / m
    have hθk_nonneg : 0 ≤ θ_k := by
      refine div_nonneg ?_ hm_pos.le
      have : (2 * ((k.val + 1 : ℕ) : ℝ)) ≤ m := by exact_mod_cast hk_m.le
      nlinarith [Real.pi_pos]
    have hdiff : θ_k < θ₀ + t := by
      have hgap : θ₀ - θ_k ≥ 2 * Real.pi / m := by
        simp only [θ₀, θ_k]
        rw [ge_iff_le, ← sub_div, div_le_div_iff_of_pos_right hm_pos]
        have : (j : ℝ) + 1 ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast hk_gt
        nlinarith [Real.pi_pos]
      linarith
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθk_nonneg (by linarith) hdiff
  obtain ⟨hP, hZ⟩ := posCount_at_re_lt hj1 hjm hre_gt hre_lt
  rw [hP, hZ]; omega

/-- Counterclockwise limit at `torusTwoRoot m j`: `σ_{ω_j^+}^+(twoStrand m) = 2 j - m - 1`. -/
theorem tristramLevineRightLim_twoStrand_torusTwoRoot {m j : ℕ} (hj1 : 1 ≤ j) (hjm : 2 * j < m) :
    (twoStrand (m : ℤ)).tristramLevineRightLim (torusTwoRoot m j) = 2 * (j : ℤ) - m - 1 := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  set θ₀ : ℝ := ((m : ℝ) - 2 * (j : ℝ)) * Real.pi / m
  obtain ⟨hθ_pos, hθ_lt⟩ := torusTwoAngle_mem_Ioo hj1 hjm
  set δ : ℝ := min (Real.pi - θ₀) (2 * Real.pi / m)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hθ_lt) (by positivity)
  refine tristramLevineRightLim_eq_of_eventually ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
  -- Step 1: Rotate `torusTwoRoot m j` counterclockwise by `t ∈ (0, δ)` into `(θ₀, π)`.
  have ht_pos : 0 < t := ht.1
  have ht_pi : t < Real.pi - θ₀ := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_step : t < 2 * Real.pi / m := lt_of_lt_of_le ht.2 (min_le_right _ _)
  rw [torusTwoRoot_def, ← Circle.exp_add]
  have hne1 : Circle.exp (θ₀ + t) ≠ 1 :=
    Circle.exp_ne_one_of_pos_of_lt_two_pi (by linarith) (by linarith [Real.pi_pos])
  rw [tristramLevineSignature_twoStrand_of_ne_one hm1 hne1]
  -- Step 2: Pin `Re(exp (θ₀ + t))` strictly between the `(j - 1)`-th and `j`-th thresholds.
  have hre_lt : (Circle.exp (θ₀ + t) : ℂ).re < -Real.cos ((2 * j : ℕ) * Real.pi / m) := by
    rw [neg_cos_two_mul_pi_div_eq_cos hm1 j, re_circle_exp]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le (by linarith) (by linarith)
  have hre_gt : ∀ k : Fin (m - 1), k.val + 1 < j →
      -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m) < (Circle.exp (θ₀ + t) : ℂ).re := by
    intro k hk_lt
    rw [neg_cos_two_mul_pi_div_eq_cos hm1 (k.val + 1), re_circle_exp]
    set θ_k : ℝ := ((m : ℝ) - 2 * ((k.val + 1 : ℕ) : ℝ)) * Real.pi / m
    have hθk_le_pi : θ_k ≤ Real.pi := by
      rw [div_le_iff₀ hm_pos]
      have : (0 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by positivity
      nlinarith [Real.pi_pos]
    have hdiff : θ₀ + t < θ_k := by
      have hgap : θ_k - θ₀ ≥ 2 * Real.pi / m := by
        simp only [θ₀, θ_k]
        rw [ge_iff_le, ← sub_div, div_le_div_iff_of_pos_right hm_pos]
        have : ((k.val + 1 : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hk_lt
        nlinarith [Real.pi_pos]
      linarith
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθk_le_pi hdiff
  obtain ⟨hP, hZ⟩ := posCount_at_re_gt hj1 hjm hre_lt hre_gt
  rw [hP, hZ]; omega

/-- **Signature jump at `torusTwoRoot m j`**: `j_{ω_j^+}(twoStrand m) = -2`. -/
theorem tristramLevineJump_twoStrand_torusTwoRoot {m j : ℕ} (hj1 : 1 ≤ j) (hjm : 2 * j < m) :
    (twoStrand (m : ℤ)).tristramLevineJump (torusTwoRoot m j) = -2 := by
  rw [tristramLevineJump_def, tristramLevineRightLim_twoStrand_torusTwoRoot hj1 hjm,
    tristramLevineLeftLim_twoStrand_torusTwoRoot hj1 hjm]; omega

/-- **Averaged signature at `torusTwoRoot m j`**:
`σ_{ω_j^+}^avg(twoStrand m) = 2 j - m = σ_{ω_j^+}(twoStrand m)`. -/
theorem averagedTristramLevineSignature_twoStrand_torusTwoRoot {m j : ℕ} (hj1 : 1 ≤ j)
    (hjm : 2 * j < m) :
    (twoStrand (m : ℤ)).averagedTristramLevineSignature (torusTwoRoot m j) = 2 * (j : ℚ) - m := by
  rw [averagedTristramLevineSignature_def, tristramLevineLeftLim_twoStrand_torusTwoRoot hj1 hjm,
    tristramLevineRightLim_twoStrand_torusTwoRoot hj1 hjm]; push_cast; ring

/-- **Signature jump at `(torusTwoRoot m j)⁻¹`**: `j_{ω_j^-}(twoStrand m) = 2`. -/
theorem tristramLevineJump_twoStrand_torusTwoRoot_inv {m j : ℕ} (hj1 : 1 ≤ j) (hjm : 2 * j < m) :
    (twoStrand (m : ℤ)).tristramLevineJump (torusTwoRoot m j)⁻¹ = 2 := by
  rw [tristramLevineJump_inv, tristramLevineJump_twoStrand_torusTwoRoot hj1 hjm]; norm_num

/-- **Averaged signature at `(torusTwoRoot m j)⁻¹`**: `σ_{ω_j^-}^avg(twoStrand m) = 2 j - m`. -/
theorem averagedTristramLevineSignature_twoStrand_torusTwoRoot_inv {m j : ℕ} (hj1 : 1 ≤ j)
    (hjm : 2 * j < m) :
    (twoStrand (m : ℤ)).averagedTristramLevineSignature (torusTwoRoot m j)⁻¹ =
      2 * (j : ℚ) - m := by
  rw [averagedTristramLevineSignature_inv,
    averagedTristramLevineSignature_twoStrand_torusTwoRoot hj1 hjm]

private lemma eq_torusTwoRoot_or_inv_of_re_eq {m j : ℕ} (hj1 : 1 ≤ j) (hjm : 2 * j < m)
    {ω : Circle} (hre : (ω : ℂ).re = -Real.cos ((2 * j : ℕ) * Real.pi / m)) :
    ω = torusTwoRoot m j ∨ ω = (torusTwoRoot m j)⁻¹ := by
  obtain ⟨hθ_pos, hθ_lt⟩ := torusTwoAngle_mem_Ioo hj1 hjm
  have hcos := re_torusTwoRoot (by omega : 1 ≤ m) j
  rw [torusTwoRoot_def, re_circle_exp] at hcos
  rw [torusTwoRoot_def, ← Circle.re_eq_cos_iff hθ_pos.le hθ_lt.le ω, hre, ← hcos]

private lemma det_tristramLevineForm_torusBraidWord_ne_zero {m : ℕ} (hm : 1 ≤ m) {ω : Circle}
    (hω : ω ≠ 1) (hzero : torusTwoZeroCount m ω = 0) :
    (tristramLevineForm ((torusBraidWord m).seifertMatrix.map ((↑) : ℤ → ℝ))
      (ω : ℂ)).det ≠ 0 := by
  rw [← Matrix.nullity_eq_zero_iff_det_ne_zero, ← TauCeti.KnotTheory.tristramLevineNullity_def]
  have hnull := tristramLevineNullity_twoStrand_of_ne_one hm hω
  rw [twoStrand_nat_eq,
    tristramLevineNullity_mk_of_usesAllLevels (usesAllLevels_torusBraidWord hm)
      (fun h ↦ hω (Circle.ext h)), hzero] at hnull
  exact hnull

/-- Away from `{torusTwoRoot m j, (torusTwoRoot m j)⁻¹ : 1 ≤ j, 2 j < m}`, the signature jump of
`twoStrand m` (`1 ≤ m`) vanishes on `Circle`. -/
theorem tristramLevineJump_twoStrand_eq_zero_of_ne_torusTwoRoot {m : ℕ} (hm : 1 ≤ m) {ω : Circle}
    (hne : ∀ j : ℕ, 1 ≤ j → 2 * j < m → ω ≠ torusTwoRoot m j ∧ ω ≠ (torusTwoRoot m j)⁻¹) :
    (twoStrand (m : ℤ)).tristramLevineJump ω = 0 := by
  rw [twoStrand_nat_eq, tristramLevineJump_eq_of_toBraid_eq (β := ⟨1, _⟩) rfl]
  rcases eq_or_ne ω 1 with rfl | hω1
  · exact TauCeti.KnotTheory.tristramLevineJump_one _
  · refine TauCeti.KnotTheory.tristramLevineJump_eq_zero_of_det_ne_zero ?_
    refine det_tristramLevineForm_torusBraidWord_ne_zero hm hω1 ?_
    refine torusTwoZeroCount_eq_zero_of_ne fun k hk_lt hk_re ↦ ?_
    obtain ⟨h1, h2⟩ := hne (k.val + 1) (by omega) hk_lt
    exact (eq_torusTwoRoot_or_inv_of_re_eq (by omega) hk_lt hk_re).elim h1 h2

/-- Away from `ω = 1`, `σ_ω^avg(twoStrand m) = σ_ω(twoStrand m)` for every `1 ≤ m` and `ω ≠ 1`. -/
theorem averagedTristramLevineSignature_twoStrand_eq_of_ne_one {m : ℕ} (hm : 1 ≤ m) {ω : Circle}
    (hω : ω ≠ 1) :
    (twoStrand (m : ℤ)).averagedTristramLevineSignature ω =
      (twoStrand (m : ℤ)).tristramLevineSignature (ω : ℂ) := by
  classical
  by_cases hex : ∃ k : Fin (m - 1),
      2 * (k.val + 1) < m ∧ (ω : ℂ).re = -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m)
  · -- Case 1: `ω` is a root `torusTwoRoot m (k + 1)` or its conjugate.
    obtain ⟨k, hk_lt, hk_re⟩ := hex
    rcases eq_torusTwoRoot_or_inv_of_re_eq (by omega) hk_lt hk_re with rfl | rfl
    · rw [averagedTristramLevineSignature_twoStrand_torusTwoRoot (by omega) hk_lt,
        tristramLevineSignature_twoStrand_torusTwoRoot (by omega) hk_lt]; push_cast; ring
    · have hconj : (twoStrand (m : ℤ)).tristramLevineSignature
          ((torusTwoRoot m (k.val + 1))⁻¹ : Circle) =
          (twoStrand (m : ℤ)).tristramLevineSignature (torusTwoRoot m (k.val + 1) : ℂ) := by
        rw [Circle.coe_inv_eq_conj, twoStrand_nat_eq, tristramLevineSignature_mk,
          tristramLevineSignature_mk, TauCeti.KnotTheory.tristramLevineSignature_conj]
      rw [averagedTristramLevineSignature_twoStrand_torusTwoRoot_inv (by omega) hk_lt, hconj,
        tristramLevineSignature_twoStrand_torusTwoRoot (by omega) hk_lt]; push_cast; ring
  · -- Case 2: `torusTwoZeroCount m ω = 0`, so the Tristram--Levine form is nonsingular.
    push Not at hex
    have hzero : torusTwoZeroCount m ω = 0 := torusTwoZeroCount_eq_zero_of_ne hex
    have hdet := det_tristramLevineForm_torusBraidWord_ne_zero hm hω hzero
    rw [twoStrand_nat_eq, averagedTristramLevineSignature_mk, tristramLevineSignature_mk,
      TauCeti.KnotTheory.averagedTristramLevineSignature_eq_of_det_ne_zero hdet]

private lemma eventually_signature_twoStrand_near_one {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (twoStrand (m : ℤ)).tristramLevineSignature (Circle.exp t : ℂ) =
        if Odd m then 0 else -1 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  set δ : ℝ := Real.pi / m
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
  -- Step 1: Ensure `Circle.exp t ≠ 1` for `0 < t < π / m`.
  have ht_pos : 0 < t := ht.1
  have ht_lt : t < Real.pi / m := ht.2
  have hpi : t < Real.pi := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : Real.pi / m ≤ Real.pi / 1 := div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_one h1
    linarith
  have hne1 : Circle.exp t ≠ 1 :=
    Circle.exp_ne_one_of_pos_of_lt_two_pi ht_pos (by linarith [Real.pi_pos])
  rw [tristramLevineSignature_twoStrand_of_ne_one hm hne1]
  -- Step 2: Every threshold `-cos(2(k+1)π/m)` lies strictly below `Re(exp t) = cos t`.
  have hre_all : ∀ k : Fin (m - 1), 2 * (k.val + 1) < m →
      -Real.cos ((2 * (k.val + 1) : ℕ) * Real.pi / m) < (Circle.exp t : ℂ).re := by
    intro k hk_lt
    rw [neg_cos_two_mul_pi_div_eq_cos hm (k.val + 1), re_circle_exp]
    set θ_k : ℝ := ((m : ℝ) - 2 * ((k.val + 1 : ℕ) : ℝ)) * Real.pi / m
    have hθk_le_pi : θ_k ≤ Real.pi := by
      rw [div_le_iff₀ hm_pos]
      have : (0 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by positivity
      nlinarith [Real.pi_pos]
    have ht_lt_θk : t < θ_k := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) - 2 * ((k.val + 1 : ℕ) : ℝ) := by
        have hc : (2 * ((k.val + 1 : ℕ) : ℝ)) + 1 ≤ m := by
          exact_mod_cast (by omega : 2 * (k.val + 1) + 1 ≤ m)
        linarith
      have hle : Real.pi / m ≤ θ_k := by
        simp only [θ_k]
        rw [div_le_div_iff_of_pos_right hm_pos]
        nlinarith [Real.pi_pos]
      linarith
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ht_pos.le hθk_le_pi ht_lt_θk
  -- Step 3: Evaluate `torusTwoZeroCount = 0` and `torusTwoPosCount = (m - 1) / 2`.
  have hZ : torusTwoZeroCount m (Circle.exp t) = 0 :=
    torusTwoZeroCount_eq_zero_of_ne fun k hk_lt ↦ (hre_all k hk_lt).ne'
  have hP : torusTwoPosCount m (Circle.exp t) = (m - 1) / 2 :=
    torusTwoPosCount_eq_of_threshold (Nat.div_le_self _ _) (fun _ hk ↦ by omega)
      (fun k hk ↦ hre_all k (by omega)) (fun _ hk_m hge ↦ by omega)
  rw [hP, hZ]
  by_cases hodd : Odd m
  · simp only [hodd, ↓reduceIte]; obtain ⟨q, rfl⟩ := hodd; omega
  · simp only [hodd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := Nat.not_odd_iff_even.mp hodd; omega

/-- Counterclockwise limit at `ω = 1` for `twoStrand m` (`1 ≤ m`):
`0` if `m` is odd, `-1` if `m` is even. -/
theorem tristramLevineRightLim_twoStrand_one {m : ℕ} (hm : 1 ≤ m) :
    (twoStrand (m : ℤ)).tristramLevineRightLim 1 = if Odd m then 0 else -1 := by
  refine tristramLevineRightLim_eq_of_eventually ?_
  simpa only [one_mul] using eventually_signature_twoStrand_near_one hm

/-- Clockwise limit at `ω = 1` for `twoStrand m` (`1 ≤ m`):
`0` if `m` is odd, `-1` if `m` is even. -/
theorem tristramLevineLeftLim_twoStrand_one {m : ℕ} (hm : 1 ≤ m) :
    (twoStrand (m : ℤ)).tristramLevineLeftLim 1 = if Odd m then 0 else -1 := by
  simpa using (tristramLevineRightLim_inv (twoStrand (m : ℤ)) 1).symm.trans
    (by simpa using tristramLevineRightLim_twoStrand_one hm)

/-- **Averaged signature at `ω = 1` for `twoStrand m` (`1 ≤ m`)**:
`0` if `m` is odd, `-1` if `m` is even. -/
theorem averagedTristramLevineSignature_twoStrand_one {m : ℕ} (hm : 1 ≤ m) :
    (twoStrand (m : ℤ)).averagedTristramLevineSignature 1 = if Odd m then 0 else -1 := by
  rw [averagedTristramLevineSignature_def, tristramLevineLeftLim_twoStrand_one hm,
    tristramLevineRightLim_twoStrand_one hm]
  split_ifs <;> norm_num

/-- **Global agreement of averaged and unaveraged signatures for odd two-strand torus knots**
`twoStrand (2 * k + 1)` everywhere on `Circle`. -/
theorem averagedTristramLevineSignature_twoStrand_odd_eq (k : ℕ) (ω : Circle) :
    (twoStrand (2 * (k : ℤ) + 1)).averagedTristramLevineSignature ω =
      (twoStrand (2 * (k : ℤ) + 1)).tristramLevineSignature (ω : ℂ) := by
  have hcast : (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast]
  rcases eq_or_ne ω 1 with rfl | hω1
  · rw [averagedTristramLevineSignature_twoStrand_one (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h,
      Circle.coe_one, tristramLevineSignature_twoStrand_one, Int.cast_zero]
  · exact averagedTristramLevineSignature_twoStrand_eq_of_ne_one (by omega) hω1

/-- **Separation at `ω = 1` for even two-strand torus links** `twoStrand (2 * k)` (`1 ≤ k`):
`σ_1^avg = -1 ≠ 0 = σ_1`. -/
theorem averagedTristramLevineSignature_twoStrand_even_one {k : ℕ} (hk : 1 ≤ k) :
    (twoStrand (2 * (k : ℤ))).averagedTristramLevineSignature 1 = -1 ∧
      (twoStrand (2 * (k : ℤ))).tristramLevineSignature 1 = 0 := by
  have hcast : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
  refine ⟨?_, tristramLevineSignature_twoStrand_one _⟩
  rw [hcast, averagedTristramLevineSignature_twoStrand_one (by omega)]
  have hnot_odd : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr ⟨k, by omega⟩
  simp [hnot_odd]

section Examples

example : (twoStrand 3).tristramLevineSignature (torusTwoRoot 3 1 : ℂ) = -1 := by
  simpa using tristramLevineSignature_twoStrand_torusTwoRoot (m := 3) (j := 1) (by omega) (by omega)

example : (twoStrand 3).tristramLevineJump (torusTwoRoot 3 1) = -2 :=
  tristramLevineJump_twoStrand_torusTwoRoot (m := 3) (j := 1) (by omega) (by omega)

example : (twoStrand 2).averagedTristramLevineSignature 1 = -1 ∧
    (twoStrand 2).tristramLevineSignature 1 = 0 := by
  simpa using averagedTristramLevineSignature_twoStrand_even_one (k := 1) le_rfl

end Examples

end PaperLib.KnotTheory.TristramLevine
