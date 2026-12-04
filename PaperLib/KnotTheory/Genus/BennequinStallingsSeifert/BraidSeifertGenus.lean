/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.AlgebraicGenusAdditivity
public import TauCeti.KnotTheory.SeifertSurface.Basic

import PaperLib.KnotTheory.TristramLevine.Nullity
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.KnotTheory.BraidWord.SeifertMatrix.ConnectedSum
import TauCeti.KnotTheory.TristramLevine.SEquivalence

import all TauCeti.KnotTheory.Markov.Basic

/-!
# Bennequin--Stallings Euler Bounds, Homogeneous Braid Genus, and Unknot Characterization

This module develops Stallings loop ordering for homogeneous braid words, the
Bennequin--Stallings Euler and Tristram--Levine signature bounds, exact genus formulas for
homogeneous, positive, and negative closed braid knots and `(p, q)` torus knots, the unknot
genus-zero characterization, ambient diffeomorphism invariance on `TauCeti.unknot`, and canonical
benchmark genus evaluations under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.torusBraidWord`: canonical positive `(p, q)`
  torus braid word on `p` strands.
* `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.torusBraid`: one-period `p`-strand torus
  braid `σ₀ σ₁ ⋯ σ_{p-2}`.
* `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.torusMarkovBraid`: `(p, q)` torus braid
  packaged as a `MarkovBraid`.
* `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.trefoilBraid`,
  `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.figureEightBraid`,
  `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.grannyKnot`: canonical right-handed trefoil,
  figure-eight, and granny knot braids.

## Main results

* `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.IsHomogeneous.isUnit_det_seifertMatrix`,
  `IsHomogeneous.two_mul_braidSeifertGenus_eq_sub`,
  `IsHomogeneous.braidSeifertGenus_eq_algebraicGenus`:
  Stallings unimodularity and exact braided Seifert genus of homogeneous closed-braid knots.
* `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert`
  `.braidSeifertGenus_connectedSum_of_isHomogeneous`,
  `schubertGenus_connectedSum_additivity`:
  Schubert--Seifert connected-sum additivity and exact additivity for homogeneous summands.
* `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert`
  `.abs_tristramLevineSignature_le_two_mul_algebraicGenus`,
  `abs_tristramLevineSignature_le_two_mul_braidSeifertGenus`,
  `braidClosure_euler_signature_lowerBound`,
  `positiveBraidClosure_exactSeifertGenus`,
  `negativeBraidClosure_exactSeifertGenus`:
  Bennequin--Stallings Euler and Tristram--Levine signature bounds and exact positive/negative
  genus formulas.
* `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.isKnot_torusMarkovBraid_iff`,
  `braidSeifertGenus_torusMarkovBraid`:
  coprimality criterion and Milnor--Bennequin genus formula `(p - 1) * (q - 1) / 2` for `(p, q)`
  torus knots.
* `PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.seifertGenus_zero_iff_unknotBound`,
  `unknot_invariants_of_braidSeifertGenus_eq_zero`,
  `seifertGenus_transDiffeomorph_unknot`:
  unknot genus-zero characterization and ambient diffeomorphism invariance.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Springer-Verlag, New York, Chapters 2, 6, and 8, ISBN 0-387-98254-X.
* J. S. Birman, *Braids, Links, and Mapping Class Groups* (1974), Annals of Mathematics Studies 82,
  Princeton University Press, Chapters 1 and 3, ISBN 0-691-08149-2.
* G. Burde and H. Zieschang, *Knots* (2003), 2nd ed., De Gruyter Studies in Mathematics 5,
  Walter de Gruyter, Berlin, Chapters 2, 3, and 8, ISBN 3-11-017005-1.

## Tags

knot theory, braid word, Seifert genus, Stallings order, Bennequin inequality, torus knot, unknot
-/

public section

namespace PaperLib.KnotTheory.Genus.BennequinStallingsSeifert

open KnotTheory.KrammerGenusThurston Matrix Polynomial
open TauCeti TauCeti.BraidGroup TauCeti.BraidWord TauCeti.KnotTheory TauCeti.MarkovBraid
open scoped Manifold

private theorem castAdd_ne_natAdd {n m : ℕ} (i : Fin n) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem even_of_isUnit_det_sub_transpose {m : ℕ} {V : Matrix (Fin m) (Fin m) ℤ}
    (hI : IsUnit (V - Vᵀ).det) : Even m := by
  by_contra hodd
  have ho : Odd m := Nat.not_even_iff_odd.mp hodd
  have hskew : (V - Vᵀ)ᵀ = -(V - Vᵀ) := by rw [transpose_sub, transpose_transpose, neg_sub]
  have hdet : (V - Vᵀ).det = -(V - Vᵀ).det := by
    calc (V - Vᵀ).det = ((V - Vᵀ)ᵀ).det := (Matrix.det_transpose _).symm
      _ = (-(V - Vᵀ)).det := by rw [hskew]
      _ = (-1 : ℤ) ^ m * (V - Vᵀ).det := by rw [Matrix.det_neg, Fintype.card_fin]
      _ = -(V - Vᵀ).det := by rw [ho.neg_one_pow, neg_one_mul]
  have h0 : (V - Vᵀ).det = 0 := by omega
  exact hI.ne_zero h0

private theorem det_sub_transpose_eq_of_sEquivalent {X Y : IntegralSquareMatrix}
    (h : X.SEquivalent Y) : (X.2 - X.2ᵀ).det = (Y.2 - Y.2ᵀ).det := by
  rw [← coeff_zero_conwayPolynomial, ← coeff_zero_conwayPolynomial, h.conwayPolynomial_eq]

private theorem exists_sEquivalent_matrixMinSEquivSize (X : IntegralSquareMatrix) :
    ∃ W : Matrix (Fin (matrixMinSEquivSize X)) (Fin (matrixMinSEquivSize X)) ℤ,
      X.SEquivalent ⟨matrixMinSEquivSize X, W⟩ := by
  have hne : ({m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, X.SEquivalent ⟨m, W⟩}).Nonempty :=
    ⟨X.1, X.2, by rcases X with ⟨n, V⟩; exact IntegralSquareMatrix.SEquivalent.refl _⟩
  rw [matrixMinSEquivSize_def]
  exact Nat.sInf_mem hne

/-! ## Section 5: Stallings Order, Bennequin--Stallings Exact Genus, and Torus Knots -/

section StallingsAndBennequin

@[ext]
private structure StallingsLoop {n : ℕ} (w : BraidWord n) where
  toSeifertLoop : w.seifertLoops

private noncomputable def stallingsEquiv {n : ℕ} (w : BraidWord n) :
    StallingsLoop w ≃ w.seifertLoops :=
  ⟨StallingsLoop.toSeifertLoop, StallingsLoop.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def stallingsKey {n : ℕ} {w : BraidWord n} (a : StallingsLoop w) :
    ℕ ×ₗ ℕ :=
  let _ := ((w.mem_seifertLoops).mp a.toSeifertLoop.2).fst_lt_length
  let i := w[a.toSeifertLoop.1.1].1
  toLex ((i : ℕ), if ∀ x ∈ w, x.1 = i → x.2 = 1 then a.toSeifertLoop.1.1
    else w.length - a.toSeifertLoop.1.1)

private theorem stallingsKey_injective {n : ℕ} (w : BraidWord n) :
    Function.Injective (stallingsKey (w := w)) := by
  intro a b h
  obtain ⟨hl, hp⟩ := Prod.ext_iff.mp (congrArg ofLex h)
  have ha1 := ((w.mem_seifertLoops).mp a.toSeifertLoop.2).fst_lt_length
  have hb1 := ((w.mem_seifertLoops).mp b.toSeifertLoop.2).fst_lt_length
  dsimp [stallingsKey] at hl hp
  have hfin : w[a.toSeifertLoop.1.1].1 = w[b.toSeifertLoop.1.1].1 := Fin.ext hl
  rw [hfin] at hp
  have hfst : a.toSeifertLoop.1.1 = b.toSeifertLoop.1.1 := by
    split_ifs at hp
    · exact hp
    · omega
  exact StallingsLoop.ext <| Subtype.ext <|
    ((w.mem_seifertLoops).mp a.toSeifertLoop.2).eq_of_fst_eq
      ((w.mem_seifertLoops).mp b.toSeifertLoop.2) hfst

private noncomputable instance instLinearOrderStallingsLoop {n : ℕ} (w : BraidWord n) :
    LinearOrder (StallingsLoop w) where
  le a b := stallingsKey a ≤ stallingsKey b
  lt a b := stallingsKey a < stallingsKey b
  le_refl a := le_refl (stallingsKey a)
  le_trans a b c := @le_trans (ℕ ×ₗ ℕ) _ (stallingsKey a) (stallingsKey b) (stallingsKey c)
  lt_iff_le_not_ge a b := @lt_iff_le_not_ge (ℕ ×ₗ ℕ) _ (stallingsKey a) (stallingsKey b)
  le_antisymm a b h₁ h₂ :=
    stallingsKey_injective w (@le_antisymm (ℕ ×ₗ ℕ) _ (stallingsKey a) (stallingsKey b) h₁ h₂)
  le_total a b := le_total (stallingsKey a) (stallingsKey b)
  toDecidableLE a b := inferInstanceAs (Decidable (stallingsKey a ≤ stallingsKey b))
  toDecidableLT a b := inferInstanceAs (Decidable (stallingsKey a < stallingsKey b))
  toDecidableEq a b :=
    decidable_of_iff (a.toSeifertLoop = b.toSeifertLoop) StallingsLoop.ext_iff.symm

private theorem isHomogeneous_signAt_eq {n : ℕ} {w : BraidWord n} (hw : IsHomogeneous w)
    (a : w.seifertLoops) : w.signAt a.1.1 = w.signAt a.1.2 := by
  have ha := (w.mem_seifertLoops).mp a.2
  have ha1 := ha.fst_lt_length
  have ha2 := ha.snd_lt_length
  have hl := (w.isSeifertLoop_iff.mp ha).2.2.1
  rw [w.levelAt_of_lt ha2, w.levelAt_of_lt ha1, Option.some_inj] at hl
  rw [w.signAt_of_lt ha1, w.signAt_of_lt ha2,
    (isHomogeneous_iff.mp hw) _ (List.getElem_mem ha1) _ (List.getElem_mem ha2)
      (Fin.ext hl.symm)]

private theorem isHomogeneous_seifertMatrix_apply_self {n : ℕ} {w : BraidWord n}
    (hw : IsHomogeneous w) (a : w.seifertLoops) :
    w.seifertMatrix a a = -w.signAt a.1.1 := by
  rw [BraidWord.seifertMatrix_apply_self,
    ite_eq_left_iff.mpr fun h ↦ absurd (isHomogeneous_signAt_eq hw a) h]

private theorem isHomogeneous_seifertMatrix_eq_zero_of_lt {n : ℕ} {w : BraidWord n}
    (hw : IsHomogeneous w) {a b : StallingsLoop w} (hab : a < b) :
    w.seifertMatrix a.toSeifertLoop b.toSeifertLoop = 0 := by
  have hne : a.toSeifertLoop ≠ b.toSeifertLoop := fun h ↦ hab.ne (StallingsLoop.ext h)
  have ha := (w.mem_seifertLoops).mp a.toSeifertLoop.2
  have hb := (w.mem_seifertLoops).mp b.toSeifertLoop.2
  have ha1 := ha.fst_lt_length
  have hb1 := hb.fst_lt_length
  have ha12 := ha.fst_lt_snd
  have hb12 := hb.fst_lt_snd
  have hlt_key : stallingsKey a < stallingsKey b := hab
  rw [Prod.Lex.lt_iff] at hlt_key
  dsimp [stallingsKey] at hlt_key
  rw [w.seifertMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  rcases hlt_key with hlt | ⟨hl, hord⟩
  · rw [w.levelAt_of_lt ha1, w.levelAt_of_lt hb1]
    simp only [Option.map_some, Option.some_inj]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  · have hfin : w[a.toSeifertLoop.1.1].1 = w[b.toSeifertLoop.1.1].1 := Fin.ext hl
    have hlev : w.levelAt a.toSeifertLoop.1.1 = w.levelAt b.toSeifertLoop.1.1 := by
      rw [w.levelAt_of_lt ha1, w.levelAt_of_lt hb1, hfin]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlev h]
    have hcond : (∀ x ∈ w, x.1 = w[a.toSeifertLoop.1.1].1 → x.2 = 1) ↔
        w[a.toSeifertLoop.1.1].2 = 1 :=
      ⟨fun h ↦ h _ (List.getElem_mem ha1) rfl,
        fun h x hx hxl ↦ ((isHomogeneous_iff.mp hw) x hx _ (List.getElem_mem ha1) hxl).trans h⟩
    rw [hfin] at hord
    by_cases hs : w[b.toSeifertLoop.1.1].2 = 1
    · have hs_a : w[a.toSeifertLoop.1.1].2 = 1 :=
        ((isHomogeneous_iff.mp hw) _ (List.getElem_mem ha1) _ (List.getElem_mem hb1) hfin).trans hs
      have hcond_a : ∀ x ∈ w, x.1 = w[b.toSeifertLoop.1.1].1 → x.2 = 1 :=
        hfin ▸ hcond.mpr hs_a
      have hord' : a.toSeifertLoop.1.1 < b.toSeifertLoop.1.1 := by
        by_cases h1 : ∀ x ∈ w, x.1 = w[b.toSeifertLoop.1.1].1 → x.2 = 1
        · split_ifs at hord
          exact hord
        · exact absurd hcond_a h1
      have hsign2 : w.signAt a.toSeifertLoop.1.2 = 1 := by
        rw [← isHomogeneous_signAt_eq hw a.toSeifertLoop, w.signAt_of_lt ha1, hs_a, Units.val_one]
      have hne21 : b.toSeifertLoop.1.2 ≠ a.toSeifertLoop.1.1 := by omega
      rw [hsign2]
      split_ifs <;> first | rfl | contradiction
    · have hs_a : w[a.toSeifertLoop.1.1].2 ≠ 1 := fun h ↦
        hs (((isHomogeneous_iff.mp hw) _ (List.getElem_mem hb1) _
          (List.getElem_mem ha1) hfin.symm).trans h)
      have hcond_a : ¬ ∀ x ∈ w, x.1 = w[b.toSeifertLoop.1.1].1 → x.2 = 1 :=
        fun h ↦ hs_a (hcond.mp (hfin ▸ h))
      have hord' : w.length - a.toSeifertLoop.1.1 < w.length - b.toSeifertLoop.1.1 := by
        by_cases h1 : ∀ x ∈ w, x.1 = w[b.toSeifertLoop.1.1].1 → x.2 = 1
        · exact absurd h1 hcond_a
        · split_ifs at hord
          exact hord
      have hs_neg : w[a.toSeifertLoop.1.1].2 = -1 := (Int.units_eq_one_or _).resolve_left hs_a
      have hsign1 : w.signAt a.toSeifertLoop.1.1 = -1 := by
        rw [w.signAt_of_lt ha1, hs_neg, Units.val_neg, Units.val_one]
      have hne12 : a.toSeifertLoop.1.2 ≠ b.toSeifertLoop.1.1 := by omega
      rw [hsign1]
      split_ifs <;> first | rfl | contradiction

/-- **Stallings unimodularity**: the canonical Seifert matrix `w.seifertMatrix` of any
homogeneous braid word `w` has unit determinant over `ℤ`. -/
theorem IsHomogeneous.isUnit_det_seifertMatrix {n : ℕ} {w : BraidWord n}
    (hw : IsHomogeneous w) : IsUnit w.seifertMatrix.det := by
  classical
  let _ : Fintype (StallingsLoop w) := Fintype.ofEquiv w.seifertLoops (stallingsEquiv w).symm
  have hlow :
      (w.seifertMatrix.submatrix (stallingsEquiv w) (stallingsEquiv w)).IsLowerTriangular :=
    fun _ _ hab ↦ isHomogeneous_seifertMatrix_eq_zero_of_lt hw hab
  rw [← Matrix.det_submatrix_equiv_self (stallingsEquiv w) w.seifertMatrix,
    Matrix.det_of_isLowerTriangular _ hlow]
  refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun a _ ↦ ?_
  change IsUnit (w.seifertMatrix a.toSeifertLoop a.toSeifertLoop)
  rw [isHomogeneous_seifertMatrix_apply_self hw]
  rcases w.signAt_eq_one_or_eq_neg_one
      ((w.mem_seifertLoops).mp a.toSeifertLoop.2).fst_lt_length with h | h
  · rw [h]; exact isUnit_one.neg
  · rw [h, neg_neg]; exact isUnit_one

/-- Twice the braided Seifert genus of a homogeneous closed-braid knot `⟨n, w.toBraid⟩` equals
`w.length - n`. -/
theorem IsHomogeneous.two_mul_braidSeifertGenus_eq_sub {n : ℕ} {w : BraidWord (n + 1)}
    (hw : IsHomogeneous w) (hk : IsKnot ⟨n, w.toBraid⟩) :
    2 * braidSeifertGenus ⟨n, w.toBraid⟩ = w.length - n := by
  have hu := UsesAllLevels.of_isKnot hk
  have heven := even_of_isUnit_det_sub_transpose
    (isUnit_det_seifertIntersection_integralSeifertMatrix_of_isKnot hk)
  rw [fst_integralSeifertMatrix, hu.card_seifertLoops] at heven
  obtain ⟨g, hg⟩ := heven
  have hle : braidSeifertGenus ⟨n, w.toBraid⟩ ≤ g :=
    braidSeifertGenus_le_of_markovEquiv (MarkovEquiv.refl _) hu
      (by rw [hu.card_seifertLoops]; omega)
  obtain ⟨m, w', hM, hu', hcard'⟩ :=
    hk.exists_markovEquiv_card_seifertLoops_eq_two_mul_braidSeifertGenus
  have hcon : w.seifertMatrix.conwayPolynomial = w'.seifertMatrix.conwayPolynomial := by
    have h1 := hM.conwayPolynomial_eq
    rw [MarkovBraid.conwayPolynomial_mk, MarkovBraid.conwayPolynomial_mk,
      BraidWord.conwayPolynomial_of_forall _
        (fun i ↦ mem_usedLevels.mp ((usesAllLevels_def w ▸ hu) ▸ Finset.mem_univ i)),
      BraidWord.conwayPolynomial_of_forall _
        (fun i ↦ mem_usedLevels.mp ((usesAllLevels_def w' ▸ hu') ▸ Finset.mem_univ i))] at h1
    exact h1
  have hdeg : w.seifertMatrix.conwayPolynomial.natDegree = w.seifertLoops.card := by
    rw [natDegree_conwayPolynomial_of_det_ne_zero
        (IsHomogeneous.isUnit_det_seifertMatrix hw).ne_zero,
      Fintype.card_coe]
  have hdeg' : w'.seifertMatrix.conwayPolynomial.natDegree ≤ w'.seifertLoops.card := by
    simpa only [Fintype.card_coe] using natDegree_conwayPolynomial_le w'.seifertMatrix
  rw [← hcon, hdeg, hu.card_seifertLoops] at hdeg'
  omega

/-- For every homogeneous closed-braid knot `⟨n, w.toBraid⟩`, the braided Seifert genus equals
the algebraic genus. -/
theorem IsHomogeneous.braidSeifertGenus_eq_algebraicGenus {n : ℕ} {w : BraidWord (n + 1)}
    (hw : IsHomogeneous w) (hk : IsKnot ⟨n, w.toBraid⟩) :
    braidSeifertGenus ⟨n, w.toBraid⟩ = algebraicGenus ⟨n, w.toBraid⟩ := by
  have hu := UsesAllLevels.of_isKnot hk
  have h2 := hk.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial
  have hcon : (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial =
      w.seifertMatrix.conwayPolynomial := by
    rw [MarkovBraid.conwayPolynomial_mk, BraidWord.conwayPolynomial_of_forall]
    exact fun i ↦ mem_usedLevels.mp ((usesAllLevels_def w ▸ hu) ▸ Finset.mem_univ i)
  have h2g := IsHomogeneous.two_mul_braidSeifertGenus_eq_sub hw hk
  rw [hcon,
    natDegree_conwayPolynomial_of_det_ne_zero (IsHomogeneous.isUnit_det_seifertMatrix hw).ne_zero,
    Fintype.card_coe, hu.card_seifertLoops] at h2
  omega

/-- Exact Schubert--Seifert additivity for homogeneous closed-braid knot presentations. -/
theorem braidSeifertGenus_connectedSum_of_isHomogeneous {n m : ℕ}
    {w₁ : BraidWord (n + 1)} {w₂ : BraidWord (m + 1)}
    (hw₁ : IsHomogeneous w₁) (hw₂ : IsHomogeneous w₂)
    (hk₁ : IsKnot ⟨n, w₁.toBraid⟩) (hk₂ : IsKnot ⟨m, w₂.toBraid⟩) :
    braidSeifertGenus (connectedSum ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩) =
      braidSeifertGenus ⟨n, w₁.toBraid⟩ + braidSeifertGenus ⟨m, w₂.toBraid⟩ := by
  have hw : IsHomogeneous (w₁.connectedSum w₂) := by
    rw [isHomogeneous_iff]
    intro x hx y hy hxy
    simp only [BraidWord.connectedSum_def, List.mem_append, List.mem_map] at hx hy
    rcases hx with ⟨x₀, hx₀, rfl⟩ | ⟨x₀, hx₀, rfl⟩ <;>
      rcases hy with ⟨y₀, hy₀, rfl⟩ | ⟨y₀, hy₀, rfl⟩
    · exact (isHomogeneous_iff.mp hw₁) x₀ hx₀ y₀ hy₀ (Fin.castAdd_injective n m hxy)
    · exact False.elim (castAdd_ne_natAdd x₀.1 y₀.1 hxy)
    · exact False.elim ((castAdd_ne_natAdd y₀.1 x₀.1).symm hxy)
    · exact (isHomogeneous_iff.mp hw₂) x₀ hx₀ y₀ hy₀ (Fin.natAdd_injective m n hxy)
  have hknot : IsKnot ⟨n + m, (w₁.connectedSum w₂).toBraid⟩ := by
    rw [BraidWord.toBraid_connectedSum, ← connectedSum_mk]
    exact (isKnot_connectedSum_iff _ _).mpr ⟨hk₁, hk₂⟩
  have hsum : braidSeifertGenus (connectedSum ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩) =
      algebraicGenus (connectedSum ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩) := by
    rw [connectedSum_mk, ← BraidWord.toBraid_connectedSum]
    exact IsHomogeneous.braidSeifertGenus_eq_algebraicGenus hw hknot
  rw [hsum, algebraicGenus_connectedSum hk₁ hk₂,
    IsHomogeneous.braidSeifertGenus_eq_algebraicGenus hw₁ hk₁,
    IsHomogeneous.braidSeifertGenus_eq_algebraicGenus hw₂ hk₂]

/-- **Schubert--Seifert connected-sum additivity**: for all closed braid knots `β₁, β₂`,
connected sum is additive on `algebraicGenus`, `cassonInvariant`, and `tristramLevineSignature`,
multiplicative on `conwayPolynomial`, bounded below by `algebraicGenus β₁ + algebraicGenus β₂` on
`braidSeifertGenus`, bounded above on any word representatives by the combined Seifert-loop count,
and strictly additive on `braidSeifertGenus` whenever the summand words are homogeneous. -/
theorem schubertGenus_connectedSum_additivity
    (β₁ β₂ : MarkovBraid) (h₁ : IsKnot β₁) (h₂ : IsKnot β₂) :
    algebraicGenus (connectedSum β₁ β₂) = algebraicGenus β₁ + algebraicGenus β₂ ∧
      cassonInvariant (connectedSum β₁ β₂) = cassonInvariant β₁ + cassonInvariant β₂ ∧
      (∀ ω : ℂ, (connectedSum β₁ β₂).tristramLevineSignature ω =
        β₁.tristramLevineSignature ω + β₂.tristramLevineSignature ω) ∧
      (connectedSum β₁ β₂).conwayPolynomial = β₁.conwayPolynomial * β₂.conwayPolynomial ∧
      algebraicGenus β₁ + algebraicGenus β₂ ≤ braidSeifertGenus (connectedSum β₁ β₂) ∧
      (∀ {w₁ : BraidWord (β₁.predStrands + 1)} {w₂ : BraidWord (β₂.predStrands + 1)},
        w₁.toBraid = β₁.braid → w₂.toBraid = β₂.braid →
        2 * braidSeifertGenus (connectedSum β₁ β₂) ≤
            w₁.seifertLoops.card + w₂.seifertLoops.card ∧
          (IsHomogeneous w₁ → IsHomogeneous w₂ →
            braidSeifertGenus (connectedSum β₁ β₂) =
              braidSeifertGenus β₁ + braidSeifertGenus β₂)) := by
  have h₁₂ : IsKnot (connectedSum β₁ β₂) := (isKnot_connectedSum_iff β₁ β₂).mpr ⟨h₁, h₂⟩
  refine ⟨algebraicGenus_connectedSum h₁ h₂, cassonInvariant_connectedSum h₁ h₂,
    fun ω ↦ tristramLevineSignature_connectedSum β₁ β₂ ω, conwayPolynomial_connectedSum β₁ β₂,
    ?_, ?_⟩
  · rw [← algebraicGenus_connectedSum h₁ h₂]
    exact h₁₂.algebraicGenus_le_braidSeifertGenus
  · intro w₁ w₂ hw₁ hw₂
    have hEq₁ : (⟨β₁.predStrands, w₁.toBraid⟩ : MarkovBraid) = β₁ := by
      cases β₁; dsimp only at hw₁; rw [hw₁]
    have hEq₂ : (⟨β₂.predStrands, w₂.toBraid⟩ : MarkovBraid) = β₂ := by
      cases β₂; dsimp only at hw₂; rw [hw₂]
    have hk₁ : IsKnot ⟨β₁.predStrands, w₁.toBraid⟩ := by rwa [hEq₁]
    have hk₂ : IsKnot ⟨β₂.predStrands, w₂.toBraid⟩ := by rwa [hEq₂]
    refine ⟨?_, fun hm₁ hm₂ ↦ ?_⟩
    · simpa [hEq₁, hEq₂] using two_mul_braidSeifertGenus_connectedSum_le w₁ w₂ hk₁ hk₂
    · simpa [hEq₁, hEq₂] using braidSeifertGenus_connectedSum_of_isHomogeneous hm₁ hm₂ hk₁ hk₂

/-- For every closed braid knot `β` and every `ω : ℂ`, `|β.tristramLevineSignature ω|` is bounded
above by `2 * algebraicGenus β`. -/
theorem abs_tristramLevineSignature_le_two_mul_algebraicGenus
    {β : MarkovBraid} (hβ : IsKnot β) (ω : ℂ) :
    |β.tristramLevineSignature ω| ≤ 2 * (algebraicGenus β : ℤ) := by
  rcases β with ⟨n, b⟩
  obtain ⟨w, rfl, hu⟩ := exists_toBraid_eq_and_usesAllLevels b
  have hI := isUnit_det_seifertIntersection_integralSeifertMatrix_of_isKnot hβ
  obtain ⟨W, hXW⟩ := exists_sEquivalent_matrixMinSEquivSize (integralSeifertMatrix w)
  have hmin : matrixMinSEquivSize (integralSeifertMatrix w) =
      2 * algebraicGenus ⟨n, w.toBraid⟩ := by
    rw [algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels rfl hu, matrixAlgebraicGenus_def]
    obtain ⟨k, hk⟩ := even_of_isUnit_det_sub_transpose
      ((det_sub_transpose_eq_of_sEquivalent hXW) ▸ hI)
    dsimp only at hk
    rw [hk]
    omega
  have hXsig : tristramLevineSignature ((integralSeifertMatrix w).2.map ((↑) : ℤ → ℝ)) ω =
      (⟨n, w.toBraid⟩ : MarkovBraid).tristramLevineSignature ω := by
    rw [MarkovBraid.tristramLevineSignature_mk, integralSeifertMatrix_def]
    dsimp only
    rw [← Matrix.submatrix_map]
    exact KnotTheory.tristramLevineSignature_submatrix_equiv_self
      (seifertLoopsFinEquiv w).symm (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω
  rw [← hXsig, hXW.tristramLevineSignature_eq ω]
  exact KnotTheory.abs_tristramLevineSignature_le_two_mul_of_card_eq_two_mul
    (W.map ((↑) : ℤ → ℝ)) (g := algebraicGenus ⟨n, w.toBraid⟩) (by simpa using hmin) ω

/-- For every closed braid knot `β` and every `ω : ℂ`, `|β.tristramLevineSignature ω|` is bounded
above by `2 * braidSeifertGenus β`. -/
theorem abs_tristramLevineSignature_le_two_mul_braidSeifertGenus
    {β : MarkovBraid} (hβ : IsKnot β) (ω : ℂ) :
    |β.tristramLevineSignature ω| ≤ 2 * (braidSeifertGenus β : ℤ) := by
  have h1 := abs_tristramLevineSignature_le_two_mul_algebraicGenus hβ ω
  have h2 := hβ.algebraicGenus_le_braidSeifertGenus
  omega

/-- **Bennequin--Stallings Euler bound for arbitrary closed braid knots**: for every braid word
`w : BraidWord (n + 1)` closing to a knot `β = ⟨n, w.toBraid⟩`, signature magnitude, Conway degree,
algebraic genus, braided Seifert genus, Seifert loops, and Euler excess satisfy the full chain,
together with the elementary braid-surface self-linking bound `selfLinking w + 1 ≤ w.length - n`. -/
theorem braidClosure_euler_signature_lowerBound {n : ℕ} {w : BraidWord (n + 1)}
    (hk : IsKnot ⟨n, w.toBraid⟩) :
    let β : MarkovBraid := ⟨n, w.toBraid⟩
    (∀ ω : ℂ, |β.tristramLevineSignature ω| ≤ 2 * (algebraicGenus β : ℤ)) ∧
      β.conwayPolynomial.natDegree = 2 * algebraicGenus β ∧
      2 * algebraicGenus β ≤ 2 * braidSeifertGenus β ∧
      2 * braidSeifertGenus β ≤ w.seifertLoops.card ∧
      w.seifertLoops.card = w.length - n ∧
      selfLinking w + 1 ≤ ((w.length - n : ℕ) : ℤ) := by
  intro β
  have hu := UsesAllLevels.of_isKnot hk
  have hlen : n ≤ w.length := hu.le_length
  have hcard : w.seifertLoops.card = w.length - n := hu.card_seifertLoops
  have heven := even_of_isUnit_det_sub_transpose
    (isUnit_det_seifertIntersection_integralSeifertMatrix_of_isKnot hk)
  rw [fst_integralSeifertMatrix] at heven
  obtain ⟨g, hg⟩ := heven
  have hbr : braidSeifertGenus β ≤ g :=
    braidSeifertGenus_le_of_markovEquiv (MarkovEquiv.refl _) hu (by omega)
  have hself : selfLinking w + 1 ≤ ((w.length - n : ℕ) : ℤ) := by
    have hle := selfLinking_le_length_sub w
    omega
  exact ⟨fun ω ↦ abs_tristramLevineSignature_le_two_mul_algebraicGenus hk ω,
    hk.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial.symm,
    Nat.mul_le_mul_left 2 hk.algebraicGenus_le_braidSeifertGenus,
    by omega, hcard, hself⟩

/-- **Bennequin--Stallings exact genus and Bennequin equality for positive braid knots**: for every
positive braid word `w : BraidWord (n + 1)` closing to a knot `β = ⟨n, w.toBraid⟩`,
1. `2 * braidSeifertGenus β = w.length - n`;
2. `selfLinking w = 2 * (braidSeifertGenus β : ℤ) - 1`;
3. `braidSeifertGenus β = algebraicGenus β`;
4. `2 * braidSeifertGenus β = w.seifertLoops.card`;
5. `β.conwayPolynomial.natDegree = 2 * braidSeifertGenus β`;
6. `∀ ω : ℂ, |β.tristramLevineSignature ω| ≤ 2 * (braidSeifertGenus β : ℤ)`. -/
theorem positiveBraidClosure_exactSeifertGenus {n : ℕ} {w : BraidWord (n + 1)}
    (hw : IsPositive w) (hk : IsKnot ⟨n, w.toBraid⟩) :
    let β : MarkovBraid := ⟨n, w.toBraid⟩
    2 * braidSeifertGenus β = w.length - n ∧
      selfLinking w = 2 * (braidSeifertGenus β : ℤ) - 1 ∧
      braidSeifertGenus β = algebraicGenus β ∧
      2 * braidSeifertGenus β = w.seifertLoops.card ∧
      β.conwayPolynomial.natDegree = 2 * braidSeifertGenus β ∧
      ∀ ω : ℂ, |β.tristramLevineSignature ω| ≤ 2 * (braidSeifertGenus β : ℤ) := by
  intro β
  have hu := UsesAllLevels.of_isKnot hk
  have h2g : 2 * braidSeifertGenus β = w.length - n :=
    IsHomogeneous.two_mul_braidSeifertGenus_eq_sub (isHomogeneous_of_isPositive hw) hk
  have hcard : 2 * braidSeifertGenus β = w.seifertLoops.card := by
    rw [h2g, hu.card_seifertLoops]
  have halg : braidSeifertGenus β = algebraicGenus β :=
    IsHomogeneous.braidSeifertGenus_eq_algebraicGenus (isHomogeneous_of_isPositive hw) hk
  have hlen := hu.le_length
  refine ⟨h2g, ?_, halg, hcard, ?_,
    fun ω ↦ abs_tristramLevineSignature_le_two_mul_braidSeifertGenus hk ω⟩
  · rw [selfLinking_eq_of_isPositive hw]
    have h2g' : (2 * (braidSeifertGenus β : ℤ)) = (w.length : ℤ) - n := by omega
    rw [h2g']
    push_cast
    ring
  · rw [hk.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial.symm, halg]

/-- Exact braided Seifert genus, self-linking number, algebraic genus, and Seifert loop count
for negative closed-braid knots. -/
theorem negativeBraidClosure_exactSeifertGenus {n : ℕ} {w : BraidWord (n + 1)}
    (hw : IsNegative w) (hk : IsKnot ⟨n, w.toBraid⟩) :
    let β : MarkovBraid := ⟨n, w.toBraid⟩
    2 * braidSeifertGenus β = w.length - n ∧
      selfLinking w = -(w.length : ℤ) - (n + 1) ∧
      braidSeifertGenus β = algebraicGenus β ∧
      2 * braidSeifertGenus β = w.seifertLoops.card := by
  intro β
  have hu := UsesAllLevels.of_isKnot hk
  have h2g := IsHomogeneous.two_mul_braidSeifertGenus_eq_sub hw.isHomogeneous hk
  refine ⟨h2g, ?_, IsHomogeneous.braidSeifertGenus_eq_algebraicGenus hw.isHomogeneous hk,
    by rw [h2g, hu.card_seifertLoops]⟩
  rw [hw.selfLinking_eq]
  push_cast
  ring

/-! ### Canonical `(p, q)` Torus Braids and the Milnor--Bennequin Genus Formula -/

/-- Canonical positive `(p, q)` torus braid word on `p` strands: `q` repetitions of the single
cyclic sweep `σ₀ σ₁ ⋯ σ_{p-2}`. -/
def torusBraidWord (p q : ℕ) : BraidWord p :=
  (List.replicate q ((List.finRange (p - 1)).map fun i ↦ (i, (1 : ℤˣ)))).flatten

/-- Definitional unfolding of `torusBraidWord`. -/
theorem torusBraidWord_def (p q : ℕ) :
    torusBraidWord p q =
      (List.replicate q ((List.finRange (p - 1)).map fun i ↦ (i, (1 : ℤˣ)))).flatten := (rfl)

/-- The length of `torusBraidWord p q` is `q * (p - 1)`. -/
@[simp]
theorem length_torusBraidWord (p q : ℕ) : (torusBraidWord p q).length = q * (p - 1) := by
  simp [torusBraidWord_def, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, List.length_map, List.length_finRange]

/-- Every canonical torus braid word `torusBraidWord p q` is positive. -/
theorem isPositive_torusBraidWord (p q : ℕ) : IsPositive (torusBraidWord p q) := by
  rw [BraidWord.isPositive_iff]
  intro x hx
  rw [torusBraidWord_def, List.mem_flatten] at hx
  rcases hx with ⟨l, hl, hxl⟩
  rw [List.mem_replicate] at hl
  rcases hl with ⟨_, rfl⟩
  rw [List.mem_map] at hxl
  rcases hxl with ⟨i, _, rfl⟩
  rfl

/-- Canonical one-period `p`-strand torus braid `σ₀ σ₁ ⋯ σ_{p-2}`. -/
def torusBraid (p : ℕ) : BraidGroup p :=
  BraidWord.toBraid ((List.finRange (p - 1)).map fun i ↦ (i, (1 : ℤˣ)))

/-- Definitional unfolding of `torusBraid`. -/
theorem torusBraid_def (p : ℕ) :
    torusBraid p = BraidWord.toBraid ((List.finRange (p - 1)).map fun i ↦ (i, (1 : ℤˣ))) := by
  rfl

/-- Evaluating `torusBraidWord p q` in `BraidGroup p` yields `torusBraid p ^ q`. -/
theorem toBraid_torusBraidWord (p q : ℕ) :
    (torusBraidWord p q).toBraid = torusBraid p ^ q := by
  rw [torusBraidWord_def]
  induction q with
  | zero => simp [BraidWord.toBraid_nil]
  | succ q ih =>
      rw [List.replicate_succ, List.flatten_cons, BraidWord.toBraid_append, ih, pow_succ']
      rfl

private theorem permHom_finRange_castLE_apply {m k : ℕ} (hk : k ≤ m) :
    ∀ j : Fin (m + 1),
      (BraidGroup.permHom (m + 1)
          (BraidWord.toBraid (n := m + 1)
            ((List.finRange k).map fun i : Fin k ↦ ((Fin.castLE hk i : Fin m), (1 : ℤˣ)))) j :
          ℕ) =
        if (j : ℕ) < k then (j : ℕ) + 1
        else if (j : ℕ) = k then 0
        else (j : ℕ) := by
  induction k with
  | zero =>
      intro j
      rw [List.finRange_zero, List.map_nil, BraidWord.toBraid_nil, map_one, Equiv.Perm.one_apply]
      simp
  | succ k ih =>
      intro j
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have hsplit :
          BraidWord.toBraid (n := m + 1)
              ((List.finRange (k + 1)).map fun i : Fin (k + 1) ↦
                ((Fin.castLE hk i : Fin m), (1 : ℤˣ))) =
            BraidWord.toBraid (n := m + 1)
                ((List.finRange k).map fun i : Fin k ↦
                  ((Fin.castLE hk_le i : Fin m), (1 : ℤˣ))) *
              BraidGroup.sigma (n := m + 1) ⟨k, hk⟩ := by
        rw [List.finRange_succ_last, List.map_append, BraidWord.toBraid_append]
        congr 1
        · congr 1
          simp only [List.map_map]
          rfl
        · rw [List.map_cons, List.map_nil, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one,
            Units.val_one, zpow_one]
          rfl
      rw [hsplit, map_mul, Equiv.Perm.mul_apply, BraidGroup.permHom_sigma,
        BraidGroup.transposition_eq_swap]
      by_cases hjk : (j : ℕ) = k
      · have hj_eq : j = BraidGroup.strand (n := m + 1) ⟨k, hk⟩ := by
          ext; simp [hjk, BraidGroup.val_strand]
        rw [hj_eq, Equiv.swap_apply_left, ih hk_le]
        simp [BraidGroup.val_strandSucc]
      · by_cases hjk1 : (j : ℕ) = k + 1
        · have hj_eq : j = BraidGroup.strandSucc (n := m + 1) ⟨k, hk⟩ := by
            ext; simp [hjk1, BraidGroup.val_strandSucc]
          rw [hj_eq, Equiv.swap_apply_right, ih hk_le]
          simp [BraidGroup.val_strand]
        · have hne1 : j ≠ BraidGroup.strand (n := m + 1) ⟨k, hk⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; simp [BraidGroup.val_strand] at hv; omega
          have hne2 : j ≠ BraidGroup.strandSucc (n := m + 1) ⟨k, hk⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; simp [BraidGroup.val_strandSucc] at hv; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ih hk_le]
          split_ifs <;> omega

/-- The strand permutation of `torusBraid p` is the cyclic shift `finRotate p`. -/
@[simp]
theorem permHom_torusBraid (p : ℕ) :
    BraidGroup.permHom p (torusBraid p) = finRotate p := by
  cases p with
  | zero =>
      ext x
      exact x.elim0
  | succ m =>
      ext j
      have h := permHom_finRange_castLE_apply (m := m) (k := m) le_rfl j
      have hcast :
          ((List.finRange m).map fun i : Fin m ↦
              ((Fin.castLE (le_rfl : m ≤ m) i : Fin m), (1 : ℤˣ))) =
            ((List.finRange ((m + 1) - 1)).map fun i ↦ (i, (1 : ℤˣ))) := by
        rfl
      rw [hcast] at h
      dsimp only [torusBraid]
      rw [h, Fin.coe_finRotate_eq_ite]
      have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
      split_ifs <;> omega

/-- For `1 ≤ p`, the `q`-th power of `finRotate p` has a single cycle iff `Nat.Coprime p q`. -/
theorem orbitCount_finRotate_pow_eq_one_iff {p q : ℕ} (hp : 1 ≤ p) :
    orbitCount (finRotate p ^ q) = 1 ↔ Nat.Coprime p q := by
  have hp0 : p ≠ 0 := Nat.ne_of_gt hp
  let _ : NeZero p := ⟨hp0⟩
  constructor
  · intro horb
    by_cases hp1 : p = 1
    · subst hp1; exact Nat.coprime_one_left q
    · have hp2 : 2 ≤ p := by omega
      have hle : orbitCount (finRotate p ^ q) ≤ 1 := le_of_eq horb
      rw [TauCeti.orbitCount_le_one_iff] at hle
      obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (hle 0 ⟨1, hp2⟩)
      rw [← pow_mul] at hk
      have hval := congrArg Fin.val hk
      rw [Fin.coe_finRotate_pow] at hval
      have hval' : (q * k) % p = 1 := by simpa using hval
      let d := Nat.gcd p q
      have hdp : d ∣ p := Nat.gcd_dvd_left p q
      have hdq : d ∣ q := Nat.gcd_dvd_right p q
      have hdqk : d ∣ q * k := dvd_mul_of_dvd_left hdq k
      have hd1 : d ∣ 1 := by
        have hmod : q * k = p * (q * k / p) + (q * k) % p := (Nat.div_add_mod (q * k) p).symm
        rw [hval'] at hmod
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hdp _)).mp (hmod ▸ hdqk)
      exact Nat.dvd_one.mp hd1
  · intro hcop
    rw [Equiv.Perm.orbitCount_eq_card_parts_partition,
      TauCeti.parts_partition_finRotate_pow hp0 hcop.symm, Multiset.card_singleton]

/-- Canonical positive `(p, q)` torus braid packaged as a `MarkovBraid` (for `1 ≤ p`). -/
def torusMarkovBraid (p q : ℕ) (hp : 1 ≤ p) : MarkovBraid :=
  ⟨p - 1, cast (congrArg BraidGroup (Nat.sub_add_cancel hp).symm) (torusBraidWord p q).toBraid⟩

/-- Definitional unfolding of `torusMarkovBraid`. -/
theorem torusMarkovBraid_def (p q : ℕ) (hp : 1 ≤ p) :
    torusMarkovBraid p q hp =
      ⟨p - 1,
        cast (congrArg BraidGroup (Nat.sub_add_cancel hp).symm) (torusBraidWord p q).toBraid⟩ :=
  (rfl)

/-- Successor-strand normal form of `torusMarkovBraid (m + 1) q`. -/
@[simp]
theorem torusMarkovBraid_succ (m q : ℕ) :
    torusMarkovBraid (m + 1) q (Nat.succ_pos m) = ⟨m, (torusBraidWord (m + 1) q).toBraid⟩ := by
  rw [torusMarkovBraid_def]
  change (⟨m, cast (congrArg BraidGroup (Nat.sub_add_cancel (Nat.succ_pos m)).symm)
    (torusBraidWord (m + 1) q).toBraid⟩ : MarkovBraid) = ⟨m, (torusBraidWord (m + 1) q).toBraid⟩
  rw [cast_eq]

/-- The `(p, q)` torus braid closure is a knot if and only if `Nat.Coprime p q`. -/
theorem isKnot_torusMarkovBraid_iff {p q : ℕ} (hp : 1 ≤ p) :
    IsKnot (torusMarkovBraid p q hp) ↔ Nat.Coprime p q := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hp)
  | succ m =>
      rw [torusMarkovBraid_succ, isKnot_iff]
      change orbitCount (BraidGroup.permHom (m + 1) (torusBraidWord (m + 1) q).toBraid) = 1 ↔ _
      rw [toBraid_torusBraidWord, map_pow, permHom_torusBraid]
      exact orbitCount_finRotate_pow_eq_one_iff hp

/-- Twice the braided Seifert genus of a positive `(p, q)` torus knot equals `(p - 1) * (q - 1)`. -/
theorem two_mul_braidSeifertGenus_torusMarkovBraid {p q : ℕ} (hp : 1 ≤ p)
    (hcop : Nat.Coprime p q) :
    2 * braidSeifertGenus (torusMarkovBraid p q hp) = (p - 1) * (q - 1) := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hp)
  | succ m =>
      have hk : IsKnot (torusMarkovBraid (m + 1) q hp) :=
        (isKnot_torusMarkovBraid_iff hp).mpr hcop
      have hpos : IsPositive (torusBraidWord (m + 1) q) := isPositive_torusBraidWord (m + 1) q
      rw [torusMarkovBraid_succ] at hk ⊢
      have h2 :=
        IsHomogeneous.two_mul_braidSeifertGenus_eq_sub (isHomogeneous_of_isPositive hpos) hk
      rw [length_torusBraidWord, Nat.add_sub_cancel] at h2
      rw [h2, Nat.add_sub_cancel, mul_comm q m]
      cases q with
      | zero => simp
      | succ q => simp [Nat.mul_succ]

/-- **Milnor--Bennequin genus formula for positive `(p, q)` torus knots**. -/
theorem braidSeifertGenus_torusMarkovBraid {p q : ℕ} (hp : 1 ≤ p) (hcop : Nat.Coprime p q) :
    braidSeifertGenus (torusMarkovBraid p q hp) = (p - 1) * (q - 1) / 2 := by
  have h2 := two_mul_braidSeifertGenus_torusMarkovBraid hp hcop
  omega

end StallingsAndBennequin

/-! ## Section 6: Unknot Genus-Zero Characterization and Unconditional Witnesses -/

section UnknotAndWitnesses

private theorem exists_markovEquiv_of_countP_last_eq_one {m : ℕ} {w : BraidWord (m + 2)}
    (hc : w.countP (fun x ↦ decide (x.1 = Fin.last m)) = 1) :
    ∃ w' : BraidWord (m + 1),
      w'.length + 1 = w.length ∧ MarkovEquiv ⟨m + 1, w.toBraid⟩ ⟨m, w'.toBraid⟩ := by
  have hex : ∃ x ∈ w, x.1 = Fin.last m := by
    by_contra hnot
    have h0 : w.countP (fun x ↦ decide (x.1 = Fin.last m)) = 0 :=
      List.countP_eq_zero.mpr fun x hx ↦ by
        simp only [decide_eq_true_eq]
        exact fun h ↦ hnot ⟨x, hx, h⟩
    omega
  obtain ⟨⟨i, ε⟩, hmem, rfl⟩ := hex
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hmem
  have hcnt : u.countP (fun x ↦ decide (x.1 = Fin.last m)) +
      (v.countP (fun x ↦ decide (x.1 = Fin.last m)) + 1) = 1 := by
    simpa [List.countP_append, List.countP_cons] using hc
  have hu_none : ∀ x ∈ u, x.1 ≠ Fin.last m := fun x hx hEq ↦ by
    have := List.countP_eq_zero.mp
      (by omega : u.countP (fun y ↦ decide (y.1 = Fin.last m)) = 0) x hx
    simp [hEq] at this
  have hv_none : ∀ x ∈ v, x.1 ≠ Fin.last m := fun x hx hEq ↦ by
    have := List.countP_eq_zero.mp
      (by omega : v.countP (fun y ↦ decide (y.1 = Fin.last m)) = 0) x hx
    simp [hEq] at this
  have extract_incl : ∀ z : BraidWord (m + 2), (∀ x ∈ z, x.1 ≠ Fin.last m) →
      ∃ z₀ : BraidWord (m + 1), z = z₀.strandIncl ∧ z₀.length = z.length := by
    intro z hz
    induction z with
    | nil => exact ⟨[], by rw [BraidWord.strandIncl_def, List.map_nil], rfl⟩
    | cons a t ih =>
        obtain ⟨t₀, ht₀, hlen⟩ := ih fun y hy ↦ hz y (List.mem_cons_of_mem a hy)
        have ha : a.1 ≠ Fin.last m := hz a List.mem_cons_self
        obtain ⟨j, hj⟩ := Fin.eq_castSucc_or_eq_last a.1 |>.resolve_right ha
        refine ⟨(j, a.2) :: t₀, ?_, by simp [hlen]⟩
        rw [BraidWord.strandIncl_def, List.map_cons, ← BraidWord.strandIncl_def, ← ht₀]
        congr 1
        exact Prod.ext hj rfl
  obtain ⟨u₀, hu₀, hlen_u⟩ := extract_incl u hu_none
  obtain ⟨v₀, hv₀, hlen_v⟩ := extract_incl v hv_none
  let mid : Fin (m + 2 - 1) × ℤˣ := (Fin.last m, ε)
  have hlen : (v₀ ++ u₀).length + 1 = (u ++ mid :: v).length := by
    simp [List.length_append, hlen_u, hlen_v]
    omega
  refine ⟨v₀ ++ u₀, hlen, ?_⟩
  have hbraid : BraidWord.toBraid (n := m + 2) (u ++ mid :: v) =
      BraidGroup.strandIncl u₀.toBraid * BraidGroup.sigma (Fin.last m) ^ (ε : ℤ) *
        BraidGroup.strandIncl v₀.toBraid := by
    rw [BraidWord.toBraid_append, BraidWord.toBraid_cons, hu₀, hv₀, BraidWord.toBraid_strandIncl,
      BraidWord.toBraid_strandIncl, mul_assoc]
  have hconj : MarkovEquiv ⟨m + 1, BraidWord.toBraid (n := m + 2) (u ++ mid :: v)⟩
      ⟨m + 1, BraidGroup.strandIncl (v₀ ++ u₀).toBraid *
        BraidGroup.sigma (Fin.last m) ^ (ε : ℤ)⟩ := by
    rw [hbraid, BraidWord.toBraid_append, map_mul]
    have hinv :
        (BraidGroup.strandIncl v₀.toBraid)⁻¹ *
            (BraidGroup.strandIncl v₀.toBraid * BraidGroup.strandIncl u₀.toBraid *
              BraidGroup.sigma (Fin.last m) ^ (ε : ℤ)) *
            ((BraidGroup.strandIncl v₀.toBraid)⁻¹)⁻¹ =
          BraidGroup.strandIncl u₀.toBraid *
            (BraidGroup.sigma (Fin.last m) ^ (ε : ℤ) * BraidGroup.strandIncl v₀.toBraid) := by
      simp only [mul_assoc, inv_inv, inv_mul_cancel_left]
    have hm := (IsMarkovMove.conj
      (BraidGroup.strandIncl v₀.toBraid * BraidGroup.strandIncl u₀.toBraid *
        BraidGroup.sigma (Fin.last m) ^ (ε : ℤ))
      (BraidGroup.strandIncl v₀.toBraid)⁻¹).markovEquiv
    rw [hinv] at hm
    simpa only [mul_assoc] using hm
  refine hconj.trans ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using (IsMarkovMove.stabilize (v₀ ++ u₀).toBraid).markovEquiv
  · simpa using (IsMarkovMove.stabilizeInv (v₀ ++ u₀).toBraid).markovEquiv

private theorem markovEquiv_one_of_length_eq :
    ∀ {m : ℕ} {w : BraidWord (m + 1)},
      IsKnot ⟨m, w.toBraid⟩ → w.length = m → MarkovEquiv ⟨m, w.toBraid⟩ ⟨0, 1⟩
  | 0, w, _, _ => by rw [BraidGroup.eq_one_of_le_one le_rfl w.toBraid]
  | m + 1, w, hk, hlen => by
      have hu := UsesAllLevels.of_isKnot hk
      have hge : ∀ i : Fin (m + 1), 1 ≤ w.countP (fun x ↦ decide (x.1 = i)) := by
        intro i
        obtain ⟨x, hx, hxi⟩ := usesAllLevels_iff.mp hu i
        exact Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨x, hx, by simp [hxi]⟩)
      have hsum : ∑ i : Fin (m + 1), w.countP (fun x ↦ decide (x.1 = i)) = m + 1 := by
        have hpart : ∀ z : BraidWord (m + 2),
            ∑ i : Fin (m + 1), z.countP (fun x ↦ decide (x.1 = i)) = z.length := by
          intro z
          induction z with
          | nil => simp
          | cons a t ih =>
              simp only [List.countP_cons, List.length_cons]
              have hfin : ∑ i : Fin (m + 1), (if decide (a.1 = i) then 1 else 0) = 1 := by
                simp
              rw [Finset.sum_add_distrib, ih, hfin]
        exact (hpart w).trans hlen
      have hlast : w.countP (fun x ↦ decide (x.1 = Fin.last m)) = 1 := by
        have hrest : ∑ _ ∈ Finset.univ.erase (Fin.last m), (1 : ℕ) ≤
            ∑ i ∈ Finset.univ.erase (Fin.last m), w.countP (fun x ↦ decide (x.1 = i)) :=
          Finset.sum_le_sum fun i _ ↦ hge i
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun i : Fin (m + 1) ↦ w.countP (fun x ↦ decide (x.1 = i)))
          (Finset.mem_univ (Fin.last m))
        rw [hsum] at hsplit
        have hcard : (Finset.univ.erase (Fin.last m)).card = m := by simp
        simp only [Finset.sum_const, hcard, smul_eq_mul, mul_one] at hrest
        have hge0 := hge (Fin.last m)
        omega
      obtain ⟨w', hlen', hmeq⟩ := exists_markovEquiv_of_countP_last_eq_one hlast
      exact hmeq.trans
        (markovEquiv_one_of_length_eq ((markovEquiv_isKnot_iff hmeq).mp hk) (by omega))

/-- **Unknot characterization of braided Seifert genus zero**: for every closed braid knot `β`,
`braidSeifertGenus β = 0` if and only if `β` is Markov equivalent to the trivial `1`-strand unknot
`⟨0, 1⟩`. -/
theorem seifertGenus_zero_iff_unknotBound {β : MarkovBraid} (hβ : IsKnot β) :
    braidSeifertGenus β = 0 ↔ MarkovEquiv β ⟨0, 1⟩ := by
  have h1 : braidSeifertGenus ⟨0, 1⟩ = 0 := by
    let w : BraidWord 1 := []
    have h2 := IsHomogeneous.two_mul_braidSeifertGenus_eq_sub
      (isHomogeneous_of_isPositive (BraidWord.isPositive_nil : IsPositive w))
      (by rw [show w.toBraid = 1 from BraidWord.toBraid_nil]; exact isKnot_one)
    rw [show w.toBraid = 1 from BraidWord.toBraid_nil] at h2
    simp at h2
    omega
  constructor
  · intro h0
    obtain ⟨m, w, hM, hu, hcard⟩ :=
      hβ.exists_markovEquiv_card_seifertLoops_eq_two_mul_braidSeifertGenus
    rw [h0, mul_zero] at hcard
    have hadd := hu.card_seifertLoops_add
    rw [← hcard, zero_add] at hadd
    exact hM.trans
      (markovEquiv_one_of_length_eq ((markovEquiv_isKnot_iff hM).mp hβ) hadd.symm)
  · intro hM
    rw [markovEquiv_braidSeifertGenus_eq hM, h1]

/-- Every closed braid knot of braided Seifert genus `0` has vanishing algebraic genus, Casson
invariant, and Tristram--Levine signature, and Conway polynomial `1`. -/
theorem unknot_invariants_of_braidSeifertGenus_eq_zero {β : MarkovBraid} (hβ : IsKnot β)
    (h0 : braidSeifertGenus β = 0) :
    algebraicGenus β = 0 ∧
      β.conwayPolynomial = 1 ∧
      cassonInvariant β = 0 ∧
      ∀ ω : ℂ, β.tristramLevineSignature ω = 0 := by
  have hM : MarkovEquiv β ⟨0, 1⟩ := (seifertGenus_zero_iff_unknotBound hβ).mp h0
  have halg : algebraicGenus β = 0 := by
    have hle := hβ.algebraicGenus_le_braidSeifertGenus
    omega
  refine ⟨halg, ?_, ?_, fun ω ↦ ?_⟩
  · rw [hM.conwayPolynomial_eq, MarkovBraid.conwayPolynomial_one]; rfl
  · rw [markovEquiv_cassonInvariant_eq hM, cassonInvariant_def, MarkovBraid.conwayPolynomial_one]
    simp [Polynomial.coeff_one]
  · have hsig := abs_tristramLevineSignature_le_two_mul_algebraicGenus hβ ω
    rw [halg, Nat.cast_zero, mul_zero] at hsig
    exact abs_nonpos_iff.mp hsig

open scoped ContDiff in
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact in
/-- Ambient diffeomorphism invariance on the geometric unknot in `S³`: any diffeomorphic image of
`TauCeti.unknot` has smooth Seifert genus `0`. -/
theorem seifertGenus_transDiffeomorph_unknot
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TauCeti.seifertGenus (TauCeti.unknot.transDiffeomorph e) = 0 := by
  rw [TauCeti.seifertGenus_transDiffeomorph, TauCeti.seifertGenus_unknot]

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact in
/-- **Unknot invariants**: the trivial `1`-strand braid `⟨0, 1⟩` is a knot of braided and algebraic
genus `0` with Conway polynomial `1` and Casson invariant `0`, and `TauCeti.unknot` has smooth
Seifert genus `0`. -/
theorem unknot_genus_zero :
    IsKnot ⟨0, 1⟩ ∧
      braidSeifertGenus ⟨0, 1⟩ = 0 ∧
      algebraicGenus ⟨0, 1⟩ = 0 ∧
      (⟨0, 1⟩ : MarkovBraid).conwayPolynomial = 1 ∧
      cassonInvariant ⟨0, 1⟩ = 0 ∧
      TauCeti.seifertGenus TauCeti.unknot = 0 := by
  have hg : braidSeifertGenus ⟨0, 1⟩ = 0 :=
    (seifertGenus_zero_iff_unknotBound isKnot_one).mpr (MarkovEquiv.refl _)
  obtain ⟨halg, hcon, hcas, _⟩ := unknot_invariants_of_braidSeifertGenus_eq_zero isKnot_one hg
  exact ⟨isKnot_one, hg, halg, hcon, hcas, TauCeti.seifertGenus_unknot⟩

/-- Canonical right-handed trefoil braid `⟨1, σ₀^3⟩`. -/
def trefoilBraid : MarkovBraid :=
  ⟨1, BraidGroup.sigma 0 ^ (3 : ℤ)⟩

/-- Definitional unfolding of `trefoilBraid`. -/
theorem trefoilBraid_def : trefoilBraid = ⟨1, BraidGroup.sigma 0 ^ (3 : ℤ)⟩ := by rfl

/-- Canonical figure-eight knot braid `⟨2, σ₀ σ₁⁻¹ σ₀ σ₁⁻¹⟩`. -/
def figureEightBraid : MarkovBraid :=
  ⟨2, BraidGroup.sigma 0 * (BraidGroup.sigma 1)⁻¹ * BraidGroup.sigma 0 * (BraidGroup.sigma 1)⁻¹⟩

/-- Definitional unfolding of `figureEightBraid`. -/
theorem figureEightBraid_def :
    figureEightBraid =
      ⟨2, BraidGroup.sigma 0 * (BraidGroup.sigma 1)⁻¹ * BraidGroup.sigma 0 *
        (BraidGroup.sigma 1)⁻¹⟩ := by
  rfl

/-- Canonical granny knot braid `3₁ # 3₁`. -/
def grannyKnot : MarkovBraid :=
  connectedSum trefoilBraid trefoilBraid

/-- Definitional unfolding of `grannyKnot`. -/
theorem grannyKnot_def : grannyKnot = connectedSum trefoilBraid trefoilBraid := by rfl

private theorem toBraid_trefoilWord :
    BraidWord.toBraid ([(0, 1), (0, 1), (0, 1)] : BraidWord 2) = trefoilBraid.braid := by
  dsimp [trefoilBraid]
  rw [BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_cons,
    BraidWord.toBraid_nil, mul_one]
  simp only [Units.val_one, zpow_one]
  rw [zpow_ofNat, pow_three]

/-- **Right-handed trefoil `3₁`**: `trefoilBraid` is a knot with `braidSeifertGenus = 1`,
`algebraicGenus = 1`, `cassonInvariant = 1`, `tristramLevineSignature (-1) = -2`, and sharp
Bennequin self-linking number `1`. -/
theorem trefoilBraid_genus_one :
    IsKnot trefoilBraid ∧
      braidSeifertGenus trefoilBraid = 1 ∧
      algebraicGenus trefoilBraid = 1 ∧
      cassonInvariant trefoilBraid = 1 ∧
      trefoilBraid.tristramLevineSignature (-1 : ℂ) = -2 ∧
      selfLinking ([(0, 1), (0, 1), (0, 1)] : BraidWord 2) = 1 := by
  let w : BraidWord 2 := [(0, 1), (0, 1), (0, 1)]
  have hw : w.toBraid = trefoilBraid.braid := toBraid_trefoilWord
  have hmk : (⟨1, w.toBraid⟩ : MarkovBraid) = trefoilBraid := by
    rw [hw]; rfl
  have hk : IsKnot trefoilBraid := by
    rw [← hmk, isKnot_iff]
    change orbitCount (BraidGroup.permHom 2 w.toBraid) = 1
    rw [hw]
    have hperm : BraidGroup.permHom 2 (BraidGroup.sigma (n := 2) 0 ^ (3 : ℤ)) =
        finRotate 2 := by
      have h2 : BraidGroup.sigma (n := 2) 0 ^ (3 : ℤ) = torusBraid 2 ^ 3 := by
        have ht2 : torusBraid 2 = BraidGroup.sigma 0 := by
          have hfr : List.finRange (2 - 1) = [0] := by decide
          dsimp [torusBraid]
          rw [hfr, List.map_cons, List.map_nil, BraidWord.toBraid_cons, BraidWord.toBraid_nil,
            mul_one, Units.val_one, zpow_one]
        rw [ht2, zpow_ofNat]
      rw [h2, map_pow, permHom_torusBraid]
      ext x
      fin_cases x <;> decide
    change orbitCount (BraidGroup.permHom 2 (BraidGroup.sigma (n := 2) 0 ^ (3 : ℤ))) = 1
    rw [hperm]
    exact (orbitCount_finRotate_pow_eq_one_iff (p := 2) (q := 1) (by omega)).mpr (by decide)
  have hk' : IsKnot ⟨1, w.toBraid⟩ := by rwa [hmk]
  have hpos : IsPositive w := by
    rw [BraidWord.isPositive_iff]
    intro x hx
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  obtain ⟨h2g, hself, halg, _, _, _⟩ := positiveBraidClosure_exactSeifertGenus hpos hk'
  rw [hmk] at h2g hself halg
  have hgen : braidSeifertGenus trefoilBraid = 1 := by
    have : w.length = 3 := rfl
    omega
  rw [hgen] at halg hself
  have hcas : cassonInvariant trefoilBraid = 1 := by
    rw [cassonInvariant_def]
    change (⟨1, BraidGroup.sigma 0 ^ (3 : ℤ)⟩ : MarkovBraid).conwayPolynomial.coeff 2 = 1
    rw [zpow_ofNat, MarkovBraid.conwayPolynomial_sigma_pow_three]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have hsig : trefoilBraid.tristramLevineSignature (-1 : ℂ) = -2 := by
    change (⟨1, BraidGroup.sigma 0 ^ (3 : ℤ)⟩ : MarkovBraid).tristramLevineSignature (-1 : ℂ) = -2
    rw [zpow_ofNat]
    exact MarkovBraid.tristramLevineSignature_sigma_pow_three_neg_one
  exact ⟨hk, hgen, halg.symm, hcas, hsig, by simpa using hself⟩

private theorem figureEightSeifertMatrix_eq :
    figureEightSeifertMatrix = !![1, 1; 0, -1] :=
  Matrix.ext figureEightSeifertMatrix_apply

/-- **Figure-eight knot `4₁`**: `figureEightBraid` is a non-positive alternating knot with
`braidSeifertGenus = 1`, `algebraicGenus = 1`, `cassonInvariant = -1`, identically zero
Tristram--Levine signature everywhere on `ℂ`, and no Markov equivalence to the unknot. -/
theorem figureEightBraid_genus_one :
    IsKnot figureEightBraid ∧
      braidSeifertGenus figureEightBraid = 1 ∧
      algebraicGenus figureEightBraid = 1 ∧
      cassonInvariant figureEightBraid = -1 ∧
      (∀ ω : ℂ, figureEightBraid.tristramLevineSignature ω = 0) ∧
      ¬ MarkovEquiv figureEightBraid ⟨0, 1⟩ := by
  let w : BraidWord 3 := [(0, 1), (1, -1), (0, 1), (1, -1)]
  have hw : w.toBraid = figureEightBraid.braid := by
    dsimp [w, figureEightBraid]
    rw [BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_cons,
      BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
    simp only [Units.val_one, Units.val_neg, zpow_one, _root_.zpow_neg_one, ← mul_assoc]
  have hmk : (⟨2, w.toBraid⟩ : MarkovBraid) = figureEightBraid := by
    rw [hw]; rfl
  have hk : IsKnot figureEightBraid := by
    rw [isKnot_iff]
    change orbitCount (BraidGroup.permHom 3 figureEightBraid.braid) = 1
    dsimp only [figureEightBraid]
    have hcycle : ∀ x y : Fin 3,
        (BraidGroup.permHom 3 (BraidGroup.sigma 0 * (BraidGroup.sigma 1)⁻¹ *
          BraidGroup.sigma 0 * (BraidGroup.sigma 1)⁻¹)).SameCycle x y := by
      let p : Equiv.Perm (Fin 3) := BraidGroup.permHom 3
        (BraidGroup.sigma 0 * (BraidGroup.sigma 1)⁻¹ *
          BraidGroup.sigma 0 * (BraidGroup.sigma 1)⁻¹)
      have hp_eval : p 0 = 2 ∧ p 1 = 0 ∧ p 2 = 1 := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [p, map_mul, map_inv, BraidGroup.permHom_sigma, BraidGroup.transposition_eq_swap,
            Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_def,
            Fin.ext_iff, BraidGroup.val_strand, BraidGroup.val_strandSucc]
      obtain ⟨hp0, hp1, hp2⟩ := hp_eval
      intro x y
      fin_cases x <;> fin_cases y
      · exact ⟨0, rfl⟩
      · exact ⟨(2 : ℕ), by
          change (p ^ (2 : ℤ)) 0 = 1
          rw [zpow_ofNat, pow_two, Equiv.Perm.mul_apply, hp0, hp2]⟩
      · exact ⟨(1 : ℕ), by change (p ^ (1 : ℤ)) 0 = 2; rw [zpow_one, hp0]⟩
      · exact ⟨(1 : ℕ), by change (p ^ (1 : ℤ)) 1 = 0; rw [zpow_one, hp1]⟩
      · exact ⟨0, rfl⟩
      · exact ⟨(2 : ℕ), by
          change (p ^ (2 : ℤ)) 1 = 2
          rw [zpow_ofNat, pow_two, Equiv.Perm.mul_apply, hp1, hp0]⟩
      · exact ⟨(2 : ℕ), by
          change (p ^ (2 : ℤ)) 2 = 0
          rw [zpow_ofNat, pow_two, Equiv.Perm.mul_apply, hp2, hp1]⟩
      · exact ⟨(1 : ℕ), by change (p ^ (1 : ℤ)) 2 = 1; rw [zpow_one, hp2]⟩
      · exact ⟨0, rfl⟩
    exact le_antisymm (TauCeti.orbitCount_le_one_iff.mpr hcycle) (Equiv.Perm.orbitCount_pos _)
  have hu : UsesAllLevels w := by
    rw [usesAllLevels_iff]
    intro i
    fin_cases i
    · exact ⟨(0, 1), by simp [w], rfl⟩
    · exact ⟨(1, -1), by simp [w], rfl⟩
  have hle : braidSeifertGenus figureEightBraid ≤ 1 := by
    have hcard : 2 * 1 = w.seifertLoops.card := by
      have hc := hu.card_seifertLoops
      have hlen : w.length = 4 := rfl
      omega
    exact braidSeifertGenus_le_of_markovEquiv (by rw [hmk]) hu hcard
  have hcon : figureEightBraid.conwayPolynomial = 1 - Polynomial.X ^ 2 := by
    rw [← hmk, MarkovBraid.conwayPolynomial_mk,
      BraidWord.conwayPolynomial_of_forall _
        (fun i ↦ mem_usedLevels.mp ((usesAllLevels_def w ▸ hu) ▸ Finset.mem_univ i))]
    obtain ⟨e, he⟩ := TauCeti.BraidWord.seifertMatrix_figureEight
    have hP : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).det ^ 2 = 1 := by
      rw [Matrix.det_fin_two]
      norm_num
    have hcongr :
        (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, -1; 0, -1] *
          (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = figureEightSeifertMatrix := by
      ext i j
      rw [figureEightSeifertMatrix_eq]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [← Matrix.conwayPolynomial_submatrix_equiv_self w.seifertMatrix e, he,
      ← Matrix.conwayPolynomial_congruence_of_det_sq_eq_one _ hP, hcongr,
      conwayPolynomial_figureEightSeifertMatrix]
  have halg : algebraicGenus figureEightBraid = 1 := by
    have h2 := hk.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial
    rw [hcon] at h2
    have hdeg : (1 - (Polynomial.X : ℤ[X]) ^ 2).natDegree = 2 := by compute_degree!
    omega
  have hge := hk.algebraicGenus_le_braidSeifertGenus
  have hgen : braidSeifertGenus figureEightBraid = 1 := by omega
  have hcas : cassonInvariant figureEightBraid = -1 := by
    rw [cassonInvariant_def, hcon]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have hsig : ∀ ω : ℂ, figureEightBraid.tristramLevineSignature ω = 0 := by
    intro ω
    rw [← hmk, MarkovBraid.tristramLevineSignature_mk]
    obtain ⟨e, he⟩ := TauCeti.BraidWord.seifertMatrix_figureEight
    have hP_swap : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
        figureEightSeifertMatrix.map ((↑) : ℤ → ℝ) *
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
        -(figureEightSeifertMatrix.map ((↑) : ℤ → ℝ))ᵀ := by
      ext i j
      rw [figureEightSeifertMatrix_eq]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
          Matrix.map_apply]
    have hu1 : IsUnit ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)).det := by
      rw [Matrix.det_fin_two]; norm_num
    have hu2 : IsUnit ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)).det := by
      rw [Matrix.det_fin_two]; norm_num
    have hs1 : tristramLevineSignature (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω =
        tristramLevineSignature (figureEightSeifertMatrix.map ((↑) : ℤ → ℝ)) ω := by
      rw [← KnotTheory.tristramLevineSignature_submatrix_equiv_self e.symm, e.symm_symm,
        Matrix.submatrix_map, he, ← KnotTheory.tristramLevineSignature_congr hu1]
      have hmap : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *
          (!![1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) *
          (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
          figureEightSeifertMatrix.map ((↑) : ℤ → ℝ) := by
        ext i j
        rw [figureEightSeifertMatrix_eq]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
            Matrix.map_apply]
      rw [hmap]
    have hs2 : tristramLevineSignature (figureEightSeifertMatrix.map ((↑) : ℤ → ℝ)) ω =
        -tristramLevineSignature (figureEightSeifertMatrix.map ((↑) : ℤ → ℝ)) ω := by
      conv_lhs =>
        rw [← KnotTheory.tristramLevineSignature_congr hu2, hP_swap,
          KnotTheory.tristramLevineSignature_neg_transpose]
    omega
  have hne : ¬ MarkovEquiv figureEightBraid ⟨0, 1⟩ := by
    intro hm
    have h0 := (seifertGenus_zero_iff_unknotBound hk).mpr hm
    omega
  exact ⟨hk, hgen, halg, hcas, hsig, hne⟩

/-- **`(2, 2k + 1)` torus knots**: `torusMarkovBraid 2 (2 * k + 1)` is a knot with
`braidSeifertGenus = k` and `algebraicGenus = k`. -/
theorem torusMarkovBraid_two_strand_genus (k : ℕ) :
    let β := torusMarkovBraid 2 (2 * k + 1) (by omega)
    IsKnot β ∧ braidSeifertGenus β = k ∧ algebraicGenus β = k := by
  intro β
  have hcop : Nat.Coprime 2 (2 * k + 1) := by
    rw [Nat.coprime_two_left]
    exact ⟨k, rfl⟩
  have hk : IsKnot β := (isKnot_torusMarkovBraid_iff (by omega)).mpr hcop
  have hg : braidSeifertGenus β = k := by
    simpa [β] using braidSeifertGenus_torusMarkovBraid (by omega : 1 ≤ 2) hcop
  have hpos : IsPositive (torusBraidWord 2 (2 * k + 1)) := isPositive_torusBraidWord 2 (2 * k + 1)
  have hβ : β = ⟨1, (torusBraidWord 2 (2 * k + 1)).toBraid⟩ := torusMarkovBraid_succ 1 (2 * k + 1)
  have halg : braidSeifertGenus β = algebraicGenus β := by
    rw [hβ] at hk ⊢
    exact IsHomogeneous.braidSeifertGenus_eq_algebraicGenus (isHomogeneous_of_isPositive hpos) hk
  exact ⟨hk, hg, halg.symm.trans hg⟩

/-- **`(3, 4)` torus knot**: `torusMarkovBraid 3 4` is a knot with `braidSeifertGenus = 3`,
`algebraicGenus = 3`, and sharp Bennequin self-linking number `5`. -/
theorem torusMarkovBraid_three_four_genus :
    let β := torusMarkovBraid 3 4 (by omega)
    IsKnot β ∧ braidSeifertGenus β = 3 ∧ algebraicGenus β = 3 ∧
      selfLinking (torusBraidWord 3 4) = 5 := by
  intro β
  have hcop : Nat.Coprime 3 4 := by decide
  have hk : IsKnot β := (isKnot_torusMarkovBraid_iff (by omega)).mpr hcop
  have hg : braidSeifertGenus β = 3 := by
    simpa [β] using braidSeifertGenus_torusMarkovBraid (by omega : 1 ≤ 3) hcop
  have hpos : IsPositive (torusBraidWord 3 4) := isPositive_torusBraidWord 3 4
  have hβ : β = ⟨2, (torusBraidWord 3 4).toBraid⟩ := torusMarkovBraid_succ 2 4
  have hk' : IsKnot ⟨2, (torusBraidWord 3 4).toBraid⟩ := by rwa [← hβ]
  obtain ⟨_, hself, halg, _, _, _⟩ := positiveBraidClosure_exactSeifertGenus hpos hk'
  rw [← hβ, hg] at halg hself
  exact ⟨hk, hg, halg.symm, by simpa using hself⟩

/-- **Granny knot `3₁ # 3₁`**: `grannyKnot` is a genus-`2` composite knot with
`algebraicGenus = 2`, `cassonInvariant = 2`, and `tristramLevineSignature (-1) = -4`. -/
theorem grannyKnot_genus_two :
    IsKnot grannyKnot ∧
      braidSeifertGenus grannyKnot = 2 ∧
      algebraicGenus grannyKnot = 2 ∧
      cassonInvariant grannyKnot = 2 ∧
      grannyKnot.tristramLevineSignature (-1 : ℂ) = -4 := by
  obtain ⟨hk₃, hg₃, halg₃, hcas₃, hsig₃, _⟩ := trefoilBraid_genus_one
  have hk : IsKnot grannyKnot := (isKnot_connectedSum_iff trefoilBraid trefoilBraid).mpr ⟨hk₃, hk₃⟩
  have hsch := schubertGenus_connectedSum_additivity trefoilBraid trefoilBraid hk₃ hk₃
  obtain ⟨halg, hcas, hsig, _, _, hhom⟩ := hsch
  let w₃ : BraidWord 2 := [(0, 1), (0, 1), (0, 1)]
  have hw₃ : w₃.toBraid = trefoilBraid.braid := toBraid_trefoilWord
  have hm₃ : IsHomogeneous w₃ :=
    isHomogeneous_of_isPositive (BraidWord.isPositive_iff.mpr fun x hx ↦ by
      simp only [w₃, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rfl)
  obtain ⟨_, hbr⟩ := hhom hw₃ hw₃
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · simpa [grannyKnot] using (hbr hm₃ hm₃).trans (by rw [hg₃])
  · simpa [grannyKnot] using halg.trans (by rw [halg₃])
  · simpa [grannyKnot] using hcas.trans (by rw [hcas₃]; norm_num)
  · simpa [grannyKnot] using (hsig (-1 : ℂ)).trans (by rw [hsig₃]; norm_num)

end UnknotAndWitnesses

end PaperLib.KnotTheory.Genus.BennequinStallingsSeifert
