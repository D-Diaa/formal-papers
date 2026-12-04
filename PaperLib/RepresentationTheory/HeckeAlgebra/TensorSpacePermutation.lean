/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.HeckeAlgebra.YoungPermutation
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo

import Mathlib.Tactic.Ring

/-!
# Tensor Space Decomposition into Young Right Permutation Modules

This module defines the scoped right `(TypeAHeckeAlgebra F q r)ᵐᵒᵖ`-module structure on the
`q`-tensor space `(Fin r → Fin n) →₀ F` (via `jimbo (Fin n) q` composed with `reverseOpEquiv`),
the word weight map `wordWeight w : WeakComposition n r`, the bijection
`wordEquivSigmaMinRightCosetRep` between words and pairs `(lam, d)` of a weak composition and a
minimal right coset representative of `S_lam \ S_r`, and the equivariant isomorphism
`tensorSpaceEquivDirectSumPermutation` onto `⨁ lam, rightPermutationModule F q lam`.
-/

public section

namespace HeckeAlgebra

open scoped DirectSum
open CoxeterSystem MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra

section TensorSpaceDecomposition

/-- Scoped right `(TypeAHeckeAlgebra F q r)ᵐᵒᵖ`-module structure on the `q`-tensor space
`(Fin r → Fin n) →₀ F` via `jimbo (Fin n) q` composed with `(reverseOpEquiv q r).symm`. -/
noncomputable scoped instance instModuleOppositeTensorSpace
    (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ) :
    Module (TypeAHeckeAlgebra F q r)ᵐᵒᵖ ((Fin r → Fin n) →₀ F) :=
  Module.compHom ((Fin r → Fin n) →₀ F)
    ((jimbo (Fin n) q).comp (reverseOpEquiv q r).symm.toAlgHom).toRingHom

noncomputable scoped instance instIsScalarTowerOppositeTensorSpace
    (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ) :
    IsScalarTower F (TypeAHeckeAlgebra F q r)ᵐᵒᵖ ((Fin r → Fin n) →₀ F) where
  smul_assoc c x v := by
    change ((jimbo (Fin n) q).comp (reverseOpEquiv q r).symm.toAlgHom).toRingHom (c • x) v =
      c • (((jimbo (Fin n) q).comp (reverseOpEquiv q r).symm.toAlgHom).toRingHom x v)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, LinearMap.smul_apply]

@[simp]
theorem op_T_smul_tensorSpace (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ) (i : Fin (r - 1))
    (v : (Fin r → Fin n) →₀ F) :
    op (T q i) • v = jimbo (Fin n) q (T q i) v := by
  change ((jimbo (Fin n) q).comp (reverseOpEquiv q r).symm.toAlgHom).toRingHom (op (T q i)) v = _
  simp [reverseOpEquiv_symm_apply]

/-- The weight `wordWeight w : WeakComposition n r` of a word `w : Fin r → Fin n`, counting
multiplicities of each letter `c : Fin n`. -/
def wordWeight {n r : ℕ} (w : Fin r → Fin n) : WeakComposition n r :=
  ⟨fun c ↦ (Finset.univ.filter fun j : Fin r ↦ w j = c).card, by
    rw [← Finset.card_biUnion (fun c₁ _ c₂ _ h ↦ Finset.disjoint_filter.mpr
      fun j _ h1 h2 ↦ h (h1.symm.trans h2))]
    have huniv : (Finset.univ.biUnion fun c : Fin n ↦
        Finset.univ.filter fun j : Fin r ↦ w j = c) = Finset.univ := by
      ext j
      simp
    rw [huniv, Finset.card_fin]⟩

@[simp]
theorem wordWeight_apply {n r : ℕ} (w : Fin r → Fin n) (c : Fin n) :
    (wordWeight w).1 c = (Finset.univ.filter fun j : Fin r ↦ w j = c).card := by
  unfold wordWeight
  rfl

theorem wordWeight_comp_perm {n r : ℕ} (w : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    wordWeight (w ∘ σ) = wordWeight w := by
  ext c
  simp only [wordWeight_apply, Function.comp_apply]
  exact Finset.card_bij (fun j _ ↦ σ j) (fun _ hj ↦ by simpa using hj)
    (fun _ _ _ _ hab ↦ σ.injective hab)
    (fun b hb ↦ ⟨σ.symm b, by simpa using hb, σ.apply_symm_apply b⟩)

@[simp]
theorem wordWeight_youngBlock {n r : ℕ} (lam : WeakComposition n r) :
    wordWeight (youngBlock lam) = lam := by
  ext c
  rw [wordWeight_apply, ← Fintype.card_subtype]
  exact (Fintype.card_congr (youngBlockEquiv lam c).symm).trans (Fintype.card_fin (lam.1 c))

@[simp]
theorem wordWeight_youngBlock_comp {n r : ℕ} (lam : WeakComposition n r)
    (σ : Equiv.Perm (Fin r)) :
    wordWeight (youngBlock lam ∘ σ) = lam := by
  rw [wordWeight_comp_perm, wordWeight_youngBlock]

private theorem isMinimalRightCosetRep_youngParabolicSet_iff {n r : ℕ}
    (lam : WeakComposition n r) (d : Equiv.Perm (Fin r)) :
    IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d ↔
      ∀ a b : Fin r, a < b → youngBlock lam (d a) = youngBlock lam (d b) → d a < d b := by
  constructor
  · intro hd
    suffices h : ∀ (m : ℕ) (a b : Fin r), (d a : ℕ) - (d b : ℕ) = m →
        a < b → youngBlock lam (d a) = youngBlock lam (d b) → d a < d b from
      fun a b hab hblk ↦ h _ a b rfl hab hblk
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a b hm hab hblk
      by_contra hda
      rcases eq_or_lt_of_le (not_lt.mp hda) with heq | hlt
      · exact hab.ne (d.injective heq.symm)
      · have hk_lt : (d b : ℕ) < r - 1 := by omega
        let k : Fin (r - 1) := ⟨d b, hk_lt⟩
        have hsk : BraidGroup.strand k = d b := Fin.ext (by simp [k])
        have hssk_le : BraidGroup.strandSucc k ≤ d a := Fin.le_def.mpr (by simp [k]; omega)
        have hkJ : k ∈ youngParabolicSet lam := by
          rw [mem_youngParabolicSet_iff]
          have m1 := monotone_youngBlock lam (Fin.le_def.mpr (by simp :
            (BraidGroup.strand k : ℕ) ≤ BraidGroup.strandSucc k))
          have m2 : youngBlock lam (BraidGroup.strandSucc k) ≤
            youngBlock lam (BraidGroup.strand k) := by
            rw [hsk, ← hblk]
            exact monotone_youngBlock lam hssk_le
          exact le_antisymm m1 m2
        have hnot := hd k hkJ
        rw [isLeftDescent_permCoxeterSystem_iff, not_lt, hsk] at hnot
        let c := d⁻¹ (BraidGroup.strandSucc k)
        have hdc : d c = BraidGroup.strandSucc k := d.apply_symm_apply _
        have hnot' : b ≤ c := by simpa [c] using hnot
        have hne' : b ≠ c := fun h ↦
          BraidGroup.strand_ne_strandSucc k (by rw [hsk, ← hdc, h])
        have hbc : b < c := lt_of_le_of_ne hnot' hne'
        have hdc_le : (d c : ℕ) ≤ d a := by
          rw [hdc]
          exact hssk_le
        have hac : a < c := hab.trans hbc
        have hca : d c < d a := lt_of_le_of_ne hdc_le (d.injective.ne hac.ne')
        have hblk_ac : youngBlock lam (d a) = youngBlock lam (d c) := by
          have m1 : youngBlock lam (d b) ≤ youngBlock lam (d c) := by
            rw [← hsk, hdc]
            exact monotone_youngBlock lam (Fin.le_def.mpr (by simp :
              (BraidGroup.strand k : ℕ) ≤ BraidGroup.strandSucc k))
          have m2 : youngBlock lam (d c) ≤ youngBlock lam (d a) := by
            rw [hdc]
            exact monotone_youngBlock lam hssk_le
          exact le_antisymm (hblk ▸ m1) m2
        have hlt_m : (d a : ℕ) - (d c : ℕ) < m := by
          have hdc_val : (d c : ℕ) = (d b : ℕ) + 1 := by
            rw [hdc]
            simp [k]
          omega
        exact hca.not_gt (ih _ hlt_m a c rfl hac hblk_ac)
  · intro h k hk
    rw [isLeftDescent_permCoxeterSystem_iff, not_lt]
    by_contra hlt
    have hlt' : d⁻¹ (BraidGroup.strandSucc k) < d⁻¹ (BraidGroup.strand k) := not_le.mp hlt
    have hblk : youngBlock lam (d (d⁻¹ (BraidGroup.strandSucc k))) =
        youngBlock lam (d (d⁻¹ (BraidGroup.strand k))) := by
      simpa using ((mem_youngParabolicSet_iff lam k).mp hk).symm
    have hd_lt := h _ _ hlt' hblk
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hd_lt
    exact (Fin.lt_def.mpr (by simp) : BraidGroup.strand k < BraidGroup.strandSucc k).not_gt hd_lt

private noncomputable def wordFiberEquiv {n r : ℕ} (w : Fin r → Fin n) (c : Fin n) :
    {j : Fin r // youngBlock (wordWeight w) j = c} ≃ {j : Fin r // w j = c} :=
  Fintype.equivOfCardEq <| by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 := Fintype.card_congr (youngBlockEquiv (wordWeight w) c).symm
    rw [Fintype.card_subtype, Fintype.card_fin] at h1
    exact h1.trans (wordWeight_apply w c).symm

private noncomputable def wordToPerm {n r : ℕ} (w : Fin r → Fin n) : Equiv.Perm (Fin r) :=
  (Equiv.sigmaFiberEquiv (youngBlock (wordWeight w))).symm.trans
    ((Equiv.sigmaCongrRight (wordFiberEquiv w)).trans (Equiv.sigmaFiberEquiv w))

private theorem word_comp_wordToPerm {n r : ℕ} (w : Fin r → Fin n) (x : Fin r) :
    w (wordToPerm w x) = youngBlock (wordWeight w) x := by
  set p := (Equiv.sigmaFiberEquiv (youngBlock (wordWeight w))).symm x
  have hp : p.2.1 = x := (Equiv.sigmaFiberEquiv (youngBlock (wordWeight w))).apply_symm_apply x
  simp only [wordToPerm, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply]
  rw [← hp]
  exact (wordFiberEquiv w p.1 p.2).2

private noncomputable def wordToMinRightCosetRep {n r : ℕ} (w : Fin r → Fin n) :
    {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet (wordWeight w)) d} :=
  ⟨((permCoxeterSystem r).minimalCosetRep (youngParabolicSet (wordWeight w)) (wordToPerm w))⁻¹, by
    rw [isMinimalRightCosetRep_iff_isMinimalCosetRep_inv, inv_inv]
    exact (permCoxeterSystem r).isMinimalCosetRep_minimalCosetRep
      (youngParabolicSet (wordWeight w)) (wordToPerm w)⟩

private theorem youngBlock_comp_wordToMinRightCosetRep {n r : ℕ} (w : Fin r → Fin n) :
    youngBlock (wordWeight w) ∘ (wordToMinRightCosetRep w).1 = w := by
  ext j
  set lam := wordWeight w
  have hmem : ((permCoxeterSystem r).minimalCosetRep (youngParabolicSet lam) (wordToPerm w))⁻¹ *
      wordToPerm w ∈ youngSubgroup lam := by
    rw [← parabolic_youngParabolicSet_eq lam]
    simpa using inv_mem ((permCoxeterSystem r).inv_mul_minimalCosetRep_mem
      (youngParabolicSet lam) (wordToPerm w))
  have hblk := (mem_youngSubgroup_iff_forall lam _).mp hmem ((wordToPerm w)⁻¹ j)
  simp only [Function.comp_apply, wordToMinRightCosetRep, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hblk ⊢
  rw [hblk, ← word_comp_wordToPerm w ((wordToPerm w).symm j), Equiv.apply_symm_apply]

private theorem sigma_minRightCosetRep_ext {n r : ℕ} {lam₁ lam₂ : WeakComposition n r}
    {d₁ : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam₁) d}}
    {d₂ : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam₂) d}}
    (hlam : lam₁ = lam₂) (hd : d₁.1 = d₂.1) :
    (⟨lam₁, d₁⟩ : Σ lam : WeakComposition n r,
      {d : Equiv.Perm (Fin r) //
        IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d}) = ⟨lam₂, d₂⟩ := by
  subst hlam
  exact congrArg (Sigma.mk lam₁) (Subtype.ext hd)

private theorem isMinimalCosetRep_congr {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {J₁ J₂ : Set B} (hJ : J₁ = J₂) {d : W} :
    cs.IsMinimalCosetRep J₁ d ↔ cs.IsMinimalCosetRep J₂ d := by
  subst hJ
  rfl

/-- Canonical bijection between words `Fin r → Fin n` and pairs of a weak composition `lam` and
a minimal right coset representative `d` of `S_lam \ S_r`. -/
noncomputable def wordEquivSigmaMinRightCosetRep (n r : ℕ) :
    (Fin r → Fin n) ≃
      Σ lam : WeakComposition n r,
        {d : Equiv.Perm (Fin r) //
          IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d} where
  toFun w := ⟨wordWeight w, wordToMinRightCosetRep w⟩
  invFun p := youngBlock p.1 ∘ p.2.1
  left_inv w := youngBlock_comp_wordToMinRightCosetRep w
  right_inv := fun ⟨lam, d⟩ ↦ by
    set w := youngBlock lam ∘ d.1
    set lam' := wordWeight w
    have hwt : lam' = lam := wordWeight_youngBlock_comp lam d.1
    refine sigma_minRightCosetRep_ext hwt ?_
    have hw_eq := youngBlock_comp_wordToMinRightCosetRep w
    have hsub : (wordToMinRightCosetRep w).1 * d.1⁻¹ ∈ youngSubgroup lam' := by
      rw [mem_youngSubgroup_iff]
      funext x
      simpa [w, Equiv.Perm.mul_apply, hwt] using congrFun hw_eq (d.1⁻¹ x)
    rw [← parabolic_youngParabolicSet_eq lam'] at hsub
    have hmin1 := (isMinimalRightCosetRep_iff_isMinimalCosetRep_inv
      (permCoxeterSystem r) (youngParabolicSet lam') _).mp (wordToMinRightCosetRep w).2
    have hmin2 : (permCoxeterSystem r).IsMinimalCosetRep (youngParabolicSet lam') d.1⁻¹ :=
      (isMinimalCosetRep_congr (permCoxeterSystem r) (congrArg youngParabolicSet hwt.symm)).mp
        ((isMinimalRightCosetRep_iff_isMinimalCosetRep_inv
          (permCoxeterSystem r) (youngParabolicSet lam) d.1).mp d.2)
    exact inv_injective (hmin1.eq_of_inv_mul_mem (permCoxeterSystem r) hmin2 (by simpa using hsub))

@[simp]
theorem wordEquivSigmaMinRightCosetRep_fst (n r : ℕ) (w : Fin r → Fin n) :
    (wordEquivSigmaMinRightCosetRep n r w).1 = wordWeight w := by
  unfold wordEquivSigmaMinRightCosetRep
  rfl

@[simp]
theorem wordEquivSigmaMinRightCosetRep_symm_apply (n r : ℕ)
    (p : Σ lam : WeakComposition n r,
      {d : Equiv.Perm (Fin r) //
        IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d}) :
    (wordEquivSigmaMinRightCosetRep n r).symm p = youngBlock p.1 ∘ p.2.1 := by
  unfold wordEquivSigmaMinRightCosetRep
  rfl

/-- Standard `F`-basis of `⨁ lam : WeakComposition n r, rightPermutationModule F q lam`. -/
noncomputable def directSumPermutationBasis (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ) :
    Module.Basis
      (Σ lam : WeakComposition n r,
        {d : Equiv.Perm (Fin r) //
          IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d})
      F (⨁ lam : WeakComposition n r, rightPermutationModule F q lam) :=
  DFinsupp.basis fun lam ↦ rightPermutationModuleBasis F q lam

@[simp]
theorem directSumPermutationBasis_apply (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ)
    (ix : Σ lam : WeakComposition n r,
      {d : Equiv.Perm (Fin r) //
        IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d}) :
    directSumPermutationBasis F q n r ix =
      DirectSum.of (fun lam ↦ rightPermutationModule F q lam) ix.1
        (rightPermutationModuleBasis F q ix.1 ix.2) := by
  classical
  apply (directSumPermutationBasis F q n r).repr.injective
  rw [Module.Basis.repr_self]
  ext ⟨lam, d⟩
  symm
  change ((rightPermutationModuleBasis F q lam).repr
    ((DirectSum.of (fun nu ↦ rightPermutationModule F q nu) ix.1
      (rightPermutationModuleBasis F q ix.1 ix.2)) lam)) d = (Finsupp.single ix 1) ⟨lam, d⟩
  by_cases h : ix.1 = lam
  · subst h
    simp [DirectSum.of_eq_same, Finsupp.single_apply, Sigma.ext_iff]
  · have hne : ix ≠ ⟨lam, d⟩ := fun heq ↦ h (congrArg Sigma.fst heq)
    simp [DirectSum.of_eq_of_ne ix.1 lam _ (Ne.symm h), hne]

private noncomputable def tensorSpaceEquivDirectSumPermutationLinear
    (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ) :
    ((Fin r → Fin n) →₀ F) ≃ₗ[F]
      ⨁ lam : WeakComposition n r, rightPermutationModule F q lam :=
  Finsupp.basisSingleOne.equiv (directSumPermutationBasis F q n r)
    (wordEquivSigmaMinRightCosetRep n r)

private theorem not_isMinimalRightCosetRep_mul_simple_of_eq {n r : ℕ}
    (lam : WeakComposition n r) {d : Equiv.Perm (Fin r)}
    (hd : IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d)
    (j : Fin (r - 1))
    (heq : youngBlock lam (d (BraidGroup.strand j)) =
      youngBlock lam (d (BraidGroup.strandSucc j))) :
    ¬ IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam)
      (d * (permCoxeterSystem r).simple j) := by
  intro hmin
  let x := BraidGroup.strand j
  let y := BraidGroup.strandSucc j
  have hxy : x < y := Fin.lt_def.mpr (by simp [x, y])
  have hdx_lt : d x < d y := (isMinimalRightCosetRep_youngParabolicSet_iff lam d).mp hd x y hxy heq
  have hs : (permCoxeterSystem r).simple j = Equiv.swap x y := by
    rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]
  have h1 : (d * (permCoxeterSystem r).simple j) x = d y := by simp [hs, x, y]
  have h2 : (d * (permCoxeterSystem r).simple j) y = d x := by simp [hs, x, y]
  have hd' := (isMinimalRightCosetRep_youngParabolicSet_iff lam _).mp hmin x y hxy
    (by rw [h1, h2, heq])
  rw [h1, h2] at hd'
  exact hdx_lt.not_gt hd'

private theorem swap_lt_swap_of_lt {r : ℕ} {x y a b : Fin r} (hxy : x < y)
    (hadj : (y : ℕ) = (x : ℕ) + 1) (hab : a < b) (hnp : ¬ (a = x ∧ b = y)) :
    Equiv.swap x y a < Equiv.swap x y b := by
  have hx : (x : ℕ) < y := hxy
  have hab' : (a : ℕ) < b := hab
  rw [Fin.lt_def]
  rcases eq_or_ne a x with hax | hax
  · rcases eq_or_ne b y with hby | hby
    · exact absurd ⟨hax, hby⟩ hnp
    · have hbx : b ≠ x := (hax ▸ hab).ne'
      have hby' : (b : ℕ) ≠ y := fun h ↦ hby (Fin.ext h)
      have hxb : (x : ℕ) < b := hax ▸ hab
      rw [hax, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbx hby]
      omega
  · rcases eq_or_ne a y with hay | hay
    · have hbx : b ≠ x := Fin.ne_of_gt (hxy.trans (hay ▸ hab))
      have hby : b ≠ y := (hay ▸ hab).ne'
      have hyb : (y : ℕ) < b := hay ▸ hab
      rw [hay, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbx hby]
      omega
    · rcases eq_or_ne b x with hbx | hbx
      · have hax_lt : (a : ℕ) < x := hbx ▸ hab
        rw [hbx, Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_left]
        omega
      · rcases eq_or_ne b y with hby | hby
        · have hay_lt : (a : ℕ) < y := hby ▸ hab
          have hax' : (a : ℕ) ≠ x := fun h ↦ hax (Fin.ext h)
          rw [hby, Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_right]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_of_ne_of_ne hbx hby]
          exact hab'

private theorem isMinimalRightCosetRep_mul_simple_of_lt {n r : ℕ}
    (lam : WeakComposition n r) {d : Equiv.Perm (Fin r)}
    (hd : IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d)
    (j : Fin (r - 1))
    (hlt : youngBlock lam (d (BraidGroup.strand j)) <
      youngBlock lam (d (BraidGroup.strandSucc j))) :
    IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam)
      (d * (permCoxeterSystem r).simple j) := by
  let x := BraidGroup.strand j
  let y := BraidGroup.strandSucc j
  rw [isMinimalRightCosetRep_youngParabolicSet_iff]
  intro a b hab hblk
  have hs : (permCoxeterSystem r).simple j = Equiv.swap x y := by
    rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]
  rw [hs, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hblk ⊢
  have hnot_pair : ¬ (a = x ∧ b = y) := by
    rintro ⟨rfl, rfl⟩
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hblk
    exact hlt.ne' hblk
  have hxy : x < y := Fin.lt_def.mpr (by simp [x, y])
  have hadj : (y : ℕ) = (x : ℕ) + 1 := by simp [x, y]
  exact (isMinimalRightCosetRep_youngParabolicSet_iff lam d).mp hd _ _
    (swap_lt_swap_of_lt hxy hadj hab hnot_pair) hblk

private theorem directSum_of_smul {R ι : Type*} [DecidableEq ι] {M : ι → Type*} [Semiring R]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (a : R) (i : ι) (x : M i) :
    a • DirectSum.of M i x = DirectSum.of M i (a • x) :=
  ((DirectSum.lof R ι M i).map_smul a x).symm

private theorem tensorSpaceEquivLinear_symm_of_basis (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ)
    (lam : WeakComposition n r)
    (d : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d}) :
    (tensorSpaceEquivDirectSumPermutationLinear F q n r).symm
      (DirectSum.of (fun nu ↦ rightPermutationModule F q nu) lam
        (rightPermutationModuleBasis F q lam d)) =
      Finsupp.single (youngBlock lam ∘ d.1) (1 : F) := by
  rw [← directSumPermutationBasis_apply F q n r ⟨lam, d⟩,
    tensorSpaceEquivDirectSumPermutationLinear, Module.Basis.equiv_symm,
    Module.Basis.equiv_apply, Finsupp.coe_basisSingleOne,
    wordEquivSigmaMinRightCosetRep_symm_apply]

private theorem tensorSpaceEquivLinear_symm_op_T_basis
    (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ) (j : Fin (r - 1))
    (lam : WeakComposition n r)
    (d : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d}) :
    (tensorSpaceEquivDirectSumPermutationLinear F q n r).symm
      (op (T q j) • DirectSum.of (fun nu ↦ rightPermutationModule F q nu) lam
        (rightPermutationModuleBasis F q lam d)) =
      op (T q j) • (tensorSpaceEquivDirectSumPermutationLinear F q n r).symm
        (DirectSum.of (fun nu ↦ rightPermutationModule F q nu) lam
          (rightPermutationModuleBasis F q lam d)) := by
  set Φ := (tensorSpaceEquivDirectSumPermutationLinear F q n r).symm
  rw [tensorSpaceEquivLinear_symm_of_basis F q n r lam d, op_T_smul_tensorSpace, jimbo_T,
    KnotTheory.jimboGenerator_single_one, directSum_of_smul]
  set w : Fin r → Fin n := youngBlock lam ∘ d.1
  set x := BraidGroup.strand j
  set y := BraidGroup.strandSucc j
  rcases lt_trichotomy (w x) (w y) with hlt | heq | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa [w, x, y] using h) hlt.ne),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt (by simpa [w, x, y] using h))]
    have hd_asc : ¬ (permCoxeterSystem r).IsRightDescent d.1 j := by
      rw [isRightDescent_permCoxeterSystem_iff, not_lt]
      exact not_lt.mp fun h ↦ hlt.not_ge (monotone_youngBlock lam h.le)
    have hmin := isMinimalRightCosetRep_mul_simple_of_lt lam d.2 j hlt
    rw [rightPermutationModuleBasis_op_smul_T_of_ascent F q lam d j hd_asc hmin,
      tensorSpaceEquivLinear_symm_of_basis]
    congr 1
    ext z
    simp [w, x, y, permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simpa [w, x, y] using heq) h)]
    have hnot_min := not_isMinimalRightCosetRep_mul_simple_of_eq lam d.2 j heq
    rw [rightPermutationModuleBasis_op_smul_T_of_not_minimal F q lam d j hnot_min,
      ← directSum_of_smul, map_smul, tensorSpaceEquivLinear_symm_of_basis]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa [w, x, y] using h) hgt.ne'),
      ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa [w, x, y] using h) hgt.not_gt)]
    have hd_desc : (permCoxeterSystem r).IsRightDescent d.1 j := by
      rw [isRightDescent_permCoxeterSystem_iff]
      exact not_le.mp fun h ↦ hgt.not_ge (monotone_youngBlock lam h)
    rw [rightPermutationModuleBasis_op_smul_T_of_descent F q lam d j hd_desc,
      map_add (DirectSum.of _ lam), ← directSum_of_smul, map_add, map_smul,
      tensorSpaceEquivLinear_symm_of_basis, tensorSpaceEquivLinear_symm_of_basis, add_comm]
    congr 2
    ext z
    simp [w, x, y, permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]

/-- Canonical `(TypeAHeckeAlgebra F q r)ᵐᵒᵖ`-linear isomorphism identifying the `q`-tensor
space `(Fin r → Fin n) →₀ F` with `⨁ lam : WeakComposition n r, rightPermutationModule F q lam`. -/
noncomputable def tensorSpaceEquivDirectSumPermutation
    (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ) :
    ((Fin r → Fin n) →₀ F) ≃ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      ⨁ lam : WeakComposition n r, rightPermutationModule F q lam := by
  let Φ := (tensorSpaceEquivDirectSumPermutationLinear F q n r).symm
  have hT : ∀ (j : Fin (r - 1))
      (v : ⨁ lam : WeakComposition n r, rightPermutationModule F q lam),
      Φ (op (T q j) • v) = op (T q j) • Φ v := by
    intro j v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of lam u =>
      classical
      let M : WeakComposition n r → Type _ := fun nu ↦ rightPermutationModule F q nu
      have hsmul2 : ∀ (c : F) (x : M lam),
          c • DirectSum.of M lam x = DirectSum.of M lam (c • x) :=
        fun c x ↦ ((DirectSum.lof F _ M lam).map_smul c x).symm
      rw [← (rightPermutationModuleBasis F q lam).sum_repr u,
        map_sum (DirectSum.of M lam), Finset.smul_sum, map_sum Φ, map_sum Φ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← hsmul2, smul_comm (op (T q j)), map_smul Φ,
        tensorSpaceEquivLinear_symm_op_T_basis, smul_comm _ (op (T q j)), ← map_smul Φ, hsmul2]
    | add v₁ v₂ ih₁ ih₂ =>
      rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]
  have hLinear : ∀ (a : (TypeAHeckeAlgebra F q r)ᵐᵒᵖ)
      (v : ⨁ lam : WeakComposition n r, rightPermutationModule F q lam),
      Φ (a • v) = a • Φ v := by
    intro a v
    obtain ⟨h, rfl⟩ := MulOpposite.op_surjective a
    have hh : h ∈ Algebra.adjoin F (Set.range (T (R := F) (n := r) q)) := by
      rw [adjoin_range_T]; trivial
    induction hh using Algebra.adjoin_induction generalizing v with
    | mem _ hx => obtain ⟨j, rfl⟩ := hx; exact hT j v
    | algebraMap c =>
      have hop : op (algebraMap F (TypeAHeckeAlgebra F q r) c) =
          algebraMap F (TypeAHeckeAlgebra F q r)ᵐᵒᵖ c := rfl
      rw [hop, algebraMap_smul, algebraMap_smul, map_smul]
    | add h₁ h₂ _ _ ih₁ ih₂ => rw [op_add, add_smul, add_smul, map_add, ih₁, ih₂]
    | mul h₁ h₂ _ _ ih₁ ih₂ => rw [op_mul, mul_smul, mul_smul, ih₂, ih₁]
  exact
    ({ toAddEquiv := Φ.toAddEquiv
       map_smul' := hLinear } :
      (⨁ lam : WeakComposition n r, rightPermutationModule F q lam) ≃ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
        ((Fin r → Fin n) →₀ F)).symm

@[simp]
theorem tensorSpaceEquivDirectSumPermutation_single_one
    (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ)
    (lam : WeakComposition n r)
    (d : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d}) :
    tensorSpaceEquivDirectSumPermutation F q n r (Finsupp.single (youngBlock lam ∘ d.1) 1) =
      DirectSum.of (fun nu ↦ rightPermutationModule F q nu) lam
        (rightPermutationModuleBasis F q lam d) := by
  unfold tensorSpaceEquivDirectSumPermutation
  rw [LinearEquiv.symm_apply_eq]
  exact (tensorSpaceEquivLinear_symm_of_basis F q n r lam d).symm

@[simp]
theorem tensorSpaceEquivDirectSumPermutation_symm_of_basis
    (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ)
    (lam : WeakComposition n r)
    (d : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d}) :
    (tensorSpaceEquivDirectSumPermutation F q n r).symm
      (DirectSum.of (fun nu ↦ rightPermutationModule F q nu) lam
        (rightPermutationModuleBasis F q lam d)) =
      Finsupp.single (youngBlock lam ∘ d.1) 1 := by
  rw [← tensorSpaceEquivDirectSumPermutation_single_one, LinearEquiv.symm_apply_apply]

/-- For any word `w : Fin r → Fin n`, `tensorSpaceEquivDirectSumPermutation` maps
`Finsupp.single w 1` into the `wordWeight w`-summand. -/
theorem tensorSpaceEquivDirectSumPermutation_single_mem_summand
    (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ} (w : Fin r → Fin n) :
    ∃ u : rightPermutationModule F q (wordWeight w),
      tensorSpaceEquivDirectSumPermutation F q n r (Finsupp.single w 1) =
        DirectSum.of (fun nu ↦ rightPermutationModule F q nu) (wordWeight w) u := by
  rcases h : wordEquivSigmaMinRightCosetRep n r w with ⟨lam, d⟩
  have hw : youngBlock lam ∘ d.1 = w :=
    calc youngBlock lam ∘ d.1
        = (wordEquivSigmaMinRightCosetRep n r).symm ⟨lam, d⟩ :=
          (wordEquivSigmaMinRightCosetRep_symm_apply n r ⟨lam, d⟩).symm
      _ = (wordEquivSigmaMinRightCosetRep n r).symm (wordEquivSigmaMinRightCosetRep n r w) := by
          rw [h]
      _ = w := (wordEquivSigmaMinRightCosetRep n r).left_inv w
  have hwt : lam = wordWeight w := by
    rw [← wordEquivSigmaMinRightCosetRep_fst n r w, h]
  refine ⟨hwt ▸ rightPermutationModuleBasis F q lam d, ?_⟩
  conv_lhs => rw [← hw, tensorSpaceEquivDirectSumPermutation_single_one]
  subst hwt
  rfl

end TensorSpaceDecomposition

end HeckeAlgebra
