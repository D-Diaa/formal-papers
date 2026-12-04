/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameEdgeDeterminant

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean

/-!
# Parahoric `edgeDet = 1` Vanishing and Natural Residue Surjection onto `K₂(D) / im(K₂(C))`

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the vanishing of `edgeClass` on `edgeDet = 1` stabilizers and the canonical natural surjection
`residueToQuot P : Additive (kv F₀ v)ˣ →+ localSplitQuot P` for every `LocalSplitPair F₀ v`:

1. **Parabolic Commutator Decomposition and `edgeDet = 1` Vanishing**: kills every `edgeDet = 1`
   stabilizer class via block upper-triangular decomposition over `kv F₀ v`, handling `d = 2` via
   the `2`-simplex `(L^{(m,0)}, L^{(m,2)}, L^{(m,3)})` (`edgeClass_eq_zero_of_edgeDet_eq_one`).
2. **Steinberg Diagonal Lifts and Canonical Residue Surjection (`residueToQuot`)**: constructs
   explicit `2 × 2` Steinberg lifts `diagLift`, collapses all `(m, d)` edge classes to `(0, 1)`,
   and proves surjectivity and functoriality (`residueToQuot_surjective`,
   `localSplitQuotMap_residueToQuot`).
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameBarStaircase
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameAvoidStabilize
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameOrbitAcyclicity
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameSteinitzStaircase
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameEdgeDeterminant
open scoped BigOperators commutatorElement NumberField
open scoped PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding
open scoped PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameEdgeDeterminant

namespace PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameParahoricResidue

/-! ### 1. Parabolic Commutator Decomposition and `edgeDet = 1` Vanishing -/

section ParahoricKill

attribute [local instance] SimpGSet.instAct

variable {F₀ : Type} [Field F₀] [NumberField F₀] {v : HeightOneSpectrum (𝓞 F₀)}
private def reindexEquivGL {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommRing R] (e : α ≃ β) : GL α R ≃* GL β R :=
  Units.mapEquiv
    { toFun := Matrix.reindex e e
      invFun := Matrix.reindex e.symm e.symm
      left_inv := fun M ↦ by ext i j; simp [Matrix.reindex_apply]
      right_inv := fun M ↦ by ext i j; simp [Matrix.reindex_apply]
      map_mul' := fun M N ↦ by
        rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
          ← Matrix.submatrix_mul_equiv M N e.symm e.symm e.symm] }

private lemma coe_reindexEquivGL_apply {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [CommRing R] (e : α ≃ β) (u : GL α R) (i j : β) :
    (reindexEquivGL e u).1 i j = u.1 (e.symm i) (e.symm j) := rfl

private lemma actEdge_canonPair_eq {g : TauCeti.StableGeneralLinearGroup F₀} {m : ℤ} {a b : ℕ}
    {hab : a ≤ b} (h0 : g • canonLat F₀ v m a = canonLat F₀ v m a)
    (h1 : g • canonLat F₀ v m b = canonLat F₀ v m b) :
    actEdge F₀ v g (canonPair F₀ v m a b hab) = canonPair F₀ v m a b hab := by
  apply Subtype.ext; apply OrderHom.ext; funext i; rw [actEdge_apply]
  fin_cases i
  · simpa only [Fin.zero_eta, canonPair_zero] using h0
  · simpa only [Fin.mk_one, canonPair_one] using h1

private lemma actEdge_buildingFace_eq {g : TauCeti.StableGeneralLinearGroup F₀}
    {σ : BuildingSimplex F₀ v 2} (hσ : ∀ i : Fin 3, g • σ.1 i = σ.1 i) (k : Fin 3) :
    actEdge F₀ v g (buildingFace F₀ v 1 k σ) = buildingFace F₀ v 1 k σ :=
  Subtype.ext (OrderHom.ext _ _ (funext fun l ↦ (actEdge_apply F₀ v g _ l).trans (hσ _)))

private lemma steinitzBack_fix_edge (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd : d < N) (a : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)
    (ha : P.elemDToGL (elemCDMap P a) • canonLat F₀ v 0 d = canonLat F₀ v 0 d) :
    actEdge F₀ v (P.elemDToGL ((steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N a) *
      steinitzConj P m N hN)) (canonEdge F₀ v m d) = canonEdge F₀ v m d :=
  actEdge_canonPair_eq (steinitzConj_backward_canonLat_zero P m hN a)
    (steinitzConj_backward_canonLat P m hN hd a ha)

private def parabEquiv (d M : ℕ) (hdM : d + 1 ≤ M) : Fin d ⊕ Fin (M - d) ≃ Fin M where
  toFun
    | Sum.inl i => ⟨i.1 + 1, by omega⟩
    | Sum.inr j => if j.1 = 0 then ⟨0, by omega⟩ else ⟨d + j.1, by omega⟩
  invFun k :=
    if h0 : k.1 = 0 then Sum.inr ⟨0, by omega⟩
    else if hd : k.1 ≤ d then Sum.inl ⟨k.1 - 1, by omega⟩
    else Sum.inr ⟨k.1 - d, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp only [show i.1 + 1 ≤ d by omega, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, add_tsub_cancel_right, Fin.eta]
    | inr j =>
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceIte, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext hj.symm)
      · simp only [hj, show ¬ d + j.1 ≤ d by omega, show d + j.1 ≠ 0 by omega,
          ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  right_inv k := by
    by_cases h0 : k.1 = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte]; exact Fin.ext h0.symm
    · by_cases hd : k.1 ≤ d
      · simp only [h0, hd, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      · simp only [h0, hd, show k.1 - d ≠ 0 by omega, ↓reduceDIte, ↓reduceIte]
        exact Fin.ext (by dsimp; omega)

private lemma transvection_comm_upper {R : Type*} [CommRing R] {M : ℕ} {p r q : Fin M}
    (hpr : p ≠ r) (hrq : r ≠ q) (hpq : p ≠ q) (c : R) :
    ⁅TauCeti.transvectionUnit hpr c, TauCeti.transvectionUnit hrq (1 : R)⁆ =
      TauCeti.transvectionUnit hpq c := by
  have hinv : ∀ {a b : Fin M} (hab : a ≠ b) (s : R),
      (TauCeti.transvectionUnit hab s)⁻¹ = TauCeti.transvectionUnit hab (-s) := fun hab s ↦ by
    apply inv_eq_of_mul_eq_one_right; apply Units.ext
    simp only [Units.val_mul, Units.val_one, TauCeti.coe_transvectionUnit_eq_one_add_single,
      add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hab.symm _, add_zero]
    rw [add_assoc, ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]
  apply Units.ext
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, hinv, hinv]
  simp only [TauCeti.coe_transvectionUnit_eq_one_add_single]
  have h1 : Matrix.single p r c * Matrix.single r q (1 : R) = Matrix.single p q c := by
    simp [Matrix.single_mul_single_same]
  have h2 : Matrix.single p r c * Matrix.single p r (-c) = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ hpr.symm _
  have h3 : Matrix.single r q (1 : R) * Matrix.single p r (-c) = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ hpq.symm _
  have h4 : Matrix.single p q c * Matrix.single p r (-c) = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ hpq.symm _
  have h5 : Matrix.single r q (1 : R) * Matrix.single r q (-1 : R) = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ hrq.symm _
  have h6 : Matrix.single p q c * Matrix.single r q (-1 : R) = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ hrq.symm _
  have hadd : ∀ {a b : Fin M} (x y : R),
      Matrix.single a b x + Matrix.single a b y = Matrix.single a b (x + y) := fun {a b} x y ↦
    (Matrix.single_add a b x y).symm
  have hleft : (1 + Matrix.single p r c) * (1 + Matrix.single r q (1 : R)) *
      (1 + Matrix.single p r (-c)) =
      1 + Matrix.single r q 1 + Matrix.single p q c := by
    simp only [add_mul, mul_add, one_mul, mul_one, h1, h2, h3, h4, add_zero]
    have hre : 1 + Matrix.single p r c + (Matrix.single r q 1 + Matrix.single p q c) +
        Matrix.single p r (-c) =
        1 + Matrix.single r q 1 + Matrix.single p q c +
          (Matrix.single p r c + Matrix.single p r (-c)) := by abel
    rw [hre, hadd, add_neg_cancel, Matrix.single_zero, add_zero]
  rw [hleft]
  simp only [add_mul, mul_add, one_mul, mul_one, h5, h6, add_zero]
  have hre2 : 1 + Matrix.single r q 1 + Matrix.single p q c + Matrix.single r q (-1 : R) =
      1 + Matrix.single p q c + (Matrix.single r q 1 + Matrix.single r q (-1 : R)) := by abel
  rw [hre2, hadd, add_neg_cancel, Matrix.single_zero, add_zero]

private lemma parabolic_block_decomp (P : LocalSplitPair F₀ v) {d M : ℕ} (hdM : d + 4 ≤ M)
    (h : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)
    (u : GL (Fin M) P.C) (hu : h.1 = TauCeti.StableGeneralLinearGroup.of P.C M u)
    (hh_fix : actEdge F₀ v (P.elemDToGL (elemCDMap P h)) (canonEdge F₀ v 0 d) =
      canonEdge F₀ v 0 d)
    (hdet : edgeDet F₀ v (canonEdge F₀ v 0 d) (P.elemDToGL (elemCDMap P h)) hh_fix = 1) :
    let eP : Fin d ⊕ Fin (M - d) ≃ Fin M := parabEquiv d M (by omega)
    let A : GL (Fin M) (kv F₀ v) := Units.map (P.piC.mapMatrix (m := Fin M)).toMonoidHom u
    let B : Matrix (Fin d) (Fin d) (kv F₀ v) := fun i j ↦ A.1 (eP (Sum.inl i)) (eP (Sum.inl j))
    let C : Matrix (Fin d) (Fin (M - d)) (kv F₀ v) :=
      fun i j ↦ A.1 (eP (Sum.inl i)) (eP (Sum.inr j))
    let D : Matrix (Fin (M - d)) (Fin (M - d)) (kv F₀ v) :=
      fun i j ↦ A.1 (eP (Sum.inr i)) (eP (Sum.inr j))
    Matrix.reindex eP.symm eP.symm A.1 = Matrix.fromBlocks B C 0 D ∧ B.det = 1 ∧ D.det = 1 := by
  intro eP A B C D
  have hA_det : Matrix.GeneralLinearGroup.det A = 1 := by
    have hdetF :
        PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det F₀
          (P.elemDToGL (elemCDMap P h)) = 1 :=
      P.elemDToGL_det (elemCDMap P h)
    have hu_det : u.1.det = 1 := by
      apply Subtype.ext
      have h1 :
          PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det F₀
              (P.elemDToGL (elemCDMap P h)) =
            Units.map P.C.subtype.toMonoidHom (Matrix.GeneralLinearGroup.det u) := by
        rw [elemDToGL_elemCDMap, hu, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of,
          PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of]
        apply Units.ext; change (P.C.subtype.mapMatrix u.1).det = P.C.subtype u.1.det
        exact (RingHom.map_det P.C.subtype u.1).symm
      rw [hdetF] at h1; exact (congrArg Units.val h1).symm
    apply Units.ext; change (P.piC.mapMatrix u.1).det = 1
    rw [← RingHom.map_det, hu_det, map_one]
  have hgl : P.elemDToGL (elemCDMap P h) = TauCeti.StableGeneralLinearGroup.of F₀ M
      (Units.map (P.C.subtype.mapMatrix (m := Fin M)).toMonoidHom u) := by
    rw [elemDToGL_elemCDMap, hu, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
  have hbot0 : ∀ (j : Fin (M - d)) (i : Fin d), A.1 (eP (Sum.inr j)) (eP (Sum.inl i)) = 0 := by
    intro j i
    change P.piC (u.1 (eP (Sum.inr j)) (eP (Sum.inl i))) = 0
    rw [P.piC_eq_zero_iff]
    have hbasis : (canonPairBasisVec F₀ v 0 0 d (Nat.zero_le d) i).1 =
        Finsupp.single (1 + i.1) (unifF F₀ v)⁻¹ := by
      change Finsupp.single (0 + 1 + i.1) (unifF F₀ v)⁻¹ = _; simp
    have hact_mem : stableGLToAut F₀ (P.elemDToGL (elemCDMap P h))
        (Finsupp.single (1 + i.1) (unifF F₀ v)⁻¹) ∈ (canonLat F₀ v 0 d).1 := by
      have h1 := mapLat_apply_mem (P.elemDToGL (elemCDMap P h))
        (hbasis ▸ (canonPairBasisVec F₀ v 0 0 d (Nat.zero_le d) i).2)
      have hh1 : P.elemDToGL (elemCDMap P h) • canonLat F₀ v 0 d = canonLat F₀ v 0 d :=
        (actEdge_apply F₀ v _ _ 1).symm.trans
          (congrArg (fun σ : BuildingSimplex F₀ v 1 ↦ σ.1 1) hh_fix)
      rw [← smul_rvLattice_val] at h1; exact (congrArg Subtype.val hh1) ▸ h1
    have hent : stableGLToAut F₀ (P.elemDToGL (elemCDMap P h))
        (Finsupp.single (1 + i.1) (unifF F₀ v)⁻¹) (eP (Sum.inr j)).1 =
        (u.1 (eP (Sum.inr j)) (eP (Sum.inl i)) : F₀) * (unifF F₀ v)⁻¹ := by
      rw [hgl, stableGLToAut_of_apply_lt F₀ M _ _ (eP (Sum.inr j)).isLt,
        Finset.sum_eq_single (eP (Sum.inl i))]
      · have he1 : (eP (Sum.inl i)).1 = 1 + i.1 := by simp [eP, parabEquiv]; omega
        rw [he1, Finsupp.single_eq_same]; rfl
      · intro l _ hl
        have he1 : (eP (Sum.inl i)).1 = 1 + i.1 := by simp [eP, parabEquiv]; omega
        rw [← he1, Finsupp.single_eq_of_ne (Fin.val_injective.ne hl), mul_zero]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    have hval1 : v.valuation F₀ ((u.1 (eP (Sum.inr j)) (eP (Sum.inl i)) : F₀) *
        (unifF F₀ v)⁻¹) ≤ 1 := by
      rw [← hent]
      have hmc := (mem_canonLat_iff F₀ v 0 d _).mp hact_mem
      by_cases hj0 : j.1 = 0
      · have hej0 : (eP (Sum.inr j)).1 = 0 := by simp [eP, parabEquiv, hj0]
        rw [hej0]; exact hmc.1
      · have hej1 : (eP (Sum.inr j)).1 = d + j.1 := by simp [eP, parabEquiv, hj0]
        rw [hej1]; exact hmc.2.2 (d + j.1) (by omega)
    rw [map_mul, map_inv₀, val_unifF F₀ v, ← WithZero.exp_neg, neg_neg] at hval1
    calc v.valuation F₀ (u.1 (eP (Sum.inr j)) (eP (Sum.inl i)) : F₀)
        = (v.valuation F₀ (u.1 (eP (Sum.inr j)) (eP (Sum.inl i)) : F₀) * WithZero.exp (1 : ℤ)) *
            WithZero.exp (-1 : ℤ) := by
          rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel]; exact (mul_one _).symm
      _ ≤ 1 * WithZero.exp (-1 : ℤ) := mul_le_mul' hval1 le_rfl
      _ < 1 := by rw [one_mul]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hB_det : B.det = 1 := by
    have heq := edgeDet_canonPair_eq_matrix_det F₀ v 0 0 d (Nat.zero_le d)
      (P.elemDToGL (elemCDMap P h)) hh_fix B fun i j ↦ by
        rw [edgeAut_mk, canonPairEquiv_mk]
        have hent : stableGLToAut F₀ (P.elemDToGL (elemCDMap P h))
            (canonPairBasisVec F₀ v 0 0 d (Nat.zero_le d) j).1 (0 + 1 + i.1) =
            (u.1 (eP (Sum.inl i)) (eP (Sum.inl j)) : F₀) * (unifF F₀ v)⁻¹ := by
          rw [hgl, stableGLToAut_of_apply_lt F₀ M _ _ (by have := i.isLt; omega),
            Finset.sum_eq_single (eP (Sum.inl j))]
          · have hej : (eP (Sum.inl j)).1 = 0 + 1 + j.1 := by simp [eP, parabEquiv]; omega
            have hei : (⟨0 + 1 + i.1, by have := i.isLt; omega⟩ : Fin M) = eP (Sum.inl i) :=
              Fin.ext (by simp [eP, parabEquiv]; omega)
            rw [hei, hej]; change _ * Finsupp.single (0 + 1 + j.1) (unifF F₀ v)⁻¹ (0 + 1 + j.1) = _
            rw [Finsupp.single_eq_same]; rfl
          · intro l _ hl
            have hej : (eP (Sum.inl j)).1 = 0 + 1 + j.1 := by simp [eP, parabEquiv]; omega
            change _ * Finsupp.single (0 + 1 + j.1) (unifF F₀ v)⁻¹ l.1 = 0
            rw [← hej, Finsupp.single_eq_of_ne (Fin.val_injective.ne hl), mul_zero]
          · intro h'; exact False.elim (h' (Finset.mem_univ _))
        exact congrArg (rvResidue F₀ v) (Subtype.ext (by
          change unifF F₀ v * stableGLToAut F₀ (P.elemDToGL (elemCDMap P h))
            (canonPairBasisVec F₀ v 0 0 d (Nat.zero_le d) j).1 (0 + 1 + i.1) = _
          rw [hent, mul_comm _ (unifF F₀ v)⁻¹, ← mul_assoc, mul_inv_cancel₀ (unifF_ne_zero F₀ v),
            one_mul]; rfl))
    rw [hdet, Units.val_one] at heq; exact heq.symm
  have hA_blk : Matrix.reindex eP.symm eP.symm A.1 = Matrix.fromBlocks B C 0 D := by
    ext x y; cases x <;> cases y <;>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, B, C, D, hbot0] <;> rfl
  have hD_det : D.det = 1 := by
    have h1 : (Matrix.reindex eP.symm eP.symm A.1).det = 1 := by
      rw [Matrix.det_reindex_self, ← Matrix.GeneralLinearGroup.val_det_apply, hA_det, Units.val_one]
    rw [hA_blk, Matrix.det_fromBlocks_zero₂₁, hB_det, one_mul] at h1; exact h1
  exact ⟨hA_blk, hB_det, hD_det⟩

private def steinitzBackHom (P : LocalSplitPair F₀ v) (m : ℤ) {N : ℕ} (hN : 4 ≤ N) :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C →*
      TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D :=
  ((MulAut.conj (steinitzConj P m N hN)⁻¹).toMonoidHom.comp (elemCDMap P)).comp (avoidElem P.C N)

private lemma steinitzBackHom_apply (P : LocalSplitPair F₀ v) (m : ℤ) {N : ℕ} (hN : 4 ≤ N)
    (a : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C) :
    steinitzBackHom P m hN a =
      (steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N a) * steinitzConj P m N hN := by
  change (steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N a) *
    ((steinitzConj P m N hN)⁻¹)⁻¹ = _
  rw [inv_inv]

private lemma edgeClass_eq_of_eq (P : LocalSplitPair F₀ v) (e : BuildingSimplex F₀ v 1)
    {g₁ g₂ : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D} (hg : g₁ = g₂)
    (h₁ : actEdge F₀ v (P.elemDToGL g₁) e = e) (h₂ : actEdge F₀ v (P.elemDToGL g₂) e = e) :
    edgeClass P g₁ e h₁ = edgeClass P g₂ e h₂ := by
  subst hg; rfl

private lemma steinitzBackHom_fixes_edge (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd : d < N) (a : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)
    (ha : P.elemDToGL (elemCDMap P a) • canonLat F₀ v 0 d = canonLat F₀ v 0 d) :
    actEdge F₀ v (P.elemDToGL (steinitzBackHom P m hN a)) (canonEdge F₀ v m d) =
      canonEdge F₀ v m d := by
  rw [steinitzBackHom_apply]; exact steinitzBack_fix_edge P m hN hd a ha

private def parabolicStabLift (P : LocalSplitPair F₀ v) (d M : ℕ) :
    Subgroup (GL (Fin M) (kv F₀ v)) where
  carrier := {X | ∃ a : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C,
    P.elemDToGL (elemCDMap P a) • canonLat F₀ v 0 d = canonLat F₀ v 0 d ∧
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC a.1 =
      TauCeti.StableGeneralLinearGroup.of (kv F₀ v) M X}
  one_mem' := ⟨1, by rw [map_one, map_one, one_smul], by rw [Subgroup.coe_one, map_one, map_one]⟩
  mul_mem' := fun {X Y} ⟨a, ha, hXa⟩ ⟨b, hb, hYb⟩ ↦
    ⟨a * b, by rw [map_mul, map_mul, mul_smul, hb, ha],
      by rw [Subgroup.coe_mul, map_mul, hXa, hYb, map_mul]⟩
  inv_mem' := fun {X} ⟨a, ha, hXa⟩ ↦
    ⟨a⁻¹, by rw [map_inv, map_inv, inv_smul_eq_iff, ha],
      by rw [Subgroup.coe_inv, map_inv, hXa, map_inv]⟩

private def parabolicLiftGood (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd : d < N) (M : ℕ) : Subgroup (GL (Fin M) (kv F₀ v)) where
  carrier := {X | ∃ a : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C,
    ∃ (ha : P.elemDToGL (elemCDMap P a) • canonLat F₀ v 0 d = canonLat F₀ v 0 d),
    edgeClass P (steinitzBackHom P m hN a) (canonEdge F₀ v m d)
      (steinitzBackHom_fixes_edge P m hN hd a ha) = 0 ∧
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC a.1 =
      TauCeti.StableGeneralLinearGroup.of (kv F₀ v) M X}
  one_mem' := ⟨1, by rw [map_one, map_one, one_smul],
    (edgeClass_eq_of_eq P (canonEdge F₀ v m d) (map_one (steinitzBackHom P m hN)) _
      (by rw [map_one, actEdge_one])).trans (edgeClass_one P _),
    by rw [Subgroup.coe_one, map_one, map_one]⟩
  mul_mem' := fun {X Y} ⟨a, ha, h0a, hXa⟩ ⟨b, hb, h0b, hYb⟩ ↦
    ⟨a * b, by rw [map_mul, map_mul, mul_smul, hb, ha],
      (edgeClass_eq_of_eq P (canonEdge F₀ v m d) (map_mul (steinitzBackHom P m hN) a b) _
        (by rw [map_mul, actEdge_mul, steinitzBackHom_fixes_edge P m hN hd b hb,
          steinitzBackHom_fixes_edge P m hN hd a ha])).trans
        ((edgeClass_mul P (canonEdge F₀ v m d) (steinitzBackHom_fixes_edge P m hN hd a ha)
          (steinitzBackHom_fixes_edge P m hN hd b hb)).trans
          ((congrArg₂ (· + ·) h0a h0b).trans (add_zero 0))),
      by rw [Subgroup.coe_mul, map_mul, hXa, hYb, map_mul]⟩
  inv_mem' := fun {X} ⟨a, ha, h0a, hXa⟩ ↦
    ⟨a⁻¹, by rw [map_inv, map_inv, inv_smul_eq_iff, ha],
      (edgeClass_eq_of_eq P (canonEdge F₀ v m d) (map_inv (steinitzBackHom P m hN) a) _
        (by
          rw [map_inv]
          exact actEdge_inv_of_fix F₀ v (steinitzBackHom_fixes_edge P m hN hd a ha))).trans
        ((edgeClass_inv P (canonEdge F₀ v m d) (steinitzBackHom_fixes_edge P m hN hd a ha)).trans
          ((congrArg Neg.neg h0a).trans neg_zero)),
      by rw [Subgroup.coe_inv, map_inv, hXa, map_inv]⟩

private lemma parabolicComm_le_liftGood (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd : d < N) (M : ℕ) :
    ⁅parabolicStabLift P d M, parabolicStabLift P d M⁆ ≤ parabolicLiftGood P m hN hd M := by
  rw [Subgroup.commutator_le]
  rintro X ⟨a, ha, hXa⟩ Y ⟨b, hb, hYb⟩
  have hcomm_fix : P.elemDToGL (elemCDMap P ⁅a, b⁆) • canonLat F₀ v 0 d = canonLat F₀ v 0 d := by
    let ψ := P.elemDToGL.comp (elemCDMap P)
    have ha_ψ : ψ a • canonLat F₀ v 0 d = canonLat F₀ v 0 d := ha
    have hb_ψ : ψ b • canonLat F₀ v 0 d = canonLat F₀ v 0 d := hb
    have ha' : (ψ a)⁻¹ • canonLat F₀ v 0 d = canonLat F₀ v 0 d := inv_smul_eq_iff.mpr ha_ψ.symm
    have hb' : (ψ b)⁻¹ • canonLat F₀ v 0 d = canonLat F₀ v 0 d := inv_smul_eq_iff.mpr hb_ψ.symm
    change ψ ⁅a, b⁆ • canonLat F₀ v 0 d = canonLat F₀ v 0 d
    rw [commutatorElement_def, map_mul ψ, map_mul ψ, map_mul ψ, map_inv ψ, map_inv ψ,
      mul_smul, mul_smul, mul_smul, hb', ha', hb_ψ, ha_ψ]
  have hcomm_map : PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC ⁅a, b⁆.1 =
      TauCeti.StableGeneralLinearGroup.of (kv F₀ v) M ⁅X, Y⁆ := by
    let π := (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC).comp
      (TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C).subtype
    change π ⁅a, b⁆ = _
    rw [map_commutatorElement π, map_commutatorElement (TauCeti.StableGeneralLinearGroup.of _ M)]
    exact congrArg₂ (fun x y ↦ ⁅x, y⁆) hXa hYb
  exact ⟨⁅a, b⁆, hcomm_fix,
    (edgeClass_eq_of_eq P (canonEdge F₀ v m d)
      (map_commutatorElement (steinitzBackHom P m hN) a b) _ _).trans
      (edgeClass_commutator P (canonEdge F₀ v m d)
        (steinitzBackHom_fixes_edge P m hN hd a ha)
        (steinitzBackHom_fixes_edge P m hN hd b hb)),
    hcomm_map⟩

private lemma parabolicTrans_mem_stabLift (P : LocalSplitPair F₀ v) {d M : ℕ}
    {p q : Fin M} (hpq : p ≠ q) (c : kv F₀ v)
    (hok : (1 ≤ p.1 ∧ p.1 ≤ d) ∨ (q.1 = 0 ∨ d < q.1)) :
    TauCeti.transvectionUnit hpq c ∈ parabolicStabLift P d M := by
  obtain ⟨t, ht⟩ := P.piC_surjective c
  refine ⟨elemCGen P (Fin.val_injective.ne hpq) t,
    elemCGen_fixes_canonLat P d (Fin.val_injective.ne hpq) t (hok.imp id Or.inl), ?_⟩
  rw [elemCGen_of_lt P p.isLt q.isLt (Fin.val_injective.ne hpq) t,
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
  congr 1; apply Units.ext; apply Matrix.ext; intro r s
  change P.piC ((TauCeti.transvectionUnit _ t).1 r s) = (TauCeti.transvectionUnit hpq c).1 r s
  simp only [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, map_add]
  split_ifs <;> simp [ht]

private lemma parabolicUpper_mem_liftGood (P : LocalSplitPair F₀ v) (m : ℤ) {d N M : ℕ}
    (hN : 4 ≤ N) (hd : d < N) (hdM : d + 4 ≤ M)
    (E : Matrix (Fin d) (Fin (M - d)) (kv F₀ v)) :
    let eP : Fin d ⊕ Fin (M - d) ≃ Fin M := parabEquiv d M (by omega)
    reindexEquivGL eP ⟨Matrix.fromBlocks 1 E 0 1, Matrix.fromBlocks 1 (-E) 0 1,
      by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩ ∈
        parabolicLiftGood P m hN hd M := by
  intro eP
  let U : GL (Fin M) (kv F₀ v) :=
    reindexEquivGL eP ⟨Matrix.fromBlocks 1 E 0 1, Matrix.fromBlocks 1 (-E) 0 1,
      by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
  have hsingle_good : ∀ (i : Fin d) (j : Fin (M - d)) (c : kv F₀ v),
      TauCeti.transvectionUnit (eP.injective.ne (show Sum.inl i ≠ Sum.inr j by rintro ⟨⟩)) c ∈
        parabolicLiftGood P m hN hd M := fun i j c ↦ by
    let r : Fin (M - d) := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hrj : r ≠ j := by
      dsimp only [r]; split_ifs with hj0
      · intro heq; have h1 : (1 : ℕ) = j.1 := congrArg Fin.val heq; omega
      · intro heq; exact hj0 (congrArg Fin.val heq).symm
    have hpr : eP (Sum.inl i) ≠ eP (Sum.inr r) := eP.injective.ne (by rintro ⟨⟩)
    have hrq : eP (Sum.inr r) ≠ eP (Sum.inr j) := eP.injective.ne (Sum.inr_injective.ne hrj)
    have hpq : eP (Sum.inl i) ≠ eP (Sum.inr j) := eP.injective.ne (by rintro ⟨⟩)
    rw [← transvection_comm_upper hpr hrq hpq c]
    exact parabolicComm_le_liftGood P m hN hd M (Subgroup.commutator_mem_commutator
      (parabolicTrans_mem_stabLift P hpr c (Or.inl (by
        have hi : (eP (Sum.inl i)).1 = i.1 + 1 := rfl
        rw [hi]; have := i.isLt; omega)))
      (parabolicTrans_mem_stabLift P hrq 1 (Or.inr (by
        by_cases hj0 : j.1 = 0
        · left; simp [eP, parabEquiv, hj0]
        · right; simp [eP, parabEquiv, hj0]; omega))))
  have hprod_eq : ∀ (S : Finset (Fin d × Fin (M - d))),
      ∃ X : GL (Fin M) (kv F₀ v), X ∈ parabolicLiftGood P m hN hd M ∧
        Matrix.reindex eP.symm eP.symm X.1 =
          Matrix.fromBlocks 1 (∑ p ∈ S, Matrix.single p.1 p.2 (E p.1 p.2)) 0 1 := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      exact ⟨1, one_mem _, by
        ext x y; cases x <;> cases y <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]⟩
    | @insert q S' hq ih =>
      obtain ⟨X', hX'_good, hX'_eq⟩ := ih
      let Tq := TauCeti.transvectionUnit
        (eP.injective.ne (show Sum.inl q.1 ≠ Sum.inr q.2 by rintro ⟨⟩)) (E q.1 q.2)
      have hTq_eq : Matrix.reindex eP.symm eP.symm Tq.1 =
          Matrix.fromBlocks 1 (Matrix.single q.1 q.2 (E q.1 q.2)) 0 1 := by
        ext x y; cases x <;> cases y <;>
          simp [Tq, Matrix.reindex_apply, Matrix.submatrix_apply,
            TauCeti.coe_transvectionUnit_eq_one_add_single,
            Matrix.one_apply, Matrix.single_apply]
      refine ⟨Tq * X', mul_mem (hsingle_good q.1 q.2 (E q.1 q.2)) hX'_good, ?_⟩
      rw [Units.val_mul, Matrix.reindex_apply,
        ← Matrix.submatrix_mul_equiv Tq.1 X'.1 eP.symm.symm eP.symm.symm eP.symm.symm,
        ← Matrix.reindex_apply, ← Matrix.reindex_apply, hTq_eq, hX'_eq,
        Matrix.fromBlocks_multiply]
      simp [Finset.sum_insert hq, add_comm]
  obtain ⟨X, hX_good, hX_eq⟩ := hprod_eq Finset.univ
  have hXU : X = U := by
    apply Units.ext
    have hre : Matrix.reindex eP.symm eP.symm X.1 = Matrix.reindex eP.symm eP.symm U.1 := by
      rw [hX_eq]
      have hU_re : Matrix.reindex eP.symm eP.symm U.1 = Matrix.fromBlocks 1 E 0 1 := by
        ext x y; simp [U, coe_reindexEquivGL_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hU_re]; congr 1
      ext i j; simp only [Matrix.sum_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single (i, j)]
      · simp
      · intro c _ hc
        split_ifs with h
        · exact absurd (Prod.ext h.1 h.2) hc
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (Matrix.reindex eP.symm eP.symm).injective hre
  change U ∈ parabolicLiftGood P m hN hd M
  rwa [← hXU]

private lemma parabolic_edgeClass_zero (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd1 : 1 ≤ d) (hd : d < N)
    (hB_gen : d = 2 → ∀ (i j : ℕ) (hij : i ≠ j)
      (hi : 1 ≤ i ∧ i ≤ 2), 1 ≤ j ∧ j ≤ 2 → ∀ (t : P.C),
      have hfixt : actEdge F₀ v (P.elemDToGL ((steinitzConj P m N hN)⁻¹ *
          elemCDMap P (avoidElem P.C N (elemCGen P hij t)) * steinitzConj P m N hN))
          (canonEdge F₀ v m 2) = canonEdge F₀ v m 2 :=
        steinitzBack_fix_edge P m hN (by omega) (elemCGen P hij t)
          (elemCGen_fixes_canonLat P 2 hij t (Or.inl hi))
      edgeClass P ((steinitzConj P m N hN)⁻¹ *
          elemCDMap P (avoidElem P.C N (elemCGen P hij t)) * steinitzConj P m N hN)
          (canonEdge F₀ v m 2) hfixt = 0)
    (h : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)
    (hh_fix : actEdge F₀ v (P.elemDToGL (elemCDMap P h)) (canonEdge F₀ v 0 d) =
      canonEdge F₀ v 0 d)
    (hdet : edgeDet F₀ v (canonEdge F₀ v 0 d) (P.elemDToGL (elemCDMap P h)) hh_fix = 1) :
    have hfix : actEdge F₀ v (P.elemDToGL ((steinitzConj P m N hN)⁻¹ *
        elemCDMap P (avoidElem P.C N h) * steinitzConj P m N hN))
        (canonEdge F₀ v m d) = canonEdge F₀ v m d :=
      steinitzBack_fix_edge P m hN hd h
        ((actEdge_apply F₀ v _ _ 1).symm.trans
          (congrArg (fun σ : BuildingSimplex F₀ v 1 ↦ σ.1 1) hh_fix))
    edgeClass P ((steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N h) *
        steinitzConj P m N hN) (canonEdge F₀ v m d) hfix = 0 := by
  intro hfix
  obtain ⟨n, u0, hu0⟩ := TauCeti.StableGeneralLinearGroup.exists_of h.1
  let M : ℕ := max (d + 4) n
  have hdM : d + 4 ≤ M := le_max_left (d + 4) n
  let u : GL (Fin M) P.C := TauCeti.stabilizeGL P.C (le_max_right (d + 4) n) u0
  have hu : h.1 = TauCeti.StableGeneralLinearGroup.of P.C M u := by
    rw [← hu0, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]
  let A : GL (Fin M) (kv F₀ v) := Units.map (P.piC.mapMatrix (m := Fin M)).toMonoidHom u
  let eP : Fin d ⊕ Fin (M - d) ≃ Fin M := parabEquiv d M (by omega)
  let B : Matrix (Fin d) (Fin d) (kv F₀ v) := fun i j ↦ A.1 (eP (Sum.inl i)) (eP (Sum.inl j))
  let C : Matrix (Fin d) (Fin (M - d)) (kv F₀ v) := fun i j ↦ A.1 (eP (Sum.inl i)) (eP (Sum.inr j))
  let D : Matrix (Fin (M - d)) (Fin (M - d)) (kv F₀ v) :=
    fun i j ↦ A.1 (eP (Sum.inr i)) (eP (Sum.inr j))
  obtain ⟨hA_blk, hB_det, hD_det⟩ := parabolic_block_decomp P hdM h u hu hh_fix hdet
  let Bgl : GL (Fin d) (kv F₀ v) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero B (by rw [hB_det]; exact one_ne_zero)
  let Dgl : GL (Fin (M - d)) (kv F₀ v) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero D (by rw [hD_det]; exact one_ne_zero)
  let embB : GL (Fin d) (kv F₀ v) →* GL (Fin M) (kv F₀ v) :=
    { toFun := fun X ↦
        reindexEquivGL eP ⟨Matrix.fromBlocks X.1 0 0 1, Matrix.fromBlocks X⁻¹.1 0 0 1,
          by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
      map_one' := by
        apply Units.ext; apply Matrix.ext; intro r s
        simp [coe_reindexEquivGL_apply, Matrix.one_apply]
      map_mul' := fun X Y ↦ by
        apply Units.ext; rw [← map_mul]; apply congrArg Units.val
        apply congrArg (reindexEquivGL eP); apply Units.ext; simp [Matrix.fromBlocks_multiply] }
  let embD : GL (Fin (M - d)) (kv F₀ v) →* GL (Fin M) (kv F₀ v) :=
    { toFun := fun X ↦
        reindexEquivGL eP ⟨Matrix.fromBlocks 1 0 0 X.1, Matrix.fromBlocks 1 0 0 X⁻¹.1,
          by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
      map_one' := by
        apply Units.ext; apply Matrix.ext; intro r s
        simp [coe_reindexEquivGL_apply, Matrix.one_apply]
      map_mul' := fun X Y ↦ by
        apply Units.ext; rw [← map_mul]; apply congrArg Units.val
        apply congrArg (reindexEquivGL eP); apply Units.ext; simp [Matrix.fromBlocks_multiply] }
  have hembD_trans : ∀ {a b : Fin (M - d)} (hab : a ≠ b) (c : kv F₀ v),
      embD (TauCeti.transvectionUnit hab c) =
        TauCeti.transvectionUnit (eP.injective.ne (Sum.inr_injective.ne hab)) c := by
    intro a b hab c
    apply Units.ext; apply Matrix.ext; intro r s
    obtain ⟨x, rfl⟩ := eP.surjective r; obtain ⟨y, rfl⟩ := eP.surjective s
    change Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) (kv F₀ v)) 0 0
      (TauCeti.transvectionUnit hab c).1 (eP.symm (eP x)) (eP.symm (eP y)) =
      (TauCeti.transvectionUnit _ c).1 (eP x) (eP y)
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single,
      TauCeti.coe_transvectionUnit_eq_one_add_single]
    cases x <;> cases y <;> simp [Matrix.one_apply, Matrix.single_apply]
  have hembB_trans : ∀ {a b : Fin d} (hab : a ≠ b) (c : kv F₀ v),
      embB (TauCeti.transvectionUnit hab c) =
        TauCeti.transvectionUnit (eP.injective.ne (Sum.inl_injective.ne hab)) c := by
    intro a b hab c
    apply Units.ext; apply Matrix.ext; intro r s
    obtain ⟨x, rfl⟩ := eP.surjective r; obtain ⟨y, rfl⟩ := eP.surjective s
    change Matrix.fromBlocks (TauCeti.transvectionUnit hab c).1 0 0
      (1 : Matrix (Fin (M - d)) (Fin (M - d)) (kv F₀ v)) (eP.symm (eP x)) (eP.symm (eP y)) =
      (TauCeti.transvectionUnit _ c).1 (eP x) (eP y)
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single,
      TauCeti.coe_transvectionUnit_eq_one_add_single]
    cases x <;> cases y <;> simp [Matrix.one_apply, Matrix.single_apply]
  have hD_good : embD Dgl ∈ parabolicLiftGood P m hN hd M := by
    have hDelem : Dgl ∈ TauCeti.elementarySubgroup (Fin (M - d)) (kv F₀ v) :=
      TauCeti.mem_elementarySubgroup_of_isLocalRing_of_det_eq_one
        (Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact hD_det))
    rw [← TauCeti.commutator_elementarySubgroup_self (n := Fin (M - d)) (A := kv F₀ v)
      (by rw [Fintype.card_fin]; omega)] at hDelem
    have hle : (TauCeti.elementarySubgroup (Fin (M - d)) (kv F₀ v)).map embD ≤
        parabolicStabLift P d M := by
      rw [Subgroup.map_le_iff_le_comap, TauCeti.elementarySubgroup_le_iff]
      intro a b hab c; rw [Subgroup.mem_comap, hembD_trans]
      refine parabolicTrans_mem_stabLift P _ c (Or.inr ?_)
      by_cases hb0 : b.1 = 0
      · left; simp [eP, parabEquiv, hb0]
      · right; simp [eP, parabEquiv, hb0]; omega
    have hmap_comm : ⁅TauCeti.elementarySubgroup (Fin (M - d)) (kv F₀ v),
        TauCeti.elementarySubgroup (Fin (M - d)) (kv F₀ v)⁆.map embD ≤
        parabolicLiftGood P m hN hd M := by
      rw [Subgroup.map_commutator]
      exact (Subgroup.commutator_mono hle hle).trans (parabolicComm_le_liftGood P m hN hd M)
    exact hmap_comm ⟨Dgl, hDelem, rfl⟩
  have hB_good : embB Bgl ∈ parabolicLiftGood P m hN hd M := by
    by_cases hd_one : d = 1
    · subst hd_one
      have hB1 : Bgl = 1 := Units.ext (Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Units.val_one, Matrix.one_apply_eq,
          show Bgl.1 0 0 = B 0 0 from rfl, ← Matrix.det_fin_one B]
        exact hB_det)
      rw [hB1, map_one]; exact one_mem _
    · have hBelem : Bgl ∈ TauCeti.elementarySubgroup (Fin d) (kv F₀ v) :=
        TauCeti.mem_elementarySubgroup_of_isLocalRing_of_det_eq_one
          (Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact hB_det))
      by_cases hd_two : d = 2
      · subst hd_two
        have hle : (TauCeti.elementarySubgroup (Fin 2) (kv F₀ v)).map embB ≤
            parabolicLiftGood P m hN hd M := by
          rw [Subgroup.map_le_iff_le_comap, TauCeti.elementarySubgroup_le_iff]
          intro a b hab c; rw [Subgroup.mem_comap, hembB_trans]
          obtain ⟨t, ht⟩ := P.piC_surjective c
          let p := eP (Sum.inl a); let q := eP (Sum.inl b)
          have hpq : p.1 ≠ q.1 := Fin.val_injective.ne (eP.injective.ne (Sum.inl_injective.ne hab))
          have hp12 : 1 ≤ p.1 ∧ p.1 ≤ 2 := by dsimp [p, eP, parabEquiv]; omega
          have hq12 : 1 ≤ q.1 ∧ q.1 ≤ 2 := by dsimp [q, eP, parabEquiv]; omega
          refine ⟨elemCGen P hpq t, elemCGen_fixes_canonLat P 2 hpq t (Or.inl hp12),
            (edgeClass_eq_of_eq P (canonEdge F₀ v m 2)
              (steinitzBackHom_apply P m hN (elemCGen P hpq t)) _ _).trans
              (hB_gen rfl p.1 q.1 hpq hp12 hq12 t), ?_⟩
          rw [elemCGen_of_lt P p.isLt q.isLt hpq t,
            PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
          congr 1; apply Units.ext; apply Matrix.ext; intro r s
          change P.piC ((TauCeti.transvectionUnit _ t).1 r s) =
            (TauCeti.transvectionUnit _ c).1 r s
          simp only [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
            Matrix.one_apply, Matrix.single_apply, map_add]
          split_ifs <;> simp [ht]
        exact hle ⟨Bgl, hBelem, rfl⟩
      · rw [← TauCeti.commutator_elementarySubgroup_self (n := Fin d) (A := kv F₀ v)
          (by rw [Fintype.card_fin]; omega)] at hBelem
        have hle : (TauCeti.elementarySubgroup (Fin d) (kv F₀ v)).map embB ≤
            parabolicStabLift P d M := by
          rw [Subgroup.map_le_iff_le_comap, TauCeti.elementarySubgroup_le_iff]
          intro a b hab c; rw [Subgroup.mem_comap, hembB_trans]
          refine parabolicTrans_mem_stabLift P _ c (Or.inl ?_)
          have ha : (eP (Sum.inl a)).1 = a.1 + 1 := rfl
          rw [ha]; have := a.isLt; omega
        have hmap_comm : ⁅TauCeti.elementarySubgroup (Fin d) (kv F₀ v),
            TauCeti.elementarySubgroup (Fin d) (kv F₀ v)⁆.map embB ≤
            parabolicLiftGood P m hN hd M := by
          rw [Subgroup.map_commutator]
          exact (Subgroup.commutator_mono hle hle).trans (parabolicComm_le_liftGood P m hN hd M)
        exact hmap_comm ⟨Bgl, hBelem, rfl⟩
  let E : Matrix (Fin d) (Fin (M - d)) (kv F₀ v) := Bgl⁻¹.1 * C
  let U : GL (Fin M) (kv F₀ v) :=
    reindexEquivGL eP ⟨Matrix.fromBlocks 1 E 0 1, Matrix.fromBlocks 1 (-E) 0 1,
      by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
  have hU_good : U ∈ parabolicLiftGood P m hN hd M := parabolicUpper_mem_liftGood P m hN hd hdM E
  have hA_fac : A = embB Bgl * embD Dgl * U := by
    apply Units.ext; apply (Matrix.reindex eP.symm eP.symm).injective
    rw [hA_blk, Units.val_mul, Units.val_mul, Matrix.reindex_apply,
      ← Matrix.submatrix_mul_equiv _ _ eP.symm.symm eP.symm.symm eP.symm.symm,
      ← Matrix.submatrix_mul_equiv _ _ eP.symm.symm eP.symm.symm eP.symm.symm]
    change _ = Matrix.reindex eP.symm eP.symm (embB Bgl).1 *
      Matrix.reindex eP.symm eP.symm (embD Dgl).1 * Matrix.reindex eP.symm eP.symm U.1
    have h1 : Matrix.reindex eP.symm eP.symm (embB Bgl).1 = Matrix.fromBlocks B 0 0 1 := by
      ext x y
      simp only [embB, MonoidHom.coe_mk, OneHom.coe_mk, coe_reindexEquivGL_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
      rfl
    have h2 : Matrix.reindex eP.symm eP.symm U.1 = Matrix.fromBlocks 1 E 0 1 := by
      ext x y; simp [U, coe_reindexEquivGL_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have h3 : Matrix.reindex eP.symm eP.symm (embD Dgl).1 = Matrix.fromBlocks 1 0 0 D := by
      ext x y
      simp only [embD, MonoidHom.coe_mk, OneHom.coe_mk, coe_reindexEquivGL_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
      rfl
    have hBB : B * Bgl⁻¹.1 = 1 := Bgl.val_inv
    rw [h1, h2, h3, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      add_zero, zero_add]
    change Matrix.fromBlocks B C 0 D = Matrix.fromBlocks B (B * (Bgl⁻¹.1 * C)) 0 D
    rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]
  have hA_good : A ∈ parabolicLiftGood P m hN hd M :=
    hA_fac ▸ mul_mem (mul_mem hB_good hD_good) hU_good
  obtain ⟨h₁, hh₁_fix, hh₁_zero, hh₁_map⟩ := hA_good
  have hrem_cong :
      PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC (h * h₁⁻¹).1 = 1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hh₁_map, hu,
      PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of, mul_inv_cancel]
  have hrem_zero := congruence_edgeClass_zero P m hN hd (h * h₁⁻¹) hrem_cong
  have hsplit : h = (h * h₁⁻¹) * h₁ := by group
  have hφ_split : steinitzBackHom P m hN h =
      steinitzBackHom P m hN (h * h₁⁻¹) * steinitzBackHom P m hN h₁ := by
    rw [← map_mul, ← hsplit]
  have hrem_fix := steinitzBackHom_fixes_edge P m hN hd (h * h₁⁻¹)
    (elemC_fixes_canonLat_of_congruence P d (h * h₁⁻¹) hrem_cong)
  have hrem0 : edgeClass P (steinitzBackHom P m hN (h * h₁⁻¹)) (canonEdge F₀ v m d) hrem_fix = 0 :=
    (edgeClass_eq_of_eq P (canonEdge F₀ v m d) rfl hrem_fix _).trans hrem_zero
  have htot := edgeClass_mul P (canonEdge F₀ v m d) hrem_fix
    (steinitzBackHom_fixes_edge P m hN hd h₁ hh₁_fix)
  have hφ_h : edgeClass P (steinitzBackHom P m hN h) (canonEdge F₀ v m d)
      (steinitzBackHom_fixes_edge P m hN hd h ((actEdge_apply F₀ v _ _ 1).symm.trans
        (congrArg (fun σ : BuildingSimplex F₀ v 1 ↦ σ.1 1) hh_fix))) = 0 := by
    rw [edgeClass_eq_of_eq P (canonEdge F₀ v m d) hφ_split _
        (by rw [map_mul, actEdge_mul, steinitzBackHom_fixes_edge P m hN hd h₁ hh₁_fix, hrem_fix]),
      htot, hrem0, hh₁_zero, add_zero]
  exact (edgeClass_eq_of_eq P (canonEdge F₀ v m d) (steinitzBackHom_apply P m hN h).symm _ _).trans
    hφ_h

private lemma edgeClass_eq_zero_of_edgeDet_eq_one_ne_two (P : LocalSplitPair F₀ v) (m : ℤ)
    {d : ℕ} (hd2 : d ≠ 2) (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (hfix : actEdge F₀ v (P.elemDToGL g) (canonEdge F₀ v m d) = canonEdge F₀ v m d)
    (hdet : edgeDet F₀ v (canonEdge F₀ v m d) (P.elemDToGL g) hfix = 1) :
    edgeClass P g (canonEdge F₀ v m d) hfix = 0 := by
  by_cases hd0 : d = 0
  · subst hd0; exact edgeClass_degenerate P g (canonEdge F₀ v m 0) hfix rfl
  · obtain ⟨n, u, hu⟩ := TauCeti.StableGeneralLinearGroup.exists_of g.1
    let N : ℕ := max (max 4 (d + 1)) n
    have hN : 4 ≤ N := (le_max_left 4 (d + 1)).trans (le_max_left _ n)
    have hdN : d < N :=
      (Nat.lt_succ_self d).trans_le ((le_max_right 4 (d + 1)).trans (le_max_left _ n))
    have hg_supp : ∃ uN : GL (Fin N) P.D, g.1 = TauCeti.StableGeneralLinearGroup.of P.D N uN :=
      ⟨TauCeti.stabilizeGL P.D (le_max_right _ n) u, by
        rw [TauCeti.StableGeneralLinearGroup.of_stabilizeGL, hu]⟩
    obtain ⟨h, hh, hh_fix, hdet_eq⟩ := exists_steinitzForward_edge P m hN hdN g hg_supp hfix
    have hdet_h : edgeDet F₀ v (canonEdge F₀ v 0 d) (P.elemDToGL (elemCDMap P h)) hh_fix = 1 :=
      hdet_eq.symm.trans hdet
    have hzero := parabolic_edgeClass_zero P m hN (by omega) hdN
      (fun h' ↦ False.elim (hd2 h')) h hh_fix hdet_h
    have hg_eq : g = (steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N h) *
        steinitzConj P m N hN := by rw [← hh]; group
    simpa only [← hg_eq] using hzero

/-- **Universal `edgeDet = 1` Vanishing**: for every `1`-simplex `e` of `ℬ̃_∞` and every stabilizer
element `g ∈ E(P.D)` with `edgeDet F₀ v e (P.elemDToGL g) hfix = 1`, `edgeClass P g e hfix = 0`
(`\label{thm:gqk2-tpr-det-one-kill}`). -/
theorem edgeClass_eq_zero_of_edgeDet_eq_one (P : LocalSplitPair F₀ v)
    (e : BuildingSimplex F₀ v 1) (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (hfix : actEdge F₀ v (P.elemDToGL g) e = e)
    (hdet : edgeDet F₀ v e (P.elemDToGL g) hfix = 1) :
    edgeClass P g e hfix = 0 := by
  have hcanon : ∀ (m : ℤ) (d : ℕ) (g' : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
      (hfix' : actEdge F₀ v (P.elemDToGL g') (canonEdge F₀ v m d) = canonEdge F₀ v m d),
      edgeDet F₀ v (canonEdge F₀ v m d) (P.elemDToGL g') hfix' = 1 →
      edgeClass P g' (canonEdge F₀ v m d) hfix' = 0 := by
    intro m d g' hfix' hdet'
    by_cases hd2 : d = 2
    · subst hd2
      obtain ⟨n, u, hu⟩ := TauCeti.StableGeneralLinearGroup.exists_of g'.1
      let N : ℕ := max 4 n
      have hN : 4 ≤ N := le_max_left 4 n
      have hg_supp : ∃ uN : GL (Fin N) P.D,
          g'.1 = TauCeti.StableGeneralLinearGroup.of P.D N uN :=
        ⟨TauCeti.stabilizeGL P.D (le_max_right 4 n) u, by
          rw [TauCeti.StableGeneralLinearGroup.of_stabilizeGL, hu]⟩
      obtain ⟨h, hh, hh_fix, hdet_eq⟩ :=
        exists_steinitzForward_edge P m hN (by omega) g' hg_supp hfix'
      have hB2 : ∀ (i j : ℕ) (hij : i ≠ j) (hi : 1 ≤ i ∧ i ≤ 2) (hj : 1 ≤ j ∧ j ≤ 2) (t : P.C),
          have hfixt : actEdge F₀ v (P.elemDToGL ((steinitzConj P m N hN)⁻¹ *
              elemCDMap P (avoidElem P.C N (elemCGen P hij t)) * steinitzConj P m N hN))
              (canonEdge F₀ v m 2) = canonEdge F₀ v m 2 :=
            steinitzBack_fix_edge P m hN (by omega) (elemCGen P hij t)
              (elemCGen_fixes_canonLat P 2 hij t (Or.inl hi))
          edgeClass P ((steinitzConj P m N hN)⁻¹ *
              elemCDMap P (avoidElem P.C N (elemCGen P hij t)) * steinitzConj P m N hN)
              (canonEdge F₀ v m 2) hfixt = 0 := by
        intro i j hij hi hj t hfixt
        have hcomm : (steinitzConj P m N hN)⁻¹ *
            elemCDMap P (avoidElem P.C N (elemCGen P hij t)) * steinitzConj P m N hN =
            elemCDMap P (elemCGen P hij t) :=
          steinitzConj_comm_gen P m hN hij hi.1 (by omega) hj.1 (by omega) t
        let genD := elemCDMap P (elemCGen P hij t)
        have hfix_lat : ∀ k : ℕ, (k = 0 ∨ 2 ≤ k) →
            P.elemDToGL genD • canonLat F₀ v m k = canonLat F₀ v m k := fun k hk ↦ by
          have hstep : ∀ s : P.C, ∀ w ∈ (canonLat F₀ v m k).1,
              stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij s))) w ∈
                (canonLat F₀ v m k).1 := fun s w hw ↦ by
            rw [mem_canonLat_iff] at hw ⊢
            have hs1 : v.valuation F₀ (s : F₀) ≤ 1 :=
              (mem_rv_iff F₀ v).mp ((P.mem_C_iff _).mp s.2).2
            refine ⟨by rw [stableGLToAut_elemCGen, ite_eq_right (by omega)]; exact hw.1,
              fun l h1 h2 ↦ by
                rw [stableGLToAut_elemCGen]; split_ifs with hli
                · subst l
                  have hwj : v.valuation F₀ (w j) ≤ WithZero.exp (1 : ℤ) :=
                    hw.2.1 j hj.1 (by omega)
                  exact (Valuation.map_add _ _ _).trans (max_le (hw.2.1 i h1 h2)
                    ((map_mul _ _ _).trans_le ((mul_le_mul' hs1 hwj).trans_eq (one_mul _))))
                · exact hw.2.1 l h1 h2,
              fun l hl ↦ by
                rw [stableGLToAut_elemCGen]; split_ifs with hli
                · subst l
                  rcases hk with rfl | hk2
                  · exact (Valuation.map_add _ _ _).trans (max_le (hw.2.2 i hl)
                      ((map_mul _ _ _).trans_le ((mul_le_mul' hs1
                        (hw.2.2 j (by omega))).trans_eq (one_mul _))))
                  · omega
                · exact hw.2.2 l hl⟩
          apply Subtype.ext; rw [smul_rvLattice_val]; ext w; rw [mem_mapLat_iff]
          have hinv_eq : (elemCGen P hij t)⁻¹ = elemCGen P hij (-t) := elemCGen_inv P hij t
          constructor
          · intro hw; have h1 := hstep t _ hw
            rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h1; exact h1
          · intro hw; have h1 := hstep (-t) w hw
            rwa [← hinv_eq, map_inv, map_inv] at h1
        let σ : BuildingSimplex F₀ v 2 :=
          ⟨⟨fun l ↦ match l with
              | ⟨0, _⟩ => canonLat F₀ v m 0
              | ⟨1, _⟩ => canonLat F₀ v m 2
              | ⟨2, _⟩ => canonLat F₀ v m 3,
            fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;>
                simp [canonLat_mono F₀ v m (by omega : 0 ≤ 2),
                  canonLat_mono F₀ v m (by omega : 0 ≤ 3),
                  canonLat_mono F₀ v m (by omega : 2 ≤ 3)] at hab ⊢⟩,
            canonLat_le_unifInvSmul_zero F₀ v m 3⟩
        have hσ_fix : ∀ l : Fin 3, P.elemDToGL genD • σ.1 l = σ.1 l := fun l ↦ by
          fin_cases l
          · exact hfix_lat 0 (Or.inl rfl)
          · exact hfix_lat 2 (Or.inr le_rfl)
          · exact hfix_lat 3 (Or.inr (by omega))
        have htri := edgeClass_triangle P genD σ hσ_fix
        have hf0_eq : buildingFace F₀ v 1 0 σ = canonPair F₀ v m 2 3 (by omega) :=
          Subtype.ext (OrderHom.ext _ _ (funext fun l ↦ by
            rw [buildingFace_apply]; fin_cases l <;> rfl))
        have hf1_eq : buildingFace F₀ v 1 1 σ = canonEdge F₀ v m 3 :=
          Subtype.ext (OrderHom.ext _ _ (funext fun l ↦ by
            rw [buildingFace_apply]; fin_cases l <;> rfl))
        have hf2_eq : buildingFace F₀ v 1 2 σ = canonEdge F₀ v m 2 :=
          Subtype.ext (OrderHom.ext _ _ (funext fun l ↦ by
            rw [buildingFace_apply]; fin_cases l <;> rfl))
        have hfix3 : actEdge F₀ v (P.elemDToGL genD) (canonEdge F₀ v m 3) =
            canonEdge F₀ v m 3 := by
          rw [← hf1_eq]; exact actEdge_buildingFace_eq hσ_fix 1
        have hfix23 : actEdge F₀ v (P.elemDToGL genD) (canonPair F₀ v m 2 3 (by omega)) =
            canonPair F₀ v m 2 3 (by omega) := by
          rw [← hf0_eq]; exact actEdge_buildingFace_eq hσ_fix 0
        have hdet3 : edgeDet F₀ v (canonEdge F₀ v m 3) (P.elemDToGL genD) hfix3 = 1 := by
          apply Units.ext; rw [Units.val_one]
          let M3 : Matrix (Fin 3) (Fin 3) (kv F₀ v) :=
            (TauCeti.transvectionUnit
              (show (⟨i - 1, by omega⟩ : Fin 3) ≠ ⟨j - 1, by omega⟩ from
                Fin.ne_of_val_ne (by dsimp; omega)) (P.piC t)).1
          have hdetM3 : M3.det = 1 := by
            rw [← Matrix.GeneralLinearGroup.val_det_apply, TauCeti.det_transvectionUnit,
              Units.val_one]
          rw [← hdetM3]
          refine edgeDet_canonPair_eq_matrix_det F₀ v m 0 3 (Nat.zero_le 3) (P.elemDToGL genD)
            hfix3 M3 fun a b ↦ ?_
          rw [edgeAut_mk, canonPairEquiv_mk]
          have hval : unifF F₀ v * stableGLToAut F₀ (P.elemDToGL genD)
              (canonPairBasisVec F₀ v m 0 3 (Nat.zero_le 3) b).1 (0 + 1 + a.1) =
              if a = b then 1 else if a.1 = i - 1 ∧ b.1 = j - 1 then (t : F₀) else 0 := by
            rw [stableGLToAut_elemCGen]
            change unifF F₀ v * (if 0 + 1 + a.1 = i then
              Finsupp.single (0 + 1 + b.1) (unifF F₀ v)⁻¹ i +
                (t : F₀) * Finsupp.single (0 + 1 + b.1) (unifF F₀ v)⁻¹ j
              else Finsupp.single (0 + 1 + b.1) (unifF F₀ v)⁻¹ (0 + 1 + a.1)) = _
            by_cases hab : a = b
            · subst hab
              rw [ite_eq_left rfl]
              split_ifs with hai
              · rw [← hai, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne (by omega : j ≠ 0 + 1 + a.1), mul_zero, add_zero,
                  mul_inv_cancel₀ (unifF_ne_zero F₀ v)]
              · rw [Finsupp.single_eq_same, mul_inv_cancel₀ (unifF_ne_zero F₀ v)]
            · rw [ite_eq_right hab]
              split_ifs with hai hcond
              · rw [Finsupp.single_eq_of_ne (by intro h; apply hab; ext; omega),
                  show 0 + 1 + b.1 = j by omega, Finsupp.single_eq_same, zero_add,
                  mul_comm (t : F₀), ← mul_assoc, mul_inv_cancel₀ (unifF_ne_zero F₀ v), one_mul]
              · rw [Finsupp.single_eq_of_ne (by intro h; apply hab; ext; omega),
                  Finsupp.single_eq_of_ne (by intro h; exact hcond ⟨by omega, by omega⟩),
                  mul_zero, add_zero, mul_zero]
              · exact False.elim (hai (by omega))
              · rw [Finsupp.single_eq_of_ne (by intro h; apply hab; ext; omega), mul_zero]
          have hM3_eq : M3 a b =
              if a = b then 1 else if a.1 = i - 1 ∧ b.1 = j - 1 then P.piC t else 0 := by
            simp only [M3, TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
              Matrix.one_apply, Matrix.single_apply]
            by_cases hab : a = b
            · subst hab
              have hne : ¬ (⟨i - 1, by omega⟩ = a ∧ ⟨j - 1, by omega⟩ = a) := by
                rintro ⟨h1, h2⟩
                exact hij (by
                  have := congrArg Fin.val (h1.trans h2.symm); dsimp at this; omega)
              simp [hne]
            · simp only [hab, ↓reduceIte, zero_add]
              have hiff : (⟨i - 1, by omega⟩ = a ∧ ⟨j - 1, by omega⟩ = b) ↔
                  (a.1 = i - 1 ∧ b.1 = j - 1) := by
                simp only [Fin.ext_iff]
                constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
              simp only [hiff]
          rw [hM3_eq]
          by_cases hab : a = b
          · subst hab; rw [ite_eq_left rfl]
            exact (congrArg (rvResidue F₀ v) (Subtype.ext (by
              change unifF F₀ v * _ = 1; rw [hval, ite_eq_left rfl]))).trans (map_one _)
          · rw [ite_eq_right hab]
            by_cases hcond : a.1 = i - 1 ∧ b.1 = j - 1
            · rw [ite_eq_left hcond]
              exact congrArg (rvResidue F₀ v) (Subtype.ext (by
                change unifF F₀ v * _ = _; rw [hval, ite_eq_right hab, ite_eq_left hcond]; rfl))
            · rw [ite_eq_right hcond]
              exact (congrArg (rvResidue F₀ v) (Subtype.ext (by
                change unifF F₀ v * _ = 0; rw [hval, ite_eq_right hab,
                  ite_eq_right hcond]))).trans (map_zero _)
        have hzero3 : edgeClass P genD (canonEdge F₀ v m 3) hfix3 = 0 :=
          edgeClass_eq_zero_of_edgeDet_eq_one_ne_two P m (by omega) genD hfix3 hdet3
        have hdet23 : edgeDet F₀ v (canonPair F₀ v m 2 3 (by omega))
            (P.elemDToGL genD) hfix23 = 1 := by
          apply Units.ext; rw [Units.val_one, ← Matrix.det_one (n := Fin (3 - 2)) (R := kv F₀ v)]
          refine edgeDet_canonPair_eq_matrix_det F₀ v m 2 3 (by omega) (P.elemDToGL genD) hfix23
            1 fun a b ↦ ?_
          have ha0 : a = 0 := Fin.ext (by omega)
          have hb0 : b = 0 := Fin.ext (by omega)
          rw [ha0, hb0, Matrix.one_apply_eq, edgeAut_mk, canonPairEquiv_mk]
          exact (congrArg (rvResidue F₀ v) (Subtype.ext (by
            change unifF F₀ v * _ = 1
            rw [stableGLToAut_elemCGen, ite_eq_right (by omega)]
            change unifF F₀ v * Finsupp.single (2 + 1 + 0) (unifF F₀ v)⁻¹ (2 + 1 + 0) = 1
            rw [Finsupp.single_eq_same, mul_inv_cancel₀ (unifF_ne_zero F₀ v)]))).trans (map_one _)
        obtain ⟨γ, hγ⟩ := exists_elemD_smul_canonSimplex P (canonPair F₀ v m 2 3 (by omega))
        have hγ_edge : actEdge F₀ v (P.elemDToGL γ) (canonPair F₀ v m 2 3 (by omega)) =
            canonEdge F₀ v (m + 2) 1 := by
          rw [actEdge_elemDToGL, hγ, canonEdge_eq_canonSimplex]
          refine congrArg (canonSimplex F₀ v) (OrderHom.ext _ _ (funext fun l ↦ ?_))
          fin_cases l
          · simp only [Fin.zero_eta]
            change latVal F₀ v (canonLat F₀ v m 2) = m + 2; rw [latVal_canonLat]; omega
          · simp only [Fin.mk_one]
            change latVal F₀ v (canonLat F₀ v m 3) = (m + 2) + 1; rw [latVal_canonLat]; omega
        have hfix_conj : actEdge F₀ v (P.elemDToGL (γ * genD * γ⁻¹)) (canonEdge F₀ v (m + 2) 1) =
            canonEdge F₀ v (m + 2) 1 := by
          rw [← hγ_edge, map_mul, map_mul, map_inv]
          exact actEdge_conj_of_fix F₀ v (P.elemDToGL γ) hfix23
        have hdet_conj : edgeDet F₀ v (canonEdge F₀ v (m + 2) 1)
            (P.elemDToGL (γ * genD * γ⁻¹)) hfix_conj = 1 := by
          have hc := edgeDet_conj F₀ v (canonPair F₀ v m 2 3 (by omega))
            (P.elemDToGL γ) (P.elemDToGL genD) hfix23
          have hc' : edgeDet F₀ v (canonEdge F₀ v (m + 2) 1)
              (P.elemDToGL (γ * genD * γ⁻¹)) hfix_conj =
              edgeDet F₀ v (canonPair F₀ v m 2 3 (by omega)) (P.elemDToGL genD) hfix23 := by
            simpa only [hγ_edge, map_mul, map_inv] using hc
          exact hc'.trans hdet23
        have hzero23 : edgeClass P genD (canonPair F₀ v m 2 3 (by omega)) hfix23 = 0 := by
          have hc := edgeClass_conj P γ genD (canonPair F₀ v m 2 3 (by omega)) hfix23
          have hc' : edgeClass P (γ * genD * γ⁻¹) (canonEdge F₀ v (m + 2) 1) hfix_conj =
              edgeClass P genD (canonPair F₀ v m 2 3 (by omega)) hfix23 := by
            simpa only [hγ_edge] using hc
          rw [← hc']
          exact edgeClass_eq_zero_of_edgeDet_eq_one_ne_two P (m + 2) (by omega)
            _ hfix_conj hdet_conj
        have hfix2 : actEdge F₀ v (P.elemDToGL genD) (canonEdge F₀ v m 2) =
            canonEdge F₀ v m 2 := by
          rw [← hf2_eq]; exact actEdge_buildingFace_eq hσ_fix 2
        have hzero2 : edgeClass P genD (canonEdge F₀ v m 2) hfix2 = 0 := by
          have ht1 : edgeClass P genD (canonEdge F₀ v m 3) hfix3 =
              edgeClass P genD (canonPair F₀ v m 2 3 (by omega)) hfix23 +
                edgeClass P genD (canonEdge F₀ v m 2) hfix2 := by
            simpa only [hf0_eq, hf1_eq, hf2_eq] using htri
          rw [hzero3, hzero23, zero_add] at ht1; exact ht1.symm
        simpa only [hcomm] using hzero2
      have hzero := parabolic_edgeClass_zero P m hN (by omega) (by omega) (fun _ ↦ hB2) h hh_fix
        (hdet_eq.symm.trans hdet')
      have hg_eq : g' = (steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N h) *
          steinitzConj P m N hN := by rw [← hh]; group
      simpa only [← hg_eq] using hzero
    · exact edgeClass_eq_zero_of_edgeDet_eq_one_ne_two P m hd2 g' hfix' hdet'
  obtain ⟨γ, hγ⟩ := exists_elemD_smul_canonSimplex P e
  let m := latVal F₀ v (e.1 0)
  let d := (latVal F₀ v (e.1 1) - m).toNat
  have hγ_edge : actEdge F₀ v (P.elemDToGL γ) e = canonEdge F₀ v m d := by
    rw [actEdge_elemDToGL, hγ, canonEdge_eq_canonSimplex]
    refine congrArg (canonSimplex F₀ v) (OrderHom.ext _ _ (funext fun i ↦ ?_))
    fin_cases i
    · rfl
    · have hle : m ≤ latVal F₀ v (e.1 1) := latVal_mono F₀ v (e.1.monotone (Fin.zero_le 1))
      change latVal F₀ v (e.1 1) = m + d
      dsimp only [d]; rw [Int.toNat_of_nonneg (sub_nonneg.mpr hle)]; omega
  have hfix' : actEdge F₀ v (P.elemDToGL (γ * g * γ⁻¹)) (canonEdge F₀ v m d) =
      canonEdge F₀ v m d := by
    rw [← hγ_edge, map_mul, map_mul, map_inv]
    exact actEdge_conj_of_fix F₀ v (P.elemDToGL γ) hfix
  have hdet' : edgeDet F₀ v (canonEdge F₀ v m d) (P.elemDToGL (γ * g * γ⁻¹)) hfix' = 1 := by
    have hc := edgeDet_conj F₀ v e (P.elemDToGL γ) (P.elemDToGL g) hfix
    have hc' : edgeDet F₀ v (canonEdge F₀ v m d) (P.elemDToGL (γ * g * γ⁻¹)) hfix' =
        edgeDet F₀ v e (P.elemDToGL g) hfix := by simpa only [hγ_edge, map_mul, map_inv] using hc
    exact hc'.trans hdet
  have hcls := edgeClass_conj P γ g e hfix
  have hcls' : edgeClass P (γ * g * γ⁻¹) (canonEdge F₀ v m d) hfix' = edgeClass P g e hfix := by
    simpa only [hγ_edge] using hcls
  rw [← hcls']
  exact hcanon m d (γ * g * γ⁻¹) hfix' hdet'

lemma edgeClass_eq_of_edgeDet_eq (P : LocalSplitPair F₀ v) (e : BuildingSimplex F₀ v 1)
    {g₁ g₂ : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D}
    (h₁ : actEdge F₀ v (P.elemDToGL g₁) e = e) (h₂ : actEdge F₀ v (P.elemDToGL g₂) e = e)
    (hdet : edgeDet F₀ v e (P.elemDToGL g₁) h₁ = edgeDet F₀ v e (P.elemDToGL g₂) h₂) :
    edgeClass P g₁ e h₁ = edgeClass P g₂ e h₂ := by
  have h₂' : actEdge F₀ v (P.elemDToGL g₂⁻¹) e = e := by
    rw [map_inv]; exact actEdge_inv_of_fix F₀ v h₂
  have h12 : actEdge F₀ v (P.elemDToGL (g₁ * g₂⁻¹)) e = e := by rw [map_mul, actEdge_mul, h₂', h₁]
  have hdet12 : edgeDet F₀ v e (P.elemDToGL (g₁ * g₂⁻¹)) h12 = 1 := by
    have hm := edgeDet_mul F₀ v e h₁ (actEdge_inv_of_fix F₀ v h₂)
    have hi := edgeDet_inv F₀ v e h₂
    have heq : edgeDet F₀ v e (P.elemDToGL (g₁ * g₂⁻¹)) h12 =
        edgeDet F₀ v e (P.elemDToGL g₁) h₁ * (edgeDet F₀ v e (P.elemDToGL g₂) h₂)⁻¹ := by
      simpa only [map_mul, map_inv, hi] using hm
    rw [heq, hdet, mul_inv_cancel]
  have h0 := edgeClass_eq_zero_of_edgeDet_eq_one P e (g₁ * g₂⁻¹) h12 hdet12
  rw [edgeClass_mul P e h₁ h₂', edgeClass_inv P e h₂] at h0
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0)

end ParahoricKill

/-! ### 4. Steinberg Diagonal Lifts, Triangle Collapses, and Natural Residue Surjection -/

section ResidueSurjection

attribute [local instance] SimpGSet.instAct

variable {F₀ : Type} [Field F₀] [NumberField F₀] {v : HeightOneSpectrum (𝓞 F₀)}

/-- Explicit `2 × 2` Steinberg lift `diagLift P hij u ∈ E(P.D)` reducing modulo `P.piC` to
`diag(u, u⁻¹)` on coordinates `(i, j)` (`\label{def:gqk2-tpr-diag-lift}`). -/
def diagLift (P : LocalSplitPair F₀ v) {i j : ℕ} (hij : i ≠ j) (u : (kv F₀ v)ˣ) :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D :=
  let a : P.C := (P.piC_surjective (u : kv F₀ v)).choose
  let b : P.C := (P.piC_surjective ((u⁻¹ : (kv F₀ v)ˣ) : kv F₀ v)).choose
  elemCDMap P
    (elemCGen P hij a * elemCGen P hij.symm (-b) * elemCGen P hij a *
      elemCGen P hij (-1) * elemCGen P hij.symm 1 * elemCGen P hij (-1))

private lemma stableGLToAut_diagLift (P : LocalSplitPair F₀ v) {i j : ℕ} (hij : i ≠ j)
    (u : (kv F₀ v)ˣ) (w : ℕ →₀ F₀) (k : ℕ) :
    let a : F₀ := ((P.piC_surjective (u : kv F₀ v)).choose : F₀)
    let b : F₀ := ((P.piC_surjective ((u⁻¹ : (kv F₀ v)ˣ) : kv F₀ v)).choose : F₀)
    stableGLToAut F₀ (P.elemDToGL (diagLift P hij u)) w k =
      if k = i then a * (2 - a * b) * w i - (1 - a * b) * w j
      else if k = j then (1 - a * b) * w i + b * w j
      else w k := by
  intro a b
  dsimp only [diagLift]
  simp only [map_mul]
  change stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij _)))
    (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij.symm _)))
      (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij _)))
        (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij _)))
          (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij.symm _)))
            (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij _))) w))))) k = _
  by_cases hki : k = i
  · subst k
    simp only [stableGLToAut_elemCGen, hij, hij.symm, ↓reduceIte,
      Subring.coe_neg, OneMemClass.coe_one]
    ring
  · by_cases hkj : k = j
    · subst k
      simp only [stableGLToAut_elemCGen, hij, hij.symm, ↓reduceIte,
        Subring.coe_neg, OneMemClass.coe_one]
      ring
    · simp only [stableGLToAut_elemCGen, hki, hkj, ↓reduceIte]

private lemma diagLift_fixes_canonLat (P : LocalSplitPair F₀ v) {i j : ℕ} (hij : i ≠ j)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) (u : (kv F₀ v)ˣ) (m : ℤ) (k : ℕ) :
    P.elemDToGL (diagLift P hij u) • canonLat F₀ v m k = canonLat F₀ v m k := by
  let aC : P.C := (P.piC_surjective (u : kv F₀ v)).choose
  let bC : P.C := (P.piC_surjective ((u⁻¹ : (kv F₀ v)ˣ) : kv F₀ v)).choose
  have haC : P.piC aC = (u : kv F₀ v) := (P.piC_surjective _).choose_spec
  have hbC : P.piC bC = ((u⁻¹ : (kv F₀ v)ˣ) : kv F₀ v) := (P.piC_surjective _).choose_spec
  have hab0 : P.piC (1 - aC * bC) = 0 := by
    rw [map_sub, map_one, map_mul, haC, hbC, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      sub_self]
  have hab_le : v.valuation F₀ (1 - (aC : F₀) * (bC : F₀)) ≤ WithZero.exp (-1 : ℤ) :=
    (rvResidue_eq_zero_iff_le F₀ v ⟨_, ((P.mem_C_iff _).mp (1 - aC * bC).2).2⟩).mp hab0
  have ha1 : v.valuation F₀ (aC : F₀) ≤ 1 := (mem_rv_iff F₀ v).mp ((P.mem_C_iff _).mp aC.2).2
  have hb1 : v.valuation F₀ (bC : F₀) ≤ 1 := (mem_rv_iff F₀ v).mp ((P.mem_C_iff _).mp bC.2).2
  have h2ab1 : v.valuation F₀ ((aC : F₀) * (2 - (aC : F₀) * (bC : F₀))) ≤ 1 :=
    (mem_rv_iff F₀ v).mp ((P.mem_C_iff _).mp (aC * (2 - aC * bC)).2).2
  have hstep : ∀ (p q : F₀) (r : F₀), v.valuation F₀ p ≤ 1 → v.valuation F₀ q ≤ 1 →
      v.valuation F₀ r ≤ WithZero.exp (-1 : ℤ) →
      ∀ (f : (ℕ →₀ F₀) → (ℕ →₀ F₀)),
      (∀ w l, f w l = if l = i then p * w i - r * w j else if l = j then r * w i + q * w j
        else w l) →
      ∀ w ∈ (canonLat F₀ v m k).1, f w ∈ (canonLat F₀ v m k).1 := by
    intro p q r hp hq hr f hf w hw
    rw [mem_canonLat_iff] at hw ⊢
    have hwi_le : v.valuation F₀ (w i) ≤ WithZero.exp (1 : ℤ) := by
      by_cases hik : i ≤ k
      · exact hw.2.1 i (by omega) hik
      · exact (hw.2.2 i (by omega)).trans (WithZero.exp_le_exp.mpr (by omega))
    have hwj_le : v.valuation F₀ (w j) ≤ WithZero.exp (1 : ℤ) := by
      by_cases hjk : j ≤ k
      · exact hw.2.1 j (by omega) hjk
      · exact (hw.2.2 j (by omega)).trans (WithZero.exp_le_exp.mpr (by omega))
    have hr_wi : v.valuation F₀ (r * w i) ≤ 1 := by
      rw [map_mul]
      calc _ ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) := mul_le_mul' hr hwi_le
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel]; rfl
    have hr_wj : v.valuation F₀ (r * w j) ≤ 1 := by
      rw [map_mul]
      calc _ ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) := mul_le_mul' hr hwj_le
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel]; rfl
    refine ⟨by rw [hf w 0, ite_eq_right hi0.symm, ite_eq_right hj0.symm]; exact hw.1,
      fun l h1 h2 ↦ by
        rw [hf w l]; split_ifs with hli hlj
        · subst l
          exact (Valuation.map_sub _ _ _).trans (max_le
            ((map_mul _ _ _).trans_le ((mul_le_mul' hp (hw.2.1 i h1 h2)).trans_eq (one_mul _)))
            (hr_wj.trans (WithZero.exp_le_exp.mpr (by omega))))
        · subst l
          exact (Valuation.map_add _ _ _).trans (max_le
            (hr_wi.trans (WithZero.exp_le_exp.mpr (by omega)))
            ((map_mul _ _ _).trans_le ((mul_le_mul' hq (hw.2.1 j h1 h2)).trans_eq (one_mul _))))
        · exact hw.2.1 l h1 h2,
      fun l hl ↦ by
        rw [hf w l]; split_ifs with hli hlj
        · subst l
          exact (Valuation.map_sub _ _ _).trans (max_le
            ((map_mul _ _ _).trans_le ((mul_le_mul' hp (hw.2.2 i hl)).trans_eq (one_mul _))) hr_wj)
        · subst l
          exact (Valuation.map_add _ _ _).trans (max_le hr_wi
            ((map_mul _ _ _).trans_le ((mul_le_mul' hq (hw.2.2 j hl)).trans_eq (one_mul _))))
        · exact hw.2.2 l hl⟩
  apply Subtype.ext; rw [smul_rvLattice_val]; ext w; rw [mem_mapLat_iff]
  constructor
  · intro hw
    have h1 := hstep _ _ _ h2ab1 hb1 hab_le (stableGLToAut F₀ (P.elemDToGL (diagLift P hij u)))
      (stableGLToAut_diagLift P hij u) _ hw
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h1; exact h1
  · intro hw
    have hinv_eq : (diagLift P hij u)⁻¹ = elemCDMap P
        (elemCGen P hij 1 * elemCGen P hij.symm (-1) * elemCGen P hij 1 *
          elemCGen P hij (-aC) * elemCGen P hij.symm bC * elemCGen P hij (-aC)) := by
      have hgi : ∀ {p q : ℕ} (hpq : p ≠ q) (s : P.C),
          (elemCGen P hpq s)⁻¹ = elemCGen P hpq (-s) := fun hpq s ↦ elemCGen_inv P hpq s
      dsimp only [diagLift]; rw [← map_inv]; congr 1
      simp only [_root_.mul_inv_rev, hgi, neg_neg, aC, bC]; group
    have hinv_act : ∀ z l,
        stableGLToAut F₀ (P.elemDToGL (diagLift P hij u))⁻¹ z l =
          if l = i then (bC : F₀) * z i - (-(1 - (aC : F₀) * (bC : F₀))) * z j
          else if l = j then (-(1 - (aC : F₀) * (bC : F₀))) * z i +
            (aC : F₀) * (2 - (aC : F₀) * (bC : F₀)) * z j
          else z l := fun z l ↦ by
      rw [← map_inv, hinv_eq]; simp only [map_mul]
      change stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij _)))
        (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij.symm _)))
          (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij _)))
            (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij _)))
              (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij.symm _)))
                (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij _))) z))))) l = _
      by_cases hli : l = i
      · subst l
        simp only [stableGLToAut_elemCGen, hij, hij.symm, ↓reduceIte,
          Subring.coe_neg, OneMemClass.coe_one]
        ring
      · by_cases hlj : l = j
        · subst l
          simp only [stableGLToAut_elemCGen, hij, hij.symm, ↓reduceIte,
            Subring.coe_neg, OneMemClass.coe_one]
          ring
        · simp only [stableGLToAut_elemCGen, hli, hlj, ↓reduceIte]
    exact hstep _ _ _ hb1 h2ab1 (by rw [Valuation.map_neg]; exact hab_le)
      (stableGLToAut F₀ (P.elemDToGL (diagLift P hij u))⁻¹) hinv_act w hw

private lemma edgeDet_canonPair_diagLift (P : LocalSplitPair F₀ v) (m : ℤ) (a b : ℕ) (hab : a ≤ b)
    {i j : ℕ} (hij : i ≠ j) (hi0 : i ≠ 0) (hj0 : j ≠ 0) (u : (kv F₀ v)ˣ)
    (hj_out : ¬ (a < j ∧ j ≤ b)) :
    have hfix : actEdge F₀ v (P.elemDToGL (diagLift P hij u)) (canonPair F₀ v m a b hab) =
        canonPair F₀ v m a b hab :=
      actEdge_canonPair_eq (diagLift_fixes_canonLat P hij hi0 hj0 u m a)
        (diagLift_fixes_canonLat P hij hi0 hj0 u m b)
    edgeDet F₀ v (canonPair F₀ v m a b hab) (P.elemDToGL (diagLift P hij u)) hfix =
      if a < i ∧ i ≤ b then u else 1 := by
  intro hfix
  let aC : P.C := (P.piC_surjective (u : kv F₀ v)).choose
  let bC : P.C := (P.piC_surjective ((u⁻¹ : (kv F₀ v)ˣ) : kv F₀ v)).choose
  have haC : P.piC aC = (u : kv F₀ v) := (P.piC_surjective _).choose_spec
  have hbC : P.piC bC = ((u⁻¹ : (kv F₀ v)ˣ) : kv F₀ v) := (P.piC_surjective _).choose_spec
  have hdiag : P.piC (aC * (2 - aC * bC)) = (u : kv F₀ v) := by
    rw [map_mul, map_sub, map_ofNat, map_mul, haC, hbC, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]; ring
  let dvec : Fin (b - a) → kv F₀ v := fun r ↦ if a + 1 + r.1 = i then (u : kv F₀ v) else 1
  have hdet_diag : (Matrix.diagonal dvec).det =
      ((if a < i ∧ i ≤ b then u else 1 : (kv F₀ v)ˣ) : kv F₀ v) := by
    rw [Matrix.det_diagonal]
    by_cases hi : a < i ∧ i ≤ b
    · rw [ite_eq_left hi, Finset.prod_eq_single ⟨i - (a + 1), by omega⟩]
      · simp [dvec, show a + 1 + (i - (a + 1)) = i by omega]
      · intro r _ hr; simp [dvec, show a + 1 + r.1 ≠ i by intro h; apply hr; ext; dsimp; omega]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [ite_eq_right hi, Units.val_one]
      exact Finset.prod_eq_one fun r _ ↦ by
        simp [dvec, show a + 1 + r.1 ≠ i by intro h; exact hi ⟨by omega, by have := r.isLt; omega⟩]
  apply Units.ext; rw [← hdet_diag]
  refine edgeDet_canonPair_eq_matrix_det F₀ v m a b hab (P.elemDToGL (diagLift P hij u)) hfix
    (Matrix.diagonal dvec) fun r s ↦ ?_
  rw [edgeAut_mk, canonPairEquiv_mk]
  have hw_j : (canonPairBasisVec F₀ v m a b hab s).1 j = 0 := by
    change Finsupp.single (a + 1 + s.1) (unifF F₀ v)⁻¹ j = 0
    exact Finsupp.single_eq_of_ne (by intro h; exact hj_out ⟨by omega, by have := s.isLt; omega⟩)
  have hval : unifF F₀ v * stableGLToAut F₀ (P.elemDToGL (diagLift P hij u))
      (canonPairBasisVec F₀ v m a b hab s).1 (a + 1 + r.1) =
      if r = s then (if a + 1 + r.1 = i then (aC : F₀) * (2 - (aC : F₀) * (bC : F₀)) else 1)
      else 0 := by
    rw [stableGLToAut_diagLift, hw_j, mul_zero, sub_zero,
      ite_eq_right (show a + 1 + r.1 ≠ j by
        intro h; exact hj_out ⟨by omega, by have := r.isLt; omega⟩)]
    by_cases hrs : r = s
    · subst hrs; rw [ite_eq_left rfl]
      split_ifs with hri
      · rw [← hri]
        change unifF F₀ v * (_ * Finsupp.single (a + 1 + r.1) (unifF F₀ v)⁻¹ (a + 1 + r.1)) = _
        rw [Finsupp.single_eq_same, mul_comm _ (unifF F₀ v)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ (unifF_ne_zero F₀ v), one_mul]
      · change unifF F₀ v * Finsupp.single (a + 1 + r.1) (unifF F₀ v)⁻¹ (a + 1 + r.1) = 1
        rw [Finsupp.single_eq_same, mul_inv_cancel₀ (unifF_ne_zero F₀ v)]
    · rw [ite_eq_right hrs]
      split_ifs with hri
      · change unifF F₀ v * (_ * Finsupp.single (a + 1 + s.1) (unifF F₀ v)⁻¹ i) = 0
        rw [← hri, Finsupp.single_eq_of_ne (by intro h; apply hrs; ext; omega), mul_zero, mul_zero]
      · change unifF F₀ v * Finsupp.single (a + 1 + s.1) (unifF F₀ v)⁻¹ (a + 1 + r.1) = 0
        rw [Finsupp.single_eq_of_ne (by intro h; apply hrs; ext; omega), mul_zero]
  by_cases hrs : r = s
  · subst hrs; rw [Matrix.diagonal_apply_eq]
    by_cases hri : a + 1 + r.1 = i
    · rw [show dvec r = (u : kv F₀ v) from ite_eq_left hri]
      exact (congrArg (rvResidue F₀ v) (Subtype.ext (by
        change unifF F₀ v * _ = ((aC * (2 - aC * bC) : P.C) : F₀)
        rw [hval, ite_eq_left rfl, ite_eq_left hri]; push_cast; rfl))).trans hdiag
    · rw [show dvec r = 1 from ite_eq_right hri]
      exact (congrArg (rvResidue F₀ v) (Subtype.ext (by
        change unifF F₀ v * _ = 1; rw [hval, ite_eq_left rfl, ite_eq_right hri]))).trans (map_one _)
  · rw [Matrix.diagonal_apply_ne _ hrs]
    exact (congrArg (rvResidue F₀ v) (Subtype.ext (by
      change unifF F₀ v * _ = 0; rw [hval, ite_eq_right hrs]))).trans (map_zero _)

/-- Canonical residue homomorphism `Additive (kv F₀ v)ˣ →+ localSplitQuot P`
(`\label{thm:gqk2-tpr-residue-surj}`). -/
def residueToQuot (P : LocalSplitPair F₀ v) :
    Additive (kv F₀ v)ˣ →+ localSplitQuot P where
  toFun u := edgeClass P (diagLift P (show (1 : ℕ) ≠ 2 by omega) (Additive.toMul u))
    (canonEdge F₀ v 0 1)
    (actEdge_canonPair_eq
      (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega)
        (Additive.toMul u) 0 0)
      (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega)
        (Additive.toMul u) 0 1))
  map_zero' := by
    refine edgeClass_eq_zero_of_edgeDet_eq_one P (canonEdge F₀ v 0 1) _ _ ?_
    have h := edgeDet_canonPair_diagLift P 0 0 1 (by omega) (show (1 : ℕ) ≠ 2 by omega)
      (by omega) (by omega) 1 (by omega)
    rw [ite_eq_left (by omega)] at h; simpa only [toMul_zero] using h
  map_add' u₁ u₂ := by
    have hfix1 : actEdge F₀ v (P.elemDToGL (diagLift P (show (1 : ℕ) ≠ 2 by omega) u₁.toMul))
        (canonEdge F₀ v 0 1) = canonEdge F₀ v 0 1 :=
      actEdge_canonPair_eq
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u₁.toMul 0 0)
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u₁.toMul 0 1)
    have hfix2 : actEdge F₀ v (P.elemDToGL (diagLift P (show (1 : ℕ) ≠ 2 by omega) u₂.toMul))
        (canonEdge F₀ v 0 1) = canonEdge F₀ v 0 1 :=
      actEdge_canonPair_eq
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u₂.toMul 0 0)
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u₂.toMul 0 1)
    rw [← edgeClass_mul P (canonEdge F₀ v 0 1) hfix1 hfix2]
    refine edgeClass_eq_of_edgeDet_eq P (canonEdge F₀ v 0 1) _ _ ?_
    have hd12 := edgeDet_canonPair_diagLift P 0 0 1 (by omega) (show (1 : ℕ) ≠ 2 by omega)
      (by omega) (by omega) (Additive.toMul (u₁ + u₂)) (by omega)
    have hd1 := edgeDet_canonPair_diagLift P 0 0 1 (by omega) (show (1 : ℕ) ≠ 2 by omega)
      (by omega) (by omega) u₁.toMul (by omega)
    have hd2 := edgeDet_canonPair_diagLift P 0 0 1 (by omega) (show (1 : ℕ) ≠ 2 by omega)
      (by omega) (by omega) u₂.toMul (by omega)
    rw [ite_eq_left (by omega)] at hd12 hd1 hd2
    have hmul := edgeDet_mul F₀ v (canonEdge F₀ v 0 1) hfix1 hfix2
    have hmul' : edgeDet F₀ v (canonEdge F₀ v 0 1)
        (P.elemDToGL (diagLift P (show (1 : ℕ) ≠ 2 by omega) u₁.toMul *
          diagLift P (show (1 : ℕ) ≠ 2 by omega) u₂.toMul))
        (by rw [map_mul, actEdge_mul, hfix2, hfix1]) = u₁.toMul * u₂.toMul := by
      simpa only [map_mul, hd1, hd2] using hmul
    rw [hmul']; simpa only [toMul_add] using hd12

private lemma edgeClass_canonEdge_d_eq_one (P : LocalSplitPair F₀ v) (m : ℤ) {d : ℕ} (hd : 1 ≤ d)
    (u : (kv F₀ v)ˣ) :
    have hfixd : actEdge F₀ v (P.elemDToGL (diagLift P (show (1 : ℕ) ≠ d + 1 by omega) u))
        (canonEdge F₀ v m d) = canonEdge F₀ v m d :=
      actEdge_canonPair_eq
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ d + 1 by omega) (by omega) (by omega) u m 0)
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ d + 1 by omega) (by omega) (by omega) u m d)
    have hfix1 : actEdge F₀ v (P.elemDToGL (diagLift P (show (1 : ℕ) ≠ 2 by omega) u))
        (canonEdge F₀ v m 1) = canonEdge F₀ v m 1 :=
      actEdge_canonPair_eq
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u m 0)
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u m 1)
    edgeClass P (diagLift P (show (1 : ℕ) ≠ d + 1 by omega) u) (canonEdge F₀ v m d) hfixd =
      edgeClass P (diagLift P (show (1 : ℕ) ≠ 2 by omega) u) (canonEdge F₀ v m 1) hfix1 := by
  intro hfixd hfix1
  let g := diagLift P (show (1 : ℕ) ≠ d + 1 by omega) u
  let σ : BuildingSimplex F₀ v 2 :=
    ⟨⟨fun l ↦ match l with
        | ⟨0, _⟩ => canonLat F₀ v m 0
        | ⟨1, _⟩ => canonLat F₀ v m 1
        | ⟨2, _⟩ => canonLat F₀ v m d,
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          simp [canonLat_mono F₀ v m (by omega : 0 ≤ 1), canonLat_mono F₀ v m (Nat.zero_le d),
            canonLat_mono F₀ v m hd] at hab ⊢⟩,
      canonLat_le_unifInvSmul_zero F₀ v m d⟩
  have hσ : ∀ l : Fin 3, P.elemDToGL g • σ.1 l = σ.1 l := fun l ↦ by
    fin_cases l <;>
      exact diagLift_fixes_canonLat P (show (1 : ℕ) ≠ d + 1 by omega) (by omega) (by omega) u m _
  have htri := edgeClass_triangle P g σ hσ
  have hf0 : buildingFace F₀ v 1 0 σ = canonPair F₀ v m 1 d hd :=
    Subtype.ext (OrderHom.ext _ _ (funext fun l ↦ by rw [buildingFace_apply]; fin_cases l <;> rfl))
  have hf1 : buildingFace F₀ v 1 1 σ = canonEdge F₀ v m d :=
    Subtype.ext (OrderHom.ext _ _ (funext fun l ↦ by rw [buildingFace_apply]; fin_cases l <;> rfl))
  have hf2 : buildingFace F₀ v 1 2 σ = canonEdge F₀ v m 1 :=
    Subtype.ext (OrderHom.ext _ _ (funext fun l ↦ by rw [buildingFace_apply]; fin_cases l <;> rfl))
  have hfix0 : actEdge F₀ v (P.elemDToGL g) (canonPair F₀ v m 1 d hd) =
      canonPair F₀ v m 1 d hd := by
    rw [← hf0]; exact actEdge_buildingFace_eq hσ 0
  have hfix2 : actEdge F₀ v (P.elemDToGL g) (canonEdge F₀ v m 1) = canonEdge F₀ v m 1 := by
    rw [← hf2]; exact actEdge_buildingFace_eq hσ 2
  have hzero0 : edgeClass P g (canonPair F₀ v m 1 d hd) hfix0 = 0 := by
    refine edgeClass_eq_zero_of_edgeDet_eq_one P _ _ _ ?_
    have hdet0 := edgeDet_canonPair_diagLift P m 1 d hd (show (1 : ℕ) ≠ d + 1 by omega)
      (by omega) (by omega) u (by omega)
    simpa only [show ¬ (1 < 1 ∧ 1 ≤ d) by omega, ↓reduceIte] using hdet0
  have heq_f2 : edgeClass P g (canonEdge F₀ v m 1) hfix2 =
      edgeClass P (diagLift P (show (1 : ℕ) ≠ 2 by omega) u) (canonEdge F₀ v m 1) hfix1 := by
    refine edgeClass_eq_of_edgeDet_eq P (canonEdge F₀ v m 1) hfix2 hfix1 ?_
    have hd_g := edgeDet_canonPair_diagLift P m 0 1 (by omega) (show (1 : ℕ) ≠ d + 1 by omega)
      (by omega) (by omega) u (by omega)
    have hd_2 := edgeDet_canonPair_diagLift P m 0 1 (by omega) (show (1 : ℕ) ≠ 2 by omega)
      (by omega) (by omega) u (by omega)
    rw [hd_g, hd_2]
  have htri' : edgeClass P g (canonEdge F₀ v m d) hfixd =
      edgeClass P g (canonPair F₀ v m 1 d hd) hfix0 +
        edgeClass P g (canonEdge F₀ v m 1) hfix2 := by
    simpa only [hf0, hf1, hf2] using htri
  rw [htri', hzero0, zero_add, heq_f2]

private lemma edgeClass_canonEdge_succ (P : LocalSplitPair F₀ v) (m : ℤ) (u : (kv F₀ v)ˣ) :
    have hfix_m : actEdge F₀ v (P.elemDToGL (diagLift P (show (1 : ℕ) ≠ 2 by omega) u))
        (canonEdge F₀ v m 1) = canonEdge F₀ v m 1 :=
      actEdge_canonPair_eq
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u m 0)
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u m 1)
    have hfix_m1 : actEdge F₀ v (P.elemDToGL (diagLift P (show (1 : ℕ) ≠ 2 by omega) u))
        (canonEdge F₀ v (m + 1) 1) = canonEdge F₀ v (m + 1) 1 :=
      actEdge_canonPair_eq
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u (m + 1) 0)
        (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u (m + 1) 1)
    edgeClass P (diagLift P (show (1 : ℕ) ≠ 2 by omega) u) (canonEdge F₀ v (m + 1) 1) hfix_m1 =
      edgeClass P (diagLift P (show (1 : ℕ) ≠ 2 by omega) u) (canonEdge F₀ v m 1) hfix_m := by
  intro hfix_m hfix_m1
  let g := diagLift P (show (2 : ℕ) ≠ 3 by omega) u
  let σ : BuildingSimplex F₀ v 2 :=
    ⟨⟨fun l ↦ match l with
        | ⟨0, _⟩ => canonLat F₀ v m 0
        | ⟨1, _⟩ => canonLat F₀ v m 1
        | ⟨2, _⟩ => canonLat F₀ v m 2,
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          simp [canonLat_mono F₀ v m (by omega : 0 ≤ 1), canonLat_mono F₀ v m (by omega : 0 ≤ 2),
            canonLat_mono F₀ v m (by omega : 1 ≤ 2)] at hab ⊢⟩,
      canonLat_le_unifInvSmul_zero F₀ v m 2⟩
  have hσ : ∀ l : Fin 3, P.elemDToGL g • σ.1 l = σ.1 l := fun l ↦ by
    fin_cases l <;>
      exact diagLift_fixes_canonLat P (show (2 : ℕ) ≠ 3 by omega) (by omega) (by omega) u m _
  have htri := edgeClass_triangle P g σ hσ
  have hf0 : buildingFace F₀ v 1 0 σ = canonPair F₀ v m 1 2 (by omega) :=
    Subtype.ext (OrderHom.ext _ _ (funext fun l ↦ by rw [buildingFace_apply]; fin_cases l <;> rfl))
  have hf1 : buildingFace F₀ v 1 1 σ = canonEdge F₀ v m 2 :=
    Subtype.ext (OrderHom.ext _ _ (funext fun l ↦ by rw [buildingFace_apply]; fin_cases l <;> rfl))
  have hf2 : buildingFace F₀ v 1 2 σ = canonEdge F₀ v m 1 :=
    Subtype.ext (OrderHom.ext _ _ (funext fun l ↦ by rw [buildingFace_apply]; fin_cases l <;> rfl))
  have hfix0 : actEdge F₀ v (P.elemDToGL g) (canonPair F₀ v m 1 2 (by omega)) =
      canonPair F₀ v m 1 2 (by omega) := by
    rw [← hf0]; exact actEdge_buildingFace_eq hσ 0
  have hfix1 : actEdge F₀ v (P.elemDToGL g) (canonEdge F₀ v m 2) = canonEdge F₀ v m 2 := by
    rw [← hf1]; exact actEdge_buildingFace_eq hσ 1
  have hfix2 : actEdge F₀ v (P.elemDToGL g) (canonEdge F₀ v m 1) = canonEdge F₀ v m 1 := by
    rw [← hf2]; exact actEdge_buildingFace_eq hσ 2
  have hzero2 : edgeClass P g (canonEdge F₀ v m 1) hfix2 = 0 := by
    refine edgeClass_eq_zero_of_edgeDet_eq_one P _ _ _ ?_
    have hdet2 := edgeDet_canonPair_diagLift P m 0 1 (by omega) (show (2 : ℕ) ≠ 3 by omega)
      (by omega) (by omega) u (by omega)
    simpa only [show ¬ (0 < 2 ∧ 2 ≤ 1) by omega, ↓reduceIte] using hdet2
  have heq1 : edgeClass P g (canonEdge F₀ v m 2) hfix1 =
      edgeClass P (diagLift P (show (1 : ℕ) ≠ 2 by omega) u) (canonEdge F₀ v m 1) hfix_m := by
    rw [← edgeClass_canonEdge_d_eq_one P m (d := 2) (by omega) u]
    refine edgeClass_eq_of_edgeDet_eq P (canonEdge F₀ v m 2) hfix1 _ ?_
    have hd_g := edgeDet_canonPair_diagLift P m 0 2 (by omega) (show (2 : ℕ) ≠ 3 by omega)
      (by omega) (by omega) u (by omega)
    have hd_1 := edgeDet_canonPair_diagLift P m 0 2 (by omega) (show (1 : ℕ) ≠ 2 + 1 by omega)
      (by omega) (by omega) u (by omega)
    rw [ite_eq_left (by omega)] at hd_g hd_1; exact hd_g.trans hd_1.symm
  obtain ⟨γ, hγ⟩ := exists_elemD_smul_canonSimplex P (canonPair F₀ v m 1 2 (by omega))
  have hγ_edge : actEdge F₀ v (P.elemDToGL γ) (canonPair F₀ v m 1 2 (by omega)) =
      canonEdge F₀ v (m + 1) 1 := by
    rw [actEdge_elemDToGL, hγ, canonEdge_eq_canonSimplex]
    refine congrArg (canonSimplex F₀ v) (OrderHom.ext _ _ (funext fun l ↦ ?_))
    fin_cases l
    · simp only [Fin.zero_eta]
      change latVal F₀ v (canonLat F₀ v m 1) = m + 1; rw [latVal_canonLat]; omega
    · simp only [Fin.mk_one]
      change latVal F₀ v (canonLat F₀ v m 2) = (m + 1) + 1; rw [latVal_canonLat]; omega
  have hfix_c : actEdge F₀ v (P.elemDToGL (γ * g * γ⁻¹)) (canonEdge F₀ v (m + 1) 1) =
      canonEdge F₀ v (m + 1) 1 := by
    rw [← hγ_edge, map_mul, map_mul, map_inv]
    exact actEdge_conj_of_fix F₀ v (P.elemDToGL γ) hfix0
  have heq0 : edgeClass P g (canonPair F₀ v m 1 2 (by omega)) hfix0 =
      edgeClass P (diagLift P (show (1 : ℕ) ≠ 2 by omega) u)
        (canonEdge F₀ v (m + 1) 1) hfix_m1 := by
    have hcls := edgeClass_conj P γ g (canonPair F₀ v m 1 2 (by omega)) hfix0
    have hcls' : edgeClass P (γ * g * γ⁻¹) (canonEdge F₀ v (m + 1) 1) hfix_c =
        edgeClass P g (canonPair F₀ v m 1 2 (by omega)) hfix0 := by
      simpa only [hγ_edge] using hcls
    rw [← hcls']
    refine edgeClass_eq_of_edgeDet_eq P (canonEdge F₀ v (m + 1) 1) hfix_c hfix_m1 ?_
    have hc := edgeDet_conj F₀ v (canonPair F₀ v m 1 2 (by omega)) (P.elemDToGL γ)
      (P.elemDToGL g) hfix0
    have hc' : edgeDet F₀ v (canonEdge F₀ v (m + 1) 1) (P.elemDToGL (γ * g * γ⁻¹)) hfix_c =
        edgeDet F₀ v (canonPair F₀ v m 1 2 (by omega)) (P.elemDToGL g) hfix0 := by
      simpa only [hγ_edge, map_mul, map_inv] using hc
    have hd0 := edgeDet_canonPair_diagLift P m 1 2 (by omega) (show (2 : ℕ) ≠ 3 by omega)
      (by omega) (by omega) u (by omega)
    have hdm1 := edgeDet_canonPair_diagLift P (m + 1) 0 1 (by omega) (show (1 : ℕ) ≠ 2 by omega)
      (by omega) (by omega) u (by omega)
    rw [ite_eq_left (by omega)] at hd0 hdm1
    rw [hc', hd0, hdm1]
  have htri' : edgeClass P g (canonEdge F₀ v m 2) hfix1 =
      edgeClass P g (canonPair F₀ v m 1 2 (by omega)) hfix0 +
        edgeClass P g (canonEdge F₀ v m 1) hfix2 := by
    simpa only [hf0, hf1, hf2] using htri
  rw [hzero2, add_zero, heq1, heq0] at htri'; exact htri'.symm

/-- **Surjectivity of `residueToQuot P`**: for every `LocalSplitPair F₀ v`, `residueToQuot P`
surjects `Additive (kv F₀ v)ˣ` onto `localSplitQuot P` (`\label{thm:gqk2-tpr-residue-surj}`). -/
theorem residueToQuot_surjective (P : LocalSplitPair F₀ v) :
    Function.Surjective (residueToQuot P) := by
  have hm_const : ∀ (m : ℤ) (u : (kv F₀ v)ˣ),
      have hfix : actEdge F₀ v (P.elemDToGL (diagLift P (show (1 : ℕ) ≠ 2 by omega) u))
          (canonEdge F₀ v m 1) = canonEdge F₀ v m 1 :=
        actEdge_canonPair_eq
          (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u m 0)
          (diagLift_fixes_canonLat P (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u m 1)
      edgeClass P (diagLift P (show (1 : ℕ) ≠ 2 by omega) u) (canonEdge F₀ v m 1) hfix =
        residueToQuot P (Additive.ofMul u) := fun m u ↦ by
    induction m using Int.induction_on with
    | zero => rfl
    | succ k ih => exact (edgeClass_canonEdge_succ P k u).trans ih
    | pred k ih =>
      have hstep := edgeClass_canonEdge_succ P (-(k : ℤ) - 1) u
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hstep
      exact hstep.symm.trans ih
  have hle : AddSubgroup.closure
      {x : localSplitQuot P | ∃ (m : ℤ) (d : ℕ)
        (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
        (hfix : actEdge F₀ v (P.elemDToGL g) (canonEdge F₀ v m d) = canonEdge F₀ v m d),
        x = edgeClass P g (canonEdge F₀ v m d) hfix} ≤ (residueToQuot P).range := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨m, d, g, hfix, rfl⟩
    by_cases hd0 : d = 0
    · subst hd0
      exact ⟨0, by rw [map_zero, edgeClass_degenerate P g (canonEdge F₀ v m 0) hfix rfl]⟩
    · let u := edgeDet F₀ v (canonEdge F₀ v m d) (P.elemDToGL g) hfix
      refine ⟨Additive.ofMul u, ?_⟩
      rw [← hm_const m u, ← edgeClass_canonEdge_d_eq_one P m (d := d) (by omega) u]
      refine (edgeClass_eq_of_edgeDet_eq P (canonEdge F₀ v m d) hfix _ ?_).symm
      have hd := edgeDet_canonPair_diagLift P m 0 d (Nat.zero_le d)
        (show (1 : ℕ) ≠ d + 1 by omega) (by omega) (by omega) u (by omega)
      rw [hd, ite_eq_left (by omega)]
  intro q
  exact hle (mem_closure_canonEdgeClass P q)

/-- **Functoriality of `residueToQuot`** under nested local split pairs `P₁ ≤ P₂`
(`\label{thm:gqk2-tpr-residue-surj}`). -/
theorem localSplitQuotMap_residueToQuot {P₁ P₂ : LocalSplitPair F₀ v}
    (hC : P₁.C ≤ P₂.C) (hD : P₁.D ≤ P₂.D) (u : Additive (kv F₀ v)ˣ) :
    localSplitQuotMap hC hD (residueToQuot P₁ u) = residueToQuot P₂ u := by
  dsimp only [residueToQuot, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [edgeClass_natural hC hD]
  refine edgeClass_eq_of_edgeDet_eq P₂ (canonEdge F₀ v 0 1) _ _ ?_
  have hd1 := edgeDet_canonPair_diagLift P₁ 0 0 1 (by omega) (show (1 : ℕ) ≠ 2 by omega)
    (by omega) (by omega) u.toMul (by omega)
  have hd2 := edgeDet_canonPair_diagLift P₂ 0 0 1 (by omega) (show (1 : ℕ) ≠ 2 by omega)
    (by omega) (by omega) u.toMul (by omega)
  have hfix1 : actEdge F₀ v (P₁.elemDToGL (diagLift P₁ (show (1 : ℕ) ≠ 2 by omega) u.toMul))
      (canonEdge F₀ v 0 1) = canonEdge F₀ v 0 1 :=
    actEdge_canonPair_eq
      (diagLift_fixes_canonLat P₁ (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u.toMul 0 0)
      (diagLift_fixes_canonLat P₁ (show (1 : ℕ) ≠ 2 by omega) (by omega) (by omega) u.toMul 0 1)
  have heq : ∀ (g : TauCeti.StableGeneralLinearGroup F₀)
      (hg : g = P₁.elemDToGL (diagLift P₁ (show (1 : ℕ) ≠ 2 by omega) u.toMul))
      (hf : actEdge F₀ v g (canonEdge F₀ v 0 1) = canonEdge F₀ v 0 1),
      edgeDet F₀ v (canonEdge F₀ v 0 1) g hf =
        edgeDet F₀ v (canonEdge F₀ v 0 1)
          (P₁.elemDToGL (diagLift P₁ (show (1 : ℕ) ≠ 2 by omega) u.toMul)) hfix1 := by
    rintro g rfl hf; rfl
  rw [heq _ (elemDToGL_elemDIncl hD _) _, hd1, hd2]

/-- Ground witness for `residueToQuot_surjective` and `edgeDet_one` over `ℚ`
(`\label{prop:gqk2-tpr-ground}`). -/
theorem ground_tame_parahoric_residue (v : HeightOneSpectrum (𝓞 ℚ)) (P : LocalSplitPair ℚ v) :
    Function.Surjective (residueToQuot P) ∧
      edgeDet ℚ v (canonEdge ℚ v 0 1) 1 (actEdge_one ℚ v (canonEdge ℚ v 0 1)) = 1 :=
  ⟨residueToQuot_surjective P, edgeDet_one ℚ v (canonEdge ℚ v 0 1)⟩

end ResidueSurjection

end PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameParahoricResidue
