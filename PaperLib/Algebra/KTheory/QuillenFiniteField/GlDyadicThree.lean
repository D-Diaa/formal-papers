/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicTwo
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlStableDyadic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomCompare
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicImage
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlSylowWreath

/-!
# Quillen's All-Rank and Stable Mod-`2` Cohomology of `GL_N(𝔽_q)` (`q ≡ 3 (mod 4)`)

Proves Quillen (1972) §7 (Theorem 5) for every finite field `F` with `4 ∣ |F| + 1` and ALL ranks
`N : ℕ`:
1. **All-Rank Elementary Abelian `E_N`-Detection (`dyadicThreeElemTwo_detection`)**:
   Combines the coprime-index Sylow `2`-subgroup `P_N = SylowBlockWreath SD 2 (N / 2) × E_{N % 2}`,
   the universal block-DFT wreath detection theorem (`GlSylowWreath.sylowBlockWreath_detection`),
   the Künneth product-detection lemmas (`GlCohomCompare`), and rank-`2` `E_2`-detection
   (`GlDyadicTwo.dyadicThreeElemTwo_detection_two`) to prove injectivity of
   `H^*(GL_N(F); 𝔽₂) → H^*(E_N; 𝔽₂)` for every `N : ℕ`.
2. **Exact Image Characterization (`mem_range_dyadicOddQToElemTwo_of_symm_and_pairFour`)**:
   Uses the `𝔽₂`-linear bijection `eSq : PolyExtAlg (ZMod 2) N ≃ₗ[ZMod 2] MvPolynomial (Fin N)
   (ZMod 2)`, diagonal vanishing from the pairwise degree-mod-`4` condition `PairFourCond`, and the
   characteristic-free Solomon theorem (`GlCohomSolomon.mem_range_solomonHom_iff`) to prove that
   every symmetric polynomial in `(ZMod 2)[w_1, …, w_N]` satisfying `PairFourCond` lies in the image
   of `dyadicOddQToElemTwo N`.
3. **All-Rank & Stable Isomorphisms (`glCohomologyRingEquivDyadicThree`,
   `glCohomologyRingEquivDyadicThree_compat`, `stableGLCohomologyEquivDyadicThree`,
   `stableGLCohomologyLinearEquivDyadicThreeLangFrob`)**:
   Establishes `H^*(GL_N(F); 𝔽₂) ≃ₐ[𝔽₂] DyadicOddQAlg N` for every `N : ℕ`, compatibility with
   `glStabHom` and `dyadicStabProjLe`, the pure-polynomial stable algebra isomorphism
   `StableGLCohomologyRing F 2 ≃ₐ[𝔽₂] (ZMod 2)[c_2, c_4, …, e_1, e_2, …]`, and the graded
   `𝔽₂`-linear equivalence with `LangFrobeniusCohomology.langFrobCohomologyEquivTensorModTwo`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §7, Theorem 5.
-/

public noncomputable section

open CategoryTheory Matrix
open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

open PolyExteriorDga

/-! ### 1. All-Rank Elementary Abelian `E_N`-Detection (`4 ∣ q + 1`) -/

section DyadicThreeDetection

variable (F : Type) [Field F] [Fintype F]

/-- **All-Rank Elementary Abelian `E_N`-Detection (`4 ∣ q + 1`)**: for EVERY finite field `F` with
`4 ∣ |F| + 1` and EVERY rank `N : ℕ` (including `N ≥ 2`), the cohomology ring restriction
`H^*(GL_N(F); ZMod 2) → H^*(E_N; ZMod 2)` is INJECTIVE! -/
theorem dyadicThreeElemTwo_detection (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    Function.Injective
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  let m := N / 2
  have hm : m * 2 ≤ N := Nat.div_mul_le_self N 2
  let SD := dyadicThreeSD F hq4
  let E_rem := ElemAbelianTwo (N - m * 2)
  let P := dyadicThreeSylowSubgroup F hq4 N
  apply cohomologyRingMap_subtype_injective_of_coprime 2 P (dyadicThreeSylow_coprime_index F hq4 N)
  rw [map_zero]
  -- Reduce from `P.subtype` to `dyadicThreeSylowHom F hq4 N`:
  let eP : DyadicThreeSylowGrp F hq4 N ≃* P :=
    MulEquiv.ofBijective (dyadicThreeSylowHom F hq4 N).rangeRestrict
      ⟨fun _ _ h ↦ dyadicThreeSylowHom_injective F hq4 N (congrArg Subtype.val h),
       (dyadicThreeSylowHom F hq4 N).rangeRestrict_surjective⟩
  suffices hSyl : groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicThreeSylowHom F hq4 N) y = 0 by
    have hfac : P.subtype = (dyadicThreeSylowHom F hq4 N).comp eP.symm.toMonoidHom :=
      MonoidHom.ext fun g ↦ by
        change g.1 = (eP (eP.symm g)).1; rw [eP.apply_symm_apply]
    rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hSyl, map_zero]
  -- Apply `sylowBlockWreath_detection` to `SD ≤ GL_2(F)` with central `-I_2`:
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  have hneg1_SD : (-1 : Matrix.GeneralLinearGroup (Fin 2) F) ∈ SD := by
    rw [← dyadicThreeX_pow_half F hq4]
    exact Subgroup.pow_mem _ (dyadicThreeX_mem_SD F hq4) _
  let z₀ : CyclicGrp 2 →* SD :=
    { toFun := fun c ↦ if Multiplicative.toAdd c = 0 then 1 else ⟨-1, hneg1_SD⟩
      map_one' := by simp
      map_mul' := fun a b ↦ by
        apply Subtype.ext
        rw [toAdd_mul]
        rcases h01 (Multiplicative.toAdd a) with ha | ha <;>
          rcases h01 (Multiplicative.toAdd b) with hb | hb <;>
          simp [ha, hb, h11, h10] }
  have hz₀_comm : ∀ c h, z₀ c * h = h * z₀ c := fun c h ↦ by
    apply Subtype.ext; dsimp only [z₀, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs <;> simp
  have hz₀_mat : ∀ c : CyclicGrp 2, (SD.subtype (z₀ c)).1 =
      (((-1 : Fˣ) : F) ^ (Multiplicative.toAdd c).val) • 1 := fun c ↦ by
    dsimp only [z₀, Subgroup.coe_subtype, MonoidHom.coe_mk, OneHom.coe_mk]
    rcases h01 (Multiplicative.toAdd c) with h0 | h1
    · rw [h0, ite_eq_left rfl]; simp
    · rw [h1, ite_eq_right h10]; simp [show (1 : ZMod 2).val = 1 from rfl]
  let emb : Matrix.GeneralLinearGroup (Fin (m * 2)) F →* Matrix.GeneralLinearGroup (Fin N) F :=
    (glBlockPad (m * 2) N hm).comp (MonoidHom.inl _ _)
  let embRem : E_rem →* Matrix.GeneralLinearGroup (Fin N) F :=
    (glBlockPad (m * 2) N hm).comp ((MonoidHom.inr _ _).comp (dyadicThreeElemTwoHom F hq4 _))
  have hcomm : ∀ M e, emb M * embRem e = embRem e * emb M := fun M e ↦ by
    dsimp only [emb, embRem, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    rw [← map_mul, ← map_mul]; simp
  have h2unit : IsUnit (2 : F) :=
    Ne.isUnit (two_cast_ne_zero_of_four_dvd_succ F hq4)
  have hsum : ∀ a : ZMod 2, a ≠ 0 → ∑ b : ZMod 2, ((-1 : Fˣ) : F) ^ (a.val * b.val) = 0 := by
    intro a ha
    have ha1 : a = 1 := (h01 a).resolve_left ha
    subst ha1
    change ∑ b : Fin 2, ((-1 : Fˣ) : F) ^ ((1 : ZMod 2).val * b.val) = 0
    rw [Fin.sum_univ_two]; simp [show (1 : ZMod 2).val = 1 from rfl]
  have hsylow_eq : dyadicThreeSylowHom F hq4 N =
      prodCommHom (emb.comp (sylowBlockWreathMatHom 2 m 2 SD.subtype)) embRem
        (fun _ e ↦ hcomm _ e) :=
    MonoidHom.ext fun ⟨w, r⟩ ↦ by
      rw [dyadicThreeSylowHom_eq, prodCommHom_apply]
      dsimp only [emb, embRem, MonoidHom.comp_apply, MonoidHom.prodMap, MonoidHom.prod_apply,
        MonoidHom.coe_fst, MonoidHom.coe_snd, MonoidHom.inl_apply, MonoidHom.inr_apply]
      rw [← map_mul]; simp; rfl
  rw [hsylow_eq]
  refine sylowBlockWreath_detection 2 m 2 SD.subtype (-1 : Fˣ) (by simp) h2unit hsum
    z₀ hz₀_comm hz₀_mat emb embRem hcomm y ?_
  -- Reduce base `(Fin m → SD) × E_rem` to `(Fin m → GL_2(F)) × E_rem`, then Künneth + Rank 2!
  let baseGL : (Fin m → Matrix.GeneralLinearGroup (Fin 2) F) × E_rem →*
      Matrix.GeneralLinearGroup (Fin N) F :=
    prodCommHom (emb.comp (blockDiagMatHom m 2 (MonoidHom.id _))) embRem (fun _ e ↦ hcomm _ e)
  have hfac_SD : prodCommHom (emb.comp (blockDiagMatHom m 2 SD.subtype)) embRem
        (fun _ e ↦ hcomm _ e) =
      baseGL.comp ((MonoidHom.pi fun q ↦ SD.subtype.comp (Pi.evalMonoidHom _ q)).prodMap
        (MonoidHom.id E_rem)) :=
    MonoidHom.ext fun ⟨f, e⟩ ↦ by
      dsimp only [baseGL]
      rw [MonoidHom.comp_apply, prodCommHom_apply, prodCommHom_apply]
      dsimp only [MonoidHom.comp_apply, MonoidHom.prodMap, MonoidHom.prod_apply,
        MonoidHom.coe_fst, MonoidHom.coe_snd, MonoidHom.id_apply]
      congr 2; apply Units.ext; ext a b; simp [blockDiagMatHom_val_apply]
  rw [hfac_SD, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
  suffices hGL0 : groupCohomology.cohomologyRingMap (k := ZMod 2) baseGL y = 0 by
    rw [hGL0, map_zero]
  let piE2 : (Fin m → ElemAbelianTwo 2) →* (Fin m → Matrix.GeneralLinearGroup (Fin 2) F) :=
    MonoidHom.pi fun q ↦ (dyadicThreeElemTwoHom F hq4 2).comp
      (Pi.evalMonoidHom (fun _ : Fin m ↦ ElemAbelianTwo 2) q)
  have hpiE2_inj : Function.Injective (groupCohomology.cohomologyRingMap (k := ZMod 2) piE2) :=
    groupCohomologyKunneth_injective_piMap (k := ZMod 2)
      (fun _ : Fin m ↦ dyadicThreeElemTwoHom F hq4 2)
      (fun _ ↦ dyadicThreeElemTwo_detection_two F hq4)
  have hid_inj : Function.Injective
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (MonoidHom.id E_rem)) := by
    rw [groupCohomology.cohomologyRingMap_id]; exact Function.injective_id
  have hprod_inj : Function.Injective (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (piE2.prodMap (MonoidHom.id E_rem))) :=
    groupCohomologyKunneth_injective_prodMap (k := ZMod 2) piE2 (MonoidHom.id E_rem)
      hpiE2_inj hid_inj
  apply hprod_inj
  rw [map_zero, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
  let ePad : Fin (m * 2) ⊕ Fin (N - m * 2) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  let toEN : (Fin m → ElemAbelianTwo 2) × E_rem →* ElemAbelianTwo N :=
    { toFun := fun p i ↦
        match ePad.symm i with
        | Sum.inl k => p.1 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        | Sum.inr t => p.2 t
      map_one' := funext fun i ↦ by cases ePad.symm i <;> rfl
      map_mul' := fun a b ↦ funext fun i ↦ by
        cases h : ePad.symm i with
        | inl _ => simp [h]
        | inr _ => simp [h]; rfl }
  have hcomp_EN : baseGL.comp (piE2.prodMap (MonoidHom.id E_rem)) =
      (dyadicThreeElemTwoHom F hq4 N).comp toEN := by
    ext ⟨f, e⟩ i j
    simp only [baseGL, prodCommHom_apply, emb, embRem, MonoidHom.comp_apply, MonoidHom.prodMap,
      MonoidHom.prod_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, MonoidHom.id_apply,
      MonoidHom.inl_apply, MonoidHom.inr_apply]
    rw [← map_mul, show (blockDiagMatHom m 2 (MonoidHom.id _) (piE2 f), (1 : _)) *
        ((1 : _), dyadicThreeElemTwoHom F hq4 (N - m * 2) e) =
        (blockDiagMatHom m 2 (MonoidHom.id _) (piE2 f),
          dyadicThreeElemTwoHom F hq4 (N - m * 2) e) by simp,
      glBlockPad_val_apply]
    rw [dyadicThreeElemTwoHom_apply F hq4 N, glDiagUnits_val]
    change Matrix.fromBlocks (blockDiagMatHom m 2 (MonoidHom.id _) (piE2 f)).1 0 0
      (dyadicThreeElemTwoHom F hq4 (N - m * 2) e).1 (ePad.symm i) (ePad.symm j) = _
    cases hi : ePad.symm i with
    | inl pi =>
      cases hj : ePad.symm j with
      | inr tj =>
        have hij : i ≠ j := fun h ↦ by rw [h, hj] at hi; cases hi
        simp [hij]
      | inl pj =>
        simp only [Matrix.fromBlocks_apply₁₁, blockDiagMatHom_val_apply, MonoidHom.id_apply]
        rcases hpi : finProdFinEquiv.symm pi with ⟨qi, ri⟩
        rcases hpj : finProdFinEquiv.symm pj with ⟨qj, rj⟩
        by_cases hq : qi = qj
        · subst hq
          rw [ite_eq_left rfl]
          change (dyadicThreeElemTwoHom F hq4 2 (f qi)).1 ri rj = _
          rw [dyadicThreeElemTwoHom_apply, glDiagUnits_val]
          by_cases hr : ri = rj
          · subst hr
            have hpij : pi = pj := finProdFinEquiv.symm.injective (hpi.trans hpj.symm)
            have hij : i = j := ePad.symm.injective (hi.trans (hpij ▸ hj).symm)
            subst hij
            simp only [Matrix.diagonal_apply_eq, toEN, MonoidHom.coe_mk, OneHom.coe_mk, hi, hpi]
          · have hij : i ≠ j := fun h ↦ by
              have hpij : pi = pj := Sum.inl.inj (hi.symm.trans (h ▸ hj))
              rw [hpij, hpj] at hpi; exact hr (congrArg Prod.snd hpi).symm
            simp [hr, hij]
        · rw [ite_eq_right hq]
          have hij : i ≠ j := fun h ↦ by
            have hpij : pi = pj := Sum.inl.inj (hi.symm.trans (h ▸ hj))
            rw [hpij, hpj] at hpi; exact hq (congrArg Prod.fst hpi).symm
          simp [hij]
    | inr ti =>
      cases hj : ePad.symm j with
      | inl pj =>
        have hij : i ≠ j := fun h ↦ by rw [h, hj] at hi; cases hi
        simp [hij]
      | inr tj =>
        simp only [Matrix.fromBlocks_apply₂₂, dyadicThreeElemTwoHom_apply, glDiagUnits_val]
        by_cases ht : ti = tj
        · subst ht
          have hij : i = j := ePad.symm.injective (hi.trans hj.symm)
          subst hij; simp [toEN, hi]
        · have hij : i ≠ j := fun h ↦ ht (Sum.inr.inj (hi.symm.trans (h ▸ hj)))
          simp [ht, hij]
  rw [hcomp_EN, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hy, map_zero]

end DyadicThreeDetection


/-! ### 3. Cohomological `PairFourCond` via `GL_2(F) × E_{N-2}` and Künneth -/

section DyadicThreeImageCohom

variable (F : Type) [Field F] [Fintype F]

private lemma pairFourCond_res_dyadicThreeElemTwo (hq4 : 4 ∣ Fintype.card F + 1)
    {N : ℕ} (h2 : 2 ≤ N)
    (u : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F)) :
    PairFourCond h2 ((elemAbelianTwoCohomologyRingEquiv N).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N) u)) := by
  let ePad : Fin 2 ⊕ Fin (N - 2) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h2))
  let embBlock : Matrix.GeneralLinearGroup (Fin 2) F × ElemAbelianTwo (N - 2) →*
      Matrix.GeneralLinearGroup (Fin N) F :=
    (glBlockPad 2 N h2).comp ((MonoidHom.id _).prodMap (dyadicThreeElemTwoHom F hq4 (N - 2)))
  -- Diagonal `C_2 →* GL_2(F)` sending generator to `-I_2`:
  let diagC2 : CyclicGrp 2 →* ElemAbelianTwo 2 :=
    MonoidHom.pi fun _ : Fin 2 ↦ MonoidHom.id (CyclicGrp 2)
  let eOpt : CyclicGrp 2 × ElemAbelianTwo (N - 2) →* ElemAbelianTwo N :=
    { toFun := fun p i ↦
        match ePad.symm i with
        | Sum.inl _ => p.1
        | Sum.inr j => p.2 j
      map_one' := funext fun i ↦ by cases ePad.symm i <;> simp
      map_mul' := fun _ _ ↦ funext fun i ↦ by cases h : ePad.symm i <;> simp [h] }
  have hcomm_blk : embBlock.comp (((dyadicThreeElemTwoHom F hq4 2).comp diagC2).prodMap
      (MonoidHom.id (ElemAbelianTwo (N - 2)))) =
      (dyadicThreeElemTwoHom F hq4 N).comp eOpt := by
    ext ⟨c, r⟩ i j
    simp only [embBlock, MonoidHom.comp_apply, MonoidHom.prodMap, MonoidHom.prod_apply,
      MonoidHom.coe_fst, MonoidHom.coe_snd, MonoidHom.id_apply, glBlockPad_val_apply,
      dyadicThreeElemTwoHom_apply]
    change Matrix.fromBlocks (glDiagUnits (fun k ↦ dyadicThreeSignUnit F hq4 (diagC2 c k))).1 0 0
      (glDiagUnits (fun k ↦ dyadicThreeSignUnit F hq4 (r k))).1 (ePad.symm i) (ePad.symm j) =
      (glDiagUnits (fun k ↦ dyadicThreeSignUnit F hq4 (eOpt (c, r) k))).1 i j
    cases hi : ePad.symm i with
    | inl a =>
      cases hj : ePad.symm j with
      | inl b =>
        by_cases hab : a = b
        · subst hab
          have hij : i = j := ePad.symm.injective (hi.trans hj.symm)
          subst hij; simp [glDiagUnits_val, diagC2, eOpt, hi]
        · have hij : i ≠ j := fun h ↦ hab (Sum.inl.inj (hi.symm.trans (h ▸ hj)))
          simp [glDiagUnits_val, hab, hij]
      | inr b =>
        have hij : i ≠ j := fun h ↦ by rw [h, hj] at hi; cases hi
        simp [glDiagUnits_val, hij]
    | inr a =>
      cases hj : ePad.symm j with
      | inl b =>
        have hij : i ≠ j := fun h ↦ by rw [h, hj] at hi; cases hi
        simp [glDiagUnits_val, hij]
      | inr b =>
        by_cases hab : a = b
        · subst hab
          have hij : i = j := ePad.symm.injective (hi.trans hj.symm)
          subst hij; simp [glDiagUnits_val, eOpt, hi]
        · have hij : i ≠ j := fun h ↦ hab (Sum.inr.inj (hi.symm.trans (h ▸ hj)))
          simp [glDiagUnits_val, hab, hij]
  -- Map `CohomologyRing (ZMod 2) (C_2 × E_{N-2}) →ₐ[ZMod 2] MvPolynomial (Option (Fin (N - 2)))`:
  let eCard : Option (Fin (N - 2)) ≃ Fin (N - 2 + 1) := Equiv.optionEquivSumPUnit.{0, 0} _ |>.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit.{1, 1} (Fin 1)).symm) |>.trans finSumFinEquiv
  let eGrp : ElemAbelianTwo (N - 2 + 1) ≃* CyclicGrp 2 × ElemAbelianTwo (N - 2) :=
    { toFun := fun f ↦ (f (eCard none), fun j ↦ f (eCard (some j)))
      invFun := fun p k ↦ Option.elim (eCard.symm k) p.1 p.2
      left_inv := fun f ↦ funext fun k ↦ by
        dsimp only
        cases h : eCard.symm k with
        | none => exact congrArg f (by rw [← h, eCard.apply_symm_apply])
        | some j => exact congrArg f (by rw [← h, eCard.apply_symm_apply])
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp)
      map_mul' := fun _ _ ↦ rfl }
  let toOpt : groupCohomology.CohomologyRing (ZMod 2) (CyclicGrp 2 × ElemAbelianTwo (N - 2))
      →ₐ[ZMod 2] MvPolynomial (Option (Fin (N - 2))) (ZMod 2) :=
    (MvPolynomial.rename eCard.symm).comp
      ((elemAbelianTwoCohomologyRingEquiv (N - 2 + 1)).symm.toAlgHom.comp
        (groupCohomology.cohomologyRingMap (k := ZMod 2) eGrp.toMonoidHom))
  have htoOpt_fst : ∀ p : Polynomial (ZMod 2),
      toOpt (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (MonoidHom.fst (CyclicGrp 2) (ElemAbelianTwo (N - 2)))
        (cyclicTwoCohomologyRingEquivPoly p)) =
      Polynomial.aeval (MvPolynomial.X none) p := by
    have hhom : (toOpt.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (MonoidHom.fst (CyclicGrp 2) (ElemAbelianTwo (N - 2))))).comp
        cyclicTwoCohomologyRingEquivPoly.toAlgHom = Polynomial.aeval (MvPolynomial.X none) := by
      refine Polynomial.algHom_ext ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        cyclicTwoCohomologyRingEquivPoly_X, Polynomial.aeval_X]
      dsimp only [toOpt]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply,
        ← groupCohomology.cohomologyRingMap_comp]
      have hcomp : (MonoidHom.fst (CyclicGrp 2) (ElemAbelianTwo (N - 2))).comp eGrp.toMonoidHom =
          Pi.evalMonoidHom (fun _ : Fin (N - 2 + 1) ↦ CyclicGrp 2) (eCard none) :=
        MonoidHom.ext fun _ ↦ rfl
      rw [hcomp, ← elemAbelianTwoCohomologyRingEquiv_X (N - 2 + 1) (eCard none),
        AlgEquiv.symm_apply_apply, MvPolynomial.rename_X, Equiv.symm_apply_apply]
    exact fun p ↦ AlgHom.congr_fun hhom p
  have htoOpt_snd : ∀ q : MvPolynomial (Fin (N - 2)) (ZMod 2),
      toOpt (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (MonoidHom.snd (CyclicGrp 2) (ElemAbelianTwo (N - 2)))
        (elemAbelianTwoCohomologyRingEquiv (N - 2) q)) =
      MvPolynomial.rename Option.some q := by
    have hhom : (toOpt.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (MonoidHom.snd (CyclicGrp 2) (ElemAbelianTwo (N - 2))))).comp
        (elemAbelianTwoCohomologyRingEquiv (N - 2)).toAlgHom = MvPolynomial.rename Option.some := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        elemAbelianTwoCohomologyRingEquiv_X, MvPolynomial.rename_X]
      dsimp only [toOpt]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply,
        ← groupCohomology.cohomologyRingMap_comp, ← AlgHom.comp_apply,
        ← groupCohomology.cohomologyRingMap_comp]
      have hcomp : (Pi.evalMonoidHom (fun _ : Fin (N - 2) ↦ CyclicGrp 2) j).comp
          ((MonoidHom.snd (CyclicGrp 2) (ElemAbelianTwo (N - 2))).comp eGrp.toMonoidHom) =
          Pi.evalMonoidHom (fun _ : Fin (N - 2 + 1) ↦ CyclicGrp 2) (eCard (some j)) :=
        MonoidHom.ext fun _ ↦ rfl
      rw [hcomp, ← elemAbelianTwoCohomologyRingEquiv_X (N - 2 + 1) (eCard (some j)),
        AlgEquiv.symm_apply_apply, MvPolynomial.rename_X, Equiv.symm_apply_apply]
    exact fun q ↦ AlgHom.congr_fun hhom q
  have htoOpt_eOpt : (toOpt.comp (groupCohomology.cohomologyRingMap (k := ZMod 2) eOpt)).comp
      (elemAbelianTwoCohomologyRingEquiv N).toAlgHom = evalEq01 h2 := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change toOpt (groupCohomology.cohomologyRingMap (k := ZMod 2) eOpt
        (elemAbelianTwoCohomologyRingEquiv N (MvPolynomial.X i))) = evalEq01 h2 (MvPolynomial.X i)
    rw [elemAbelianTwoCohomologyRingEquiv_X, evalEq01_X,
      ← AlgHom.comp_apply (groupCohomology.cohomologyRingMap (k := ZMod 2) eOpt),
      ← groupCohomology.cohomologyRingMap_comp]
    by_cases hi : i.val < 2
    · rw [dite_eq_left hi]
      have hhi : ePad.symm i = Sum.inl ⟨i.val, hi⟩ := ePad.injective <| by
        rw [ePad.apply_symm_apply]; apply Fin.ext; simp [ePad]
      have hcomp : (Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) i).comp eOpt =
          MonoidHom.fst (CyclicGrp 2) (ElemAbelianTwo (N - 2)) := by
        ext ⟨c, r⟩; simp [eOpt, hhi]
      rw [hcomp, ← cyclicTwoCohomologyRingEquivPoly_X, htoOpt_fst, Polynomial.aeval_X]
    · rw [dite_eq_right hi]
      have hhi : ePad.symm i = Sum.inr ⟨i.val - 2, by omega⟩ := ePad.injective <| by
        rw [ePad.apply_symm_apply]; apply Fin.ext; simp [ePad]; omega
      have hcomp : (Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) i).comp eOpt =
          (Pi.evalMonoidHom (fun _ : Fin (N - 2) ↦ CyclicGrp 2) ⟨i.val - 2, by omega⟩).comp
            (MonoidHom.snd (CyclicGrp 2) (ElemAbelianTwo (N - 2))) := by
        ext ⟨c, r⟩; simp [eOpt, hhi]
      rw [hcomp, groupCohomology.cohomologyRingMap_comp,
        AlgHom.comp_apply (φ₁ := groupCohomology.cohomologyRingMap (k := ZMod 2)
          (MonoidHom.snd (CyclicGrp 2) (ElemAbelianTwo (N - 2)))),
        ← elemAbelianTwoCohomologyRingEquiv_X (N - 2) ⟨i.val - 2, by omega⟩, htoOpt_snd,
        MvPolynomial.rename_X]
  -- Expand `embBlock^* u` via Künneth and check `4 ∣ d none` on every pure tensor!
  let eKun := groupCohomologyKunnethEquiv (ZMod 2)
    (Matrix.GeneralLinearGroup (Fin 2) F) (ElemAbelianTwo (N - 2))
  obtain ⟨z, hz⟩ := eKun.surjective (groupCohomology.cohomologyRingMap (k := ZMod 2) embBlock u)
  have hev_eq : evalEq01 h2 ((elemAbelianTwoCohomologyRingEquiv N).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N) u)) =
      toOpt (groupCohomologyKunnethMap (ZMod 2) (CyclicGrp 2) (ElemAbelianTwo (N - 2))
        (TensorProduct.map
          (groupCohomology.cohomologyRingMap (k := ZMod 2)
            ((dyadicThreeElemTwoHom F hq4 2).comp diagC2)).toLinearMap
          LinearMap.id z)) := by
    have hstep := AlgHom.congr_fun htoOpt_eOpt ((elemAbelianTwoCohomologyRingEquiv N).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N) u))
    change toOpt (groupCohomology.cohomologyRingMap (k := ZMod 2) eOpt
        (elemAbelianTwoCohomologyRingEquiv N ((elemAbelianTwoCohomologyRingEquiv N).symm
          (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N) u)))) =
      _ at hstep
    rw [AlgEquiv.apply_symm_apply,
      ← AlgHom.comp_apply (groupCohomology.cohomologyRingMap (k := ZMod 2) eOpt),
      ← groupCohomology.cohomologyRingMap_comp, ← hcomm_blk,
      groupCohomology.cohomologyRingMap_comp,
      AlgHom.comp_apply (φ₁ := groupCohomology.cohomologyRingMap (k := ZMod 2)
        (((dyadicThreeElemTwoHom F hq4 2).comp diagC2).prodMap
          (MonoidHom.id (ElemAbelianTwo (N - 2))))),
      ← hz, groupCohomologyKunnethEquiv_apply, groupCohomologyKunnethMap_naturality] at hstep
    rw [← hstep]; congr 4; rw [groupCohomology.cohomologyRingMap_id]; rfl
  -- Show every `d ∈ support (RHS)` has `4 ∣ d none`:
  suffices hsupp : ∀ w : groupCohomology.CohomologyRing (ZMod 2)
        (Matrix.GeneralLinearGroup (Fin 2) F) ⊗[ZMod 2]
        groupCohomology.CohomologyRing (ZMod 2) (ElemAbelianTwo (N - 2)),
      ∀ d ∈ (toOpt (groupCohomologyKunnethMap (ZMod 2) (CyclicGrp 2) (ElemAbelianTwo (N - 2))
        (TensorProduct.map
          (groupCohomology.cohomologyRingMap (k := ZMod 2)
            ((dyadicThreeElemTwoHom F hq4 2).comp diagC2)).toLinearMap
          LinearMap.id w))).support, 4 ∣ d none by
    intro d hd; rw [hev_eq] at hd; exact hsupp z d hd
  intro w
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ =>
    intro d hd
    simp only [map_add] at hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with ha | hb
    · exact h₁ d ha
    · exact h₂ d hb
  | tmul α β =>
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      groupCohomologyKunnethMap_tmul, map_mul]
    -- Map `α ∈ H^*(GL_2(F); 𝔽₂)` via `glCohomologyRingEquivDyadicThreeTwo` to `DyadicOddQAlg 2`:
    set a2 : DyadicOddQAlg 2 := glCohomologyRingEquivDyadicThreeTwo F hq4 α
    have hα_res : groupCohomology.cohomologyRingMap (k := ZMod 2)
        ((dyadicThreeElemTwoHom F hq4 2).comp diagC2) α =
        cyclicTwoCohomologyRingEquivPoly
          (MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial (ZMod 2)))
            (dyadicOddQToElemTwo 2 a2)) := by
      rw [groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
      have hcompat := glCohomologyRingEquivDyadicThreeTwo_compat F hq4 α
      have hres2 : groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicThreeElemTwoHom F hq4 2) α =
          elemAbelianTwoCohomologyRingEquiv 2 (dyadicOddQToElemTwo 2 a2) :=
        (elemAbelianTwoCohomologyRingEquiv 2).symm.injective (by
          rw [AlgEquiv.symm_apply_apply]; exact hcompat.symm)
      rw [hres2]
      have hhom : (groupCohomology.cohomologyRingMap (k := ZMod 2) diagC2).comp
          (elemAbelianTwoCohomologyRingEquiv 2).toAlgHom =
          cyclicTwoCohomologyRingEquivPoly.toAlgHom.comp
            (MvPolynomial.aeval fun _ : Fin 2 ↦ (Polynomial.X : Polynomial (ZMod 2))) := by
        refine MvPolynomial.algHom_ext fun k ↦ ?_
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
          elemAbelianTwoCohomologyRingEquiv_X, MvPolynomial.aeval_X,
          cyclicTwoCohomologyRingEquivPoly_X, ← AlgHom.comp_apply,
          ← groupCohomology.cohomologyRingMap_comp]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin 2 ↦ CyclicGrp 2) k).comp diagC2 =
            MonoidHom.id _ := MonoidHom.ext fun _ ↦ rfl
        rw [hcomp, groupCohomology.cohomologyRingMap_id, AlgHom.id_apply]
      exact AlgHom.congr_fun hhom _
    rw [hα_res, htoOpt_fst,
      ← (elemAbelianTwoCohomologyRingEquiv (N - 2)).apply_symm_apply β, htoOpt_snd]
    -- Show `aeval (X none) (aeval (fun _ ↦ X) (dyadicOddQToElemTwo 2 a2))` has `4 ∣ d none`:
    have h4_left : ∀ e ∈ (Polynomial.aeval (MvPolynomial.X none :
        MvPolynomial (Option (Fin (N - 2))) (ZMod 2))
        (MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial (ZMod 2)))
          (dyadicOddQToElemTwo 2 a2))).support, 4 ∣ e none := by
      -- Map `evalEq01 (le_refl 2)` into `Option (Fin (N - 2))` via `Option.elim · none Fin.elim0`:
      let liftFn : Option (Fin 0) → Option (Fin (N - 2)) :=
        fun x ↦ match x with | none => none | some j => Fin.elim0 j
      let liftNone : MvPolynomial (Option (Fin 0)) (ZMod 2) →ₐ[ZMod 2]
          MvPolynomial (Option (Fin (N - 2))) (ZMod 2) :=
        MvPolynomial.rename liftFn
      have hfacL : (Polynomial.aeval (MvPolynomial.X none :
            MvPolynomial (Option (Fin (N - 2))) (ZMod 2))).comp
          (MvPolynomial.aeval fun _ : Fin 2 ↦ (Polynomial.X : Polynomial (ZMod 2))) =
          liftNone.comp (evalEq01 (le_refl 2)) := by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, Polynomial.aeval_X,
          evalEq01_X]
        fin_cases i <;> simp [liftNone, liftFn]
      rw [← AlgHom.comp_apply, hfacL, AlgHom.comp_apply]
      intro e he
      rw [MvPolynomial.as_sum (evalEq01 (le_refl 2) (dyadicOddQToElemTwo 2 a2)), map_sum] at he
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum he) with ⟨u, hu, heu⟩
      dsimp only [liftNone] at heu
      rw [MvPolynomial.rename_monomial] at heu
      have he_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset heu)
      rw [he_eq]
      have hval : (Finsupp.mapDomain liftFn u) none = u none := by
        have hu_eq : u = Finsupp.single none (u none) :=
          Finsupp.ext fun x ↦ match x with
          | none => by simp
          | some j => Fin.elim0 j
        rw [hu_eq, Finsupp.mapDomain_single]; simp [liftFn]
      rw [hval]
      exact pairFourCond_dyadicOddQToElemTwo (le_refl 2) a2 u hu
    intro d hd
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨e₁, he₁, e₂, he₂, rfl⟩
    have he₂_none : e₂ none = 0 := by
      rw [MvPolynomial.as_sum ((elemAbelianTwoCohomologyRingEquiv (N - 2)).symm β), map_sum] at he₂
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum he₂) with ⟨u, _, heu⟩
      rw [MvPolynomial.rename_monomial] at heu
      have h := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset heu)
      rw [h]; exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    rw [Finsupp.add_apply, he₂_none, add_zero]
    exact h4_left e₁ he₁

end DyadicThreeImageCohom

/-! ### 4. All-Rank & Stable Mod-`2` Cohomology Isomorphisms (`4 ∣ q + 1`) -/

section DyadicThreeMain

variable (F : Type) [Field F] [Fintype F]

/-- All-rank `ZMod 2`-algebra homomorphism
`DyadicOddQAlg N →ₐ[ZMod 2] CohomologyRing (ZMod 2) (GL (Fin N) F)` when `4 ∣ |F| + 1`,
sending `dyadicC N k ↦ dyadicThreeCGen F hq4 N k` and `dyadicE N k ↦ dyadicThreeEGen F hq4 N k`. -/
def dyadicThreeCohomRingHom (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    DyadicOddQAlg N →ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) :=
  let e2 := elemAbelianTwoCohomologyRingEquiv N
  let resN : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F)
      →ₐ[ZMod 2] MvPolynomial (Fin N) (ZMod 2) :=
    e2.symm.toAlgHom.comp
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N))
  let hres_inj : Function.Injective resN :=
    e2.symm.injective.comp (dyadicThreeElemTwo_detection F hq4 N)
  let C := Subalgebra.center (ZMod 2)
    (groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F))
  have hcomm_all : ∀ a : groupCohomology.CohomologyRing (ZMod 2)
      (Matrix.GeneralLinearGroup (Fin N) F), a ∈ C := fun a ↦
    Subalgebra.mem_center_iff.mpr fun z ↦ hres_inj (by rw [map_mul, map_mul, mul_comm])
  let cCenter : Fin N → C := fun k ↦ ⟨dyadicThreeCGen F hq4 N k, hcomm_all _⟩
  let eCenter : Fin N → C := fun k ↦ ⟨dyadicThreeEGen F hq4 N k, hcomm_all _⟩
  have hrelC : ∀ k : Fin N,
      (eCenter k) ^ 2 = strictPairSum N (2 * k.val + 1) (dyadicSeqExt N cCenter) := fun k ↦ by
    apply Subtype.ext; apply hres_inj
    change resN ((dyadicThreeEGen F hq4 N k) ^ 2) =
      resN ((strictPairSum N (2 * k.val + 1) (dyadicSeqExt N cCenter) : C) : _)
    have hL : resN ((dyadicThreeEGen F hq4 N k) ^ 2) =
        dyadicOddQToElemTwo N ((dyadicE N k) ^ 2) := by
      rw [map_pow, map_pow]; exact congrArg (· ^ 2) (dyadicThreeEGen_res_elemTwo F hq4 N k)
    have hR : resN ((strictPairSum N (2 * k.val + 1) (dyadicSeqExt N cCenter) : C) : _) =
        dyadicOddQToElemTwo N (strictPairSum N (2 * k.val + 1) (dyadicCExt N)) := by
      rw [strictPairSum_eq, strictPairSum_eq, AddSubmonoidClass.coe_finsetSum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Subalgebra.coe_mul, map_mul, map_mul]
      have hseq : ∀ t : ℕ, resN ((dyadicSeqExt N cCenter t : C) : _) =
          dyadicOddQToElemTwo N (dyadicCExt N t) := fun t ↦ by
        cases t with
        | zero => simp [dyadicSeqExt_zero, dyadicCExt_zero]
        | succ j =>
          rw [dyadicSeqExt_succ, dyadicCExt_succ]
          by_cases hj : j < N
          · rw [dite_eq_left hj, dite_eq_left hj]
            exact dyadicThreeCGen_res_elemTwo F hq4 N ⟨j, hj⟩
          · rw [dite_eq_right hj, dite_eq_right hj, ZeroMemClass.coe_zero, map_zero, map_zero]
      rw [hseq, hseq]
    rw [hL, hR, dyadicE_sq]
  (Subalgebra.val C).comp (dyadicOddQLift N cCenter eCenter hrelC)

theorem dyadicThreeCohomRingHom_dyadicC (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) (k : Fin N) :
    dyadicThreeCohomRingHom F hq4 N (dyadicC N k) = dyadicThreeCGen F hq4 N k := by
  unfold dyadicThreeCohomRingHom
  rw [AlgHom.comp_apply, dyadicOddQLift_dyadicC]; rfl

theorem dyadicThreeCohomRingHom_dyadicE (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) (k : Fin N) :
    dyadicThreeCohomRingHom F hq4 N (dyadicE N k) = dyadicThreeEGen F hq4 N k := by
  unfold dyadicThreeCohomRingHom
  rw [AlgHom.comp_apply, dyadicOddQLift_dyadicE]; rfl

theorem dyadicThreeCohomRingHom_res_elemTwo (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    ((elemAbelianTwoCohomologyRingEquiv N).symm.toAlgHom.comp
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N))).comp
      (dyadicThreeCohomRingHom F hq4 N) = dyadicOddQToElemTwo N := by
  refine dyadicOddQAlg_hom_ext (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      dyadicThreeCohomRingHom_dyadicC]
    exact dyadicThreeCGen_res_elemTwo F hq4 N k
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      dyadicThreeCohomRingHom_dyadicE]
    exact dyadicThreeEGen_res_elemTwo F hq4 N k

/-- **Quillen (1972) Theorem 5 — All-Rank Mod-`2` Cohomology of `GL_N(𝔽_q)` (`q ≡ 3 mod 4`)**:
for EVERY finite field `F` with `4 ∣ |F| + 1` and EVERY rank `N : ℕ`,
`DyadicOddQAlg N ≃ₐ[ZMod 2] CohomologyRing (ZMod 2) (GL (Fin N) F)`. -/
def glCohomologyRingEquivDyadicThree (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    DyadicOddQAlg N ≃ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) := by
  let e2 := elemAbelianTwoCohomologyRingEquiv N
  refine AlgEquiv.ofBijective (dyadicThreeCohomRingHom F hq4 N) ⟨?_, ?_⟩
  · intro x₁ x₂ hEq
    apply dyadicOddQToElemTwo_injective N
    have hcomp := dyadicThreeCohomRingHom_res_elemTwo F hq4 N
    have h1 := congrArg (fun φ ↦ φ x₁) hcomp
    have h2 := congrArg (fun φ ↦ φ x₂) hcomp
    dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1 h2
    rw [← h1, ← h2, hEq]
  · intro u
    set P := e2.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicThreeElemTwoHom F hq4 N) u)
    have hP_mem : P ∈ Set.range (dyadicOddQToElemTwo N) := by
      by_cases h2 : 2 ≤ N
      · exact mem_range_dyadicOddQToElemTwo_of_symm_and_pairFour h2 P
          (isSymmetric_res_dyadicThreeElemTwo F hq4 N u)
          (pairFourCond_res_dyadicThreeElemTwo F hq4 h2 u)
      · interval_cases N
        · refine ⟨MvPolynomial.aeval Fin.elim0 P, ?_⟩
          have hP_const : P = MvPolynomial.C (P.coeff 0) := by
            ext d; have hd0 : d = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
            subst hd0; simp
          rw [hP_const, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
        · -- `N = 1`: `dyadicOddQToElemTwo 1 (dyadicE 1 0) = X 0` generates `𝔽₂[w_0]`.
          have he0 : dyadicOddQToElemTwo 1 (dyadicE 1 0) = MvPolynomial.X 0 := by
            rw [dyadicOddQToElemTwo_dyadicE, Fin.sum_univ_one]
            simp
          refine ⟨MvPolynomial.aeval (fun _ : Fin 1 ↦ dyadicE 1 0) P, ?_⟩
          rw [← AlgHom.comp_apply]
          have hcomp : (dyadicOddQToElemTwo 1).comp
              (MvPolynomial.aeval (fun _ : Fin 1 ↦ dyadicE 1 0)) = AlgHom.id (ZMod 2) _ := by
            refine MvPolynomial.algHom_ext fun i ↦ ?_
            fin_cases i; simp [he0]
          rw [hcomp, AlgHom.id_apply]
    rcases hP_mem with ⟨a, ha⟩
    refine ⟨a, dyadicThreeElemTwo_detection F hq4 N (e2.symm.injective ?_)⟩
    have hcomp := congrArg (fun φ ↦ φ a) (dyadicThreeCohomRingHom_res_elemTwo F hq4 N)
    dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcomp
    exact hcomp.trans ha

@[simp]
theorem glCohomologyRingEquivDyadicThree_dyadicC (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ)
    (k : Fin N) :
    glCohomologyRingEquivDyadicThree F hq4 N (dyadicC N k) = dyadicThreeCGen F hq4 N k :=
  dyadicThreeCohomRingHom_dyadicC F hq4 N k

@[simp]
theorem glCohomologyRingEquivDyadicThree_dyadicE (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ)
    (k : Fin N) :
    glCohomologyRingEquivDyadicThree F hq4 N (dyadicE N k) = dyadicThreeEGen F hq4 N k :=
  dyadicThreeCohomRingHom_dyadicE F hq4 N k

/-- **Rank Stabilization Compatibility (`4 ∣ q + 1`)**: `glStabHom^*` matches `dyadicStabProjLe`
under `glCohomologyRingEquivDyadicThree`. -/
theorem glCohomologyRingEquivDyadicThree_compat (hq4 : 4 ∣ Fintype.card F + 1)
    {N M : ℕ} (hNM : N ≤ M) (z : DyadicOddQAlg M) :
    groupCohomology.cohomologyRingMap (k := ZMod 2) (glStabHom F hNM)
        (glCohomologyRingEquivDyadicThree F hq4 M z) =
      glCohomologyRingEquivDyadicThree F hq4 N (dyadicStabProjLe hNM z) := by
  let e2N := elemAbelianTwoCohomologyRingEquiv N
  let e2M := elemAbelianTwoCohomologyRingEquiv M
  apply dyadicThreeElemTwo_detection F hq4 N
  apply e2N.symm.injective
  let padE : ElemAbelianTwo N →* ElemAbelianTwo M :=
    MonoidHom.pi fun i : Fin M ↦
      if hi : i.val < N then Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) ⟨i.val, hi⟩ else 1
  have hcomm_E : (glStabHom F hNM).comp (dyadicThreeElemTwoHom F hq4 N) =
      (dyadicThreeElemTwoHom F hq4 M).comp padE := by
    ext t a b
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, glStabHom_apply_val,
      dyadicThreeElemTwoHom_apply, dyadicThreeElemTwoHom_apply, glDiagUnits_val, glDiagUnits_val]
    by_cases ha : a.val < N
    · rw [dite_eq_left ha]
      by_cases hb : b.val < N
      · rw [dite_eq_left hb]
        by_cases hab : a = b
        · subst hab; simp [padE, ha]
        · have hne : (⟨a.val, ha⟩ : Fin N) ≠ ⟨b.val, hb⟩ := fun h ↦
            hab (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
          simp [hab, hne]
      · rw [dite_eq_right hb]
        have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
        simp [hab]
    · rw [dite_eq_right ha]
      by_cases hab : a = b
      · subst hab; simp [padE, ha]
      · simp [hab]
  let truncP : MvPolynomial (Fin M) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin N) (ZMod 2) :=
    MvPolynomial.aeval fun i : Fin M ↦ if hi : i.val < N then MvPolynomial.X ⟨i.val, hi⟩ else 0
  have hpad_eq : (e2N.symm.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
      padE)).comp e2M.toAlgHom = truncP := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
      elemAbelianTwoCohomologyRingEquiv_X, ← AlgHom.comp_apply,
      ← groupCohomology.cohomologyRingMap_comp]
    simp only [truncP, MvPolynomial.aeval_X]
    by_cases hi : i.val < N
    · rw [dite_eq_left hi]
      have hcomp : (Pi.evalMonoidHom (fun _ : Fin M ↦ CyclicGrp 2) i).comp padE =
          Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) ⟨i.val, hi⟩ := by
        ext t; simp [padE, hi]
      rw [hcomp, ← elemAbelianTwoCohomologyRingEquiv_X N ⟨i.val, hi⟩, e2N.symm_apply_apply]
    · rw [dite_eq_right hi]
      have hcomp : (Pi.evalMonoidHom (fun _ : Fin M ↦ CyclicGrp 2) i).comp padE =
          (cyclicPowerHom 2 2 0 ⟨0, by simp⟩).comp 1 := by ext t; simp [padE, hi]
      rw [hcomp, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
        cohomologyRingMap_cyclicPowerHom_Y (h := ⟨0, by simp⟩) (dvd_refl 2) (dvd_refl 2)]
      simp
  -- Compare both sides as `AlgHom`s out of `DyadicOddQAlg M` on generators `c_k, e_k`!
  have hhom : (e2N.symm.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
        ((glStabHom F hNM).comp (dyadicThreeElemTwoHom F hq4 N)))).comp
        (glCohomologyRingEquivDyadicThree F hq4 M).toAlgHom =
      (dyadicOddQToElemTwo N).comp (dyadicStabProjLe hNM) := by
    refine dyadicOddQAlg_hom_ext (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.coe_toAlgHom, hcomm_E, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
        glCohomologyRingEquivDyadicThree_dyadicC, dyadicStabProjLe_dyadicC]
      rw [← e2M.apply_symm_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicThreeElemTwoHom F hq4 M) (dyadicThreeCGen F hq4 M k)),
        dyadicThreeCGen_res_elemTwo, dyadicOddQToElemTwo_dyadicC]
      have hp := AlgHom.congr_fun hpad_eq (esymmExt M (k.val + 1) ^ 2)
      dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hp
      rw [hp, map_pow]
      have htr_es : truncP (esymmExt M (k.val + 1)) = esymmExt N (k.val + 1) := by
        rw [esymmExt_eq, esymmExt_eq, MvPolynomial.esymm, MvPolynomial.esymm, map_sum]
        let emb : Fin N ↪ Fin M := Fin.castLEEmb hNM
        have hsub : ((Finset.univ : Finset (Fin N)).powersetCard (k.val + 1)).map
            (Finset.mapEmbedding emb).toEmbedding ⊆
            (Finset.univ : Finset (Fin M)).powersetCard (k.val + 1) := by
          intro s hs; rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
          rw [Finset.mem_powersetCard] at ht ⊢
          exact ⟨Finset.subset_univ _, by
            rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map, ht.2]⟩
        rw [← Finset.sum_subset hsub, Finset.sum_map]
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, map_prod, Finset.prod_map]
          refine Finset.prod_congr rfl fun i _ ↦ by simp [truncP, emb, i.isLt]
        · intro s hs hnot; rw [map_prod]
          have hex : ∃ i ∈ s, ¬ i.val < N := by
            by_contra hall; push Not at hall; apply hnot; rw [Finset.mem_map]
            let t : Finset (Fin N) := s.attach.image fun i ↦ ⟨i.1.val, hall i.1 i.2⟩
            have ht_map : t.map emb = s := by
              ext x; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
                t, emb]
              constructor
              · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩; exact hy
              · intro hx; exact ⟨⟨x.val, hall x hx⟩, ⟨⟨x, hx⟩, rfl⟩, Fin.ext rfl⟩
            exact ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [← Finset.card_map emb, ht_map, (Finset.mem_powersetCard.mp hs).2]⟩,
              by rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]; exact ht_map⟩
          rcases hex with ⟨i, hi, hge⟩
          exact Finset.prod_eq_zero hi (by simp [truncP, hge])
      rw [htr_es]
      by_cases hk : k.val < N
      · rw [dite_eq_left hk, dyadicOddQToElemTwo_dyadicC]
      · rw [dite_eq_right hk, map_zero, esymmExt_gt N (k.val + 1) (by omega), zero_pow two_ne_zero]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.coe_toAlgHom, hcomm_E, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
        glCohomologyRingEquivDyadicThree_dyadicE, dyadicStabProjLe_dyadicE]
      rw [← e2M.apply_symm_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicThreeElemTwoHom F hq4 M) (dyadicThreeEGen F hq4 M k)),
        dyadicThreeEGen_res_elemTwo, dyadicOddQToElemTwo_dyadicE]
      have hp := AlgHom.congr_fun hpad_eq
        (∑ i : Fin M, MvPolynomial.X i *
          ∑ s ∈ (Finset.univ.erase i).powersetCard k.val, ∏ j ∈ s, (MvPolynomial.X j) ^ 2)
      dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hp
      rw [hp, map_sum]
      let emb : Fin N ↪ Fin M := Fin.castLEEmb hNM
      have hsubI : (Finset.univ : Finset (Fin N)).map emb ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsubI]
      · rw [Finset.sum_map]
        have hterm : ∀ i : Fin N,
            truncP (MvPolynomial.X (emb i) *
              ∑ s ∈ (Finset.univ.erase (emb i)).powersetCard k.val,
                ∏ j ∈ s, (MvPolynomial.X j) ^ 2) =
            MvPolynomial.X i *
              ∑ s ∈ (Finset.univ.erase i).powersetCard k.val,
                ∏ j ∈ s, (MvPolynomial.X j) ^ 2 := fun i ↦ by
          rw [map_mul, map_sum]
          congr 1
          · simp [truncP, emb, i.isLt]
          · have hsubS : ((Finset.univ.erase i).powersetCard k.val).map
                (Finset.mapEmbedding emb).toEmbedding ⊆
                (Finset.univ.erase (emb i)).powersetCard k.val := by
              intro s hs; rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
              rw [Finset.mem_powersetCard] at ht ⊢
              refine ⟨fun x hx ↦ ?_, by
                rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map, ht.2]⟩
              rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at hx
              rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
              have hne := (Finset.mem_erase.mp (ht.1 hy)).1
              exact Finset.mem_erase.mpr ⟨fun h ↦ hne (emb.injective h), Finset.mem_univ _⟩
            rw [← Finset.sum_subset hsubS, Finset.sum_map]
            · refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, map_prod,
                Finset.prod_map]
              refine Finset.prod_congr rfl fun j _ ↦ by rw [map_pow]; simp [truncP, emb, j.isLt]
            · intro s hs hnot; rw [map_prod]
              have hex : ∃ j ∈ s, ¬ j.val < N := by
                by_contra hall; push Not at hall; apply hnot; rw [Finset.mem_map]
                let t : Finset (Fin N) := s.attach.image fun j ↦ ⟨j.1.val, hall j.1 j.2⟩
                have ht_map : t.map emb = s := by
                  ext x; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
                    t, emb]
                  constructor
                  · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩; exact hy
                  · intro hx; exact ⟨⟨x.val, hall x hx⟩, ⟨⟨x, hx⟩, rfl⟩, Fin.ext rfl⟩
                refine ⟨t, Finset.mem_powersetCard.mpr ⟨fun y hy ↦ ?_, by
                  rw [← Finset.card_map emb, ht_map, (Finset.mem_powersetCard.mp hs).2]⟩,
                  by rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]; exact ht_map⟩
                rcases Finset.mem_image.mp hy with ⟨⟨j, hj⟩, _, rfl⟩
                have hji := (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hs).1 hj)).1
                exact Finset.mem_erase.mpr
                  ⟨fun h ↦ hji (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)), Finset.mem_univ _⟩
              rcases hex with ⟨j, hj, hge⟩
              exact Finset.prod_eq_zero hj (by rw [map_pow]; simp [truncP, hge])
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
        by_cases hk : k.val < N
        · rw [dite_eq_left hk, dyadicOddQToElemTwo_dyadicE]
        · rw [dite_eq_right hk, map_zero]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hemp : (Finset.univ.erase i).powersetCard k.val = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              have := i.isLt; omega)
          rw [hemp, Finset.sum_empty, mul_zero]
      · intro i _ hnot
        have hge : ¬ i.val < N := fun hlt ↦
          hnot (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [map_mul, show truncP (MvPolynomial.X i) = 0 by simp [truncP, hge], zero_mul]
  have h1 := AlgHom.congr_fun hhom z
  dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
  rw [groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply] at h1
  have h2 := congrArg (fun φ ↦ φ (dyadicStabProjLe hNM z))
    (dyadicThreeCohomRingHom_res_elemTwo F hq4 N)
  dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h2
  exact h1.trans h2.symm

/-- **Quillen (1972) Theorem 5 — Stable Mod-`2` Cohomology of `GL(𝔽_q)` (`q ≡ 3 mod 4`)**:
pure-polynomial `ZMod 2`-algebra isomorphism
`StableGLCohomologyRing F 2 ≃ₐ[ZMod 2] MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)`
(`(ZMod 2)[c_2, c_4, …, e_1, e_2, …]`, with `deg(c_{2j}) = 4j`, `deg(e_k) = 2k - 1`)! -/
def stableGLCohomologyEquivDyadicThree (hq4 : 4 ∣ Fintype.card F + 1) :
    StableGLCohomologyRing F 2 ≃ₐ[ZMod 2] MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2) :=
  stableGLCohomologyEquivDyadicPoly F
    (glCohomologyRingEquivDyadicThree F hq4)
    (fun h z ↦ glCohomologyRingEquivDyadicThree_compat F hq4 h z)
    (fun N k d hd ↦ by
      rw [glCohomologyRingEquivDyadicThree_dyadicC]
      exact dyadicThreeCGen_deg F hq4 N k d hd)
    (fun N k d hd ↦ by
      rw [glCohomologyRingEquivDyadicThree_dyadicE]
      exact dyadicThreeEGen_deg F hq4 N k d hd)

/-- **Rank-`N` Projection Compatibility of `stableGLCohomologyEquivDyadicThree`**:
evaluating the inverse isomorphism at `p` and projecting to rank `N` gives
`glCohomologyRingEquivDyadicThree F hq4 N (dyadicPolyToAlg N p)`. -/
theorem stableGLProj_stableGLCohomologyEquivDyadicThree_symm (hq4 : 4 ∣ Fintype.card F + 1)
    (N : ℕ) (p : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod 2)) :
    stableGLProj F 2 N ((stableGLCohomologyEquivDyadicThree F hq4).symm p) =
      glCohomologyRingEquivDyadicThree F hq4 N (dyadicPolyToAlg N p) :=
  stableGLProj_stableGLCohomologyEquivDyadicPoly_symm F _ _ _ _ N p

/-- **Exact Grading Preservation of `stableGLCohomologyEquivDyadicThree`**:
for every degree `d : ℕ`, `x ∈ stableGLGrading F 2 d` if and only if
`stableGLCohomologyEquivDyadicThree F hq4 x ∈ dyadicStablePolyGrading d`. -/
theorem stableGLCohomologyEquivDyadicThree_mem_grading (hq4 : 4 ∣ Fintype.card F + 1)
    (d : ℕ) (x : StableGLCohomologyRing F 2) :
    x ∈ stableGLGrading F 2 d ↔
      stableGLCohomologyEquivDyadicThree F hq4 x ∈ dyadicStablePolyGrading d :=
  stableGLCohomologyEquivDyadicPoly_mem_grading F _ _ _ _ d x

/-- **Graded Linear Interoperability (`q ≡ 3 mod 4`) with `LangFrobeniusCohomology`**:
degree-preserving `ZMod 2`-linear isomorphism
`StableGLCohomologyRing F 2 ≃ₗ[ZMod 2] (isDGAlgebra_langFrobDiff (ZMod 2) q).Cohomology`
(while NOT ring-isomorphic because `e_1^2 = c_1 ≠ 0`), certified degree-by-degree by
`stableGLCohomologyLinearEquivDyadicThreeLangFrob_mem_grading`. -/
def stableGLCohomologyLinearEquivDyadicThreeLangFrob (hq4 : 4 ∣ Fintype.card F + 1) :
    StableGLCohomologyRing F 2 ≃ₗ[ZMod 2]
      (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod 2) (Fintype.card F)).Cohomology :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hndvd : ¬ 2 ∣ Fintype.card F := fun h2q ↦
    absurd ((Nat.dvd_add_right h2q).mp (dvd_trans (by decide : 2 ∣ 4) hq4)) (by decide)
  have hr1 : LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2 hndvd = 1 :=
    LangFrobeniusCohomology.adamsMulOrder_eq_one_of_dvd_sub_one Fintype.one_lt_card
      (by
        have h1 : 1 < Fintype.card F := Fintype.one_lt_card
        rcases hq4 with ⟨k, hk⟩; exact ⟨2 * k - 1, by omega⟩) hndvd
  let eTop : LangFrobE2Alg (ZMod 2) ≃ₐ[ZMod 2]
      KoszulHomotopy.survSubalg (ZMod 2)
        (fun k : ℕ+ ↦ ¬ LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2 hndvd ∣ (k : ℕ)) :=
    Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq ⊤ _ (by
      rw [eq_comm, eq_top_iff]
      intro x _
      rw [KoszulHomotopy.mem_survSubalg_iff]
      intro m _
      exact ⟨fun k _ h ↦ h (hr1 ▸ one_dvd (k : ℕ)), fun k _ h ↦ h (hr1 ▸ one_dvd (k : ℕ))⟩))
  ((stableGLCohomologyEquivDyadicThree F hq4).toLinearEquiv.trans
    dyadicStablePolyLinearEquivLangFrob).trans
    (eTop.trans
      (LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card hndvd).symm
    ).toLinearEquiv

/-- **Explicit Factorization of `stableGLCohomologyLinearEquivDyadicThreeLangFrob`**:
applying `langFrobCohomologyEquivSurv` to its output recovers
`dyadicStablePolyLinearEquivLangFrob (stableGLCohomologyEquivDyadicThree F hq4 x)`. -/
theorem stableGLCohomologyLinearEquivDyadicThreeLangFrob_apply (hq4 : 4 ∣ Fintype.card F + 1)
    (hndvd : ¬ 2 ∣ Fintype.card F) (x : StableGLCohomologyRing F 2) :
    (LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card hndvd
        (stableGLCohomologyLinearEquivDyadicThreeLangFrob F hq4 x)).1 =
      dyadicStablePolyLinearEquivLangFrob (stableGLCohomologyEquivDyadicThree F hq4 x) := by
  simp only [stableGLCohomologyLinearEquivDyadicThreeLangFrob, LinearEquiv.trans_apply,
    AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  rfl

/-- **Explicit Inverse Factorization of `stableGLCohomologyLinearEquivDyadicThreeLangFrob`**:
factors `.symm` through `langFrobCohomologyEquivSurv`, `dyadicStablePolyLinearEquivLangFrob.symm`,
and `(stableGLCohomologyEquivDyadicThree F hq4).symm`. -/
theorem stableGLCohomologyLinearEquivDyadicThreeLangFrob_symm_apply (hq4 : 4 ∣ Fintype.card F + 1)
    (hndvd : ¬ 2 ∣ Fintype.card F)
    (c : (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod 2) (Fintype.card F)).Cohomology) :
    (stableGLCohomologyLinearEquivDyadicThreeLangFrob F hq4).symm c =
      (stableGLCohomologyEquivDyadicThree F hq4).symm
        (dyadicStablePolyLinearEquivLangFrob.symm
          (LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card hndvd c).1) := by
  apply (stableGLCohomologyLinearEquivDyadicThreeLangFrob F hq4).injective
  apply (LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card hndvd).injective
  apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply,
    stableGLCohomologyLinearEquivDyadicThreeLangFrob_apply F hq4 hndvd,
    AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Exact Grading Preservation of `stableGLCohomologyLinearEquivDyadicThreeLangFrob`**:
for every degree `d : ℕ`, `x ∈ stableGLGrading F 2 d` if and only if
`stableGLCohomologyLinearEquivDyadicThreeLangFrob F hq4 x ∈ cohomologyGrading d` (certifying
identical Poincaré series between `StableGLCohomologyRing F 2` and `H^*(FΨ^q; 𝔽₂)`). -/
theorem stableGLCohomologyLinearEquivDyadicThreeLangFrob_mem_grading (hq4 : 4 ∣ Fintype.card F + 1)
    (d : ℕ) (x : StableGLCohomologyRing F 2) :
    x ∈ stableGLGrading F 2 d ↔
      stableGLCohomologyLinearEquivDyadicThreeLangFrob F hq4 x ∈
        (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod 2) (Fintype.card F)).cohomologyGrading
          (d : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hndvd : ¬ 2 ∣ Fintype.card F := fun h2q ↦
    absurd ((Nat.dvd_add_right h2q).mp (dvd_trans (by decide : 2 ∣ 4) hq4)) (by decide)
  rw [stableGLCohomologyEquivDyadicThree_mem_grading F hq4 d x,
    dyadicStablePolyLinearEquivLangFrob_mem_grading d,
    LangFrobeniusCohomology.langFrobCohomologyEquivSurv_grading Fintype.one_lt_card hndvd]
  simp only [stableGLCohomologyLinearEquivDyadicThreeLangFrob, LinearEquiv.trans_apply,
    AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  rfl

/-- **Degree-`d` Linear Equivalence Family for `q ≡ 3 (mod 4)` vs Lang–Frobenius Cohomology**:
explicit `ZMod 2`-linear isomorphism `stableGLGrading F 2 d ≃ₗ[ZMod 2] cohomologyGrading d`
for every `d : ℕ`. -/
def stableGLCohomologyGradingEquivDyadicThreeLangFrob (hq4 : 4 ∣ Fintype.card F + 1) (d : ℕ) :
    stableGLGrading F 2 d ≃ₗ[ZMod 2]
      (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod 2) (Fintype.card F)).cohomologyGrading
        (d : ℤ) :=
  let e := stableGLCohomologyLinearEquivDyadicThreeLangFrob F hq4
  let hmem := stableGLCohomologyLinearEquivDyadicThreeLangFrob_mem_grading F hq4 d
  { toFun := fun x ↦ ⟨e x.1, (hmem x.1).mp x.2⟩
    invFun := fun y ↦ ⟨e.symm y.1, (hmem (e.symm y.1)).mpr (by
      rw [LinearEquiv.apply_symm_apply]; exact y.2)⟩
    map_add' := fun a b ↦ Subtype.ext (map_add e a.1 b.1)
    map_smul' := fun c a ↦ Subtype.ext (map_smul e c a.1)
    left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
    right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }

@[simp]
theorem stableGLCohomologyGradingEquivDyadicThreeLangFrob_apply (hq4 : 4 ∣ Fintype.card F + 1)
    (d : ℕ) (x : stableGLGrading F 2 d) :
    (stableGLCohomologyGradingEquivDyadicThreeLangFrob F hq4 d x).1 =
      stableGLCohomologyLinearEquivDyadicThreeLangFrob F hq4 x.1 := by
  rfl

end DyadicThreeMain

end PaperLib.Algebra.KTheory.QuillenFiniteField
