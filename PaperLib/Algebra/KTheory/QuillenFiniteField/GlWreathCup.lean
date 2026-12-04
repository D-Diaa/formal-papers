/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathDelta
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathKunneth
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.Monoidal.Cup
import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Base Restriction of the Wreath Power Class `P_0(v)`

Using the coordinatewise Alexander–Whitney diagonal `normBarPowDiag` from `GlWreathDelta`,
proves that for every prime `ℓ` and degree-`d` normalized bar cocycle `v`, the base restriction
of `wreathPowerClass G ℓ 0 d v` equals the ordered cup product `∏_{i < ℓ} pr_i^*([v])` in
`CohomologyRing (ZMod ℓ) (ZMod ℓ → G)`.

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped BigOperators TensorProduct DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

section BasePowCup

/-- **Base Evaluation of `P_0(v)`**: in `CohomologyRing (ZMod ℓ) (ZMod ℓ → G)`, the restriction
`res_B^W(P_0(v))` equals the ordered product `∏_{r = 0}^{ℓ - 1} pr_r^*([v])` with sign `+1`. -/
theorem res_base_wreathPowerClass_zero (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ)
    (v : ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).cycles d) :
    let α : groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) d :=
      (groupCohomologyIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) d (normBarResolution (ZMod ℓ) G)).inv
        (((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
          (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).homologyπ d v)
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (wreathBaseIncl G ℓ)
        (DirectSum.of _ (0 + ℓ * d) (wreathPowerClass G ℓ 0 d v)) =
      ((List.finRange ℓ).map fun r : Fin ℓ ↦
        groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) (r.val : ZMod ℓ))
          (DirectSum.of _ d α)).prod := by
  intro α
  let T_B := Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ)
  let T_G := Rep.trivial (ZMod ℓ) G (ZMod ℓ)
  let P_B := normBarPowResolution (ZMod ℓ) G ℓ
  let P_G := normBarResolution (ZMod ℓ) G
  let C_B := P_B.complex.linearYonedaObj (ZMod ℓ) T_B
  let C_G := P_G.complex.linearYonedaObj (ZMod ℓ) T_G
  let fv : NonDegTuple G d → ZMod ℓ := fun x ↦ (C_G.iCycles d v).hom (Finsupp.single x 1)
  -- For `0 ≤ m ≤ ℓ`, define the partial suffix product cocycle `S m` on `(P_B)_{(ℓ - m) * d}`
  -- supported on tuples with `deg i = 0` (`i.val < m`) and `deg i = d` (`m ≤ i.val`)!
  let suffixClass (m : ℕ) :
      groupCohomology.CohomologyRing (ZMod ℓ) (ZMod ℓ → G) :=
    (((List.finRange ℓ).drop m).map fun r : Fin ℓ ↦
      groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) (r.val : ZMod ℓ))
        (DirectSum.of _ d α)).prod
  have hpart : ∀ (m : ℕ), m ≤ ℓ →
      ∃ z : C_B.cycles ((ℓ - m) * d),
        suffixClass m = DirectSum.of _ ((ℓ - m) * d)
          ((groupCohomologyIso T_B ((ℓ - m) * d) P_B).inv (C_B.homologyπ ((ℓ - m) * d) z)) ∧
        ∀ x : PowCell (NonDegTuple G) ℓ ((ℓ - m) * d),
          (C_B.iCycles ((ℓ - m) * d) z).hom (Finsupp.single x 1) =
            if h : ∀ i : ZMod ℓ, (x.val i).1 = if m ≤ i.val then d else 0 then
              ∏ i : ZMod ℓ, if hi : m ≤ i.val then
                fv ((by rw [h i, ite_eq_left hi] : (x.val i).1 = d) ▸ (x.val i).2) else 1
            else 0 := by
    intro m hm
    -- Downward induction on `k = ℓ - m`
    obtain ⟨k, hk⟩ : ∃ k, m = ℓ - k ∧ k ≤ ℓ := ⟨ℓ - m, by omega, by omega⟩
    rcases hk with ⟨rfl, hkle⟩
    clear hm
    induction k with
    | zero =>
      have hsub0 : (ℓ - (ℓ - 0)) * d = 0 := by simp
      have hdrop : (List.finRange ℓ).drop (ℓ - 0) = [] := by
        rw [Nat.sub_zero, List.drop_eq_nil_iff, List.length_finRange]
      refine ⟨hsub0.symm ▸ C_B.cyclesMk (P_B.π.f 0) 1 (by simp) P_B.complex_d_comp_π_f_zero,
        ?_, fun x ↦ ?_⟩
      · dsimp only [suffixClass]
        rw [hdrop, List.map_nil, List.prod_nil]
        have h1 := groupCohomologyIso_zero_unit P_B
        have h1' := congrArg (groupCohomologyIso T_B 0 P_B).inv h1
        rw [Iso.hom_inv_id_apply] at h1'
        have hc : ∀ (a : ℕ) (ha : a = 0) (z : C_B.cycles 0),
            DirectSum.of (fun r ↦ (groupCohomology T_B r : Type)) a
              ((groupCohomologyIso T_B a P_B).inv (C_B.homologyπ a (ha.symm ▸ z))) =
            DirectSum.of (fun r ↦ (groupCohomology T_B r : Type)) 0
              ((groupCohomologyIso T_B 0 P_B).inv (C_B.homologyπ 0 z)) := by
          rintro _ rfl _; rfl
        rw [hc _ hsub0]
        change DirectSum.of (fun r ↦ (groupCohomology T_B r : Type)) 0
            ((groupCohomology.H0IsoOfIsTrivial T_B).inv 1) =
          DirectSum.of (fun r ↦ (groupCohomology T_B r : Type)) 0 _
        exact congrArg (DirectSum.of (fun r ↦ (groupCohomology T_B r : Type)) 0) h1'
      · have h0 : ∀ i : ZMod ℓ, (x.val i).1 = 0 := fun i ↦
          Finset.sum_eq_zero_iff.mp (x.sum_deg.trans hsub0) i (Finset.mem_univ i)
        have hall : ∀ i : ZMod ℓ, (x.val i).1 = if ℓ - 0 ≤ i.val then d else 0 := fun i ↦
          (h0 i).trans (ite_eq_right (by have := ZMod.val_lt i; omega)).symm
        rw [dite_eq_left hall]
        have hprod1 : (∏ i : ZMod ℓ, if hi : ℓ - 0 ≤ i.val then
            fv ((by rw [hall i, ite_eq_left hi] : (x.val i).1 = d) ▸ (x.val i).2) else 1) = 1 :=
          Finset.prod_eq_one fun i _ ↦
            dite_eq_right (by have := ZMod.val_lt i; omega)
        rw [hprod1]
        have hev : ∀ (a : ℕ) (ha : a = 0) (y : PowCell (NonDegTuple G) ℓ a),
            (C_B.iCycles a (ha.symm ▸ C_B.cyclesMk (P_B.π.f 0) 1 (by simp)
              P_B.complex_d_comp_π_f_zero)).hom (Finsupp.single y 1) = 1 := by
          rintro _ rfl y
          have hi : C_B.iCycles 0 (C_B.cyclesMk (P_B.π.f 0) 1 (by simp)
              P_B.complex_d_comp_π_f_zero) = P_B.π.f 0 := C_B.i_cyclesMk _ _ _ _
          dsimp only
          rw [hi]
          change ((normBarContraction (ZMod ℓ) G).pow ℓ).augLin (Finsupp.single y 1) = 1
          rw [BasisContraction.augLin_single, one_mul]
          simp
        exact hev _ hsub0 x
    | succ k ih =>
      obtain ⟨z_tail, htail_eq, htail_eval⟩ := ih (by omega)
      have hsub1 : ℓ - (ℓ - (k + 1)) = k + 1 := by omega
      have hsub2 : ℓ - (ℓ - k) = k := by omega
      let r0 : Fin ℓ := ⟨ℓ - (k + 1), by omega⟩
      let i0 : ZMod ℓ := (r0.val : ZMod ℓ)
      have hi0_val : i0.val = ℓ - (k + 1) := ZMod.val_natCast_of_lt r0.isLt
      have hdrop : (List.finRange ℓ).drop (ℓ - (k + 1)) =
          r0 :: (List.finRange ℓ).drop (ℓ - k) := by
        have hlt : ℓ - (k + 1) < (List.finRange ℓ).length := by
          rw [List.length_finRange]; exact r0.isLt
        rw [List.drop_eq_getElem_cons hlt]
        have hget : (List.finRange ℓ)[ℓ - (k + 1)] = r0 := List.getElem_finRange _
        have hidx : ℓ - (k + 1) + 1 = ℓ - k := by omega
        rw [hget, hidx]
      let ψ0 := trivialResId ℓ (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0)
      let z_head : C_B.cycles d := HomologicalComplex.cyclesMap
        ((Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0).linearYonedaObjMap ψ0
          (normBarPowProjChainMap (ZMod ℓ) G ℓ i0)) d v
      have hhead : (groupCohomologyIso T_B d P_B).hom
          (groupCohomology.map (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0) (𝟙 T_B) d α) =
          C_B.homologyπ d z_head := by
        have hnat := ConcreteCategory.congr_hom
          ((Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0).groupCohomologyIso_hom_naturality ψ0
            P_B P_G (normBarPowProjChainMap (ZMod ℓ) G ℓ i0)
            (normBarPowProjChainMap_aug (ZMod ℓ) G ℓ i0) d) α
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
        change (groupCohomologyIso T_B d P_B).hom
          (groupCohomology.map (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0) ψ0 d α) = _
        rw [hnat]
        dsimp only [α]
        rw [Iso.inv_hom_id_apply]
        have hπ := ConcreteCategory.congr_hom
          (HomologicalComplex.homologyπ_naturality
            ((Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0).linearYonedaObjMap ψ0
              (normBarPowProjChainMap (ZMod ℓ) G ℓ i0)) d) v
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
        exact hπ
      have hdeg_sum : d + (ℓ - (ℓ - k)) * d = (ℓ - (ℓ - (k + 1))) * d := by
        rw [hsub1, hsub2]; ring
      let z_new : C_B.cycles ((ℓ - (ℓ - (k + 1))) * d) :=
        TauCeti.ChainComplex.cupCycles (ZMod ℓ) (normBarPowDiag (ZMod ℓ) G ℓ)
          (trivialPairing (ZMod ℓ) (ZMod ℓ → G)) d ((ℓ - (ℓ - k)) * d)
          ((ℓ - (ℓ - (k + 1))) * d) hdeg_sum z_head z_tail
      refine ⟨z_new, ?_, fun x ↦ ?_⟩
      · dsimp only [suffixClass]
        rw [hdrop, List.map_cons, List.prod_cons]
        change groupCohomology.cohomologyRingMap (k := ZMod ℓ)
            (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0) (DirectSum.of _ d α) *
          suffixClass (ℓ - k) = _
        rw [htail_eq, groupCohomology.cohomologyRingMap_of, DirectSum.of_mul_of]
        have hcup := groupCohomologyIso_trivialCup_eq_cup P_B (normBarPowDiag (ZMod ℓ) G ℓ)
          (normBarPowDiag_aug (ZMod ℓ) G ℓ) d ((ℓ - (ℓ - k)) * d) ((ℓ - (ℓ - (k + 1))) * d)
          hdeg_sum
          (groupCohomology.map (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0) (𝟙 T_B) d α)
          ((groupCohomologyIso T_B ((ℓ - (ℓ - k)) * d) P_B).inv (C_B.homologyπ _ z_tail))
        rw [hhead, Iso.inv_hom_id_apply, TauCeti.ChainComplex.cup_homologyπ] at hcup
        have hcup' := congrArg (groupCohomologyIso T_B ((ℓ - (ℓ - (k + 1))) * d) P_B).inv hcup
        rw [Iso.hom_inv_id_apply] at hcup'
        have hof_cast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
            (w : groupCohomology T_B m₁),
            DirectSum.of (fun r ↦ (groupCohomology T_B r : Type)) m₁ w =
            DirectSum.of (fun r ↦ (groupCohomology T_B r : Type)) m₂ (hm ▸ w) := by
          rintro _ _ rfl _; rfl
        rw [hof_cast _ _ hdeg_sum]
        congr 1
        have htc_cast : ∀ (m : ℕ) (hm : d + (ℓ - (ℓ - k)) * d = m)
            (a : groupCohomology T_B d) (b : groupCohomology T_B ((ℓ - (ℓ - k)) * d)),
            hm ▸ groupCohomology.trivialCup (ZMod ℓ) (ZMod ℓ → G) d
              ((ℓ - (ℓ - k)) * d) (d + (ℓ - (ℓ - k)) * d) rfl a b =
            groupCohomology.trivialCup (ZMod ℓ) (ZMod ℓ → G) d ((ℓ - (ℓ - k)) * d) m hm a b := by
          rintro _ rfl _ _; rfl
        exact (htc_cast _ hdeg_sum _ _).trans hcup'.symm
      · -- Evaluate `z_new` on `x` using `normBarPowDiag`!
        let f_head : P_B.complex.X d ⟶ T_B := C_B.iCycles d z_head
        let f_tail : P_B.complex.X ((ℓ - (ℓ - k)) * d) ⟶ T_B :=
          C_B.iCycles ((ℓ - (ℓ - k)) * d) z_tail
        dsimp only [z_new]
        rw [TauCeti.ChainComplex.iCycles_cupCycles]
        have hcc := TauCeti.ChainComplex.cupCochain_apply (k := ZMod ℓ)
          (normBarPowDiag (ZMod ℓ) G ℓ)
          (trivialPairing (ZMod ℓ) (ZMod ℓ → G)) d ((ℓ - (ℓ - k)) * d)
          ((ℓ - (ℓ - (k + 1))) * d) hdeg_sum f_head f_tail
        change (TauCeti.ChainComplex.cupCochain (ZMod ℓ) (normBarPowDiag (ZMod ℓ) G ℓ)
            (trivialPairing (ZMod ℓ) (ZMod ℓ → G)) d ((ℓ - (ℓ - k)) * d)
            ((ℓ - (ℓ - (k + 1))) * d) hdeg_sum f_head f_tail).hom (Finsupp.single x 1) = _
        rw [hcc, Rep.hom_comp]
        change (TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (ZMod ℓ → G))
            f_head f_tail ((ℓ - (ℓ - (k + 1))) * d)).hom
          (((normBarPowDiag (ZMod ℓ) G ℓ).f ((ℓ - (ℓ - (k + 1))) * d)).hom
            (Finsupp.single x 1)) = _
        rw [normBarPowDiag_f_single, map_sum]
        have hterm : ∀ p : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1),
            (TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (ZMod ℓ → G))
              f_head f_tail ((ℓ - (ℓ - (k + 1))) * d)).hom
              (((-1 : ℤ) ^ powDiagExp (fun i ↦ (p i).val) (fun i ↦ (x.val i).1 - (p i).val)) •
                ιPowSingle (k := ZMod ℓ) G ℓ (∑ i, (p i).val)
                  (∑ i, ((x.val i).1 - (p i).val)) ((ℓ - (ℓ - (k + 1))) * d)
                  (front_add_back_sum x p) (frontPowTuple x p) (backPowTuple x p)) =
            if hcond : (∀ i : ZMod ℓ, (x.val i).1 = if ℓ - (k + 1) ≤ i.val then d else 0) ∧
                (∀ i : ZMod ℓ, (p i).val = if i = i0 then d else 0) then
              ∏ i : ZMod ℓ, if hi : ℓ - (k + 1) ≤ i.val then
                fv ((by rw [hcond.1 i, ite_eq_left hi] : (x.val i).1 = d) ▸ (x.val i).2) else 1
            else 0 := fun p ↦ by
          rw [map_zsmul]
          by_cases hsumL : (∑ i : ZMod ℓ, (p i).val) = d
          · have hsumR : (∑ i : ZMod ℓ, ((x.val i).1 - (p i).val)) = (ℓ - (ℓ - k)) * d := by
              have := front_add_back_sum x p; omega
            have htc : ∀ (a b : ℕ) (ha : d = a) (hb : (ℓ - (ℓ - k)) * d = b)
                (hab : a + b = (ℓ - (ℓ - (k + 1))) * d)
                (u : PowCell (NonDegTuple G) ℓ a) (w : PowCell (NonDegTuple G) ℓ b),
                (TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (ZMod ℓ → G))
                  f_head f_tail ((ℓ - (ℓ - (k + 1))) * d)).hom
                  (ιPowSingle (k := ZMod ℓ) G ℓ a b ((ℓ - (ℓ - (k + 1))) * d) hab u w) =
                f_head.hom (ha.symm ▸ Finsupp.single u (1 : ZMod ℓ)) *
                  f_tail.hom (hb.symm ▸ Finsupp.single w (1 : ZMod ℓ)) := by
              rintro _ _ rfl rfl hab u w
              let su : P_B.complex.X d := Finsupp.single u (1 : ZMod ℓ)
              let sw : P_B.complex.X ((ℓ - (ℓ - k)) * d) := Finsupp.single w (1 : ZMod ℓ)
              have h0 := congrArg (fun φ ↦ φ.hom (su ⊗ₜ[ZMod ℓ] sw))
                (TauCeti.ChainComplex.ιTensorObj_tensorCochain
                  (trivialPairing (ZMod ℓ) (ZMod ℓ → G))
                  f_head f_tail ((ℓ - (ℓ - (k + 1))) * d) hab)
              rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
                Representation.IntertwiningMap.comp_apply, Rep.hom_tensorHom] at h0
              change _ = (trivialPairing (ZMod ℓ) (ZMod ℓ → G)).hom
                (TensorProduct.map f_head.hom.toLinearMap f_tail.hom.toLinearMap
                  (su ⊗ₜ[ZMod ℓ] sw)) at h0
              rw [TensorProduct.map_tmul, trivialPairing_apply] at h0; exact h0
            rw [htc _ _ hsumL.symm hsumR.symm _ _ _]
            -- Evaluate left factor (`z_head`) and right factor (`z_tail`)
            have hL_ev : f_head.hom
                (hsumL.symm.symm ▸ Finsupp.single (frontPowTuple x p) (1 : ZMod ℓ)) =
                if h : ∀ j : ZMod ℓ, j ≠ i0 → (p j).val = 0 then
                  fv ((by have h1 := hsumL; rw [Finset.sum_eq_single i0 (fun j _ hj ↦ h j hj)
                    (fun h' ↦ absurd (Finset.mem_univ _) h')] at h1; exact h1 : (p i0).val = d) ▸
                    frontNonDeg (p i0) (x.val i0).2)
                else 0 := by
              have hci : f_head =
                  ((Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0).linearYonedaObjMap ψ0
                    (normBarPowProjChainMap (ZMod ℓ) G ℓ i0)).f d (C_G.iCycles d v) := by
                have h := ConcreteCategory.congr_hom
                  (HomologicalComplex.cyclesMap_i
                    ((Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0).linearYonedaObjMap ψ0
                      (normBarPowProjChainMap (ZMod ℓ) G ℓ i0)) d) v
                rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h; exact h
              have hci_eq : f_head = (normBarPowProjChainMap (ZMod ℓ) G ℓ i0).f d ≫
                  (Rep.resFunctor (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0)).map
                    (C_G.iCycles d v) ≫ ψ0 := by
                rw [hci]
                exact MonoidHom.linearYonedaObjMap_f_apply
                  (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0) ψ0
                  (normBarPowProjChainMap (ZMod ℓ) G ℓ i0) d (C_G.iCycles d v)
              rw [hci_eq]
              have hc : ∀ (a : ℕ) (ha : d = a) (u : PowCell (NonDegTuple G) ℓ a),
                  ((normBarPowProjChainMap (ZMod ℓ) G ℓ i0).f d ≫
                    (Rep.resFunctor (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i0)).map
                      (C_G.iCycles d v) ≫ ψ0).hom (ha.symm ▸ Finsupp.single u (1 : ZMod ℓ)) =
                  if h : ∀ j : ZMod ℓ, j ≠ i0 → (u.val j).1 = 0 then
                    fv ((by have h1 := u.sum_deg; rw [Finset.sum_eq_single i0 (fun j _ hj ↦ h j hj)
                      (fun h' ↦ absurd (Finset.mem_univ _) h')] at h1; exact h1.trans ha.symm :
                      (u.val i0).1 = d) ▸ (u.val i0).2)
                  else 0 := by
                rintro _ rfl u
                let fv0 : P_G.complex.X d ⟶ T_G := C_G.iCycles d v
                change fv0.hom ((Finsupp.linearCombination (ZMod ℓ)
                  (normBarPowProjBase (ZMod ℓ) G ℓ i0 d)) (Finsupp.single u 1)) = _
                rw [Finsupp.linearCombination_single, one_smul]
                simp_rw [normBarPowProjBase_eq]
                by_cases h : ∀ j : ZMod ℓ, j ≠ i0 → (u.val j).1 = 0
                · rw [dite_eq_left h, dite_eq_left h]
                · rw [dite_eq_right h, dite_eq_right h]; exact fv0.hom.map_zero
              exact hc _ hsumL.symm (frontPowTuple x p)
            have hR_ev : f_tail.hom
                (hsumR.symm.symm ▸ Finsupp.single (backPowTuple x p) (1 : ZMod ℓ)) =
                if h : ∀ i : ZMod ℓ, (x.val i).1 - (p i).val = if ℓ - k ≤ i.val then d else 0 then
                  ∏ i : ZMod ℓ, if hi : ℓ - k ≤ i.val then
                    fv ((by rw [h i, ite_eq_left hi] : (x.val i).1 - (p i).val = d) ▸
                      backNonDeg (p i) (x.val i).2) else 1
                else 0 := by
              have hc : ∀ (b : ℕ) (hb : (ℓ - (ℓ - k)) * d = b) (w : PowCell (NonDegTuple G) ℓ b),
                  (C_B.iCycles ((ℓ - (ℓ - k)) * d) z_tail).hom (hb.symm ▸ Finsupp.single w (1 :
                    ZMod ℓ)) =
                  if h : ∀ i : ZMod ℓ, (w.val i).1 = if ℓ - k ≤ i.val then d else 0 then
                    ∏ i : ZMod ℓ, if hi : ℓ - k ≤ i.val then
                      fv ((by rw [h i, ite_eq_left hi] : (w.val i).1 = d) ▸ (w.val i).2) else 1
                  else 0 := by rintro _ rfl w; exact htail_eval w
              exact hc _ hsumR.symm (backPowTuple x p)
            rw [hL_ev, hR_ev]
            have hcond_iff :
                ((∀ j : ZMod ℓ, j ≠ i0 → (p j).val = 0) ∧
                 (∀ i : ZMod ℓ, (x.val i).1 - (p i).val = if ℓ - k ≤ i.val then d else 0)) ↔
                ((∀ i : ZMod ℓ, (x.val i).1 = if ℓ - (k + 1) ≤ i.val then d else 0) ∧
                 (∀ i : ZMod ℓ, (p i).val = if i = i0 then d else 0)) := by
              constructor
              · rintro ⟨hL, hR⟩
                have hp_i0 : (p i0).val = d := by
                  have h1 := hsumL
                  rw [Finset.sum_eq_single i0 (fun j _ hj ↦ hL j hj)
                    (fun h' ↦ absurd (Finset.mem_univ _) h')] at h1; exact h1
                have hp_all : ∀ i : ZMod ℓ, (p i).val = if i = i0 then d else 0 := fun i ↦ by
                  by_cases hi : i = i0
                  · subst hi; rw [ite_eq_left rfl]; exact hp_i0
                  · rw [ite_eq_right hi]; exact hL i hi
                refine ⟨fun i ↦ ?_, hp_all⟩
                have hpi := hp_all i
                have hri := hR i
                have hle := Nat.le_of_lt_succ (p i).isLt
                by_cases hi : i = i0
                · subst hi
                  rw [ite_eq_left rfl] at hpi
                  rw [hi0_val, ite_eq_left (le_refl _)]
                  rw [hi0_val, ite_eq_right (by omega)] at hri; omega
                · rw [ite_eq_right hi] at hpi
                  have hne_val : i.val ≠ ℓ - (k + 1) := fun hv ↦
                    hi (ZMod.val_injective ℓ (hv.trans hi0_val.symm))
                  have hiff_le : ℓ - (k + 1) ≤ i.val ↔ ℓ - k ≤ i.val := by omega
                  rw [if_congr hiff_le rfl rfl]; omega
              · rintro ⟨hx, hp⟩
                refine ⟨fun j hj ↦ by rw [hp j, ite_eq_right hj], fun i ↦ ?_⟩
                have hxi := hx i
                have hpi := hp i
                by_cases hi : i = i0
                · subst hi
                  rw [ite_eq_left rfl] at hpi
                  rw [hi0_val, ite_eq_left (le_refl _)] at hxi
                  rw [hi0_val, ite_eq_right (by omega)]; omega
                · rw [ite_eq_right hi] at hpi
                  have hne_val : i.val ≠ ℓ - (k + 1) := fun hv ↦
                    hi (ZMod.val_injective ℓ (hv.trans hi0_val.symm))
                  have hiff_le : ℓ - (k + 1) ≤ i.val ↔ ℓ - k ≤ i.val := by omega
                  rw [if_congr hiff_le rfl rfl] at hxi; omega
            by_cases hcond : (∀ i : ZMod ℓ, (x.val i).1 = if ℓ - (k + 1) ≤ i.val then d else 0) ∧
                (∀ i : ZMod ℓ, (p i).val = if i = i0 then d else 0)
            · rcases hcond_iff.mpr hcond with ⟨hL, hR⟩
              rw [dite_eq_left hcond, dite_eq_left hL, dite_eq_left hR]
              -- `powDiagExp = 0` because `q_i = 0` for `i ≤ i0` and `p_j = 0` for `j ≠ i0`!
              have hexp0 : powDiagExp (fun i ↦ (p i).val) (fun i ↦ (x.val i).1 - (p i).val) = 0 :=
                by
                rw [powDiagExp_def]
                refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
                split_ifs with hlt
                · by_cases hj : j = i0
                  · subst hj
                    have hqi : (x.val i).1 - (p i).val = 0 := by
                      rw [hR i, ite_eq_right (by omega)]
                    rw [hqi, zero_mul]
                  · rw [hL j hj, mul_zero]
                · rfl
              rw [hexp0, pow_zero, one_zsmul]
              -- Combine `i0` with `i ≠ i0`:
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
              conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
              have hi0_not : ¬ (ℓ - k ≤ i0.val) := by rw [hi0_val]; omega
              rw [dite_eq_right hi0_not, one_mul, dite_eq_left (by rw [hi0_val])]
              have hc : ∀ (m₁ m₂ : ℕ) (h12 : m₁ = m₂) (w : NonDegTuple G m₁) (s : Fin (m₂ + 1)),
                  (h12 ▸ w : NonDegTuple G m₂).1 s = w.1 ⟨s.val, by omega⟩ := by
                rintro _ _ rfl _ _; rfl
              congr 1
              · congr 1; apply Subtype.ext; funext t
                have hpi0 : (p i0).val = d := by rw [hcond.2 i0, ite_eq_left rfl]
                have hxi0 : (x.val i0).1 = d := by
                  rw [hcond.1 i0, hi0_val, ite_eq_left (le_refl _)]
                rw [hc _ _ hpi0, hc _ _ hxi0]; rfl
              · refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
                have hval_ne : i.val ≠ ℓ - (k + 1) := fun h ↦
                  hne (ZMod.val_injective ℓ (h.trans hi0_val.symm))
                by_cases hik : ℓ - k ≤ i.val
                · rw [dite_eq_left hik, dite_eq_left (by omega)]
                  have hpi0 : (p i).val = 0 := hL i hne
                  congr 1; apply Subtype.ext; funext t
                  rw [hc _ _ (by rw [hR i, ite_eq_left hik] : (x.val i).1 - (p i).val = d),
                    hc _ _ (by rw [hcond.1 i, ite_eq_left (by omega)] : (x.val i).1 = d)]
                  change (x.val i).2.1 ⟨(p i).val + t.val, _⟩ = (x.val i).2.1 ⟨t.val, _⟩
                  exact congrArg (x.val i).2.1 (Fin.ext (by simp [hpi0]))
                · rw [dite_eq_right hik, dite_eq_right (by omega)]
            · rw [dite_eq_right hcond]
              by_cases hL : ∀ j : ZMod ℓ, j ≠ i0 → (p j).val = 0
              · have hR : ¬ ∀ i : ZMod ℓ, (x.val i).1 - (p i).val =
                if ℓ - k ≤ i.val then d else 0 :=
                  fun hR' ↦ hcond (hcond_iff.mp ⟨hL, hR'⟩)
                rw [dite_eq_left hL, dite_eq_right hR, mul_zero, smul_zero]
              · rw [dite_eq_right hL, zero_mul, smul_zero]
          · have hnot : ¬ ((∀ i : ZMod ℓ, (x.val i).1 = if ℓ - (k + 1) ≤ i.val then d else 0) ∧
                (∀ i : ZMod ℓ, (p i).val = if i = i0 then d else 0)) := fun h ↦ by
              apply hsumL
              rw [Finset.sum_eq_single i0 (fun j _ hj ↦ by rw [h.2 j, ite_eq_right hj])
                (fun h' ↦ absurd (Finset.mem_univ _) h'), h.2 i0, ite_eq_left rfl]
            rw [dite_eq_right hnot]
            have hc := congrArg (fun φ ↦ φ.hom (Finsupp.single (frontPowTuple x p) 1 ⊗ₜ[ZMod ℓ]
                Finsupp.single (backPowTuple x p) 1))
              (TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left
                (trivialPairing (ZMod ℓ) (ZMod ℓ → G)) f_head f_tail
                (front_add_back_sum x p) hsumL)
            rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hc
            have hc0 : (TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (ZMod ℓ → G))
                f_head f_tail ((ℓ - (ℓ - (k + 1))) * d)).hom
                (ιPowSingle (k := ZMod ℓ) G ℓ (∑ i, (p i).val) (∑ i, ((x.val i).1 - (p i).val))
                  ((ℓ - (ℓ - (k + 1))) * d) (front_add_back_sum x p)
                  (frontPowTuple x p) (backPowTuple x p)) = 0 := hc
            rw [hc0, smul_zero]
        refine (Finset.sum_congr rfl fun p _ ↦ hterm p).trans ?_
        by_cases hx : ∀ i : ZMod ℓ, (x.val i).1 = if ℓ - (k + 1) ≤ i.val then d else 0
        · rw [dite_eq_left hx]
          let pStar : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1) := fun i ↦
            ⟨if i = i0 then d else 0, by
              have hxi := hx i
              by_cases hi : i = i0
              · subst hi
                rw [hi0_val, ite_eq_left (le_refl _)] at hxi
                rw [ite_eq_left rfl]; omega
              · rw [ite_eq_right hi]; exact Nat.zero_lt_succ _⟩
          rw [Finset.sum_eq_single pStar]
          · rw [dite_eq_left ⟨hx, fun i ↦ rfl⟩]
          · intro p _ hp
            have hnot : ¬ (∀ i : ZMod ℓ, (p i).val = if i = i0 then d else 0) := fun hall ↦
              hp (funext fun i ↦ Fin.ext (hall i))
            rw [dite_eq_right fun h ↦ hnot h.2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hx]
          exact Finset.sum_eq_zero fun p _ ↦ dite_eq_right fun h ↦ hx h.1
  obtain ⟨z0, hz0_eq, hz0_eval⟩ := hpart 0 (Nat.zero_le ℓ)
  change groupCohomology.cohomologyRingMap (k := ZMod ℓ) (wreathBaseIncl G ℓ) _ = suffixClass 0
  rw [hz0_eq, groupCohomology.cohomologyRingMap_of]
  have hdeg0 : 0 + ℓ * d = (ℓ - 0) * d := by simp
  have hof_cast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (w : groupCohomology T_B m₁),
      DirectSum.of (fun r ↦ (groupCohomology T_B r : Type)) m₁ w =
      DirectSum.of (fun r ↦ (groupCohomology T_B r : Type)) m₂ (hm ▸ w) := by
    rintro _ _ rfl _; rfl
  rw [hof_cast _ _ hdeg0]; congr 1
  have hstep : ∀ (m : ℕ) (hm : 0 + ℓ * d = m) (z : C_B.cycles m),
      (∀ x : PowCell (NonDegTuple G) ℓ m, (C_B.iCycles m z).hom (Finsupp.single x 1) =
        if h : ∀ i : ZMod ℓ, (x.val i).1 = d then ∏ i : ZMod ℓ, fv ((h i) ▸ (x.val i).2) else 0) →
      hm ▸ groupCohomology.map (wreathBaseIncl G ℓ) (𝟙 T_B) (0 + ℓ * d)
        (wreathPowerClass G ℓ 0 d v) = (groupCohomologyIso T_B m P_B).inv (C_B.homologyπ m z) := by
    rintro _ rfl z hz
    let T_W := Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)
    let C_W := (wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ) T_W
    let fv_hom : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ T_G := C_G.iCycles d v
    have hv_coc : (normBarResolution (ZMod ℓ) G).complex.d (d + 1) d ≫ fv_hom = 0 :=
      congrArg (fun g ↦ g v) (C_G.iCycles_d d (d + 1))
    let cycW : C_W.cycles (0 + ℓ * d) :=
      C_W.cyclesMk (wreathPowerCochain ℓ 0 d fv_hom) (0 + ℓ * d + 1) (by simp)
        (wreathPowerCochain_isCocycle ℓ 0 d fv_hom hv_coc)
    let φ := trivialResId ℓ (wreathBaseIncl G ℓ)
    have hnat := (ConcreteCategory.congr_hom ((wreathBaseIncl G ℓ).groupCohomologyIso_inv_naturality
      φ P_B (wreathResolution (ZMod ℓ) G ℓ) (wreathBaseInclChainMap (ZMod ℓ) G ℓ)
      (wreathBaseInclChainMap_aug (ZMod ℓ) G ℓ) (0 + ℓ * d)) (C_W.homologyπ (0 + ℓ * d) cycW)).symm
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    change groupCohomology.map (wreathBaseIncl G ℓ) φ (0 + ℓ * d)
      ((groupCohomologyIso T_W (0 + ℓ * d) (wreathResolution (ZMod ℓ) G ℓ)).inv
        (C_W.homologyπ (0 + ℓ * d) cycW)) = _
    refine hnat.trans ?_
    have hπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      ((wreathBaseIncl G ℓ).linearYonedaObjMap φ (wreathBaseInclChainMap (ZMod ℓ) G ℓ)) _) cycW
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
    dsimp only [C_W, T_W]; rw [hπ]; congr 2
    apply HomologicalComplex.moduleCat_iCycles_injective
    have hci := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      ((wreathBaseIncl G ℓ).linearYonedaObjMap φ (wreathBaseInclChainMap (ZMod ℓ) G ℓ)) _) cycW
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hci
    have hiW : C_W.iCycles (0 + ℓ * d) cycW = wreathPowerCochain ℓ 0 d fv_hom :=
      C_W.i_cyclesMk _ _ _ _
    rw [hci, hiW, MonoidHom.linearYonedaObjMap_f_apply]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    change (wreathPowerCochain ℓ 0 d fv_hom).hom ((Finsupp.linearCombination (ZMod ℓ)
        fun y : PowCell (NonDegTuple G) ℓ (0 + ℓ * d) ↦
          Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (0 + ℓ * d))
            (1 : ZMod ℓ)) (Finsupp.single x 1)) =
      (C_B.iCycles (0 + ℓ * d) z).hom (Finsupp.single x 1)
    rw [hz x, Finsupp.linearCombination_single, one_smul, wreathPowerCochain_single]
    simp_rw [wreathPowerVal_eq]
    by_cases h : ∀ i : ZMod ℓ, (x.val i).1 = d
    · rw [dite_eq_left ⟨rfl, h⟩, dite_eq_left h]
    · rw [dite_eq_right (fun h' ↦ h h'.2), dite_eq_right h]
  exact hstep ((ℓ - 0) * d) hdeg0 z0 fun x ↦ by
    rw [hz0_eval x]
    by_cases h : ∀ i : ZMod ℓ, (x.val i).1 = d
    · rw [dite_eq_left (fun i ↦ by rw [ite_eq_left (Nat.zero_le _)]; exact h i), dite_eq_left h]
      exact Finset.prod_congr rfl fun i _ ↦ dite_eq_left (Nat.zero_le _)
    · rw [dite_eq_right (fun h'' ↦ h fun i ↦ by simpa [Nat.zero_le] using h'' i), dite_eq_right h]

end BasePowCup

end PaperLib.Algebra.KTheory.QuillenFiniteField
