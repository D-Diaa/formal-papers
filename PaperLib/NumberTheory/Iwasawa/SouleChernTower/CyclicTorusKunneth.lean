/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import PaperLib.RepresentationTheory.Homological.CupProduct.Properties
import TauCeti.RepresentationTheory.Homological.Resolution

/-!
# Algebraic Künneth Theorem for Products with a Finite Cyclic Group

For a finite cyclic group `C = ⟨g⟩`, an arbitrary group `H`, and a commutative ring `k` with
`(Nat.card C : k) = 0`, this module constructs the exact algebraic Künneth isomorphism

`cyclicProdKunnethEquiv : (∀ p : Fin (d + 1), H^{d - p}(H, k)) ≃ₗ[k] H^d(C × H, k)`

given explicitly by the cup-product formula

`β ↦ ∑ p : Fin (d + 1), pr₁*(γ_p) ⌣ pr₂*(β p)`

where `γ_p = cyclicGen k g hg hcard p ∈ H^p(C, k)` are the canonical generators from
`CyclicCohomologyRing`.

Building on `CyclicProdResolution`, we construct the explicit Alexander–Whitney comparison map
`barToCyclicProd : B_•(C × H) ⟶ P_•(C) ⊗ B_•(H)` over `𝟙 k`, split the cochain complex
`Hom(P_•(C) ⊗ B_•(H), k)` into shifted copies of `inhomogeneousCochains` when
`(Nat.card C : k) = 0`, and evaluate the induced cohomology equivalence via
`TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open Rep.FiniteCyclicGroup
open TauCeti (cyclicLog pow_cyclicLog cyclicLog_lt cyclicLog_pow cyclicLog_mul)
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth

universe u

variable (k : Type u) {C : Type u} [CommRing k] [CommGroup C] [Fintype C]
  (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (H : Type u) [Group H]

private theorem prefixProd_contractNth_of_lt {r p : ℕ} (hp : p ≤ r) (j : Fin (r + 1))
    (hj : j.val < p) (v : Fin (r + 1) → H) :
    prefixProd p (Fin.contractNth j (· * ·) v) = prefixProd (p + 1) v := by
  induction p with
  | zero => omega
  | succ p ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | hjeq
    · rw [prefixProd_succ_of_lt hp, ih (Nat.le_of_lt hp) hjlt,
        prefixProd_succ_of_lt (Nat.succ_lt_succ hp)]
      exact congrArg _ (Fin.contractNth_apply_of_gt j (· * ·) v ⟨p, hp⟩ hjlt)
    · rw [prefixProd_succ_of_lt hp, prefixProd_succ_of_lt (Nat.succ_lt_succ hp),
        prefixProd_succ_of_lt (Nat.lt_succ_of_lt hp), mul_assoc]
      exact congrArg₂ (· * ·)
        (prefixProd_congr (Nat.le_of_lt hp) (Nat.le_of_lt (Nat.lt_succ_of_lt hp))
          fun i hi₁ _ hi ↦
            Fin.contractNth_apply_of_lt j (· * ·) v ⟨i, hi₁⟩ (hjeq ▸ hi))
        (Fin.contractNth_apply_of_eq j (· * ·) v ⟨p, hp⟩ hjeq.symm)

private theorem prefixProd_contractNth_of_ge {r p : ℕ} (hp : p ≤ r) (j : Fin (r + 1))
    (hj : p ≤ j.val) (v : Fin (r + 1) → H) :
    prefixProd p (Fin.contractNth j (· * ·) v) = prefixProd p v :=
  prefixProd_congr hp (Nat.le_succ_of_le hp) fun i hi₁ _ hi ↦
    Fin.contractNth_apply_of_lt j (· * ·) v ⟨i, hi₁⟩ (Nat.lt_of_lt_of_le hi hj)

private abbrev barPerVal (p : ℕ) (u : Fin p → C) : MonoidAlgebra k C :=
  (barToPeriodicAllF k g hg p).hom (Finsupp.single u (MonoidAlgebra.single 1 1))

private theorem barPerVal_mul_perDiffElem (r : ℕ) (u : Fin (r + 1) → C) :
    barPerVal k g hg (r + 1) u * perDiffElem k g (r + 1) =
      MonoidAlgebra.single (u 0) 1 * barPerVal k g hg r (fun i ↦ u i.succ) +
      ∑ j : Fin (r + 1),
        (-1 : k) ^ (j.val + 1) • barPerVal k g hg r (j.contractNth (· * ·) u) := by
  have hcomm := ConcreteCategory.congr_hom
    ((barToPeriodicAll k g hg).comm (r + 1) r)
    (Finsupp.single u (MonoidAlgebra.single 1 1))
  simp only [Rep.barResolution, Rep.barComplex, ChainComplex.of_d] at hcomm
  change (((Rep.FiniteCyclicGroup.chainComplexFunctor k g).obj (leftRegular k C)).d (r + 1) r).hom
      (barPerVal k g hg (r + 1) u) =
    (barToPeriodicAllF k g hg r).hom ((Rep.barComplex.d k C r).hom
      (Finsupp.single u (MonoidAlgebra.single 1 1))) at hcomm
  have hmul_act : ∀ (c : C) (a : MonoidAlgebra k C),
      (leftRegular k C).ρ c a = MonoidAlgebra.single c 1 * a := fun c a ↦ by
    induction a using MonoidAlgebra.induction_on with
    | of y =>
      rw [MonoidAlgebra.of_apply, Representation.ofMulAction_single,
        MonoidAlgebra.single_mul_single, one_mul, smul_eq_mul]
    | add _ _ h₁ h₂ => rw [map_add, mul_add, h₁, h₂]
    | smul _ _ ha => simp [ha]
  have hL :
      (((Rep.FiniteCyclicGroup.chainComplexFunctor k g).obj (leftRegular k C)).d (r + 1) r).hom
        (barPerVal k g hg (r + 1) u) =
      barPerVal k g hg (r + 1) u * perDiffElem k g (r + 1) := by
    rcases Nat.even_or_odd r with hr | hr
    · have hodd : Odd (r + 1) := hr.add_one
      have hne : ¬ Even (r + 1) := Nat.not_even_iff_odd.mpr hodd
      have hd_odd : (((Rep.FiniteCyclicGroup.chainComplexFunctor k g).obj
          (leftRegular k C)).d (r + 1) r).hom (barPerVal k g hg (r + 1) u) =
          (leftRegular k C).ρ g (barPerVal k g hg (r + 1) u) - barPerVal k g hg (r + 1) u := by
        simp only [Rep.FiniteCyclicGroup.chainComplexFunctor, HomologicalComplex.alternatingConst_d,
          ite_eq_right hne, ComplexShape.down_Rel, ↓reduceIte]
        rfl
      rw [hd_odd, hmul_act, perDiffElem_of_odd k g hodd, mul_sub, mul_comm,
        ← MonoidAlgebra.one_def, mul_one]
    · have hev : Even (r + 1) := hr.add_one
      have hno : ¬ Odd (r + 1) := Nat.not_odd_iff_even.mpr hev
      have hd_even : (((Rep.FiniteCyclicGroup.chainComplexFunctor k g).obj
          (leftRegular k C)).d (r + 1) r).hom (barPerVal k g hg (r + 1) u) =
          ∑ c : C, (leftRegular k C).ρ c (barPerVal k g hg (r + 1) u) := by
        have h1 : ((Rep.FiniteCyclicGroup.chainComplexFunctor k g).obj
            (leftRegular k C)).d (r + 1) r = (leftRegular k C).norm.asHom := by
          simp only [Rep.FiniteCyclicGroup.chainComplexFunctor,
            HomologicalComplex.alternatingConst_d, ite_eq_left hev, ComplexShape.down_Rel,
            ↓reduceIte]
          rfl
        rw [h1]
        change (leftRegular k C).ρ.norm (barPerVal k g hg (r + 1) u) = _
        simp [Representation.norm]
      rw [hd_even]; simp_rw [hmul_act]
      rw [perDiffElem_of_even k g hno, mul_comm, Finset.sum_mul]
  have hR : (barToPeriodicAllF k g hg r).hom ((Rep.barComplex.d k C r).hom
      (Finsupp.single u (MonoidAlgebra.single 1 1))) =
      MonoidAlgebra.single (u 0) 1 * barPerVal k g hg r (fun i ↦ u i.succ) +
      ∑ j : Fin (r + 1),
        (-1 : k) ^ (j.val + 1) • barPerVal k g hg r (j.contractNth (· * ·) u) := by
    rw [Rep.barComplex.d_single, map_add, map_sum]
    congr 1
    · have hs : Finsupp.single (fun i ↦ u i.succ) (MonoidAlgebra.single (u 0) (1 : k)) =
          (free k C (Fin r → C)).ρ (u 0)
            (Finsupp.single (fun i ↦ u i.succ) (MonoidAlgebra.single 1 1)) := by
        simp [Rep.free, Representation.ofMulAction_single]
      rw [hs, Rep.hom_comm_apply, hmul_act]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs : Finsupp.single (j.contractNth (· * ·) u)
            (MonoidAlgebra.single 1 ((-1 : k) ^ (j.val + 1))) =
          (-1 : k) ^ (j.val + 1) • Finsupp.single (j.contractNth (· * ·) u)
            (MonoidAlgebra.single (1 : C) (1 : k)) := by
        rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul]
  exact hL.symm.trans (hcomm.trans hR)

/-- Degree-`d` Alexander–Whitney chain map `B_d(C × H) ⟶ (P_•(C) ⊗ B_•(H))_d`
(`\label{def:sct-ctk-aw}`). -/
private def barToCyclicProdF (d : ℕ) :
    free k (C × H) (Fin d → C × H) ⟶ free k (C × H) (ProdIdx H d) :=
  freeLift k (C × H) _ fun v ↦
    ∑ p : Fin (d + 1),
      Finsupp.single ⟨p, fun j ↦ (v ⟨p.val + j.val, by omega⟩).2⟩
        (inlMA k C H (barPerVal k g hg p.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) *
          MonoidAlgebra.single ((1 : C), prefixProd p.val (fun i ↦ (v i).2)) 1)

private theorem barToCyclicProdF_single (d : ℕ) (v : Fin d → C × H) :
    (barToCyclicProdF k g hg H d).hom (Finsupp.single v (MonoidAlgebra.single 1 1)) =
      ∑ p : Fin (d + 1),
        Finsupp.single ⟨p, fun j ↦ (v ⟨p.val + j.val, by omega⟩).2⟩
          (inlMA k C H (barPerVal k g hg p.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) *
            MonoidAlgebra.single ((1 : C), prefixProd p.val (fun i ↦ (v i).2)) 1) := by
  simp [barToCyclicProdF]

private abbrev awTerm {d : ℕ} (v : Fin d → C × H) (r : Fin (d + 1)) :
    free k (C × H) (ProdIdx H d) :=
  Finsupp.single ⟨r, fun l ↦ (v ⟨r.val + l.val, by omega⟩).2⟩
    (inlMA k C H (barPerVal k g hg r.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) *
      MonoidAlgebra.single ((1 : C), prefixProd r.val (fun i ↦ (v i).2)) 1)

private theorem barToCyclicProdF_comm (d : ℕ) :
    barToCyclicProdF k g hg H (d + 1) ≫ prodDiff k g H d =
      Rep.barComplex.d k (C × H) d ≫ barToCyclicProdF k g hg H d := by
  refine free_ext _ _ _ _ _ fun v ↦ ?_
  rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply, barToCyclicProdF_single]
  simp only [prodDiff_eq_add, Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply,
    map_sum]
  let cTerm (r : Fin (d + 1)) (j : Fin (d + 1)) : free k (C × H) (ProdIdx H d) :=
    (-1 : k) ^ (j.val + 1) • awTerm k g hg H (j.contractNth (· * ·) v) r
  let bdy (r : Fin (d + 1)) : free k (C × H) (ProdIdx H d) :=
    Finsupp.single ⟨r, fun j ↦ (v ⟨r.val + 1 + j.val, by omega⟩).2⟩
      (inlMA k C H (barPerVal k g hg r.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) *
        MonoidAlgebra.single (1, prefixProd (r.val + 1) (fun i ↦ (v i).2)) 1)
  let lead (r : Fin (d + 1)) : free k (C × H) (ProdIdx H d) :=
    Finsupp.single ⟨r, fun j ↦ (v ⟨r.val + 1 + j.val, by omega⟩).2⟩
      (MonoidAlgebra.single (v 0) 1 *
        (inlMA k C H (barPerVal k g hg r.val (fun i ↦ (v ⟨i.val + 1, by omega⟩).1)) *
          MonoidAlgebra.single (1, prefixProd r.val (fun i : Fin d ↦ (v i.succ).2)) 1))
  have hH : ∑ p : Fin (d + 2), (prodDiffH k g H d).hom (awTerm k g hg H v p) =
      ∑ r : Fin (d + 1),
        (lead r + ((∑ j : Fin r.val, cTerm r ⟨j.val, by omega⟩) +
          (-1 : k) ^ (r.val + 1) • bdy r)) := by
    rw [Fin.sum_univ_succ, map_free_single_mul, prodDiffH_single_zero, Finsupp.mapRange_zero,
      zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_free_single_mul, prodDiffH_single_succ, Finsupp.mapRange_single]
    have hidx_cast :
        (fun j : Fin (d + 1 - r.succ.val) ↦ (v ⟨r.succ.val + j.val, by omega⟩).2) ∘
          Fin.cast (Nat.succ_sub_succ_eq_sub d r.val).symm =
        fun j : Fin (d - r.val) ↦ (v ⟨r.val + 1 + j.val, by omega⟩).2 := by
      funext j; rfl
    rw [hidx_cast]
    have hswap :
        (inlMA k C H (barPerVal k g hg r.succ.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) *
          MonoidAlgebra.single (1, prefixProd r.succ.val (fun i ↦ (v i).2)) 1) *
          inlMA k C H (perDiffElem k g (r.val + 1)) =
        inlMA k C H (barPerVal k g hg (r.val + 1) (fun i ↦ (v ⟨i.val, by omega⟩).1) *
          perDiffElem k g (r.val + 1)) *
          MonoidAlgebra.single (1, prefixProd (r.val + 1) (fun i ↦ (v i).2)) 1 := by
      rw [mul_assoc, ← inrMA_single, ← inlMA_mul_inrMA_comm, ← mul_assoc, ← map_mul, inrMA_single]
      rfl
    rw [hswap, barPerVal_mul_perDiffElem, map_add, map_sum, add_mul, Finset.sum_mul,
      Finsupp.single_add,
      show Finsupp.single (⟨r, fun j ↦ (v ⟨r.val + 1 + j.val, by omega⟩).2⟩ : ProdIdx H d)
          (∑ x : Fin (r.val + 1), _) =
        ∑ x : Fin (r.val + 1),
          Finsupp.single (⟨r, fun j ↦ (v ⟨r.val + 1 + j.val, by omega⟩).2⟩ : ProdIdx H d) _ from
        map_sum (Finsupp.singleAddHom _) _ _,
      Fin.sum_univ_castSucc]
    have h0 : Finsupp.single ⟨r, fun j ↦ (v ⟨r.val + 1 + j.val, by omega⟩).2⟩
        (inlMA k C H (MonoidAlgebra.single (v 0).1 1 *
          barPerVal k g hg r.val (fun i ↦ (v ⟨i.val + 1, by omega⟩).1)) *
          MonoidAlgebra.single (1, prefixProd (r.val + 1) (fun i ↦ (v i).2)) 1) = lead r := by
      dsimp only [lead]; congr 1
      have hmul2 : MonoidAlgebra.single ((1 : C), (v 0).2 *
            prefixProd r.val (fun i : Fin d ↦ (v i.succ).2)) (1 : k) =
          MonoidAlgebra.single (1, (v 0).2) 1 *
            MonoidAlgebra.single (1, prefixProd r.val (fun i : Fin d ↦ (v i.succ).2)) 1 := by
        rw [MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, one_mul, one_mul]
      rw [map_mul, inlMA_single, prefixProd_succ_eq_mul_tail (Nat.le_of_lt_succ r.2), hmul2,
        mul_assoc, ← mul_assoc (inlMA k C H _), ← inrMA_single, inlMA_mul_inrMA_comm,
        ← mul_assoc, inrMA_single, ← mul_assoc (MonoidAlgebra.single ((v 0).1, (1 : H)) (1 : k)),
        MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, mul_one, one_mul, one_mul, Prod.mk.eta,
        mul_assoc]
    have hlt : ∑ j : Fin r.val,
        Finsupp.single ⟨r, fun l ↦ (v ⟨r.val + 1 + l.val, by omega⟩).2⟩
          (inlMA k C H ((-1 : k) ^ (j.castSucc.val + 1) • barPerVal k g hg r.val
            (j.castSucc.contractNth (· * ·) (fun i ↦ (v ⟨i.val, by omega⟩).1))) *
            MonoidAlgebra.single (1, prefixProd (r.val + 1) (fun i ↦ (v i).2)) 1) =
        ∑ j : Fin r.val, cTerm r ⟨j.val, by omega⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [cTerm, awTerm]
      rw [map_smul, smul_mul_assoc, ← Finsupp.smul_single]; congr 1
      have hidx : (fun l : Fin (d - r.val) ↦ (v ⟨r.val + 1 + l.val, by omega⟩).2) =
          fun l ↦ ((Fin.contractNth ⟨j.val, by omega⟩ (· * ·) v)
            ⟨r.val + l.val, by omega⟩).2 := by
        funext l
        rw [Fin.contractNth_apply_of_gt ⟨j.val, by omega⟩ (· * ·) v
          ⟨r.val + l.val, by omega⟩ (by dsimp; omega)]
        congr 2; ext; dsimp; omega
      have hcarg : j.castSucc.contractNth (· * ·)
            (fun i : Fin (r.val + 1) ↦ (v ⟨i.val, by omega⟩).1) =
          fun i : Fin r.val ↦ ((Fin.contractNth ⟨j.val, by omega⟩ (· * ·) v)
            ⟨i.val, by omega⟩).1 := by
        funext i
        rcases lt_trichotomy i.val j.val with h1 | h2 | h3
        · rw [Fin.contractNth_apply_of_lt _ _ _ _ h1, Fin.contractNth_apply_of_lt _ _ _ _ h1]; rfl
        · rw [Fin.contractNth_apply_of_eq _ _ _ _ h2, Fin.contractNth_apply_of_eq _ _ _ _ h2]; rfl
        · rw [Fin.contractNth_apply_of_gt _ _ _ _ h3, Fin.contractNth_apply_of_gt _ _ _ _ h3]; rfl
      have hpref : prefixProd (r.val + 1) (fun i ↦ (v i).2) =
          prefixProd r.val
            (fun i ↦ ((Fin.contractNth ⟨j.val, by omega⟩ (· * ·) v) i).2) := by
        have hcomp : (fun i : Fin d ↦ ((Fin.contractNth ⟨j.val, by omega⟩ (· * ·) v) i).2) =
            Fin.contractNth ⟨j.val, by omega⟩ (· * ·) (fun i ↦ (v i).2) := by
          funext i
          rcases lt_trichotomy i.val j.val with h1 | h2 | h3
          · rw [Fin.contractNth_apply_of_lt _ _ _ _ h1, Fin.contractNth_apply_of_lt _ _ _ _ h1]
          · rw [Fin.contractNth_apply_of_eq _ _ _ _ h2, Fin.contractNth_apply_of_eq _ _ _ _ h2]
            rfl
          · rw [Fin.contractNth_apply_of_gt _ _ _ _ h3, Fin.contractNth_apply_of_gt _ _ _ _ h3]
        rw [hcomp, prefixProd_contractNth_of_lt H (Nat.le_of_lt_succ r.2) ⟨j.val, by omega⟩ j.2]
      rw [hidx, hcarg, hpref]
    have hlast : Finsupp.single ⟨r, fun j ↦ (v ⟨r.val + 1 + j.val, by omega⟩).2⟩
        (inlMA k C H ((-1 : k) ^ ((Fin.last r.val).val + 1) •
          barPerVal k g hg r.val
            ((Fin.last r.val).contractNth (· * ·) (fun i ↦ (v ⟨i.val, by omega⟩).1))) *
          MonoidAlgebra.single (1, prefixProd (r.val + 1) (fun i ↦ (v i).2)) 1) =
        (-1 : k) ^ (r.val + 1) • bdy r := by
      dsimp only [bdy]
      rw [map_smul, smul_mul_assoc, ← Finsupp.smul_single, Fin.val_last]
      congr 2; congr 2; congr 1
      funext i; rw [Fin.contractNth_apply_of_lt (Fin.last r.val) _ _ i i.2]; rfl
    have h0' : Finsupp.single ⟨r, fun j ↦ (v ⟨r.val + 1 + j.val, by omega⟩).2⟩
        (inlMA k C H (MonoidAlgebra.single (v ⟨(0 : Fin (r.val + 1)).val, by omega⟩).1 1 *
          barPerVal k g hg r.val (fun i ↦ (v ⟨i.succ.val, by omega⟩).1)) *
          MonoidAlgebra.single (1, prefixProd (r.val + 1) (fun i ↦ (v i).2)) 1) = lead r := h0
    rw [h0', hlt, hlast]
  have hV : ∑ p : Fin (d + 2), (prodDiffV k C H d).hom (awTerm k g hg H v p) =
      ∑ r : Fin (d + 1),
        ((-1 : k) ^ r.val • bdy r +
          ∑ j : Fin ((d - r.val) + 1), cTerm r ⟨r.val + j.val, by omega⟩) := by
    rw [Fin.sum_univ_castSucc, map_free_single_mul, prodDiffV_single_last, Finsupp.mapRange_zero,
      add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_free_single_mul, prodDiffV_single_castSucc, mapRange_mulLeft_smul,
      Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single]
    change (-1 : k) ^ r.val • (Finsupp.single _ _ + Finsupp.mapRange
        (AddMonoidHom.mulLeft _) (mul_zero _) _) = _
    rw [mapRange_finset_sum]
    simp only [Finsupp.mapRange_single, AddMonoidHom.coe_mulLeft, smul_add, Finset.smul_sum,
      Fin.val_castSucc]
    congr 1
    · dsimp only [bdy]; congr 1
      have htail : (fun i : Fin (d - r.val) ↦
            ((fun j : Fin (d + 1 - r.val) ↦ (v ⟨r.val + j.val, by omega⟩).2) ∘
              Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) i.succ) =
          fun j ↦ (v ⟨r.val + 1 + j.val, by omega⟩).2 :=
        funext fun j ↦ congrArg Prod.snd (congrArg v (Fin.ext (by dsimp; omega)))
      have hmul : (inlMA k C H (barPerVal k g hg r.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) *
            MonoidAlgebra.single (1, prefixProd r.val (fun i ↦ (v i).2)) 1) *
            MonoidAlgebra.single (1, (v ⟨r.val, by omega⟩).2) 1 =
          inlMA k C H (barPerVal k g hg r.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) *
            MonoidAlgebra.single (1, prefixProd (r.val + 1) (fun i ↦ (v i).2)) 1 := by
        rw [mul_assoc, MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, one_mul, one_mul,
          prefixProd_succ_of_lt (show r.val < d + 1 by omega)]
      rw [htail]; exact congrArg (Finsupp.single _) hmul
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [cTerm, awTerm]
      rw [show MonoidAlgebra.single ((1 : C), (1 : H)) ((-1 : k) ^ (j.val + 1)) =
          (-1 : k) ^ (j.val + 1) • MonoidAlgebra.single ((1 : C), (1 : H)) (1 : k) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
        mul_smul_comm, ← Finsupp.smul_single, smul_smul, ← pow_add,
        show r.val + (j.val + 1) = r.val + j.val + 1 by omega]
      congr 1
      let idx : Fin (d + 1) := ⟨r.val + j.val, by omega⟩
      have hmul1 : (inlMA k C H (barPerVal k g hg r.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) *
            MonoidAlgebra.single (1, prefixProd r.val (fun i ↦ (v i).2)) 1) *
            MonoidAlgebra.single ((1 : C), (1 : H)) 1 =
          inlMA k C H (barPerVal k g hg r.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) *
            MonoidAlgebra.single (1, prefixProd r.val (fun i ↦ (v i).2)) 1 := by
        change _ * MonoidAlgebra.single (1 : C × H) (1 : k) = _
        rw [← MonoidAlgebra.one_def, mul_one]
      have hcarg : (fun i : Fin r.val ↦ ((idx.contractNth (· * ·) v) ⟨i.val, by omega⟩).1) =
          fun i : Fin r.val ↦ (v ⟨i.val, by omega⟩).1 := by
        funext i; rw [Fin.contractNth_apply_of_lt _ _ _ _ (by dsimp [idx]; omega)]; rfl
      have hpref : prefixProd r.val (fun i ↦ ((idx.contractNth (· * ·) v) i).2) =
          prefixProd r.val (fun i ↦ (v i).2) := by
        have hcomp : (fun i : Fin d ↦ ((idx.contractNth (· * ·) v) i).2) =
            idx.contractNth (· * ·) (fun i ↦ (v i).2) := by
          funext i
          rcases lt_trichotomy i.val (r.val + j.val) with h1 | h2 | h3
          · rw [Fin.contractNth_apply_of_lt _ _ _ _ h1, Fin.contractNth_apply_of_lt _ _ _ _ h1]
          · rw [Fin.contractNth_apply_of_eq _ _ _ _ h2, Fin.contractNth_apply_of_eq _ _ _ _ h2]
            rfl
          · rw [Fin.contractNth_apply_of_gt _ _ _ _ h3, Fin.contractNth_apply_of_gt _ _ _ _ h3]
        rw [hcomp, prefixProd_contractNth_of_ge H (Nat.le_of_lt_succ r.2) idx
          (by dsimp [idx]; omega)]
      have hidx : j.contractNth (· * ·)
            ((fun l : Fin (d + 1 - r.val) ↦ (v ⟨r.val + l.val, by omega⟩).2) ∘
              Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) =
          fun l ↦ ((idx.contractNth (· * ·) v) ⟨r.val + l.val, by omega⟩).2 := by
        funext l
        rcases lt_trichotomy l.val j.val with h1 | h2 | h3
        · rw [Fin.contractNth_apply_of_lt j _ _ l h1,
            Fin.contractNth_apply_of_lt idx _ _ ⟨r.val + l.val, by omega⟩
              (by dsimp [idx]; omega)]
          rfl
        · rw [Fin.contractNth_apply_of_eq j _ _ l h2,
            Fin.contractNth_apply_of_eq idx _ _ ⟨r.val + l.val, by omega⟩
              (by dsimp [idx]; omega)]
          simp only [Function.comp_apply, Prod.snd_mul]
          exact congrArg₂ (· * ·)
            (congrArg Prod.snd (congrArg v (Fin.ext (by simp))))
            (congrArg Prod.snd (congrArg v (Fin.ext (by simp; omega))))
        · rw [Fin.contractNth_apply_of_gt j _ _ l h3,
            Fin.contractNth_apply_of_gt idx _ _ ⟨r.val + l.val, by omega⟩
              (by dsimp [idx]; omega)]
          exact congrArg Prod.snd (congrArg v (Fin.ext (by simp; omega)))
      rw [hmul1, hcarg, hpref, hidx]
  rw [Finset.sum_add_distrib, hH, hV, ← Finset.sum_add_distrib, Rep.barComplex.d_single,
    map_add, map_sum]
  have hR0 : (barToCyclicProdF k g hg H d).hom
      (Finsupp.single (fun i ↦ v i.succ) (MonoidAlgebra.single (v 0) 1)) =
      ∑ r : Fin (d + 1), lead r := by
    rw [map_free_single_mul, barToCyclicProdF_single]
    change Finsupp.mapRange (AddMonoidHom.mulLeft (MonoidAlgebra.single (v 0) 1)) (mul_zero _) _ = _
    rw [mapRange_finset_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finsupp.mapRange_single]; dsimp only [lead]
    exact congrArg₂ Finsupp.single
      (congrArg (Sigma.mk r) (funext fun j ↦
        congrArg Prod.snd (congrArg v (Fin.ext (by simp; omega)))))
      (congrArg (MonoidAlgebra.single (v 0) 1 * ·)
        (congrArg (· * MonoidAlgebra.single (1, prefixProd r.val (fun i : Fin d ↦ (v i.succ).2)) 1)
          (congrArg (inlMA k C H) (congrArg (barPerVal k g hg r.val)
            (funext fun i ↦ congrArg Prod.fst (congrArg v (Fin.ext rfl)))))))
  have hRj : ∑ j : Fin (d + 1), (barToCyclicProdF k g hg H d).hom
      (Finsupp.single (j.contractNth (· * ·) v)
        (MonoidAlgebra.single 1 ((-1 : k) ^ (j.val + 1)))) =
      ∑ r : Fin (d + 1),
        ((∑ j : Fin r.val, cTerm r ⟨j.val, by omega⟩) +
          ∑ j : Fin ((d - r.val) + 1), cTerm r ⟨r.val + j.val, by omega⟩) := by
    have hstep (j : Fin (d + 1)) : (barToCyclicProdF k g hg H d).hom
        (Finsupp.single (j.contractNth (· * ·) v)
          (MonoidAlgebra.single 1 ((-1 : k) ^ (j.val + 1)))) =
        ∑ r : Fin (d + 1), cTerm r j := by
      have hs : Finsupp.single (j.contractNth (· * ·) v)
            (MonoidAlgebra.single 1 ((-1 : k) ^ (j.val + 1))) =
          (-1 : k) ^ (j.val + 1) • Finsupp.single (j.contractNth (· * ·) v)
            (MonoidAlgebra.single (1 : C × H) (1 : k)) := by
        rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, barToCyclicProdF_single, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsplit : r.val + ((d - r.val) + 1) = d + 1 := by omega
    rw [← Equiv.sum_comp (finCongr hsplit), Fin.sum_univ_add]; rfl
  rw [hR0, hRj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcancel : (-1 : k) ^ (r.val + 1) • bdy r + (-1 : k) ^ r.val • bdy r = 0 := by
    rw [← add_smul, pow_succ, mul_neg_one, neg_add_cancel, zero_smul]
  calc _ = (lead r + ((∑ j : Fin r.val, cTerm r ⟨j.val, by omega⟩) +
        ∑ j : Fin ((d - r.val) + 1), cTerm r ⟨r.val + j.val, by omega⟩)) +
      ((-1 : k) ^ (r.val + 1) • bdy r + (-1 : k) ^ r.val • bdy r) := by abel
    _ = _ := by rw [hcancel, add_zero]

/-- Explicit Alexander–Whitney comparison chain map `B_•(C × H) ⟶ P_•(C) ⊗ B_•(H)`
(`\label{def:sct-ctk-aw}`). -/
private def barToCyclicProd :
    (Rep.barResolution k (C × H)).complex ⟶ (cyclicProdResolution k g hg H).complex where
  f := barToCyclicProdF k g hg H
  comm' := by
    rintro i j rfl
    rw [cyclicProdResolution_complex_d]
    exact (barToCyclicProdF_comm k g hg H j).trans
      (congrArg (· ≫ _) (Rep.barComplex.d_def k (C × H)).symm)

private theorem barToCyclicProd_f_zero_comp_π :
    (barToCyclicProd k g hg H).f 0 ≫ (cyclicProdResolution k g hg H).π.f 0 =
      (Rep.barResolution k (C × H)).π.f 0 := by
  change barToCyclicProdF k g hg H 0 ≫ (cyclicProdResolution k g hg H).π.f 0 = _
  rw [cyclicProdResolution_π_f_zero]
  refine free_ext _ _ _ _ _ fun v ↦ ?_
  change (cyclicProdAug k C H).hom ((barToCyclicProdF k g hg H 0).hom
      (Finsupp.single v (MonoidAlgebra.single 1 1))) = _
  rw [barToCyclicProdF_single, Fin.sum_univ_one]
  simp only [Fin.val_zero]
  have h0 : barPerVal k g hg 0 (fun i : Fin 0 ↦ (v ⟨i.val, by omega⟩).1) =
      MonoidAlgebra.single 1 1 := by
    have := barToPeriodicAllF_even k g hg 0 (fun i : Fin 0 ↦ (v ⟨i.val, by omega⟩).1)
    simpa [barPerVal, carryProd_zero] using this
  rw [h0, inlMA_single, prefixProd_zero, MonoidAlgebra.single_mul_single, Prod.mk_mul_mk,
    one_mul, one_mul, one_mul]
  have hl : (cyclicProdAug k C H).hom
      (Finsupp.single (⟨0, fun j : Fin 0 ↦ (v ⟨0 + j.val, by omega⟩).2⟩ : ProdIdx H 0)
        (MonoidAlgebra.single ((1 : C), (1 : H)) 1)) = 1 := cyclicProdAug_single_one k C H _
  exact hl.trans (TauCeti.Rep.barResolution_π_f_zero_single (k := k) v 1 1).symm

/-- Cochain-level identification of `Hom_{k[C×H]}(P_•(C) ⊗ B_•(H), k)` with cochain tuples
on `H` (`\label{lem:sct-ctk-splitting}`). -/
private def prodCochainEquiv (d : ℕ) :
    (((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).X d : Type u)
      ≃ₗ[k] ∀ p : Fin (d + 1), (inhomogeneousCochains (Rep.trivial k H k)).X (d - p.val) where
  toFun f p h := f.hom (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := freeLift k (C × H) (Rep.trivial k (C × H) k) fun ⟨p, h⟩ ↦ φ p h
  left_inv f := by
    let f' : free k (C × H) (ProdIdx H d) ⟶ Rep.trivial k (C × H) k := f
    change freeLift k (C × H) (Rep.trivial k (C × H) k) _ = f'
    exact free_ext _ _ _ _ _ fun ⟨p, h⟩ ↦ by simp [Rep.freeLift, f']; rfl
  right_inv φ := funext fun p ↦ funext fun h ↦ by
    change (freeLift k (C × H) (Rep.trivial k (C × H) k) _).hom _ = _
    simp [Rep.freeLift]

private def maAug {G : Type u} : MonoidAlgebra k G →ₗ[k] k :=
  (Finsupp.lsum k fun _ : G ↦ LinearMap.id) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem maAug_single {G : Type u} (x : G) (r : k) :
    maAug k (MonoidAlgebra.single x r) = r := by
  simp [maAug]

omit [Fintype C] in
private theorem trivial_hom_single_mul {α : Type u}
    (f : free k (C × H) α ⟶ Rep.trivial k (C × H) k) (a : α) (m : MonoidAlgebra k (C × H)) :
    f.hom (Finsupp.single a m) =
      maAug k m * f.hom (Finsupp.single a (MonoidAlgebra.single 1 1)) := by
  induction m using MonoidAlgebra.induction_on with
  | of g₀ =>
    rw [MonoidAlgebra.of_apply]
    have hs : Finsupp.single a (MonoidAlgebra.single g₀ (1 : k)) =
        (free k (C × H) α).ρ g₀ (Finsupp.single a (MonoidAlgebra.single 1 1)) := by
      simp [Rep.free, Representation.ofMulAction_single]
    rw [hs, Rep.hom_comm_apply, maAug_single, Representation.trivial_apply, one_mul]
  | add _ _ h₁ h₂ => rw [Finsupp.single_add, map_add, h₁, h₂, map_add, add_mul]
  | smul _ _ hm =>
    rw [← Finsupp.smul_single, map_smul, hm, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

private theorem trivial_hom_perDiffElem (hcard : (Nat.card C : k) = 0) (p : ℕ) :
    maAug k (inlMA k C H (perDiffElem k g p)) = 0 := by
  by_cases hp : Odd p
  · simp only [perDiffElem_of_odd k g hp, map_sub, inlMA_single, maAug_single, sub_self]
  · simp only [perDiffElem_of_even k g hp, map_sum, inlMA_single, maAug_single]
    simp [← Nat.card_eq_fintype_card, hcard]

private theorem prodCochainEquiv_d (hcard : (Nat.card C : k) = 0) (d : ℕ)
    (f : ((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).X d) :
    (prodCochainEquiv k g H (d + 1)
        (((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).d d (d + 1) f)
        (Fin.last (d + 1)) = 0) ∧
    ∀ (r : Fin (d + 1)) (h : Fin (d + 1 - r.val) → H),
      prodCochainEquiv k g H (d + 1)
          (((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).d d (d + 1) f)
          r.castSucc h =
        (-1 : k) ^ r.val • inhomogeneousCochains.d (Rep.trivial k H k) (d - r.val)
          (prodCochainEquiv k g H d f r)
          (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) := by
  let f' : free k (C × H) (ProdIdx H d) ⟶ Rep.trivial k (C × H) k := f
  have hd_apply : ∀ (p : Fin (d + 2)) (h : Fin (d + 1 - p.val) → H),
      prodCochainEquiv k g H (d + 1)
        (((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).d d (d + 1) f)
        p h =
      f'.hom ((prodDiffH k g H d).hom (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) +
      f'.hom ((prodDiffV k C H d).hom (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) :=
    fun p h ↦ by
      have hd_eq : (cyclicProdComplex k g H).d (d + 1) d = prodDiff k g H d :=
        ChainComplex.of_d (fun d ↦ free k (C × H) (ProdIdx H d)) (prodDiff k g H) d
      change f'.hom (((cyclicProdComplex k g H).d (d + 1) d).hom
        (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) = _
      rw [hd_eq, prodDiff_eq_add]
      exact map_add f'.hom _ _
  have hH_zero : ∀ (p : Fin (d + 2)) (h : Fin (d + 1 - p.val) → H),
      f'.hom ((prodDiffH k g H d).hom (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) = 0 :=
    fun p ↦ Fin.cases (motive := fun p : Fin (d + 2) ↦ ∀ h : Fin (d + 1 - p.val) → H,
        f'.hom ((prodDiffH k g H d).hom (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) = 0)
      (fun h ↦ by rw [prodDiffH_single_zero, map_zero])
      (fun r h ↦ by
        rw [prodDiffH_single_succ, trivial_hom_single_mul, trivial_hom_perDiffElem k g H hcard,
          zero_mul]) p
  refine ⟨by funext h; rw [hd_apply, hH_zero, prodDiffV_single_last, map_zero, add_zero]; rfl,
    fun r h ↦ ?_⟩
  rw [hd_apply, hH_zero, zero_add, prodDiffV_single_castSucc, map_smul, map_add, map_sum]
  congr 1
  rw [trivial_hom_single_mul, maAug_single, one_mul,
    inhomogeneousCochains.d_hom_apply]
  simp only [Representation.trivial_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trivial_hom_single_mul, maAug_single, smul_eq_mul]; rfl

private def prodFwdZ (hcard : (Nat.card C : k) = 0) (d : ℕ) :
    (((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).cycles d : Type u)
      →ₗ[k] ∀ p : Fin (d + 1), cocycles (Rep.trivial k H k) (d - p.val) where
  toFun z p := cocyclesMk (prodCochainEquiv k g H d
      (((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).iCycles d z) p) (by
    let P := (cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)
    have hz : P.d d (d + 1) (P.iCycles d z) = 0 := P.moduleCat_d_iCycles_apply d (d + 1) z
    have hstep := (prodCochainEquiv_d k g H hcard d (P.iCycles d z)).2 p
    funext h
    have h0 : (-1 : k) ^ p.val * inhomogeneousCochains.d (Rep.trivial k H k) (d - p.val)
        (prodCochainEquiv k g H d (P.iCycles d z) p) h = 0 := by
      have hc := hstep (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ p.2)))
      rw [hz, map_zero, Pi.zero_apply, smul_eq_mul] at hc
      have hcomp : (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ p.2))) ∘
          Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ p.2)).symm = h := funext fun _ ↦ rfl
      rw [hcomp] at hc
      exact hc.symm
    have h1 := congrArg ((-1 : k) ^ p.val * ·) h0
    rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul,
      mul_zero] at h1
    exact h1)
  map_add' x y := by
    funext p
    apply (inhomogeneousCochains (Rep.trivial k H k)).moduleCat_iCycles_injective (d - p.val)
    change (iCocycles (Rep.trivial k H k) (d - p.val)).hom (cocyclesMk _ _) =
      (iCocycles (Rep.trivial k H k) (d - p.val)).hom (cocyclesMk _ _ + cocyclesMk _ _)
    rw [map_add (iCocycles (Rep.trivial k H k) (d - p.val)).hom]
    change iCocycles _ _ (cocyclesMk _ _) =
      iCocycles _ _ (cocyclesMk _ _) + iCocycles _ _ (cocyclesMk _ _)
    rw [iCocycles_mk, iCocycles_mk, iCocycles_mk, map_add, map_add]; rfl
  map_smul' c x := by
    funext p
    apply (inhomogeneousCochains (Rep.trivial k H k)).moduleCat_iCycles_injective (d - p.val)
    simp only [RingHom.id_apply, Pi.smul_apply]
    change (iCocycles (Rep.trivial k H k) (d - p.val)).hom (cocyclesMk _ _) =
      (iCocycles (Rep.trivial k H k) (d - p.val)).hom (c • cocyclesMk _ _)
    rw [map_smul (iCocycles (Rep.trivial k H k) (d - p.val)).hom]
    change iCocycles _ _ (cocyclesMk _ _) = c • iCocycles _ _ (cocyclesMk _ _)
    rw [iCocycles_mk, iCocycles_mk, map_smul, map_smul]; rfl

private theorem prodFwdZ_iCocycles (hcard : (Nat.card C : k) = 0) (d : ℕ)
    (z : ((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).cycles d)
    (p : Fin (d + 1)) :
    iCocycles (Rep.trivial k H k) (d - p.val) (prodFwdZ k g H hcard d z p) =
      prodCochainEquiv k g H d
        (((cyclicProdComplex k g H).linearYonedaObj k
          (Rep.trivial k (C × H) k)).iCycles d z) p := by
  dsimp only [prodFwdZ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [iCocycles_mk]

/-- Exact splitting of the cohomology of `Hom(P_•(C) ⊗ B_•(H), k)` into `∏_p H^{d-p}(H, k)`
when `(Nat.card C : k) = 0` (`\label{lem:sct-ctk-splitting}`). -/
private def prodComplexHomologyEquiv (hcard : (Nat.card C : k) = 0) (d : ℕ) :
    ((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).homology d ≃ₗ[k]
      ∀ p : Fin (d + 1), groupCohomology (Rep.trivial k H k) (d - p.val) := by
  let P := (cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)
  let B := inhomogeneousCochains (Rep.trivial k H k)
  let fwdZ := prodFwdZ k g H hcard d
  let toH : P.cycles d →ₗ[k]
      ∀ p : Fin (d + 1), groupCohomology (Rep.trivial k H k) (d - p.val) :=
    { toFun z p := π (Rep.trivial k H k) (d - p.val) (fwdZ z p)
      map_add' _ _ := by funext p; simp [map_add]
      map_smul' _ _ := by funext p; simp [map_smul] }
  have hker : LinearMap.ker (P.homologyπ d).hom = LinearMap.ker toH := by
    ext z; simp only [LinearMap.mem_ker]
    cases d with
    | zero =>
      have hp : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
      rw [P.moduleCat_homologyπ_eq_zero_iff hp]
      constructor
      · rintro ⟨u, hu⟩
        have h0 : P.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := P.shape _ _ (by simp)
        have hz0 : P.iCycles 0 z = 0 := by
          have hi := congrArg (P.iCycles 0) hu.symm
          rwa [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, h0] at hi
        funext p; fin_cases p
        have hfz : fwdZ z 0 = 0 := by
          apply B.moduleCat_iCycles_injective 0
          have hfi := prodFwdZ_iCocycles k g H hcard 0 z 0
          change iCocycles (Rep.trivial k H k) 0 (fwdZ z 0) = _ at hfi
          change iCocycles (Rep.trivial k H k) 0 (fwdZ z 0) =
            iCocycles (Rep.trivial k H k) 0 0
          rw [hfi, hz0, map_zero, map_zero]; rfl
        change π _ 0 (fwdZ z 0) = 0; rw [hfz, map_zero]
      · intro h
        have h0 : π (Rep.trivial k H k) 0 (fwdZ z 0) = 0 := congrFun h 0
        obtain ⟨u, hu⟩ := (B.moduleCat_homologyπ_eq_zero_iff hp (fwdZ z 0)).mp h0
        have hd0 : B.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := B.shape _ _ (by simp)
        have hf0 : prodCochainEquiv k g H 0 (P.iCycles 0 z) 0 = 0 := by
          have hi := congrArg (iCocycles (Rep.trivial k H k) 0) hu.symm
          rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, hd0] at hi
          have hfi := prodFwdZ_iCocycles k g H hcard 0 z 0
          change iCocycles (Rep.trivial k H k) 0 (fwdZ z 0) = _ at hfi
          exact hfi.symm.trans hi
        refine ⟨0, P.moduleCat_iCycles_injective 0 ?_⟩
        rw [map_zero, map_zero]
        apply (prodCochainEquiv k g H 0).injective
        rw [map_zero]; funext p; fin_cases p; exact hf0.symm
    | succ m =>
      have hm : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
      rw [P.moduleCat_homologyπ_eq_zero_iff hm]
      constructor
      · rintro ⟨u, hu⟩
        have hi := congrArg (P.iCycles (m + 1)) hu
        rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at hi
        funext p
        change π (Rep.trivial k H k) (m + 1 - p.val) (fwdZ z p) = 0
        refine Fin.lastCases (motive := fun p : Fin (m + 2) ↦
            π (Rep.trivial k H k) (m + 1 - p.val) (fwdZ z p) = 0)
          (by
            have hf0 : iCocycles (Rep.trivial k H k) (m + 1 - (Fin.last (m + 1)).val)
                (fwdZ z (Fin.last (m + 1))) = 0 := by
              change iCocycles _ _ (prodFwdZ k g H hcard (m + 1) z (Fin.last (m + 1))) = 0
              rw [prodFwdZ_iCocycles, ← hi]
              exact (prodCochainEquiv_d k g H hcard m u).1
            have hfz : fwdZ z (Fin.last (m + 1)) = 0 :=
              B.moduleCat_iCycles_injective _ (hf0.trans (map_zero _).symm)
            rw [hfz, map_zero])
          (fun r ↦ by
            have hsub : m + 1 - r.castSucc.val = (m - r.val) + 1 :=
              Nat.succ_sub (Nat.le_of_lt_succ r.2)
            have hprev : (ComplexShape.up ℕ).prev (m + 1 - r.castSucc.val) = m - r.val := by
              rw [hsub]; exact CochainComplex.prev_nat_succ (m - r.val)
            rw [B.moduleCat_homologyπ_eq_zero_iff hprev]
            refine ⟨(-1 : k) ^ r.val • prodCochainEquiv k g H m u r,
              B.moduleCat_iCycles_injective _ ?_⟩
            rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
            change _ = iCocycles _ _ (prodFwdZ k g H hcard (m + 1) z r.castSucc)
            rw [prodFwdZ_iCocycles, ← hi]
            have hstep := (prodCochainEquiv_d k g H hcard m u).2 r
            funext x; rw [hstep x]
            have hdcast : ∀ (n' : ℕ) (hn' : (m - r.val) + 1 = n')
                (f₀ : (Fin (m - r.val) → H) → k) (y : Fin n' → H),
                B.d (m - r.val) n' f₀ y =
                  inhomogeneousCochains.d (Rep.trivial k H k) (m - r.val) f₀
                    (y ∘ Fin.cast hn') := by
              rintro _ rfl f₀ y; rw [inhomogeneousCochains.d_def]; rfl
            rw [map_smul, Pi.smul_apply]
            have hstep' := hdcast (m + 1 - r.castSucc.val) hsub.symm
              (prodCochainEquiv k g H m u r) x
            exact congrArg ((-1 : k) ^ r.val • ·) hstep') p
      · intro h
        have hlast :
            prodCochainEquiv k g H (m + 1) (P.iCycles (m + 1) z) (Fin.last (m + 1)) = 0 := by
          have hp0 := congrFun h (Fin.last (m + 1))
          have hsub0 : m + 1 - (Fin.last (m + 1)).val = 0 := by simp
          have h0 : ∀ (n' : ℕ) (hn' : n' = 0) (c : cocycles (Rep.trivial k H k) n'),
              π (Rep.trivial k H k) n' c = 0 → iCocycles (Rep.trivial k H k) n' c = 0 := by
            rintro _ rfl c hc
            have hp : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
            obtain ⟨w, hw⟩ := (B.moduleCat_homologyπ_eq_zero_iff hp c).mp hc
            have hd0 : B.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := B.shape _ _ (by simp)
            have hi := congrArg (iCocycles (Rep.trivial k H k) 0) hw.symm
            rwa [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, hd0] at hi
          have hi := h0 _ hsub0 (prodFwdZ k g H hcard (m + 1) z (Fin.last (m + 1))) hp0
          rwa [prodFwdZ_iCocycles] at hi
        have hpre : ∀ r : Fin (m + 1), ∃ u : (Fin (m - r.val) → H) → k,
            ∀ x : Fin (m + 1 - r.val) → H,
              (-1 : k) ^ r.val • inhomogeneousCochains.d (Rep.trivial k H k) (m - r.val) u
                (x ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) =
              prodCochainEquiv k g H (m + 1) (P.iCycles (m + 1) z) r.castSucc x := fun r ↦ by
          have hsub : m + 1 - r.castSucc.val = (m - r.val) + 1 :=
            Nat.succ_sub (Nat.le_of_lt_succ r.2)
          have hprev : (ComplexShape.up ℕ).prev (m + 1 - r.castSucc.val) = m - r.val := by
            rw [hsub]; exact CochainComplex.prev_nat_succ (m - r.val)
          obtain ⟨w, hw⟩ := (B.moduleCat_homologyπ_eq_zero_iff hprev
            (fwdZ z r.castSucc)).mp (congrFun h r.castSucc)
          refine ⟨(-1 : k) ^ r.val • w, fun x ↦ ?_⟩
          have hi := congrArg (iCocycles (Rep.trivial k H k) (m + 1 - r.castSucc.val)) hw
          rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at hi
          change B.d _ _ w = iCocycles _ _ (prodFwdZ k g H hcard (m + 1) z r.castSucc) at hi
          rw [prodFwdZ_iCocycles] at hi
          have hdcast : ∀ (n' : ℕ) (hn' : (m - r.val) + 1 = n')
              (f₀ : (Fin (m - r.val) → H) → k) (y : Fin n' → H),
              B.d (m - r.val) n' f₀ y =
                inhomogeneousCochains.d (Rep.trivial k H k) (m - r.val) f₀
                  (y ∘ Fin.cast hn') := by
            rintro _ rfl f₀ y; rw [inhomogeneousCochains.d_def]; rfl
          rw [map_smul, Pi.smul_apply, smul_smul, ← pow_add, ← two_mul,
            Even.neg_one_pow (even_two_mul _), one_smul]
          exact (hdcast (m + 1 - r.castSucc.val) hsub.symm w x).symm.trans (congrFun hi x)
        let u : P.X m := (prodCochainEquiv k g H m).symm fun r ↦ (hpre r).choose
        refine ⟨u, P.moduleCat_iCycles_injective (m + 1) ?_⟩
        rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
        apply (prodCochainEquiv k g H (m + 1)).injective
        funext p
        refine Fin.lastCases (motive := fun p : Fin (m + 2) ↦
            prodCochainEquiv k g H (m + 1) (P.d m (m + 1) u) p =
              prodCochainEquiv k g H (m + 1) (P.iCycles (m + 1) z) p)
          ((prodCochainEquiv_d k g H hcard m u).1.trans hlast.symm)
          (fun r ↦ by
            funext x; rw [(prodCochainEquiv_d k g H hcard m u).2 r x]
            have hu : prodCochainEquiv k g H m u r = (hpre r).choose := by
              dsimp [u]; rw [LinearEquiv.apply_symm_apply]
            rw [hu]; exact (hpre r).choose_spec x) p
  have hsurj : Function.Surjective toH := by
    intro β
    have hlift : ∀ p : Fin (d + 1),
        ∃ c : cocycles (Rep.trivial k H k) (d - p.val),
          π (Rep.trivial k H k) (d - p.val) c = β p :=
      fun p ↦ B.moduleCat_homologyπ_surjective (d - p.val) (β p)
    let f : P.X d :=
      (prodCochainEquiv k g H d).symm fun p ↦ iCocycles _ (d - p.val) (hlift p).choose
    have hf : P.d d (d + 1) f = 0 := by
      apply (prodCochainEquiv k g H (d + 1)).injective
      rw [map_zero]; funext p
      refine Fin.lastCases (motive := fun p : Fin (d + 2) ↦
          prodCochainEquiv k g H (d + 1) (P.d d (d + 1) f) p = 0)
        (prodCochainEquiv_d k g H hcard d f).1
        (fun r ↦ by
          funext x; rw [(prodCochainEquiv_d k g H hcard d f).2 r x]
          have hfr : prodCochainEquiv k g H d f r = iCocycles _ (d - r.val) (hlift r).choose := by
            dsimp [f]; rw [LinearEquiv.apply_symm_apply]
          have hd0 : inhomogeneousCochains.d (Rep.trivial k H k) (d - r.val)
              (iCocycles _ (d - r.val) (hlift r).choose) = 0 := by
            rw [← inhomogeneousCochains.d_def]
            exact B.moduleCat_d_iCycles_apply (d - r.val) (d - r.val + 1) (hlift r).choose
          rw [hfr, hd0]; change (-1 : k) ^ r.val • (0 : k) = 0; simp) p
    let z : P.cycles d := P.cyclesMk f (d + 1) (by simp) hf
    refine ⟨z, funext fun p ↦ ?_⟩
    change π (Rep.trivial k H k) (d - p.val) (fwdZ z p) = β p
    have hfz : fwdZ z p = (hlift p).choose := by
      apply B.moduleCat_iCycles_injective (d - p.val)
      change iCocycles _ _ (prodFwdZ k g H hcard d z p) = _
      rw [prodFwdZ_iCocycles]
      have hiz : P.iCycles d z = f := P.i_cyclesMk f (d + 1) (by simp) hf
      rw [hiz]; dsimp [f]; rw [LinearEquiv.apply_symm_apply]
    rw [hfz]; exact (hlift p).choose_spec
  let qEquiv1 := (P.homologyπ d).hom.quotKerEquivOfSurjective (P.moduleCat_homologyπ_surjective d)
  let qEquiv2 := toH.quotKerEquivOfSurjective hsurj
  exact (qEquiv1.symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans qEquiv2

private theorem prodComplexHomologyEquiv_homologyπ (hcard : (Nat.card C : k) = 0) (d : ℕ)
    (z : ((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).cycles d)
    (p : Fin (d + 1)) :
    ∃ hcoc : inhomogeneousCochains.d (Rep.trivial k H k) (d - p.val)
        (prodCochainEquiv k g H d
          (((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).iCycles d z) p)
        = 0,
      prodComplexHomologyEquiv k g H hcard d
        (((cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)).homologyπ d z) p =
        π (Rep.trivial k H k) (d - p.val) (cocyclesMk _ hcoc) := by
  let P := (cyclicProdComplex k g H).linearYonedaObj k (Rep.trivial k (C × H) k)
  refine ⟨?_, ?_⟩
  · have hz : P.d d (d + 1) (P.iCycles d z) = 0 := P.moduleCat_d_iCycles_apply d (d + 1) z
    have hstep := (prodCochainEquiv_d k g H hcard d (P.iCycles d z)).2 p
    funext h
    have hc := hstep (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ p.2)))
    rw [hz, map_zero, Pi.zero_apply, smul_eq_mul] at hc
    have hcomp : (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ p.2))) ∘
        Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ p.2)).symm = h := funext fun _ ↦ rfl
    rw [hcomp] at hc
    have h1 := congrArg ((-1 : k) ^ p.val * ·) hc.symm
    rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul,
      Pi.zero_apply, mul_zero] at h1
    exact h1
  · unfold prodComplexHomologyEquiv
    dsimp only [LinearEquiv.trans_apply]
    have h1 : (((P.homologyπ d).hom.quotKerEquivOfSurjective
        (P.moduleCat_homologyπ_surjective d)).symm ((P.homologyπ d) z)) =
        Submodule.Quotient.mk z := by
      apply ((P.homologyπ d).hom.quotKerEquivOfSurjective
        (P.moduleCat_homologyπ_surjective d)).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [h1]; rfl

private theorem cochainCupWith_trivial_lid' {R G : Type u} [CommRing R] [Group G]
    {p q r : ℕ} (hpq : p + q = r) (f : (Fin p → G) → R) (g : (Fin q → G) → R)
    (x : Fin r → G) :
    cochainCupWith (M := Rep.trivial R G R) (N := Rep.trivial R G R) (P := Rep.trivial R G R)
      (λ_ (Rep.trivial R G R)).hom p q r hpq f g x =
      f (fun i ↦ x ⟨i.val, by omega⟩) * g (fun j ↦ x ⟨p + j.val, by omega⟩) := by
  have hp : ∀ (n : ℕ) (a : R),
      prefixProd n (⇑(Representation.trivial R G R) ∘ x) a = a := by
    intro n a; induction n with
    | zero => rw [prefixProd_zero]; rfl
    | succ n ih => rw [prefixProd_def]; dsimp only; split_ifs <;> simp [mul_apply_eq_comp, ih]
  simp [cochainCupWith_apply, cochainCup_apply, Rep.hom_hom_leftUnitor, smul_eq_mul, hp]

/-- Canonical identification `Rep.res φ (Rep.trivial k G k) ⟶ Rep.trivial k G' k`
(`\label{thm:sct-ctk-kunneth}`). -/
@[expose] def resTrivialSelf {G' G : Type u} [Group G'] [Group G] (φ : G' →* G) :
    Rep.res φ (Rep.trivial k G k) ⟶ Rep.trivial k G' k :=
  Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl }

/-- **Algebraic Künneth isomorphism** for `C × H` when `(Nat.card C : k) = 0`:
`(∀ p : Fin (d + 1), H^{d - p}(H, k)) ≃ₗ[k] H^d(C × H, k)`
(`\label{thm:sct-ctk-kunneth}`). -/
def cyclicProdKunnethEquiv (hcard : (Nat.card C : k) = 0) (d : ℕ) :
    (∀ p : Fin (d + 1), groupCohomology (Rep.trivial k H k) (d - p.val)) ≃ₗ[k]
      groupCohomology (Rep.trivial k (C × H) k) d :=
  (prodComplexHomologyEquiv k g H hcard d).symm.trans
    ((groupCohomologyIso (Rep.trivial k (C × H) k) d (cyclicProdResolution k g hg H)).symm
      |>.toLinearEquiv)

/-- Explicit cup-product formula for `cyclicProdKunnethEquiv`:
`cyclicProdKunnethEquiv β = ∑ p, pr₁*(cyclicGen p) ⌣ pr₂*(β p)`
(`\label{thm:sct-ctk-kunneth}`). -/
@[simp] theorem cyclicProdKunnethEquiv_apply (hcard : (Nat.card C : k) = 0) (d : ℕ)
    (β : ∀ p : Fin (d + 1), groupCohomology (Rep.trivial k H k) (d - p.val)) :
    cyclicProdKunnethEquiv k g hg H hcard d β =
      ∑ p : Fin (d + 1),
        trivialCup k (C × H) p.val (d - p.val) d (by omega)
          (groupCohomology.map (MonoidHom.fst C H) (resTrivialSelf k (MonoidHom.fst C H))
            p.val (cyclicGen k g hg hcard p.val))
          (groupCohomology.map (MonoidHom.snd C H) (resTrivialSelf k (MonoidHom.snd C H))
            (d - p.val) (β p)) := by
  let A := Rep.trivial k (C × H) k
  let P := (cyclicProdComplex k g H).linearYonedaObj k A
  let B := inhomogeneousCochains (Rep.trivial k H k)
  let Bprod := inhomogeneousCochains A
  have hlift : ∀ p : Fin (d + 1),
      ∃ c : cocycles (Rep.trivial k H k) (d - p.val),
        π (Rep.trivial k H k) (d - p.val) c = β p :=
    fun p ↦ B.moduleCat_homologyπ_surjective (d - p.val) (β p)
  have hcyc : ∀ p : Fin (d + 1),
      ∃ c : cocycles (Rep.trivial k C k) p.val,
        cyclicGen k g hg hcard p.val = π (Rep.trivial k C k) p.val c ∧
        ∀ u : Fin p.val → C,
          iCocycles (Rep.trivial k C k) p.val c u =
            (leftRegularHom (Rep.trivial k C k) (1 : k)).hom (barPerVal k g hg p.val u) :=
    fun p ↦ cyclicGen_eq_π_barToPeriodicAll k g hg hcard p.val
  let f : P.X d :=
    (prodCochainEquiv k g H d).symm fun p ↦ iCocycles _ (d - p.val) (hlift p).choose
  have hf : P.d d (d + 1) f = 0 := by
    apply (prodCochainEquiv k g H (d + 1)).injective; rw [map_zero]; funext p
    refine Fin.lastCases (motive := fun p : Fin (d + 2) ↦
        prodCochainEquiv k g H (d + 1) (P.d d (d + 1) f) p = 0)
      (prodCochainEquiv_d k g H hcard d f).1
      (fun r ↦ by
        funext x; rw [(prodCochainEquiv_d k g H hcard d f).2 r x]
        have hfr : prodCochainEquiv k g H d f r = iCocycles _ (d - r.val) (hlift r).choose := by
          dsimp [f]; rw [LinearEquiv.apply_symm_apply]
        have hd0 : inhomogeneousCochains.d (Rep.trivial k H k) (d - r.val)
            (iCocycles _ (d - r.val) (hlift r).choose) = 0 := by
          rw [← inhomogeneousCochains.d_def]
          exact B.moduleCat_d_iCycles_apply (d - r.val) (d - r.val + 1) (hlift r).choose
        rw [hfr, hd0]; change (-1 : k) ^ r.val • (0 : k) = 0; simp) p
  let z : P.cycles d := P.cyclesMk f (d + 1) (by simp) hf
  have hpre : (prodComplexHomologyEquiv k g H hcard d).symm β = P.homologyπ d z := by
    apply (prodComplexHomologyEquiv k g H hcard d).injective
    rw [LinearEquiv.apply_symm_apply]; funext p
    obtain ⟨hcoc, hpeq⟩ := prodComplexHomologyEquiv_homologyπ k g H hcard d z p
    rw [hpeq]
    have heq : cocyclesMk (prodCochainEquiv k g H d (P.iCycles d z) p) hcoc = (hlift p).choose := by
      apply B.moduleCat_iCycles_injective (d - p.val); rw [iCocycles_mk]
      have hiz : P.iCycles d z = f := P.i_cyclesMk f (d + 1) (by simp) hf
      rw [hiz]; dsimp [f]; rw [LinearEquiv.apply_symm_apply]
    rw [heq]; exact (hlift p).choose_spec.symm
  change (groupCohomologyIso A d (cyclicProdResolution k g hg H)).inv
      ((prodComplexHomologyEquiv k g H hcard d).symm β) = _
  rw [hpre, TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap A (cyclicProdResolution k g hg H)
    (barToCyclicProd k g hg H) (barToCyclicProd_f_zero_comp_π k g hg H) d]
  have hnat : HomologicalComplex.homologyMap
        ((HomologicalComplex.unopFunctor _ _).map
          ((((linearYoneda k (Rep k (C × H))).obj A).rightOp.mapHomologicalComplex _).map
            (barToCyclicProd k g hg H)).op ≫ (inhomogeneousCochainsIso A).inv) d
        (P.homologyπ d z) =
      π A d (HomologicalComplex.cyclesMap
        ((HomologicalComplex.unopFunctor _ _).map
          ((((linearYoneda k (Rep k (C × H))).obj A).rightOp.mapHomologicalComplex _).map
            (barToCyclicProd k g hg H)).op ≫ (inhomogeneousCochainsIso A).inv) d z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      ((HomologicalComplex.unopFunctor _ _).map
        ((((linearYoneda k (Rep k (C × H))).obj A).rightOp.mapHomologicalComplex _).map
          (barToCyclicProd k g hg H)).op ≫ (inhomogeneousCochainsIso A).inv) d) z
  refine hnat.trans ?_
  have hcup_term (p : Fin (d + 1)) :
      ∃ c : cocycles A d,
        trivialCup k (C × H) p.val (d - p.val) d (by omega)
          (groupCohomology.map (MonoidHom.fst C H) (resTrivialSelf k (MonoidHom.fst C H))
            p.val (cyclicGen k g hg hcard p.val))
          (groupCohomology.map (MonoidHom.snd C H) (resTrivialSelf k (MonoidHom.snd C H))
            (d - p.val) (β p)) = π A d c ∧
        ∀ v : Fin d → C × H,
          iCocycles A d c v =
            iCocycles (Rep.trivial k C k) p.val (hcyc p).choose
              (fun i ↦ (v ⟨i.val, by omega⟩).1) *
            iCocycles (Rep.trivial k H k) (d - p.val) (hlift p).choose
              (fun j ↦ (v ⟨p.val + j.val, by omega⟩).2) := by
    have heq1 : groupCohomology.map (MonoidHom.fst C H) (resTrivialSelf k (MonoidHom.fst C H))
          p.val (cyclicGen k g hg hcard p.val) =
        π A p.val (HomologicalComplex.cyclesMap (cochainsMap (MonoidHom.fst C H)
          (resTrivialSelf k (MonoidHom.fst C H))) p.val (hcyc p).choose) :=
      (congrArg (groupCohomology.map (MonoidHom.fst C H) (resTrivialSelf k (MonoidHom.fst C H))
          p.val) (hcyc p).choose_spec.1).trans
        (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
          (cochainsMap (MonoidHom.fst C H) (resTrivialSelf k (MonoidHom.fst C H))) p.val)
          (hcyc p).choose)
    have heq2 : groupCohomology.map (MonoidHom.snd C H) (resTrivialSelf k (MonoidHom.snd C H))
          (d - p.val) (β p) =
        π A (d - p.val) (HomologicalComplex.cyclesMap (cochainsMap (MonoidHom.snd C H)
          (resTrivialSelf k (MonoidHom.snd C H))) (d - p.val) (hlift p).choose) :=
      (congrArg (groupCohomology.map (MonoidHom.snd C H) (resTrivialSelf k (MonoidHom.snd C H))
          (d - p.val)) (hlift p).choose_spec.symm).trans
        (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
          (cochainsMap (MonoidHom.snd C H) (resTrivialSelf k (MonoidHom.snd C H))) (d - p.val))
          (hlift p).choose)
    rw [heq1, heq2, trivialCup_def, cupWith_π_π]
    refine ⟨_, rfl, fun v ↦ ?_⟩
    rw [iCocycles_mk]
    dsimp only [A]
    rw [cochainCupWith_trivial_lid',
      (inhomogeneousCochains (Rep.trivial k C k)).moduleCat_iCycles_cyclesMap_apply p.val,
      B.moduleCat_iCycles_cyclesMap_apply (d - p.val)]
    rfl
  choose c hc_eq hc_val using hcup_term
  rw [Finset.sum_congr rfl fun p _ ↦ hc_eq p, ← map_sum]
  congr 1
  apply Bprod.moduleCat_iCycles_injective d
  have hL_cyc := P.moduleCat_iCycles_cyclesMap_apply d
    ((HomologicalComplex.unopFunctor _ _).map
      ((((linearYoneda k (Rep k (C × H))).obj A).rightOp.mapHomologicalComplex _).map
        (barToCyclicProd k g hg H)).op ≫ (inhomogeneousCochainsIso A).inv) z
  have hiz : P.iCycles d z = f := P.i_cyclesMk f (d + 1) (by simp) hf
  rw [hiz] at hL_cyc
  refine hL_cyc.trans (?_ : _ = (Bprod.iCycles d) (∑ p, c p))
  rw [map_sum]
  funext v
  let f' : Rep.free k (C × H) (ProdIdx H d) ⟶ A := f
  change f'.hom ((barToCyclicProdF k g hg H d).hom (Finsupp.single v (MonoidAlgebra.single 1 1))) =
    (∑ p : Fin (d + 1), iCocycles A d (c p)) v
  rw [Finset.sum_apply, barToCyclicProdF_single, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hc_val p, trivial_hom_single_mul]
  have hsum_ma :
      maAug k (inlMA k C H (barPerVal k g hg p.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) *
        MonoidAlgebra.single ((1 : C), prefixProd p.val (fun i ↦ (v i).2)) 1) =
      (leftRegularHom (Rep.trivial k C k) (1 : k)).hom
        (barPerVal k g hg p.val (fun i ↦ (v ⟨i.val, by omega⟩).1)) := by
    generalize barPerVal k g hg p.val (fun i ↦ (v ⟨i.val, by omega⟩).1) = a
    induction a using MonoidAlgebra.induction_on with
    | of c =>
      rw [MonoidAlgebra.of_apply, inlMA_single, MonoidAlgebra.single_mul_single, Prod.mk_mul_mk,
        one_mul, one_mul, maAug_single, leftRegularHom_hom_single]; simp
    | add _ _ h₁ h₂ => rw [map_add, add_mul, map_add, map_add, h₁, h₂]
    | smul _ _ ha => rw [map_smul, smul_mul_assoc, map_smul, map_smul, ha]
  rw [hsum_ma]
  have hfeval : f'.hom (Finsupp.single ⟨p, fun j ↦ (v ⟨p.val + j.val, by omega⟩).2⟩
        (MonoidAlgebra.single 1 1)) =
      iCocycles (Rep.trivial k H k) (d - p.val) (hlift p).choose
        (fun j ↦ (v ⟨p.val + j.val, by omega⟩).2) := by
    change prodCochainEquiv k g H d f p (fun j ↦ (v ⟨p.val + j.val, by omega⟩).2) = _
    dsimp [f]; rw [LinearEquiv.apply_symm_apply]
  rw [hfeval, ← (hcyc p).choose_spec.2]

/-- Cup-product Künneth linear map `(∀ p, H^{d-p}(H, k)) →ₗ[k] H^d(C × H, k)`
(`\label{thm:sct-ctk-kunneth}`). -/
@[expose] def cyclicProdKunnethMap (hcard : (Nat.card C : k) = 0) (d : ℕ) :
    (∀ p : Fin (d + 1), groupCohomology (Rep.trivial k H k) (d - p.val)) →ₗ[k]
      groupCohomology (Rep.trivial k (C × H) k) d where
  toFun β := ∑ p : Fin (d + 1),
    trivialCup k (C × H) p.val (d - p.val) d (by omega)
      (groupCohomology.map (MonoidHom.fst C H) (resTrivialSelf k (MonoidHom.fst C H))
        p.val (cyclicGen k g hg hcard p.val))
      (groupCohomology.map (MonoidHom.snd C H) (resTrivialSelf k (MonoidHom.snd C H))
        (d - p.val) (β p))
  map_add' _ _ := by simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- `cyclicProdKunnethMap` is bijective (`\label{thm:sct-ctk-kunneth}`). -/
theorem cyclicProdKunnethMap_bijective (hcard : (Nat.card C : k) = 0) (d : ℕ) :
    Function.Bijective (cyclicProdKunnethMap k g hg H hcard d) := by
  have heq : (cyclicProdKunnethMap k g hg H hcard d : _ → _) =
      cyclicProdKunnethEquiv k g hg H hcard d :=
    funext fun β ↦ (cyclicProdKunnethEquiv_apply k g hg H hcard d β).symm
  rw [heq]; exact (cyclicProdKunnethEquiv k g hg H hcard d).bijective

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
