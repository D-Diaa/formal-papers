/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathOrbitKill

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nakaoka–Quillen Mod-`p` Cohomology Detection for Wreath Products `H ≀ C_p`

Proves the Nakaoka–Quillen detection theorem (`wreath_cohom_detect`): for every finite group `H`,
prime `p`, and degree `d`, the joint restriction map `(res_{H^p}, res_{C_p × H})` on
`H^d(WreathCyc H p; ZMod p)` is injective.

## References

* M. Nakaoka, *Cohomology mod `p` of the `p`-fold symmetric products of spheres*, J. Math. Soc.
  Japan **8** (1956), 197–229.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Ann. of Math. (2) **94** (1971),
  549–572; *On the cohomology and `K`-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdSplit
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathDiagMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResComplex
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTopCoeff
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCohomMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorSplit
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathOrbitKill
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCohomDetect

/-! ### Section 4: Main Theorem `wreath_cohom_detect` and Ground Witnesses -/

section MainDetection

variable (H : Type) [Group H] [Finite H]

/-- **Nakaoka–Quillen Mod-`p` Cohomology Detection for Wreath Products `H ≀ C_p`**:
for every finite group `H`, prime `p`, and degree `d`, if `z ∈ H^d(WreathCyc H p; ZMod p)` maps
to `0` under BOTH restriction to the base `H^p` (`wreathBaseIncl H p`) and restriction to the
diagonal `C_p × H` (`wreathDiagIncl H p`), then `z = 0` (`\label{thm:sct-wcd-detect}`). -/
theorem wreath_cohom_detect {p : ℕ} (hp : p.Prime) [NeZero p] (d : ℕ)
    (z : groupCohomology (Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p)) d)
    (hbase : groupCohomology.map (wreathBaseIncl H p)
      (resTrivialSelf (ZMod p) (wreathBaseIncl H p)) d z = 0)
    (hdiag : groupCohomology.map (wreathDiagIncl H p)
      (resTrivialSelf (ZMod p) (wreathDiagIncl H p)) d z = 0) :
    z = 0 := by
  let _ : Fintype H := Fintype.ofFinite H
  have _ : Fact p.Prime := ⟨hp⟩
  classical
  let A := Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p)
  let AB := Rep.trivial (ZMod p) (Fin p → H) (ZMod p)
  let P := wreathResolution (ZMod p) H p
  let PB := tensorBarResolution (ZMod p) H p
  let C := P.complex.linearYonedaObj (ZMod p) A
  let CB := PB.complex.linearYonedaObj (ZMod p) AB
  -- Lift `z` to a cocycle `zC` of `C`
  obtain ⟨zC, hzC⟩ := C.moduleCat_homologyπ_surjective d ((groupCohomologyIso A d P).hom z)
  have hz_eq : z = (groupCohomologyIso A d P).inv (C.homologyπ d zC) := by
    rw [hzC]
    exact (ConcreteCategory.congr_hom (groupCohomologyIso A d P).hom_inv_id z).symm
  -- Step 1: Project `f₀ = wreathCochainEquiv (iCycles zC)` to `f = wreathBarProj f₀`
  let f₀ := wreathCochainEquiv (ZMod p) H p d (C.iCycles d zC)
  have hf₀_coc : wreathCochainDiff (ZMod p) H d f₀ = 0 := by
    have hdz : C.d d (d + 1) (C.iCycles d zC) = 0 := C.moduleCat_d_iCycles_apply d (d + 1) zC
    have h1 := wreathCochainEquiv_d (ZMod p) H p d (C.iCycles d zC)
    rw [hdz, map_zero] at h1
    exact h1.symm
  let f := wreathBarProj (ZMod p) H d f₀
  have hf_proj : wreathBarProj (ZMod p) H d f = f := by
    funext r; exact tensorBarProj_idemp (ZMod p) H p (d - r.val) (f₀ r)
  have hf_diffH : wreathCochainDiffH (ZMod p) H p d f = 0 := by
    dsimp only [f]
    rw [wreathCochainDiffH_wreathBarProj]
    have hsum : wreathCochainDiffH (ZMod p) H p d f₀ + wreathCochainDiffV (ZMod p) H p d f₀ = 0 :=
      hf₀_coc
    have hp0 := congrArg (wreathBarProj (ZMod p) H (d + 1)) hsum
    rw [map_add, wreathBarProj_wreathCochainDiffV, add_zero, map_zero] at hp0
    exact hp0
  have hf_coc : wreathCochainDiff (ZMod p) H d f = 0 := by
    change wreathCochainDiffH (ZMod p) H p d f + wreathCochainDiffV (ZMod p) H p d f = 0
    rw [hf_diffH, zero_add]
    dsimp only [f]
    exact wreathCochainDiffV_wreathBarProj (ZMod p) H d f₀
  have hCf_d0 : C.d d (d + 1) ((wreathCochainEquiv (ZMod p) H p d).symm f) = 0 := by
    apply (wreathCochainEquiv (ZMod p) H p (d + 1)).injective
    rw [map_zero, wreathCochainEquiv_d, LinearEquiv.apply_symm_apply]
    exact hf_coc
  let zf : C.cycles d := C.cyclesMk ((wreathCochainEquiv (ZMod p) H p d).symm f) (d + 1) (by simp)
    hCf_d0
  -- Helper: two wreath cocycles whose `wreathCochainEquiv` difference is a `wreathCochainDiff`
  -- coboundary (or 0 at `d = 0`) have equal homology classes!
  have hcohom_of_diff : ∀ {n : ℕ} (u v : C.cycles n),
      (match n, u, v with
        | 0, u, v => wreathCochainEquiv (ZMod p) H p 0 (C.iCycles 0 u) =
            wreathCochainEquiv (ZMod p) H p 0 (C.iCycles 0 v)
        | m + 1, u, v => ∃ g, wreathCochainDiff (ZMod p) H m g =
            wreathCochainEquiv (ZMod p) H p (m + 1) (C.iCycles (m + 1) u) -
              wreathCochainEquiv (ZMod p) H p (m + 1) (C.iCycles (m + 1) v)) →
      C.homologyπ n u = C.homologyπ n v := by
    intro n u v hdiff
    apply sub_eq_zero.1
    rw [← map_sub]
    cases n with
    | zero =>
      have huv : u - v = 0 := C.moduleCat_iCycles_injective 0 (by
        rw [map_sub, map_zero, sub_eq_zero]
        exact (wreathCochainEquiv (ZMod p) H p 0).injective hdiff)
      rw [huv, map_zero]
    | succ m =>
      obtain ⟨g, hg⟩ := hdiff
      have hprev : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
      rw [C.moduleCat_homologyπ_eq_zero_iff hprev]
      refine ⟨(wreathCochainEquiv (ZMod p) H p m).symm g, C.moduleCat_iCycles_injective (m + 1) ?_⟩
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
      apply (wreathCochainEquiv (ZMod p) H p (m + 1)).injective
      rw [wreathCochainEquiv_d, LinearEquiv.apply_symm_apply, map_sub]
      exact hg
  -- Show `C.homologyπ d zC = C.homologyπ d zf` using `ker_wreathBarProj_acyclic`
  have hizf_cyc : C.iCycles d zf = (wreathCochainEquiv (ZMod p) H p d).symm f :=
    C.i_cyclesMk _ (d + 1) (by simp) _
  have hzC_eq_zf : C.homologyπ d zC = C.homologyπ d zf := by
    have hizf : wreathCochainEquiv (ZMod p) H p d (C.iCycles d zf) = f := by
      rw [hizf_cyc, LinearEquiv.apply_symm_apply]
    refine hcohom_of_diff zC zf ?_
    cases d with
    | zero =>
      dsimp only; rw [hizf]
      have hδ : f₀ - f = 0 := (ker_wreathBarProj_acyclic (ZMod p) H).1 (f₀ - f)
        (by rw [map_sub, hf₀_coc, hf_coc, sub_self])
        (by rw [map_sub, hf_proj, sub_self])
      exact sub_eq_zero.1 hδ
    | succ m =>
      dsimp only; rw [hizf]
      exact (ker_wreathBarProj_acyclic (ZMod p) H).2 m (f₀ - f)
        (by rw [map_sub, hf₀_coc, hf_coc, sub_self])
        (by rw [map_sub, hf_proj, sub_self])
  -- Step 2: `hbase = 0` forces `f 0 = 0`!
  have hf_zero : f 0 = 0 := by
    let ψB := (wreathBaseIncl H p).linearYonedaObjMap
      (resTrivialSelf (ZMod p) (wreathBaseIncl H p)) (baseToWreath (ZMod p) H p)
    have hnat := ConcreteCategory.congr_hom
      ((wreathBaseIncl H p).groupCohomologyIso_inv_naturality
        (resTrivialSelf (ZMod p) (wreathBaseIncl H p)) PB P (baseToWreath (ZMod p) H p)
        (baseToWreath_f_zero_comp_π (ZMod p) H p) d)
      (C.homologyπ d zf)
    simp only [ConcreteCategory.comp_apply] at hnat
    have hres_zf : (groupCohomologyIso AB d PB).inv
        (HomologicalComplex.homologyMap ψB d (C.homologyπ d zf)) = 0 := by
      dsimp only [AB, ψB]
      rw [hnat]
      dsimp only [A] at hz_eq
      rw [← hzC_eq_zf, ← hz_eq]; exact hbase
    have hhomB : CB.homologyπ d (HomologicalComplex.cyclesMap ψB d zf) = 0 := by
      have h1 : HomologicalComplex.homologyMap ψB d (C.homologyπ d zf) = 0 := by
        have hinj := ConcreteCategory.bijective_of_isIso (groupCohomologyIso AB d PB).inv |>.1
        exact hinj (hres_zf.trans (map_zero _).symm)
      have hnatπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψB d) zf
      simp only [ConcreteCategory.comp_apply] at hnatπ
      exact hnatπ.symm.trans h1
    have hiB : tensorBarCochainEquiv (ZMod p) H p d
        (CB.iCycles d (HomologicalComplex.cyclesMap ψB d zf)) = f 0 := by
      rw [C.moduleCat_iCycles_cyclesMap_apply d, baseToWreath_cochain_apply, hizf_cyc,
        LinearEquiv.apply_symm_apply]
    cases d with
    | zero =>
      have hp0 : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
      obtain ⟨w, hw⟩ := (CB.moduleCat_homologyπ_eq_zero_iff hp0 _).1 hhomB
      have hd0 : CB.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := CB.shape _ _ (by simp)
      have hi := congrArg (CB.iCycles 0) hw
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, hd0] at hi
      have h0 : CB.iCycles 0 (HomologicalComplex.cyclesMap ψB 0 zf) = 0 := by
        simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using hi.symm
      rw [← hiB, h0, map_zero]
    | succ m =>
      have hprev : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
      obtain ⟨w, hw⟩ := (CB.moduleCat_homologyπ_eq_zero_iff hprev _).1 hhomB
      have hi := congrArg (CB.iCycles (m + 1)) hw
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at hi
      have hf0_cob : f 0 = tensorBarCochainDiff (ZMod p) H p m
          (tensorBarCochainEquiv (ZMod p) H p m w) := by
        rw [← hiB, ← hi, tensorBarCochainEquiv_d]
      have hp0 : tensorBarProj (ZMod p) H p (m + 1) (f 0) = f 0 := congrFun hf_proj 0
      rw [← hp0, hf0_cob, tensorBarProj_comp_diff]; rfl
  -- If `d = 0`, we are already done!
  cases d with
  | zero =>
    have hf_all : f = 0 := by
      funext r; obtain rfl : r = 0 := Fin.eq_zero r; exact hf_zero
    have hzf0 : zf = 0 := C.moduleCat_iCycles_injective 0 (by
      rw [hizf_cyc, hf_all, map_zero, map_zero])
    rw [hz_eq, hzC_eq_zf, hzf0, map_zero, map_zero]
  | succ m =>
    -- Step 3: Split `f r = f_const r + f_free r` and kill `f_free` simultaneously!
    let fConst : ∀ r : Fin (m + 2), TensorBarIdx H p (m + 1 - r.val) → ZMod p :=
      fun r ↦ ∑ τ ∈ Finset.univ.filter (fun τ : ValidTuple H p (m + 1 - r.val) ↦
          IsConstTuple H τ),
        basisCoeff H (f r) τ • pureBasisCochain H τ
    let fFree : ∀ r : Fin (m + 2), TensorBarIdx H p (m + 1 - r.val) → ZMod p :=
      fun r ↦ ∑ τ ∈ Finset.univ.filter (fun τ : ValidTuple H p (m + 1 - r.val) ↦
          ¬ IsConstTuple H τ),
        basisCoeff H (f r) τ • pureBasisCochain H τ
    have hf_split : f = fConst + fFree := by
      funext r
      rw [Pi.add_apply]
      have hpr : f r = tensorBarProj (ZMod p) H p (m + 1 - r.val) (f r) :=
        (congrFun hf_proj r).symm
      rw [hpr, tensorBarProj_eq_sum_pureBasis]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    -- `fFree 0 = 0` and `fConst 0 = 0` (since `f 0 = 0`)
    have hfFree_zero : fFree 0 = 0 := by
      dsimp only [fFree]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [hf_zero, basisCoeff_zero, zero_smul]
    have hfConst_zero : fConst 0 = 0 := by
      dsimp only [fConst]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [hf_zero, basisCoeff_zero, zero_smul]
    -- `C_p`-action preserves constant vs non-constant spans, so `d_H fFree = 0`!
    have hcoeff_free : ∀ (r : Fin (m + 2)) (τ : ValidTuple H p (m + 1 - r.val)),
        basisCoeff H (fFree r) τ =
          if ¬ IsConstTuple H τ then basisCoeff H (f r) τ else 0 := by
      intro r τ
      dsimp only [fFree]
      have hlin : ∀ (s : Finset (ValidTuple H p (m + 1 - r.val)))
          (F : ValidTuple H p (m + 1 - r.val) → TensorBarIdx H p (m + 1 - r.val) → ZMod p),
          basisCoeff H (∑ σ ∈ s, F σ) τ = ∑ σ ∈ s, basisCoeff H (F σ) τ := by
        intro s F
        induction s using Finset.induction_on with
        | empty => simp [basisCoeff_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, basisCoeff_add, ih]
      rw [hlin]
      by_cases hnc : ¬ IsConstTuple H τ
      · rw [ite_eq_left hnc, Finset.sum_eq_single τ]
        · rw [basisCoeff_smul, basisCoeff_pureBasisCochain, ite_eq_left rfl, mul_one]
        · intro σ _ hστ
          rw [basisCoeff_smul, basisCoeff_pureBasisCochain, ite_eq_right (Ne.symm hστ), mul_zero]
        · intro hm; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ τ, hnc⟩) hm
      · rw [ite_eq_right hnc]
        refine Finset.sum_eq_zero fun σ hσ ↦ ?_
        have hne : τ ≠ σ := fun h ↦ (Finset.mem_filter.1 hσ).2 (h ▸ not_not.1 hnc)
        rw [basisCoeff_smul, basisCoeff_pureBasisCochain, ite_eq_right hne, mul_zero]
    have hfree_supp : ∀ r : Fin (m + 2),
        fFree r = ∑ τ ∈ Finset.univ.filter (fun τ : ValidTuple H p (m + 1 - r.val) ↦
            ¬ IsConstTuple H τ),
          basisCoeff H (fFree r) τ • pureBasisCochain H τ := fun r ↦ by
      dsimp only [fFree]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [hcoeff_free r τ, ite_eq_left (Finset.mem_filter.1 hτ).2]
    -- `cycActCochain c` preserves `fConst r` (fixes every constant tuple!)
    have hconst_fixed : ∀ (r : Fin (m + 2)) (c : Cyc p),
        cycActCochain (ZMod p) H (m + 1 - r.val) c (fConst r) = fConst r := by
      intro r c
      dsimp only [fConst]
      rw [map_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [map_smul, cycActCochain_pureBasisCochain]
      have hct : IsConstTuple H τ := (Finset.mem_filter.1 hτ).2
      have hdeg_const : (fun i : Fin p ↦ (τ.1 i).1.val) = fun _ ↦ (τ.1 ⟨0, hp.pos⟩).1.val :=
        funext fun i ↦ congrArg (fun x : DegBasisIdx H p _ ↦ x.1.val) (hct i ⟨0, hp.pos⟩)
      have hsign : (cycActSign c (fun i ↦ (τ.1 i).1.val) : ZMod p) = 1 := by
        rw [hdeg_const]; exact cycActSign_const_zmod hp c _
      rw [hsign, cycActTuple_of_isConstTuple H hct c, one_smul]
    -- Hence `d_H fConst = 0` and `d_H fFree = 0`!
    have hfConst_diffH : wreathCochainDiffH (ZMod p) H p (m + 1) fConst = 0 := by
      funext s
      refine Fin.cases rfl (fun r ↦ ?_) s
      rw [wreathCochainDiffH_eq_cycAct]
      split_ifs
      · rw [hconst_fixed r (cycGen p), sub_self]; rfl
      · simp_rw [hconst_fixed r]
        rw [Finset.sum_const, Finset.card_univ]
        have hcard : (Fintype.card (Cyc p) : ZMod p) = 0 := by
          rw [card_cyc, ZMod.natCast_self]
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), hcard, zero_smul]; rfl
    have hfFree_diffH : wreathCochainDiffH (ZMod p) H p (m + 1) fFree = 0 := by
      have hsum : wreathCochainDiffH (ZMod p) H p (m + 1) fConst +
          wreathCochainDiffH (ZMod p) H p (m + 1) fFree = 0 := by
        rw [← map_add, ← hf_split]; exact hf_diffH
      rw [hfConst_diffH, zero_add] at hsum; exact hsum
    -- For each `r : Fin (m + 1)`, solve `d_H (gFree r) = fFree r.succ` via `exists_free_preimage`!
    have hex_g : ∀ r : Fin (m + 1), ∃ g : TensorBarIdx H p (m - r.val) → ZMod p,
        tensorBarProj (ZMod p) H p (m - r.val) g = g ∧
        (if Odd (r.val + 1) then
            cycActCochain (ZMod p) H (m - r.val) (cycGen p) g - g
          else
            ∑ c : Cyc p, cycActCochain (ZMod p) H (m - r.val) c g) =
          reindexBar (ZMod p) H (Nat.succ_sub_succ_eq_sub m r.val) (fFree r.succ) := by
      intro r
      have hdH := congrFun hfFree_diffH r.succ.succ
      rw [wreathCochainDiffH_eq_cycAct] at hdH
      have hdH' :
          (if Odd (r.succ.val + 1) then
              cycActCochain (ZMod p) H (m + 1 - r.succ.val) (cycGen p) (fFree r.succ) -
                fFree r.succ
            else
              ∑ c : Cyc p, cycActCochain (ZMod p) H (m + 1 - r.succ.val) c (fFree r.succ)) =
            0 := by
        have hre := congrArg (reindexBar (ZMod p) H (Nat.succ_sub_succ_eq_sub (m + 1) r.succ.val))
          hdH
        have hinv : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : TensorBarIdx H p n₁ → ZMod p),
            reindexBar (ZMod p) H h.symm (reindexBar (ZMod p) H h u) = u := by
          rintro _ _ rfl _; rfl
        rw [hinv] at hre
        exact hre
      have hfree := exists_free_preimage H (fFree r.succ) (hfree_supp r.succ)
      have hre_inv : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : TensorBarIdx H p n₁ → ZMod p),
          (tensorBarProj (ZMod p) H p n₁ u = u →
            tensorBarProj (ZMod p) H p n₂ (reindexBar (ZMod p) H h u) =
              reindexBar (ZMod p) H h u) ∧
          (∀ c, cycActCochain (ZMod p) H n₂ c (reindexBar (ZMod p) H h u) =
            reindexBar (ZMod p) H h (cycActCochain (ZMod p) H n₁ c u)) := by
        rintro _ _ rfl _; exact ⟨id, fun _ ↦ rfl⟩
      by_cases hodd : Odd (r.val + 1)
      · have hnot : ¬ Odd (r.succ.val + 1) := by
          obtain ⟨t, ht⟩ := hodd
          rintro ⟨u, hu⟩; simp only [Fin.val_succ] at hu; omega
        rw [ite_eq_right hnot] at hdH'
        obtain ⟨g₀, hg₀p, hg₀eq⟩ := hfree.1 hdH'
        refine ⟨reindexBar (ZMod p) H (Nat.succ_sub_succ_eq_sub m r.val) g₀,
          (hre_inv _ _ _ g₀).1 hg₀p, ?_⟩
        rw [ite_eq_left hodd, (hre_inv _ _ _ g₀).2 (cycGen p), ← hg₀eq]; rfl
      · have hodd' : Odd (r.succ.val + 1) := by
          rw [Nat.not_odd_iff_even] at hodd
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t, by simp only [Fin.val_succ]; omega⟩
        rw [ite_eq_left hodd'] at hdH'
        obtain ⟨g₀, hg₀p, hg₀eq⟩ := hfree.2 hdH'
        refine ⟨reindexBar (ZMod p) H (Nat.succ_sub_succ_eq_sub m r.val) g₀,
          (hre_inv _ _ _ g₀).1 hg₀p, ?_⟩
        rw [ite_eq_right hodd]
        simp_rw [(hre_inv _ _ _ g₀).2]
        rw [← hg₀eq]; funext x; simp [reindexBar_apply]
    let gFree : ∀ r : Fin (m + 1), TensorBarIdx H p (m - r.val) → ZMod p :=
      fun r ↦ (hex_g r).choose
    have hgFree_proj : wreathBarProj (ZMod p) H m gFree = gFree :=
      funext fun r ↦ (hex_g r).choose_spec.1
    have hdgFree : wreathCochainDiff (ZMod p) H m gFree = fFree := by
      change wreathCochainDiffH (ZMod p) H p m gFree + wreathCochainDiffV (ZMod p) H p m gFree =
        fFree
      have hv0 : wreathCochainDiffV (ZMod p) H p m gFree = 0 := by
        rw [← hgFree_proj]; exact wreathCochainDiffV_wreathBarProj (ZMod p) H m gFree
      rw [hv0, add_zero]
      funext s
      refine Fin.cases (hfFree_zero.symm) (fun r ↦ ?_) s
      rw [wreathCochainDiffH_eq_cycAct, (hex_g r).choose_spec.2]
      have hinv : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : TensorBarIdx H p n₁ → ZMod p),
          reindexBar (ZMod p) H h.symm (reindexBar (ZMod p) H h u) = u := by
        rintro _ _ rfl _; rfl
      exact hinv _ _ (Nat.succ_sub_succ_eq_sub m r.val) (fFree r.succ)
    -- Therefore `f` is cohomologous to `fConst`!
    have hfConst_proj : wreathBarProj (ZMod p) H (m + 1) fConst = fConst := by
      funext r
      rw [wreathBarProj_apply]; dsimp only [fConst]
      rw [map_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [map_smul, tensorBarProj_eq_sum_pureBasis, Finset.sum_eq_single τ]
      · rw [basisCoeff_pureBasisCochain, ite_eq_left rfl, one_smul]
      · intro σ _ hστ; rw [basisCoeff_pureBasisCochain, ite_eq_right hστ, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hfConst_coc : wreathCochainDiff (ZMod p) H (m + 1) fConst = 0 := by
      change wreathCochainDiffH (ZMod p) H p (m + 1) fConst +
        wreathCochainDiffV (ZMod p) H p (m + 1) fConst = 0
      rw [hfConst_diffH, zero_add, ← hfConst_proj]
      exact wreathCochainDiffV_wreathBarProj (ZMod p) H (m + 1) fConst
    have hCfConst_d0 : C.d (m + 1) (m + 2) ((wreathCochainEquiv (ZMod p) H p (m + 1)).symm fConst) =
        0 := by
      apply (wreathCochainEquiv (ZMod p) H p (m + 2)).injective
      rw [map_zero, wreathCochainEquiv_d, LinearEquiv.apply_symm_apply]
      exact hfConst_coc
    let zConst : C.cycles (m + 1) :=
      C.cyclesMk ((wreathCochainEquiv (ZMod p) H p (m + 1)).symm fConst) (m + 2) (by simp)
        hCfConst_d0
    have hizConst_cyc : C.iCycles (m + 1) zConst =
        (wreathCochainEquiv (ZMod p) H p (m + 1)).symm fConst :=
      C.i_cyclesMk _ (m + 2) (by simp) _
    have hzf_eq_zConst : C.homologyπ (m + 1) zf = C.homologyπ (m + 1) zConst := by
      refine hcohom_of_diff zf zConst ⟨gFree, ?_⟩
      rw [hizf_cyc, hizConst_cyc, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        hf_split, add_sub_cancel_left]
      exact hdgFree
    -- Step 4: Express `z = [zConst]` as a linear combination of `wreathDiagClass` over `q`
    let coeffQ : ∀ (q : ℕ), p * q ≤ m →
        Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)) → ZMod p :=
      fun q hq α ↦
        let r₀ : Fin (m + 2) := ⟨m + 1 - p * q, by omega⟩
        let hsub : m + 1 - r₀.val = p * q := by dsimp [r₀]; omega
        let qFin : Fin (m + 1 - r₀.val + 1) := ⟨q, by
          have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos; omega⟩
        let τ : ValidTuple H p (m + 1 - r₀.val) :=
          ⟨fun _ ↦ ⟨qFin, α⟩, by
            simp only [qFin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            exact hsub.symm⟩
        basisCoeff H (f r₀) τ
    -- Build the exact `C.cycles (m + 1)` linear combination matching `zConst`!
    let harmCoc (q : ℕ) (α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q))) :
        cocycles (Rep.trivial (ZMod p) H (ZMod p)) q :=
      cocyclesMk (harmBasis H (p := p) q α : (Fin q → H) → ZMod p)
        (harmSub_le_cocycleSub (ZMod p) H q (harmBasis H (p := p) q α).2)
    have hfConst_eq_sum :
        fConst =
          ∑ q ∈ (Finset.range (m + 1)).filter (fun q ↦ p * q ≤ m),
            if hq : p * q ≤ m then
              ∑ α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)),
                coeffQ q hq α •
                  (fun r : Fin (m + 2) ↦ fun x : TensorBarIdx H p (m + 1 - r.val) ↦
                    diagTensorFun H p (m + 1 - p * q) q
                      (harmBasis H (p := p) q α : (Fin q → H) → ZMod p)
                      ⟨r.val, by have := r.isLt; omega⟩
                      ⟨x.deg, x.sum_deg.trans (by
                        change m + 1 - r.val = (m + 1 - p * q) + p * q - r.val; omega), x.tuple⟩)
            else 0 := by
      funext r x
      rw [Finset.sum_apply, Finset.sum_apply]
      dsimp only [fConst]
      rw [Finset.sum_apply]
      by_cases hr0 : r.val = 0
      · obtain rfl : r = 0 := Fin.ext hr0
        have hL : (∑ τ ∈ Finset.univ.filter
              (fun τ : ValidTuple H p (m + 1 - (0 : Fin (m + 2)).val) ↦ IsConstTuple H τ),
            (basisCoeff H (f 0) τ • pureBasisCochain H τ)) x = 0 := by
          rw [Finset.sum_apply]; refine Finset.sum_eq_zero fun τ _ ↦ ?_
          rw [hf_zero, basisCoeff_zero, zero_smul]; rfl
        have hR : (∑ q ∈ (Finset.range (m + 1)).filter (fun q ↦ p * q ≤ m),
            (if hq : p * q ≤ m then
              ∑ α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)),
                coeffQ q hq α •
                  (fun r : Fin (m + 2) ↦ fun x : TensorBarIdx H p (m + 1 - r.val) ↦
                    diagTensorFun H p (m + 1 - p * q) q
                      (harmBasis H (p := p) q α : (Fin q → H) → ZMod p)
                      ⟨r.val, by have := r.isLt; omega⟩
                      ⟨x.deg, x.sum_deg.trans (by
                        change m + 1 - r.val = (m + 1 - p * q) + p * q - r.val; omega), x.tuple⟩)
            else 0) 0 x) = 0 := by
          refine Finset.sum_eq_zero fun q hqmem ↦ ?_
          have hq : p * q ≤ m := (Finset.mem_filter.1 hqmem).2
          rw [dite_eq_left_of_eq_true (eq_true hq), Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_eq_zero fun α _ ↦ ?_
          rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
          rw [diagTensorFun_apply]
          rw [ite_eq_right (by change (0 : Fin (m + 2)).val ≠ m + 1 - p * q; simp; omega),
            mul_zero]
        rw [hR]
        simpa only [Finset.sum_apply] using hL
      · -- `r.val ≥ 1`: check whether `p ∣ m + 1 - r.val`
        by_cases hdiv : p ∣ m + 1 - r.val
        · obtain ⟨q, hq_eq⟩ := hdiv
          have hq_le : p * q ≤ m := by omega
          have hq_mem : q ∈ (Finset.range (m + 1)).filter (fun q' ↦ p * q' ≤ m) :=
            Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
              have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos; omega), hq_le⟩
          rw [Finset.sum_eq_single q]
          · rw [dite_eq_left_of_eq_true (eq_true hq_le), Finset.sum_apply, Finset.sum_apply]
            -- Bijection between constant `ValidTuple`s of total degree `p * q` and `α`
            let qFin : Fin (m + 1 - r.val + 1) := ⟨q, by
              have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos; omega⟩
            let mkConst : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)) →
                ValidTuple H p (m + 1 - r.val) :=
              fun α ↦ ⟨fun _ ↦ ⟨qFin, α⟩, by
                simp only [qFin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                exact hq_eq.symm⟩
            have hconst_set :
                Finset.univ.filter (fun τ : ValidTuple H p (m + 1 - r.val) ↦ IsConstTuple H τ) =
                  Finset.univ.map ⟨mkConst, fun α₁ α₂ h ↦ by
                    have h0 := congrFun (congrArg Subtype.val h) ⟨0, hp.pos⟩
                    exact eq_of_heq (Sigma.ext_iff.1 h0).2⟩ := by
              ext τ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              constructor
              · intro hct
                have h0 := τ.2
                have hdeg : ∀ i : Fin p, (τ.1 i).1.val = (τ.1 ⟨0, hp.pos⟩).1.val :=
                  fun i ↦ congrArg (fun d ↦ d.1.val) (hct i ⟨0, hp.pos⟩)
                simp_rw [hdeg] at h0
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h0
                have hq0 : (τ.1 ⟨0, hp.pos⟩).1.val = q :=
                  Nat.eq_of_mul_eq_mul_left hp.pos (h0.trans hq_eq)
                refine ⟨cast
                  (congrArg (fun n ↦ Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H n))) hq0)
                  (τ.1 ⟨0, hp.pos⟩).2, ?_⟩
                apply Subtype.ext; funext i
                rw [hct i ⟨0, hp.pos⟩]
                exact Sigma.ext (Fin.ext hq0.symm) (cast_heq _ _)
              · rintro ⟨α, rfl⟩ i j; rfl
            rw [hconst_set, Finset.sum_map]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, diagTensorFun_apply]
            rw [ite_eq_left (by omega : r.val = m + 1 - p * q)]
            have hr_eq : (⟨m + 1 - p * q, by omega⟩ : Fin (m + 2)) = r :=
              Fin.ext (by change m + 1 - p * q = r.val; omega)
            have hcoeff_eq : coeffQ q hq_le α = basisCoeff H (f r) (mkConst α) := by
              dsimp only [coeffQ]
              have hgen : ∀ (r' : Fin (m + 2)) (hr' : r' = r)
                  (hsub' : m + 1 - r'.val = p * q)
                  (hqf : q < m + 1 - r'.val + 1),
                  basisCoeff H (f r')
                    ⟨fun _ ↦ ⟨⟨q, hqf⟩, α⟩, by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                      exact hsub'.symm⟩ =
                  basisCoeff H (f r) (mkConst α) := by
                rintro _ rfl _ _; rfl
              exact hgen ⟨m + 1 - p * q, by omega⟩ hr_eq
                (by change m + 1 - (m + 1 - p * q) = p * q; omega) _
            rw [hcoeff_eq]
            change basisCoeff H (f r) (mkConst α) * pureBasisCochain H (mkConst α) x = _
            rw [pureBasisCochain_eq]
            rfl
          · intro q' hq'mem hq'ne
            have hq' : p * q' ≤ m := (Finset.mem_filter.1 hq'mem).2
            rw [dite_eq_left_of_eq_true (eq_true hq'), Finset.sum_apply, Finset.sum_apply]
            refine Finset.sum_eq_zero fun α _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, diagTensorFun_apply]
            have hne : r.val ≠ m + 1 - p * q' := by
              intro heq; apply hq'ne
              have : p * q' = p * q := by omega
              exact Nat.eq_of_mul_eq_mul_left hp.pos this
            rw [ite_eq_right hne, mul_zero]
          · intro hm; exact absurd hq_mem hm
        · -- `¬ p ∣ m + 1 - r.val`: BOTH sides are 0!
          have hL : ∑ τ ∈ Finset.univ.filter (fun τ : ValidTuple H p (m + 1 - r.val) ↦
              IsConstTuple H τ),
              (basisCoeff H (f r) τ • pureBasisCochain H τ) x = 0 := by
            refine Finset.sum_eq_zero fun τ hτ ↦ ?_
            exfalso; apply hdiv
            have hct := (Finset.mem_filter.1 hτ).2
            have h0 := τ.2
            have hdeg : ∀ i : Fin p, (τ.1 i).1.val = (τ.1 ⟨0, hp.pos⟩).1.val :=
              fun i ↦ congrArg (fun d ↦ d.1.val) (hct i ⟨0, hp.pos⟩)
            simp_rw [hdeg] at h0
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h0
            exact ⟨(τ.1 ⟨0, hp.pos⟩).1.val, h0.symm⟩
          have hR : ∑ q ∈ (Finset.range (m + 1)).filter (fun q' ↦ p * q' ≤ m),
              (if hq : p * q ≤ m then
                ∑ α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)),
                  coeffQ q hq α •
                    (fun r : Fin (m + 2) ↦ fun x : TensorBarIdx H p (m + 1 - r.val) ↦
                      diagTensorFun H p (m + 1 - p * q) q
                        (harmBasis H (p := p) q α : (Fin q → H) → ZMod p)
                        ⟨r.val, by have := r.isLt; omega⟩
                        ⟨x.deg, x.sum_deg.trans (by
                          change m + 1 - r.val = (m + 1 - p * q) + p * q - r.val; omega), x.tuple⟩)
              else 0) r x = 0 := by
            refine Finset.sum_eq_zero fun q hqmem ↦ ?_
            have hq : p * q ≤ m := (Finset.mem_filter.1 hqmem).2
            rw [dite_eq_left_of_eq_true (eq_true hq), Finset.sum_apply, Finset.sum_apply]
            refine Finset.sum_eq_zero fun α _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, diagTensorFun_apply]
            have hne : r.val ≠ m + 1 - p * q := by
              intro heq; apply hdiv; exact ⟨q, by omega⟩
            rw [ite_eq_right hne, mul_zero]
          rw [hL, hR]
    -- Translate `hfConst_eq_sum` to cohomology `z = ∑ q, ∑ α, coeffQ q hq α • cast (...)`
    have hdiagClass_cast (q : ℕ) (hq : p * q ≤ m)
        (α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q))) :
        ∃ w : groupCohomology A (m + 1),
          (∀ (d' : ℕ) (hd' : d' = m + 1) (hsum : m + 1 - p * q + p * q = d'),
            w = cast (congrArg (fun n ↦ (groupCohomology A n : Type)) (hsum.trans hd'))
              (wreathDiagClass H hp (m + 1 - p * q) q (harmCoc q α))) ∧
          (∃ zα : C.cycles (m + 1),
            w = (groupCohomologyIso A (m + 1) P).inv (C.homologyπ (m + 1) zα) ∧
            wreathCochainEquiv (ZMod p) H p (m + 1) (C.iCycles (m + 1) zα) =
              fun r x ↦ diagTensorFun H p (m + 1 - p * q) q
                (harmBasis H (p := p) q α : (Fin q → H) → ZMod p)
                ⟨r.val, by have := r.isLt; omega⟩
                ⟨x.deg, x.sum_deg.trans (by
                  change m + 1 - r.val = (m + 1 - p * q) + p * q - r.val; omega), x.tuple⟩) := by
      have hsum : m + 1 - p * q + p * q = m + 1 := Nat.sub_add_cancel (by omega)
      have hgen : ∀ (n : ℕ) (hn : m + 1 - p * q + p * q = n),
          ∃ zα : C.cycles n,
            cast (congrArg (fun k' ↦ (groupCohomology A k' : Type)) hn)
                (wreathDiagClass H hp (m + 1 - p * q) q (harmCoc q α)) =
              (groupCohomologyIso A n P).inv (C.homologyπ n zα) ∧
            wreathCochainEquiv (ZMod p) H p n (C.iCycles n zα) =
              fun r x ↦ diagTensorFun H p (m + 1 - p * q) q
                (harmBasis H (p := p) q α : (Fin q → H) → ZMod p)
                ⟨r.val, by have := r.isLt; omega⟩
                ⟨x.deg, x.sum_deg.trans (by
                  change n - r.val = (m + 1 - p * q) + p * q - r.val; omega), x.tuple⟩ := by
        rintro _ rfl
        refine ⟨diagTensorCocycle H hp (m + 1 - p * q) q (harmCoc q α), rfl, ?_⟩
        have hiz : C.iCycles (m + 1 - p * q + p * q)
            (diagTensorCocycle H hp (m + 1 - p * q) q (harmCoc q α)) =
            (wreathCochainEquiv (ZMod p) H p (m + 1 - p * q + p * q)).symm
              (diagTensorFun H p (m + 1 - p * q) q
                (iCocycles (Rep.trivial (ZMod p) H (ZMod p)) q (harmCoc q α))) :=
          C.i_cyclesMk _ _ (by simp) _
        rw [hiz, LinearEquiv.apply_symm_apply]
        funext r x
        dsimp only [harmCoc]
        rw [iCocycles_mk _ (harmSub_le_cocycleSub (ZMod p) H q (harmBasis H (p := p) q α).2)]
      obtain ⟨zα, hw, hiz⟩ := hgen (m + 1) hsum
      refine ⟨cast (congrArg (fun n ↦ (groupCohomology A n : Type)) hsum)
          (wreathDiagClass H hp (m + 1 - p * q) q (harmCoc q α)), ?_, ⟨zα, hw, hiz⟩⟩
      rintro _ rfl _; rfl
    have hz_decomp : z =
        ∑ q ∈ (Finset.range (m + 1)).filter (fun q ↦ p * q ≤ m),
          if hq : p * q ≤ m then
            ∑ α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)),
              coeffQ q hq α • (hdiagClass_cast q hq α).choose
          else 0 := by
      rw [hz_eq, hzC_eq_zf, hzf_eq_zConst]
      let zRHS : C.cycles (m + 1) :=
        ∑ q ∈ (Finset.range (m + 1)).filter (fun q ↦ p * q ≤ m),
          if hq : p * q ≤ m then
            ∑ α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)),
              coeffQ q hq α • (hdiagClass_cast q hq α).choose_spec.2.choose
          else 0
      have hz_eq_zRHS : zConst = zRHS := by
        apply C.moduleCat_iCycles_injective (m + 1)
        apply (wreathCochainEquiv (ZMod p) H p (m + 1)).injective
        have hL : wreathCochainEquiv (ZMod p) H p (m + 1) (C.iCycles (m + 1) zConst) = fConst := by
          rw [hizConst_cyc, LinearEquiv.apply_symm_apply]
        rw [hL, hfConst_eq_sum]
        dsimp only [zRHS]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun q hqmem ↦ ?_
        have hq : p * q ≤ m := (Finset.mem_filter.1 hqmem).2
        rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true hq),
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_smul, map_smul, (hdiagClass_cast q hq α).choose_spec.2.choose_spec.2]
      rw [hz_eq_zRHS]
      dsimp only [zRHS]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun q hqmem ↦ ?_
      have hq : p * q ≤ m := (Finset.mem_filter.1 hqmem).2
      rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true hq),
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul, map_smul, ← (hdiagClass_cast q hq α).choose_spec.2.choose_spec.1]
    -- Step 5: Apply `res_diag_wreathDiagClass` and strong induction on `q` to kill every `coeffQ`!
    have hcardC : (Nat.card (Cyc p) : ZMod p) = 0 := by rw [natCard_cyc, ZMod.natCast_self]
    let κ :=
      (cyclicProdHomologyEquiv (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H
          hcardC (m + 1)).toLinearMap
      |>.comp (groupCohomologyIso (Rep.trivial (ZMod p) (Cyc p × H) (ZMod p)) (m + 1)
        (cyclicProdResolution (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H)).hom.hom
    let resDiag :=
      κ.comp (groupCohomology.map (wreathDiagIncl H p)
        (resTrivialSelf (ZMod p) (wreathDiagIncl H p)) (m + 1)).hom
    have hresDiag_z : resDiag z = 0 := by
      dsimp only [resDiag, LinearMap.comp_apply]
      rw [hdiag, map_zero]
    -- Pullback of each basis term `(hdiagClass_cast q hq α).choose` under `resDiag`
    have hres_basis : ∀ (q : ℕ) (hq : p * q ≤ m)
        (α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q))),
        (∀ n : Fin (m + 2), m + 1 - q < n.val →
          resDiag (hdiagClass_cast q hq α).choose n = 0) ∧
        (∀ (n : Fin (m + 2)) (hn : n.val = m + 1 - q),
          resDiag (hdiagClass_cast q hq α).choose n =
            cubeDiagTopCoeff hp q •
              cast (congrArg
                  (fun k' ↦ (groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) k' : Type))
                (by
                  have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos; omega : q = m + 1 - n.val))
                (π (Rep.trivial (ZMod p) H (ZMod p)) q (harmCoc q α))) := by
      intro q hq α
      have hsum : m + 1 - p * q + p * q = m + 1 := Nat.sub_add_cancel (by omega)
      have hmul : (p - 1) * q + q = p * q := by
        calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
          _ = p * q := by rw [Nat.sub_add_cancel hp.one_lt.le]
      have htop_eq : (m + 1 - p * q) + (p - 1) * q = m + 1 - q := by omega
      have hgen : ∀ (d' : ℕ) (hd' : m + 1 - p * q + p * q = d')
          (n : Fin (d' + 1)),
          let κ' :=
            (cyclicProdHomologyEquiv (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H
                hcardC d').toLinearMap
            |>.comp (groupCohomologyIso (Rep.trivial (ZMod p) (Cyc p × H) (ZMod p)) d'
              (cyclicProdResolution (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H)).hom.hom
          let w' := cast (congrArg (fun k' ↦ (groupCohomology A k' : Type)) hd')
            (wreathDiagClass H hp (m + 1 - p * q) q (harmCoc q α))
          ((m + 1 - p * q) + (p - 1) * q < n.val →
            κ' (groupCohomology.map (wreathDiagIncl H p)
              (resTrivialSelf (ZMod p) (wreathDiagIncl H p)) d' w') n = 0) ∧
          (∀ hn : n.val = (m + 1 - p * q) + (p - 1) * q,
            κ' (groupCohomology.map (wreathDiagIncl H p)
              (resTrivialSelf (ZMod p) (wreathDiagIncl H p)) d' w') n =
              cubeDiagTopCoeff hp q •
                cast (congrArg
                    (fun k' ↦ (groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) k' : Type))
                  (by omega : q = d' - n.val))
                  (π (Rep.trivial (ZMod p) H (ZMod p)) q (harmCoc q α))) := by
        rintro _ rfl n
        exact ⟨fun hlt ↦ (res_diag_wreathDiagClass H hp (m + 1 - p * q) q (harmCoc q α)).1 n hlt,
          fun hn ↦ (res_diag_wreathDiagClass H hp (m + 1 - p * q) q (harmCoc q α)).2 n hn⟩
      rw [(hdiagClass_cast q hq α).choose_spec.1 (m + 1) rfl hsum]
      exact ⟨fun n hlt ↦ (hgen (m + 1) hsum n).1 (by omega),
        fun n hn ↦ (hgen (m + 1) hsum n).2 (by omega)⟩
    have hcoeff_zero : ∀ q : ℕ, ∀ hq : p * q ≤ m,
        ∀ α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)), coeffQ q hq α = 0 := by
      intro q
      induction q using Nat.strong_induction_on with
      | ind q ih =>
        intro hq
        have hqle : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
        let nq : Fin (m + 2) := ⟨m + 1 - q, by omega⟩
        have hnq_val : nq.val = m + 1 - q := rfl
        have hq_sub : q = m + 1 - nq.val := by dsimp [nq]; omega
        have heval : resDiag z nq = 0 := congrFun hresDiag_z nq
        rw [hz_decomp, map_sum, Finset.sum_apply] at heval
        have hq_mem : q ∈ (Finset.range (m + 1)).filter (fun q' ↦ p * q' ≤ m) :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hq⟩
        rw [Finset.sum_eq_single q] at heval
        · rw [dite_eq_left_of_eq_true (eq_true hq), map_sum, Finset.sum_apply] at heval
          let vSum : harmSub (ZMod p) H q := ∑ α, coeffQ q hq α • harmBasis H (p := p) q α
          have hvCoc : vSum.1 ∈ cocycleSub (ZMod p) H q := harmSub_le_cocycleSub (ZMod p) H q vSum.2
          have hsum_cast :
              ∑ α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)),
                  (coeffQ q hq α • resDiag (hdiagClass_cast q hq α).choose) nq =
                cubeDiagTopCoeff hp q •
                  cast (congrArg
                      (fun k' ↦ (groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) k' : Type))
                    hq_sub)
                    (π (Rep.trivial (ZMod p) H (ZMod p)) q (cocyclesMk vSum.1 hvCoc)) := by
            have hstep : ∀ α,
                (coeffQ q hq α • resDiag (hdiagClass_cast q hq α).choose) nq =
                  cubeDiagTopCoeff hp q •
                    (coeffQ q hq α •
                      cast (congrArg
                          (fun k' ↦ (groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) k' : Type))
                        hq_sub)
                        (π (Rep.trivial (ZMod p) H (ZMod p)) q (harmCoc q α))) := fun α ↦ by
              rw [Pi.smul_apply, (hres_basis q hq α).2 nq hnq_val, smul_comm]
            simp_rw [hstep, ← Finset.smul_sum]
            congr 1
            have hgen : ∀ (k' : ℕ) (hk' : q = k'),
                ∑ α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)),
                    coeffQ q hq α •
                      cast (congrArg
                          (fun n' ↦ (groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) n' : Type))
                        hk')
                        (π (Rep.trivial (ZMod p) H (ZMod p)) q (harmCoc q α)) =
                  cast (congrArg
                      (fun n' ↦ (groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) n' : Type))
                    hk')
                    (π (Rep.trivial (ZMod p) H (ZMod p)) q (cocyclesMk vSum.1 hvCoc)) := by
              rintro _ rfl
              simp only [cast_eq, ← map_smul, ← map_sum]
              congr 1
              apply (inhomogeneousCochains
                (Rep.trivial (ZMod p) H (ZMod p))).moduleCat_iCycles_injective q
              change iCocycles (Rep.trivial (ZMod p) H (ZMod p)) q
                  (∑ α, coeffQ q hq α • harmCoc q α) =
                iCocycles (Rep.trivial (ZMod p) H (ZMod p)) q (cocyclesMk vSum.1 hvCoc)
              rw [map_sum, iCocycles_mk (A := Rep.trivial (ZMod p) H (ZMod p)) vSum.1 hvCoc]
              dsimp only [vSum]
              rw [Submodule.coe_sum]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [map_smul, SetLike.val_smul]; dsimp only [harmCoc]
              rw [iCocycles_mk _ (harmSub_le_cocycleSub (ZMod p) H q (harmBasis H (p := p) q α).2)]
            exact hgen (m + 1 - nq.val) hq_sub
          have heval' :
              ∑ α : Fin (Module.finrank (ZMod p) (harmSub (ZMod p) H q)),
                  (coeffQ q hq α • resDiag (hdiagClass_cast q hq α).choose) nq = 0 := by
            simpa only [map_smul] using heval
          rw [hsum_cast] at heval'
          have hpi_cast :
              cast (congrArg
                    (fun k' ↦ (groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) k' : Type))
                  hq_sub)
                (π (Rep.trivial (ZMod p) H (ZMod p)) q (cocyclesMk vSum.1 hvCoc)) = 0 :=
            (smul_eq_zero.1 heval').resolve_left (cubeDiagTopCoeff_ne_zero hp q)
          have hpi0 :
              π (Rep.trivial (ZMod p) H (ZMod p)) q (cocyclesMk vSum.1 hvCoc) = 0 := by
            have hgen : ∀ (k' : ℕ) (hk' : q = k')
                (u : groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) q),
                cast (congrArg
                    (fun n' ↦ (groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) n' : Type))
                  hk') u = 0 → u = 0 := by
              rintro _ rfl u hu; exact hu
            exact hgen (m + 1 - nq.val) hq_sub _ hpi_cast
          have hv0 : vSum = 0 := harmSub_eq_zero_of_pi_eq_zero (ZMod p) H q vSum hpi0
          intro α
          have hcoord := congrArg ((harmBasis H (p := p) q).repr) hv0
          rw [map_zero, map_sum] at hcoord
          have hval := congrArg (Finsupp.applyAddHom (M := ZMod p) α) hcoord
          rw [map_zero, map_sum] at hval
          simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
            (harmBasis H (p := p) q).repr_self, Finsupp.single_apply] at hval
          rw [Finset.sum_eq_single α] at hval
          · simpa using hval
          · intro β _ hβα; simp [hβα]
          · intro hm; exact absurd (Finset.mem_univ α) hm
        · intro q' hq'mem hq'ne
          have hq' : p * q' ≤ m := (Finset.mem_filter.1 hq'mem).2
          rw [dite_eq_left_of_eq_true (eq_true hq'), map_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun α _ ↦ ?_
          rw [map_smul, Pi.smul_apply]
          rcases lt_or_gt_of_ne hq'ne with hlt | hgt
          · rw [ih q' hlt hq' α, zero_smul]
          · rw [(hres_basis q' hq' α).1 nq (by dsimp [nq]; omega), smul_zero]
        · intro hm; exact absurd hq_mem hm
    -- All `coeffQ q hq α = 0`, hence `z = 0`!
    rw [hz_decomp]
    refine Finset.sum_eq_zero fun q hqmem ↦ ?_
    have hq : p * q ≤ m := (Finset.mem_filter.1 hqmem).2
    rw [dite_eq_left_of_eq_true (eq_true hq)]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [hcoeff_zero q hq α, zero_smul]

/-- Ground witnesses and sharpness for `WreathCohomDetect`:
`wreath_cohom_detect` applies at `(H, p, d) = (Cyc 2, 2, 1)` and `(Cyc 3, 3, 2)`, and `Cyc 2` has
nontrivial degree-`0` harmonic space (`finrank ≥ 1`) (`\label{prop:sct-wcd-ground}`). -/
theorem ground_and_sharpness_wreathCohomDetect :
    (∀ z : groupCohomology (Rep.trivial (ZMod 2) (WreathCyc (Cyc 2) 2) (ZMod 2)) 1,
      groupCohomology.map (wreathBaseIncl (Cyc 2) 2)
        (resTrivialSelf (ZMod 2) (wreathBaseIncl (Cyc 2) 2)) 1 z = 0 →
      groupCohomology.map (wreathDiagIncl (Cyc 2) 2)
        (resTrivialSelf (ZMod 2) (wreathDiagIncl (Cyc 2) 2)) 1 z = 0 →
      z = 0) ∧
    (∀ z : groupCohomology (Rep.trivial (ZMod 3) (WreathCyc (Cyc 3) 3) (ZMod 3)) 2,
      groupCohomology.map (wreathBaseIncl (Cyc 3) 3)
        (resTrivialSelf (ZMod 3) (wreathBaseIncl (Cyc 3) 3)) 2 z = 0 →
      groupCohomology.map (wreathDiagIncl (Cyc 3) 3)
        (resTrivialSelf (ZMod 3) (wreathDiagIncl (Cyc 3) 3)) 2 z = 0 →
      z = 0) ∧
    (0 < Module.finrank (ZMod 2) (harmSub (ZMod 2) (Cyc 2) 0)) := by
  refine ⟨fun z hb hd ↦ wreath_cohom_detect (Cyc 2) Nat.prime_two 1 z hb hd,
    fun z hb hd ↦ wreath_cohom_detect (Cyc 3) Nat.prime_three 2 z hb hd, ?_⟩
  have hne : (harmSub (ZMod 2) (Cyc 2) 0) ≠ ⊥ := by
    intro hbot
    let f₁ : (Fin 0 → Cyc 2) → ZMod 2 := fun _ ↦ 1
    have hcoc : cochainD (ZMod 2) (Cyc 2) 0 f₁ = 0 := by
      funext x
      rw [cochainD_apply, inhomogeneousCochains.d_hom_apply]
      simp [f₁]; rfl
    have hP : harmProj (ZMod 2) (Cyc 2) 0 f₁ = f₁ := by
      have h0 := cochainHomotopy_cochainD_zero (ZMod 2) (Cyc 2) f₁
      rw [hcoc, map_zero] at h0
      exact (sub_eq_zero.1 h0.symm).symm
    have hmem : f₁ ∈ harmSub (ZMod 2) (Cyc 2) 0 := hP ▸ harmProj_mem_harmSub (ZMod 2) (Cyc 2) 0 f₁
    rw [hbot, Submodule.mem_bot] at hmem
    have h10 : (1 : ZMod 2) = 0 := congrFun hmem Fin.elim0
    exact one_ne_zero h10
  have hnt : Nontrivial (harmSub (ZMod 2) (Cyc 2) 0) :=
    Submodule.nontrivial_iff_ne_bot.2 hne
  exact Module.finrank_pos

end MainDetection

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCohomDetect
