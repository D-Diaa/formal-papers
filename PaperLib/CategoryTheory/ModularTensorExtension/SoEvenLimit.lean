/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Sequences

/-!
# Small-$t$ Compactness Limit and Quantum Pieri Decomposition

This module proves the small-$t$ Pieri decomposition of $G \otimes M_w$ inside tensor words
`TensorWordIdx (G :: L) → ℂ` for every minuscule generator `G : MinusculeRep r` and dominant
highest weight `w : SoEvenWt r`:

* `isWordSubmodAt` / `tensorMinSub`: coordinate-level $U_q(\mathfrak{so}_{2r})$-submodule
  invariance on `TensorWordIdx L → ℂ` and tensoring on the left by a minuscule generator `G`.
* `pieri_hw_bound`: multiplicity-free highest-weight bound on `tensorMinSub G U` whenever `U` is a
  simple submodule of highest weight `w`.
* `limit_submod_char_eq`: Bolzano--Weierstrass compactness on the product of unit spheres in
  `EuclideanSpace ℂ (TensorWordIdx L)` extracting a classical $(E, F)$-invariant limit subspace
  whose `twistDerivOp` eigenvalue forces its character to equal `classicalChar r hr ν hν`.
* `tensorWordMod_wtSupp` / `central_submod_eq_smul`: parameter-independent weight support of
  `tensorWordMod` and central-character scalar action on simple submodules.
-/

@[expose] public section

namespace CategoryTheory

open scoped TensorProduct
open scoped MonoidalCategory

/-! ### Part 1: Coordinate-Level Submodules on Tensor Words -/

/-- A subspace `U` of `TensorWordIdx L → ℂ` is $U_q(\mathfrak{so}_{2r})$-invariant at parameter `t`
if it is stable under all weight projections `tensorWordWtProj L μ` and all extended Chevalley
operators `tensorWordOpEExt L t i` and `tensorWordOpFExt L t i`. -/
def isWordSubmodAt {r : ℕ} (L : List (MinusculeRep r)) (t : ℝ)
    (U : Submodule ℂ (TensorWordIdx L → ℂ)) : Prop :=
  (∀ μ : SoEvenWt r, ∀ v ∈ U, tensorWordWtProj L μ v ∈ U) ∧
  (∀ i : Fin r, ∀ v ∈ U, tensorWordOpEExt L t i v ∈ U) ∧
  (∀ i : Fin r, ∀ v ∈ U, tensorWordOpFExt L t i v ∈ U)

/-- Transport a coordinate-level invariant subspace `U` to a `SoEvenSubmod` of `tensorWordMod`. -/
noncomputable def toWordSoEvenSubmod {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (L : List (MinusculeRep r)) (U : Submodule ℂ (TensorWordIdx L → ℂ))
    (hU : isWordSubmodAt L t U) :
    SoEvenMod.SoEvenSubmod (tensorWordMod hr t ht L) where
  toSubmodule := U.map (tensorWordEquiv hr t ht L).symm.toLinearMap
  wtProj_mem w x hx := by
    rcases hx with ⟨v, hv, rfl⟩
    refine ⟨tensorWordWtProj L w v, hU.1 w v hv, ?_⟩
    apply (tensorWordEquiv hr t ht L).injective
    have hW := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f v) (tensorWordEquiv_wtProj hr t ht L w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hW
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, ← hW]
  opE_mem i x hx := by
    rcases hx with ⟨v, hv, rfl⟩
    refine ⟨tensorWordOpEExt L t i v, hU.2.1 i v hv, ?_⟩
    have hE := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f v) (tensorWordOpEExt_eq_opE L hr t ht i)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hE
    simp only [hE, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  opF_mem i x hx := by
    rcases hx with ⟨v, hv, rfl⟩
    refine ⟨tensorWordOpFExt L t i v, hU.2.2 i v hv, ?_⟩
    have hF := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f v) (tensorWordOpFExt_eq_opF L hr t ht i)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hF
    simp only [hF, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- Transport a `SoEvenSubmod` of `tensorWordMod` to a coordinate-level subspace of
`TensorWordIdx L → ℂ`. -/
noncomputable def ofWordSoEvenSubmod {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)} (S : SoEvenMod.SoEvenSubmod (tensorWordMod hr t ht L)) :
    Submodule ℂ (TensorWordIdx L → ℂ) :=
  S.toSubmodule.map (tensorWordEquiv hr t ht L).toLinearMap

lemma isWordSubmodAt_ofWordSoEvenSubmod {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)} (S : SoEvenMod.SoEvenSubmod (tensorWordMod hr t ht L)) :
    isWordSubmodAt L t (ofWordSoEvenSubmod S) := by
  refine ⟨fun μ v hv ↦ ?_, fun i v hv ↦ ?_, fun i v hv ↦ ?_⟩
  · rcases hv with ⟨x, hx, rfl⟩
    refine ⟨(tensorWordMod hr t ht L).wtProj μ x, S.wtProj_mem μ hx, ?_⟩
    have hW := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f ((tensorWordEquiv hr t ht L) x))
      (tensorWordEquiv_wtProj hr t ht L μ)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at hW
    exact hW
  · rcases hv with ⟨x, hx, rfl⟩
    refine ⟨(tensorWordMod hr t ht L).opE i x, S.opE_mem i hx, ?_⟩
    have hE := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f ((tensorWordEquiv hr t ht L) x))
      (tensorWordOpEExt_eq_opE L hr t ht i)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at hE
    exact hE.symm
  · rcases hv with ⟨x, hx, rfl⟩
    refine ⟨(tensorWordMod hr t ht L).opF i x, S.opF_mem i hx, ?_⟩
    have hF := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f ((tensorWordEquiv hr t ht L) x))
      (tensorWordOpFExt_eq_opF L hr t ht i)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at hF
    exact hF.symm

@[simp] lemma ofWordSoEvenSubmod_toWordSoEvenSubmod {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (L : List (MinusculeRep r)) (U : Submodule ℂ (TensorWordIdx L → ℂ))
    (hU : isWordSubmodAt L t U) :
    ofWordSoEvenSubmod (toWordSoEvenSubmod (hr := hr) (ht := ht) L U hU) = U := by
  ext v
  simp only [ofWordSoEvenSubmod, toWordSoEvenSubmod, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
  · intro hv; exact ⟨(tensorWordEquiv hr t ht L).symm v, ⟨v, hv, rfl⟩, by simp⟩

/-- Membership characterization for `toWordSoEvenSubmod`. -/
lemma mem_toWordSoEvenSubmod_iff {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (L : List (MinusculeRep r)) (U : Submodule ℂ (TensorWordIdx L → ℂ))
    (hU : isWordSubmodAt L t U) (x : (tensorWordMod hr t ht L).carrier) :
    x ∈ (toWordSoEvenSubmod (hr := hr) (ht := ht) L U hU).toSubmodule ↔
      tensorWordEquiv hr t ht L x ∈ U := by
  simp only [toWordSoEvenSubmod, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨v, hv, rfl⟩; simpa using hv
  · intro hx
    exact ⟨tensorWordEquiv hr t ht L x, hx, (tensorWordEquiv hr t ht L).symm_apply_apply x⟩

/-- Membership characterization for `ofWordSoEvenSubmod`. -/
lemma mem_ofWordSoEvenSubmod_iff {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)} (S : SoEvenMod.SoEvenSubmod (tensorWordMod hr t ht L))
    (v : TensorWordIdx L → ℂ) :
    v ∈ ofWordSoEvenSubmod S ↔ (tensorWordEquiv hr t ht L).symm v ∈ S.toSubmodule := by
  simp only [ofWordSoEvenSubmod, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hv; exact ⟨(tensorWordEquiv hr t ht L).symm v, hv,
      (tensorWordEquiv hr t ht L).apply_symm_apply v⟩


lemma wtSpace_finrank_eq_of_submod {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)} (S : SoEvenMod.SoEvenSubmod (tensorWordMod hr t ht L))
    (μ : SoEvenWt r) :
    Module.finrank ℂ (ofWordSoEvenSubmod S ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) =
      Module.finrank ℂ (LinearMap.range (S.toSubMod.wtProj μ)) := by
  have hmem_iff : ∀ x : S.toSubmodule,
      (tensorWordEquiv hr t ht L) x.1 ∈ LinearMap.range (tensorWordWtProj L μ) ↔
        x ∈ LinearMap.range (S.toSubMod.wtProj μ) := by
    intro x
    constructor
    · rintro ⟨u, hu⟩
      have hproj : tensorWordWtProj L μ ((tensorWordEquiv hr t ht L) x.1) =
          (tensorWordEquiv hr t ht L) x.1 := by
        rw [← hu]
        ext p
        simp only [tensorWordWtProj_apply]
        split_ifs <;> rfl
      refine ⟨x, Subtype.ext ?_⟩
      change (tensorWordMod hr t ht L).wtProj μ x.1 = x.1
      apply (tensorWordEquiv hr t ht L).injective
      have hW := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f ((tensorWordEquiv hr t ht L) x.1))
        (tensorWordEquiv_wtProj hr t ht L μ)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply] at hW
      exact hW.trans hproj
    · rintro ⟨y, hy⟩
      refine ⟨(tensorWordEquiv hr t ht L) y.1, ?_⟩
      have hW := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f ((tensorWordEquiv hr t ht L) y.1))
        (tensorWordEquiv_wtProj hr t ht L μ)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply] at hW
      rw [← hW]
      exact congrArg (tensorWordEquiv hr t ht L) (congrArg Subtype.val hy)
  let e : LinearMap.range (S.toSubMod.wtProj μ) ≃ₗ[ℂ]
      (ofWordSoEvenSubmod S ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) :=
    { toFun := fun v ↦
        ⟨(tensorWordEquiv hr t ht L) v.1.1,
          ⟨v.1.1, v.1.2, rfl⟩, (hmem_iff v.1).mpr v.2⟩
      invFun := fun u ↦
        ⟨⟨(tensorWordEquiv hr t ht L).symm u.1, by
            rcases u.2.1 with ⟨x, hx, hxu⟩
            simp only [← hxu, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
            exact hx⟩,
          (hmem_iff _).mp (by simpa using u.2.2)⟩
      left_inv := fun v ↦ Subtype.ext (Subtype.ext (LinearEquiv.symm_apply_apply _ _))
      right_inv := fun u ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  exact e.finrank_eq.symm

lemma twist_submod_eq_smul_iff {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)} (S : SoEvenMod.SoEvenSubmod (tensorWordMod hr t ht L))
    (c : ℂ) :
    (∀ v ∈ ofWordSoEvenSubmod S, twistWordExt L t v = c • v) ↔
      TauCeti.BalancedCategory.twist.hom.app S.toSubMod = c • 𝟙 S.toSubMod := by
  have htw_sub : ∀ x : S.toSubmodule,
      ((TauCeti.BalancedCategory.twist.hom.app S.toSubMod).toLinearMap x).1 =
        (TauCeti.BalancedCategory.twist.hom.app (tensorWordMod hr t ht L)).toLinearMap x.1 := by
    intro x
    have hnat := TauCeti.BalancedCategory.twist.hom.naturality S.subtypeHom
    have h1 := congrArg (fun g : S.toSubMod ⟶ tensorWordMod hr t ht L ↦ g.toLinearMap x) hnat
    change (TauCeti.BalancedCategory.twist.hom.app (tensorWordMod hr t ht L)).toLinearMap x.1 =
      ((TauCeti.BalancedCategory.twist.hom.app S.toSubMod).toLinearMap x).1 at h1
    exact h1.symm
  constructor
  · intro h
    apply SoEvenModHom.ext; ext x
    let x' : S.toSubmodule := x
    apply Subtype.ext
    change ((TauCeti.BalancedCategory.twist.hom.app S.toSubMod).toLinearMap x').1 = c • x'.1
    rw [htw_sub x']
    apply (tensorWordEquiv hr t ht L).injective
    have htw := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f ((tensorWordEquiv hr t ht L) x'.1))
      (twistWordExt_eq_twist L hr t ht)
    simp only [toWordMap_apply, LinearEquiv.symm_apply_apply] at htw
    have hv_mem : (tensorWordEquiv hr t ht L) x'.1 ∈ ofWordSoEvenSubmod S := ⟨x'.1, x'.2, rfl⟩
    rw [← htw, h _ hv_mem, map_smul]
  · intro h v hv
    rcases hv with ⟨x, hx, rfl⟩
    have h1 := congrArg (fun g : S.toSubMod ⟶ S.toSubMod ↦ (g.toLinearMap ⟨x, hx⟩).1) h
    rw [htw_sub ⟨x, hx⟩] at h1
    change (TauCeti.BalancedCategory.twist.hom.app (tensorWordMod hr t ht L)).toLinearMap x =
      c • x at h1
    have htw := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f ((tensorWordEquiv hr t ht L) x))
      (twistWordExt_eq_twist L hr t ht)
    simp only [toWordMap_apply, LinearEquiv.symm_apply_apply] at htw
    simp only [LinearEquiv.coe_toLinearMap]
    rw [htw, h1, map_smul]

/-- At small $t > 0$, any coordinate-level submodule `U` of `TensorWordIdx L → ℂ` with classical
character `classicalChar r hr w hw` and ribbon twist scalar `twistVal r w t` is simple. -/
theorem isSimple_toWordSoEvenSubmod_of_char_and_twist {r : ℕ} (hr : 4 ≤ r)
    (L : List (MinusculeRep r)) (w : SoEvenWt r) (hw : soEvenDominant r w)
    {t : ℝ} (ht0 : 0 < t) (ht : qDiff t ≠ 0)
    (ht_small : t < SoEvenMod.wtSuppSmallTBound
      (tensorWordMod (by omega) t ht L).wtSupp)
    (U : Submodule ℂ (TensorWordIdx L → ℂ)) (hU : isWordSubmodAt L t U)
    (hchar : ∀ μ : SoEvenWt r,
      Module.finrank ℂ (U ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) = classicalChar r hr w hw μ)
    (htwist : ∀ v ∈ U, twistWordExt L t v = twistVal r w t • v) :
    SoEvenMod.IsSimpleSoEvenMod
      (toWordSoEvenSubmod (hr := by omega) (ht := ht) L U hU).toSubMod := by
  let hr2 : 2 ≤ r := by omega
  let S := toWordSoEvenSubmod (hr := hr2) (ht := ht) L U hU
  have hS_small : t < SoEvenMod.wtSuppSmallTBound S.toSubMod.wtSupp := ht_small
  obtain ⟨n, T, hT_simp, hT_dec⟩ :=
    SoEvenMod.complete_reducibility_small_t (X := S.toSubMod) ht0 hS_small
  have hS_tw : TauCeti.BalancedCategory.twist.hom.app S.toSubMod =
      twistVal r w t • 𝟙 S.toSubMod := by
    rw [← twist_submod_eq_smul_iff S, ofWordSoEvenSubmod_toWordSoEvenSubmod]
    exact htwist
  have hS_dim : ∀ μ : SoEvenWt r,
      Module.finrank ℂ (LinearMap.range (S.toSubMod.wtProj μ)) = classicalChar r hr w hw μ := by
    intro μ
    rw [← wtSpace_finrank_eq_of_submod S μ, ofWordSoEvenSubmod_toWordSoEvenSubmod]
    exact hchar μ
  have hT_hw : ∀ j : Fin n, ∃ x₀ : (T j).toSubmodule,
      x₀ ≠ 0 ∧ (T j).toSubMod.wtProj w x₀ = x₀ := by
    intro j
    obtain ⟨ν, x₀, hν_supp, hx₀_ne, hx₀_wt, hx₀_E, _, _, _⟩ := (hT_simp j).exists_unique_hw
    have hν_dom : soEvenDominant r ν :=
      SoEvenMod.hw_dominant_of_small_t (T j).toSubMod ht0 hS_small hx₀_ne hx₀_wt hx₀_E
    have hν_pos : 0 < classicalChar r hr w hw ν := by
      rw [← hS_dim ν]
      have hne_bot : LinearMap.range (S.toSubMod.wtProj ν) ≠ ⊥ := by
        intro hbot
        have hmem : x₀.1 ∈ LinearMap.range (S.toSubMod.wtProj ν) :=
          ⟨x₀.1, congrArg Subtype.val hx₀_wt⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hx₀_ne (Subtype.ext hmem)
      obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨b, hb⟩, fun h ↦ hb0 (congrArg Subtype.val h)⟩
    obtain ⟨c, hc⟩ := classical_wt_bound hr hw hν_pos.ne'
    have hTj_tw1 : TauCeti.BalancedCategory.twist.hom.app (T j).toSubMod =
        twistVal r ν t • 𝟙 (T j).toSubMod :=
      (hT_simp j).twist_eq_smul hx₀_ne hx₀_wt hx₀_E
    have hTj_tw2 : TauCeti.BalancedCategory.twist.hom.app (T j).toSubMod =
        twistVal r w t • 𝟙 (T j).toSubMod := by
      have hnat := TauCeti.BalancedCategory.twist.hom.naturality (T j).subtypeHom
      apply SoEvenModHom.ext; ext y; apply Subtype.ext
      have h1 := congrArg (fun g : (T j).toSubMod ⟶ S.toSubMod ↦ g.toLinearMap y) hnat
      rw [hS_tw] at h1
      change twistVal r w t • y.1 =
        ((TauCeti.BalancedCategory.twist.hom.app (T j).toSubMod).toLinearMap y).1 at h1
      exact h1.symm
    have hval_eq : twistVal r ν t = twistVal r w t := by
      have h1 := congrArg (fun g : (T j).toSubMod ⟶ (T j).toSubMod ↦ g.toLinearMap x₀)
        (hTj_tw1.symm.trans hTj_tw2)
      exact smul_left_injective ℂ hx₀_ne h1
    have hν_eq_w : ν = w := by
      by_contra hne
      have hc_ne : c ≠ 0 := by
        intro h0
        have hsub0 : w - ν = 0 := by simp [hc, h0]
        exact hne (sub_eq_zero.mp hsub0).symm
      have hw_supp : w ∈ S.toSubMod.wtSupp := by
        by_contra hnot
        have h0 : S.toSubMod.wtProj w = 0 := S.toSubMod.wtProj_eq_zero_of_notMem w hnot
        have hdim1 : Module.finrank ℂ (LinearMap.range (S.toSubMod.wtProj w)) = 1 :=
          (hS_dim w).trans (classicalChar_self hr w hw)
        rw [h0, LinearMap.range_zero, finrank_bot] at hdim1
        omega
      exact SoEvenMod.twistVal_ne_of_dominant_sub hr2 ht0 hS_small hν_supp hw_supp
        hν_dom hw hc_ne hc hval_eq
    subst hν_eq_w
    exact ⟨x₀, hx₀_ne, hx₀_wt⟩
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    have hdim1 : Module.finrank ℂ (LinearMap.range (S.toSubMod.wtProj w)) = 1 :=
      (hS_dim w).trans (classicalChar_self hr w hw)
    have hpos : 0 < Module.finrank ℂ (LinearMap.range (S.toSubMod.wtProj w)) := by omega
    obtain ⟨x, hx_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    obtain ⟨v, _, hv_sum⟩ := hT_dec.1 x.1
    subst hn_eq
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hv_sum
    exact hx_ne (Subtype.ext hv_sum)
  have hn_le1 : n ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    have hjne : j0 ≠ j1 := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only [j0, j1] at hval
      omega
    obtain ⟨x0, hx0_ne, hx0_wt⟩ := hT_hw j0
    obtain ⟨x1, hx1_ne, hx1_wt⟩ := hT_hw j1
    have hmem0 : x0.1 ∈ LinearMap.range (S.toSubMod.wtProj w) :=
      ⟨x0.1, congrArg Subtype.val hx0_wt⟩
    have hmem1 : x1.1 ∈ LinearMap.range (S.toSubMod.wtProj w) :=
      ⟨x1.1, congrArg Subtype.val hx1_wt⟩
    have hdim1 : Module.finrank ℂ (LinearMap.range (S.toSubMod.wtProj w)) = 1 :=
      (hS_dim w).trans (classicalChar_self hr w hw)
    have hlin : ∃ c : ℂ, x1.1 = c • x0.1 := by
      let u0 : LinearMap.range (S.toSubMod.wtProj w) := ⟨x0.1, hmem0⟩
      let u1 : LinearMap.range (S.toSubMod.wtProj w) := ⟨x1.1, hmem1⟩
      have hu0_ne : u0 ≠ 0 := fun h0 ↦
        hx0_ne (Subtype.ext (congrArg (fun z : LinearMap.range (S.toSubMod.wtProj w) ↦ z.1) h0))
      have hspan_top : Submodule.span ℂ ({u0} : Set _) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_singleton hu0_ne, hdim1]
      have hu1_mem : u1 ∈ Submodule.span ℂ ({u0} : Set _) := hspan_top ▸ Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hu1_mem with ⟨c, hc⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    rcases hlin with ⟨c, hc⟩
    let v : Fin n → S.toSubMod.carrier := fun j ↦
      if j = j1 then x1.1 else if j = j0 then (-c) • x0.1 else 0
    have hv_mem : ∀ j, v j ∈ (T j).toSubmodule := by
      intro j
      dsimp only [v]
      split_ifs with h1 h0
      · subst h1; exact x1.2
      · subst h0; exact (T j0).toSubmodule.smul_mem _ x0.2
      · exact (T j).toSubmodule.zero_mem
    have hv_sum : ∑ j : Fin n, v j = 0 := by
      have hsum2 : ∑ j : Fin n, v j = v j1 + v j0 := by
        rw [Finset.sum_eq_add j1 j0 (Ne.symm hjne)]
        · intro j _ ⟨hne1, hne0⟩
          simp [v, hne1, hne0]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum2]
      simp only [v, ↓reduceIte, hjne, hc, neg_smul, add_neg_cancel]
    have hv1_0 := hT_dec.2 v hv_mem hv_sum j1
    simp only [v, ↓reduceIte] at hv1_0
    exact hx1_ne (Subtype.ext hv1_0)
  have hn1 : n = 1 := by omega
  subst hn1
  let e : (T 0).toSubMod ≅ S.toSubMod :=
    SoEvenMod.isoOfBijective (T 0).subtypeHom
      ⟨fun a b hab ↦ Subtype.ext hab, fun y ↦ by
        obtain ⟨v, hv_mem, hv_sum⟩ := hT_dec.1 y
        rw [Fin.sum_univ_one] at hv_sum
        exact ⟨⟨v 0, hv_mem 0⟩, hv_sum.symm⟩⟩
  exact (hT_simp 0).of_iso e

/-! ### Part 2: Tensoring by a Minuscule Rep and Multiplicity-Free Pieri HW Bound -/

/-- Left tensor product of a minuscule generator `G` with a coordinate-level subspace `U` of
`TensorWordIdx L → ℂ`, represented as `{ v | ∀ p : G.idx, (fun l ↦ v (p, l)) ∈ U }`. -/
def tensorMinSub {r : ℕ} (G : MinusculeRep r) {L : List (MinusculeRep r)}
    (U : Submodule ℂ (TensorWordIdx L → ℂ)) :
    Submodule ℂ (TensorWordIdx (G :: L) → ℂ) where
  carrier := { v | ∀ p : G.idx, (fun l ↦ v (p, l)) ∈ U }
  zero_mem' _ := U.zero_mem
  add_mem' ha hb p := U.add_mem (ha p) (hb p)
  smul_mem' c _ ha p := U.smul_mem c (ha p)

lemma mem_tensorMinSub {r : ℕ} (G : MinusculeRep r) {L : List (MinusculeRep r)}
    (U : Submodule ℂ (TensorWordIdx L → ℂ)) (v : TensorWordIdx (G :: L) → ℂ) :
    v ∈ tensorMinSub G U ↔ ∀ p : G.idx, (fun l ↦ v (p, l)) ∈ U :=
  Iff.rfl

private lemma kroneckerMap_apply_slice {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (B : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (v : ι × κ → ℂ) (p : ι) (q : κ) :
    kroneckerMap A B v (p, q) =
      ∑ p' : ι, A (Pi.single p' 1) p * B (fun l ↦ v (p', l)) q := by
  classical
  have hv : v = ∑ x : ι × κ, v x • Pi.single x (1 : ℂ) := by
    funext x; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum, Finset.sum_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  have hslice : (fun l ↦ v (p', l)) = ∑ l' : κ, v (p', l') • Pi.single l' (1 : ℂ) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hslice, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, kroneckerMap_single_apply,
    map_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma opKInvExt_single_apply {r : ℕ} (G : MinusculeRep r) (t : ℝ) (i : Fin r)
    (p p' : G.idx) :
    G.opKInvExt t i (Pi.single p' 1) p =
      if p = p' then qParam t ^ (-soEvenCartanPair r (G.wt p') i) else 0 := by
  have hdef : G.opKInvExt t i =
      ∑ w ∈ G.wtSupp, qParam t ^ (-soEvenCartanPair r w i) • G.wtProj w := rfl
  rw [hdef, LinearMap.sum_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single (G.wt p')]
  · simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, G.wtProj_single, ↓reduceIte,
      Pi.single_apply]
    split_ifs <;> simp
  · intro w _ hw
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, G.wtProj_single,
      ite_eq_right hw.symm, Pi.zero_apply, mul_zero]
  · intro h; exact (h (Finset.mem_image_of_mem G.wt (Finset.mem_univ p'))).elim

private lemma opKExt_single_apply {r : ℕ} (G : MinusculeRep r) (t : ℝ) (i : Fin r)
    (p p' : G.idx) :
    G.opKExt t i (Pi.single p' 1) p =
      if p = p' then qParam t ^ (soEvenCartanPair r (G.wt p') i) else 0 := by
  have hdef : G.opKExt t i =
      ∑ w ∈ G.wtSupp, qParam t ^ (soEvenCartanPair r w i) • G.wtProj w := rfl
  rw [hdef, LinearMap.sum_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single (G.wt p')]
  · simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, G.wtProj_single, ↓reduceIte,
      Pi.single_apply]
    split_ifs <;> simp
  · intro w _ hw
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, G.wtProj_single,
      ite_eq_right hw.symm, Pi.zero_apply, mul_zero]
  · intro h; exact (h (Finset.mem_image_of_mem G.wt (Finset.mem_univ p'))).elim

private lemma tensorWordOpEExt_cons_eq {r : ℕ} (G : MinusculeRep r) (L : List (MinusculeRep r))
    (t : ℝ) (i : Fin r) :
    tensorWordOpEExt (G :: L) t i =
      kroneckerMap (G.opE i) (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) +
        kroneckerMap (G.opKInvExt t i) (tensorWordOpEExt L t i) :=
  rfl

private lemma tensorWordOpFExt_cons_eq {r : ℕ} (G : MinusculeRep r) (L : List (MinusculeRep r))
    (t : ℝ) (i : Fin r) :
    tensorWordOpFExt (G :: L) t i =
      kroneckerMap (G.opF i) (tensorWordOpKExt L t i) +
        kroneckerMap (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _) (tensorWordOpFExt L t i) :=
  rfl

lemma tensorWordOpKExt_mem_of_isWordSubmodAt {r : ℕ} {L : List (MinusculeRep r)} {t : ℝ}
    {U : Submodule ℂ (TensorWordIdx L → ℂ)} (hU : isWordSubmodAt L t U)
    (i : Fin r) {v : TensorWordIdx L → ℂ} (hv : v ∈ U) :
    tensorWordOpKExt L t i v ∈ U := by
  have hsum : ∀ u : TensorWordIdx L → ℂ,
      tensorWordOpKExt L t i u =
        ∑ μ ∈ Finset.univ.image (tensorWordWt L),
          qParam t ^ (soEvenCartanPair r μ i) • tensorWordWtProj L μ u := by
    intro u
    ext p
    have hu : u = ∑ q : TensorWordIdx L, u q • Pi.single q (1 : ℂ) := by
      funext q; simp [Finset.sum_apply, Pi.single_apply]
    have hK_single : ∀ q : TensorWordIdx L,
        tensorWordOpKExt L t i (Pi.single q 1) =
          qParam t ^ (soEvenCartanPair r (tensorWordWt L q) i) • Pi.single q 1 := by
      clear u hu p v hv hU U
      induction L with
      | nil =>
        intro q
        have h0 : tensorWordWt ([] : List (MinusculeRep r)) q = 0 := rfl
        have hk0 : tensorWordOpKExt ([] : List (MinusculeRep r)) t i = LinearMap.id := rfl
        rw [h0, hk0, soEvenCartanPair_zero, zpow_zero, one_smul, LinearMap.id_apply]
      | cons H L ih =>
        rintro ⟨h, l⟩
        have hk : tensorWordOpKExt (H :: L) t i =
            kroneckerMap (H.opKExt t i) (tensorWordOpKExt L t i) := rfl
        have hwt : tensorWordWt (H :: L) (h, l) = H.wt h + tensorWordWt L l := rfl
        funext ⟨h', l'⟩
        rw [hk, kroneckerMap_single_apply, opKExt_single_apply, ih l, Pi.smul_apply, smul_eq_mul,
          hwt, soEvenCartanPair_add, zpow_add₀ (qParam_ne_zero t), Pi.smul_apply, smul_eq_mul]
        by_cases heq : (h', l') = (h, l)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
        · have hne : h' ≠ h ∨ l' ≠ l := by
            by_contra hboth; push Not at hboth; exact heq (Prod.ext hboth.1 hboth.2)
          rcases hne with h1 | h2
          · simp [h1, heq]
          · simp [h2, heq]
    conv_lhs => rw [hu, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single p]
    · rw [map_smul, Pi.smul_apply, smul_eq_mul, hK_single p, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, mul_one, Finset.sum_apply, Finset.sum_eq_single (tensorWordWt L p)]
      · simp [tensorWordWtProj_apply, mul_comm]
      · intro μ _ hμ
        simp [tensorWordWtProj_apply, Ne.symm hμ]
      · intro h; exact (h (Finset.mem_image_of_mem _ (Finset.mem_univ p))).elim
    · intro q _ hqp
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hK_single q, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Ne.symm hqp), mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ p)).elim
  rw [hsum v]
  exact Submodule.sum_mem U fun μ _ ↦ U.smul_mem _ (hU.1 μ v hv)

lemma isWordSubmodAt_tensorMinSub {r : ℕ} (G : MinusculeRep r) {L : List (MinusculeRep r)}
    {t : ℝ} {U : Submodule ℂ (TensorWordIdx L → ℂ)} (hU : isWordSubmodAt L t U) :
    isWordSubmodAt (G :: L) t (tensorMinSub G U) := by
  refine ⟨fun μ v hv p ↦ ?_, fun i v hv p ↦ ?_, fun i v hv p ↦ ?_⟩
  · have hslice : (fun l ↦ tensorWordWtProj (G :: L) μ v (p, l)) =
        tensorWordWtProj L (μ - G.wt p) (fun l ↦ v (p, l)) := by
      funext l
      rw [tensorWordWtProj_apply (G :: L) μ v (p, l), tensorWordWtProj_apply]
      have hiff : tensorWordWt (G :: L) (p, l) = μ ↔ tensorWordWt L l = μ - G.wt p := by
        change G.wt p + tensorWordWt L l = μ ↔ tensorWordWt L l = μ - G.wt p
        exact ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by rw [h, add_sub_cancel]⟩
      simp only [hiff]
    rw [hslice]
    exact hU.1 (μ - G.wt p) _ (hv p)
  · have hslice : (fun l ↦ tensorWordOpEExt (G :: L) t i v (p, l)) =
        (∑ p' : G.idx, G.opE i (Pi.single p' 1) p • (fun l ↦ v (p', l))) +
          qParam t ^ (-soEvenCartanPair r (G.wt p) i) •
            tensorWordOpEExt L t i (fun l ↦ v (p, l)) := by
      funext l
      rw [tensorWordOpEExt_cons_eq, LinearMap.add_apply, Pi.add_apply,
        kroneckerMap_apply_slice, kroneckerMap_apply_slice]
      simp only [LinearMap.id_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      rw [Finset.sum_eq_single p]
      · simp [opKInvExt_single_apply]
      · intro p' _ hp'; simp [opKInvExt_single_apply, Ne.symm hp']
      · intro h; exact (h (Finset.mem_univ p)).elim
    rw [hslice]
    exact U.add_mem (Submodule.sum_mem U fun p' _ ↦ U.smul_mem _ (hv p'))
      (U.smul_mem _ (hU.2.1 i _ (hv p)))
  · have hslice : (fun l ↦ tensorWordOpFExt (G :: L) t i v (p, l)) =
        (∑ p' : G.idx, G.opF i (Pi.single p' 1) p •
          tensorWordOpKExt L t i (fun l ↦ v (p', l))) +
          tensorWordOpFExt L t i (fun l ↦ v (p, l)) := by
      funext l
      rw [tensorWordOpFExt_cons_eq, LinearMap.add_apply, Pi.add_apply,
        kroneckerMap_apply_slice, kroneckerMap_apply_slice]
      simp only [LinearMap.id_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hp'; simp [Pi.single_eq_of_ne (Ne.symm hp')]
      · intro h; exact (h (Finset.mem_univ p)).elim
    rw [hslice]
    exact U.add_mem
      (Submodule.sum_mem U fun p' _ ↦ U.smul_mem _
        (tensorWordOpKExt_mem_of_isWordSubmodAt hU i (hv p')))
      (hU.2.2 i _ (hv p))

lemma tensorMinSub_wtSpace_finrank {r : ℕ} (G : MinusculeRep r) {L : List (MinusculeRep r)}
    (U : Submodule ℂ (TensorWordIdx L → ℂ)) (μ : SoEvenWt r) :
    Module.finrank ℂ (tensorMinSub G U ⊓ LinearMap.range (tensorWordWtProj (G :: L) μ) :
        Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) =
      ∑ p : G.idx, Module.finrank ℂ
        (U ⊓ LinearMap.range (tensorWordWtProj L (μ - G.wt p)) :
          Submodule ℂ (TensorWordIdx L → ℂ)) := by
  have hwt_iff : ∀ v : TensorWordIdx (G :: L) → ℂ,
      v ∈ LinearMap.range (tensorWordWtProj (G :: L) μ) ↔
        ∀ p : G.idx, (fun l ↦ v (p, l)) ∈ LinearMap.range (tensorWordWtProj L (μ - G.wt p)) := by
    intro v
    constructor
    · rintro ⟨u, hu⟩ p
      refine ⟨fun l ↦ u (p, l), funext fun l ↦ ?_⟩
      have h1 := congrFun hu (p, l)
      rw [tensorWordWtProj_apply (G :: L) μ u (p, l)] at h1
      rw [tensorWordWtProj_apply]
      have hiff : tensorWordWt (G :: L) (p, l) = μ ↔ tensorWordWt L l = μ - G.wt p := by
        change G.wt p + tensorWordWt L l = μ ↔ tensorWordWt L l = μ - G.wt p
        exact ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by rw [h, add_sub_cancel]⟩
      simpa only [hiff] using h1
    · intro h
      refine ⟨v, funext fun ⟨p, l⟩ ↦ ?_⟩
      rcases h p with ⟨u, hu⟩
      have h1 := congrFun hu l
      rw [tensorWordWtProj_apply (G :: L) μ v (p, l)]
      rw [tensorWordWtProj_apply] at h1
      have hiff : tensorWordWt (G :: L) (p, l) = μ ↔ tensorWordWt L l = μ - G.wt p := by
        change G.wt p + tensorWordWt L l = μ ↔ tensorWordWt L l = μ - G.wt p
        exact ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by rw [h, add_sub_cancel]⟩
      simp only [hiff]
      split_ifs with hl
      · rfl
      · rw [ite_eq_right hl] at h1
        exact h1
  let e : (tensorMinSub G U ⊓ LinearMap.range (tensorWordWtProj (G :: L) μ) :
        Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) ≃ₗ[ℂ]
      (∀ p : G.idx, (U ⊓ LinearMap.range (tensorWordWtProj L (μ - G.wt p)) :
        Submodule ℂ (TensorWordIdx L → ℂ))) :=
    { toFun := fun v p ↦ ⟨fun l ↦ v.1 (p, l), v.2.1 p, (hwt_iff v.1).mp v.2.2 p⟩
      invFun := fun f ↦
        ⟨fun x ↦ (f x.1).1 x.2, fun p ↦ (f p).2.1, (hwt_iff _).mpr fun p ↦ (f p).2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

lemma tensorMinSub_range_kronecker {r : ℕ} (G : MinusculeRep r) {L : List (MinusculeRep r)}
    (P : (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)) (hP : P ∘ₗ P = P) :
    tensorMinSub G (LinearMap.range P) =
      LinearMap.range (kroneckerMap (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _) P) := by
  ext v
  have hkron_slice : ∀ (u : TensorWordIdx (G :: L) → ℂ) (p : G.idx),
      (fun l ↦ kroneckerMap (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _) P u (p, l)) =
        P (fun l ↦ u (p, l)) := by
    intro u p; funext l
    rw [kroneckerMap_apply_slice, Finset.sum_eq_single p]
    · simp
    · intro p' _ hp'; simp [Pi.single_eq_of_ne (Ne.symm hp')]
    · intro h; exact (h (Finset.mem_univ p)).elim
  constructor
  · intro hv
    refine ⟨v, funext fun ⟨p, l⟩ ↦ ?_⟩
    rw [congrFun (hkron_slice v p) l]
    rcases hv p with ⟨u, hu⟩
    have hPu : P (P u) = P u := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f u) hP
    rw [← hu]
    exact (congrFun hPu l).trans (congrFun hu l)
  · rintro ⟨u, rfl⟩ p
    exact ⟨fun l ↦ u (p, l), (hkron_slice u p).symm⟩

/-- Multiplicity-free Pieri highest-weight bound: if `U` is a simple coordinate-level submodule
of highest weight `w` (with highest-weight vector `v₀`), then every nonzero highest-weight vector
`v ∈ tensorMinSub G U` of weight `ν` satisfies `ν = w + G.wt p₀` for a unique `p₀ : G.idx` and its
`p₀`-slice is a nonzero scalar multiple of `v₀`. -/
theorem pieri_hw_slice {r : ℕ} (hr : 2 ≤ r) (G : MinusculeRep r) {L : List (MinusculeRep r)}
    {t : ℝ} (U : Submodule ℂ (TensorWordIdx L → ℂ))
    {w : SoEvenWt r} {v₀ : TensorWordIdx L → ℂ}
    (hspan : ∀ y ∈ U, tensorWordWtProj L w y = y → ∃ c : ℂ, y = c • v₀)
    (huniq : ∀ μ : SoEvenWt r, μ ≠ w → ∀ y ∈ U, tensorWordWtProj L μ y = y →
      (∀ i : Fin r, tensorWordOpEExt L t i y = 0) → y = 0)
    {ν : SoEvenWt r} {v : TensorWordIdx (G :: L) → ℂ}
    (hvU : v ∈ tensorMinSub G U) (hv0 : v ≠ 0)
    (hv_wt : tensorWordWtProj (G :: L) ν v = v)
    (hv_E : ∀ i : Fin r, tensorWordOpEExt (G :: L) t i v = 0) :
    ∃ (p₀ : G.idx) (c : ℂ), ν = w + G.wt p₀ ∧ c ≠ 0 ∧ (fun l ↦ v (p₀, l)) ≠ 0 ∧
      (fun l ↦ v (p₀, l)) = c • v₀ := by
  classical
  let S : Finset G.idx := Finset.univ.filter fun p ↦ (fun l ↦ v (p, l)) ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    apply hv0
    funext ⟨p, l⟩
    have hp : p ∉ S := hnot ▸ Finset.notMem_empty p
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    exact congrFun hp l
  obtain ⟨p₀, hp₀S, hp₀_min⟩ :=
    Finset.exists_min_image S (fun p ↦ soEvenInner4 (G.wt p).1 (soEvenFourRho r).1) hS_ne
  have hp₀_ne : (fun l ↦ v (p₀, l)) ≠ 0 := (Finset.mem_filter.mp hp₀S).2
  have hp₀_wt : tensorWordWtProj L (ν - G.wt p₀) (fun l ↦ v (p₀, l)) = (fun l ↦ v (p₀, l)) := by
    funext l
    have h1 := congrFun hv_wt (p₀, l)
    rw [tensorWordWtProj_apply (G :: L) ν v (p₀, l)] at h1
    rw [tensorWordWtProj_apply]
    have hiff : tensorWordWt (G :: L) (p₀, l) = ν ↔ tensorWordWt L l = ν - G.wt p₀ := by
      change G.wt p₀ + tensorWordWt L l = ν ↔ tensorWordWt L l = ν - G.wt p₀
      exact ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by rw [h, add_sub_cancel]⟩
    simpa only [hiff] using h1
  have hp₀_E : ∀ i : Fin r, tensorWordOpEExt L t i (fun l ↦ v (p₀, l)) = 0 := by
    intro i
    funext l
    have hEi := congrFun (hv_E i) (p₀, l)
    rw [tensorWordOpEExt_cons_eq, LinearMap.add_apply, Pi.add_apply,
      kroneckerMap_apply_slice, kroneckerMap_apply_slice] at hEi
    have hfirst : (∑ p' : G.idx,
        G.opE i (Pi.single p' 1) p₀ *
          (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) (fun l' ↦ v (p', l')) l) = 0 := by
      refine Finset.sum_eq_zero fun p' _ ↦ ?_
      have hdef : G.opE i = partialStepOp (G.eStep i) := rfl
      rw [hdef, partialStepOp_single_apply]
      split_ifs with hstep
      · have hlt : soEvenInner4 (G.wt p').1 (soEvenFourRho r).1 <
            soEvenInner4 (G.wt p₀).1 (soEvenFourRho r).1 := by
          have hw := G.eStep_wt i p' p₀ hstep
          have hrt : soEvenInner4 (soEvenSimpleRoot r i).1 (soEvenFourRho r).1 = 8 := by
            rw [soEvenInner4_comm, soEvenInner4_simpleRoot hr, soEvenCartanPair_fourRho hr]
            norm_num
          rw [hw, AddSubgroup.coe_add, soEvenInner4_add_left, hrt]
          omega
        have hp'0 : (fun l' ↦ v (p', l')) = 0 := by
          by_contra hne
          have hmem : p' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p', hne⟩
          have hle := hp₀_min p' hmem
          omega
        simp [congrFun hp'0 l]
      · simp
    have hsecond : (∑ p' : G.idx,
        G.opKInvExt t i (Pi.single p' 1) p₀ *
          tensorWordOpEExt L t i (fun l' ↦ v (p', l')) l) =
        qParam t ^ (-soEvenCartanPair r (G.wt p₀) i) *
          tensorWordOpEExt L t i (fun l' ↦ v (p₀, l')) l := by
      rw [Finset.sum_eq_single p₀]
      · simp [opKInvExt_single_apply]
      · intro p' _ hp'; simp [opKInvExt_single_apply, Ne.symm hp']
      · intro h; exact (h (Finset.mem_univ p₀)).elim
    rw [hfirst, hsecond, zero_add] at hEi
    exact (mul_eq_zero.mp hEi).resolve_left (zpow_ne_zero _ (qParam_ne_zero t))
  have hwt_eq : ν - G.wt p₀ = w := by
    by_contra hne
    exact hp₀_ne (huniq (ν - G.wt p₀) hne _ (hvU p₀) hp₀_wt hp₀_E)
  have hν_eq : ν = w + G.wt p₀ := by
    rw [← hwt_eq, sub_add_cancel]
  rw [hwt_eq] at hp₀_wt
  obtain ⟨c, hc⟩ := hspan _ (hvU p₀) hp₀_wt
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc; exact hp₀_ne hc
  exact ⟨p₀, c, hν_eq, hc_ne, hp₀_ne, hc⟩

/-- Uniqueness of highest-weight vectors of a given weight `ν` in `tensorMinSub G U`:
any two highest-weight vectors of the same weight `ν` are collinear. -/
theorem pieri_hw_collinear {r : ℕ} (hr : 2 ≤ r) (G : MinusculeRep r) {L : List (MinusculeRep r)}
    {t : ℝ} (U : Submodule ℂ (TensorWordIdx L → ℂ))
    {w : SoEvenWt r} {v₀ : TensorWordIdx L → ℂ}
    (hspan : ∀ y ∈ U, tensorWordWtProj L w y = y → ∃ c : ℂ, y = c • v₀)
    (huniq : ∀ μ : SoEvenWt r, μ ≠ w → ∀ y ∈ U, tensorWordWtProj L μ y = y →
      (∀ i : Fin r, tensorWordOpEExt L t i y = 0) → y = 0)
    {ν : SoEvenWt r} {v₁ v₂ : TensorWordIdx (G :: L) → ℂ}
    (hv₁U : v₁ ∈ tensorMinSub G U) (hv₂U : v₂ ∈ tensorMinSub G U)
    (hv₁0 : v₁ ≠ 0)
    (hv₁_wt : tensorWordWtProj (G :: L) ν v₁ = v₁)
    (hv₂_wt : tensorWordWtProj (G :: L) ν v₂ = v₂)
    (hv₁_E : ∀ i : Fin r, tensorWordOpEExt (G :: L) t i v₁ = 0)
    (hv₂_E : ∀ i : Fin r, tensorWordOpEExt (G :: L) t i v₂ = 0) :
    ∃ a : ℂ, v₂ = a • v₁ := by
  by_cases hv₂0 : v₂ = 0
  · exact ⟨0, by simp [hv₂0]⟩
  obtain ⟨p₁, c₁, hν₁, hc₁, hp₁_ne, hslice₁⟩ :=
    pieri_hw_slice hr G U hspan huniq hv₁U hv₁0 hv₁_wt hv₁_E
  obtain ⟨p₂, c₂, hν₂, _, _, hslice₂⟩ :=
    pieri_hw_slice hr G U hspan huniq hv₂U hv₂0 hv₂_wt hv₂_E
  have hp_eq : p₁ = p₂ := G.wt_inj (add_left_cancel (hν₁.symm.trans hν₂))
  rcases hp_eq with rfl
  refine ⟨c₂ / c₁, ?_⟩
  by_contra hne
  let u : TensorWordIdx (G :: L) → ℂ := v₂ - (c₂ / c₁) • v₁
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hne
  have huU : u ∈ tensorMinSub G U :=
    (tensorMinSub G U).sub_mem hv₂U ((tensorMinSub G U).smul_mem _ hv₁U)
  have hu_wt : tensorWordWtProj (G :: L) ν u = u := by
    simp only [u, map_sub, map_smul, hv₁_wt, hv₂_wt]
  have hu_E : ∀ i : Fin r, tensorWordOpEExt (G :: L) t i u = 0 := fun i ↦ by
    simp only [u, map_sub, map_smul, hv₁_E i, hv₂_E i, smul_zero, sub_self]
  obtain ⟨p₃, c₃, hν₃, hc₃, _, hslice₃⟩ :=
    pieri_hw_slice hr G U hspan huniq huU hu0 hu_wt hu_E
  have hp₃_eq : p₁ = p₃ := G.wt_inj (add_left_cancel (hν₁.symm.trans hν₃))
  rcases hp₃_eq with rfl
  have hslice_u : (fun l ↦ u (p₁, l)) = 0 := by
    funext l
    change v₂ (p₁, l) - (c₂ / c₁) * v₁ (p₁, l) = 0
    have h1 := congrFun hslice₁ l
    have h2 := congrFun hslice₂ l
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    field_simp [hc₁]; ring
  rw [hslice_u] at hslice₃
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; rw [h0, smul_zero] at hslice₁; exact hp₁_ne hslice₁
  exact hc₃ ((smul_eq_zero.mp hslice₃.symm).resolve_right hv₀_ne)

/-! ### Part 3: Compactness Limit Theorem as $t \to 0^+$ -/

private lemma tensorWordWtProj_sum {r : ℕ} (L : List (MinusculeRep r))
    (v : TensorWordIdx L → ℂ) :
    ∑ μ ∈ Finset.univ.image (tensorWordWt L), tensorWordWtProj L μ v = v := by
  funext p
  rw [Finset.sum_apply, Finset.sum_eq_single (tensorWordWt L p)]
  · simp [tensorWordWtProj_apply]
  · intro μ _ hμ; simp [tensorWordWtProj_apply, Ne.symm hμ]
  · intro h; exact (h (Finset.mem_image_of_mem _ (Finset.mem_univ p))).elim

private lemma tensorWordWtProj_eq_zero_of_notMem {r : ℕ} (L : List (MinusculeRep r))
    {μ : SoEvenWt r} (hμ : μ ∉ Finset.univ.image (tensorWordWt L)) :
    tensorWordWtProj L μ = 0 := by
  ext v p
  have hne : tensorWordWt L p ≠ μ := fun h ↦
    hμ (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p))
  simp [tensorWordWtProj_apply, hne]

private lemma tensorWordWtProj_comp_eq {r : ℕ} (L : List (MinusculeRep r))
    (μ₁ μ₂ : SoEvenWt r) (v : TensorWordIdx L → ℂ) :
    tensorWordWtProj L μ₁ (tensorWordWtProj L μ₂ v) =
      if μ₁ = μ₂ then tensorWordWtProj L μ₂ v else 0 := by
  funext p
  rw [tensorWordWtProj_apply, tensorWordWtProj_apply]
  by_cases h12 : μ₁ = μ₂
  · subst h12
    simp only [↓reduceIte, tensorWordWtProj_apply]
    split_ifs <;> rfl
  · rw [ite_eq_right h12, Pi.zero_apply]
    split_ifs with hp1 hp2
    · exact (h12 (hp1.symm.trans hp2)).elim
    · rfl
    · rfl

private lemma mem_range_tensorWordWtProj_iff {r : ℕ} (L : List (MinusculeRep r))
    (μ : SoEvenWt r) (v : TensorWordIdx L → ℂ) :
    v ∈ LinearMap.range (tensorWordWtProj L μ) ↔ tensorWordWtProj L μ v = v := by
  constructor
  · rintro ⟨u, rfl⟩
    simpa only [↓reduceIte] using tensorWordWtProj_comp_eq L μ μ u
  · intro h; exact ⟨v, h⟩

private lemma inner_eq_zero_of_wtProj_ne {r : ℕ} (L : List (MinusculeRep r))
    {μ₁ μ₂ : SoEvenWt r} (hne : μ₁ ≠ μ₂)
    {u v : EuclideanSpace ℂ (TensorWordIdx L)}
    (hu : tensorWordWtProj L μ₁ (WithLp.ofLp u) = WithLp.ofLp u)
    (hv : tensorWordWtProj L μ₂ (WithLp.ofLp v) = WithLp.ofLp v) :
    inner ℂ u v = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases h1 : tensorWordWt L p = μ₁
  · have h2 : tensorWordWt L p ≠ μ₂ := fun h ↦ hne (h1.symm.trans h)
    have hv0 : WithLp.ofLp v p = 0 := by
      have := congrFun hv p
      simpa only [tensorWordWtProj_apply, ite_eq_right h2] using this.symm
    change (WithLp.ofLp v p) * starRingEnd ℂ (WithLp.ofLp u p) = 0
    rw [hv0, zero_mul]
  · have hu0 : WithLp.ofLp u p = 0 := by
      have := congrFun hu p
      simpa only [tensorWordWtProj_apply, ite_eq_right h1] using this.symm
    change (WithLp.ofLp v p) * starRingEnd ℂ (WithLp.ofLp u p) = 0
    rw [hu0, map_zero, mul_zero]

private lemma tendsto_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (h j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_laurentPiFamily_apply {ι κ : Type} [Finite ι] [DecidableEq ι]
    {A : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} (hA : IsLaurentPiFamily A)
    {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    {v : ℕ → (ι → ℂ)} {v₀ : ι → ℂ} (hv : Filter.Tendsto v Filter.atTop (nhds v₀)) :
    Filter.Tendsto (fun k ↦ A (t k) (v k)) Filter.atTop (nhds (A 0 v₀)) := by
  let _ := Fintype.ofFinite ι
  rw [tendsto_pi_nhds]
  intro p
  have hexp : ∀ (s : ℝ) (u : ι → ℂ),
      A s u p = ∑ q : ι, u q * A s (Pi.single q 1) p := by
    intro s u
    have hu : u = ∑ q : ι, u q • Pi.single q (1 : ℂ) := by
      funext r
      rw [Finset.sum_apply, Finset.sum_eq_single r]
      · simp
      · intro q _ hqr; simp [Pi.single_eq_of_ne (Ne.symm hqr)]
      · intro h; exact (h (Finset.mem_univ r)).elim
    conv_lhs => rw [hu, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hfun : (fun k ↦ A (t k) (v k) p) =
      fun k ↦ ∑ q : ι, v k q * A (t k) (Pi.single q 1) p :=
    funext fun k ↦ hexp (t k) (v k)
  rw [hfun, hexp 0 v₀]
  refine tendsto_finset_sum_aux Finset.univ fun q _ ↦ ?_
  have hvq : Filter.Tendsto (fun k ↦ v k q) Filter.atTop (nhds (v₀ q)) :=
    (tendsto_pi_nhds.mp hv) q
  have hAq : Filter.Tendsto (fun k ↦ A (t k) (Pi.single q 1) p) Filter.atTop
      (nhds (A 0 (Pi.single q 1) p)) :=
    ((hA p q).continuous.tendsto 0).comp ht
  exact hvq.mul hAq

private lemma tendsto_diff_div_of_hasDerivAt_zero {f : ℝ → ℂ} {d : ℂ}
    (hf : HasDerivAt f d 0) {t : ℕ → ℝ} (ht_ne : ∀ k, t k ≠ 0)
    (ht_tend : Filter.Tendsto t Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ (f (t k) - f 0) / (t k : ℂ)) Filter.atTop (nhds d) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  have ht_nhds : Filter.Tendsto t Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_tend
      (Filter.Eventually.of_forall fun k ↦ Set.mem_compl_singleton_iff.mpr (ht_ne k))
  have hcomp := hslope.comp ht_nhds
  refine hcomp.congr fun k ↦ ?_
  rw [Function.comp_apply, slope_def_module, sub_zero, Complex.real_smul,
    Complex.ofReal_inv, inv_mul_eq_div]

private lemma twistVal_eq_qZeta_zpow {r : ℕ} (w : SoEvenWt r) (t : ℝ) :
    twistVal r w t = qZeta t ^ soEvenInner4 w.1 (w + soEvenFourRho r).1 :=
  rfl

/-- Compactness limit theorem: if a sequence of $U_q(\mathfrak{so}_{2r})$-invariant subspaces
`U n` at parameters `t n → 0⁺` has constant weight-space dimensions `d μ` with `d ν = 1`, weight
support `≤ ν`, and ribbon twist eigenvalue `twistVal r ν (t n)`, then `d` coincides with the
classical irreducible character `classicalChar r hr ν hν`. -/
theorem limit_submod_char_eq {r : ℕ} (hr : 4 ≤ r) (L : List (MinusculeRep r))
    (ν : SoEvenWt r) (hν : soEvenDominant r ν)
    (t : ℕ → ℝ) (ht_pos : ∀ n, 0 < t n) (ht_tend : Filter.Tendsto t Filter.atTop (nhds 0))
    (U : ℕ → Submodule ℂ (TensorWordIdx L → ℂ))
    (hU_sub : ∀ n, isWordSubmodAt L (t n) (U n))
    (hU_twist : ∀ n, ∀ v ∈ U n, twistWordExt L (t n) v = twistVal r ν (t n) • v)
    (d : SoEvenWt r → ℕ)
    (hd : ∀ n μ, Module.finrank ℂ
      (U n ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) = d μ)
    (hd_top : d ν = 1)
    (hd_supp : ∀ μ, d μ ≠ 0 → ∃ c : Fin r → ℕ, ν - μ = degWt r c) :
    ∀ μ : SoEvenWt r, d μ = classicalChar r hr ν hν μ := by
  classical
  let eL : EuclideanSpace ℂ (TensorWordIdx L) ≃L[ℂ] (TensorWordIdx L → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℂ (fun _ : TensorWordIdx L ↦ ℂ)
  let Swt : Finset (SoEvenWt r) := Finset.univ.image (tensorWordWt L)
  let W : ℕ → Submodule ℂ (EuclideanSpace ℂ (TensorWordIdx L)) :=
    fun n ↦ (U n).comap eL.toLinearMap
  let Wμ : ℕ → SoEvenWt r → Submodule ℂ (EuclideanSpace ℂ (TensorWordIdx L)) := fun n μ ↦
    (U n ⊓ LinearMap.range (tensorWordWtProj L μ)).comap eL.toLinearMap
  have hWμ_finrank : ∀ n μ, Module.finrank ℂ (Wμ n μ) = d μ := by
    intro n μ
    let eSub : Wμ n μ ≃ₗ[ℂ]
        (U n ⊓ LinearMap.range (tensorWordWtProj L μ) :
          Submodule ℂ (TensorWordIdx L → ℂ)) :=
      { toFun := fun v ↦ ⟨eL v.1, v.2⟩
        invFun := fun v ↦ ⟨eL.symm v.1, by
          change eL (eL.symm v.1) ∈ U n ⊓ LinearMap.range (tensorWordWtProj L μ)
          rw [eL.apply_symm_apply]; exact v.2⟩
        left_inv := fun v ↦ Subtype.ext (eL.symm_apply_apply v.1)
        right_inv := fun v ↦ Subtype.ext (eL.apply_symm_apply v.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eL _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eL _ _) }
    exact eSub.finrank_eq.trans (hd n μ)
  let b : ∀ (n : ℕ) (μ : Swt), OrthonormalBasis (Fin (d μ.1)) ℂ (Wμ n μ.1) := fun n μ ↦
    (stdOrthonormalBasis ℂ (Wμ n μ.1)).reindex (finCongr (hWμ_finrank n μ.1))
  let I := Σ μ : Swt, Fin (d μ.1)
  let x : ℕ → I → EuclideanSpace ℂ (TensorWordIdx L) :=
    fun n idx ↦ (b n idx.1 idx.2 : EuclideanSpace ℂ (TensorWordIdx L))
  have hx_mem : ∀ n idx, eL (x n idx) ∈ U n := fun n idx ↦ (b n idx.1 idx.2).2.1
  have hx_wt : ∀ n idx, tensorWordWtProj L idx.1.1 (eL (x n idx)) = eL (x n idx) := fun n idx ↦
    (mem_range_tensorWordWtProj_iff L idx.1.1 _).mp (b n idx.1 idx.2).2.2
  have hx_ortho : ∀ n (i j : I), inner ℂ (x n i) (x n j) = if i = j then 1 else 0 := by
    intro n ⟨μ₁, j₁⟩ ⟨μ₂, j₂⟩
    by_cases hμ : μ₁ = μ₂
    · subst hμ
      have h1 := orthonormal_iff_ite.mp (b n μ₁).orthonormal j₁ j₂
      have hiff : (⟨μ₁, j₁⟩ : I) = ⟨μ₁, j₂⟩ ↔ j₁ = j₂ := by simp
      have hcoe :
          inner ℂ ((b n μ₁ j₁ : Wμ n μ₁.1) : EuclideanSpace ℂ (TensorWordIdx L))
            ((b n μ₁ j₂ : Wμ n μ₁.1) : EuclideanSpace ℂ (TensorWordIdx L)) =
          inner ℂ (b n μ₁ j₁) (b n μ₁ j₂) := rfl
      change inner ℂ ((b n μ₁ j₁ : Wμ n μ₁.1) : EuclideanSpace ℂ (TensorWordIdx L))
        ((b n μ₁ j₂ : Wμ n μ₁.1) : EuclideanSpace ℂ (TensorWordIdx L)) = _
      rw [hcoe]
      simpa only [hiff] using h1
    · have hne : (⟨μ₁, j₁⟩ : I) ≠ ⟨μ₂, j₂⟩ := fun h ↦ hμ (congrArg Sigma.fst h)
      rw [ite_eq_right hne]
      exact inner_eq_zero_of_wtProj_ne L (fun h ↦ hμ (Subtype.ext h))
        (hx_wt n ⟨μ₁, j₁⟩) (hx_wt n ⟨μ₂, j₂⟩)
  have hx_norm : ∀ n idx, ‖x n idx‖ = 1 := fun n idx ↦ (b n idx.1).orthonormal.1 idx.2
  have hx_repr : ∀ n, ∀ v ∈ W n, v = ∑ idx : I, inner ℂ (x n idx) v • x n idx := by
    intro n v hv
    have hv_sum : v = ∑ μ ∈ Swt.attach,
        eL.symm (tensorWordWtProj L μ.1 (eL v)) := by
      apply eL.injective
      rw [map_sum]
      simp_rw [eL.apply_symm_apply]
      rw [Finset.sum_attach Swt (fun μ ↦ tensorWordWtProj L μ (eL v))]
      exact (tensorWordWtProj_sum L (eL v)).symm
    conv_lhs => rw [hv_sum]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    let vμ : Wμ n μ.1 := ⟨eL.symm (tensorWordWtProj L μ.1 (eL v)), by
      refine ⟨?_, ?_⟩
      · simpa [W] using (hU_sub n).1 μ.1 (eL v) hv
      · simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
          eL.apply_symm_apply]
        exact ⟨eL v, rfl⟩⟩
    have hbrep : eL.symm (tensorWordWtProj L μ.1 (eL v)) =
        ∑ j : Fin (d μ.1),
          inner ℂ (x n ⟨μ, j⟩) (vμ : EuclideanSpace ℂ (TensorWordIdx L)) • x n ⟨μ, j⟩ := by
      have h0 := (b n μ).sum_repr' vμ
      have h1 := congrArg (Submodule.subtype (Wμ n μ.1)) h0
      simp only [map_sum, map_smul, Submodule.coe_subtype] at h1
      exact h1.symm
    rw [hbrep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    conv_rhs => rw [hv_sum]
    rw [inner_sum, Finset.sum_eq_single μ]
    · intro μ' _ hμ'
      refine inner_eq_zero_of_wtProj_ne L (fun h ↦ hμ' (Subtype.ext h.symm))
        (hx_wt n ⟨μ, j⟩) ?_
      change tensorWordWtProj L μ'.1 (eL (eL.symm (tensorWordWtProj L μ'.1 (eL v)))) =
        eL (eL.symm (tensorWordWtProj L μ'.1 (eL v)))
      rw [eL.apply_symm_apply]
      simpa only [↓reduceIte] using tensorWordWtProj_comp_eq L μ'.1 μ'.1 (eL v)
    · intro h; exact (h (Finset.mem_attach Swt μ)).elim
  have hK : IsCompact
      (Set.pi Set.univ fun _ : I ↦ Metric.sphere (0 : EuclideanSpace ℂ (TensorWordIdx L)) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : EuclideanSpace ℂ (TensorWordIdx L)) 1
  have hx_in : ∀ n, x n ∈ Set.pi Set.univ fun _ : I ↦
      Metric.sphere (0 : EuclideanSpace ℂ (TensorWordIdx L)) 1 := by
    intro n idx _
    rw [Metric.mem_sphere, dist_zero_right, hx_norm n idx]
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hx_in
  have hy_tend : ∀ idx : I, Filter.Tendsto (fun k ↦ x (φ k) idx) Filter.atTop (nhds (y idx)) :=
    fun idx ↦ (tendsto_pi_nhds.mp hφ_tend) idx
  have ht'_tend : Filter.Tendsto (fun k ↦ t (φ k)) Filter.atTop (nhds 0) :=
    ht_tend.comp hφ_mono.tendsto_atTop
  have hy_ortho : ∀ i j : I, inner ℂ (y i) (y j) = if i = j then 1 else 0 := by
    intro i j
    have ht1 : Filter.Tendsto (fun k ↦ inner ℂ (x (φ k) i) (x (φ k) j))
        Filter.atTop (nhds (inner ℂ (y i) (y j))) :=
      (hy_tend i).inner (hy_tend j)
    have ht2 : Filter.Tendsto (fun k ↦ inner ℂ (x (φ k) i) (x (φ k) j))
        Filter.atTop (nhds (if i = j then (1 : ℂ) else 0)) := by
      simp_rw [hx_ortho]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  have hy_wt : ∀ idx : I, tensorWordWtProj L idx.1.1 (eL (y idx)) = eL (y idx) := by
    intro idx
    have hcont : Continuous
        (fun u : EuclideanSpace ℂ (TensorWordIdx L) ↦ tensorWordWtProj L idx.1.1 (eL u)) :=
      ((tensorWordWtProj L idx.1.1).continuous_of_finiteDimensional).comp eL.continuous
    have ht1 := (hcont.tendsto (y idx)).comp (hy_tend idx)
    have ht2 : Filter.Tendsto (fun k ↦ tensorWordWtProj L idx.1.1 (eL (x (φ k) idx)))
        Filter.atTop (nhds (eL (y idx))) := by
      simp_rw [hx_wt]
      exact (eL.continuous.tendsto (y idx)).comp (hy_tend idx)
    exact tendsto_nhds_unique ht1 ht2
  let Ulim : Submodule ℂ (TensorWordIdx L → ℂ) :=
    Submodule.span ℂ (Set.range fun idx : I ↦ eL (y idx))
  have hy_li : LinearIndependent ℂ (fun idx : I ↦ eL (y idx)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : ∑ j : I, g j • y j = 0 := by
      apply eL.injective
      rw [map_sum, map_zero]
      simpa only [map_smul] using hg
    have h1 := congrArg (fun u : EuclideanSpace ℂ (TensorWordIdx L) ↦ inner ℂ (y i) u) h0
    rw [inner_zero_right, inner_sum, Finset.sum_eq_single i] at h1
    · simp only [inner_smul_right, hy_ortho i i, ↓reduceIte, mul_one] at h1
      exact h1
    · intro j _ hji
      rw [inner_smul_right, hy_ortho i j, ite_eq_right (Ne.symm hji), mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hUlim_dim : ∀ μ : SoEvenWt r,
      Module.finrank ℂ (Ulim ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) = d μ := by
    intro μ
    by_cases hμ : μ ∈ Swt
    · let μ' : Swt := ⟨μ, hμ⟩
      have hspan_eq : (Ulim ⊓ LinearMap.range (tensorWordWtProj L μ) :
          Submodule ℂ (TensorWordIdx L → ℂ)) =
          Submodule.span ℂ (Set.range fun j : Fin (d μ) ↦ eL (y ⟨μ', j⟩)) := by
        apply le_antisymm
        · intro v ⟨hvU, hvW⟩
          rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hvU with ⟨c, rfl⟩
          rw [Finsupp.sum_fintype c (fun i a ↦ a • eL (y i)) (fun _ ↦ zero_smul _ _)] at hvW ⊢
          have hproj := (mem_range_tensorWordWtProj_iff L μ _).mp hvW
          rw [← hproj, map_sum, Fintype.sum_sigma]
          refine Submodule.sum_mem _ fun μ₁ _ ↦ ?_
          by_cases h1 : μ₁ = μ'
          · subst h1
            refine Submodule.sum_mem _ fun j _ ↦ ?_
            rw [map_smul, hy_wt ⟨μ', j⟩]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          · have hzero : ∑ j : Fin (d μ₁.1),
                tensorWordWtProj L μ (c ⟨μ₁, j⟩ • eL (y ⟨μ₁, j⟩)) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [map_smul, ← hy_wt ⟨μ₁, j⟩, tensorWordWtProj_comp_eq,
                ite_eq_right (fun h ↦ h1 (Subtype.ext h.symm)), smul_zero]
            rw [hzero]
            exact Submodule.zero_mem _
        · rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact ⟨Submodule.subset_span ⟨⟨μ', j⟩, rfl⟩,
            (mem_range_tensorWordWtProj_iff L μ _).mpr (hy_wt ⟨μ', j⟩)⟩
      rw [hspan_eq]
      have hli_μ : LinearIndependent ℂ (fun j : Fin (d μ) ↦ eL (y ⟨μ', j⟩)) :=
        hy_li.comp (fun j : Fin (d μ) ↦ (⟨μ', j⟩ : I)) fun j₁ j₂ h ↦
          eq_of_heq (Sigma.mk.inj h).2
      rw [finrank_span_eq_card hli_μ, Fintype.card_fin]
    · have h0 : tensorWordWtProj L μ = 0 := tensorWordWtProj_eq_zero_of_notMem L hμ
      have hd0 : d μ = 0 := by
        rw [← hd 0 μ, h0, LinearMap.range_zero, inf_bot_eq, finrank_bot]
      rw [h0, LinearMap.range_zero, inf_bot_eq, finrank_bot, hd0]
  have hlim_inv : ∀ (A : ℝ → (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)),
      IsLaurentPiFamily A →
      (∀ k, ∀ v ∈ U (φ k), A (t (φ k)) v ∈ U (φ k)) →
      ∀ v ∈ Ulim, A 0 v ∈ Ulim := by
    intro A hA hA_mem v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨idx₀, rfl⟩
      let w : ℕ → EuclideanSpace ℂ (TensorWordIdx L) :=
        fun k ↦ eL.symm (A (t (φ k)) (eL (x (φ k) idx₀)))
      let w₀ : EuclideanSpace ℂ (TensorWordIdx L) := eL.symm (A 0 (eL (y idx₀)))
      have hw_tend : Filter.Tendsto w Filter.atTop (nhds w₀) := by
        have h1 := tendsto_laurentPiFamily_apply hA ht'_tend
          ((eL.continuous.tendsto (y idx₀)).comp (hy_tend idx₀))
        exact (eL.symm.continuous.tendsto (A 0 (eL (y idx₀)))).comp h1
      have hw_repr : ∀ k, w k = ∑ idx : I, inner ℂ (x (φ k) idx) (w k) • x (φ k) idx := by
        intro k
        refine hx_repr (φ k) (w k) ?_
        simpa [W, w] using hA_mem k _ (hx_mem (φ k) idx₀)
      have hrhs_tend : Filter.Tendsto
          (fun k ↦ ∑ idx : I, inner ℂ (x (φ k) idx) (w k) • x (φ k) idx)
          Filter.atTop (nhds (∑ idx : I, inner ℂ (y idx) w₀ • y idx)) :=
        tendsto_finset_sum_aux Finset.univ fun idx _ ↦
          ((hy_tend idx).inner hw_tend).smul (hy_tend idx)
      have hw0_eq : w₀ = ∑ idx : I, inner ℂ (y idx) w₀ • y idx :=
        tendsto_nhds_unique hw_tend (by simpa only [← hw_repr] using hrhs_tend)
      have hA0 : A 0 (eL (y idx₀)) = ∑ idx : I, inner ℂ (y idx) w₀ • eL (y idx) := by
        simpa only [w₀, eL.apply_symm_apply, map_sum, map_smul] using congrArg eL hw0_eq
      rw [hA0]
      exact Submodule.sum_mem _ fun idx _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
    · simp only [map_zero, Submodule.zero_mem]
    · intro a b _ _ ha hb; rw [map_add]; exact Ulim.add_mem ha hb
    · intro c a _ ha; rw [map_smul]; exact Ulim.smul_mem c ha
  have hE : ∀ i : Fin r, ∀ v ∈ Ulim, tensorWordClOpE L i v ∈ Ulim := fun i ↦
    hlim_inv (fun s ↦ tensorWordOpEExt L s i) (isLaurentPiFamily_tensorWordOpEExt L i)
      (fun k v hv ↦ (hU_sub (φ k)).2.1 i v hv)
  have hF : ∀ i : Fin r, ∀ v ∈ Ulim, tensorWordClOpF L i v ∈ Ulim := fun i ↦
    hlim_inv (fun s ↦ tensorWordOpFExt L s i) (isLaurentPiFamily_tensorWordOpFExt L i)
      (fun k v hv ↦ (hU_sub (φ k)).2.2 i v hv)
  have htwist : ∀ v ∈ Ulim,
      twistDerivOp L v = (soEvenInner4 ν.1 (ν + soEvenFourRho r).1 : ℂ) • v := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨idx₀, rfl⟩
      funext p
      have hL_tend : Filter.Tendsto
          (fun k ↦ (twistWordExt L (t (φ k)) (eL (x (φ k) idx₀)) p - eL (x (φ k) idx₀) p) /
            (t (φ k) : ℂ))
          Filter.atTop (nhds (entryDeriv (twistWordExt L) 0 (eL (y idx₀)) p)) := by
        have hstep : ∀ k, (twistWordExt L (t (φ k)) (eL (x (φ k) idx₀)) p -
              eL (x (φ k) idx₀) p) / (t (φ k) : ℂ) =
            ∑ q : TensorWordIdx L,
              ((twistWordExt L (t (φ k)) (Pi.single q 1) p -
                twistWordExt L 0 (Pi.single q 1) p) / (t (φ k) : ℂ)) *
              eL (x (φ k) idx₀) q := by
          intro k
          have hu : eL (x (φ k) idx₀) =
              ∑ q : TensorWordIdx L, eL (x (φ k) idx₀) q • Pi.single q (1 : ℂ) := by
            funext q; simp [Finset.sum_apply, Pi.single_apply]
          have h0 : eL (x (φ k) idx₀) p = twistWordExt L 0 (eL (x (φ k) idx₀)) p := by
            rw [twistWordExt_zero, LinearMap.id_apply]
          rw [h0]
          conv_lhs => rw [hu, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply,
            ← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]
          ring
        have hlim_eq : entryDeriv (twistWordExt L) 0 (eL (y idx₀)) p =
            ∑ q : TensorWordIdx L,
              entryDeriv (twistWordExt L) 0 (Pi.single q 1) p * eL (y idx₀) q := by
          have hu : eL (y idx₀) =
              ∑ q : TensorWordIdx L, eL (y idx₀) q • Pi.single q (1 : ℂ) := by
            funext q; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hu, map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        simp_rw [hstep, hlim_eq]
        refine tendsto_finset_sum_aux Finset.univ fun q _ ↦ ?_
        have hdiff := (isLaurentPiFamily_twistWordExt L p q).differentiable 0
        have hderiv : HasDerivAt (fun s ↦ twistWordExt L s (Pi.single q 1) p)
            (entryDeriv (twistWordExt L) 0 (Pi.single q 1) p) 0 := by
          rw [entryDeriv_single_apply]
          exact hdiff.hasDerivAt
        have hq1 := tendsto_diff_div_of_hasDerivAt_zero hderiv
          (fun k ↦ ne_of_gt (ht_pos (φ k))) ht'_tend
        have hq2 := (tendsto_pi_nhds.mp ((eL.continuous.tendsto (y idx₀)).comp (hy_tend idx₀))) q
        exact hq1.mul hq2
      have hR_tend : Filter.Tendsto
          (fun k ↦ (twistWordExt L (t (φ k)) (eL (x (φ k) idx₀)) p - eL (x (φ k) idx₀) p) /
            (t (φ k) : ℂ))
          Filter.atTop
          (nhds ((((soEvenInner4 ν.1 (ν + soEvenFourRho r).1 : ℤ) : ℂ) *
              Real.pi * Complex.I / 4) * eL (y idx₀) p)) := by
        have hstep : ∀ k, (twistWordExt L (t (φ k)) (eL (x (φ k) idx₀)) p -
              eL (x (φ k) idx₀) p) / (t (φ k) : ℂ) =
            ((twistVal r ν (t (φ k)) - twistVal r ν 0) / (t (φ k) : ℂ)) *
              eL (x (φ k) idx₀) p := by
          intro k
          have htw := congrFun (hU_twist (φ k) _ (hx_mem (φ k) idx₀)) p
          simp only [Pi.smul_apply, smul_eq_mul] at htw
          have htw0 : twistVal r ν 0 = 1 := by
            rw [twistVal_eq_qZeta_zpow, qZeta_zero, one_zpow]
          rw [htw, htw0]
          ring
        simp_rw [hstep]
        have hderiv : HasDerivAt (twistVal r ν)
            (((soEvenInner4 ν.1 (ν + soEvenFourRho r).1 : ℤ) : ℂ) *
              Real.pi * Complex.I / 4) 0 := by
          have h1 := hasDerivAt_qZeta_zpow (soEvenInner4 ν.1 (ν + soEvenFourRho r).1) 0
          rw [qZeta_zero, one_zpow, mul_one] at h1
          exact h1
        have h1 := tendsto_diff_div_of_hasDerivAt_zero hderiv
          (fun k ↦ ne_of_gt (ht_pos (φ k))) ht'_tend
        have h2 := (tendsto_pi_nhds.mp ((eL.continuous.tendsto (y idx₀)).comp (hy_tend idx₀))) p
        exact h1.mul h2
      have heq := tendsto_nhds_unique hL_tend hR_tend
      rw [twistDerivOp_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, heq,
        Pi.smul_apply, smul_eq_mul]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      field_simp [hpi, hI]
    · simp only [map_zero, smul_zero]
    · intro a b _ _ ha hb; rw [map_add, smul_add, ha, hb]
    · intro c a _ ha; rw [map_smul, ha, smul_comm]
  have hdim_top : Module.finrank ℂ (Ulim ⊓ LinearMap.range (tensorWordWtProj L ν) :
      Submodule ℂ (TensorWordIdx L → ℂ)) = 1 :=
    (hUlim_dim ν).trans hd_top
  have hsupp : ∀ μ : SoEvenWt r,
      (Ulim ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) ≠ ⊥ →
      ∃ c : Fin r → ℕ, ν - μ = degWt r c := by
    intro μ hne
    have hpos : 0 < d μ := by
      rw [← hUlim_dim μ]
      obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨b, hb⟩, fun h ↦ hb0 (congrArg Subtype.val h)⟩
    exact hd_supp μ (Nat.ne_of_gt hpos)
  intro μ
  rw [← hUlim_dim μ]
  exact classical_submod_char_eq_of_twistDerivOp_smul hr L Ulim ν hν hE hF hdim_top hsupp htwist μ

/-! ### Part 4: Weight Support and Central Operator Action on Simple Submodules -/

/-- The weight support of `tensorWordMod hr t ht L` is the image of `tensorWordWt L`, independent
of the parameter `t`. -/
lemma tensorWordMod_wtSupp {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (L : List (MinusculeRep r)) :
    (tensorWordMod hr t ht L).wtSupp = Finset.univ.image (tensorWordWt L) := by
  induction L with
  | nil =>
    ext w
    change w ∈ ({0} : Finset (SoEvenWt r)) ↔ _
    simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨(), h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
  | cons G L ih =>
    ext w
    change w ∈ ((G.toSoEvenMod hr t ht).wtSupp ×ˢ (tensorWordMod hr t ht L).wtSupp).image
      (fun p ↦ p.1 + p.2) ↔ _
    rw [ih]
    have hG : (G.toSoEvenMod hr t ht).wtSupp = Finset.univ.image G.wt := rfl
    rw [hG]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨w₁, w₂⟩, ⟨⟨p, rfl⟩, ⟨l, rfl⟩⟩, rfl⟩
      exact ⟨(p, l), rfl⟩
    · rintro ⟨⟨p, l⟩, rfl⟩
      exact ⟨(G.wt p, tensorWordWt L l), ⟨⟨p, rfl⟩, ⟨l, rfl⟩⟩, rfl⟩

/-- On any simple submodule `S` of `tensorWordMod hr t ht L` with highest weight `ν`, the central
operator `centralWordExt L H t` acts by the scalar `centralChar r H ν t`. -/
lemma central_submod_eq_smul {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)} (S : SoEvenMod.SoEvenSubmod (tensorWordMod hr t ht L))
    (hS : SoEvenMod.IsSimpleSoEvenMod S.toSubMod)
    {ν : SoEvenWt r} {x₀ : S.toSubmodule} (hx₀_ne : x₀ ≠ 0)
    (hx₀_wt : S.toSubMod.wtProj ν x₀ = x₀)
    (hx₀_E : ∀ i : Fin r, S.toSubMod.opE i x₀ = 0)
    (H : MinusculeRep r) :
    ∀ v ∈ ofWordSoEvenSubmod S, centralWordExt L H t v = centralChar r H ν t • v := by
  let X := tensorWordMod hr t ht L
  let Y := tensorWordMod hr t ht [H]
  let cX : X ⟶ X := SoEvenMod.rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom)
  let cS : S.toSubMod ⟶ S.toSubMod :=
    SoEvenMod.rightPartialTrace ((β_ S.toSubMod Y).hom ≫ (β_ Y S.toSubMod).hom)
  obtain ⟨c, hc⟩ := hS.end_eq_smul cS
  have hnat := rightPartialTrace_doubleBraiding_natural (Y := Y) S.subtypeHom
  have hsub : ∀ y : S.toSubmodule, cX.toLinearMap y.1 = c • y.1 := by
    intro y
    have h1 := congrArg (fun g : S.toSubMod ⟶ X ↦ g.toLinearMap y) hnat
    change (cS.toLinearMap y).1 = cX.toLinearMap y.1 at h1
    have h2 := congrArg (fun g : S.toSubMod ⟶ S.toSubMod ↦ (g.toLinearMap y).1) hc
    change (cS.toLinearMap y).1 = c • y.1 at h2
    exact h1.symm.trans h2
  have hc_eq : c = centralChar r H ν t := by
    have hhw := centralWordExt_hw_eigenvalue L H hr t ht
      (x := x₀.1) (congrArg Subtype.val hx₀_wt) (fun i ↦ congrArg Subtype.val (hx₀_E i))
    rw [centralWordExt_eq L H hr t ht, toWordMap_apply, LinearEquiv.symm_apply_apply] at hhw
    have h0 := hsub x₀
    change cX.toLinearMap x₀.1 = c • x₀.1 at h0
    rw [h0, map_smul] at hhw
    have hne : (tensorWordEquiv hr t ht L) x₀.1 ≠ 0 := by
      intro hz
      exact hx₀_ne
        (Subtype.ext ((tensorWordEquiv hr t ht L).injective (hz.trans (map_zero _).symm)))
    exact smul_left_injective ℂ hne hhw
  subst hc_eq
  intro v hv
  rcases hv with ⟨y, hy, rfl⟩
  rw [centralWordExt_eq L H hr t ht, toWordMap_apply]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have h0 := hsub ⟨y, hy⟩
  change cX.toLinearMap y = centralChar r H ν t • y at h0
  rw [h0, map_smul]

end CategoryTheory
