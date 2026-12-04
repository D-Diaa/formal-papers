/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenSeparate

/-!
# Unified Simplicity at the Root of Unity, Wall Negligibility, and Minuscule Duals

Establishes the simplicity, isomorphism, wall-negligibility, and minuscule-duality theorems at
$t = 1 / m$ ($m = k + 2r - 2$, $r \ge 4$, $k \ge 1$):

1. **Unified simplicity theorem** (`WordIdemFamily.isSimple_at_modulus`): every `WordIdemFamily` on
   `Set.Ioc 0 (1 / m)` with $\nu_0 + \nu_1 \le 2k + 2$ (covering both all alcove modules and all
   affine-wall summands) is simple at $t = 1 / m$.
2. **Graph-submodule isomorphism and duality**: any two simple `SoEvenMod`s with the same highest
   weight are isomorphic (`iso_of_isSimple_same_hw`); the right dual of a simple module is simple
   (`IsSimpleSoEvenMod.dual`).
3. **Wall negligibility and alcove modules**: every affine-wall summand has zero quantum trace on
   all endomorphisms (`wallFamily_negligible`); distinct alcove modules have zero `Hom` space;
   the vacuum alcove module is isomorphic to `𝟙_`; and minuscule duals satisfy $V^* \cong V$ and
   $S_s^* \cong S_{s'}$.
-/

@[expose] public section

namespace CategoryTheory

open scoped BigOperators MonoidalCategory
open MonoidalCategory BraidedCategory Limits

/-! ### Unified Simplicity at $t = 1 / m$, Graph Isomorphism, Duality, and Wall Negligibility -/

private lemma wtProj_range_finrank_eq_of_iso {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y : SoEvenMod r hr t ht} (e : X ≅ Y) (w : SoEvenWt r) :
    Module.finrank ℂ (LinearMap.range (X.wtProj w)) =
      Module.finrank ℂ (LinearMap.range (Y.wtProj w)) := by
  let hlin : LinearMap.range (X.wtProj w) ≃ₗ[ℂ] LinearMap.range (Y.wtProj w) :=
    { toFun := fun v ↦ ⟨e.hom.toLinearMap v.1, by
        rcases v.2 with ⟨u, hu⟩
        refine ⟨e.hom.toLinearMap u, ?_⟩
        have hm := congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g u) (e.hom.map_wtProj w)
        simp only [LinearMap.comp_apply] at hm
        rw [← hm, hu]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      invFun := fun v ↦ ⟨e.inv.toLinearMap v.1, by
        rcases v.2 with ⟨u, hu⟩
        refine ⟨e.inv.toLinearMap u, ?_⟩
        have hm := congrArg (fun g : Y.carrier →ₗ[ℂ] X.carrier ↦ g u) (e.inv.map_wtProj w)
        simp only [LinearMap.comp_apply] at hm
        rw [← hm, hu]⟩
      left_inv := fun v ↦ Subtype.ext (by
        have h := congrArg (fun g : X ⟶ X ↦ g.toLinearMap v.1) e.hom_inv_id
        simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.id_toLinearMap, LinearMap.comp_apply,
          LinearMap.id_apply] at h
        exact h)
      right_inv := fun v ↦ Subtype.ext (by
        have h := congrArg (fun g : Y ⟶ Y ↦ g.toLinearMap v.1) e.inv_hom_id
        simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.id_toLinearMap, LinearMap.comp_apply,
          LinearMap.id_apply] at h
        exact h) }
  exact hlin.finrank_eq

lemma WordIdemFamily.centralAction_min_eq_smul {r : ℕ} {hr : 4 ≤ r} {S : Set ℝ}
    {L : List (MinusculeRep r)} {w : SoEvenWt r} {hw : soEvenDominant r w}
    (F : WordIdemFamily hr S L w hw) (H : MinusculeRep r)
    {t : ℝ} (htS : t ∈ S) (ht : qDiff t ≠ 0) :
    SoEvenMod.rightPartialTrace
        ((β_ (F.toMod htS ht) (tensorWordMod (by omega) t ht [H])).hom ≫
          (β_ (tensorWordMod (by omega) t ht [H]) (F.toMod htS ht)).hom) =
      centralChar r H w t • 𝟙 (F.toMod htS ht) := by
  let X := tensorWordMod (by omega) t ht L
  let Y := tensorWordMod (by omega) t ht [H]
  let M := F.toMod htS ht
  have h1 : toWordMap (F.toEndHom htS ht ≫
      SoEvenMod.rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom)) =
      toWordMap (centralChar r H w t • F.toEndHom htS ht) := by
    rw [toWordMap_comp, ← centralWordExt_eq L H (by omega) t ht, F.toWordMap_toEndHom,
      toWordMap_smul, F.toWordMap_toEndHom]
    exact F.central_eq t htS H
  have h2 := toWordMap_injective h1
  have hnat := rightPartialTrace_doubleBraiding_natural (Y := Y) (F.incl htS ht)
  calc SoEvenMod.rightPartialTrace ((β_ M Y).hom ≫ (β_ Y M).hom)
      = (F.incl htS ht ≫ F.retr htS ht) ≫
          SoEvenMod.rightPartialTrace ((β_ M Y).hom ≫ (β_ Y M).hom) ≫
          (F.incl htS ht ≫ F.retr htS ht) := by
        rw [F.incl_comp_retr, Category.id_comp, Category.comp_id]
    _ = F.incl htS ht ≫ F.retr htS ht ≫
          F.incl htS ht ≫ SoEvenMod.rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
          F.retr htS ht := by
        simp only [Category.assoc]
        rw [← Category.assoc (SoEvenMod.rightPartialTrace _), hnat, Category.assoc]
    _ = F.incl htS ht ≫ (F.toEndHom htS ht ≫
          SoEvenMod.rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom)) ≫ F.retr htS ht := by
        rw [← F.retr_comp_incl]; simp only [Category.assoc]
    _ = F.incl htS ht ≫ (centralChar r H w t • F.toEndHom htS ht) ≫ F.retr htS ht := by rw [h2]
    _ = centralChar r H w t • 𝟙 M := by
        rw [← F.retr_comp_incl, Linear.smul_comp, Linear.comp_smul, Category.assoc,
          F.incl_comp_retr, Category.comp_id, F.incl_comp_retr]

/-- **Unified Simplicity Theorem at $t = 1 / (k + 2r - 2)$**: every `WordIdemFamily` on
`Set.Ioc 0 (1 / m)` whose highest weight satisfies $\nu_0 + \nu_1 \le 2k + 2$ (covering BOTH all
alcove modules and all affine-wall summands!) is simple at $t = 1 / m$. -/
theorem WordIdemFamily.isSimple_at_modulus {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    {L : List (MinusculeRep r)} {ν : SoEvenWt r} {hν : soEvenDominant r ν}
    (F : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L ν hν)
    (hν_bd : ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2) :
    SoEvenMod.IsSimpleSoEvenMod
      (F.toMod (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr)) := by
  let m : ℕ := soEvenModulus r k
  let t : ℝ := 1 / (m : ℝ)
  have htS : t ∈ Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)) := soEvenModulus_inv_mem hr
  have ht : qDiff t ≠ 0 := qDiff_soEvenModulus_inv_ne_zero hr
  let X := F.toMod htS ht
  have hwt_nonzero : ∀ u : SoEvenWt r, LinearMap.range (X.wtProj u) ≠ ⊥ →
      classicalChar r hr ν hν u ≠ 0 := by
    intro u hu
    rw [← F.wtSpace_finrank_toMod htS ht u]
    exact fun h0 ↦ hu (Submodule.finrank_eq_zero.mp h0)
  have hX_fin1 : Module.finrank ℂ (LinearMap.range (X.wtProj ν)) = 1 := by
    rw [F.wtSpace_finrank_toMod htS ht ν, classicalChar_self hr ν hν]
  have hX_nontriv : Nontrivial X.carrier := by
    have hne : LinearMap.range (X.wtProj ν) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hX_fin1; omega
    obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨⟨x, 0, hx0⟩⟩
  have hhw_eq_ν : ∀ (Z : SoEvenMod r (by omega) t ht),
      (∀ u : SoEvenWt r, LinearMap.range (Z.wtProj u) ≠ ⊥ → LinearMap.range (X.wtProj u) ≠ ⊥) →
      (∀ (Y : SoEvenMod r (by omega) t ht) (c : ℂ),
        SoEvenMod.rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom) = c • 𝟙 X →
        SoEvenMod.rightPartialTrace ((β_ Z Y).hom ≫ (β_ Y Z).hom) = c • 𝟙 Z) →
      ∀ {μ : SoEvenWt r} {z : Z.carrier}, z ≠ 0 → Z.wtProj μ z = z →
        (∀ i : Fin r, Z.opE i z = 0) → μ = ν := by
    intro Z hZ_supp hZ_cent μ z hz0 hz_wt hz_E
    have hμ_ne_Z : LinearMap.range (Z.wtProj μ) ≠ ⊥ := fun hbot ↦ by
      have hm : z ∈ LinearMap.range (Z.wtProj μ) := ⟨z, hz_wt⟩
      rw [hbot, Submodule.mem_bot] at hm; exact hz0 hm
    have hμ_char : classicalChar r hr ν hν μ ≠ 0 := hwt_nonzero μ (hZ_supp μ hμ_ne_Z)
    have hμ_dom : soEvenDominant r μ := by
      refine hw_dominant_of_cartanBound hr Z (fun u hu i ↦ ?_) hz0 hz_wt hz_E
      have h1 := classicalChar_cartanPair_abs_le hr hν (hwt_nonzero u (hZ_supp u hu)) i
      omega
    have hμ_bd : μ.1 ⟨0, by omega⟩ + μ.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2 := by
      obtain ⟨c, hc⟩ := classical_wt_bound hr hν hμ_char
      exact le_trans (posRootCone_coord0_add_coord1_le hr c hc) hν_bd
    have hev_fam : ∀ {L₁ : List (MinusculeRep r)} {w₁ : SoEvenWt r} {hw₁ : soEvenDominant r w₁}
        (F₁ : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L₁ w₁ hw₁),
        ∑ u ∈ Finset.univ.image (tensorWordWt L₁),
            (classicalChar r hr w₁ hw₁ u : ℂ) *
              qZeta t ^ soEvenInner4 u.1 (2 • μ + soEvenFourRho r).1 =
          ∑ u ∈ Finset.univ.image (tensorWordWt L₁),
            (classicalChar r hr w₁ hw₁ u : ℂ) *
              qZeta t ^ soEvenInner4 u.1 (2 • ν + soEvenFourRho r).1 := by
      intro L₁ w₁ hw₁ F₁
      let Y := F₁.toMod htS ht
      have hX_act := WordIdemFamily.centralAction_eq_smul
        (soEvenModulus_inv_pos hr) (soEvenModulus_inv_lt_one hr) F₁ F htS ht
      have hZ_act := hZ_cent Y _ hX_act
      have hhw := SoEvenMod.wtProj_rightPartialTrace_doubleBraiding_hw (X := Z) (Y := Y) hz_wt hz_E
      rw [hZ_act] at hhw
      have hlhs : Z.wtProj μ
          (((∑ u ∈ Finset.univ.image (tensorWordWt L₁),
              (classicalChar r hr w₁ hw₁ u : ℂ) *
                qZeta t ^ soEvenInner4 u.1 (2 • ν + soEvenFourRho r).1) • 𝟙 Z).toLinearMap z) =
          (∑ u ∈ Finset.univ.image (tensorWordWt L₁),
            (classicalChar r hr w₁ hw₁ u : ℂ) *
              qZeta t ^ soEvenInner4 u.1 (2 • ν + soEvenFourRho r).1) • z := by
        rw [SoEvenMod.smul_toLinearMap, SoEvenMod.id_toLinearMap, LinearMap.smul_apply,
          LinearMap.id_apply, map_smul, hz_wt]
      rw [hlhs, SoEvenMod.trace_wtDiag] at hhw
      have hsupp : Y.wtSupp = Finset.univ.image (tensorWordWt L₁) := by
        change (F₁.toSubmod htS ht).toSubMod.wtSupp = _
        rw [SoEvenMod.SoEvenSubmod.toSubMod_wtSupp, tensorWordMod_wtSupp]
      rw [hsupp] at hhw
      have hsum_eq :
          (∑ u ∈ Finset.univ.image (tensorWordWt L₁),
            qZeta t ^ soEvenInner4 u.1 (2 • μ + soEvenFourRho r).1 *
              (Module.finrank ℂ (LinearMap.range (Y.wtProj u)) : ℂ)) =
          ∑ u ∈ Finset.univ.image (tensorWordWt L₁),
            (classicalChar r hr w₁ hw₁ u : ℂ) *
              qZeta t ^ soEvenInner4 u.1 (2 • μ + soEvenFourRho r).1 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [F₁.wtSpace_finrank_toMod htS ht u, mul_comm]
      rw [hsum_eq] at hhw
      exact (smul_left_injective ℂ hz0 hhw).symm
    have hev_min : ∀ H : MinusculeRep r, centralChar r H μ t = centralChar r H ν t := by
      intro H
      let Y := tensorWordMod (by omega) t ht [H]
      have hX_act := F.centralAction_min_eq_smul H htS ht
      have hZ_act := hZ_cent Y _ hX_act
      have hhw := SoEvenMod.wtProj_rightPartialTrace_doubleBraiding_hw (X := Z) (Y := Y) hz_wt hz_E
      rw [hZ_act] at hhw
      have hlhs : Z.wtProj μ ((centralChar r H ν t • 𝟙 Z).toLinearMap z) =
          centralChar r H ν t • z := by
        rw [SoEvenMod.smul_toLinearMap, SoEvenMod.id_toLinearMap, LinearMap.smul_apply,
          LinearMap.id_apply, map_smul, hz_wt]
      rw [hlhs, SoEvenMod.trace_wtDiag] at hhw
      have htr :
          (∑ u ∈ Y.wtSupp, qZeta t ^ soEvenInner4 u.1 (2 • μ + soEvenFourRho r).1 *
              (Module.finrank ℂ (LinearMap.range (Y.wtProj u)) : ℂ)) =
            centralChar r H μ t := by
        have hY_iso : Y ≅ H.toSoEvenMod (by omega) t ht := ρ_ _
        have hsupp : Y.wtSupp = Finset.univ.image (tensorWordWt [H]) := tensorWordMod_wtSupp _ _ _ _
        rw [hsupp]
        have hY_eq :
            (∑ u ∈ Finset.univ.image (tensorWordWt [H]),
              qZeta t ^ soEvenInner4 u.1 (2 • μ + soEvenFourRho r).1 *
                (Module.finrank ℂ (LinearMap.range (Y.wtProj u)) : ℂ)) =
            ∑ p : H.idx, qZeta t ^ soEvenInner4 (H.wt p).1 (2 • μ + soEvenFourRho r).1 := by
          have himg : Finset.univ.image (tensorWordWt [H]) = Finset.univ.image H.wt := by
            ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨p, _⟩, rfl⟩; exact ⟨p, (add_zero _).symm⟩
            · rintro ⟨p, rfl⟩; exact ⟨(p, ()), add_zero _⟩
          rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ H.wt_inj h)]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hdim1 : Module.finrank ℂ (LinearMap.range (Y.wtProj (H.wt p))) = 1 := by
            rw [wtProj_range_finrank_eq_of_iso hY_iso (H.wt p)]
            let Hmod := H.toSoEvenMod (by omega) t ht
            let e0 : Hmod.carrier := Pi.single p (1 : ℂ)
            have hspan : LinearMap.range (Hmod.wtProj (H.wt p)) =
                Submodule.span ℂ ({e0} : Set Hmod.carrier) := by
              apply le_antisymm
              · rintro _ ⟨v, rfl⟩
                have hv : Hmod.wtProj (H.wt p) v = v p • e0 := by
                  funext q
                  change (if H.wt q = H.wt p then v q else 0) = (v p • Pi.single p (1 : ℂ)) q
                  by_cases hq : q = p
                  · subst hq; simp [Pi.smul_apply, Pi.single_eq_same]
                  · have hne : H.wt q ≠ H.wt p := fun h ↦ hq (H.wt_inj h)
                    simp [hne, Pi.smul_apply, Pi.single_eq_of_ne hq]
                rw [hv]
                exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
              · rw [Submodule.span_singleton_le_iff_mem]
                refine ⟨e0, ?_⟩
                change H.wtProj (H.wt p) (Pi.single p (1 : ℂ)) = Pi.single p (1 : ℂ)
                simp [MinusculeRep.wtProj_single]
            rw [hspan]
            refine finrank_span_singleton fun h ↦ ?_
            have h1 := congrFun h p
            simp only [e0, Pi.single_eq_same] at h1
            exact one_ne_zero h1
          rw [hdim1, Nat.cast_one, mul_one]
        rw [hY_eq]
        rfl
      rw [htr] at hhw
      exact (smul_left_injective ℂ hz0 hhw).symm
    exact eq_of_fundExt_and_spin_central_eq hr hμ_dom hν hμ_bd hν_bd
      (fun d ↦ Finset.univ.image (tensorWordWt
        [spinRep r (by omega) (decide ((r - d.1) % 2 = 1)), spinRep r (by omega) false]))
      (fun d u hu ↦ (fundExtFamily r k hr hk d.1 d.2).wtSupp_covers htS hu)
      (Finset.univ.image (tensorWordWt [spinRep r (by omega) false, spinRep r (by omega) false]))
      (Finset.univ.image (tensorWordWt [spinRep r (by omega) true, spinRep r (by omega) true]))
      (fun u hu ↦ (fundExtPosFamily r k hr hk).wtSupp_covers htS hu)
      (fun u hu ↦ (fundExtNegFamily r k hr hk).wtSupp_covers htS hu)
      (fun d ↦ hev_fam (fundExtFamily r k hr hk d.1 d.2))
      (hev_fam (fundExtPosFamily r k hr hk))
      (hev_fam (fundExtNegFamily r k hr hk))
      (hev_min (spinPosRep r (by omega)))
      (hev_min (spinNegRep r (by omega)))
  refine ⟨hX_nontriv, fun U ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hne_bot, hne_top⟩
  have hU_supp : ∀ u : SoEvenWt r, LinearMap.range (U.toSubMod.wtProj u) ≠ ⊥ →
      LinearMap.range (X.wtProj u) ≠ ⊥ := fun u hu hbot ↦ hu <| by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨x, rfl⟩
    apply Subtype.ext
    have hm : X.wtProj u x.1 ∈ LinearMap.range (X.wtProj u) := ⟨x.1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hm; exact hm
  have hU_cent : ∀ (Y : SoEvenMod r (by omega) t ht) (c : ℂ),
      SoEvenMod.rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom) = c • 𝟙 X →
      SoEvenMod.rightPartialTrace ((β_ U.toSubMod Y).hom ≫ (β_ Y U.toSubMod).hom) =
        c • 𝟙 U.toSubMod := fun Y c hc ↦ by
    have hnat := rightPartialTrace_doubleBraiding_natural (Y := Y) U.subtypeHom
    rw [hc, Linear.comp_smul, Category.comp_id] at hnat
    apply SoEvenModHom.ext; apply LinearMap.ext; intro x
    apply Subtype.ext
    have hpt := congrArg (fun g : U.toSubMod ⟶ X ↦ g.toLinearMap x) hnat
    simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.smul_toLinearMap,
      LinearMap.comp_apply, LinearMap.smul_apply,
      SoEvenMod.SoEvenSubmod.subtypeHom_apply] at hpt
    exact hpt
  have hU_top : (⊤ : Submodule ℂ U.toSubMod.carrier) ≠ ⊥ := by
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    intro hbot
    have hm := (Submodule.eq_bot_iff _).mp hbot ⟨x, hxU⟩ Submodule.mem_top
    exact hx0 (congrArg Subtype.val hm)
  obtain ⟨μ₁, _, x₁, _, hx₁0, hx₁_wt, hx₁_E⟩ :=
    SoEvenMod.exists_hw_of_submodule_ne_bot U.toSubMod ⊤
      (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) hU_top
  have hμ₁_eq : μ₁ = ν := hhw_eq_ν U.toSubMod hU_supp hU_cent hx₁0 hx₁_wt hx₁_E
  rw [hμ₁_eq] at hx₁_wt
  have hν_le_U : LinearMap.range (X.wtProj ν) ≤ U.toSubmodule := by
    have hmem : x₁.1 ∈ LinearMap.range (X.wtProj ν) := ⟨x₁.1, congrArg Subtype.val hx₁_wt⟩
    have hne1 : x₁.1 ≠ 0 := fun h ↦ hx₁0 (Subtype.ext h)
    have hspan : Submodule.span ℂ ({x₁.1} : Set X.carrier) = LinearMap.range (X.wtProj ν) := by
      refine Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem) ?_
      rw [finrank_span_singleton hne1, hX_fin1]
    rw [← hspan, Submodule.span_singleton_le_iff_mem]
    exact x₁.2
  have hQ_supp : ∀ u : SoEvenWt r, LinearMap.range (U.toQuotMod.wtProj u) ≠ ⊥ →
      LinearMap.range (X.wtProj u) ≠ ⊥ := fun u hu hbot ↦ hu <| by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨q, rfl⟩
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    change U.toSubmodule.mkQ (X.wtProj u x) = 0
    have hm : X.wtProj u x ∈ LinearMap.range (X.wtProj u) := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hm
    rw [hm, map_zero]
  have hQ_cent : ∀ (Y : SoEvenMod r (by omega) t ht) (c : ℂ),
      SoEvenMod.rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom) = c • 𝟙 X →
      SoEvenMod.rightPartialTrace ((β_ U.toQuotMod Y).hom ≫ (β_ Y U.toQuotMod).hom) =
        c • 𝟙 U.toQuotMod := fun Y c hc ↦ by
    have hnat := rightPartialTrace_doubleBraiding_natural (Y := Y) U.mkQHom
    rw [hc, Linear.smul_comp, Category.id_comp] at hnat
    apply SoEvenModHom.ext; apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    have hpt := congrArg (fun g : X ⟶ U.toQuotMod ↦ g.toLinearMap x) hnat
    simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.smul_toLinearMap,
      LinearMap.comp_apply, LinearMap.smul_apply,
      SoEvenMod.SoEvenSubmod.mkQHom_apply] at hpt
    exact hpt.symm
  have hQ_top : (⊤ : Submodule ℂ U.toQuotMod.carrier) ≠ ⊥ := by
    have hex : ∃ x : X.carrier, x ∉ U.toSubmodule := by
      by_contra hall; push Not at hall
      exact hne_top (Submodule.eq_top_iff'.mpr hall)
    rcases hex with ⟨x, hxU⟩
    intro hbot
    have hm := (Submodule.eq_bot_iff _).mp hbot (U.toSubmodule.mkQ x) Submodule.mem_top
    exact hxU ((Submodule.Quotient.mk_eq_zero U.toSubmodule).mp hm)
  obtain ⟨μ₂, _, q₂, _, hq₂0, hq₂_wt, hq₂_E⟩ :=
    SoEvenMod.exists_hw_of_submodule_ne_bot U.toQuotMod ⊤
      (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) hQ_top
  have hμ₂_eq : μ₂ = ν := hhw_eq_ν U.toQuotMod hQ_supp hQ_cent hq₂0 hq₂_wt hq₂_E
  rw [hμ₂_eq] at hq₂_wt
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U.toSubmodule q₂
  have h0 : U.toQuotMod.wtProj ν (Submodule.Quotient.mk x) = 0 := by
    change Submodule.Quotient.mk (X.wtProj ν x) = 0
    exact (Submodule.Quotient.mk_eq_zero U.toSubmodule).mpr (hν_le_U ⟨x, rfl⟩)
  exact hq₂0 (hq₂_wt.symm.trans h0)

/-- **Graph-Submodule Isomorphism**: any two simple `SoEvenMod`s with the same highest weight `w`
are isomorphic. -/
theorem iso_of_isSimple_same_hw {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y : SoEvenMod r hr t ht}
    (hX : SoEvenMod.IsSimpleSoEvenMod X) (hY : SoEvenMod.IsSimpleSoEvenMod Y)
    {w : SoEvenWt r} {x₁ : X.carrier} {x₂ : Y.carrier}
    (hx₁0 : x₁ ≠ 0) (hx₁_wt : X.wtProj w x₁ = x₁) (hx₁_E : ∀ i : Fin r, X.opE i x₁ = 0)
    (hx₂0 : x₂ ≠ 0) (hx₂_wt : Y.wtProj w x₂ = x₂) (hx₂_E : ∀ i : Fin r, Y.opE i x₂ = 0) :
    Nonempty (X ≅ Y) := by
  have : HasBinaryBiproducts (SoEvenMod r hr t ht) := hasBinaryBiproducts_of_finite_biproducts _
  let Z : SoEvenMod r hr t ht := X ⊞ Y
  let z₀ : Z.carrier :=
    (biprod.inl : X ⟶ Z).toLinearMap x₁ + (biprod.inr : Y ⟶ Z).toLinearMap x₂
  have hz₀_wt : Z.wtProj w z₀ = z₀ := by
    dsimp only [z₀]
    rw [map_add]
    have h1 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x₁) ((biprod.inl : X ⟶ Z).map_wtProj w)
    have h2 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x₂) ((biprod.inr : Y ⟶ Z).map_wtProj w)
    simp only [LinearMap.comp_apply] at h1 h2
    rw [← h1, ← h2, hx₁_wt, hx₂_wt]
  have hz₀_E : ∀ i : Fin r, Z.opE i z₀ = 0 := fun i ↦ by
    dsimp only [z₀]
    rw [map_add]
    have h1 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x₁) ((biprod.inl : X ⟶ Z).map_opE i)
    have h2 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x₂) ((biprod.inr : Y ⟶ Z).map_opE i)
    simp only [LinearMap.comp_apply] at h1 h2
    rw [← h1, ← h2, hx₁_E i, hx₂_E i, map_zero, map_zero, add_zero]
  have hfst_z₀ : (biprod.fst : Z ⟶ X).toLinearMap z₀ = x₁ := by
    dsimp only [z₀]
    rw [map_add]
    have h1 := congrArg (fun g : X ⟶ X ↦ g.toLinearMap x₁) (biprod.inl_fst (X := X) (Y := Y))
    have h2 := congrArg (fun g : Y ⟶ X ↦ g.toLinearMap x₂) (biprod.inr_fst (X := X) (Y := Y))
    simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.id_toLinearMap, SoEvenMod.zero_toLinearMap,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1 h2
    rw [h1, h2, add_zero]
  have hsnd_z₀ : (biprod.snd : Z ⟶ Y).toLinearMap z₀ = x₂ := by
    dsimp only [z₀]
    rw [map_add]
    have h1 := congrArg (fun g : X ⟶ Y ↦ g.toLinearMap x₁) (biprod.inl_snd (X := X) (Y := Y))
    have h2 := congrArg (fun g : Y ⟶ Y ↦ g.toLinearMap x₂) (biprod.inr_snd (X := X) (Y := Y))
    simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.id_toLinearMap, SoEvenMod.zero_toLinearMap,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1 h2
    rw [h1, h2, zero_add]
  let U := SoEvenMod.genSub Z hz₀_wt hz₀_E
  let π₁ : U.toSubMod ⟶ X := U.subtypeHom ≫ biprod.fst
  let π₂ : U.toSubMod ⟶ Y := U.subtypeHom ≫ biprod.snd
  have hz₀_mem : z₀ ∈ U.toSubmodule := SoEvenMod.self_mem_genSub hz₀_wt hz₀_E
  have hbij₁ : Function.Bijective π₁.toLinearMap := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot]
      let K : SoEvenMod.SoEvenSubmod U.toSubMod := SoEvenMod.SoEvenSubmod.kerSubmod π₁
      let M : SoEvenMod.SoEvenSubmod Y := SoEvenMod.SoEvenSubmod.mapSubmod π₂ K
      have hM_bot : M.toSubmodule = ⊥ := by
        rcases hY.2 M with hbot | htop
        · exact hbot
        · exfalso
          have hx₂M : x₂ ∈ M.toSubmodule := by rw [htop]; trivial
          rcases hx₂M with ⟨u, huK, hu2⟩
          let u' : U.toSubMod.carrier := U.toSubMod.wtProj w u
          have hu'K : u' ∈ K.toSubmodule := K.wtProj_mem w huK
          have hu'_wt : Z.wtProj w u'.1 = u'.1 := by
            change Z.wtProj w (Z.wtProj w u.1) = Z.wtProj w u.1
            exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u.1) (Z.wtProj_idem w)
          obtain ⟨c, hc⟩ := SoEvenMod.genSub_top_wt_span hz₀_wt hz₀_E u'.2 hu'_wt
          have hc0 : c = 0 := by
            have hker : π₁.toLinearMap u' = 0 := LinearMap.mem_ker.mp hu'K
            change (biprod.fst : Z ⟶ X).toLinearMap u'.1 = 0 at hker
            rw [hc, map_smul, hfst_z₀] at hker
            exact (smul_eq_zero.mp hker).resolve_right hx₁0
          have hu'0 : u'.1 = 0 := by rw [hc, hc0, zero_smul]
          have h2eq : π₂.toLinearMap u' = x₂ := by
            have h := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u) (π₂.map_wtProj w)
            simp only [LinearMap.comp_apply] at h
            dsimp only [u']
            rw [h, hu2, hx₂_wt]
          change (biprod.snd : Z ⟶ Y).toLinearMap u'.1 = x₂ at h2eq
          rw [hu'0, map_zero] at h2eq
          exact hx₂0 h2eq.symm
      rw [Submodule.eq_bot_iff]
      intro u huK
      apply Subtype.ext
      have h1 : (biprod.fst : Z ⟶ X).toLinearMap u.1 = 0 := LinearMap.mem_ker.mp huK
      have h2 : (biprod.snd : Z ⟶ Y).toLinearMap u.1 = 0 := by
        have hmem : π₂.toLinearMap u ∈ M.toSubmodule := ⟨u, huK, rfl⟩
        rw [hM_bot, Submodule.mem_bot] at hmem
        exact hmem
      have htot := congrArg (fun g : Z ⟶ Z ↦ g.toLinearMap u.1)
        (biprod.total (X := X) (Y := Y))
      simp only [SoEvenMod.add_toLinearMap, SoEvenMod.comp_toLinearMap, SoEvenMod.id_toLinearMap,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at htot
      rw [h1, h2, map_zero, map_zero, add_zero] at htot
      exact htot.symm
    · rw [← LinearMap.range_eq_top]
      have hne : (SoEvenMod.SoEvenSubmod.rangeSubmod π₁).toSubmodule ≠ ⊥ := by
        intro hbot
        have hmem : x₁ ∈ (SoEvenMod.SoEvenSubmod.rangeSubmod π₁).toSubmodule :=
          ⟨⟨z₀, hz₀_mem⟩, hfst_z₀⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hx₁0 hmem
      exact (hX.2 (SoEvenMod.SoEvenSubmod.rangeSubmod π₁)).resolve_left hne
  have hbij₂ : Function.Bijective π₂.toLinearMap := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot]
      let K : SoEvenMod.SoEvenSubmod U.toSubMod := SoEvenMod.SoEvenSubmod.kerSubmod π₂
      let M : SoEvenMod.SoEvenSubmod X := SoEvenMod.SoEvenSubmod.mapSubmod π₁ K
      have hM_bot : M.toSubmodule = ⊥ := by
        rcases hX.2 M with hbot | htop
        · exact hbot
        · exfalso
          have hx₁M : x₁ ∈ M.toSubmodule := by rw [htop]; trivial
          rcases hx₁M with ⟨u, huK, hu1⟩
          let u' : U.toSubMod.carrier := U.toSubMod.wtProj w u
          have hu'K : u' ∈ K.toSubmodule := K.wtProj_mem w huK
          have hu'_wt : Z.wtProj w u'.1 = u'.1 := by
            change Z.wtProj w (Z.wtProj w u.1) = Z.wtProj w u.1
            exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u.1) (Z.wtProj_idem w)
          obtain ⟨c, hc⟩ := SoEvenMod.genSub_top_wt_span hz₀_wt hz₀_E u'.2 hu'_wt
          have hc0 : c = 0 := by
            have hker : π₂.toLinearMap u' = 0 := LinearMap.mem_ker.mp hu'K
            change (biprod.snd : Z ⟶ Y).toLinearMap u'.1 = 0 at hker
            rw [hc, map_smul, hsnd_z₀] at hker
            exact (smul_eq_zero.mp hker).resolve_right hx₂0
          have hu'0 : u'.1 = 0 := by rw [hc, hc0, zero_smul]
          have h1eq : π₁.toLinearMap u' = x₁ := by
            have h := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u) (π₁.map_wtProj w)
            simp only [LinearMap.comp_apply] at h
            dsimp only [u']
            rw [h, hu1, hx₁_wt]
          change (biprod.fst : Z ⟶ X).toLinearMap u'.1 = x₁ at h1eq
          rw [hu'0, map_zero] at h1eq
          exact hx₁0 h1eq.symm
      rw [Submodule.eq_bot_iff]
      intro u huK
      apply Subtype.ext
      have h2 : (biprod.snd : Z ⟶ Y).toLinearMap u.1 = 0 := LinearMap.mem_ker.mp huK
      have h1 : (biprod.fst : Z ⟶ X).toLinearMap u.1 = 0 := by
        have hmem : π₁.toLinearMap u ∈ M.toSubmodule := ⟨u, huK, rfl⟩
        rw [hM_bot, Submodule.mem_bot] at hmem
        exact hmem
      have htot := congrArg (fun g : Z ⟶ Z ↦ g.toLinearMap u.1)
        (biprod.total (X := X) (Y := Y))
      simp only [SoEvenMod.add_toLinearMap, SoEvenMod.comp_toLinearMap, SoEvenMod.id_toLinearMap,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at htot
      rw [h1, h2, map_zero, map_zero, add_zero] at htot
      exact htot.symm
    · rw [← LinearMap.range_eq_top]
      have hne : (SoEvenMod.SoEvenSubmod.rangeSubmod π₂).toSubmodule ≠ ⊥ := by
        intro hbot
        have hmem : x₂ ∈ (SoEvenMod.SoEvenSubmod.rangeSubmod π₂).toSubmodule :=
          ⟨⟨z₀, hz₀_mem⟩, hsnd_z₀⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hx₂0 hmem
      exact (hY.2 (SoEvenMod.SoEvenSubmod.rangeSubmod π₂)).resolve_left hne
  exact ⟨(SoEvenMod.isoOfBijective π₁ hbij₁).symm ≪≫ SoEvenMod.isoOfBijective π₂ hbij₂⟩

/-- The right dual of a simple `SoEvenMod` is simple. -/
theorem SoEvenMod.IsSimpleSoEvenMod.dual {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X : SoEvenMod r hr t ht} (hX : SoEvenMod.IsSimpleSoEvenMod X) :
    SoEvenMod.IsSimpleSoEvenMod (Xᘁ : SoEvenMod r hr t ht) := by
  have hXd_eq : (Xᘁ : SoEvenMod r hr t ht) = SoEvenMod.dualMod X := SoEvenMod.rightDual_eq X
  rw [hXd_eq]
  have hdim_pos : 0 < Module.finrank ℂ (Module.Dual ℂ X.carrier) := by
    rw [Subspace.dual_finrank_eq]
    let _ : Nontrivial X.carrier := hX.1
    exact Module.finrank_pos
  have hnontriv : Nontrivial (Module.Dual ℂ X.carrier) := Module.nontrivial_of_finrank_pos hdim_pos
  refine ⟨hnontriv, fun V ↦ ?_⟩
  let W : Submodule ℂ (Module.Dual ℂ X.carrier) := V.toSubmodule
  let A : Submodule ℂ X.carrier := W.dualCoannihilator
  have hA_wt : ∀ w : SoEvenWt r, ∀ x ∈ A, X.wtProj w x ∈ A := by
    intro w x hx
    dsimp only [A]
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    have hφ' : (SoEvenMod.dualMod X).wtProj (-w) φ ∈ W := V.wtProj_mem (-w) hφ
    have h0 := (Submodule.mem_dualCoannihilator x).mp hx _ hφ'
    change φ (X.wtProj (-(-w)) x) = 0 at h0
    rwa [neg_neg] at h0
  have hA_wtDiag : ∀ (f : SoEvenWt r → ℂ), ∀ x ∈ A, X.wtDiag f x ∈ A := by
    intro f x hx
    rw [SoEvenMod.wtDiag_def, LinearMap.sum_apply]
    exact Submodule.sum_mem A fun w _ ↦ by
      rw [LinearMap.smul_apply]; exact Submodule.smul_mem A _ (hA_wt w x hx)
  let hA_sub : SoEvenMod.SoEvenSubmod X :=
    { toSubmodule := A
      wtProj_mem := hA_wt
      opE_mem := fun i x hx ↦ by
        have hKE : X.opK i (X.opE i x) ∈ A := by
          dsimp only [A]
          rw [Submodule.mem_dualCoannihilator]
          intro φ hφ
          have hφ' : (SoEvenMod.dualMod X).opE i φ ∈ W := V.opE_mem i hφ
          have h0 := (Submodule.mem_dualCoannihilator x).mp hx _ hφ'
          change φ (-(X.opK i (X.opE i x))) = 0 at h0
          rw [map_neg, neg_eq_zero] at h0
          exact h0
        have hinv : X.opKInv i (X.opK i (X.opE i x)) ∈ A := hA_wtDiag _ _ hKE
        have hid : X.opKInv i (X.opK i (X.opE i x)) = X.opE i x := by
          have h := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g (X.opE i x)) (SoEvenMod.opKInv_comp_opK X i)
          simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
        rwa [← hid]
      opF_mem := fun i x hx ↦ by
        have hKx : X.opK i x ∈ A := hA_wtDiag _ _ hx
        dsimp only [A]
        rw [Submodule.mem_dualCoannihilator]
        intro φ hφ
        have hφ' : (SoEvenMod.dualMod X).opF i φ ∈ W := V.opF_mem i hφ
        have h0 := (Submodule.mem_dualCoannihilator (X.opK i x)).mp hKx _ hφ'
        change φ (-(X.opF i (X.opKInv i (X.opK i x)))) = 0 at h0
        have hid : X.opKInv i (X.opK i x) = x := by
          have h := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x) (SoEvenMod.opKInv_comp_opK X i)
          simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
        rw [hid, map_neg, neg_eq_zero] at h0
        exact h0 }
  rcases hX.2 hA_sub with hbot | htop
  · right
    change W = ⊤
    have : FiniteDimensional ℂ (Module.Dual ℂ X.carrier) := inferInstance
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),
      show W.dualCoannihilator = ⊥ from hbot, Submodule.dualAnnihilator_bot]
  · left
    change W = ⊥
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    apply LinearMap.ext; intro x
    have hxA : x ∈ A := by
      have htop' : A = ⊤ := htop
      rw [htop']; trivial
    exact (Submodule.mem_dualCoannihilator x).mp hxA φ hφ

/-- Any two `WordIdemFamily`s on `Set.Ioc 0 (1 / m)` with the same highest weight
$\nu$ ($\nu_0 + \nu_1 \le 2k + 2$) produce isomorphic modules at $t = 1 / m$. -/
theorem WordIdemFamily.nonempty_iso_at_modulus {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    {L₁ L₂ : List (MinusculeRep r)} {ν : SoEvenWt r} {hν : soEvenDominant r ν}
    (F₁ : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L₁ ν hν)
    (F₂ : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L₂ ν hν)
    (hν_bd : ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2) :
    Nonempty
      (F₁.toMod (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr) ≅
        F₂.toMod (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr)) := by
  have hS₁ := F₁.isSimple_at_modulus hr hk hν_bd
  have hS₂ := F₂.isSimple_at_modulus hr hk hν_bd
  have hhw : ∀ {L : List (MinusculeRep r)}
      (F : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L ν hν),
      let M := F.toMod (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr)
      ∃ x : M.carrier, x ≠ 0 ∧ M.wtProj ν x = x ∧ ∀ i : Fin r, M.opE i x = 0 := by
    intro L F M
    have hfin : Module.finrank ℂ (LinearMap.range (M.wtProj ν)) = 1 := by
      rw [F.wtSpace_finrank_toMod _ _ ν, classicalChar_self hr ν hν]
    have hne : LinearMap.range (M.wtProj ν) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hfin; omega
    obtain ⟨x, ⟨y, rfl⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hwt : M.wtProj ν (M.wtProj ν y) = M.wtProj ν y :=
      congrArg (fun g : _ →ₗ[ℂ] _ ↦ g y) (M.wtProj_idem ν)
    refine ⟨M.wtProj ν y, hx0, hwt, fun i ↦ ?_⟩
    have hE_wt : M.wtProj (ν + soEvenSimpleRoot r i) (M.opE i (M.wtProj ν y)) =
        M.opE i (M.wtProj ν y) := by
      have h := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g (M.wtProj ν y)) (M.opE_wtProj i ν)
      simpa only [LinearMap.comp_apply, hwt] using h
    have hchar0 : classicalChar r hr ν hν (ν + soEvenSimpleRoot r i) = 0 := by
      by_contra hne0
      have hht := (classicalChar_ht_le hr hν hne0).1
      have hadd : soEvenInner4 (ν + soEvenSimpleRoot r i).1 (soEvenFourRho r).1 =
          soEvenInner4 ν.1 (soEvenFourRho r).1 + 8 := by
        rw [AddSubgroup.coe_add, soEvenInner4_add_left,
          soEvenInner4_comm (soEvenSimpleRoot r i).1,
          soEvenInner4_simpleRoot (by omega : 2 ≤ r),
          soEvenCartanPair_fourRho (by omega : 2 ≤ r)]
        ring
      omega
    have hbot : LinearMap.range (M.wtProj (ν + soEvenSimpleRoot r i)) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by rw [F.wtSpace_finrank_toMod, hchar0])
    have hmem : M.opE i (M.wtProj ν y) ∈ LinearMap.range (M.wtProj (ν + soEvenSimpleRoot r i)) :=
      ⟨_, hE_wt⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  obtain ⟨x₁, hx₁0, hx₁_wt, hx₁_E⟩ := hhw F₁
  obtain ⟨x₂, hx₂0, hx₂_wt, hx₂_E⟩ := hhw F₂
  exact iso_of_isSimple_same_hw hS₁ hS₂ hx₁0 hx₁_wt hx₁_E hx₂0 hx₂_wt hx₂_E

/-- Every affine-wall `WordIdemFamily` ($\nu_0 + \nu_1 = 2k + 2$) is **negligible** at
$t = 1 / (k + 2r - 2)$: every endomorphism has zero right trace. -/
theorem wallFamily_negligible {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    {L : List (MinusculeRep r)} {ν : SoEvenWt r} {hν : soEvenDominant r ν}
    (F : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L ν hν)
    (hwall : ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ = 2 * (k : ℤ) + 2) :
    let M := F.toMod (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr)
    ∀ g : M ⟶ M, TauCeti.rightTrace g = 0 := by
  intro M g
  have hS : SoEvenMod.IsSimpleSoEvenMod M := F.isSimple_at_modulus hr hk (le_of_eq hwall)
  obtain ⟨c, rfl⟩ := hS.end_eq_smul g
  have hdim0 : TauCeti.rightDim M = 0 := by
    rw [SoEvenMod.endUnit_eq_smul (TauCeti.rightDim M), wallFamily_rightDim hr F hwall, zero_smul]
  have hsc : TauCeti.rightTrace (c • 𝟙 M) = c • TauCeti.rightDim M := by
    rw [SoEvenMod.endUnit_eq_smul (TauCeti.rightTrace (c • 𝟙 M)),
      SoEvenMod.endUnit_eq_smul (TauCeti.rightDim M), smul_smul]
    congr 1
    rw [SoEvenMod.rightTrace_apply_one, SoEvenMod.smul_toLinearMap, SoEvenMod.id_toLinearMap,
      LinearMap.comp_smul, map_smul, LinearMap.comp_id, smul_eq_mul, SoEvenMod.rightDim_apply_one]
  rw [hsc, hdim0, smul_zero]

/-- The canonical alcove `SoEvenMod` at $t = 1 / (k + 2r - 2)$. -/
noncomputable def alcoveMod (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k) :
    SoEvenMod r (by omega) (1 / (soEvenModulus r k : ℝ)) (qDiff_soEvenModulus_inv_ne_zero hr) :=
  (alcoveFamily r k hr hk v).toMod (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr)

/-- Every `alcoveMod v` is simple. -/
theorem alcoveMod_isSimple (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k) :
    SoEvenMod.IsSimpleSoEvenMod (alcoveMod r k hr hk v) := by
  have hbd : (soEvenAlcoveToWt v).1 ⟨0, by omega⟩ + (soEvenAlcoveToWt v).1 ⟨1, by omega⟩ ≤
      2 * (k : ℤ) + 2 := by
    have hv := v.2.2.2.2 (by omega : 1 < r)
    exact le_trans (by simpa only [soEvenAlcoveToWt_val] using hv) (by omega)
  exact (alcoveFamily r k hr hk v).isSimple_at_modulus hr hk hbd

/-- Distinct alcove modules have zero `Hom` space. -/
theorem alcoveMod_hom_eq_zero_of_ne (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k)
    {v₁ v₂ : soEvenAlcove r k} (hne : v₁ ≠ v₂)
    (f : alcoveMod r k hr hk v₁ ⟶ alcoveMod r k hr hk v₂) : f = 0 := by
  have hS₁ := alcoveMod_isSimple r k hr hk v₁
  have hS₂ := alcoveMod_isSimple r k hr hk v₂
  rcases hS₁.hom_eq_zero_or_bijective hS₂ f with h0 | hbij
  · exact h0
  · exfalso
    have e : (alcoveFamily r k hr hk v₁).toMod (soEvenModulus_inv_mem hr)
          (qDiff_soEvenModulus_inv_ne_zero hr) ≅
        (alcoveFamily r k hr hk v₂).toMod (soEvenModulus_inv_mem hr)
          (qDiff_soEvenModulus_inv_ne_zero hr) :=
      SoEvenMod.isoOfBijective f hbij
    have hfin := wtProj_range_finrank_eq_of_iso e (soEvenAlcoveToWt v₁)
    have hfin' := wtProj_range_finrank_eq_of_iso e.symm (soEvenAlcoveToWt v₂)
    rw [WordIdemFamily.wtSpace_finrank_toMod, WordIdemFamily.wtSpace_finrank_toMod,
      classicalChar_self] at hfin hfin'
    have hne1 : classicalChar r hr (soEvenAlcoveToWt v₂) (soEvenAlcove_dominant (by omega) v₂)
        (soEvenAlcoveToWt v₁) ≠ 0 := by omega
    have hne2 : classicalChar r hr (soEvenAlcoveToWt v₁) (soEvenAlcove_dominant (by omega) v₁)
        (soEvenAlcoveToWt v₂) ≠ 0 := by omega
    have h1 := classicalChar_ht_le hr (soEvenAlcove_dominant (by omega) v₂) hne1
    have h2 := classicalChar_ht_le hr (soEvenAlcove_dominant (by omega) v₁) hne2
    have hwt : soEvenAlcoveToWt v₁ = soEvenAlcoveToWt v₂ := h1.2 (le_antisymm h1.1 h2.1)
    apply hne
    apply Subtype.ext; funext a
    have := congrArg (fun w : SoEvenWt r ↦ w.1 a) hwt
    simpa only [soEvenAlcoveToWt_val] using this

/-- The vacuum alcove module `alcoveMod (soEvenUnit r k)` is isomorphic to the tensor unit `𝟙_`. -/
theorem alcoveMod_unit_iso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    Nonempty (alcoveMod r k hr hk (soEvenUnit r k) ≅
      𝟙_ (SoEvenMod r (by omega) (1 / (soEvenModulus r k : ℝ))
        (qDiff_soEvenModulus_inv_ne_zero hr))) := by
  let F := alcoveFamily r k hr hk (soEvenUnit r k)
  have hL : alcoveWord r k hr hk (soEvenUnit r k) = [] := alcoveWord_unit r k hr hk
  have hproj : F.proj (1 / (soEvenModulus r k : ℝ)) = LinearMap.id := by
    have hfin : Module.finrank ℂ (LinearMap.range (F.proj (1 / (soEvenModulus r k : ℝ)))) =
        Module.finrank ℂ (TensorWordIdx (alcoveWord r k hr hk (soEvenUnit r k)) → ℂ) := by
      have h1 := F.wtSpace_finrank (1 / (soEvenModulus r k : ℝ)) (soEvenModulus_inv_mem hr)
        (soEvenAlcoveToWt (soEvenUnit r k))
      rw [classicalChar_self] at h1
      have hcard : Module.finrank ℂ
          (TensorWordIdx (alcoveWord r k hr hk (soEvenUnit r k)) → ℂ) = 1 := by
        rw [hL, Module.finrank_pi, Fintype.card_unit]
      have hle1 : 1 ≤
          Module.finrank ℂ (LinearMap.range (F.proj (1 / (soEvenModulus r k : ℝ)))) := by
        rw [← h1]
        exact Submodule.finrank_mono inf_le_left
      have hle2 :
          Module.finrank ℂ (LinearMap.range (F.proj (1 / (soEvenModulus r k : ℝ)))) ≤ 1 := by
        rw [← hcard]; exact Submodule.finrank_le _
      omega
    have htop : LinearMap.range (F.proj (1 / (soEvenModulus r k : ℝ))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hfin
    apply LinearMap.ext; intro v
    have hmem : v ∈ LinearMap.range (F.proj (1 / (soEvenModulus r k : ℝ))) := by rw [htop]; trivial
    rcases hmem with ⟨u, rfl⟩
    exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u) (F.idem _ (soEvenModulus_inv_mem hr))
  have hri : F.retr (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr) ≫
      F.incl (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr) =
      𝟙 (tensorWordMod (by omega) _ _ (alcoveWord r k hr hk (soEvenUnit r k))) := by
    rw [F.retr_comp_incl]
    apply toWordMap_injective
    rw [F.toWordMap_toEndHom, toWordMap_id, hproj]
  have e1 : alcoveMod r k hr hk (soEvenUnit r k) ≅
      tensorWordMod (by omega) _ _ (alcoveWord r k hr hk (soEvenUnit r k)) :=
    { hom := F.incl _ _
      inv := F.retr _ _
      hom_inv_id := F.incl_comp_retr _ _
      inv_hom_id := hri }
  have e2 : tensorWordMod (by omega) (1 / (soEvenModulus r k : ℝ))
        (qDiff_soEvenModulus_inv_ne_zero hr) (alcoveWord r k hr hk (soEvenUnit r k)) ≅
      𝟙_ (SoEvenMod r (by omega) (1 / (soEvenModulus r k : ℝ))
        (qDiff_soEvenModulus_inv_ne_zero hr)) :=
    eqToIso (by rw [hL]; rfl)
  exact ⟨e1 ≪≫ e2⟩

/-- Every minuscule module is simple at $t = 1 / (k + 2r - 2)$. -/
theorem minuscule_isSimple_at_modulus (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (G : MinusculeRep r)
    (hG : (G.wt G.pMax).1 ⟨0, by omega⟩ + (G.wt G.pMax).1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2) :
    SoEvenMod.IsSimpleSoEvenMod
      (G.toSoEvenMod (by omega) (1 / (soEvenModulus r k : ℝ))
        (qDiff_soEvenModulus_inv_ne_zero hr)) := by
  let F := minFamily hr (soEvenModulus_inv_lt_one (k := k) hr) G
  have hS := F.isSimple_at_modulus hr hk hG
  have hri : F.retr (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr) ≫
      F.incl (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr) =
      𝟙 (tensorWordMod (by omega) _ _ [G]) := by
    rw [F.retr_comp_incl]
    apply toWordMap_injective
    rw [F.toWordMap_toEndHom, toWordMap_id]; rfl
  let e : F.toMod (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr) ≅
      G.toSoEvenMod (by omega) (1 / (soEvenModulus r k : ℝ))
        (qDiff_soEvenModulus_inv_ne_zero hr) :=
    { hom := F.incl _ _, inv := F.retr _ _, hom_inv_id := F.incl_comp_retr _ _, inv_hom_id := hri }
    ≪≫ ρ_ _
  exact hS.of_iso e

private lemma dual_minuscule_hw {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : qDiff t ≠ 0)
    (M : MinusculeRep r) :
    ∃ φ₀ : (((M.toSoEvenMod hr t ht)ᘁ : SoEvenMod r hr t ht)).carrier,
      φ₀ ≠ 0 ∧
      (((M.toSoEvenMod hr t ht)ᘁ : SoEvenMod r hr t ht)).wtProj (-M.wt M.pMin) φ₀ = φ₀ ∧
      ∀ i : Fin r, (((M.toSoEvenMod hr t ht)ᘁ : SoEvenMod r hr t ht)).opE i φ₀ = 0 := by
  rw [SoEvenMod.rightDual_eq]
  let φ₀ : Module.Dual ℂ (M.idx → ℂ) := LinearMap.proj M.pMin
  refine ⟨φ₀, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun f : Module.Dual ℂ (M.idx → ℂ) ↦ f (Pi.single M.pMin (1 : ℂ))) h0
    simp only [φ₀, LinearMap.proj_apply, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · apply (Pi.basisFun ℂ M.idx).ext; intro p
    rw [Pi.basisFun_apply]
    change φ₀ (M.wtProj (-(-M.wt M.pMin)) (Pi.single p 1)) = φ₀ (Pi.single p 1)
    rw [neg_neg, M.wtProj_single]
    by_cases hp : p = M.pMin
    · subst hp; simp
    · have hne : M.wt p ≠ M.wt M.pMin := fun h ↦ hp (M.wt_inj h)
      simp [hne, φ₀, Pi.single_eq_of_ne (Ne.symm hp)]
  · intro i
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    rw [Pi.basisFun_apply]
    let fK : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) := (M.toSoEvenMod hr t ht).opK i
    change φ₀ (-(fK (M.opE i (Pi.single p 1)))) = 0
    rw [map_neg, neg_eq_zero]
    have hE : M.opE i (Pi.single p (1 : ℂ)) = partialStepOp (M.eStep i) (Pi.single p (1 : ℂ)) := rfl
    rw [hE, partialStepOp_single]
    cases he : M.eStep i p with
    | none => simp
    | some q =>
      have hne : q ≠ M.pMin := by
        intro hq; subst hq
        have hmin := M.ht_ge_min p
        have hstep : soEvenInner4 (M.wt M.pMin).1 (soEvenFourRho r).1 =
            soEvenInner4 (M.wt p).1 (soEvenFourRho r).1 + 8 := by
          rw [M.eStep_wt i p M.pMin he, AddSubgroup.coe_add, soEvenInner4_add_left,
            soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
            soEvenCartanPair_fourRho hr]
          ring
        omega
      have hK : fK (Pi.single q (1 : ℂ)) =
          qParam t ^ soEvenCartanPair r (M.wt q) i • Pi.single q (1 : ℂ) :=
        M.toSoEvenMod_opK_single i q
      dsimp only
      rw [hK, map_smul]
      simp [φ₀, Pi.single_eq_of_ne (Ne.symm hne)]

private lemma minuscule_hw_vec {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : qDiff t ≠ 0)
    (M : MinusculeRep r) :
    ∃ x₀ : (M.toSoEvenMod hr t ht).carrier,
      x₀ ≠ 0 ∧ (M.toSoEvenMod hr t ht).wtProj (M.wt M.pMax) x₀ = x₀ ∧
      ∀ i : Fin r, (M.toSoEvenMod hr t ht).opE i x₀ = 0 := by
  let x₀ : (M.toSoEvenMod hr t ht).carrier := Pi.single M.pMax (1 : ℂ)
  refine ⟨x₀, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h M.pMax
    simp only [x₀, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · change M.wtProj (M.wt M.pMax) (Pi.single M.pMax 1) = Pi.single M.pMax 1
    simp [M.wtProj_single]
  · intro i
    change partialStepOp (M.eStep i) (Pi.single M.pMax 1) = 0
    rw [partialStepOp_single]
    cases he : M.eStep i M.pMax with
    | none => rfl
    | some q =>
      have hmax := M.ht_le_max q
      have hq : soEvenInner4 (M.wt q).1 (soEvenFourRho r).1 =
          soEvenInner4 (M.wt M.pMax).1 (soEvenFourRho r).1 + 8 := by
        rw [M.eStep_wt i M.pMax q he, AddSubgroup.coe_add, soEvenInner4_add_left,
          soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
          soEvenCartanPair_fourRho hr]
        ring
      omega

/-- The vector representation $V$ is self-dual at $t = 1 / (k + 2r - 2)$. -/
theorem vecRep_rightDual_iso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    let V := (vecRep r (by omega)).toSoEvenMod (by omega) (1 / (soEvenModulus r k : ℝ))
      (qDiff_soEvenModulus_inv_ne_zero hr)
    Nonempty ((Vᘁ : SoEvenMod r (by omega) _ _) ≅ V) := by
  intro V
  have hV_bd : ((vecRep r (by omega)).wt (vecRep r (by omega)).pMax).1 ⟨0, by omega⟩ +
      ((vecRep r (by omega)).wt (vecRep r (by omega)).pMax).1 ⟨1, by omega⟩ ≤
      2 * (k : ℤ) + 2 := by
    change (if (⟨0, by omega⟩ : Fin r) = ⟨0, by omega⟩ then (2 : ℤ) else 0) +
        (if (⟨1, by omega⟩ : Fin r) = ⟨0, by omega⟩ then (2 : ℤ) else 0) ≤ _
    have h10 : (⟨1, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp only [↓reduceIte, h10]; omega
  have hS := minuscule_isSimple_at_modulus r k hr hk (vecRep r (by omega)) hV_bd
  have hSd := hS.dual
  obtain ⟨φ₀, hφ0, hφ_wt, hφ_E⟩ := dual_minuscule_hw (by omega)
    (qDiff_soEvenModulus_inv_ne_zero (k := k) hr) (vecRep r (by omega))
  obtain ⟨x₀, hx0, hx_wt, hx_E⟩ := minuscule_hw_vec (by omega)
    (qDiff_soEvenModulus_inv_ne_zero (k := k) hr) (vecRep r (by omega))
  have hwt_eq : -(vecRep r (by omega)).wt (vecRep r (by omega)).pMin =
      (vecRep r (by omega)).wt (vecRep r (by omega)).pMax := by
    apply Subtype.ext; funext a
    change -(if a = ⟨0, by omega⟩ then (-2 : ℤ) else 0) = if a = ⟨0, by omega⟩ then 2 else 0
    split_ifs <;> ring
  rw [hwt_eq] at hφ_wt
  exact iso_of_isSimple_same_hw hSd hS hφ0 hφ_wt hφ_E hx0 hx_wt hx_E

/-- The dual of a half-spin representation $S_s$ at $t = 1 / (k + 2r - 2)$ is $S_{s'}$, where
$s' = s$ for even $r$ and $s' = !s$ for odd $r$. -/
theorem spinRep_rightDual_iso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (s : Bool) :
    let s' : Bool := if r % 2 = 0 then s else !s
    let S := (spinRep r (by omega) s).toSoEvenMod (by omega) (1 / (soEvenModulus r k : ℝ))
      (qDiff_soEvenModulus_inv_ne_zero hr)
    let S' := (spinRep r (by omega) s').toSoEvenMod (by omega) (1 / (soEvenModulus r k : ℝ))
      (qDiff_soEvenModulus_inv_ne_zero hr)
    Nonempty ((Sᘁ : SoEvenMod r (by omega) _ _) ≅ S') := by
  intro s' S S'
  have hS_bd : ∀ b : Bool,
      ((spinRep r (by omega) b).wt (spinRep r (by omega) b).pMax).1 ⟨0, by omega⟩ +
        ((spinRep r (by omega) b).wt (spinRep r (by omega) b).pMax).1 ⟨1, by omega⟩ ≤
        2 * (k : ℤ) + 2 := fun b ↦ by
    change (if (b && decide (0 = r - 1)) then (-1 : ℤ) else 1) +
        (if (b && decide (1 = r - 1)) then (-1 : ℤ) else 1) ≤ _
    have h0 : 0 ≠ r - 1 := by omega
    have h1 : 1 ≠ r - 1 := by omega
    simp only [h0, h1, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hSimp := minuscule_isSimple_at_modulus r k hr hk (spinRep r (by omega) s) (hS_bd s)
  have hSimp' := minuscule_isSimple_at_modulus r k hr hk (spinRep r (by omega) s') (hS_bd s')
  have hSd := hSimp.dual
  obtain ⟨φ₀, hφ0, hφ_wt, hφ_E⟩ := dual_minuscule_hw (by omega)
    (qDiff_soEvenModulus_inv_ne_zero (k := k) hr) (spinRep r (by omega) s)
  obtain ⟨x₀, hx0, hx_wt, hx_E⟩ := minuscule_hw_vec (by omega)
    (qDiff_soEvenModulus_inv_ne_zero (k := k) hr) (spinRep r (by omega) s')
  have hwt_eq : -(spinRep r (by omega) s).wt (spinRep r (by omega) s).pMin =
      (spinRep r (by omega) s').wt (spinRep r (by omega) s').pMax := by
    apply Subtype.ext; funext a
    change -(if (if a.1 = r - 1 then (s == decide (r % 2 = 1)) else true) then (-1 : ℤ) else 1) =
      if (s' && decide (a.1 = r - 1)) then (-1 : ℤ) else 1
    dsimp only [s']
    by_cases ha : a.1 = r - 1
    · simp only [ha, ↓reduceIte, decide_true, Bool.and_true]
      by_cases hpar : r % 2 = 0
      · have h1 : (if r % 2 = 0 then s else !s) = s := by simp [hpar]
        have h2 : decide (r % 2 = 1) = false := decide_eq_false (by omega)
        rw [h1, h2]; cases s <;> decide
      · have h1 : (if r % 2 = 0 then s else !s) = !s := by simp [hpar]
        have h2 : decide (r % 2 = 1) = true := decide_eq_true (by omega)
        rw [h1, h2]; cases s <;> decide
    · simp only [ha, ↓reduceIte, decide_false, Bool.and_false, Bool.false_eq_true, neg_neg]
  rw [hwt_eq] at hφ_wt
  exact iso_of_isSimple_same_hw hSd hSimp' hφ0 hφ_wt hφ_E hx0 hx_wt hx_E

end CategoryTheory
