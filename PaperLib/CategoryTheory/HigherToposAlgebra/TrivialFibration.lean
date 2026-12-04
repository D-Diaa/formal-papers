module

public import PaperLib.CategoryTheory.HigherToposAlgebra.FilteredFiber
public import PaperLib.AlgebraicTopology.Quasicategory.Limit
public import PaperLib.AlgebraicTopology.Quasicategory.RelativeSlice
public import PaperLib.CategoryTheory.InfinityCategory.TerminalPermanence

import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Right/Left Fibrations with Contractible Fibers Are Trivial Fibrations

This module establishes the boundary gluing helpers and proves that every right or left fibration
with weakly contractible fibers is a trivial fibration:

- `SSet.boundaryDescOne`, `SSet.boundaryDesc`: gluing morphisms out of `∂Δ[1]` and `∂Δ[d + 2]`.
- `SSet.rlp_monomorphisms_of_rightFibration`: every right fibration `q : P ⟶ B` whose fibers
  `fiber q b` are weakly contractible has the right lifting property against all monomorphisms.
- `SSet.rlp_monomorphisms_of_leftFibration`: dual statement for left fibrations.
- `SSet.isTerminalVertex_of_forall_isWeaklyContractible_rightMappingSpace` and
  `SSet.isInitialVertex_of_forall_isWeaklyContractible_leftMappingSpace`.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
  MorphismProperty

open scoped SSet.modelCategoryQuillen

namespace SSet

/-! ### 1. Boundary Gluing -/

section BoundaryDesc

/-- Gluing a morphism `∂Δ[1] ⟶ X` from its two vertices (face `0` skips `0`, face `1` skips `1`). -/
noncomputable def boundaryDescOne {X : SSet.{u}} (f₀ f₁ : Δ[0] ⟶ X) :
    (∂Δ[1] : SSet.{u}) ⟶ X := by
  have hsq : Subcomplex.BicartSq (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
      (stdSimplex.face {0}ᶜ) (stdSimplex.face {1}ᶜ) ∂Δ[1] :=
    { sup_eq := by
        rw [boundary_eq_iSup]
        apply le_antisymm
        · exact sup_le (le_iSup (fun i : Fin 2 ↦ stdSimplex.face {i}ᶜ) 0)
            (le_iSup (fun i : Fin 2 ↦ stdSimplex.face {i}ᶜ) 1)
        · refine iSup_le fun i ↦ ?_
          fin_cases i
          · exact le_sup_left
          · exact le_sup_right
      inf_eq := by
        ext ⟨m⟩ s
        cases m using SimplexCategory.rec with | _ k =>
        simp only [Subfunctor.min_obj, Set.mem_inter_iff, stdSimplex.mem_face_iff,
          Finset.mem_compl, Finset.mem_singleton, Subfunctor.bot_obj, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h0 h1
        have hs0 := h0 0
        have hs1 := h1 0
        generalize hv : s 0 = v at hs0 hs1
        fin_cases v <;> tauto }
  exact hsq.isPushout.desc
    ((stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv ≫ f₀)
    ((stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv ≫ f₁)
    (by ext ⟨m⟩ ⟨x, hx⟩; exact False.elim hx)

@[simp]
lemma boundary_ι_zero_boundaryDescOne {X : SSet.{u}} (f₀ f₁ : Δ[0] ⟶ X) :
    boundary.ι (0 : Fin 2) ≫ boundaryDescOne f₀ f₁ = f₀ := by
  rw [← cancel_epi (stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv,
    boundary.faceSingletonComplIso_inv_ι_assoc]
  exact IsPushout.inl_desc _ _ _ _

@[simp]
lemma boundary_ι_one_boundaryDescOne {X : SSet.{u}} (f₀ f₁ : Δ[0] ⟶ X) :
    boundary.ι (1 : Fin 2) ≫ boundaryDescOne f₀ f₁ = f₁ := by
  rw [← cancel_epi (stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv,
    boundary.faceSingletonComplIso_inv_ι_assoc]
  exact IsPushout.inr_desc _ _ _ _

/-- Compatibility condition for faces `f : Fin (d + 3) → (Δ[d + 1] ⟶ X)` to glue into a morphism
`∂Δ[d + 2] ⟶ X`. -/
def BoundaryCompatible {d : ℕ} {X : SSet.{u}} (f : Fin (d + 3) → (Δ[d + 1] ⟶ X)) : Prop :=
  ∀ (j k : Fin (d + 3)) (hjk : j < k),
    stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
      stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k

private lemma stdSimplex_δ_eq {n : ℕ} (i : Fin (n + 2)) :
    (stdSimplex.{u}.δ i : Δ[n] ⟶ Δ[n + 1]) = SSet.stdSimplex.map (SimplexCategory.δ i) := rfl

private lemma horn_le_boundary (n : ℕ) (i : Fin (n + 1)) :
    (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex) ≤ ∂Δ[n] := by
  rw [horn_eq_iSup]
  exact iSup_le fun j ↦ face_singleton_compl_le_boundary j.1

private lemma boundary_bicartSq (d : ℕ) :
    Subcomplex.BicartSq
      (Λ[d + 2, Fin.last (d + 2)] ⊓ stdSimplex.face {Fin.last (d + 2)}ᶜ)
      (Λ[d + 2, Fin.last (d + 2)] : (Δ[d + 2] : SSet.{u}).Subcomplex)
      (stdSimplex.face {Fin.last (d + 2)}ᶜ) ∂Δ[d + 2] where
  sup_eq := by
    apply le_antisymm
    · exact sup_le (horn_le_boundary _ _) (face_singleton_compl_le_boundary _)
    · rw [boundary_eq_iSup]
      refine iSup_le fun j ↦ ?_
      by_cases hj : j = Fin.last (d + 2)
      · subst hj; exact le_sup_right
      · exact le_trans (face_le_horn j (Fin.last (d + 2)) hj) le_sup_left
  inf_eq := rfl

/-- Gluing a morphism `∂Δ[d + 2] ⟶ X` from a compatible family of faces `Δ[d + 1] ⟶ X`. -/
noncomputable def boundaryDesc {d : ℕ} {X : SSet.{u}}
    (f : Fin (d + 3) → (Δ[d + 1] ⟶ X)) (hf : BoundaryCompatible f) :
    (∂Δ[d + 2] : SSet.{u}) ⟶ X := by
  have hhorn : horn.IsCompatible (i := Fin.last (d + 2)) (fun j _ ↦ f j) := by
    rw [horn.isCompatible_iff]
    intro j k _ _ hjk
    exact hf j k hjk
  refine (boundary_bicartSq d).isPushout.desc hhorn.desc
    ((stdSimplex.faceSingletonComplIso (Fin.last (d + 2))).inv ≫ f (Fin.last (d + 2))) ?_
  ext ⟨m⟩ ⟨x, hx⟩
  cases m using SimplexCategory.rec with | _ k =>
  have hxh : x ∈ (Λ[d + 2, Fin.last (d + 2)] : (Δ[d + 2] : SSet.{u}).Subcomplex).obj (op ⦋k⦌) :=
    hx.1
  have hxf : x ∈ (stdSimplex.face {Fin.last (d + 2)}ᶜ : (Δ[d + 2] : SSet.{u}).Subcomplex).obj
      (op ⦋k⦌) := hx.2
  rw [horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hxh
  obtain ⟨⟨j, hj⟩, hxj⟩ := hxh
  obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last hj
  have hface_j : ∀ t : Fin (k + 1), x t ≠ j'.castSucc := by
    intro t
    have := (stdSimplex.mem_face_iff _ _).1 hxj t
    simpa using this
  have hface_last : ∀ t : Fin (k + 1), x t ≠ Fin.last (d + 2) := by
    intro t
    have := (stdSimplex.mem_face_iff _ _).1 hxf t
    simpa using this
  let β : ⦋k⦌ ⟶ ⦋d + 1⦌ := SimplexCategory.Hom.mk
    ⟨fun t ↦ (x t).castPred (hface_last t), fun a b hab ↦ by
      change ((x a).val) ≤ ((x b).val)
      exact (stdSimplex.objEquiv x).toOrderHom.monotone hab⟩
  have hβ_miss : ∀ t : Fin (k + 1), β.toOrderHom t ≠ j' := by
    intro t ht
    apply hface_j t
    apply Fin.ext
    exact (congrArg Fin.val ht).trans (Fin.val_castSucc j').symm
  let γ : ⦋k⦌ ⟶ ⦋d⦌ := SimplexCategory.Hom.mk
    ⟨fun t ↦
      if hlt : (β.toOrderHom t).val < j'.val then
        ⟨(β.toOrderHom t).val, by change _ < d + 1; omega⟩
      else ⟨(β.toOrderHom t).val - 1, by
        have hlt_b : (β.toOrderHom t).val < d + 2 := (β.toOrderHom t).isLt
        have hne : (β.toOrderHom t).val ≠ j'.val := fun h ↦ hβ_miss t (Fin.ext h)
        change _ < d + 1; omega⟩,
      fun a b hab ↦ by
        have hmono : (β.toOrderHom a).val ≤ (β.toOrderHom b).val := β.toOrderHom.monotone hab
        have hnea : (β.toOrderHom a).val ≠ j'.val := fun h ↦ hβ_miss a (Fin.ext h)
        have hneb : (β.toOrderHom b).val ≠ j'.val := fun h ↦ hβ_miss b (Fin.ext h)
        dsimp only
        split_ifs <;> simp only [Fin.mk_le_mk] <;> omega⟩
  have hγ_δ : γ ≫ SimplexCategory.δ j' = β := by
    ext t
    have hne : (β.toOrderHom t).val ≠ j'.val := fun h ↦ hβ_miss t (Fin.ext h)
    change (j'.succAbove (if hlt : (β.toOrderHom t).val < j'.val then
      ⟨(β.toOrderHom t).val, by omega⟩
      else ⟨(β.toOrderHom t).val - 1, by
        have hlt_b : (β.toOrderHom t).val < d + 2 := (β.toOrderHom t).isLt
        omega⟩)).val = (β.toOrderHom t).val
    by_cases hlt : (β.toOrderHom t).val < j'.val
    · rw [dite_eq_left hlt]
      unfold Fin.succAbove
      split_ifs with h
      · rfl
      · exfalso; apply h; exact hlt
    · rw [dite_eq_right hlt]
      unfold Fin.succAbove
      split_ifs with h
      · exfalso; change (β.toOrderHom t).val - 1 < j'.val at h; omega
      · change (β.toOrderHom t).val - 1 + 1 = (β.toOrderHom t).val; omega
  have hβ_δ : β ≫ SimplexCategory.δ (Fin.last (d + 2)) = stdSimplex.objEquiv x := by
    ext t
    change ((Fin.last (d + 2)).succAbove (β.toOrderHom t)).val = (x t).val
    rw [Fin.succAbove_last]
    rfl
  have hfac₁ : SSet.stdSimplex.map γ ≫ stdSimplex.δ j' ≫ stdSimplex.δ (Fin.last (d + 2)) =
      yonedaEquiv.symm x := by
    simp only [stdSimplex_δ_eq, ← Functor.map_comp, ← Category.assoc, hγ_δ, hβ_δ]
    exact yonedaEquiv.injective (by simp [yonedaEquiv_map])
  have hfac₂ : SSet.stdSimplex.map γ ≫ stdSimplex.δ (Fin.last (d + 1)) ≫
      stdSimplex.δ j'.castSucc = yonedaEquiv.symm x := by
    have hδ : stdSimplex.δ (Fin.last (d + 1)) ≫ stdSimplex.δ j'.castSucc =
        stdSimplex.δ j' ≫ stdSimplex.δ (Fin.last (d + 2)) := by
      have := stdSimplex.δ_comp_δ (n := d) (i := j') (j := Fin.last (d + 1)) (Fin.le_last j')
      simpa using this.symm
    rw [hδ, hfac₁]
  have hj_ne : j'.castSucc ≠ Fin.last (d + 2) := hj
  have hx_l : (Subcomplex.homOfLE inf_le_left :
      ((Λ[d + 2, Fin.last (d + 2)] ⊓ stdSimplex.face {Fin.last (d + 2)}ᶜ :
        (Δ[d + 2] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
      (Λ[d + 2, Fin.last (d + 2)] : SSet.{u})).app (op ⦋k⦌) ⟨x, hx⟩ =
      (SSet.stdSimplex.map γ ≫ stdSimplex.δ (Fin.last (d + 1)) ≫
        horn.ι (Fin.last (d + 2)) j'.castSucc hj_ne).app (op ⦋k⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) := by
    apply Subtype.ext
    have hfac₂' : (SSet.stdSimplex.map γ ≫ stdSimplex.δ (Fin.last (d + 1)) ≫
        horn.ι (Fin.last (d + 2)) j'.castSucc hj_ne) ≫ Λ[d + 2, Fin.last (d + 2)].ι =
        yonedaEquiv.symm x := by
      rw [Category.assoc, Category.assoc, horn.ι_ι]; exact hfac₂
    have h1 := congrArg (fun u : Δ[k] ⟶ Δ[d + 2] ↦
      u.app (op ⦋k⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))) hfac₂'.symm
    exact (by simp : x = (yonedaEquiv.symm x).app (op ⦋k⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))).trans h1
  have hx_r : (Subcomplex.homOfLE inf_le_right :
      ((Λ[d + 2, Fin.last (d + 2)] ⊓ stdSimplex.face {Fin.last (d + 2)}ᶜ :
        (Δ[d + 2] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
      (stdSimplex.face {Fin.last (d + 2)}ᶜ : SSet.{u})).app (op ⦋k⦌) ⟨x, hx⟩ =
      (SSet.stdSimplex.map γ ≫ stdSimplex.δ j' ≫
        (stdSimplex.faceSingletonComplIso (Fin.last (d + 2))).hom).app (op ⦋k⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) := by
    apply Subtype.ext
    have hcomp : (stdSimplex.faceSingletonComplIso (Fin.last (d + 2))).hom ≫
        (stdSimplex.face {Fin.last (d + 2)}ᶜ).ι = stdSimplex.δ (Fin.last (d + 2)) := by
      rw [← boundary.faceι_ι, ← boundary.faceSingletonComplIso_inv_ι_assoc,
        Iso.hom_inv_id_assoc, boundary.ι_ι]
    have hfac₁' : (SSet.stdSimplex.map γ ≫ stdSimplex.δ j' ≫
        (stdSimplex.faceSingletonComplIso (Fin.last (d + 2))).hom) ≫
        (stdSimplex.face {Fin.last (d + 2)}ᶜ).ι = yonedaEquiv.symm x := by
      rw [Category.assoc, Category.assoc, hcomp]; exact hfac₁
    have h1 := congrArg (fun u : Δ[k] ⟶ Δ[d + 2] ↦
      u.app (op ⦋k⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))) hfac₁'.symm
    exact (by simp : x = (yonedaEquiv.symm x).app (op ⦋k⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))).trans h1
  have hcomp_eq : stdSimplex.δ (Fin.last (d + 1)) ≫ f j'.castSucc =
      stdSimplex.δ j' ≫ f (Fin.last (d + 2)) := by
    have := hf j'.castSucc (Fin.last (d + 2)) (Fin.castSucc_lt_last j')
    simpa [Fin.pred_last, Fin.castPred_castSucc] using this
  change hhorn.desc.app (op ⦋k⦌)
      ((Subcomplex.homOfLE inf_le_left).app (op ⦋k⦌) ⟨x, hx⟩) =
    ((stdSimplex.faceSingletonComplIso (Fin.last (d + 2))).inv ≫
      f (Fin.last (d + 2))).app (op ⦋k⦌)
      ((Subcomplex.homOfLE inf_le_right).app (op ⦋k⦌) ⟨x, hx⟩)
  rw [hx_l, hx_r]
  have hL : (SSet.stdSimplex.map γ ≫ stdSimplex.δ (Fin.last (d + 1)) ≫
      horn.ι (Fin.last (d + 2)) j'.castSucc hj_ne) ≫ hhorn.desc =
      SSet.stdSimplex.map γ ≫ stdSimplex.δ (Fin.last (d + 1)) ≫ f j'.castSucc := by
    rw [Category.assoc, Category.assoc, hhorn.ι_desc]
  have hR : (SSet.stdSimplex.map γ ≫ stdSimplex.δ j' ≫
      (stdSimplex.faceSingletonComplIso (Fin.last (d + 2))).hom) ≫
      ((stdSimplex.faceSingletonComplIso (Fin.last (d + 2))).inv ≫ f (Fin.last (d + 2))) =
      SSet.stdSimplex.map γ ≫ stdSimplex.δ j' ≫ f (Fin.last (d + 2)) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hmid : SSet.stdSimplex.map γ ≫ stdSimplex.δ (Fin.last (d + 1)) ≫ f j'.castSucc =
      SSet.stdSimplex.map γ ≫ stdSimplex.δ j' ≫ f (Fin.last (d + 2)) := by
    rw [hcomp_eq]
  exact congrArg (fun u : Δ[k] ⟶ X ↦ u.app (op ⦋k⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)))
    (hL.trans (hmid.trans hR.symm))

@[simp]
lemma boundary_ι_boundaryDesc {d : ℕ} {X : SSet.{u}}
    (f : Fin (d + 3) → (Δ[d + 1] ⟶ X)) (hf : BoundaryCompatible f) (k : Fin (d + 3)) :
    boundary.ι k ≫ boundaryDesc f hf = f k := by
  by_cases hk : k = Fin.last (d + 2)
  · subst hk
    rw [← cancel_epi (stdSimplex.faceSingletonComplIso (Fin.last (d + 2))).inv,
      boundary.faceSingletonComplIso_inv_ι_assoc]
    exact IsPushout.inr_desc _ _ _ _
  · have hι : boundary.ι k = horn.ι (Fin.last (d + 2)) k hk ≫
        Subcomplex.homOfLE (horn_le_boundary (d + 2) (Fin.last (d + 2))) := by
      rw [← cancel_mono ∂Δ[d + 2].ι, Category.assoc, Subcomplex.homOfLE_ι,
        horn.ι_ι, boundary.ι_ι]
    rw [hι, Category.assoc]
    have hinl : Subcomplex.homOfLE (horn_le_boundary (d + 2) (Fin.last (d + 2))) ≫
        boundaryDesc f hf = (horn.IsCompatible.desc (i := Fin.last (d + 2)) (f := fun j _ ↦ f j)
          (by rw [horn.isCompatible_iff]; intro a b _ _ hab; exact hf a b hab)) :=
      IsPushout.inl_desc _ _ _ _
    rw [hinl, horn.IsCompatible.ι_desc]

end BoundaryDesc

/-! ### 2. Contractible-Fiber Right and Left Fibrations Are Trivial Fibrations -/

section RightLeftFibrationTrivial

private lemma lift_boundary_const {P : SSet.{u}} {m n : ℕ} (q : P ⟶ Δ[m])
    (hfib : ∀ v : (Δ[m] : SSet.{u}) _⦋0⦌,
      (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from (fiber q v : SSet.{u})))
    (c : Fin (m + 1)) (f : (∂Δ[n] : SSet.{u}) ⟶ P)
    (hf : f ≫ q = ∂Δ[n].ι ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋m⦌ c)) :
    ∃ g : Δ[n] ⟶ P, ∂Δ[n].ι ≫ g = f ∧
      g ≫ q = SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋m⦌ c) := by
  let v : (Δ[m] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm c
  have hconst_eq : SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋m⦌ c) =
      (SSet.const v : Δ[n] ⟶ Δ[m]) := by
    ext ⟨k⟩ x; cases k using SimplexCategory.rec with | _ k =>
    exact stdSimplex.ext _ _ fun _ ↦ rfl
  rw [hconst_eq, comp_const] at hf
  have hle : Subcomplex.range f ≤ fiber q v := (range_le_fiber_iff f q v).2 hf
  let f₀ : (∂Δ[n] : SSet.{u}) ⟶ (fiber q v : SSet.{u}) := Subcomplex.lift f hle
  have := hfib v ∂Δ[n].ι (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq f₀ ∂Δ[n].ι (stdSimplex.isTerminalObj₀.from (fiber q v : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from Δ[n]) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨sq.lift ≫ (fiber q v).ι, ?_, ?_⟩
  · rw [sq.fac_left_assoc]; exact Subcomplex.lift_ι f hle
  · rw [Category.assoc, hconst_eq]
    have hfq : (fiber q v).ι ≫ q = SSet.const v := by
      rw [← range_le_fiber_iff]; rintro _ _ ⟨x, rfl⟩; exact x.2
    rw [hfq, comp_const]

private lemma simCat_δ_comp_σ_lt {n : ℕ} {k : Fin (n + 3)} {r : Fin (n + 2)}
    (hkr : k.val < r.val) :
    SimplexCategory.δ k ≫ SimplexCategory.σ r =
      SimplexCategory.σ ⟨r.val - 1, by omega⟩ ≫
        SimplexCategory.δ (k.castPred (by
          intro h; have := congrArg Fin.val h; simp at this; omega)) := by
  have h := SimplexCategory.δ_comp_σ_of_le (n := n)
    (i := k.castPred (by intro h; have := congrArg Fin.val h; simp at this; omega))
    (j := ⟨r.val - 1, by omega⟩) (by change k.val ≤ r.val - 1; omega)
  exact (congrArg₂ (· ≫ ·) (congrArg SimplexCategory.δ (Fin.castSucc_castPred _ _).symm)
    (congrArg SimplexCategory.σ (Fin.ext (by simp; omega)))).trans h

private lemma simCat_δ_comp_σ_gt {n : ℕ} {k : Fin (n + 3)} {r : Fin (n + 2)}
    (hrk : r.val + 1 < k.val) (hr_lt : r.val < n + 1) :
    SimplexCategory.δ k ≫ SimplexCategory.σ r =
      SimplexCategory.σ ⟨r.val, hr_lt⟩ ≫
        SimplexCategory.δ (k.pred (by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega)) := by
  have h := SimplexCategory.δ_comp_σ_of_gt (n := n)
    (i := k.pred (by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega))
    (j := ⟨r.val, hr_lt⟩) (by change r.val < k.val - 1; omega)
  exact (congrArg₂ (· ≫ ·) (congrArg SimplexCategory.δ (Fin.succ_pred _ _).symm)
    (congrArg SimplexCategory.σ (Fin.ext rfl))).trans h

private lemma simCat_δ_comp_σ_eq_id {n : ℕ} {k : Fin (n + 2)} {r : Fin (n + 1)}
    (h : k.val = r.val ∨ k.val = r.val + 1) :
    SimplexCategory.δ k ≫ SimplexCategory.σ r = 𝟙 ⦋n⦌ := by
  rcases h with h | h
  · exact SimplexCategory.δ_comp_σ_self' (Fin.ext h)
  · exact SimplexCategory.δ_comp_σ_succ' (Fin.ext h)

private lemma lift_boundary_over_stdSimplex_step {P : SSet.{u}} {m d : ℕ} (q : P ⟶ Δ[m])
    [RightFibration q]
    (hfib : ∀ v : (Δ[m] : SSet.{u}) _⦋0⦌,
      (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from (fiber q v : SSet.{u})))
    (W : ℕ) (ih : ∀ (ψ : ⦋d + 2⦌ ⟶ ⦋m⦌),
      (∑ j : Fin (d + 3), (ψ.toOrderHom j).val) < W →
      ∀ (f : (∂Δ[d + 2] : SSet.{u}) ⟶ P),
        f ≫ q = ∂Δ[d + 2].ι ≫ SSet.stdSimplex.map ψ →
        ∃ g : Δ[d + 2] ⟶ P, ∂Δ[d + 2].ι ≫ g = f ∧ g ≫ q = SSet.stdSimplex.map ψ)
    (φ : ⦋d + 2⦌ ⟶ ⦋m⦌) (hW : (∑ j : Fin (d + 3), (φ.toOrderHom j).val) = W)
    (f : (∂Δ[d + 2] : SSet.{u}) ⟶ P) (hf : f ≫ q = ∂Δ[d + 2].ι ≫ SSet.stdSimplex.map φ) :
    ∃ g : Δ[d + 2] ⟶ P, ∂Δ[d + 2].ι ≫ g = f ∧ g ≫ q = SSet.stdSimplex.map φ := by
  by_cases hconst : ∀ j : Fin (d + 3), φ.toOrderHom j = φ.toOrderHom 0
  · have hφ : φ = SimplexCategory.const ⦋d + 2⦌ ⦋m⦌ (φ.toOrderHom 0) := by
      ext j; exact congrArg Fin.val (hconst j)
    rw [hφ] at hf ⊢
    exact lift_boundary_const q hfib (φ.toOrderHom 0) f hf
  · have hex : ∃ r : Fin (d + 2), φ.toOrderHom r.castSucc < φ.toOrderHom r.succ := by
      by_contra hno
      push Not at hno
      apply hconst
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ r hr =>
        have hle1 : φ.toOrderHom r.castSucc ≤ φ.toOrderHom r.succ :=
          φ.toOrderHom.monotone (Fin.castSucc_le_succ r)
        have hle2 : φ.toOrderHom r.succ ≤ φ.toOrderHom r.castSucc := hno r
        exact (le_antisymm hle2 hle1).trans hr
    obtain ⟨r, hr⟩ := hex
    let β : ⦋d + 3⦌ ⟶ ⦋m⦌ := SimplexCategory.σ r.castSucc ≫ φ
    let imiss : Fin (d + 4) := r.succ.castSucc
    let fFace : Fin (d + 3) → (Δ[d + 1] ⟶ P) := fun j ↦ boundary.ι j ≫ f
    have hfFace_q (j : Fin (d + 3)) : fFace j ≫ q =
        SSet.stdSimplex.map (SimplexCategory.δ j ≫ φ) := by
      dsimp [fFace]
      rw [Category.assoc, hf, boundary.ι_ι_assoc, stdSimplex_δ_eq, Functor.map_comp]
    have hfFace_compat : BoundaryCompatible fFace := by
      intro a b hab
      dsimp [fFace]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono ∂Δ[d + 2].ι, Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
      obtain ⟨a', rfl⟩ := a.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hab)
      obtain ⟨b', rfl⟩ := b.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hab)
      rw [Fin.pred_succ, Fin.castPred_castSucc]
      exact (stdSimplex.δ_comp_δ (Fin.castSucc_lt_succ_iff.1 hab)).symm
    have hhorn_last : HasLiftingProperty Λ[d + 2, Fin.last (d + 2)].ι q :=
      (rightFibration_iff_hasLiftingProperty q).1 ‹_› (Fin.last (d + 2)) (Fin.last_pos)
    let sq_σ' : CommSq (Subcomplex.homOfLE (horn_le_boundary (d + 2) (Fin.last (d + 2))) ≫ f)
        Λ[d + 2, Fin.last (d + 2)].ι q (SSet.stdSimplex.map φ) :=
      ⟨by rw [Category.assoc, hf, Subcomplex.homOfLE_ι_assoc]⟩
    let σ' : Δ[d + 2] ⟶ P := sq_σ'.lift
    have hσ'_q : σ' ≫ q = SSet.stdSimplex.map φ := sq_σ'.fac_right
    have hσ'_face (j : Fin (d + 3)) (hj : j ≠ Fin.last (d + 2)) :
        stdSimplex.δ j ≫ σ' = fFace j := by
      have h1 : horn.ι (Fin.last (d + 2)) j hj ≫ Λ[d + 2, Fin.last (d + 2)].ι =
          stdSimplex.δ j := horn.ι_ι _ _ _
      rw [← h1, Category.assoc, sq_σ'.fac_left]
      dsimp [fFace]
      rw [← Category.assoc]
      congr 1
    let gPre : ∀ (k : Fin (d + 4)), k.val < d + 3 → k ≠ imiss → (Δ[d + 2] ⟶ P) :=
      fun k hk_lt hk_ne ↦
        if hlt : k.val < r.val then
          SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val - 1, by omega⟩) ≫
            fFace (k.castPred (by intro h; have := congrArg Fin.val h; simp at this; omega))
        else if heq : k.val = r.val then
          σ'
        else
          SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val, by omega⟩) ≫
            fFace (k.pred (by
              intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega))
    have hgPre_q (k : Fin (d + 4)) (hk_lt : k.val < d + 3) (hk_ne : k ≠ imiss) :
        gPre k hk_lt hk_ne ≫ q = SSet.stdSimplex.map (SimplexCategory.δ k ≫ β) := by
      dsimp only [gPre]
      split_ifs with hlt heq
      · rw [Category.assoc, hfFace_q, ← Functor.map_comp, ← Category.assoc]
        congr 1
        dsimp [β]
        rw [← Category.assoc (SimplexCategory.δ k),
          simCat_δ_comp_σ_lt (n := d + 1) (k := k) (r := r.castSucc) (by simpa using hlt)]
        rfl
      · rw [hσ'_q]; congr 1
        dsimp [β]
        rw [← Category.assoc (SimplexCategory.δ k),
          simCat_δ_comp_σ_eq_id (n := d + 2) (k := k) (r := r.castSucc)
            (Or.inl (by simpa using heq)), Category.id_comp]
      · have hrk : r.castSucc.val + 1 < k.val := by
          have hne : k.val ≠ r.val + 1 := fun h ↦ hk_ne (Fin.ext h)
          simp only [Fin.val_castSucc]; omega
        rw [Category.assoc, hfFace_q, ← Functor.map_comp, ← Category.assoc]
        congr 1
        dsimp [β]
        rw [← Category.assoc (SimplexCategory.δ k),
          simCat_δ_comp_σ_gt (n := d + 1) (k := k) (r := r.castSucc) hrk (by simp; omega)]
        rfl
    have hgPre_compat : ∀ (j k : Fin (d + 4)) (hj_lt : j.val < d + 3) (hk_lt : k.val < d + 3)
        (hj : j ≠ imiss) (hk : k ≠ imiss) (hjk : j < k),
        stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ gPre j hj_lt hj =
          stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ gPre k hk_lt hk := by
      intro j k hj_lt hk_lt hj hk hjk
      have hjne : j.val ≠ r.val + 1 := fun h ↦ hj (Fin.ext h)
      have hkne : k.val ≠ r.val + 1 := fun h ↦ hk (Fin.ext h)
      dsimp only [gPre]
      split_ifs with hj1 hj2 hk1 hk2 hk3 hk4
      · -- j < k < r
        have h1 : stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val - 1, by omega⟩) =
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val - 2, by omega⟩) ≫
              stdSimplex.δ ⟨k.val - 1, by omega⟩ := by
          simp only [stdSimplex_δ_eq, ← Functor.map_comp]; congr 1
          have := simCat_δ_comp_σ_lt (n := d) (k := k.pred (Fin.ne_zero_of_lt hjk))
            (r := ⟨r.val - 1, by omega⟩) (by simp [Fin.val_pred]; omega)
          exact this.trans (congrArg₂ (· ≫ ·)
            (congrArg SimplexCategory.σ (Fin.ext (by simp; omega)))
            (congrArg SimplexCategory.δ (Fin.ext (by simp [Fin.coe_castPred, Fin.val_pred]))))
        have h2 : stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val - 1, by omega⟩) =
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val - 2, by omega⟩) ≫
              stdSimplex.δ ⟨j.val, by omega⟩ := by
          simp only [stdSimplex_δ_eq, ← Functor.map_comp]; congr 1
          have := simCat_δ_comp_σ_lt (n := d) (k := j.castPred (Fin.ne_last_of_lt hjk))
            (r := ⟨r.val - 1, by omega⟩) (by simp [Fin.coe_castPred]; omega)
          exact this.trans (congrArg₂ (· ≫ ·)
            (congrArg SimplexCategory.σ (Fin.ext (by simp; omega)))
            (congrArg SimplexCategory.δ (Fin.ext (by simp [Fin.coe_castPred]))))
        rw [← Category.assoc (stdSimplex.δ _), ← Category.assoc (stdSimplex.δ _),
          h1, h2, Category.assoc, Category.assoc]
        congr 1
        have hlt_jk : j.castPred (by intro h; have := congrArg Fin.val h; simp at this; omega) <
            k.castPred (by intro h; have := congrArg Fin.val h; simp at this; omega) := hjk
        exact hfFace_compat _ _ hlt_jk
      · -- j < r, k = r
        have h1 : stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val - 1, by omega⟩) = 𝟙 _ := by
          rw [stdSimplex_δ_eq, ← Functor.map_comp,
            simCat_δ_comp_σ_eq_id (Or.inl (by simp; omega)), CategoryTheory.Functor.map_id]
        rw [← Category.assoc (stdSimplex.δ _), h1, Category.id_comp,
          hσ'_face _ (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      · -- j < r, r + 1 < k < d + 3
        have h1 : stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val - 1, by omega⟩) =
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val - 1, by omega⟩) ≫
              stdSimplex.δ ⟨k.val - 2, by omega⟩ := by
          simp only [stdSimplex_δ_eq, ← Functor.map_comp]; congr 1
          have := simCat_δ_comp_σ_gt (n := d) (k := k.pred (Fin.ne_zero_of_lt hjk))
            (r := ⟨r.val - 1, by omega⟩) (by simp; omega) (by simp; omega)
          exact this.trans (congrArg₂ (· ≫ ·)
            (congrArg SimplexCategory.σ (Fin.ext (by simp)))
            (congrArg SimplexCategory.δ (Fin.ext (by simp; omega))))
        have h2 : stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val, by omega⟩) =
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val - 1, by omega⟩) ≫
              stdSimplex.δ ⟨j.val, by omega⟩ := by
          simp only [stdSimplex_δ_eq, ← Functor.map_comp]; congr 1
          have := simCat_δ_comp_σ_lt (n := d) (k := j.castPred (Fin.ne_last_of_lt hjk))
            (r := ⟨r.val, by omega⟩) (by simp; omega)
          exact this.trans (congrArg₂ (· ≫ ·)
            (congrArg SimplexCategory.σ (Fin.ext (by simp)))
            (congrArg SimplexCategory.δ (Fin.ext (by simp [Fin.coe_castPred]))))
        rw [← Category.assoc (stdSimplex.δ _), ← Category.assoc (stdSimplex.δ _),
          h1, h2, Category.assoc, Category.assoc]
        congr 1
        have hlt_jk : j.castPred (by intro h; have := congrArg Fin.val h; simp at this; omega) <
            k.pred (by
              intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega) := by
          change j.val < k.val - 1; omega
        exact hfFace_compat _ _ hlt_jk
      · omega
      · omega
      · -- j = r, r + 1 < k < d + 3
        have h2 : stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val, by omega⟩) = 𝟙 _ := by
          rw [stdSimplex_δ_eq, ← Functor.map_comp,
            simCat_δ_comp_σ_eq_id (Or.inl (by simp; omega)), CategoryTheory.Functor.map_id]
        rw [← Category.assoc (stdSimplex.δ _), h2, Category.id_comp,
          hσ'_face _ (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      · omega
      · omega
      · -- r + 1 < j < k < d + 3
        have h1 : stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val, by omega⟩) =
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val, by omega⟩) ≫
              stdSimplex.δ ⟨k.val - 2, by omega⟩ := by
          simp only [stdSimplex_δ_eq, ← Functor.map_comp]; congr 1
          have := simCat_δ_comp_σ_gt (n := d) (k := k.pred (Fin.ne_zero_of_lt hjk))
            (r := ⟨r.val, by omega⟩) (by simp; omega) (by simp; omega)
          exact this.trans (congrArg₂ (· ≫ ·)
            (congrArg SimplexCategory.σ (Fin.ext (by simp)))
            (congrArg SimplexCategory.δ (Fin.ext (by simp; omega))))
        have h2 : stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val, by omega⟩) =
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val, by omega⟩) ≫
              stdSimplex.δ ⟨j.val - 1, by omega⟩ := by
          simp only [stdSimplex_δ_eq, ← Functor.map_comp]; congr 1
          have := simCat_δ_comp_σ_gt (n := d) (k := j.castPred (Fin.ne_last_of_lt hjk))
            (r := ⟨r.val, by omega⟩) (by simp; omega) (by simp; omega)
          exact this.trans (congrArg₂ (· ≫ ·)
            (congrArg SimplexCategory.σ (Fin.ext (by simp)))
            (congrArg SimplexCategory.δ (Fin.ext (by simp [Fin.coe_castPred]))))
        rw [← Category.assoc (stdSimplex.δ _), ← Category.assoc (stdSimplex.δ _),
          h1, h2, Category.assoc, Category.assoc]
        congr 1
        have hlt_jk : j.pred (by
            intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega) <
            k.pred (by
            intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega) := by
          change j.val - 1 < k.val - 1; omega
        exact hfFace_compat _ _ hlt_jk
    -- Build boundary hFace for the last face g_{d+3} over α' = δ(last) ≫ β
    let α' : ⦋d + 2⦌ ⟶ ⦋m⦌ := SimplexCategory.δ (Fin.last (d + 3)) ≫ β
    have hα'_lt : (∑ j : Fin (d + 3), (α'.toOrderHom j).val) < W := by
      rw [← hW]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨r.succ, Finset.mem_univ _, ?_⟩
      · have hle : (SimplexCategory.δ (Fin.last (d + 3)) ≫
            SimplexCategory.σ r.castSucc).toOrderHom j ≤ j := by
          change (Fin.predAbove r.castSucc
            (Fin.succAbove (Fin.last (d + 3)) j)).val ≤ j.val
          rw [Fin.succAbove_last]
          by_cases h : j.castSucc ≤ r.castSucc.castSucc
          · rw [Fin.predAbove_of_le_castSucc _ _ h, Fin.castPred_castSucc]
          · rw [Fin.predAbove_of_castSucc_lt _ _ (not_le.1 h)]
            exact Nat.sub_le _ _
        exact φ.toOrderHom.monotone hle
      · have heq : (SimplexCategory.δ (Fin.last (d + 3)) ≫
            SimplexCategory.σ r.castSucc).toOrderHom r.succ = r.castSucc := by
          apply Fin.ext
          change (Fin.predAbove r.castSucc
            (Fin.succAbove (Fin.last (d + 3)) r.succ)).val = r.val
          rw [Fin.succAbove_last,
            Fin.predAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
          simp
        change (φ.toOrderHom ((SimplexCategory.δ (Fin.last (d + 3)) ≫
          SimplexCategory.σ r.castSucc).toOrderHom r.succ)).val < (φ.toOrderHom r.succ).val
        rw [heq]; exact hr
    let hFace : Fin (d + 3) → (Δ[d + 1] ⟶ P) := fun j ↦
      if hj : j = r.succ then fFace (Fin.last (d + 2))
      else stdSimplex.δ (Fin.last (d + 2)) ≫
        gPre j.castSucc j.isLt (fun h ↦ hj (Fin.ext (by
          have := congrArg Fin.val h; simpa [imiss] using this)))
    have hδ_last_comp (i : Fin (d + 2)) :
        stdSimplex.δ i ≫ stdSimplex.δ (Fin.last (d + 2)) =
          stdSimplex.δ (Fin.last (d + 1)) ≫ stdSimplex.δ i.castSucc := by
      simpa using stdSimplex.δ_comp_δ (n := d) (i := i) (j := Fin.last (d + 1)) (Fin.le_last i)
    have hFace_compat : BoundaryCompatible hFace := by
      intro a b hab
      dsimp only [hFace]
      split_ifs with ha hb hb'
      · exact absurd (ha.trans hb.symm) hab.ne
      · -- a = r.succ < b
        subst ha
        rw [← Category.assoc (stdSimplex.δ (r.succ.castPred (Fin.ne_last_of_lt hab))),
          hδ_last_comp, Category.assoc]
        have hb_gt : r.val + 1 < b.val := by simpa [Fin.lt_def] using hab
        have hgb : gPre b.castSucc b.isLt (fun h ↦ hb (Fin.ext (by
            have := congrArg Fin.val h; simpa [imiss] using this))) =
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val, by omega⟩) ≫
              fFace (b.castSucc.pred (by
                intro h; have := congrArg Fin.val h
                simp only [Fin.val_castSucc, Fin.val_zero] at this; omega)) := by
          dsimp only [gPre]
          rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega)]
        rw [hgb, ← Category.assoc (stdSimplex.δ (r.succ.castPred (Fin.ne_last_of_lt hab)).castSucc)]
        have hδσ : stdSimplex.δ (r.succ.castPred (Fin.ne_last_of_lt hab)).castSucc ≫
            SSet.stdSimplex.map (SimplexCategory.σ ⟨r.val, by omega⟩) = 𝟙 _ := by
          rw [stdSimplex_δ_eq, ← Functor.map_comp,
            simCat_δ_comp_σ_eq_id (Or.inr (by simp)), CategoryTheory.Functor.map_id]
        rw [hδσ, Category.id_comp]
        have hlt_b : b.castSucc.pred (by
            intro h; have := congrArg Fin.val h
            simp only [Fin.val_castSucc, Fin.val_zero] at this; omega) <
            Fin.last (d + 2) := by
          change b.val - 1 < d + 2; omega
        have hcompat_f := hfFace_compat _ (Fin.last (d + 2)) hlt_b
        have hpred : (b.castSucc.pred (by
            intro h; have := congrArg Fin.val h
            simp only [Fin.val_castSucc, Fin.val_zero] at this; omega)).castPred
            (Fin.ne_last_of_lt hlt_b) = b.pred (Fin.ne_zero_of_lt hab) :=
          Fin.ext (by simp)
        simpa [Fin.pred_last, hpred] using hcompat_f.symm
      · -- a < b = r.succ
        subst hb'
        rw [← Category.assoc (stdSimplex.δ _), hδ_last_comp, Category.assoc]
        have ha_le : a.val ≤ r.val := by
          have : a.val < r.val + 1 := hab
          omega
        have hga_face : stdSimplex.δ (r.succ.pred (Fin.ne_zero_of_lt hab)).castSucc ≫
            gPre a.castSucc a.isLt (fun h ↦ ha (Fin.ext (by
              have := congrArg Fin.val h; simpa [imiss] using this))) = fFace a := by
          dsimp only [gPre]
          split_ifs with hlt heq
          · rw [← Category.assoc (stdSimplex.δ _), stdSimplex_δ_eq, ← Functor.map_comp,
              simCat_δ_comp_σ_eq_id (Or.inr (by simp; omega)), CategoryTheory.Functor.map_id,
              Category.id_comp]
            rfl
          · rw [hσ'_face _ (by intro h; have := congrArg Fin.val h; simp at this; omega)]
            congr 1; apply Fin.ext; simp only [Fin.val_castSucc] at heq ⊢; simp; omega
          · simp only [Fin.val_castSucc] at hlt heq; omega
        rw [hga_face]
        have hlt_a : a < Fin.last (d + 2) := by
          change a.val < d + 2; omega
        have hcompat_f := hfFace_compat a (Fin.last (d + 2)) hlt_a
        simpa [Fin.pred_last] using hcompat_f
      · -- a ≠ r.succ, b ≠ r.succ
        rw [← Category.assoc (stdSimplex.δ _), ← Category.assoc (stdSimplex.δ _),
          hδ_last_comp, hδ_last_comp, Category.assoc, Category.assoc]
        congr 1
        have hcompat_g := hgPre_compat a.castSucc b.castSucc a.isLt b.isLt
          (fun h ↦ ha (Fin.ext (by have := congrArg Fin.val h; simpa [imiss] using this)))
          (fun h ↦ hb' (Fin.ext (by have := congrArg Fin.val h; simpa [imiss] using this)))
          (Fin.castSucc_lt_castSucc_iff.2 hab)
        have hpred : (b.pred (Fin.ne_zero_of_lt hab)).castSucc =
            b.castSucc.pred (Fin.ne_zero_of_lt (Fin.castSucc_lt_castSucc_iff.2 hab)) := by
          apply Fin.ext; simp
        have hcastPred : (a.castPred (Fin.ne_last_of_lt hab)).castSucc =
            a.castSucc.castPred (Fin.ne_last_of_lt (Fin.castSucc_lt_castSucc_iff.2 hab)) := by
          apply Fin.ext; simp
        rw [hpred, hcastPred]
        exact hcompat_g
    let hBdy : (∂Δ[d + 2] : SSet.{u}) ⟶ P := boundaryDesc hFace hFace_compat
    have hhBdy_q : hBdy ≫ q = ∂Δ[d + 2].ι ≫ SSet.stdSimplex.map α' := by
      apply boundary.hom_ext
      intro j
      rw [← Category.assoc, boundary_ι_boundaryDesc, boundary.ι_ι_assoc,
        stdSimplex_δ_eq, ← Functor.map_comp]
      dsimp only [hFace]
      split_ifs with hj
      · subst hj
        rw [hfFace_q]
        congr 1
        dsimp [α', β]
        have hδ : SimplexCategory.δ r.succ ≫ SimplexCategory.δ (Fin.last (d + 3)) =
            SimplexCategory.δ (Fin.last (d + 2)) ≫ SimplexCategory.δ imiss := by
          simpa [imiss] using
            SimplexCategory.δ_comp_δ (n := d + 1) (i := r.succ)
              (j := Fin.last (d + 2)) (Fin.le_last r.succ)
        rw [← Category.assoc, hδ, Category.assoc, ← Category.assoc (SimplexCategory.δ imiss),
          simCat_δ_comp_σ_eq_id (Or.inr (by simp [imiss])), Category.id_comp]
      · rw [Category.assoc,
          hgPre_q j.castSucc j.isLt (fun h ↦ hj (Fin.ext (by
            have := congrArg Fin.val h; simpa [imiss] using this))),
          stdSimplex_δ_eq, ← Functor.map_comp]
        congr 1
        dsimp [α']
        rw [← Category.assoc (SimplexCategory.δ (Fin.last (d + 2))),
          ← Category.assoc (SimplexCategory.δ j)]
        congr 1
        simpa using (SimplexCategory.δ_comp_δ (n := d + 1) (i := j)
          (j := Fin.last (d + 2)) (Fin.le_last j)).symm
    obtain ⟨gLast, hgLast_bdy, hgLast_q⟩ := ih α' hα'_lt hBdy hhBdy_q
    -- Assemble all faces g_k (k ≠ imiss) of Λ[d + 3, imiss]
    let gHorn : ∀ (k : Fin (d + 4)), k ≠ imiss → (Δ[d + 2] ⟶ P) := fun k hk ↦
      if hlt : k.val < d + 3 then gPre k hlt hk else gLast
    have hgHorn_compat : horn.IsCompatible gHorn := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      have hj_lt : j.val < d + 3 := by
        have := hjk; change j.val < k.val at this; omega
      dsimp only [gHorn]
      rw [dite_eq_left hj_lt]
      by_cases hk_lt : k.val < d + 3
      · rw [dite_eq_left hk_lt]
        exact hgPre_compat j k hj_lt hk_lt hj hk hjk
      · rw [dite_eq_right hk_lt]
        have hk_last : k = Fin.last (d + 3) := Fin.ext (by simp [Fin.val_last]; omega)
        subst hk_last
        obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
        have hj'_ne : j' ≠ r.succ := fun h ↦ hj (by rw [h])
        rw [Fin.pred_last, Fin.castPred_castSucc]
        have := congrArg (fun u ↦ boundary.ι j' ≫ u) hgLast_bdy
        rw [boundary.ι_ι_assoc, boundary_ι_boundaryDesc] at this
        dsimp only [hFace] at this
        rw [dite_eq_right hj'_ne] at this
        exact this.symm
    have hhorn_imiss : HasLiftingProperty Λ[d + 3, imiss].ι q :=
      (rightFibration_iff_hasLiftingProperty q).1 ‹_› imiss (by simp [imiss, Fin.lt_def])
    let sq_Φ : CommSq hgHorn_compat.desc Λ[d + 3, imiss].ι q (SSet.stdSimplex.map β) :=
      ⟨horn.hom_ext _ _ fun k hk ↦ by
        rw [← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, ← yonedaEquiv_comp]
        congr 1
        rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc, stdSimplex_δ_eq, ← Functor.map_comp]
        dsimp only [gHorn]
        split_ifs with hlt
        · exact hgPre_q k hlt hk
        · have hk_last : k = Fin.last (d + 3) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hk_last; exact hgLast_q⟩
    let Φ : Δ[d + 3] ⟶ P := sq_Φ.lift
    refine ⟨stdSimplex.δ imiss ≫ Φ, ?_, ?_⟩
    · apply boundary.hom_ext
      intro j
      rw [boundary.ι_ι_assoc]
      by_cases hj : j.val ≤ r.val
      · have hδ : stdSimplex.δ j ≫ stdSimplex.δ imiss =
            stdSimplex.δ r.castSucc ≫ stdSimplex.δ j.castSucc := by
          have := stdSimplex.δ_comp_δ (n := d + 1) (i := j) (j := r.castSucc) hj
          simpa [imiss] using this
        have hj_ne : j.castSucc ≠ imiss := by
          intro h; have := congrArg Fin.val h; simp [imiss] at this; omega
        have hΦj : stdSimplex.δ j.castSucc ≫ Φ = gHorn j.castSucc hj_ne := by
          rw [← horn.ι_ι imiss j.castSucc hj_ne, Category.assoc, sq_Φ.fac_left,
            horn.IsCompatible.ι_desc]
        rw [← Category.assoc, hδ, Category.assoc, hΦj]
        dsimp only [gHorn, gPre]
        rw [dite_eq_left (show j.castSucc.val < d + 3 from j.isLt)]
        split_ifs with hlt heq
        · rw [← Category.assoc (stdSimplex.δ _), stdSimplex_δ_eq, ← Functor.map_comp,
            simCat_δ_comp_σ_eq_id (Or.inr (by simp; omega)), CategoryTheory.Functor.map_id,
            Category.id_comp]
          rfl
        · rw [hσ'_face _ (by intro h; have := congrArg Fin.val h; simp at this; omega)]
          congr 1; apply Fin.ext; simp only [Fin.val_castSucc] at heq ⊢; omega
        · simp only [Fin.val_castSucc] at hlt heq; omega
      · have hδ : stdSimplex.δ j ≫ stdSimplex.δ imiss =
            stdSimplex.δ r.succ ≫ stdSimplex.δ j.succ := by
          have hle : r.succ ≤ j := by change r.val + 1 ≤ j.val; omega
          simpa [imiss] using (stdSimplex.δ_comp_δ (n := d + 1) (i := r.succ) (j := j) hle).symm
        have hj_ne : j.succ ≠ imiss := by
          intro h; have := congrArg Fin.val h; simp [imiss] at this; omega
        have hΦj : stdSimplex.δ j.succ ≫ Φ = gHorn j.succ hj_ne := by
          rw [← horn.ι_ι imiss j.succ hj_ne, Category.assoc, sq_Φ.fac_left,
            horn.IsCompatible.ι_desc]
        rw [← Category.assoc, hδ, Category.assoc, hΦj]
        dsimp only [gHorn]
        by_cases hlt : j.succ.val < d + 3
        · rw [dite_eq_left hlt]
          dsimp only [gPre]
          rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega),
            ← Category.assoc (stdSimplex.δ _), stdSimplex_δ_eq, ← Functor.map_comp,
            simCat_δ_comp_σ_eq_id (Or.inr (by simp)), CategoryTheory.Functor.map_id,
            Category.id_comp]
          rfl
        · rw [dite_eq_right hlt]
          have hj_last : j = Fin.last (d + 2) := Fin.ext (by simp [Fin.val_last] at hlt ⊢; omega)
          subst hj_last
          have := congrArg (fun u ↦ boundary.ι r.succ ≫ u) hgLast_bdy
          rw [boundary.ι_ι_assoc, boundary_ι_boundaryDesc] at this
          dsimp only [hFace] at this
          rw [dite_eq_left rfl] at this
          exact this
    · rw [Category.assoc, sq_Φ.fac_right, stdSimplex_δ_eq, ← Functor.map_comp]
      congr 1
      dsimp [β]
      rw [← Category.assoc, simCat_δ_comp_σ_eq_id (Or.inr (by simp [imiss])), Category.id_comp]

private lemma lift_boundary_over_stdSimplex {P : SSet.{u}} {m : ℕ} (q : P ⟶ Δ[m])
    [RightFibration q]
    (hfib : ∀ v : (Δ[m] : SSet.{u}) _⦋0⦌,
      (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from (fiber q v : SSet.{u})))
    (n : ℕ) (φ : ⦋n⦌ ⟶ ⦋m⦌) (f : (∂Δ[n] : SSet.{u}) ⟶ P)
    (hf : f ≫ q = ∂Δ[n].ι ≫ SSet.stdSimplex.map φ) :
    ∃ g : Δ[n] ⟶ P, ∂Δ[n].ι ≫ g = f ∧ g ≫ q = SSet.stdSimplex.map φ := by
  rcases n with _ | _ | d
  · have hφ : φ = SimplexCategory.const ⦋0⦌ ⦋m⦌ (φ.toOrderHom 0) := by
      ext j; fin_cases j; rfl
    rw [hφ] at hf ⊢
    exact lift_boundary_const q hfib (φ.toOrderHom 0) f hf
  · have hhorn1 : HasLiftingProperty Λ[1, 1].ι q :=
      (rightFibration_iff_hasLiftingProperty q).1 ‹_› (1 : Fin 2) (by decide)
    let sq_σ' : CommSq (Subcomplex.homOfLE (horn_le_boundary 1 1) ≫ f) Λ[1, 1].ι q
        (SSet.stdSimplex.map φ) :=
      ⟨by rw [Category.assoc, hf, Subcomplex.homOfLE_ι_assoc]⟩
    let σ' : Δ[1] ⟶ P := sq_σ'.lift
    have hσ'_0 : stdSimplex.δ (0 : Fin 2) ≫ σ' = boundary.ι (0 : Fin 2) ≫ f := by
      rw [← horn.ι_ι (1 : Fin 2) (0 : Fin 2) (by decide), Category.assoc, sq_σ'.fac_left,
        ← Category.assoc]
      congr 1
    let f_u : (∂Δ[1] : SSet.{u}) ⟶ P :=
      boundaryDescOne (stdSimplex.δ (1 : Fin 2) ≫ σ') (boundary.ι (1 : Fin 2) ≫ f)
    have hf_u_q : f_u ≫ q = ∂Δ[1].ι ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋m⦌ (φ.toOrderHom 0)) := by
      apply boundary.hom_ext
      intro j
      rw [← Category.assoc, boundary.ι_ι_assoc, stdSimplex_δ_eq, ← Functor.map_comp]
      fin_cases j
      · dsimp [f_u]; rw [boundary_ι_zero_boundaryDescOne, Category.assoc, sq_σ'.fac_right,
          stdSimplex_δ_eq, ← Functor.map_comp]
        congr 1; ext t; fin_cases t; rfl
      · dsimp [f_u]; rw [boundary_ι_one_boundaryDescOne, Category.assoc, hf, boundary.ι_ι_assoc,
          stdSimplex_δ_eq, ← Functor.map_comp]
        congr 1; ext t; fin_cases t; rfl
    obtain ⟨u, hu_bdy, hu_q⟩ := lift_boundary_const q hfib (φ.toOrderHom 0) f_u hf_u_q
    have hu_0 : stdSimplex.δ (0 : Fin 2) ≫ u = stdSimplex.δ (1 : Fin 2) ≫ σ' := by
      have := congrArg (fun w ↦ boundary.ι (0 : Fin 2) ≫ w) hu_bdy
      simpa [f_u] using this
    have hu_1 : stdSimplex.δ (1 : Fin 2) ≫ u = boundary.ι (1 : Fin 2) ≫ f := by
      have := congrArg (fun w ↦ boundary.ι (1 : Fin 2) ≫ w) hu_bdy
      simpa [f_u] using this
    let g2 : ∀ (k : Fin 3), k ≠ (1 : Fin 3) → (Δ[1] ⟶ P) := fun k _ ↦
      if k = 0 then σ' else u
    have hg2_compat : horn.IsCompatible g2 := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      · exact absurd hjk (by decide)
      · exact absurd rfl hk
      · simpa [g2] using hu_0.symm
      · exact absurd rfl hj
      · exact absurd rfl hj
      · exact absurd rfl hj
      · exact absurd hjk (by decide)
      · exact absurd rfl hk
      · exact absurd hjk (by decide)
    let β : ⦋2⦌ ⟶ ⦋m⦌ := SimplexCategory.σ 0 ≫ φ
    have hhorn2 : HasLiftingProperty Λ[2, 1].ι q :=
      (rightFibration_iff_hasLiftingProperty q).1 ‹_› (1 : Fin 3) (by decide)
    let sq_Φ : CommSq hg2_compat.desc Λ[2, 1].ι q (SSet.stdSimplex.map β) :=
      ⟨horn.hom_ext _ _ fun k hk ↦ by
        rw [← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, ← yonedaEquiv_comp]
        congr 1
        rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc, stdSimplex_δ_eq, ← Functor.map_comp]
        fin_cases k
        · dsimp [g2]; rw [sq_σ'.fac_right]; congr 1
          dsimp [β]; rw [← Category.assoc, simCat_δ_comp_σ_eq_id (Or.inl rfl), Category.id_comp]
        · exact absurd rfl hk
        · dsimp [g2]; rw [hu_q]; congr 1
          ext t; fin_cases t <;> rfl⟩
    let Φ : Δ[2] ⟶ P := sq_Φ.lift
    refine ⟨stdSimplex.δ (1 : Fin 3) ≫ Φ, ?_, ?_⟩
    · apply boundary.hom_ext
      intro j
      rw [boundary.ι_ι_assoc]
      fin_cases j
      · change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ Φ = boundary.ι (0 : Fin 2) ≫ f
        have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          simpa using stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl
        rw [← Category.assoc, hδ, Category.assoc, ← horn.ι_ι (1 : Fin 3) (0 : Fin 3) (by decide),
          Category.assoc, sq_Φ.fac_left, horn.IsCompatible.ι_desc]
        simpa [g2] using hσ'_0
      · change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ Φ = boundary.ι (1 : Fin 2) ≫ f
        have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          simpa using (stdSimplex.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl).symm
        rw [← Category.assoc, hδ, Category.assoc, ← horn.ι_ι (1 : Fin 3) (2 : Fin 3) (by decide),
          Category.assoc, sq_Φ.fac_left, horn.IsCompatible.ι_desc]
        simpa [g2] using hu_1
    · rw [Category.assoc, sq_Φ.fac_right, stdSimplex_δ_eq, ← Functor.map_comp]
      congr 1; dsimp [β]
      rw [← Category.assoc, simCat_δ_comp_σ_eq_id (Or.inr rfl), Category.id_comp]
  · have hstrong : ∀ (W : ℕ) (ψ : ⦋d + 2⦌ ⟶ ⦋m⦌),
        (∑ j : Fin (d + 3), (ψ.toOrderHom j).val) = W →
        ∀ (f' : (∂Δ[d + 2] : SSet.{u}) ⟶ P),
          f' ≫ q = ∂Δ[d + 2].ι ≫ SSet.stdSimplex.map ψ →
          ∃ g : Δ[d + 2] ⟶ P, ∂Δ[d + 2].ι ≫ g = f' ∧ g ≫ q = SSet.stdSimplex.map ψ := by
      intro W
      induction W using Nat.strongRecOn with
      | ind W ih =>
        intro ψ hψ f' hf'
        exact lift_boundary_over_stdSimplex_step q hfib W (fun ψ' hlt ↦ ih _ hlt ψ' rfl) ψ hψ f' hf'
    exact hstrong _ φ rfl f hf

private noncomputable def fiberPullbackIso {P B B' : SSet.{u}} (q : P ⟶ B) (b : B' ⟶ B)
    (v : B' _⦋0⦌) :
    (fiber (Limits.pullback.snd q b) v : SSet.{u}) ≅
      (fiber q (b.app (op ⦋0⦌) v) : SSet.{u}) where
  hom := Subcomplex.lift ((fiber (Limits.pullback.snd q b) v).ι ≫ Limits.pullback.fst q b) (by
    rw [range_le_fiber_iff, Category.assoc, Limits.pullback.condition]
    have hfq : (fiber (Limits.pullback.snd q b) v).ι ≫ Limits.pullback.snd q b = SSet.const v := by
      rw [← range_le_fiber_iff]; rintro _ _ ⟨x, rfl⟩; exact x.2
    rw [reassoc_of% hfq, const_comp])
  inv := Subcomplex.lift
    (Limits.pullback.lift (fiber q (b.app (op ⦋0⦌) v)).ι (SSet.const v) (by
      have hfq : (fiber q (b.app (op ⦋0⦌) v)).ι ≫ q = SSet.const (b.app (op ⦋0⦌) v) := by
        rw [← range_le_fiber_iff]; rintro _ _ ⟨x, rfl⟩; exact x.2
      rw [hfq, const_comp]))
    (by rw [range_le_fiber_iff, Limits.pullback.lift_snd])
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Subcomplex.lift_ι]
    · rw [Category.assoc, Limits.pullback.lift_snd, comp_const]
      have hfq :
          (fiber (Limits.pullback.snd q b) v).ι ≫ Limits.pullback.snd q b = SSet.const v := by
        rw [← range_le_fiber_iff]; rintro _ _ ⟨x, rfl⟩; exact x.2
      exact hfq.symm
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      Subcomplex.lift_ι_assoc, Limits.pullback.lift_fst]

/-- Every right fibration `q : P ⟶ B` with weakly contractible fibers is a trivial fibration
(has the right lifting property against all monomorphisms). -/
theorem rlp_monomorphisms_of_rightFibration {P B : SSet.{u}} (q : P ⟶ B) [RightFibration q]
    (hfib : ∀ b : B _⦋0⦌, IsWeaklyContractible (fiber q b : SSet.{u})) :
    (monomorphisms SSet.{u}).rlp q := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f b} sq ↦ ?_⟩
  let q' : Limits.pullback q b ⟶ Δ[n] := Limits.pullback.snd q b
  have hq'_rf : RightFibration q' := by
    rw [rightFibration_iff_hasLiftingProperty]
    intro m i h0
    have := (rightFibration_iff_hasLiftingProperty q).1 ‹_› i h0
    exact (MorphismProperty.rlp
      (MorphismProperty.ofHoms fun _ : PUnit.{u + 1} ↦ Λ[m, i].ι)).of_isPullback
      (IsPullback.of_hasPullback q b) (by rintro _ _ _ ⟨_⟩; exact inferInstance)
      Λ[m, i].ι ⟨.unit⟩
  have hfib' : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from (fiber q' v : SSet.{u})) := by
    intro v
    have : KanComplex (fiber q' v : SSet.{u}) := fiber.kanComplex_of_rightFibration q' v
    have := hfib (b.app (op ⦋0⦌) v)
    have hwc : IsWeaklyContractible (fiber q' v : SSet.{u}) :=
      IsWeaklyContractible.of_iso (fiberPullbackIso q b v).symm
    exact (rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible _).2 hwc
  let f' : (∂Δ[n] : SSet.{u}) ⟶ Limits.pullback q b :=
    Limits.pullback.lift f ∂Δ[n].ι sq.w
  have hf' : f' ≫ q' = ∂Δ[n].ι ≫ SSet.stdSimplex.map (𝟙 ⦋n⦌) := by
    dsimp [f', q']
    rw [Limits.pullback.lift_snd, CategoryTheory.Functor.map_id, Category.comp_id]
  obtain ⟨g', hg'_left, hg'_right⟩ := lift_boundary_over_stdSimplex q' hfib' n (𝟙 ⦋n⦌) f' hf'
  refine ⟨⟨{ l := g' ≫ Limits.pullback.fst q b
             fac_left := by rw [← Category.assoc, hg'_left]; exact Limits.pullback.lift_fst _ _ _
             fac_right := by
               rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hg'_right,
                 CategoryTheory.Functor.map_id, Category.id_comp] }⟩⟩

private noncomputable def opFiberIso {E B : SSet.{u}} (q : E ⟶ B) (b : B _⦋0⦌) :
    opFunctor.obj (fiber q b : SSet.{u}) ≅
      (fiber (opFunctor.map q) (B.opObjEquiv.symm b) : SSet.{u}) :=
  NatIso.ofComponents
    (fun d ↦ opObjEquiv.toIso ≪≫
      (Equiv.subtypeEquiv opObjEquiv.symm (fun s ↦ by
        rw [mem_fiber_iff, mem_fiber_iff, opFunctor_map, Equiv.apply_symm_apply, op_map]
        change q.app d s = B.map (d.unop.const ⦋0⦌ 0).op b ↔
          B.opObjEquiv.symm (q.app d s) =
            B.opObjEquiv.symm (B.map (SimplexCategory.rev.map (d.unop.const ⦋0⦌ 0)).op
              (B.opObjEquiv (B.opObjEquiv.symm b)))
        have hrev : SimplexCategory.rev.map (d.unop.const ⦋0⦌ 0) = d.unop.const ⦋0⦌ 0 := by
          ext t : 3
          exact Fin.ext ((Nat.lt_one_iff.1 (Fin.isLt _)).trans
            (Nat.lt_one_iff.1 (Fin.isLt _)).symm)
        rw [Equiv.apply_symm_apply, B.opObjEquiv.symm.injective.eq_iff, hrev])).toIso)
    (by intro _ _ _; ext s; apply Subtype.ext; simp [op_map])

/-- A Kan complex `K` is weakly contractible if and only if its opposite `K.op` is. -/
theorem isWeaklyContractible_op_iff {K : SSet.{u}} [KanComplex K] :
    IsWeaklyContractible K.op ↔ IsWeaklyContractible K := by
  have : KanComplex K.op := (kanComplex_op_iff K).2 ‹_›
  rw [← rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible K.op,
    ← rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible K,
    ← opFunctor.rlp_monomorphisms_map_iff (stdSimplex.isTerminalObj₀.from K)]
  let e : opFunctor.obj (Δ[0] : SSet.{u}) ≅ Δ[0] := stdSimplex.opIso ⦋0⦌
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (CategoryTheory.Arrow.isoMk (Iso.refl K.op) e (stdSimplex.isTerminalObj₀.hom_ext _ _))).symm

/-- Dual theorem: every left fibration `q : P ⟶ B` with weakly contractible fibers is a trivial
fibration (has the right lifting property against all monomorphisms). -/
theorem rlp_monomorphisms_of_leftFibration {P B : SSet.{u}} (q : P ⟶ B) [LeftFibration q]
    (hfib : ∀ b : B _⦋0⦌, IsWeaklyContractible (fiber q b : SSet.{u})) :
    (monomorphisms SSet.{u}).rlp q := by
  rw [← opFunctor.rlp_monomorphisms_map_iff]
  have : RightFibration (opFunctor.map q) := (rightFibration_op_iff q).2 ‹_›
  refine rlp_monomorphisms_of_rightFibration (opFunctor.map q) fun b ↦ ?_
  let b₀ : B _⦋0⦌ := B.opObjEquiv b
  have : KanComplex (fiber q b₀ : SSet.{u}) := fiber.kanComplex_of_leftFibration q b₀
  have : IsWeaklyContractible (fiber q b₀ : SSet.{u}).op :=
    isWeaklyContractible_op_iff.2 (hfib b₀)
  have hb : B.opObjEquiv.symm b₀ = b := Equiv.symm_apply_apply _ _
  exact hb ▸ IsWeaklyContractible.of_iso (opFiberIso q b₀)

/-- **HTT Proposition 1.2.12.4**: in a quasicategory `E`, a vertex `t` is terminal if (and only if)
every right mapping space `E.rightMappingSpace x t` is weakly contractible. -/
theorem isTerminalVertex_of_forall_isWeaklyContractible_rightMappingSpace
    {E : SSet.{u}} [Quasicategory E] {t : E _⦋0⦌}
    (ht : ∀ x : E _⦋0⦌, IsWeaklyContractible (E.rightMappingSpace x t : SSet.{u})) :
    E.IsTerminalVertex t := by
  rw [isTerminalVertex_iff_rlp_π]
  refine rlp_monomorphisms_of_rightFibration (slice.π (SSet.const t : Δ[0] ⟶ E)) fun x ↦ ?_
  have := ht x
  exact IsWeaklyContractible.of_iso (rightMappingSpace.fiberSliceIso x t)

/-- Dual of HTT Proposition 1.2.12.4: in a quasicategory `E`, a vertex `s` is initial if every left
mapping space `E.leftMappingSpace s y` is weakly contractible. -/
theorem isInitialVertex_of_forall_isWeaklyContractible_leftMappingSpace
    {E : SSet.{u}} [Quasicategory E] {s : E _⦋0⦌}
    (hs : ∀ y : E _⦋0⦌, IsWeaklyContractible (E.leftMappingSpace s y)) :
    E.IsInitialVertex s := by
  rw [isInitialVertex_iff_rlp_π]
  refine rlp_monomorphisms_of_leftFibration (coslice.π (SSet.const s : Δ[0] ⟶ E)) fun y ↦ ?_
  have := hs y
  exact IsWeaklyContractible.of_iso (leftMappingSpace.fiberCosliceIso s y)

end RightLeftFibrationTrivial

end SSet
