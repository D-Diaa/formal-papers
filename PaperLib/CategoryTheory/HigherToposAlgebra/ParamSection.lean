module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ParamFilling

import PaperLib.CategoryTheory.HigherToposAlgebra.PosetAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Parametrized Terminal Filling and Section Existence

Proves the single-simplex terminal filling theorem `SSet.mParam_terminal_fill` for
`pParam T : MParam T ⟶ A.op ⊗ C` using `WSubcomplex.glue`,
`innerAnodyneExtensions_WSubcomplex`, and `nerveQ_glue`, and deduces
`SSet.exists_terminalSection_mParam` via `skeletal_terminal_section`.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory MorphismProperty

namespace SSet

section MParamFilling

variable {A B C : SSet.{u}}

private lemma nerveMap_comp_eq' {α β γ : Type u} [Preorder α] [Preorder β] [Preorder γ]
    (F : α ⥤ β) (G : β ⥤ γ) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))

private lemma succAbove_last_of_lt_last {n : ℕ} {k : Fin (n + 2)} (hk : k < Fin.last (n + 1)) :
    k.succAbove (Fin.last n) = Fin.last (n + 1) := by
  apply Fin.ext
  have hle : k ≤ (Fin.last n).castSucc := by
    rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_last]
    exact Nat.le_of_lt_succ (Fin.lt_def.mp hk)
  rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp

private lemma extendLast_δ_comp_coneHom {m : ℕ} {k : Fin (m + 2)} (hk : k < Fin.last (m + 1)) :
    nerveMap (uliftOrderHom.{u} (extendLast (SimplexCategory.δ k))).monotone.functor ≫
        nerveMap (QPoset.coneHom.{u} (m + 1)).monotone.functor =
      nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫
        nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor := by
  rw [← nerveMap_comp_eq', ← nerveMap_comp_eq']
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  refine Fin.lastCases ?_ (fun y ↦ ?_) x
  · change (QPoset.coneHom.{u} (m + 1) (ULift.up
      ((extendLast (SimplexCategory.δ k)).toOrderHom (Fin.last (m + 1))))).down =
      (QPoset.map.{u} (SimplexCategory.δ k)
        (QPoset.coneHom.{u} m (ULift.up (Fin.last (m + 1))))).down
    rw [extendLast_last, QPoset.coneHom_last.{u}]
    have hlast : (QPoset.coneHom.{u} m (ULift.up (Fin.last (m + 1)))).down =
        .inr (Fin.last m) := QPoset.coneHom_last.{u} m
    have hmap : ∀ q : QPoset.{u} m, q.down = .inr (Fin.last m) →
        (QPoset.map.{u} (SimplexCategory.δ k) q).down = .inr (k.succAbove (Fin.last m)) := by
      rintro ⟨q⟩ hq; dsimp only at hq; subst hq; rfl
    rw [hmap _ hlast, succAbove_last_of_lt_last hk]
  · change (QPoset.coneHom.{u} (m + 1) (ULift.up
      ((extendLast (SimplexCategory.δ k)).toOrderHom y.castSucc))).down =
      (QPoset.map.{u} (SimplexCategory.δ k)
        (QPoset.coneHom.{u} m (ULift.up y.castSucc))).down
    rw [extendLast_castSucc, QPoset.coneHom_castSucc.{u}]
    have hcs : (QPoset.coneHom.{u} m (ULift.up y.castSucc)).down =
        .inl (Fin.last m) y (Fin.le_last y) := QPoset.coneHom_castSucc.{u} m y
    have hmap : ∀ q : QPoset.{u} m, q.down = .inl (Fin.last m) y (Fin.le_last y) →
        (QPoset.map.{u} (SimplexCategory.δ k) q).down =
          .inl (k.succAbove (Fin.last m)) (k.succAbove y)
            ((SimplexCategory.δ k).toOrderHom.monotone (Fin.le_last y)) := by
      rintro ⟨q⟩ hq; dsimp only at hq; subst hq; rfl
    rw [hmap _ hcs]
    simp only [succAbove_last_of_lt_last hk]
    rfl

private lemma extendLast_const_last_comp_coneHom (m : ℕ) :
    nerveMap (uliftOrderHom.{u}
        (extendLast (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))).monotone.functor ≫
        nerveMap (QPoset.coneHom.{u} m).monotone.functor =
      nerveMap (QPoset.coneHom.{u} 0).monotone.functor ≫
        nerveMap (QPoset.map.{u}
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).monotone.functor := by
  rw [← nerveMap_comp_eq', ← nerveMap_comp_eq']
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases x
  · change (QPoset.coneHom.{u} m (ULift.up
      ((extendLast _).toOrderHom (0 : Fin 1).castSucc))).down = _
    rw [extendLast_castSucc, QPoset.coneHom_castSucc.{u}]
    rfl
  · change (QPoset.coneHom.{u} m (ULift.up
      ((extendLast _).toOrderHom (Fin.last 1)))).down = _
    rw [extendLast_last, QPoset.coneHom_last.{u}]
    rfl

private lemma extendLast_δ_last (m : ℕ) :
    extendLast (SimplexCategory.δ (Fin.last (m + 1))) =
      SimplexCategory.δ (Fin.last (m + 1)).castSucc := by
  ext x
  refine Fin.lastCases ?_ (fun y ↦ ?_) x
  · change ((extendLast _).toOrderHom (Fin.last (m + 1))).val =
      ((Fin.last (m + 1)).castSucc.succAbove (Fin.last (m + 1))).val
    rw [extendLast_last, Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
  · change ((extendLast _).toOrderHom y.castSucc).val =
      ((Fin.last (m + 1)).castSucc.succAbove y.castSucc).val
    rw [extendLast_castSucc]
    have hy : y.castSucc.castSucc < (Fin.last (m + 1)).castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr y.castSucc_lt_last
    rw [Fin.succAbove_of_castSucc_lt _ _ hy]
    change ((Fin.last (m + 1)).succAbove y).castSucc.val = y.castSucc.castSucc.val
    rw [congrFun Fin.succAbove_last y]

private lemma succAbove_castSucc_eq {n : ℕ} (j' : Fin (n + 1)) (y : Fin n) :
    (j'.succAbove y).castSucc = j'.castSucc.succAbove y.castSucc := by
  by_cases hy : y.castSucc < j'
  · rw [Fin.succAbove_of_castSucc_lt _ _ hy, Fin.succAbove_of_castSucc_lt _ _
      (Fin.castSucc_lt_castSucc_iff.mpr hy)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hy),
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt hy))]
    exact Fin.ext rfl

private lemma qPoset_coneFaceHom_extendLast_eq {m' : ℕ} {j k : Fin (m' + 3)}
    (hjk : j < k) (hk_eq : k = Fin.last (m' + 2)) (x : Fin (m' + 2)) :
    (Q'Poset.toQ.{u} (m' + 2) (Q'Poset.coneFaceHom.{u} (m' + 2) (ULift.up
      ((extendLast
        (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk)))).toOrderHom x)))).down =
    (QPoset.map.{u} (SimplexCategory.δ j) (QPoset.coneHom.{u} (m' + 1) (ULift.up
      ((extendLast
        (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)))).toOrderHom x)))).down := by
  have hj_lt : j < Fin.last (m' + 2) := lt_of_lt_of_le hjk (Fin.le_last k)
  let δj := SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))
  let δk := SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))
  refine Fin.lastCases ?_ (fun y ↦ ?_) x
  · have hL : (Q'Poset.coneFaceHom.{u} (m' + 2) (ULift.up
        ((extendLast δj).toOrderHom (Fin.last (m' + 1))))).down.1 =
        .inr (Fin.last (m' + 2)) := by
      rw [extendLast_last, Q'Poset.coneFaceHom_last.{u}]
    have hR : (QPoset.coneHom.{u} (m' + 1) (ULift.up
        ((extendLast δk).toOrderHom (Fin.last (m' + 1))))).down =
        .inr (Fin.last (m' + 1)) := by
      rw [extendLast_last, QPoset.coneHom_last.{u}]
    change (Q'Poset.coneFaceHom.{u} (m' + 2) (ULift.up
      ((extendLast δj).toOrderHom (Fin.last (m' + 1))))).down.1 = _
    rw [hL]
    have hmap : ∀ q : QPoset.{u} (m' + 1), q.down = .inr (Fin.last (m' + 1)) →
        (QPoset.map.{u} (SimplexCategory.δ j) q).down =
          .inr (j.succAbove (Fin.last (m' + 1))) := by
      rintro ⟨q⟩ hq; dsimp only at hq; subst hq; rfl
    rw [hmap _ hR, succAbove_last_of_lt_last hj_lt]
  · have hL : (Q'Poset.coneFaceHom.{u} (m' + 2) (ULift.up
        ((extendLast δj).toOrderHom y.castSucc))).down.1 =
        .inl (Fin.last (m' + 2))
          ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove y).castSucc (Fin.le_last _) := by
      rw [extendLast_castSucc, Q'Poset.coneFaceHom_castSucc.{u}]; rfl
    have hkp_eq : k.pred (Fin.ne_zero_of_lt hjk) = Fin.last (m' + 1) := by
      apply Fin.ext; simp [hk_eq]
    have hR : (QPoset.coneHom.{u} (m' + 1) (ULift.up
        ((extendLast δk).toOrderHom y.castSucc))).down =
        .inl (Fin.last (m' + 1)) y.castSucc (Fin.le_last _) := by
      rw [extendLast_castSucc, QPoset.coneHom_castSucc.{u}]
      congr 1
      dsimp only [δk]
      rw [hkp_eq]
      exact congrFun Fin.succAbove_last y
    change (Q'Poset.coneFaceHom.{u} (m' + 2) (ULift.up
      ((extendLast δj).toOrderHom y.castSucc))).down.1 = _
    rw [hL]
    have hmap : ∀ q : QPoset.{u} (m' + 1),
        q.down = .inl (Fin.last (m' + 1)) y.castSucc (Fin.le_last _) →
        (QPoset.map.{u} (SimplexCategory.δ j) q).down =
          .inl (j.succAbove (Fin.last (m' + 1))) (j.succAbove y.castSucc)
            ((SimplexCategory.δ j).toOrderHom.monotone (Fin.le_last _)) := by
      rintro ⟨q⟩ hq; dsimp only at hq; subst hq; rfl
    rw [hmap _ hR]
    have h2 : ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove y).castSucc =
        j.succAbove y.castSucc := by
      obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
      rw [Fin.castPred_castSucc]
      exact succAbove_castSucc_eq j' y
    simp only [succAbove_last_of_lt_last hj_lt, h2]

private lemma mParam_glue_extend [Quasicategory C] (T : A ⊗ B ⟶ C) (m : ℕ)
    (σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ MParam T)
    (aSimp : Δ[m + 1] ⟶ A.op) (cSimp : Δ[m + 1] ⟶ C)
    (hsFace_a : ∀ k : Fin (m + 2),
      (yonedaEquiv (boundary.ι k ≫ σ₀)).a = A.op.δ k (yonedaEquiv aSimp))
    (hsFace_c : ∀ k : Fin (m + 2),
      (yonedaEquiv (boundary.ι k ≫ σ₀)).c = C.δ k (yonedaEquiv cSimp)) :
    let sFace : Fin (m + 2) → (MParam T) _⦋m⦌ := fun k ↦ yonedaEquiv (boundary.ι k ≫ σ₀)
    let fP : nerve (P'Poset.{u} (m + 1)) ⟶ C :=
      lift
        (nerveMap (P'Poset.toP.{u} (m + 1)).monotone.functor ≫
          nerveMap (PPoset.projA.{u} (m + 1)).monotone.functor ≫
          (stdSimplex.isoNerve (m + 1)).inv ≫
          yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp)))
        (nerveMap (P'Poset.projB'.{u} m).monotone.functor ≫
          (stdSimplex.isoNerve m).inv ≫
          yonedaEquiv.symm (sFace (Fin.last (m + 1))).b) ≫ T
    ∃ σ' : nerve (Q'Poset.{u} (m + 1)) ⟶ C,
      (∀ {d : ℕ} (sp : (nerve (P'Poset.{u} (m + 1))) _⦋d⦌),
        σ'.app (op ⦋d⦌)
          ((nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp) =
        fP.app (op ⦋d⦌) sp) ∧
      (∀ {d : ℕ} (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌),
        σ'.app (op ⦋d⦌)
          ((nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr) =
        ((stdSimplex.isoNerve (m + 1)).inv ≫ cSimp).app (op ⦋d⦌) sr) ∧
      (∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPoset.{u} m)) _⦋d⦌)
        (sq0 : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌),
        (nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq0 =
          (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf →
        σ'.app (op ⦋d⦌) sq0 = (sFace k).h.app (op ⦋d⦌) sf) := by
  classical
  dsimp only
  let sFace (k : Fin (m + 2)) : (MParam T) _⦋m⦌ := yonedaEquiv (boundary.ι k ≫ σ₀)
  let fP : nerve (P'Poset.{u} (m + 1)) ⟶ C :=
    lift
      (nerveMap (P'Poset.toP.{u} (m + 1)).monotone.functor ≫
        nerveMap (PPoset.projA.{u} (m + 1)).monotone.functor ≫
        (stdSimplex.isoNerve (m + 1)).inv ≫
        yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp)))
      (nerveMap (P'Poset.projB'.{u} m).monotone.functor ≫
        (stdSimplex.isoNerve m).inv ≫
        yonedaEquiv.symm (sFace (Fin.last (m + 1))).b) ≫ T
  let fR : nerve (ULift.{u} (Fin (m + 2))) ⟶ C := (stdSimplex.isoNerve (m + 1)).inv ≫ cSimp
  let fFace (k : Fin (m + 2)) : nerve (QPoset.{u} m) ⟶ C := (sFace k).h
  have hfP : ∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPoset.{u} m)) _⦋d⦌)
      (sp : (nerve (P'Poset.{u} (m + 1))) _⦋d⦌),
      (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf =
        (nerveMap ((Q'Poset.toQ.{u} (m + 1)).comp (P'Poset.toQ'.{u} (m + 1))).monotone.functor).app
          (op ⦋d⦌) sp →
      (fFace k).app (op ⦋d⦌) sf = fP.app (op ⦋d⦌) sp := by
    intro k d sf sp hEq
    have hL_vert : ∀ a : Fin (d + 1), (sf.obj a).down.isLeft := fun a ↦ by
      have ha : (QPoset.map.{u} (SimplexCategory.δ k) (sf.obj a)).down =
          ((Q'Poset.toQ.{u} (m + 1)) (P'Poset.toQ'.{u} (m + 1) (sp.obj a))).down :=
        congrArg ULift.down (Functor.congr_obj hEq a)
      cases hq : (sf.obj a).down with
      | inl _ _ _ => trivial
      | inr r =>
        have hsf : sf.obj a = ULift.up (.inr r) := ULift.ext hq
        rw [hsf] at ha
        cases ha
    let toP0 (q : QPoset0 m) (hL : q.isLeft) : PPoset0 m :=
      match q with
      | .inl i j h => ⟨i, j, h⟩
      | .inr _ => False.elim hL
    have htoP0_le : ∀ {p q : QPoset0 m} (hp : p.isLeft) (hq : q.isLeft),
        p ≤ q → toP0 p hp ≤ toP0 q hq := by
      rintro (_ | _) (_ | _) hp hq hle
      · exact hle
      · exact False.elim hq
      · exact False.elim hp
      · exact False.elim hp
    have htoP0_toQ : ∀ (q : QPoset0 m) (hq : q.isLeft),
        (PPoset.toQ.{u} m (ULift.up (toP0 q hq))).down = q := by
      rintro (_ | _) hq
      · rfl
      · exact False.elim hq
    let sfP : (nerve (PPoset.{u} m)) _⦋d⦌ :=
      (show Monotone (fun a : Fin (d + 1) ↦
          (ULift.up (toP0 (sf.obj a).down (hL_vert a)) : PPoset.{u} m)) from fun a b hab ↦
        htoP0_le (hL_vert a) (hL_vert b) (sf.monotone hab)).functor
    have hsf_eq : (nerveMap (PPoset.toQ.{u} m).monotone.functor).app (op ⦋d⦌) sfP = sf :=
      ComposableArrows.ext (fun a ↦ ULift.ext (htoP0_toQ (sf.obj a).down (hL_vert a)))
        (fun _ _ ↦ Subsingleton.elim _ _)
    have hcoords : ∀ a : Fin (d + 1),
        k.succAbove (sfP.obj a).down.fst = (sp.obj a).down.1.fst ∧
        k.succAbove (sfP.obj a).down.snd = (sp.obj a).down.1.snd := fun a ↦ by
      have ha : (QPoset.map.{u} (SimplexCategory.δ k) (sf.obj a)).down =
          .inl (sp.obj a).down.1.fst (sp.obj a).down.1.snd (sp.obj a).down.1.le :=
        congrArg ULift.down (Functor.congr_obj hEq a)
      have hsf_a : PPoset.toQ.{u} m (sfP.obj a) = sf.obj a := Functor.congr_obj hsf_eq a
      have h0 : (QPoset.map.{u} (SimplexCategory.δ k) (PPoset.toQ.{u} m (sfP.obj a))).down =
          .inl (sp.obj a).down.1.fst (sp.obj a).down.1.snd (sp.obj a).down.1.le := by
        rw [hsf_a]; exact ha
      injection h0 with hi hj
      exact ⟨hi, hj⟩
    rw [← hsf_eq]
    have hL := ConcreteCategory.congr_hom (NatTrans.congr_app (sFace k).left_eq (op ⦋d⦌)) sfP
    refine hL.trans ?_
    simp only [fP, SSet.comp_app, CategoryTheory.comp_apply, lift_app_apply]
    refine congrArg (T.app (op ⦋d⦌)) (Prod.ext ?_ ?_)
    · have ha_s : yonedaEquiv.symm (A.opObjEquiv (sFace k).a) =
          SSet.stdSimplex.{u}.map (SimplexCategory.rev.map (SimplexCategory.δ k)) ≫
            yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp)) := by
        rw [hsFace_a k, SimplicialObject.δ, op_map, Equiv.apply_symm_apply,
          ← yonedaEquiv_symm_naturality_left]
        rfl
      change ((nerveMap (PPoset.projA.{u} m).monotone.functor ≫ (stdSimplex.isoNerve m).inv ≫
          yonedaEquiv.symm (A.opObjEquiv (sFace k).a)).app (op ⦋d⦌) sfP) =
        ((nerveMap (P'Poset.toP.{u} (m + 1)).monotone.functor ≫
          nerveMap (PPoset.projA.{u} (m + 1)).monotone.functor ≫
          (stdSimplex.isoNerve (m + 1)).inv ≫
          yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp))).app (op ⦋d⦌) sp)
      rw [ha_s]
      change (yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp))).app (op ⦋d⦌) _ =
        (yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp))).app (op ⦋d⦌) _
      congr 1
      refine stdSimplex.ext _ _ fun a ↦ ?_
      change (SimplexCategory.rev.map (SimplexCategory.δ k)).toOrderHom
          (sfP.obj a).down.fst.rev = (sp.obj a).down.1.fst.rev
      rw [SimplexCategory.rev_map_apply, Fin.rev_rev]
      exact congrArg Fin.rev (hcoords a).1
    · by_cases hk_last : k = Fin.last (m + 1)
      · subst hk_last
        change (yonedaEquiv.symm (sFace (Fin.last (m + 1))).b).app (op ⦋d⦌)
            ((stdSimplex.isoNerve m).inv.app (op ⦋d⦌)
              ((nerveMap (PPoset.projB.{u} m).monotone.functor).app (op ⦋d⦌) sfP)) =
          (yonedaEquiv.symm (sFace (Fin.last (m + 1))).b).app (op ⦋d⦌)
            ((stdSimplex.isoNerve m).inv.app (op ⦋d⦌)
              ((nerveMap (P'Poset.projB'.{u} m).monotone.functor).app (op ⦋d⦌) sp))
        congr 1
        refine stdSimplex.ext _ _ fun a ↦ Fin.ext ?_
        have h1 := (hcoords a).2
        rw [congrFun Fin.succAbove_last] at h1
        exact congrArg (fun z : Fin (m + 2) ↦ z.val) h1
      · have hk_lt : k < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last k) hk_last
        have hlt_m : ∀ a : Fin (d + 1), (sfP.obj a).down.snd < Fin.last m := fun a ↦ by
          by_contra hge
          have hje : (sfP.obj a).down.snd = Fin.last m :=
            le_antisymm (Fin.le_last _) (not_lt.mp hge)
          have h1 := (hcoords a).2
          rw [hje, succAbove_last_of_lt_last hk_lt] at h1
          exact (ne_of_lt (sp.obj a).down.2) h1.symm
        cases m with
        | zero =>
          exact absurd (hlt_m 0) (by rw [Fin.eq_zero (sfP.obj 0).down.snd]; exact lt_irrefl _)
        | succ m' =>
          let sfB : (Δ[m' + 1] : SSet.{u}) _⦋d⦌ :=
            (stdSimplex.isoNerve (m' + 1)).inv.app (op ⦋d⦌)
              ((nerveMap (PPoset.projB.{u} (m' + 1)).monotone.functor).app (op ⦋d⦌) sfP)
          let sfN0 : (nerve (ULift.{u} (Fin (m' + 1)))) _⦋d⦌ :=
            (show Monotone (fun a : Fin (d + 1) ↦
                (ULift.up ⟨(sfP.obj a).down.snd.val, hlt_m a⟩ : ULift.{u} (Fin (m' + 1)))) from
              fun _ _ hab ↦ (sfP.monotone hab).2).functor
          let sfB0 : (Δ[m'] : SSet.{u}) _⦋d⦌ := (stdSimplex.isoNerve m').inv.app (op ⦋d⦌) sfN0
          have hcomp_b : stdSimplex.δ (Fin.last (m' + 1)) ≫ boundary.ι k ≫ σ₀ =
              stdSimplex.δ (k.castPred hk_last) ≫ boundary.ι (Fin.last (m' + 2)) ≫ σ₀ := by
            have h1 := (boundary.IsCompatible.of_hom σ₀).δ_pred_comp k (Fin.last (m' + 2)) hk_lt
            have hpred : (Fin.last (m' + 2)).pred (Fin.ne_zero_of_lt hk_lt) =
                Fin.last (m' + 1) := by apply Fin.ext; simp
            rw [hpred] at h1
            exact h1
          have hb_eq : B.δ (Fin.last (m' + 1)) (sFace k).b =
              B.δ (k.castPred hk_last) (sFace (Fin.last (m' + 2))).b := by
            have h := congrArg (fun f : Δ[m'] ⟶ MParam T ↦ (yonedaEquiv f).b) hcomp_b
            rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
            exact h
          have hsfB_eq : sfB =
              (stdSimplex.δ (Fin.last (m' + 1))).app (op ⦋d⦌) sfB0 := by
            refine stdSimplex.ext _ _ fun a ↦ Fin.ext ?_
            change (sfP.obj a).down.snd.val =
              ((Fin.last (m' + 1)).succAbove ⟨(sfP.obj a).down.snd.val, hlt_m a⟩).val
            rw [congrFun Fin.succAbove_last]; rfl
          have hsp_eq : (stdSimplex.isoNerve (m' + 1)).inv.app (op ⦋d⦌)
              ((nerveMap (P'Poset.projB'.{u} (m' + 1)).monotone.functor).app (op ⦋d⦌) sp) =
              (stdSimplex.δ (k.castPred hk_last)).app (op ⦋d⦌) sfB0 := by
            refine stdSimplex.ext _ _ fun a ↦ Fin.ext ?_
            change (sp.obj a).down.1.snd.val =
              ((k.castPred hk_last).succAbove ⟨(sfP.obj a).down.snd.val, hlt_m a⟩).val
            obtain ⟨k', rfl⟩ := k.eq_castSucc_of_ne_last hk_last
            rw [Fin.castPred_castSucc]
            have h2 := congrArg Fin.val (succAbove_castSucc_eq k'
              ⟨(sfP.obj a).down.snd.val, hlt_m a⟩)
            have h1 := congrArg Fin.val (hcoords a).2
            exact h1.symm.trans h2.symm
          change (yonedaEquiv.symm (sFace k).b).app (op ⦋d⦌) sfB =
            (yonedaEquiv.symm (sFace (Fin.last (m' + 2))).b).app (op ⦋d⦌)
              ((stdSimplex.isoNerve (m' + 1)).inv.app (op ⦋d⦌)
                ((nerveMap (P'Poset.projB'.{u} (m' + 1)).monotone.functor).app (op ⦋d⦌) sp))
          rw [hsfB_eq, hsp_eq]
          change ((SSet.stdSimplex.{u}.map (SimplexCategory.δ (Fin.last (m' + 1))) ≫
              yonedaEquiv.symm (sFace k).b).app (op ⦋d⦌) sfB0) =
            ((SSet.stdSimplex.{u}.map (SimplexCategory.δ (k.castPred hk_last)) ≫
              yonedaEquiv.symm (sFace (Fin.last (m' + 2))).b).app (op ⦋d⦌) sfB0)
          rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left]
          exact congrArg (fun x ↦ (yonedaEquiv.symm x).app (op ⦋d⦌) sfB0) hb_eq
  have hfR : ∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPoset.{u} m)) _⦋d⦌)
      (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌),
      (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf =
        (nerveMap (QPoset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr →
      (fFace k).app (op ⦋d⦌) sf = fR.app (op ⦋d⦌) sr := by
    intro k d sf sr hEq
    have hsfR : ∀ a, ∃ r : Fin (m + 1), (sf.obj a).down = .inr r := fun a ↦ by
      have ha : (QPoset.map.{u} (SimplexCategory.δ k) (sf.obj a)).down = .inr (sr.obj a).down :=
        congrArg ULift.down (Functor.congr_obj hEq a)
      cases hq : (sf.obj a).down with
      | inr r => exact ⟨r, rfl⟩
      | inl i j h =>
        have hsf : sf.obj a = ULift.up (.inl i j h) := ULift.ext hq
        rw [hsf] at ha; cases ha
    let s1 : (nerve (ULift.{u} (Fin (m + 1)))) _⦋d⦌ :=
      (show Monotone (fun a : Fin (d + 1) ↦ ULift.up (hsfR a).choose) from fun a b hab ↦ by
        have hle := sf.monotone hab
        change (sf.obj a).down ≤ (sf.obj b).down at hle
        rw [(hsfR a).choose_spec, (hsfR b).choose_spec] at hle
        exact hle).functor
    have hsf_eq : sf = (nerveMap (QPoset.ofRight.{u} m).monotone.functor).app (op ⦋d⦌) s1 :=
      ComposableArrows.ext (fun a ↦ ULift.ext (hsfR a).choose_spec)
        (fun _ _ ↦ Subsingleton.elim _ _)
    have hsr_eq : sr =
        (nerveMap (uliftOrderHom.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) s1 := by
      refine ComposableArrows.ext (fun a ↦ ULift.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      have ha' : (QPoset.map.{u} (SimplexCategory.δ k) (sf.obj a)).down = .inr (sr.obj a).down :=
        congrArg ULift.down (Functor.congr_obj hEq a)
      have hmap : ∀ q : QPoset.{u} m, q.down = .inr (hsfR a).choose →
          (QPoset.map.{u} (SimplexCategory.δ k) q).down = .inr (k.succAbove (hsfR a).choose) := by
        rintro ⟨q⟩ hq; dsimp only at hq; subst hq; rfl
      rw [hmap _ (hsfR a).choose_spec] at ha'
      injection ha' with hr
      exact hr.symm
    rw [hsf_eq, hsr_eq]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (sFace k).right_eq (op ⦋d⦌)) s1
    change ((nerveMap (QPoset.ofRight.{u} m).monotone.functor ≫ (sFace k).h).app (op ⦋d⦌) s1) =
      ((nerveMap (uliftOrderHom.{u} (SimplexCategory.δ k)).monotone.functor ≫
        (stdSimplex.isoNerve (m + 1)).inv ≫ cSimp).app (op ⦋d⦌) s1)
    rw [h1]
    have h2 : (stdSimplex.isoNerve m).inv ≫ yonedaEquiv.symm (sFace k).c =
        nerveMap (uliftOrderHom.{u} (SimplexCategory.δ k)).monotone.functor ≫
          (stdSimplex.isoNerve (m + 1)).inv ≫ cSimp := by
      rw [hsFace_c k, SimplicialObject.δ, ← yonedaEquiv_symm_naturality_left,
        Equiv.symm_apply_apply, ← Category.assoc, ← nerveMap_uliftOrderHom_comp_isoNerve_inv,
        Category.assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h2 (op ⦋d⦌)) s1
  have hfFace : ∀ (k₁ k₂ : Fin (m + 2)) {d : ℕ} (s₁ s₂ : (nerve (QPoset.{u} m)) _⦋d⦌),
      (nerveMap (QPoset.map.{u} (SimplexCategory.δ k₁)).monotone.functor).app (op ⦋d⦌) s₁ =
        (nerveMap (QPoset.map.{u} (SimplexCategory.δ k₂)).monotone.functor).app (op ⦋d⦌) s₂ →
      (fFace k₁).app (op ⦋d⦌) s₁ = (fFace k₂).app (op ⦋d⦌) s₂ := by
    have hlt : ∀ (j k : Fin (m + 2)) (hjk : j < k) {d : ℕ} (s₁ s₂ : (nerve (QPoset.{u} m)) _⦋d⦌),
        (nerveMap (QPoset.map.{u} (SimplexCategory.δ j)).monotone.functor).app (op ⦋d⦌) s₁ =
          (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) s₂ →
        (fFace j).app (op ⦋d⦌) s₁ = (fFace k).app (op ⦋d⦌) s₂ := by
      intro j k hjk d s₁ s₂ hEq
      cases m with
      | zero =>
        have h0 : j.succAbove (0 : Fin 1) = k.succAbove (0 : Fin 1) := by
          have ha : (QPoset.map.{u} (SimplexCategory.δ j) (s₁.obj 0)).down =
              (QPoset.map.{u} (SimplexCategory.δ k) (s₂.obj 0)).down :=
            congrArg ULift.down (Functor.congr_obj hEq 0)
          cases h1 : (s₁.obj 0).down with
          | inl i₁ j₁ h =>
            have hs1 : s₁.obj 0 = ULift.up (.inl i₁ j₁ h) := ULift.ext h1
            cases h2 : (s₂.obj 0).down with
            | inl i₂ j₂ h' =>
              have hs2 : s₂.obj 0 = ULift.up (.inl i₂ j₂ h') := ULift.ext h2
              rw [hs1, hs2] at ha; injection ha with hi
              rw [Fin.eq_zero i₁, Fin.eq_zero i₂] at hi; exact hi
            | inr r₂ =>
              have hs2 : s₂.obj 0 = ULift.up (.inr r₂) := ULift.ext h2
              rw [hs1, hs2] at ha; cases ha
          | inr r₁ =>
            have hs1 : s₁.obj 0 = ULift.up (.inr r₁) := ULift.ext h1
            cases h2 : (s₂.obj 0).down with
            | inl i₂ j₂ h' =>
              have hs2 : s₂.obj 0 = ULift.up (.inl i₂ j₂ h') := ULift.ext h2
              rw [hs1, hs2] at ha; cases ha
            | inr r₂ =>
              have hs2 : s₂.obj 0 = ULift.up (.inr r₂) := ULift.ext h2
              rw [hs1, hs2] at ha; injection ha with hr
              rw [Fin.eq_zero r₁, Fin.eq_zero r₂] at hr; exact hr
        exfalso; revert hjk h0; fin_cases j <;> fin_cases k <;> decide
      | succ m' =>
        have h1ne : ∀ a : Fin (d + 1), k.pred (Fin.ne_zero_of_lt hjk) ∉ (s₁.obj a).down.supp := by
          intro a hmem
          have hmem' : j.succAbove (k.pred (Fin.ne_zero_of_lt hjk)) = k := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by
              rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_pred]
              have : j.val < k.val := hjk; omega)]
            exact Fin.succ_pred k _
          have ha : (QPoset.map.{u} (SimplexCategory.δ j) (s₁.obj a)).down =
              (QPoset.map.{u} (SimplexCategory.δ k) (s₂.obj a)).down :=
            congrArg ULift.down (Functor.congr_obj hEq a)
          cases hq1 : (s₁.obj a).down with
          | inl i₁ j₁ h =>
            have hs1 : s₁.obj a = ULift.up (.inl i₁ j₁ h) := ULift.ext hq1
            cases hq2 : (s₂.obj a).down with
            | inl i₂ j₂ h' =>
              have hs2 : s₂.obj a = ULift.up (.inl i₂ j₂ h') := ULift.ext hq2
              rw [hs1, hs2] at ha; injection ha with hi hj
              rw [hq1] at hmem
              simp only [QPoset0.supp_inl, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hmem1 | hmem2
              · rw [← hmem1] at hi
                exact Fin.succAbove_ne k i₂ (hi.symm.trans hmem')
              · rw [← hmem2] at hj
                exact Fin.succAbove_ne k j₂ (hj.symm.trans hmem')
            | inr r₂ =>
              have hs2 : s₂.obj a = ULift.up (.inr r₂) := ULift.ext hq2
              rw [hs1, hs2] at ha; cases ha
          | inr r₁ =>
            have hs1 : s₁.obj a = ULift.up (.inr r₁) := ULift.ext hq1
            cases hq2 : (s₂.obj a).down with
            | inl i₂ j₂ h' =>
              have hs2 : s₂.obj a = ULift.up (.inl i₂ j₂ h') := ULift.ext hq2
              rw [hs1, hs2] at ha; cases ha
            | inr r₂ =>
              have hs2 : s₂.obj a = ULift.up (.inr r₂) := ULift.ext hq2
              rw [hs1, hs2] at ha; injection ha with hr
              rw [hq1] at hmem
              simp only [QPoset0.supp_inr, Finset.mem_singleton] at hmem
              rw [← hmem] at hr
              exact Fin.succAbove_ne k r₂ (hr.symm.trans hmem')
        let liftVert (a : Fin (d + 1)) :
            { p : QPoset.{u} m' // QPoset.map.{u}
              (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))) p = s₁.obj a } := by
          let kp := k.pred (Fin.ne_zero_of_lt hjk)
          have hna := h1ne a
          cases hq : (s₁.obj a).down with
          | inl i j₁ h =>
            have hni : i ≠ kp := fun hi ↦ hna (by rw [hq, QPoset0.supp_inl]; simp [hi, kp])
            have hnj : j₁ ≠ kp := fun hj ↦ hna (by rw [hq, QPoset0.supp_inl]; simp [hj, kp])
            let i' := (Fin.exists_succAbove_eq hni).choose
            have hi' : kp.succAbove i' = i := (Fin.exists_succAbove_eq hni).choose_spec
            let j' := (Fin.exists_succAbove_eq hnj).choose
            have hj' : kp.succAbove j' = j₁ := (Fin.exists_succAbove_eq hnj).choose_spec
            have hle : j' ≤ i' := by
              have : kp.succAbove j' ≤ kp.succAbove i' := by rw [hi', hj']; exact h
              exact (Fin.strictMono_succAbove kp).le_iff_le.mp this
            refine ⟨ULift.up (.inl i' j' hle), ULift.ext ?_⟩
            change QPoset0.inl (kp.succAbove i') (kp.succAbove j') _ = (s₁.obj a).down
            rw [hq]; simp only [hi', hj']
          | inr r =>
            have hnr : r ≠ kp := fun hr ↦ hna (by rw [hq, QPoset0.supp_inr]; simp [hr, kp])
            let r' := (Fin.exists_succAbove_eq hnr).choose
            have hr' : kp.succAbove r' = r := (Fin.exists_succAbove_eq hnr).choose_spec
            refine ⟨ULift.up (.inr r'), ULift.ext ?_⟩
            change QPoset0.inr (kp.succAbove r') = (s₁.obj a).down
            rw [hq, hr']
        have hmono : Monotone (fun a : Fin (d + 1) ↦ (liftVert a).1) := fun a b hab ↦ by
          have hle : QPoset.map.{u} (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)))
              (liftVert a).1 ≤
              QPoset.map.{u} (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)))
                (liftVert b).1 := by
            rw [(liftVert a).2, (liftVert b).2]; exact s₁.monotone hab
          have hrefl : ∀ (x y : QPoset.{u} m'),
              QPoset.map.{u} (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))) x ≤
                QPoset.map.{u} (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))) y →
              x ≤ y := by
            have hmono_sa := Fin.strictMono_succAbove (k.pred (Fin.ne_zero_of_lt hjk))
            rintro ⟨pa⟩ ⟨pb⟩ hxy
            cases pa <;> cases pb
            · exact ⟨hmono_sa.le_iff_le.mp hxy.1, hmono_sa.le_iff_le.mp hxy.2⟩
            · exact hmono_sa.le_iff_le.mp hxy
            · exact False.elim hxy
            · exact hmono_sa.le_iff_le.mp hxy
          exact hrefl (liftVert a).1 (liftVert b).1 hle
        let s0 : (nerve (QPoset.{u} m')) _⦋d⦌ := hmono.functor
        have hs1 : (nerveMap (QPoset.map.{u}
            (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)))).monotone.functor).app
              (op ⦋d⦌) s0 = s₁ :=
          ComposableArrows.ext (fun a ↦ (liftVert a).2) (fun _ _ ↦ Subsingleton.elim _ _)
        have hδcomp : SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ SimplexCategory.δ j =
            SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ SimplexCategory.δ k := by
          have h := SimplexCategory.δ_comp_δ (i := j.castPred (Fin.ne_last_of_lt hjk))
            (j := k.pred (Fin.ne_zero_of_lt hjk)) (by
              rw [Fin.le_def]; simp only [Fin.coe_castPred, Fin.val_pred]
              have : j.val < k.val := hjk; omega)
          simpa only [Fin.castSucc_castPred, Fin.succ_pred] using h.symm
        have hs2 : (nerveMap (QPoset.map.{u}
            (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk)))).monotone.functor).app
              (op ⦋d⦌) s0 = s₂ := by
          refine ComposableArrows.ext (fun a ↦ ULift.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          have ha := congrArg ULift.down (Functor.congr_obj hEq a)
          have h1 := congrArg (fun q ↦ (QPoset.map.{u} (SimplexCategory.δ j) q).down)
            (Functor.congr_obj hs1 a)
          have h2 : (QPoset.map.{u} (SimplexCategory.δ j)
              (QPoset.map.{u} (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)))
                (s0.obj a))).down =
              (QPoset.map.{u} (SimplexCategory.δ k)
                (QPoset.map.{u} (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk)))
                  (s0.obj a))).down := by
            have := congrArg (fun f ↦ (QPoset.map.{u} f (s0.obj a)).down) hδcomp
            simpa only [QPoset.map_comp, OrderHom.comp_coe, Function.comp_apply] using this
          have hinj : ∀ (p q : QPoset0 (m' + 1)),
              (QPoset.map.{u} (SimplexCategory.δ k) (ULift.up p)).down =
                (QPoset.map.{u} (SimplexCategory.δ k) (ULift.up q)).down → p = q := by
            intro p q hpq
            cases p <;> cases q
            · injection hpq with hi hj
              have hi' := Fin.succAbove_right_injective hi
              have hj' := Fin.succAbove_right_injective hj
              subst hi' hj'; rfl
            · cases hpq
            · cases hpq
            · injection hpq with hr
              exact congrArg QPoset0.inr (Fin.succAbove_right_injective hr)
          exact hinj _ _ (h2.symm.trans (h1.trans ha))
        have hcomp := (boundary.IsCompatible.of_hom σ₀).δ_pred_comp j k hjk
        have hEqH : ((MParam T).δ (k.pred (Fin.ne_zero_of_lt hjk)) (sFace j)).h =
            ((MParam T).δ (j.castPred (Fin.ne_last_of_lt hjk)) (sFace k)).h := by
          have := congrArg (fun t : Δ[m'] ⟶ MParam T ↦ (yonedaEquiv t).h) hcomp
          simpa only [sFace, stdSimplex.yonedaEquiv_δ_comp] using this
        rw [← hs1, ← hs2]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hEqH (op ⦋d⦌)) s0
    intro k₁ k₂ d s₁ s₂ hEq
    rcases lt_trichotomy k₁ k₂ with hlt' | rfl | hgt
    · exact hlt k₁ k₂ hlt' s₁ s₂ hEq
    · have hinj : s₁ = s₂ := by
        refine ComposableArrows.ext (fun a ↦ ULift.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        have ha : (QPoset.map.{u} (SimplexCategory.δ k₁) (s₁.obj a)).down =
            (QPoset.map.{u} (SimplexCategory.δ k₁) (s₂.obj a)).down :=
          congrArg ULift.down (Functor.congr_obj hEq a)
        rcases h1 : (s₁.obj a).down with ⟨i₁, j₁, h⟩ | r₁ <;>
          rcases h2 : (s₂.obj a).down with ⟨i₂, j₂, h'⟩ | r₂
        · have hs1 : s₁.obj a = ULift.up (.inl i₁ j₁ h) := ULift.ext h1
          have hs2 : s₂.obj a = ULift.up (.inl i₂ j₂ h') := ULift.ext h2
          rw [hs1, hs2] at ha; injection ha with hi hj
          have hi' := Fin.succAbove_right_injective hi
          have hj' := Fin.succAbove_right_injective hj
          subst hi' hj'; rfl
        · have hs1 : s₁.obj a = ULift.up (.inl i₁ j₁ h) := ULift.ext h1
          have hs2 : s₂.obj a = ULift.up (.inr r₂) := ULift.ext h2
          rw [hs1, hs2] at ha; cases ha
        · have hs1 : s₁.obj a = ULift.up (.inr r₁) := ULift.ext h1
          have hs2 : s₂.obj a = ULift.up (.inl i₂ j₂ h') := ULift.ext h2
          rw [hs1, hs2] at ha; cases ha
        · have hs1 : s₁.obj a = ULift.up (.inr r₁) := ULift.ext h1
          have hs2 : s₂.obj a = ULift.up (.inr r₂) := ULift.ext h2
          rw [hs1, hs2] at ha; injection ha with hr
          exact congrArg QPoset0.inr (Fin.succAbove_right_injective hr)
      rw [hinj]
    · exact (hlt k₂ k₁ hgt s₂ s₁ hEq.symm).symm
  obtain ⟨g, hgP, hgR, hgFace⟩ := WSubcomplex.glue fP fR fFace hfP hfR hfFace
  have hlift : HasLiftingProperty (WSubcomplex.{u} (m + 1)).ι (terminal.from C) :=
    innerAnodyneExtensions_WSubcomplex (m + 1) _ (mem_innerFibrations (terminal.from C))
  have sq : CommSq g (WSubcomplex.{u} (m + 1)).ι (terminal.from C) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let σ' : nerve (Q'Poset.{u} (m + 1)) ⟶ C := sq.lift
  have hσ'_fac : (WSubcomplex.{u} (m + 1)).ι ≫ σ' = g := sq.fac_left
  refine ⟨σ', fun {d} sp ↦ ?_, fun {d} sr ↦ ?_, fun k {d} sf sq0 hsq ↦ ?_⟩
  · have hmem : (nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp ∈
        (WSubcomplex.{u} (m + 1)).obj (op ⦋d⦌) := Or.inl fun _ ↦ trivial
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ'_fac (op ⦋d⦌)) ⟨_, hmem⟩).trans
      (hgP sp hmem)
  · have hmem : (nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr ∈
        (WSubcomplex.{u} (m + 1)).obj (op ⦋d⦌) := Or.inr (Or.inl fun _ h ↦ h)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ'_fac (op ⦋d⦌)) ⟨_, hmem⟩).trans
      (hgR sr hmem)
  · have hmem : sq0 ∈ (WSubcomplex.{u} (m + 1)).obj (op ⦋d⦌) :=
      Or.inr (Or.inr ⟨k, fun a hmem ↦ by
        have ha := congrArg ULift.down (Functor.congr_obj hsq a)
        change (sq0.obj a).down.1 =
          (QPoset.map.{u} (SimplexCategory.δ k) (sf.obj a)).down at ha
        rw [ha] at hmem
        cases hq : (sf.obj a).down with
        | inl i j h =>
          have hsf : sf.obj a = ULift.up (.inl i j h) := ULift.ext hq
          rw [hsf] at hmem
          change k ∈ ({k.succAbove i, k.succAbove j} : Finset (Fin (m + 2))) at hmem
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact Fin.succAbove_ne k i h1.symm
          · exact Fin.succAbove_ne k j (Finset.mem_singleton.mp h2).symm
        | inr r =>
          have hsf : sf.obj a = ULift.up (.inr r) := ULift.ext hq
          rw [hsf] at hmem
          change k ∈ ({k.succAbove r} : Finset (Fin (m + 2))) at hmem
          exact Fin.succAbove_ne k r (Finset.mem_singleton.mp hmem).symm⟩)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ'_fac (op ⦋d⦌)) ⟨sq0, hmem⟩).trans
      (hgFace k sf sq0 hmem hsq)

private lemma mParam_slice_fill (T : A ⊗ B ⟶ C) (m : ℕ)
    (σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ MParam T)
    (aSimp : Δ[m + 1] ⟶ A.op) (cSimp : Δ[m + 1] ⟶ C)
    (hsFace_a : ∀ k : Fin (m + 2),
      (yonedaEquiv (boundary.ι k ≫ σ₀)).a = A.op.δ k (yonedaEquiv aSimp))
    (hsFace_c : ∀ k : Fin (m + 2),
      (yonedaEquiv (boundary.ι k ≫ σ₀)).c = C.δ k (yonedaEquiv cSimp))
    (hvLast_a : ((MParam T).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀))).a =
      A.op.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv aSimp))
    (hvLast_c : ((MParam T).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀))).c =
      C.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp))
    (hterm : IsTerminalMParamVertex T
      ((MParam T).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀))))
    (σ' : nerve (Q'Poset.{u} (m + 1)) ⟶ C)
    (hσ'_P : ∀ {d : ℕ} (sp : (nerve (P'Poset.{u} (m + 1))) _⦋d⦌),
      σ'.app (op ⦋d⦌)
        ((nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp) =
      (lift
        (nerveMap (P'Poset.toP.{u} (m + 1)).monotone.functor ≫
          nerveMap (PPoset.projA.{u} (m + 1)).monotone.functor ≫
          (stdSimplex.isoNerve (m + 1)).inv ≫
          yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp)))
        (nerveMap (P'Poset.projB'.{u} m).monotone.functor ≫
          (stdSimplex.isoNerve m).inv ≫
          yonedaEquiv.symm (yonedaEquiv (boundary.ι (Fin.last (m + 1)) ≫ σ₀)).b) ≫
        T).app (op ⦋d⦌) sp)
    (hσ'_R : ∀ {d : ℕ} (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌),
      σ'.app (op ⦋d⦌)
        ((nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr) =
      ((stdSimplex.isoNerve (m + 1)).inv ≫ cSimp).app (op ⦋d⦌) sr)
    (hσ'_face : ∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPoset.{u} m)) _⦋d⦌)
      (sq0 : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌),
      (nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq0 =
        (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf →
      σ'.app (op ⦋d⦌) sq0 = (yonedaEquiv (boundary.ι k ≫ σ₀)).h.app (op ⦋d⦌) sf) :
    let aLast := A.op.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op
      (yonedaEquiv aSimp)
    let cLast := C.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp)
    let Fa : B ⟶ C := lift (const (A.opObjEquiv aLast)) (𝟙 B) ≫ T
    ∃ ψ : Δ[m + 1] ⟶ PullbackSlice Fa cLast,
      (∀ k : Fin (m + 2),
        yonedaEquiv (stdSimplex.δ k ≫ ψ ≫ Limits.pullback.fst Fa _) =
          (yonedaEquiv (boundary.ι k ≫ σ₀)).b) ∧
      (∀ (k : Fin (m + 2)), k < Fin.last (m + 1) →
        (slice.objEquiv (yonedaEquiv (stdSimplex.δ k ≫ ψ ≫ Limits.pullback.snd Fa _))).1 =
          (coneToJoin m).hom ≫ nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫
            (yonedaEquiv (boundary.ι k ≫ σ₀)).h) ∧
      ((slice.objEquiv (yonedaEquiv
          (stdSimplex.δ (Fin.last (m + 1)) ≫ ψ ≫ Limits.pullback.snd Fa _))).1 =
        (coneToJoin m).hom ≫ nerveMap (Q'Poset.coneFaceHom.{u} (m + 1)).monotone.functor ≫ σ') := by
  classical
  dsimp only
  let sFace (k : Fin (m + 2)) : (MParam T) _⦋m⦌ := yonedaEquiv (boundary.ι k ≫ σ₀)
  let aLast : A.op _⦋0⦌ :=
    A.op.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv aSimp)
  let cLast : C _⦋0⦌ :=
    C.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp)
  let Fa : B ⟶ C := lift (const (A.opObjEquiv aLast)) (𝟙 B) ≫ T
  let vLast : (MParam T) _⦋0⦌ :=
    (MParam T).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op (sFace 0)
  let sliceFaceMap (k : Fin (m + 2)) : nerve (ULift.{u} (Fin (m + 2))) ⟶ C :=
    if k < Fin.last (m + 1) then
      nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫ (sFace k).h
    else
      nerveMap (Q'Poset.coneFaceHom.{u} (m + 1)).monotone.functor ≫ σ'
  have hcLast_k : ∀ (k : Fin (m + 2)), k < Fin.last (m + 1) →
      SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ SimplexCategory.δ k =
        SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)) := fun k hk ↦ by
    ext i; fin_cases i
    exact congrArg Fin.val (succAbove_last_of_lt_last hk)
  have hslice_last_eq : ∀ k : Fin (m + 2),
      join.inr (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫ sliceFaceMap k = const cLast := by
    intro k
    by_cases hk : k < Fin.last (m + 1)
    · simp only [sliceFaceMap, hk, ↓reduceIte]
      rw [mParamSimplex_coneHom_apex_eq (sFace k), hsFace_c k, SimplicialObject.δ]
      have hcc : C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
          (C.map (SimplexCategory.δ k).op (yonedaEquiv cSimp)) = cLast := by
        change (C.map (SimplexCategory.δ k).op ≫
          C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) (yonedaEquiv cSimp) = cLast
        rw [← C.map_comp, ← op_comp, hcLast_k k hk]
      exact congrArg const hcc
    · simp only [sliceFaceMap, hk, ↓reduceIte]
      refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      let sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌ :=
        (show Monotone (fun _ : Fin (d + 1) ↦ ULift.up (Fin.last (m + 1))) from
          fun _ _ _ ↦ le_rfl).functor
      have hsr : (nerveMap (Q'Poset.coneFaceHom.{u} (m + 1)).monotone.functor).app (op ⦋d⦌)
          ((join.inr (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x) =
          (nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr := by
        refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        apply Q'Poset.toQ_injective (m + 1)
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (join_inr_comp_coneToJoin_hom m) (op ⦋d⦌)) x
        have h1' := Functor.congr_obj h1 a
        change Q'Poset.toQ.{u} (m + 1) (Q'Poset.coneFaceHom.{u} (m + 1)
          (((join.inr Δ[m] Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x).obj a)) =
          ULift.up (.inr (Fin.last (m + 1)))
        rw [h1']
        exact ULift.ext (Q'Poset.coneFaceHom_last.{u} (m + 1))
      change σ'.app (op ⦋d⦌) ((nerveMap (Q'Poset.coneFaceHom.{u} (m + 1)).monotone.functor).app
          (op ⦋d⦌) ((join.inr Δ[m] Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x)) =
        (const cLast).app (op ⦋d⦌) x
      rw [hsr]
      refine (hσ'_R sr).trans ?_
      change cSimp.app (op ⦋d⦌) ((stdSimplex.isoNerve (m + 1)).inv.app (op ⦋d⦌) sr) =
        C.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op cLast
      have hsr_inv : (stdSimplex.isoNerve (m + 1)).inv.app (op ⦋d⦌) sr =
          (Δ[m + 1] : SSet.{u}).map
            (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op
              (yonedaEquiv (𝟙 (Δ[m + 1] : SSet.{u}))) :=
        stdSimplex.ext _ _ fun _ ↦ rfl
      rw [hsr_inv]
      have hnat := ConcreteCategory.congr_hom
        (cSimp.naturality (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op)
        (yonedaEquiv (𝟙 (Δ[m + 1] : SSet.{u})))
      refine hnat.trans ?_
      have hfac : SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ (Fin.last (m + 1)) =
          SimplexCategory.const ⦋d⦌ ⦋0⦌ 0 ≫
            SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)) := by
        ext _; rfl
      change C.map (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp) =
        C.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op
          (C.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp))
      rw [hfac, op_comp, C.map_comp]; rfl
  have hslice_base_eq : ∀ k : Fin (m + 2),
      join.inl (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫ sliceFaceMap k =
        yonedaEquiv.symm (sFace k).b ≫ Fa := by
    intro k
    by_cases hk : k < Fin.last (m + 1)
    · simp only [sliceFaceMap, hk, ↓reduceIte]
      rw [mParamSimplex_coneHom_base_eq (sFace k), hsFace_a k, SimplicialObject.δ]
      have haa : A.op.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
          (A.op.map (SimplexCategory.δ k).op (yonedaEquiv aSimp)) = aLast := by
        change (A.op.map (SimplexCategory.δ k).op ≫
          A.op.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) (yonedaEquiv aSimp) = aLast
        rw [← A.op.map_comp, ← op_comp, hcLast_k k hk]
      exact congrArg (fun a0 ↦ yonedaEquiv.symm (sFace k).b ≫
        (lift (const (A.opObjEquiv a0)) (𝟙 B) ≫ T)) haa
    · have hk_eq : k = Fin.last (m + 1) := le_antisymm (Fin.le_last k) (not_lt.mp hk)
      simp only [sliceFaceMap, hk, ↓reduceIte]
      rw [hk_eq]
      refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      let sp : (nerve (P'Poset.{u} (m + 1))) _⦋d⦌ :=
        (show Monotone (fun a : Fin (d + 1) ↦
            (ULift.up ⟨⟨Fin.last (m + 1), (x a).castSucc, Fin.le_last _⟩,
              Fin.castSucc_lt_last (x a)⟩ : P'Poset.{u} (m + 1))) from
          fun _ _ hab ↦
            ⟨le_rfl, Fin.castSucc_le_castSucc_iff.mpr
              ((stdSimplex.objEquiv x).toOrderHom.monotone hab)⟩).functor
      have hsp_eq : (nerveMap (Q'Poset.coneFaceHom.{u} (m + 1)).monotone.functor).app (op ⦋d⦌)
          ((join.inl (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x) =
          (nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp := by
        refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        apply Q'Poset.toQ_injective (m + 1)
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (join_inl_comp_coneToJoin_hom m) (op ⦋d⦌)) x
        have h1' := Functor.congr_obj h1 a
        change ULift.up (Q'Poset.coneFaceHom.{u} (m + 1)
          (((join.inl Δ[m] Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x).obj a)).down.1 =
          ULift.up (.inl (Fin.last (m + 1)) (x a).castSucc (Fin.le_last _))
        rw [h1']
        have hδ : (Fin.last (m + 1)).succAbove (x a) = (x a).castSucc :=
          congrFun Fin.succAbove_last (x a)
        change ULift.up (Q'Poset.coneFaceHom.{u} (m + 1)
          (ULift.up ((Fin.last (m + 1)).succAbove (x a)))).down.1 = _
        rw [hδ]
        exact ULift.ext (Q'Poset.coneFaceHom_castSucc.{u} (m + 1) (x a))
      change σ'.app (op ⦋d⦌) ((nerveMap (Q'Poset.coneFaceHom.{u} (m + 1)).monotone.functor).app
          (op ⦋d⦌) ((join.inl Δ[m] Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x)) =
        (yonedaEquiv.symm (sFace (Fin.last (m + 1))).b ≫ Fa).app (op ⦋d⦌) x
      rw [hsp_eq]
      refine (hσ'_P sp).trans ?_
      simp only [Fa, SSet.comp_app, CategoryTheory.comp_apply, lift_app_apply, SSet.id_app,
        ConcreteCategory.id_apply]
      refine congrArg (T.app (op ⦋d⦌)) (Prod.ext ?_ ?_)
      · have hproj : ((stdSimplex.isoNerve (m + 1)).inv.app (op ⦋d⦌)
            ((nerveMap (PPoset.projA.{u} (m + 1)).monotone.functor).app (op ⦋d⦌)
              ((nerveMap (P'Poset.toP.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp))) =
            yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ 0)) := by
          refine stdSimplex.ext _ _ fun _ ↦ ?_
          change (Fin.last (m + 1)).rev = (0 : Fin (m + 2))
          exact Fin.rev_last (m + 1)
        rw [hproj]
        have hq : (yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp))).app (op ⦋d⦌)
            (yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ 0))) =
            yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ 0) ≫
              yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp))) := by
          rw [yonedaEquiv_comp]
        rw [hq, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
        have hfac : SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ 0 =
            SimplexCategory.const ⦋d⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0 := by
          ext _; rfl
        rw [hfac, op_comp, A.map_comp]
        change A.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op
            (A.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op (A.opObjEquiv (yonedaEquiv aSimp))) =
          A.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op (A.opObjEquiv aLast)
        congr 1
        dsimp only [aLast]
        rw [op_map, Equiv.apply_symm_apply]
        change A.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op (A.opObjEquiv (yonedaEquiv aSimp)) =
          A.map (SimplexCategory.rev.map
            (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)))).op
            (A.opObjEquiv (yonedaEquiv aSimp))
        rw [rev_map_const_last]
      · have hproj : ((stdSimplex.isoNerve m).inv.app (op ⦋d⦌)
            ((nerveMap (P'Poset.projB'.{u} m).monotone.functor).app (op ⦋d⦌) sp)) = x :=
          stdSimplex.ext _ _ fun _ ↦ rfl
        rw [hproj]
  let faceMap (k : Fin (m + 2)) : Δ[m] ⟶ PullbackSlice Fa cLast :=
    Limits.pullback.lift
      (yonedaEquiv.symm (sFace k).b)
      (yonedaEquiv.symm (slice.objEquiv.symm
        ⟨(coneToJoin m).hom ≫ sliceFaceMap k, hslice_last_eq k⟩))
      (by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, slice.π_app,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change Fa.app (op ⦋m⦌) (sFace k).b =
          yonedaEquiv (join.inl (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫ sliceFaceMap k)
        rw [hslice_base_eq k, yonedaEquiv_comp, Equiv.apply_symm_apply])
  have hcompat_ψ : boundary.IsCompatible faceMap := by
    cases m with
    | zero => exact (boundary.isCompatible_zero_iff_true _).2 trivial
    | succ m' =>
      rw [boundary.isCompatible_iff]
      intro j k hjk
      have hcomp := (boundary.IsCompatible.of_hom σ₀).δ_pred_comp j k hjk
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst]
        have hbi : ∀ i : Fin (m' + 3),
            yonedaEquiv.symm (sFace i).b = boundary.ι i ≫ σ₀ ≫ bParam T := fun i ↦
          yonedaEquiv.injective (by
            rw [Equiv.apply_symm_apply, ← Category.assoc, yonedaEquiv_comp]; rfl)
        rw [hbi j, hbi k]
        simpa only [Category.assoc] using congrArg (· ≫ bParam T) hcomp
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]
        apply yonedaEquiv.injective
        apply slice.objEquiv.injective
        apply Subtype.ext
        rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [SimplicialObject.δ, slice.objEquiv_map_coe, Equiv.apply_symm_apply,
          SimplicialObject.δ, slice.objEquiv_map_coe, Equiv.apply_symm_apply]
        change join.map
              (SSet.stdSimplex.{u}.map (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))))
              (𝟙 Δ[0]) ≫ (coneToJoin (m' + 1)).hom ≫ sliceFaceMap j =
          join.map
              (SSet.stdSimplex.{u}.map (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))))
              (𝟙 Δ[0]) ≫ (coneToJoin (m' + 1)).hom ≫ sliceFaceMap k
        conv_lhs => rw [← Category.assoc, join_map_comp_coneToJoin_hom, Category.assoc]
        conv_rhs => rw [← Category.assoc, join_map_comp_coneToJoin_hom, Category.assoc]
        congr 1
        have hj_lt : j < Fin.last (m' + 2) := lt_of_lt_of_le hjk (Fin.le_last k)
        simp only [sliceFaceMap, hj_lt, ↓reduceIte]
        by_cases hk : k < Fin.last (m' + 2)
        · simp only [hk, ↓reduceIte]
          have hkp : k.pred (Fin.ne_zero_of_lt hjk) < Fin.last (m' + 1) := by
            rw [Fin.lt_def]; simp only [Fin.val_pred, Fin.val_last]
            have : k.val < m' + 2 := hk; omega
          have hjp : j.castPred (Fin.ne_last_of_lt hjk) < Fin.last (m' + 1) := by
            rw [Fin.lt_def]; simp only [Fin.coe_castPred, Fin.val_last]
            have : j.val < k.val := hjk; have : k.val < m' + 2 := hk; omega
          conv_lhs => rw [← Category.assoc, extendLast_δ_comp_coneHom hkp, Category.assoc]
          conv_rhs => rw [← Category.assoc, extendLast_δ_comp_coneHom hjp, Category.assoc]
          congr 1
          have h1 := congrArg (fun t : Δ[m'] ⟶ MParam T ↦ (yonedaEquiv t).h) hcomp
          rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h1
          exact h1
        · have hk_eq : k = Fin.last (m' + 2) := le_antisymm (Fin.le_last k) (not_lt.mp hk)
          simp only [hk, ↓reduceIte]
          refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun sc ↦ ?_)
          let sf : (nerve (QPoset.{u} (m' + 1))) _⦋d⦌ :=
            (nerveMap (uliftOrderHom.{u}
                (extendLast
                  (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))))).monotone.functor ≫
              nerveMap (QPoset.coneHom.{u} (m' + 1)).monotone.functor).app (op ⦋d⦌) sc
          let sq0 : (nerve (Q'Poset.{u} (m' + 2))) _⦋d⦌ :=
            (nerveMap (uliftOrderHom.{u}
                (extendLast
                  (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))))).monotone.functor ≫
              nerveMap (Q'Poset.coneFaceHom.{u} (m' + 2)).monotone.functor).app (op ⦋d⦌) sc
          have hsq_eq : (nerveMap (Q'Poset.toQ.{u} (m' + 2)).monotone.functor).app (op ⦋d⦌) sq0 =
              (nerveMap (QPoset.map.{u} (SimplexCategory.δ j)).monotone.functor).app
                (op ⦋d⦌) sf :=
            ComposableArrows.ext
              (fun a ↦ ULift.ext (qPoset_coneFaceHom_extendLast_eq.{u} hjk hk_eq (sc.obj a).down))
              (fun _ _ ↦ Subsingleton.elim _ _)
          exact (hσ'_face j sf sq0 hsq_eq).symm
  let ψ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ PullbackSlice Fa cLast := hcompat_ψ.desc
  have hterm' : (PullbackSlice Fa cLast).IsTerminalVertex
      ((PullbackSlice Fa cLast).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ ψ₀))) := by
    have hEqSpace : ∀ (a' : A.op _⦋0⦌) (c' : C _⦋0⦌) (ha : vLast.a = a') (hc : vLast.c = c'),
        PullbackSlice (lift (const (A.opObjEquiv vLast.a)) (𝟙 B) ≫ T) vLast.c =
          PullbackSlice (lift (const (A.opObjEquiv a')) (𝟙 B) ≫ T) c' := by
      rintro _ _ rfl rfl; rfl
    have hterm_ac : ∀ (a' : A.op _⦋0⦌) (c' : C _⦋0⦌) (ha : vLast.a = a') (hc : vLast.c = c'),
        (PullbackSlice (lift (const (A.opObjEquiv a')) (𝟙 B) ≫ T) c').IsTerminalVertex
          ((eqToHom (hEqSpace a' c' ha hc)).app (op ⦋0⦌)
            (mParamVertexToPullbackSlice T vLast)) := by
      rintro _ _ rfl rfl
      rw [eqToHom_refl]; exact hterm
    have hlast_eq : (PullbackSlice Fa cLast).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ ψ₀)) =
        (eqToHom (hEqSpace aLast cLast hvLast_a hvLast_c)).app (op ⦋0⦌)
          (mParamVertexToPullbackSlice T vLast) := by
      have h0lt : (0 : Fin (m + 2)) < Fin.last (m + 1) := by
        rw [Fin.lt_def]; simp
      have h0c_last : join.inr (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫
          nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫ (sFace 0).h = const cLast := by
        have h := hslice_last_eq 0
        simp only [sliceFaceMap, h0lt, ↓reduceIte] at h
        exact h
      have hw0 : ∀ (a' : A.op _⦋0⦌) (c' : C _⦋0⦌) (ha : vLast.a = a')
          (h0c : join.inr (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫
            nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫ (sFace 0).h = const c'),
          yonedaEquiv.symm (sFace 0).b ≫ (lift (const (A.opObjEquiv a')) (𝟙 B) ≫ T) =
            yonedaEquiv.symm (slice.objEquiv.symm
              ⟨(coneToJoin m).hom ≫ nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫
                (sFace 0).h, h0c⟩) ≫ slice.π (const c') := fun a' c' ha h0c ↦ by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, slice.π_app,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hL := mParamSimplex_coneHom_base_eq (sFace 0)
        change (lift (const (A.opObjEquiv a')) (𝟙 B) ≫ T).app (op ⦋m⦌) (sFace 0).b =
          yonedaEquiv (join.inl (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫
            nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫ (sFace 0).h)
        rw [hL, yonedaEquiv_comp, Equiv.apply_symm_apply]
        have ha' : A.op.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op (sFace 0).a = a' := ha
        rw [ha']
      have htrans : ∀ (a' : A.op _⦋0⦌) (c' : C _⦋0⦌) (ha : vLast.a = a') (hc : vLast.c = c')
          (h0c : join.inr (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫
            nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫ (sFace 0).h = const c'),
          (PullbackSlice (lift (const (A.opObjEquiv a')) (𝟙 B) ≫ T) c').map
            (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
            (yonedaEquiv (Limits.pullback.lift
              (yonedaEquiv.symm (sFace 0).b)
              (yonedaEquiv.symm (slice.objEquiv.symm
                ⟨(coneToJoin m).hom ≫ nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫
                  (sFace 0).h, h0c⟩))
              (hw0 a' c' ha h0c))) =
            (eqToHom (hEqSpace a' c' ha hc)).app (op ⦋0⦌)
              (mParamVertexToPullbackSlice T vLast) := by
        rintro _ _ rfl rfl h0c
        rw [eqToHom_refl]; change _ = mParamVertexToPullbackSlice T vLast
        apply yonedaEquiv.symm.injective
        rw [← yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
        apply Limits.pullback.hom_ext
        · apply yonedaEquiv.injective
          rw [Category.assoc, Limits.pullback.lift_fst, yonedaEquiv_symm_naturality_left,
            Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply,
            pullback_fst_mParamVertexToPullbackSlice]
          rfl
        · apply yonedaEquiv.injective
          apply slice.objEquiv.injective
          apply Subtype.ext
          rw [Category.assoc, Limits.pullback.lift_snd, yonedaEquiv_symm_naturality_left,
            Equiv.apply_symm_apply, slice.objEquiv_map_coe, Equiv.apply_symm_apply,
            yonedaEquiv_comp, Equiv.apply_symm_apply, pullback_snd_mParamVertexToPullbackSlice]
          change join.map (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))
              (𝟙 Δ[0]) ≫ (coneToJoin m).hom ≫
                nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫ (sFace 0).h =
            (coneToJoin 0).hom ≫ nerveMap (QPoset.coneHom.{u} 0).monotone.functor ≫
              nerveMap (QPoset.map.{u}
                (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).monotone.functor ≫
                (sFace 0).h
          rw [← Category.assoc, join_map_comp_coneToJoin_hom, Category.assoc,
            ← Category.assoc (nerveMap (uliftOrderHom.{u} _).monotone.functor),
            extendLast_const_last_comp_coneHom, Category.assoc]
      have hf0 : boundary.ι 0 ≫ ψ₀ = faceMap 0 := hcompat_ψ.ι_desc 0
      rw [hf0]
      have hfm : faceMap 0 = Limits.pullback.lift (yonedaEquiv.symm (sFace 0).b)
          (yonedaEquiv.symm (slice.objEquiv.symm
            ⟨(coneToJoin m).hom ≫ nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫
              (sFace 0).h, h0c_last⟩)) (hw0 aLast cLast hvLast_a h0c_last) := by
        apply Limits.pullback.hom_ext
        · dsimp only [faceMap, Fa]
          rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst]
        · dsimp only [faceMap, Fa]
          rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd]
          apply yonedaEquiv.injective; apply slice.objEquiv.injective; apply Subtype.ext
          simp only [Equiv.apply_symm_apply, sliceFaceMap, h0lt, ↓reduceIte]
      rw [hfm]
      exact htrans aLast cLast hvLast_a hvLast_c h0c_last
    rw [hlast_eq]; exact hterm_ac aLast cLast hvLast_a hvLast_c
  obtain ⟨ψ, hψ⟩ := (isTerminalVertex_iff _).mp hterm' ψ₀ rfl
  have hface : ∀ k : Fin (m + 2), stdSimplex.δ k ≫ ψ = faceMap k := fun k ↦ by
    have h1 := congrArg (boundary.ι k ≫ ·) hψ
    rw [hcompat_ψ.ι_desc, boundary.ι_ι_assoc] at h1
    exact h1.symm
  refine ⟨ψ, fun k ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · have h1 := congrArg (fun f ↦ yonedaEquiv (f ≫ Limits.pullback.fst Fa _)) (hface k)
    rw [Category.assoc, Limits.pullback.lift_fst, Equiv.apply_symm_apply] at h1
    simpa only [Category.assoc] using h1
  · have h1 := congrArg (fun f ↦ (slice.objEquiv (yonedaEquiv
        (f ≫ Limits.pullback.snd Fa _))).1) (hface k)
    rw [Category.assoc, Limits.pullback.lift_snd, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h1
    simpa only [sliceFaceMap, hk, ↓reduceIte, Category.assoc] using h1
  · have h1 := congrArg (fun f ↦ (slice.objEquiv (yonedaEquiv
        (f ≫ Limits.pullback.snd Fa _))).1) (hface (Fin.last (m + 1)))
    rw [Category.assoc, Limits.pullback.lift_snd, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h1
    have hnlt : ¬ (Fin.last (m + 1) < Fin.last (m + 1)) := lt_irrefl _
    simpa only [sliceFaceMap, hnlt, ↓reduceIte, Category.assoc] using h1

/-- **Single-simplex terminal filling for `pParam T : MParam T ⟶ A.op ⊗ C`**: every partial
boundary `σ₀ : ∂Δ[m + 1] ⟶ MParam T` extending over `acSimp : Δ[m + 1] ⟶ A.op ⊗ C` whose last
vertex is terminal admits a filler `σ : Δ[m + 1] ⟶ MParam T` over `acSimp`. -/
theorem mParam_terminal_fill [Quasicategory C] (T : A ⊗ B ⟶ C) (m : ℕ)
    (σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ MParam T) (acSimp : Δ[m + 1] ⟶ A.op ⊗ C)
    (hp : σ₀ ≫ pParam T = ∂Δ[m + 1].ι ≫ acSimp)
    (hterm : IsTerminalMParamVertex T
      ((MParam T).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀)))) :
    ∃ σ : Δ[m + 1] ⟶ MParam T, ∂Δ[m + 1].ι ≫ σ = σ₀ ∧ σ ≫ pParam T = acSimp := by
  classical
  let aSimp : Δ[m + 1] ⟶ A.op := acSimp ≫ fst A.op C
  let cSimp : Δ[m + 1] ⟶ C := acSimp ≫ snd A.op C
  let sFace (k : Fin (m + 2)) : (MParam T) _⦋m⦌ := yonedaEquiv (boundary.ι k ≫ σ₀)
  let aLast : A.op _⦋0⦌ :=
    A.op.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv aSimp)
  let cLast : C _⦋0⦌ :=
    C.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp)
  let Fa : B ⟶ C := lift (const (A.opObjEquiv aLast)) (𝟙 B) ≫ T
  have hsFace_a : ∀ k : Fin (m + 2), (sFace k).a = A.op.δ k (yonedaEquiv aSimp) := fun k ↦ by
    have h1 : yonedaEquiv ((boundary.ι k ≫ σ₀) ≫ (pParam T ≫ fst A.op C)) =
        yonedaEquiv (stdSimplex.δ k ≫ aSimp) := by
      rw [Category.assoc, ← Category.assoc σ₀, hp, ← Category.assoc, boundary.ι_ι_assoc]
      rfl
    rw [yonedaEquiv_comp] at h1
    exact h1.trans (stdSimplex.yonedaEquiv_δ_comp aSimp k)
  have hsFace_c : ∀ k : Fin (m + 2), (sFace k).c = C.δ k (yonedaEquiv cSimp) := fun k ↦ by
    have h1 : yonedaEquiv ((boundary.ι k ≫ σ₀) ≫ (pParam T ≫ snd A.op C)) =
        yonedaEquiv (stdSimplex.δ k ≫ cSimp) := by
      rw [Category.assoc, ← Category.assoc σ₀, hp, ← Category.assoc, boundary.ι_ι_assoc]
      rfl
    rw [yonedaEquiv_comp] at h1
    exact h1.trans (stdSimplex.yonedaEquiv_δ_comp cSimp k)
  have hc0 : SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ SimplexCategory.δ (0 : Fin (m + 2)) =
      SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)) := by
    ext i; fin_cases i
    change ((0 : Fin (m + 2)).succAbove (Fin.last m)).val = (Fin.last (m + 1)).val
    simp
  have hvLast_a : ((MParam T).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op (sFace 0)).a =
      aLast := by
    change A.op.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op (sFace 0).a = aLast
    rw [hsFace_a 0, SimplicialObject.δ]
    change (A.op.map (SimplexCategory.δ (0 : Fin (m + 2))).op ≫
      A.op.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) (yonedaEquiv aSimp) = aLast
    rw [← A.op.map_comp, ← op_comp, hc0]
  have hvLast_c : ((MParam T).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op (sFace 0)).c =
      cLast := by
    change C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op (sFace 0).c = cLast
    rw [hsFace_c 0, SimplicialObject.δ]
    change (C.map (SimplexCategory.δ (0 : Fin (m + 2))).op ≫
      C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) (yonedaEquiv cSimp) = cLast
    rw [← C.map_comp, ← op_comp, hc0]
  obtain ⟨σ', hσ'_P, hσ'_R, hσ'_face⟩ :=
    mParam_glue_extend T m σ₀ aSimp cSimp hsFace_a hsFace_c
  obtain ⟨ψ, hψ_fst, hψ_snd_lt, hψ_snd_last⟩ :=
    mParam_slice_fill T m σ₀ aSimp cSimp hsFace_a hsFace_c hvLast_a hvLast_c hterm
      σ' hσ'_P hσ'_R hσ'_face
  let bNew : B _⦋m + 1⦌ := yonedaEquiv (ψ ≫ Limits.pullback.fst Fa _)
  let uNew : (Δ[m + 1] : SSet.{u}).join Δ[0] ⟶ C :=
    (slice.objEquiv (yonedaEquiv (ψ ≫ Limits.pullback.snd Fa _))).1
  let τ : nerve (ULift.{u} (Fin (m + 3))) ⟶ C := (coneToJoin (m + 1)).inv ≫ uNew
  have hcompat_glue : nerveMap (Q'Poset.coneFaceHom.{u} (m + 1)).monotone.functor ≫ σ' =
      nerveMap (uliftOrderHom.{u}
        (SimplexCategory.δ (Fin.last (m + 1)).castSucc)).monotone.functor ≫ τ := by
    have hlhs : (slice.objEquiv (yonedaEquiv
        (stdSimplex.δ (Fin.last (m + 1)) ≫ ψ ≫ Limits.pullback.snd Fa _))).1 =
        join.map (stdSimplex.δ (Fin.last (m + 1))) (𝟙 Δ[0]) ≫ uNew := by
      rw [stdSimplex.yonedaEquiv_δ_comp, SimplicialObject.δ, slice.objEquiv_map_coe]; rfl
    have h1 : join.map (stdSimplex.δ (Fin.last (m + 1))) (𝟙 Δ[0]) ≫ uNew =
        (coneToJoin m).hom ≫ nerveMap (Q'Poset.coneFaceHom.{u} (m + 1)).monotone.functor ≫ σ' :=
      hlhs.symm.trans hψ_snd_last
    rw [← cancel_epi (coneToJoin m).hom, h1.symm]
    dsimp only [τ]
    rw [← extendLast_δ_last m, ← Category.assoc (coneToJoin m).hom,
      ← join_map_comp_coneToJoin_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  obtain ⟨hNew, hhQ', hhCone⟩ := nerveQ_glue σ' τ hcompat_glue
  let sNew : (MParam T) _⦋m + 1⦌ := {
    a := yonedaEquiv aSimp
    b := bNew
    c := yonedaEquiv cSimp
    h := hNew
    left_eq := by
      dsimp only [Opposite.unop_op, SimplexCategory.len_mk]
      refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun sp ↦ ?_)
      by_cases htop : (ULift.up ⟨Fin.last (m + 1), Fin.last (m + 1), le_rfl⟩ :
          PPoset.{u} (m + 1)) ∈ Set.range sp.obj
      · obtain ⟨a₀, ha₀⟩ := htop
        have hfst_last : ∀ a : Fin (d + 1), (sp.obj a).down.fst = Fin.last (m + 1) := fun a ↦ by
          rcases le_total a a₀ with hle | hge
          · have h1 := (sp.monotone hle).1
            rw [ha₀] at h1
            exact le_antisymm (Fin.le_last _) h1
          · have h2 := (sp.monotone hge).2
            rw [ha₀] at h2
            exact le_antisymm (Fin.le_last _) (h2.trans (sp.obj a).down.le)
        let sb : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌ :=
          (nerveMap (PPoset.projB.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp
        have hsp_ls : sp = (nerveMap (PPoset.lastSlice.{u} (m + 1)).monotone.functor).app
            (op ⦋d⦌) sb :=
          ComposableArrows.ext (fun a ↦ ULift.ext (by
            have hf := hfst_last a
            cases hq : (sp.obj a).down with
            | mk fst snd le =>
              change (⟨fst, snd, le⟩ : PPoset0 (m + 1)) =
                ⟨Fin.last (m + 1), (sp.obj a).down.snd, Fin.le_last _⟩
              rw [hq] at hf ⊢
              subst hf; rfl)) (fun _ _ ↦ Subsingleton.elim _ _)
        have hbase : join.inl (Δ[m + 1] : SSet.{u}) Δ[0] ≫ uNew = yonedaEquiv.symm bNew ≫ Fa := by
          apply yonedaEquiv.injective
          have hcond := congrArg yonedaEquiv
            (show (ψ ≫ Limits.pullback.fst Fa _) ≫ Fa =
                (ψ ≫ Limits.pullback.snd Fa _) ≫ slice.π _ by
              rw [Category.assoc, Category.assoc, Limits.pullback.condition])
          conv_lhs at hcond => rw [yonedaEquiv_comp]
          conv_rhs at hcond => rw [yonedaEquiv_comp, slice.π_app]
          conv_rhs => rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact hcond.symm
        have hLS : nerveMap (PPoset.lastSlice.{u} (m + 1)).monotone.functor ≫
            nerveMap (PPoset.toQ.{u} (m + 1)).monotone.functor ≫ hNew =
            (stdSimplex.isoNerve (m + 1)).inv ≫ yonedaEquiv.symm bNew ≫ Fa := by
          rw [← Category.assoc, pPoset_lastSlice_comp_toQ, Category.assoc, hhCone]
          dsimp only [τ]
          rw [← cancel_epi (stdSimplex.isoNerve (m + 1)).hom, ← Category.assoc,
            ← join_inl_comp_coneToJoin_hom, Category.assoc, Iso.hom_inv_id_assoc,
            Iso.hom_inv_id_assoc, hbase]
        change (nerveMap (PPoset.toQ.{u} (m + 1)).monotone.functor ≫ hNew).app (op ⦋d⦌) sp = _
        rw [hsp_ls]
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hLS (op ⦋d⦌)) sb
        refine h1.trans ?_
        simp only [Fa, SSet.comp_app, CategoryTheory.comp_apply, lift_app_apply, SSet.id_app,
          ConcreteCategory.id_apply]
        refine congrArg (T.app (op ⦋d⦌)) (Prod.ext ?_ ?_)
        · have hproj : ((stdSimplex.isoNerve (m + 1)).inv.app (op ⦋d⦌)
              ((nerveMap (PPoset.projA.{u} (m + 1)).monotone.functor).app (op ⦋d⦌)
                ((nerveMap (PPoset.lastSlice.{u} (m + 1)).monotone.functor).app
                  (op ⦋d⦌) sb))) =
              yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ 0)) := by
            refine stdSimplex.ext _ _ fun _ ↦ ?_
            change (Fin.last (m + 1)).rev = (0 : Fin (m + 2))
            exact Fin.rev_last (m + 1)
          rw [hproj]
          have hq : (yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp))).app (op ⦋d⦌)
              (yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ 0))) =
              yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ 0) ≫
                yonedaEquiv.symm (A.opObjEquiv (yonedaEquiv aSimp))) :=
            (yonedaEquiv_comp _ _).symm
          rw [hq, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
          have hfac : SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ 0 =
              SimplexCategory.const ⦋d⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0 := by
            ext _; rfl
          rw [hfac, op_comp, A.map_comp]
          change A.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op (A.opObjEquiv aLast) =
            A.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op
              (A.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op (A.opObjEquiv (yonedaEquiv aSimp)))
          congr 1
          dsimp only [aLast]
          rw [op_map, Equiv.apply_symm_apply]
          change A.map (SimplexCategory.rev.map
              (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)))).op
              (A.opObjEquiv (yonedaEquiv aSimp)) =
            A.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op (A.opObjEquiv (yonedaEquiv aSimp))
          rw [rev_map_const_last]
        · rfl
      · have hlt : ∀ a : Fin (d + 1), (sp.obj a).down.snd < Fin.last (m + 1) := fun a ↦ by
          by_contra hge
          have hsnd : (sp.obj a).down.snd = Fin.last (m + 1) :=
            le_antisymm (Fin.le_last _) (not_lt.mp hge)
          have hfst : (sp.obj a).down.fst = Fin.last (m + 1) :=
            le_antisymm (Fin.le_last _) (hsnd ▸ (sp.obj a).down.le)
          apply htop; refine ⟨a, ULift.ext ?_⟩
          cases hq : (sp.obj a).down with
          | mk fst snd le =>
            rw [hq] at hsnd hfst; subst hsnd hfst; rfl
        let sp' : (nerve (P'Poset.{u} (m + 1))) _⦋d⦌ :=
          (show Monotone (fun a : Fin (d + 1) ↦
              (ULift.up ⟨(sp.obj a).down, hlt a⟩ : P'Poset.{u} (m + 1))) from
            fun _ _ hab ↦ sp.monotone hab).functor
        have hq : (nerveMap (PPoset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp =
            (nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌)
              ((nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp') :=
          ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
        change hNew.app (op ⦋d⦌)
          ((nerveMap (PPoset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp) = _
        rw [hq]
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hhQ' (op ⦋d⦌))
          ((nerveMap (P'Poset.toQ'.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sp')
        refine h1.trans ((hσ'_P sp').trans ?_)
        simp only [SSet.comp_app, CategoryTheory.comp_apply, lift_app_apply]
        refine congrArg (T.app (op ⦋d⦌)) (Prod.ext rfl ?_)
        have hbLast : (sFace (Fin.last (m + 1))).b = B.δ (Fin.last (m + 1)) bNew :=
          (hψ_fst (Fin.last (m + 1))).symm.trans (stdSimplex.yonedaEquiv_δ_comp _ _)
        rw [hbLast, SimplicialObject.δ, ← yonedaEquiv_symm_naturality_left]
        change (yonedaEquiv.symm bNew).app (op ⦋d⦌) _ = (yonedaEquiv.symm bNew).app (op ⦋d⦌) _
        congr 1
        refine stdSimplex.ext _ _ fun a ↦ Fin.ext ?_
        change ((Fin.last (m + 1)).succAbove ⟨(sp.obj a).down.snd.val, hlt a⟩).val =
          (sp.obj a).down.snd.val
        rw [congrFun Fin.succAbove_last]; rfl
    right_eq := by
      dsimp only [Opposite.unop_op, SimplexCategory.len_mk]
      refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun sr ↦ ?_)
      have hq : (nerveMap (QPoset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr =
          (nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌)
            ((nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr) :=
        ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      change hNew.app (op ⦋d⦌)
        ((nerveMap (QPoset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr) = _
      rw [hq]
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hhQ' (op ⦋d⦌))
        ((nerveMap (Q'Poset.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr)
      refine h1.trans ((hσ'_R sr).trans ?_)
      rw [Equiv.symm_apply_apply] }
  refine ⟨yonedaEquiv.symm sNew, ?_, ?_⟩
  · symm
    rw [boundary.eq_ι_comp_iff]
    intro k
    rw [Equiv.apply_symm_apply]
    change sFace k = (MParam T).δ k sNew
    refine MParamSimplex.ext ?_ ?_ ?_ ?_
    · exact hsFace_a k
    · exact (hψ_fst k).symm.trans (stdSimplex.yonedaEquiv_δ_comp _ k)
    · exact hsFace_c k
    · refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun sf ↦ ?_)
      let q := (nerveMap (QPoset.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf
      change (sFace k).h.app (op ⦋d⦌) sf = hNew.app (op ⦋d⦌) q
      by_cases htop : ULift.up (.inl (Fin.last (m + 1)) (Fin.last (m + 1)) le_rfl) ∈
          Set.range q.obj
      · obtain ⟨a₀, ha₀⟩ := htop
        have hsf_a0 : ∃ h : Fin.last m ≤ Fin.last m,
            (sf.obj a₀).down = .inl (Fin.last m) (Fin.last m) h := by
          have ha : (QPoset.map.{u} (SimplexCategory.δ k) (sf.obj a₀)).down =
              .inl (Fin.last (m + 1)) (Fin.last (m + 1)) le_rfl := congrArg ULift.down ha₀
          cases hq : (sf.obj a₀).down with
          | inr r =>
            have hsf : sf.obj a₀ = ULift.up (.inr r) := ULift.ext hq
            rw [hsf] at ha; cases ha
          | inl i j h =>
            have hsf : sf.obj a₀ = ULift.up (.inl i j h) := ULift.ext hq
            rw [hsf] at ha
            injection ha with hi hj
            have hk_lt : k < Fin.last (m + 1) := by
              by_contra hge
              have hke : k = Fin.last (m + 1) := le_antisymm (Fin.le_last k) (not_lt.mp hge)
              subst hke; exact Fin.succAbove_ne (Fin.last (m + 1)) i hi
            have hi' : i = Fin.last m :=
              Fin.succAbove_right_injective (hi.trans (succAbove_last_of_lt_last hk_lt).symm)
            have hj' : j = Fin.last m :=
              Fin.succAbove_right_injective (hj.trans (succAbove_last_of_lt_last hk_lt).symm)
            subst hi' hj'; exact ⟨h, rfl⟩
        have hk_lt : k < Fin.last (m + 1) := by
          have ha : (QPoset.map.{u} (SimplexCategory.δ k) (sf.obj a₀)).down =
              .inl (Fin.last (m + 1)) (Fin.last (m + 1)) le_rfl := congrArg ULift.down ha₀
          obtain ⟨h, hq⟩ := hsf_a0
          have hsf : sf.obj a₀ = ULift.up (.inl (Fin.last m) (Fin.last m) h) := ULift.ext hq
          rw [hsf] at ha; injection ha with hi
          by_contra hge
          have hke : k = Fin.last (m + 1) := le_antisymm (Fin.le_last k) (not_lt.mp hge)
          subst hke; exact Fin.succAbove_ne (Fin.last (m + 1)) (Fin.last m) hi
        have hmem_cone : ∀ a, ∃ x : Fin (m + 2),
            (QPoset.coneHom.{u} m (ULift.up x)).down = (sf.obj a).down := by
          intro a
          obtain ⟨_, ha0'⟩ := hsf_a0
          rcases le_total a a₀ with hle | hge
          · have h1 : (sf.obj a).down ≤ .inl (Fin.last m) (Fin.last m) le_rfl := by
              have := sf.monotone hle; change (sf.obj a).down ≤ (sf.obj a₀).down at this
              rw [ha0'] at this; exact this
            cases hq : (sf.obj a).down with
            | inl i j h =>
              rw [hq] at h1
              have hi : i = Fin.last m := le_antisymm (Fin.le_last i) h1.1
              subst hi
              exact ⟨j.castSucc, QPoset.coneHom_castSucc.{u} m j⟩
            | inr _ => rw [hq] at h1; exact False.elim h1
          · have h1 : .inl (Fin.last m) (Fin.last m) le_rfl ≤ (sf.obj a).down := by
              have := sf.monotone hge; change (sf.obj a₀).down ≤ (sf.obj a).down at this
              rw [ha0'] at this; exact this
            cases hq : (sf.obj a).down with
            | inl i j h =>
              rw [hq] at h1
              have hj : j = Fin.last m := le_antisymm (Fin.le_last j) h1.2
              have hi : i = Fin.last m := le_antisymm (Fin.le_last i) (hj ▸ h)
              subst hi hj
              exact ⟨(Fin.last m).castSucc, QPoset.coneHom_castSucc.{u} m (Fin.last m)⟩
            | inr r =>
              rw [hq] at h1
              have hr : r = Fin.last m := le_antisymm (Fin.le_last r) h1
              subst hr
              exact ⟨Fin.last (m + 1), QPoset.coneHom_last.{u} m⟩
        have hmono_c : Monotone (fun a : Fin (d + 1) ↦ ULift.up (hmem_cone a).choose) := by
          intro a b hab
          have hle : QPoset.coneHom.{u} m (ULift.up (hmem_cone a).choose) ≤
              QPoset.coneHom.{u} m (ULift.up (hmem_cone b).choose) := by
            rw [ULift.ext (hmem_cone a).choose_spec, ULift.ext (hmem_cone b).choose_spec]
            exact sf.monotone hab
          change (hmem_cone a).choose ≤ (hmem_cone b).choose
          revert hle
          generalize (hmem_cone a).choose = xa; generalize (hmem_cone b).choose = xb
          refine Fin.lastCases ?_ (fun ia ↦ ?_) xa
          · refine Fin.lastCases (fun _ ↦ le_rfl) (fun ib h ↦ ?_) xb
            change (QPoset.coneHom.{u} m (ULift.up (Fin.last (m + 1)))).down ≤
              (QPoset.coneHom.{u} m (ULift.up ib.castSucc)).down at h
            rw [QPoset.coneHom_last.{u}, QPoset.coneHom_castSucc.{u}] at h
            exact False.elim h
          · refine Fin.lastCases (fun _ ↦ Fin.le_last _) (fun ib h ↦ ?_) xb
            change (QPoset.coneHom.{u} m (ULift.up ia.castSucc)).down ≤
              (QPoset.coneHom.{u} m (ULift.up ib.castSucc)).down at h
            rw [QPoset.coneHom_castSucc.{u}, QPoset.coneHom_castSucc.{u}] at h
            exact Fin.castSucc_le_castSucc_iff.mpr h.2
        let sc : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌ := hmono_c.functor
        have hsf_eq : (nerveMap (QPoset.coneHom.{u} m).monotone.functor).app (op ⦋d⦌) sc = sf :=
          ComposableArrows.ext (fun a ↦ ULift.ext (hmem_cone a).choose_spec)
            (fun _ _ ↦ Subsingleton.elim _ _)
        have hτk : nerveMap (uliftOrderHom.{u}
            (extendLast (SimplexCategory.δ k))).monotone.functor ≫
            τ = nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫ (sFace k).h := by
          have hlhs : (slice.objEquiv (yonedaEquiv
              (stdSimplex.δ k ≫ ψ ≫ Limits.pullback.snd Fa _))).1 =
              join.map (stdSimplex.δ k) (𝟙 Δ[0]) ≫ uNew := by
            rw [stdSimplex.yonedaEquiv_δ_comp, SimplicialObject.δ, slice.objEquiv_map_coe]; rfl
          have h1 : join.map (stdSimplex.δ k) (𝟙 Δ[0]) ≫ uNew =
              (coneToJoin m).hom ≫ nerveMap (QPoset.coneHom.{u} m).monotone.functor ≫
                (sFace k).h :=
            hlhs.symm.trans (hψ_snd_lt k hk_lt)
          rw [← cancel_epi (coneToJoin m).hom, ← h1]
          dsimp only [τ]
          rw [← Category.assoc (coneToJoin m).hom, ← join_map_comp_coneToJoin_hom, Category.assoc,
            Iso.hom_inv_id_assoc]
          rfl
        have hq_eq : q = (nerveMap (uliftOrderHom.{u}
            (extendLast (SimplexCategory.δ k))).monotone.functor ≫
            nerveMap (QPoset.coneHom.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sc := by
          dsimp only [q]
          rw [← hsf_eq]
          exact (ConcreteCategory.congr_hom
            (NatTrans.congr_app (extendLast_δ_comp_coneHom hk_lt) (op ⦋d⦌)) sc).symm
        rw [hq_eq, ← hsf_eq]
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hhCone (op ⦋d⦌))
          ((nerveMap (uliftOrderHom.{u} (extendLast (SimplexCategory.δ k))).monotone.functor).app
            (op ⦋d⦌) sc)
        have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hτk (op ⦋d⦌)) sc
        exact h2.symm.trans h1.symm
      · let sq0 : (nerve (Q'Poset.{u} (m + 1))) _⦋d⦌ :=
          (show Monotone (fun a : Fin (d + 1) ↦
              (ULift.up ⟨(q.obj a).down, fun heq ↦ htop ⟨a, ULift.ext heq⟩⟩ :
                Q'Poset.{u} (m + 1)))
            from fun _ _ hab ↦ q.monotone hab).functor
        have hsq_eq : (nerveMap (Q'Poset.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq0 = q :=
          ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
        rw [← hsq_eq]
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hhQ' (op ⦋d⦌)) sq0
        exact (h1.trans (hσ'_face k sf sq0 hsq_eq)).symm
  · apply CartesianMonoidalCategory.hom_ext
    · apply yonedaEquiv.injective
      rw [Category.assoc, yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    · apply yonedaEquiv.injective
      rw [Category.assoc, yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl

/-- Every family of terminal vertices for `PullbackSlice (lift (const a) (𝟙 B) ≫ T) c` yields a
terminal section of `pParam T : MParam T ⟶ A.op ⊗ C`. -/
theorem exists_terminalSection_mParam [Quasicategory C] (T : A ⊗ B ⟶ C)
    (hTerm : ∀ (a : A _⦋0⦌) (c : C _⦋0⦌),
      ∃ t : (PullbackSlice (lift (const a) (𝟙 B) ≫ T) c) _⦋0⦌,
        (PullbackSlice (lift (const a) (𝟙 B) ≫ T) c).IsTerminalVertex t) :
    ∃ s : A.op ⊗ C ⟶ MParam T, s ≫ pParam T = 𝟙 (A.op ⊗ C) ∧
      ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌), IsTerminalMParamVertex T (s.app (op ⦋0⦌) (a, c)) := by
  classical
  let v : (A.op ⊗ C) _⦋0⦌ → (MParam T) _⦋0⦌ := fun ⟨a, c⟩ ↦
    mParamOfPullbackSlice T a c (hTerm (A.opObjEquiv a) c).choose
  have hv_p : ∀ p, (pParam T).app (op ⦋0⦌) (v p) = p := fun ⟨_, _⟩ ↦ rfl
  have hv_term : ∀ p, IsTerminalMParamVertex T (v p) := fun ⟨a, c⟩ ↦ by
    change (PullbackSlice (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T) c).IsTerminalVertex
      (mParamVertexToPullbackSlice T
        (mParamOfPullbackSlice T a c (hTerm (A.opObjEquiv a) c).choose))
    rw [mParamVertexToPullbackSlice_ofPullbackSlice]
    exact (hTerm (A.opObjEquiv a) c).choose_spec
  obtain ⟨s, hs_p, hs_v⟩ := skeletal_terminal_section (pParam T) (IsTerminalMParamVertex T)
    (fun m σ₀ τ hp ht ↦ mParam_terminal_fill T m σ₀ τ hp ht) v hv_p hv_term
  exact ⟨s, hs_p, fun a c ↦ (hs_v (a, c)).symm ▸ hv_term (a, c)⟩

end MParamFilling

end SSet
