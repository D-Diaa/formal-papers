module

public import PaperLib.AlgebraicTopology.CubeCategory.Cobar

/-!
# Kan Closure and Strictified Cobar Morphisms

This module proves that the site-indexed cobar endofunctor `CategoryTheory.CubeSet.cobar`
preserves Kan and homotopy `0`-type levels, and constructs the canonical strictified natural
transformation `cobarStrictifyMap : F ⟶ (cobar ι).obj G` associated to any homotopy-coherent
family of cubical morphisms into a levelwise Kan homotopy `0`-type diagram `G`.

## Main declarations

* `CategoryTheory.CubeSet.instIsKanCobar`, `CategoryTheory.CubeSet.instIsHSetCobar`:
  closure of levelwise Kan and homotopy `0`-type diagrams under `cobar ι`.
* `CategoryTheory.CubeSet.cobarStrictifyMap`, `CategoryTheory.CubeSet.cobarStrictifyMap_siteEval`:
  strictification of homotopy-coherent levelwise morphisms into `(cobar ι).obj G` and its strict
  site-evaluation recovery law.
-/

public section

universe u v

namespace CategoryTheory

open Opposite

namespace CubeSet

private lemma congr_app_apply {X Y : CubeSet.{u}} {α β : X ⟶ Y} (h : α = β) (m : Cubeᵒᵖ)
    (x : X.obj m) : α.app m x = β.app m x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h m) x

private lemma map_id_op {X : CubeSet.{u}} (c : Cube) (x : X.obj (op c)) :
    X.map (op (𝟙 c)) x = x :=
  ConcreteCategory.congr_hom (X.map_id (op c)) x

private lemma map_comp_op {X : CubeSet.{u}} {a b c : Cube} (f : a ⟶ b) (g : b ⟶ c)
    (x : X.obj (op c)) :
    X.map (op f) (X.map (op g) x) = X.map (op (f ≫ g)) x := by
  rw [← Functor.map_comp_apply]
  rfl

private lemma map_eqToHom_cancel {Y : CubeSet.{u}} {a b : Nat} (h : a = b)
    (y : Y.obj (op (Cube.mk a))) :
    Y.map (op (eqToHom (congrArg Cube.mk h)))
      (Y.map (op (eqToHom (congrArg Cube.mk h.symm))) y) = y := by
  subst h; simp only [eqToHom_refl]; rw [map_id_op, map_id_op]

/-! ### 1. Chain, Cut, and Cube Face Compatibility Helpers -/

private lemma fin_val_le {r : Nat} (i : Fin (r + 1)) : i.val ≤ r := by omega

private lemma cut_zero {S : Type u} [SmallCategory S] {n : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S n ξ₀ ξₙ) (hd : 0 ≤ n) :
    ch.cut 0 hd = ⟨ξ₀, .nil ξ₀, ch.comp⟩ := by rcases ch <;> rfl

private lemma cut_comp_eq {S : Type u} [SmallCategory S] {n : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S n ξ₀ ξₙ) (d : Nat) (hd : d ≤ n) :
    (ch.cut d hd).init.comp ≫ (ch.cut d hd).tailHom = ch.comp := by
  induction d generalizing n ξ₀ with
  | zero => rw [cut_zero]; exact Category.id_comp ch.comp
  | succ d ih =>
    rcases n with _ | n'; · omega
    rcases ch with _ | ⟨f, tl⟩
    change (f ≫ (tl.cut d _).init.comp) ≫ (tl.cut d _).tailHom = f ≫ tl.comp
    rw [Category.assoc, ih tl (Nat.le_of_succ_le_succ hd)]

private lemma cut_cut_eq {S : Type u} [SmallCategory S] {n : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S n ξ₀ ξₙ) {d₁ d₂ : Nat} (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ n) :
    ch.cut d₁ (le_trans hd₁ hd₂) =
      ⟨((ch.cut d₂ hd₂).init.cut d₁ hd₁).mid, ((ch.cut d₂ hd₂).init.cut d₁ hd₁).init,
       ((ch.cut d₂ hd₂).init.cut d₁ hd₁).tailHom ≫ (ch.cut d₂ hd₂).tailHom⟩ := by
  induction d₁ generalizing n d₂ ξ₀ with
  | zero =>
    rw [cut_zero, cut_zero]; exact congrArg (CobarCut.mk ξ₀ (.nil ξ₀)) (cut_comp_eq ch d₂ hd₂).symm
  | succ d₁ ih =>
    rcases d₂ with _ | d₂'; · omega
    rcases n with _ | n'; · omega
    rcases ch with _ | ⟨f, tl⟩
    exact congrArg (fun c : CobarCut S d₁ _ ξₙ => (⟨c.mid, .cons f c.init, c.tailHom⟩ :
      CobarCut S (d₁ + 1) _ ξₙ)) (ih tl (Nat.le_of_succ_le_succ hd₁) (Nat.le_of_succ_le_succ hd₂))

private lemma contractAt_cons_succ {S : Type u} [SmallCategory S] {r : Nat} {ξ₀ ξ₁ ξₙ : S}
    (f₁ : ξ₀ ⟶ ξ₁) (tl : CobarChain S (r + 2) ξ₁ ξₙ) (k : Fin (r + 1)) :
    (CobarChain.cons f₁ tl).contractAt k.succ = .cons f₁ (tl.contractAt k) := by
  rcases tl with _ | ⟨f₂, tl'⟩; rfl

private lemma contractAt_comp {S : Type u} [SmallCategory S] {r : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S (r + 2) ξ₀ ξₙ) (i : Fin (r + 1)) :
    (ch.contractAt i).comp = ch.comp := by
  induction r generalizing ξ₀ with
  | zero =>
    rcases i with ⟨_ | k, hi⟩
    · rcases ch with _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩; exact Category.assoc f₁ f₂ tl.comp
    · omega
  | succ r' ih =>
    rcases i with ⟨_ | k, hi⟩
    · rcases ch with _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩; exact Category.assoc f₁ f₂ tl.comp
    · rcases ch with _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩
      exact congrArg (f₁ ≫ ·) (ih (.cons f₂ tl) ⟨k, Nat.lt_of_succ_lt_succ hi⟩)

private lemma contractAt_contractAt {S : Type u} [SmallCategory S] {q : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S (q + 3) ξ₀ ξₙ) {i j : Fin (q + 1)} (hij : i ≤ j) :
    (ch.contractAt j.succ).contractAt i = (ch.contractAt i.castSucc).contractAt j := by
  induction q generalizing ξ₀ with
  | zero =>
    rcases i with ⟨_ | _, hi⟩; swap; · omega
    rcases j with ⟨_ | _, hj⟩; swap; · omega
    rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
    change CobarChain.cons (f₁ ≫ f₂ ≫ f₃) tl = CobarChain.cons ((f₁ ≫ f₂) ≫ f₃) tl
    rw [Category.assoc]
  | succ q' ih =>
    rcases i with ⟨_ | i', hi⟩
    · rcases j with ⟨_ | j', hj⟩
      · rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
        change CobarChain.cons (f₁ ≫ f₂ ≫ f₃) tl = CobarChain.cons ((f₁ ≫ f₂) ≫ f₃) tl
        rw [Category.assoc]
      · rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
        rfl
    · rcases j with ⟨_ | j', hj⟩
      · exfalso; exact Nat.not_lt_zero i' (Fin.le_def.mp hij)
      · rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
        let i₀ : Fin (q' + 1) := ⟨i', Nat.lt_of_succ_lt_succ hi⟩
        let j₀ : Fin (q' + 1) := ⟨j', Nat.lt_of_succ_lt_succ hj⟩
        have hij' : i₀ ≤ j₀ := Nat.le_of_succ_le_succ (Fin.le_def.mp hij)
        have hj_succ : (⟨j' + 1, hj⟩ : Fin (q' + 2)).succ = j₀.succ.succ := Fin.ext rfl
        have hi_eq : (⟨i' + 1, hi⟩ : Fin (q' + 2)) = i₀.succ := Fin.ext rfl
        have hic_eq : (⟨i' + 1, hi⟩ : Fin (q' + 2)).castSucc = i₀.castSucc.succ := Fin.ext rfl
        have hj_eq : (⟨j' + 1, hj⟩ : Fin (q' + 2)) = j₀.succ := Fin.ext rfl
        rw [hj_succ, hic_eq, hi_eq, hj_eq, contractAt_cons_succ f₁, contractAt_cons_succ f₁,
          contractAt_cons_succ f₁, contractAt_cons_succ f₁]
        exact congrArg (CobarChain.cons f₁) (ih (.cons f₂ (.cons f₃ tl)) hij')

private lemma composeAt_succ_eq {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {r : Nat} {ξ₀ ξₙ : S} (f₀ : L ⟶ ι.obj ξ₀)
    (ch : CobarChain S (r + 2) ξ₀ ξₙ) (k : Fin (r + 1)) :
    (CobarIndex.mk ξ₀ f₀ ch).composeAt k.succ = ⟨ξ₀, f₀, ch.contractAt k⟩ := by
  rcases k with ⟨kv, hkv⟩; rcases ch with _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩; rfl

private lemma contractAt_zero {S : Type u} [SmallCategory S] {r : Nat} {ξ₀ ξ₁ ξ₂ ξₙ : S}
    (f₁ : ξ₀ ⟶ ξ₁) (f₂ : ξ₁ ⟶ ξ₂) (tl : CobarChain S r ξ₂ ξₙ) (hk : 0 < r + 1) :
    (CobarChain.cons f₁ (.cons f₂ tl)).contractAt ⟨0, hk⟩ = .cons (f₁ ≫ f₂) tl := by
  cases r <;> rfl

private lemma composeAt_zero {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {r : Nat} {ξ₀ ξ₁ ξₙ : S} (f₀ : L ⟶ ι.obj ξ₀) (f₁ : ξ₀ ⟶ ξ₁)
    (tl : CobarChain S r ξ₁ ξₙ) (hk : 0 < r + 1) :
    (CobarIndex.mk ξ₀ f₀ (.cons f₁ tl)).composeAt ⟨0, hk⟩ = ⟨ξ₁, f₀ ≫ ι.map f₁, tl⟩ := rfl

private lemma composeAt_composeAt {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {q : Nat} {ξₙ : S}
    (idx : CobarIndex ι L (q + 2) ξₙ) {k₁ k₂ : Fin (q + 1)} (hk : k₁ ≤ k₂) :
    (idx.composeAt k₂.succ).composeAt k₁ = (idx.composeAt k₁.castSucc).composeAt k₂ := by
  rcases k₁ with ⟨_ | i, hk₁⟩
  · rcases k₂ with ⟨_ | j, hk₂⟩
    · rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩⟩
      have hc : (⟨0, hk₁⟩ : Fin (q + 1)).castSucc = ⟨0, by omega⟩ := rfl
      rw [composeAt_succ_eq f₀ (.cons f₁ (.cons f₂ tl)) ⟨0, hk₂⟩, hc, contractAt_zero,
        composeAt_zero, composeAt_zero, composeAt_zero, ι.map_comp, Category.assoc]
    · rcases q with _ | q'; · omega
      rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩⟩; rfl
  · rcases k₂ with ⟨_ | j, hk₂⟩
    · exfalso; exact Nat.not_lt_zero i (Fin.le_def.mp hk)
    · rcases q with _ | q'; · omega
      rcases idx with ⟨ξ₀, f₀, ch⟩
      let i' : Fin (q' + 1) := ⟨i, Nat.lt_of_succ_lt_succ hk₁⟩
      let j' : Fin (q' + 1) := ⟨j, Nat.lt_of_succ_lt_succ hk₂⟩
      have hij : i' ≤ j' := Nat.le_of_succ_le_succ (Fin.le_def.mp hk)
      have hj_succ : (⟨j + 1, hk₂⟩ : Fin (q' + 2)).succ = j'.succ.succ := Fin.ext rfl
      have hi_eq : (⟨i + 1, hk₁⟩ : Fin (q' + 2)) = i'.succ := Fin.ext rfl
      have hic_eq : (⟨i + 1, hk₁⟩ : Fin (q' + 2)).castSucc = i'.castSucc.succ := Fin.ext rfl
      have hj_eq : (⟨j + 1, hk₂⟩ : Fin (q' + 2)) = j'.succ := Fin.ext rfl
      rw [hj_succ, hic_eq, hi_eq, hj_eq, composeAt_succ_eq, composeAt_succ_eq,
        composeAt_succ_eq, composeAt_succ_eq]
      exact congrArg (CobarIndex.mk ξ₀ f₀) (contractAt_contractAt ch hij)

private lemma contractAt_cut_le {S : Type u} [SmallCategory S] {r : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S (r + 2) ξ₀ ξₙ) (j : Fin (r + 1)) {d : Nat} (hd : d ≤ j.val) :
    (ch.contractAt j).cut d (by omega) = ch.cut d (by omega) := by
  induction d generalizing r ξ₀ with
  | zero =>
    rw [cut_zero, cut_zero]
    exact congrArg (CobarCut.mk ξ₀ (.nil ξ₀)) (contractAt_comp ch j)
  | succ d ih =>
    rcases j with ⟨_ | j', hj⟩
    · simp at hd
    · rcases r with _ | r'
      · omega
      · rcases ch with _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩
        exact congrArg
          (fun c : CobarCut S d _ ξₙ => (⟨c.mid, .cons f₁ c.init, c.tailHom⟩ :
            CobarCut S (d + 1) _ ξₙ))
          (ih (.cons f₂ tl) ⟨j', Nat.lt_of_succ_lt_succ hj⟩ (Nat.le_of_succ_le_succ hd))

private lemma contractAt_cut_gt {S : Type u} [SmallCategory S] {q : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S (q + 3) ξ₀ ξₙ) (i j : Nat) (hij : i ≤ j) (hj : j < q + 1) :
    (ch.contractAt ⟨i, by omega⟩).cut (j + 1) (by omega) =
      let c := ch.cut (j + 2) (by omega)
      ⟨c.mid, c.init.contractAt ⟨i, by omega⟩, c.tailHom⟩ := by
  induction i generalizing q j ξ₀ with
  | zero =>
    rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
    rcases j with _ | j'
    · rfl
    · rcases q with _ | q'
      · omega
      · rfl
  | succ i' ih =>
    rcases j with _ | j'
    · omega
    · rcases q with _ | q'
      · omega
      · rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
        let sub : CobarChain S (q' + 3) _ ξₙ := .cons f₂ (.cons f₃ tl)
        let c' := sub.cut (j' + 2) (by omega)
        have hcons : (CobarChain.cons f₁ c'.init).contractAt ⟨i' + 1, by omega⟩ =
            .cons f₁ (c'.init.contractAt ⟨i', by omega⟩) :=
          contractAt_cons_succ f₁ c'.init ⟨i', by omega⟩
        change (let c := (sub.contractAt ⟨i', by omega⟩).cut (j' + 1) (by omega)
          (⟨c.mid, .cons f₁ c.init, c.tailHom⟩ : CobarCut S (j' + 2) _ ξₙ)) =
          ⟨c'.mid, (CobarChain.cons f₁ c'.init).contractAt ⟨i' + 1, by omega⟩, c'.tailHom⟩
        rw [hcons, ih (q := q') sub j' (by omega) (by omega)]

private structure CutIndex {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) (L : C) (d : Nat) (ξₙ : S) : Type u where
  mid : S
  idx : CobarIndex ι L d mid
  tailHom : mid ⟶ ξₙ

private def cutIndexOf {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {n : Nat} {ξₙ : S}
    (idx : CobarIndex ι L n ξₙ) (d : Nat) (hd : d ≤ n) : CutIndex ι L d ξₙ :=
  let c := idx.chain.cut d hd
  ⟨c.mid, ⟨idx.start, idx.hom₀, c.init⟩, c.tailHom⟩

private lemma cutIndexOf_cutIndexOf {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {n : Nat} {ξₙ : S}
    (idx : CobarIndex ι L n ξₙ) {d₁ d₂ : Nat} (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ n) :
    cutIndexOf idx d₁ (le_trans hd₁ hd₂) =
      let c₂ := cutIndexOf idx d₂ hd₂
      let c₁ := cutIndexOf c₂.idx d₁ hd₁
      ⟨c₁.mid, c₁.idx, c₁.tailHom ≫ c₂.tailHom⟩ := by
  dsimp only [cutIndexOf]
  rw [cut_cut_eq idx.chain hd₁ hd₂]

private lemma cutIndexOf_composeAt_gt {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {q : Nat} {ξₙ : S}
    (idx : CobarIndex ι L (q + 2) ξₙ) {k₁ k₂ : Fin (q + 1)} (hk : k₁ ≤ k₂) :
    cutIndexOf (idx.composeAt k₂.succ) k₁.val (by omega) =
      cutIndexOf idx k₁.val (by omega) := by
  rcases idx with ⟨ξ₀, f₀, ch⟩
  rw [composeAt_succ_eq f₀ ch k₂]
  dsimp only [cutIndexOf]
  rw [contractAt_cut_le ch k₂ (Fin.le_def.mp hk)]

private lemma cutIndexOf_composeAt_lt {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {q : Nat} {ξₙ : S}
    (idx : CobarIndex ι L (q + 2) ξₙ) {k₁ k₂ : Fin (q + 1)} (hk : k₁ ≤ k₂) :
    cutIndexOf (idx.composeAt k₁.castSucc) k₂.val (by omega) =
      let ci := cutIndexOf idx (k₂.val + 1) (by omega)
      ⟨ci.mid, ci.idx.composeAt ⟨k₁.val, by omega⟩, ci.tailHom⟩ := by
  rcases k₁ with ⟨_ | i, hk₁⟩
  · rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, tl⟩⟩; rfl
  · rcases k₂ with ⟨_ | j, hk₂⟩
    · exfalso; exact Nat.not_lt_zero i (Fin.le_def.mp hk)
    · rcases q with _ | q'; · omega
      rcases idx with ⟨ξ₀, f₀, ch⟩
      have hij : i ≤ j := Nat.le_of_succ_le_succ (Fin.le_def.mp hk)
      have hc : (⟨i + 1, hk₁⟩ : Fin (q' + 2)).castSucc =
          (⟨i, by omega⟩ : Fin (q' + 2)).succ := Fin.ext rfl
      rw [hc, composeAt_succ_eq f₀ ch ⟨i, by omega⟩]; dsimp only [cutIndexOf, Fin.val_mk]
      have hrhs : (⟨i + 1, by omega⟩ : Fin (j + 2)) =
          (⟨i, by omega⟩ : Fin (j + 1)).succ := Fin.ext rfl
      rw [hrhs, composeAt_succ_eq f₀ (ch.cut (j + 2) (by omega)).init ⟨i, by omega⟩,
        contractAt_cut_gt ch i j hij (Nat.lt_of_succ_lt_succ hk₂)]

private lemma precomp_mk {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L M : C} {n : Nat} {ξ₀ ξₙ : S} (g : L ⟶ M) (f₀ : M ⟶ ι.obj ξ₀)
    (ch : CobarChain S n ξ₀ ξₙ) :
    (⟨ξ₀, f₀, ch⟩ : CobarIndex ι M n ξₙ).precomp g = ⟨ξ₀, g ≫ f₀, ch⟩ := rfl

private lemma precomp_composeAt {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L M : C} {r : Nat} {ξₙ : S} (g : L ⟶ M)
    (idx : CobarIndex ι M (r + 1) ξₙ) (i : Fin (r + 1)) :
    (idx.precomp g).composeAt i = (idx.composeAt i).precomp g := by
  rcases i with ⟨_ | k, hi⟩
  · rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, tl⟩⟩
    exact congrArg (fun h => CobarIndex.mk _ h tl) (Category.assoc g f₀ (ι.map f₁))
  · rcases r with _ | r'; · omega
    rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩⟩; rfl

private lemma cobarDropLast_toFun {a b : Nat} (h : a ≤ b) :
    (cobarDropLast h).toFun = fun j => Sum.inl ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩ := rfl

private lemma cobarDropLast_rfl (a : Nat) : cobarDropLast (le_refl a) = 𝟙 (Cube.mk a) := by
  ext j; rfl

private lemma cobarDropLast_comp {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    cobarDropLast h₂ ≫ cobarDropLast h₁ = cobarDropLast (le_trans h₁ h₂) := by ext j; rfl

private lemma sumHom_cobarDropLast_comm {m₁ m₂ d r : Nat} (φ : Cube.mk m₁ ⟶ Cube.mk m₂)
    (hd : d ≤ r) :
    Cube.sumHom φ (𝟙 (Cube.mk r)) ≫ cobarDropLast (Nat.add_le_add_left hd m₂) =
      cobarDropLast (Nat.add_le_add_left hd m₁) ≫ Cube.sumHom φ (𝟙 (Cube.mk d)) := by
  ext j; have hjlt : j.val < m₂ + d := j.isLt
  by_cases hj : j.val < m₂
  · rcases hja : (⟨j.val, hj⟩ : Fin m₂) with ⟨av, hav⟩
    have hav_eq : j.val = av := congrArg Fin.val hja
    have hj₁ : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_left hd m₂)⟩ : Fin (m₂ + r)) =
        Fin.castAdd r ⟨av, hav⟩ := Fin.ext hav_eq
    have hj₂ : j = Fin.castAdd d ⟨av, hav⟩ := Fin.ext hav_eq
    simp only [Cube.comp_toFun, cobarDropLast_toFun, Sum.elim_inl]
    rw [hj₁, hj₂, Cube.sumHom_toFun_mk_castAdd, Cube.sumHom_toFun_mk_castAdd]
    cases φ.toFun ⟨av, hav⟩ <;> rfl
  · have hsub : j.val - m₂ < d := by omega
    rcases hjb : (⟨j.val - m₂, hsub⟩ : Fin d) with ⟨bv, hbv⟩
    have hbv_eq : j.val = m₂ + bv := by have h := congrArg Fin.val hjb; dsimp at h; omega
    have hj₁ : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_left hd m₂)⟩ : Fin (m₂ + r)) =
        Fin.natAdd m₂ ⟨bv, lt_of_lt_of_le hbv hd⟩ := Fin.ext (by simpa using hbv_eq)
    have hj₂ : j = Fin.natAdd m₂ ⟨bv, hbv⟩ := Fin.ext (by simpa using hbv_eq)
    simp only [Cube.comp_toFun, cobarDropLast_toFun, Sum.elim_inl]
    rw [hj₁, hj₂, Cube.sumHom_toFun_mk_natAdd, Cube.sumHom_toFun_mk_natAdd]
    simp [Cube.id_toFun]

private lemma face_cobarDropLast_of_ge {m q d : Nat} (k : Fin (q + 1)) (ε : Bool)
    (hd : d ≤ k.val) (hdq : d ≤ q) :
    Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face q k ε) ≫
        cobarDropLast (Nat.add_le_add_left (by omega : d ≤ q + 1) m) =
      cobarDropLast (Nat.add_le_add_left hdq m) := by
  rw [Cube.sumHom_id_face]; ext j; have hjlt : j.val < m + d := j.isLt
  simp only [Cube.comp_toFun, cobarDropLast_toFun, Sum.elim_inl]
  have hj : (⟨j.val, by omega⟩ : Fin ((m + q) + 1)) =
      (Fin.natAdd m k).succAbove ⟨j.val, Nat.lt_of_lt_of_le hjlt (Nat.add_le_add_left hdq m)⟩ := by
    ext; simp only [Cube.val_succAbove, Fin.val_natAdd]; split_ifs <;> omega
  rw [hj, Cube.face_toFun_succAbove]

private lemma face_cobarDropLast_of_lt {m q d : Nat} (k : Fin (q + 1)) (ε : Bool)
    (hk : k.val < d + 1) (hd : d + 1 ≤ q + 1) :
    Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face q k ε) ≫
        cobarDropLast (Nat.add_le_add_left hd m) =
      cobarDropLast (Nat.add_le_add_left (Nat.le_of_succ_le_succ hd) m) ≫
        Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face d ⟨k.val, hk⟩ ε) := by
  rw [Cube.sumHom_id_face, Cube.sumHom_id_face]; ext j; have hjdom : j.val < m + (d + 1) := j.isLt
  have hmq : m + d ≤ m.add q := by simp only [Nat.add_eq]; omega
  have hmd : m + d ≤ m.add d := by simp only [Nat.add_eq]; omega
  by_cases hjeq : j.val = m + k.val
  · have hj₁ : (⟨j.val, by omega⟩ : Fin ((m + q) + 1)) = Fin.natAdd m k := Fin.ext hjeq
    have hj₂ : j = Fin.natAdd m ⟨k.val, hk⟩ := Fin.ext hjeq
    simp only [Cube.comp_toFun, cobarDropLast_toFun, Sum.elim_inl]
    rw [hj₁, hj₂, Cube.face_toFun_self, Cube.face_toFun_self, Sum.elim_inr]
  · by_cases hjlt : j.val < m + k.val
    · have hj₁ : (⟨j.val, by omega⟩ : Fin ((m + q) + 1)) = (Fin.natAdd m k).succAbove
          ⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < m + d) hmq⟩ := by
        ext; simp only [Cube.val_succAbove, Fin.val_natAdd]; split_ifs <;> omega
      have hj₂ : j = (Fin.natAdd m ⟨k.val, hk⟩).succAbove
          ⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < m + d) hmd⟩ := by
        ext; simp only [Cube.val_succAbove, Fin.val_natAdd]; split_ifs <;> omega
      simp only [Cube.comp_toFun, cobarDropLast_toFun, Sum.elim_inl]
      conv_lhs => rw [hj₁, Cube.face_toFun_succAbove]
      conv_rhs => rw [hj₂, Cube.face_toFun_succAbove, Sum.elim_inl]
    · have hj₁ : (⟨j.val, by omega⟩ : Fin ((m + q) + 1)) = (Fin.natAdd m k).succAbove
          ⟨j.val - 1, Nat.lt_of_lt_of_le (by omega : j.val - 1 < m + d) hmq⟩ := by
        ext; simp only [Cube.val_succAbove, Fin.val_natAdd]; split_ifs <;> omega
      have hj₂ : j = (Fin.natAdd m ⟨k.val, hk⟩).succAbove
          ⟨j.val - 1, Nat.lt_of_lt_of_le (by omega : j.val - 1 < m + d) hmd⟩ := by
        ext; simp only [Cube.val_succAbove, Fin.val_natAdd]; split_ifs <;> omega
      simp only [Cube.comp_toFun, cobarDropLast_toFun, Sum.elim_inl]
      conv_lhs => rw [hj₁, Cube.face_toFun_succAbove]
      conv_rhs => rw [hj₂, Cube.face_toFun_succAbove, Sum.elim_inl]

private def evalCutIndex {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {L : C} {m r d : Nat} (hd : d ≤ r) {ξₙ : S}
    (val_d : ∀ {ξ : S}, CobarIndex ι L d ξ → (G.obj (ι.obj ξ)).obj (op (Cube.mk (m + d))))
    (ci : CutIndex ι L d ξₙ) :
    (G.obj (ι.obj ξₙ)).obj (op (Cube.mk (m + r))) :=
  (G.obj (ι.obj ξₙ)).map (op (cobarDropLast (Nat.add_le_add_left hd m)))
    ((G.map (ι.map ci.tailHom)).app (op (Cube.mk (m + d))) (val_d ci.idx))

private def cobarFaceAt {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {L : C} {m r : Nat}
    (val_le : ∀ {k : Nat}, k ≤ r → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
      (G.obj (ι.obj ξₖ)).obj (op (Cube.mk (m + k))))
    {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) (i : Fin (r + 1)) (ε : Bool) :
    (G.obj (ι.obj ξₙ)).obj (op (Cube.mk (m + r))) :=
  if ε then
    val_le (le_refl r) (idx.composeAt i)
  else
    evalCutIndex (fin_val_le i) (val_le (fin_val_le i))
      (cutIndexOf idx i.val (Nat.le_of_lt i.isLt))

private lemma cobarFaceAt_true {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {L : C} {m r : Nat}
    (val_le : ∀ {k : Nat}, k ≤ r → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
      (G.obj (ι.obj ξₖ)).obj (op (Cube.mk (m + k))))
    {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) (i : Fin (r + 1)) :
    cobarFaceAt val_le idx i true = val_le (le_refl r) (idx.composeAt i) := rfl

private lemma cobarFaceAt_false {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {L : C} {m r : Nat}
    (val_le : ∀ {k : Nat}, k ≤ r → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
      (G.obj (ι.obj ξₖ)).obj (op (Cube.mk (m + k))))
    {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) (i : Fin (r + 1)) :
    cobarFaceAt val_le idx i false =
      evalCutIndex (fin_val_le i) (val_le (fin_val_le i))
        (cutIndexOf idx i.val (Nat.le_of_lt i.isLt)) := rfl

private def cobarBdryObj {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {L : C} {m r : Nat}
    (val_le : ∀ {k : Nat}, k ≤ r → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
      (G.obj (ι.obj ξₖ)).obj (op (Cube.mk (m + k))))
    (hfalse : ∀ {s : Nat} (hs : s + 1 ≤ r) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ)
      (i : Fin (s + 1)),
      (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face s i false)))
        (val_le hs idx) = cobarFaceAt (fun hk => val_le (le_trans hk (by omega))) idx i false)
    (htrue : ∀ {s : Nat} (hs : s + 1 ≤ r) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ)
      (i : Fin (s + 1)),
      (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face s i true)))
        (val_le hs idx) = cobarFaceAt (fun hk => val_le (le_trans hk (by omega))) idx i true)
    {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) :
    IterBoundaryObj m r (G.obj (ι.obj ξₙ)) where
  face i ε := cobarFaceAt val_le idx i ε
  compat {q} hr k₁ k₂ hk ε₁ ε₂ := by
    subst hr
    simp only [faceCast_rfl]
    have hi₂ : (⟨k₂.val + 1, by omega⟩ : Fin (q + 2)) = k₂.succ := Fin.ext rfl
    have hi₁ : (⟨k₁.val, by omega⟩ : Fin (q + 2)) = k₁.castSucc := Fin.ext rfl
    rw [hi₂, hi₁]
    cases ε₂ with
    | true =>
      cases ε₁ with
      | true =>
        rw [cobarFaceAt_true, cobarFaceAt_true,
          htrue (le_refl (q + 1)) (idx.composeAt k₂.succ) k₁,
          htrue (le_refl (q + 1)) (idx.composeAt k₁.castSucc) k₂,
          cobarFaceAt_true, cobarFaceAt_true, composeAt_composeAt idx hk]
      | false =>
        rw [cobarFaceAt_true, cobarFaceAt_false,
          hfalse (le_refl (q + 1)) (idx.composeAt k₂.succ) k₁,
          cobarFaceAt_false, cutIndexOf_composeAt_gt idx hk]
        dsimp only [evalCutIndex, Fin.val_castSucc]
        rw [map_comp_op,
          face_cobarDropLast_of_ge k₂ true (Fin.le_def.mp hk) (fin_val_le k₁)]
    | false =>
      cases ε₁ with
      | true =>
        rw [cobarFaceAt_false, cobarFaceAt_true,
          hfalse (le_refl (q + 1)) (idx.composeAt k₁.castSucc) k₂,
          cobarFaceAt_false, cutIndexOf_composeAt_lt idx hk]
        let ci := cutIndexOf idx (k₂.val + 1) (by omega)
        dsimp only [evalCutIndex, Fin.val_succ]
        rw [map_comp_op, face_cobarDropLast_of_lt k₁ true (by omega : k₁.val < k₂.val + 1)
          (by omega : k₂.val + 1 ≤ q + 1), ← map_comp_op]
        refine congrArg ((G.obj (ι.obj ξₙ)).map _) ?_
        have hnat := ConcreteCategory.congr_hom
          ((G.map (ι.map ci.tailHom)).naturality
            (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face k₂.val ⟨k₁.val, by omega⟩ true))))
          (val_le (by omega) ci.idx)
        refine hnat.symm.trans (congrArg ((G.map (ι.map ci.tailHom)).app _) ?_)
        exact (htrue (by omega) ci.idx ⟨k₁.val, by omega⟩).trans (cobarFaceAt_true _ _ _)
      | false =>
        rw [cobarFaceAt_false, cobarFaceAt_false]
        dsimp only [evalCutIndex, Fin.val_succ, Fin.val_castSucc]
        let ci := cutIndexOf idx (k₂.val + 1) (by omega)
        conv_lhs =>
          rw [map_comp_op, face_cobarDropLast_of_lt k₁ false (by omega : k₁.val < k₂.val + 1)
            (by omega : k₂.val + 1 ≤ q + 1), ← map_comp_op]
        conv_rhs =>
          rw [map_comp_op, face_cobarDropLast_of_ge k₂ false (Fin.le_def.mp hk)
            (fin_val_le k₁)]
        have hnat₁ := ConcreteCategory.congr_hom
          ((G.map (ι.map ci.tailHom)).naturality
            (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face k₂.val ⟨k₁.val, by omega⟩ false))))
          (val_le (by omega) ci.idx)
        change (G.obj (ι.obj ξₙ)).map _
          (((G.map (ι.map ci.tailHom)).app _ ≫ (G.obj (ι.obj ξₙ)).map _) _) = _
        rw [← hnat₁]
        change (G.obj (ι.obj ξₙ)).map _ ((G.map (ι.map ci.tailHom)).app _
          ((G.obj (ι.obj ci.mid)).map _ (val_le _ ci.idx))) = _
        rw [hfalse (by omega : k₂.val + 1 ≤ q + 1) ci.idx ⟨k₁.val, by omega⟩, cobarFaceAt_false]
        dsimp only [evalCutIndex]
        let c₁ := cutIndexOf ci.idx k₁.val (by omega)
        have hnat₂ := ConcreteCategory.congr_hom
          ((G.map (ι.map ci.tailHom)).naturality
            (op (cobarDropLast (Nat.add_le_add_left (by omega : k₁.val ≤ k₂.val) m))))
          ((G.map (ι.map c₁.tailHom)).app (op (Cube.mk (m + k₁.val)))
            (val_le (by omega) c₁.idx))
        change (G.obj (ι.obj ξₙ)).map _
          (((G.obj (ι.obj ci.mid)).map _ ≫ (G.map (ι.map ci.tailHom)).app _) _) = _
        rw [hnat₂]
        change (G.obj (ι.obj ξₙ)).map _ ((G.obj (ι.obj ξₙ)).map _
          ((G.map (ι.map c₁.tailHom) ≫ G.map (ι.map ci.tailHom)).app _ _)) = _
        rw [map_comp_op, cobarDropLast_comp, ← G.map_comp, ← ι.map_comp]
        have hcut : cutIndexOf idx k₁.val (by omega) =
            ⟨c₁.mid, c₁.idx, c₁.tailHom ≫ ci.tailHom⟩ :=
          cutIndexOf_cutIndexOf idx (by omega : k₁.val ≤ k₂.val + 1) (by omega)
        change evalCutIndex (fin_val_le k₁)
          (val_le (by omega)) ⟨c₁.mid, c₁.idx, c₁.tailHom ≫ ci.tailHom⟩ =
          evalCutIndex (fin_val_le k₁)
            (val_le (by omega)) (cutIndexOf idx k₁.val (by omega))
        rw [hcut]

/-! ### 2. Preservation of Kan and Homotopy `0`-Type Levels -/

private lemma sumHom_id_face_eqToHom {a b N : Nat} (hN : a + b = N) (i : Fin (b + 1))
    (j : Fin (N + 1)) (hj : j.val = a + i.val) (ε : Bool) :
    Cube.sumHom (𝟙 (Cube.mk a)) (Cube.face b i ε) ≫
        eqToHom (congrArg Cube.mk (by omega : a + (b + 1) = N + 1)) =
      eqToHom (congrArg Cube.mk hN) ≫ Cube.face N j ε := by
  subst hN
  have hj' : j = Fin.natAdd a i := Fin.ext (by simp [hj])
  rw [hj', Cube.sumHom_id_face]
  simp

private lemma sumHom_face_id_eqToHom {a b N : Nat} (hN : a + b = N) (i : Fin (a + 1))
    (j : Fin (N + 1)) (hj : j.val = i.val) (ε : Bool) :
    Cube.sumHom (Cube.face a i ε) (𝟙 (Cube.mk b)) ≫
        eqToHom (congrArg Cube.mk (by omega : (a + 1) + b = N + 1)) =
      eqToHom (congrArg Cube.mk hN) ≫ Cube.face N j ε := by
  subst hN
  have hj' : j = ⟨i.val, by omega⟩ := Fin.ext hj
  rw [hj', ← Cube.sumHom_face_id a b i ε]
  simp

private lemma map_eqToHom_face_left {Y : CubeSet.{u}} {a b q : Nat}
    (h1 : (a + 1) + b = q + 1) (h2 : a + b = q)
    (i : Fin (a + 1)) (k : Fin (q + 1)) (hk : k.val = i.val) (ε : Bool)
    (y : Y.obj (op (Cube.mk ((a + 1) + b)))) :
    Y.map (op (Cube.face q k ε))
        (Y.map (op (eqToHom (congrArg Cube.mk h1.symm))) y) =
      Y.map (op (eqToHom (congrArg Cube.mk h2.symm)))
        (Y.map (op (Cube.sumHom (Cube.face a i ε) (𝟙 (Cube.mk b)))) y) := by
  subst h2
  rw [map_comp_op, map_comp_op]
  refine congrArg (fun φ => Y.map (op φ) y) ?_
  have h := sumHom_face_id_eqToHom (rfl : a + b = a + b) i k hk ε
  simp only [eqToHom_refl, Category.id_comp] at h ⊢
  rw [← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma map_eqToHom_face_right {Y : CubeSet.{u}} {a b q : Nat}
    (h1 : a + (b + 1) = q + 1) (h2 : a + b = q)
    (j : Fin (b + 1)) (k : Fin (q + 1)) (hk : k.val = a + j.val) (ε : Bool)
    (y : Y.obj (op (Cube.mk (a + (b + 1))))) :
    Y.map (op (Cube.face q k ε))
        (Y.map (op (eqToHom (congrArg Cube.mk h1.symm))) y) =
      Y.map (op (eqToHom (congrArg Cube.mk h2.symm)))
        (Y.map (op (Cube.sumHom (𝟙 (Cube.mk a)) (Cube.face b j ε))) y) := by
  subst h2
  rw [map_comp_op, map_comp_op]
  refine congrArg (fun φ => Y.map (op φ) y) ?_
  have h := sumHom_id_face_eqToHom (rfl : a + b = a + b) j k hk ε
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h.symm

private lemma glue_openBox_cobar {d r : Nat} {i₀ : Fin (d + 1)} {ε₀ : Bool}
    (Y : CubeSet.{u}) [IsKan Y]
    (b : IterBoundaryObj (d + 1) r Y)
    (f : OpenBox d i₀ ε₀ ((iterPathSpace (r + 1)).obj Y))
    (hmatch : ∀ (i : Fin (d + 1)) (ε : Bool) (h : (i, ε) ≠ (i₀, ε₀)),
      (iterBoundaryMap r Y).app (op (Cube.mk d)) (f.face i ε h) =
        (IterBoundary r Y).map (op (Cube.face d i ε)) b) :
    ∃ e : Y.obj (op (Cube.mk ((d + 1) + (r + 1)))),
      (∀ (j : Fin (r + 1)) (η : Bool),
        Y.map (op (Cube.sumHom (𝟙 (Cube.mk (d + 1))) (Cube.face r j η))) e = b.face j η) ∧
      (∀ (i : Fin (d + 1)) (ε : Bool) (h : (i, ε) ≠ (i₀, ε₀)),
        Y.map (op (Cube.sumHom (Cube.face d i ε) (𝟙 (Cube.mk (r + 1))))) e = f.face i ε h) := by
  let N := d + r + 1
  have hNface : (d + 1) + r = N := by omega
  have hNbdry : d + (r + 1) = N := by omega
  let i₀' : Fin (N + 1) := ⟨i₀.val, by omega⟩
  let gface : ∀ (j : Fin (N + 1)) (ε : Bool), (j, ε) ≠ (i₀', ε₀) → Y.obj (op (Cube.mk N)) :=
    fun j ε hjne =>
      if hj : j.val < d + 1 then
        have hne : ((⟨j.val, hj⟩ : Fin (d + 1)), ε) ≠ (i₀, ε₀) := fun heq => hjne <| by
          rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
          exact Prod.ext (Fin.ext (congrArg (fun x : Fin (d + 1) => x.val) h1)) h2
        Y.map (op (eqToHom (congrArg Cube.mk hNbdry.symm))) (f.face ⟨j.val, hj⟩ ε hne)
      else
        Y.map (op (eqToHom (congrArg Cube.mk hNface.symm)))
          (b.face ⟨j.val - (d + 1), by omega⟩ ε)
  have gface_lt : ∀ (j : Fin (N + 1)) (hj : j.val < d + 1) (ε : Bool)
      (hjne : (j, ε) ≠ (i₀', ε₀)) (hne : ((⟨j.val, hj⟩ : Fin (d + 1)), ε) ≠ (i₀, ε₀)),
      gface j ε hjne =
        Y.map (op (eqToHom (congrArg Cube.mk hNbdry.symm))) (f.face ⟨j.val, hj⟩ ε hne) := by
    intro j hj ε _ _; dsimp only [gface]; split_ifs; rfl
  have gface_ge : ∀ (j : Fin (N + 1)) (hj : ¬ j.val < d + 1) (ε : Bool)
      (hjne : (j, ε) ≠ (i₀', ε₀)),
      gface j ε hjne =
        Y.map (op (eqToHom (congrArg Cube.mk hNface.symm)))
          (b.face ⟨j.val - (d + 1), by omega⟩ ε) := by
    intro j hj ε _; dsimp only [gface]; split_ifs; rfl
  have hcompat : ∀ {q : Nat} (hn : N = q + 1) (k₁ k₂ : Fin (q + 1)), k₁ ≤ k₂ →
      ∀ (ε₁ ε₂ : Bool)
      (h₁ : (⟨k₁.val, by omega⟩, ε₁) ≠ (i₀', ε₀))
      (h₂ : (⟨k₂.val + 1, by omega⟩, ε₂) ≠ (i₀', ε₀)),
      Y.map (op (faceCast hn k₁ ε₁)) (gface ⟨k₂.val + 1, by omega⟩ ε₂ h₂) =
        Y.map (op (faceCast hn k₂ ε₂)) (gface ⟨k₁.val, by omega⟩ ε₁ h₁) := by
    intro q hn k₁ k₂ hk ε₁ ε₂ h₁ h₂
    obtain rfl : q = d + r := by omega
    simp only [faceCast_rfl]
    by_cases hk2 : k₂.val + 1 < d + 1
    · have hk1 : k₁.val < d + 1 := by omega
      have hne1 : ((⟨k₁.val, hk1⟩ : Fin (d + 1)), ε₁) ≠ (i₀, ε₀) := fun heq => h₁ <| by
        rcases Prod.ext_iff.mp heq with ⟨h1', h2'⟩
        exact Prod.ext (Fin.ext (congrArg (fun x : Fin (d + 1) => x.val) h1')) h2'
      have hne2 : ((⟨k₂.val + 1, hk2⟩ : Fin (d + 1)), ε₂) ≠ (i₀, ε₀) := fun heq => h₂ <| by
        rcases Prod.ext_iff.mp heq with ⟨h1', h2'⟩
        exact Prod.ext (Fin.ext (congrArg (fun x : Fin (d + 1) => x.val) h1')) h2'
      rw [gface_lt _ hk2 ε₂ h₂ hne2, gface_lt _ hk1 ε₁ h₁ hne1]
      rcases d with _ | s
      · omega
      · have hfc := f.compat rfl ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ hk ε₁ ε₂ hne1 hne2
        simp only [faceCast_rfl] at hfc
        have hL := map_eqToHom_face_left (Y := Y) (a := s) (b := r + 1) (q := (s + 1) + r)
          hNbdry (by omega) ⟨k₁.val, by omega⟩ k₁ rfl ε₁ (f.face ⟨k₂.val + 1, hk2⟩ ε₂ hne2)
        have hR := map_eqToHom_face_left (Y := Y) (a := s) (b := r + 1) (q := (s + 1) + r)
          hNbdry (by omega) ⟨k₂.val, by omega⟩ k₂ rfl ε₂ (f.face ⟨k₁.val, hk1⟩ ε₁ hne1)
        rw [hL, hR]
        exact congrArg (Y.map (op (eqToHom (congrArg Cube.mk
          (by omega : s + (r + 1) = (s + 1) + r).symm)))) hfc
    · by_cases hk1 : k₁.val < d + 1
      · have hge2 : ¬ (⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val < d + 1 := hk2
        let i₁ : Fin (d + 1) := ⟨k₁.val, hk1⟩
        let i₂ : Fin (r + 1) := ⟨k₂.val + 1 - (d + 1), by omega⟩
        have hne1 : (i₁, ε₁) ≠ (i₀, ε₀) := fun heq => h₁ <| by
          rcases Prod.ext_iff.mp heq with ⟨h1', h2'⟩
          exact Prod.ext (Fin.ext (congrArg (fun x : Fin (d + 1) => x.val) h1')) h2'
        rw [gface_ge _ hge2 ε₂ h₂, gface_lt _ hk1 ε₁ h₁ hne1]
        have hm := congrArg (fun z : IterBoundaryObj d r Y => z.face i₂ ε₂) (hmatch i₁ ε₁ hne1)
        change Y.map (op (Cube.sumHom (𝟙 (Cube.mk d)) (Cube.face r i₂ ε₂)))
            (f.face i₁ ε₁ hne1) =
          Y.map (op (Cube.sumHom (Cube.face d i₁ ε₁) (𝟙 (Cube.mk r)))) (b.face i₂ ε₂) at hm
        have hL := map_eqToHom_face_left (Y := Y) (a := d) (b := r) (q := d + r)
          hNface rfl i₁ k₁ rfl ε₁ (b.face i₂ ε₂)
        have hR := map_eqToHom_face_right (Y := Y) (a := d) (b := r) (q := d + r)
          hNbdry rfl i₂ k₂ (by simp [i₂]; omega) ε₂ (f.face i₁ ε₁ hne1)
        rw [hL, hR]
        exact congrArg (Y.map (op (eqToHom rfl))) hm.symm
      · rcases r with _ | s
        · omega
        · have hge1 : ¬ (⟨k₁.val, by omega⟩ : Fin (N + 1)).val < d + 1 := hk1
          have hge2 : ¬ (⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val < d + 1 := hk2
          rw [gface_ge _ hge2 ε₂ h₂, gface_ge _ hge1 ε₁ h₁]
          let j₁ : Fin (s + 1) := ⟨k₁.val - (d + 1), by omega⟩
          let j₂ : Fin (s + 1) := ⟨k₂.val - (d + 1), by omega⟩
          have hbc := b.compat rfl j₁ j₂ (by simp [j₁, j₂]; omega) ε₁ ε₂
          simp only [faceCast_rfl] at hbc
          have hj1eq :
              (⟨(⟨k₁.val, by omega⟩ : Fin (N + 1)).val - (d + 1), by omega⟩ : Fin (s + 2)) =
                ⟨j₁.val, by omega⟩ := Fin.ext rfl
          have hj2eq :
              (⟨(⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val - (d + 1), by omega⟩ : Fin (s + 2)) =
                ⟨j₂.val + 1, by omega⟩ := Fin.ext (by simp [j₂]; omega)
          rw [hj1eq, hj2eq]
          have h1 := map_eqToHom_face_right (Y := Y) (a := d + 1) (b := s) (q := d + (s + 1))
            hNface (by omega) ⟨j₁.val, by omega⟩ k₁ (by simp [j₁]; omega) ε₁
            (b.face ⟨j₂.val + 1, by omega⟩ ε₂)
          have h2 := map_eqToHom_face_right (Y := Y) (a := d + 1) (b := s) (q := d + (s + 1))
            hNface (by omega) ⟨j₂.val, by omega⟩ k₂ (by simp [j₂]; omega) ε₂
            (b.face ⟨j₁.val, by omega⟩ ε₁)
          rw [h1, h2]
          exact congrArg (Y.map (op (eqToHom (congrArg Cube.mk
            (by omega : (d + 1) + s = d + (s + 1)).symm)))) hbc
  obtain ⟨c, hc⟩ := IsKan.fill (n := N) (i₀ := i₀') (ε₀ := ε₀)
    { face := gface, compat := hcompat }
  let e : Y.obj (op (Cube.mk ((d + 1) + (r + 1)))) :=
    Y.map (op (eqToHom (congrArg Cube.mk (by omega : (d + 1) + (r + 1) = N + 1)))) c
  refine ⟨e, ?_, ?_⟩
  · intro j η
    dsimp only [e]
    let k : Fin (N + 1) := ⟨(d + 1) + j.val, by omega⟩
    have hk : ¬ k.val < d + 1 := by simp [k]
    have hkne : (k, η) ≠ (i₀', ε₀) := fun heq => by
      have := congrArg (fun x : Fin (N + 1) => x.val) (Prod.ext_iff.mp heq).1
      have := i₀.isLt
      simp [k, i₀'] at *; omega
    have hjeq : (⟨k.val - (d + 1), by omega⟩ : Fin (r + 1)) = j := Fin.ext (by simp [k])
    rw [map_comp_op, sumHom_id_face_eqToHom hNface j k (by simp [k]) η, ← map_comp_op,
      hc k η hkne]
    dsimp only
    rw [gface_ge k hk η hkne, hjeq, map_eqToHom_cancel hNface]
  · intro i ε h
    dsimp only [e]
    let k : Fin (N + 1) := ⟨i.val, by omega⟩
    have hk : k.val < d + 1 := i.isLt
    have hkne : (k, ε) ≠ (i₀', ε₀) := fun heq => h <| by
      rcases Prod.ext_iff.mp heq with ⟨h1', h2'⟩
      exact Prod.ext (Fin.ext (congrArg (fun x : Fin (N + 1) => x.val) h1')) h2'
    have hieq : (⟨k.val, hk⟩ : Fin (d + 1)) = i := Fin.ext rfl
    rw [map_comp_op, sumHom_face_id_eqToHom hNbdry i k rfl ε, ← map_comp_op, hc k ε hkne]
    dsimp only
    rw [gface_lt k hk ε hkne (hieq.symm ▸ h)]
    have hfeq : f.face ⟨k.val, hk⟩ ε (hieq.symm ▸ h) = f.face i ε h := by cases hieq; rfl
    rw [hfeq, map_eqToHom_cancel hNbdry]

private lemma glue_boundary_cobar {d r : Nat}
    (Y : CubeSet.{u}) [IsHSet Y]
    (b : IterBoundaryObj (d + 2) r Y)
    (f : Boundary (d + 1) ((iterPathSpace (r + 1)).obj Y))
    (hmatch : ∀ (i : Fin (d + 2)) (ε : Bool),
      (iterBoundaryMap r Y).app (op (Cube.mk (d + 1))) (f.face i ε) =
        (IterBoundary r Y).map (op (Cube.face (d + 1) i ε)) b) :
    ∃ e : Y.obj (op (Cube.mk ((d + 2) + (r + 1)))),
      (∀ (j : Fin (r + 1)) (η : Bool),
        Y.map (op (Cube.sumHom (𝟙 (Cube.mk (d + 2))) (Cube.face r j η))) e = b.face j η) ∧
      (∀ (i : Fin (d + 2)) (ε : Bool),
        Y.map (op (Cube.sumHom (Cube.face (d + 1) i ε) (𝟙 (Cube.mk (r + 1))))) e = f.face i ε) := by
  let N := d + r + 2
  have hNface : (d + 2) + r = N := by omega
  have hNbdry : (d + 1) + (r + 1) = N := by omega
  let gface : Fin (N + 1) → Bool → Y.obj (op (Cube.mk N)) := fun j ε =>
    if hj : j.val < d + 2 then
      Y.map (op (eqToHom (congrArg Cube.mk hNbdry.symm))) (f.face ⟨j.val, hj⟩ ε)
    else
      Y.map (op (eqToHom (congrArg Cube.mk hNface.symm)))
        (b.face ⟨j.val - (d + 2), by omega⟩ ε)
  have gface_lt : ∀ (j : Fin (N + 1)) (hj : j.val < d + 2) (ε : Bool),
      gface j ε = Y.map (op (eqToHom (congrArg Cube.mk hNbdry.symm))) (f.face ⟨j.val, hj⟩ ε) := by
    intro j hj ε; dsimp only [gface]; split_ifs; rfl
  have gface_ge : ∀ (j : Fin (N + 1)) (hj : ¬ j.val < d + 2) (ε : Bool),
      gface j ε = Y.map (op (eqToHom (congrArg Cube.mk hNface.symm)))
        (b.face ⟨j.val - (d + 2), by omega⟩ ε) := by
    intro j hj ε; dsimp only [gface]; split_ifs; rfl
  have hcompat : ∀ {q : Nat} (hn : (d + r + 1) + 1 = q + 1) (k₁ k₂ : Fin (q + 1)), k₁ ≤ k₂ →
      ∀ (ε₁ ε₂ : Bool),
      Y.map (op (faceCast hn k₁ ε₁)) (gface ⟨k₂.val + 1, by omega⟩ ε₂) =
        Y.map (op (faceCast hn k₂ ε₂)) (gface ⟨k₁.val, by omega⟩ ε₁) := by
    intro q hn k₁ k₂ hk ε₁ ε₂
    obtain rfl : q = d + r + 1 := by omega
    simp only [faceCast_rfl]
    by_cases hk2 : k₂.val + 1 < d + 2
    · have hk1 : k₁.val < d + 2 := by omega
      rw [gface_lt _ hk2, gface_lt _ hk1]
      have hfc := f.compat rfl ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ hk ε₁ ε₂
      simp only [faceCast_rfl] at hfc
      have hL := map_eqToHom_face_left (Y := Y) (a := d) (b := r + 1) (q := d + r + 1)
        hNbdry (by omega) ⟨k₁.val, by omega⟩ k₁ rfl ε₁ (f.face ⟨k₂.val + 1, hk2⟩ ε₂)
      have hR := map_eqToHom_face_left (Y := Y) (a := d) (b := r + 1) (q := d + r + 1)
        hNbdry (by omega) ⟨k₂.val, by omega⟩ k₂ rfl ε₂ (f.face ⟨k₁.val, hk1⟩ ε₁)
      rw [hL, hR]
      exact congrArg (Y.map (op (eqToHom (congrArg Cube.mk
        (by omega : d + (r + 1) = d + r + 1).symm)))) hfc
    · by_cases hk1 : k₁.val < d + 2
      · have hge2 : ¬ (⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val < d + 2 := hk2
        rw [gface_ge _ hge2, gface_lt _ hk1]
        let i₁ : Fin (d + 2) := ⟨k₁.val, hk1⟩
        let i₂ : Fin (r + 1) := ⟨k₂.val + 1 - (d + 2), by omega⟩
        have hm := congrArg (fun z : IterBoundaryObj (d + 1) r Y => z.face i₂ ε₂) (hmatch i₁ ε₁)
        change Y.map (op (Cube.sumHom (𝟙 (Cube.mk (d + 1))) (Cube.face r i₂ ε₂)))
            (f.face i₁ ε₁) =
          Y.map (op (Cube.sumHom (Cube.face (d + 1) i₁ ε₁) (𝟙 (Cube.mk r))))
            (b.face i₂ ε₂) at hm
        have hL := map_eqToHom_face_left (Y := Y) (a := d + 1) (b := r) (q := d + r + 1)
          hNface (by omega) i₁ k₁ rfl ε₁ (b.face i₂ ε₂)
        have hR := map_eqToHom_face_right (Y := Y) (a := d + 1) (b := r) (q := d + r + 1)
          hNbdry (by omega) i₂ k₂ (by simp [i₂]; omega) ε₂ (f.face i₁ ε₁)
        rw [hL, hR]
        exact congrArg (Y.map (op (eqToHom (congrArg Cube.mk
          (by omega : (d + 1) + r = d + r + 1).symm)))) hm.symm
      · rcases r with _ | s
        · omega
        · have hge1 : ¬ (⟨k₁.val, by omega⟩ : Fin (N + 1)).val < d + 2 := hk1
          have hge2 : ¬ (⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val < d + 2 := hk2
          rw [gface_ge _ hge2, gface_ge _ hge1]
          let j₁ : Fin (s + 1) := ⟨k₁.val - (d + 2), by omega⟩
          let j₂ : Fin (s + 1) := ⟨k₂.val - (d + 2), by omega⟩
          have hbc := b.compat rfl j₁ j₂ (by simp [j₁, j₂]; omega) ε₁ ε₂
          simp only [faceCast_rfl] at hbc
          have hj1eq :
              (⟨(⟨k₁.val, by omega⟩ : Fin (N + 1)).val - (d + 2), by omega⟩ : Fin (s + 2)) =
                ⟨j₁.val, by omega⟩ := Fin.ext rfl
          have hj2eq :
              (⟨(⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val - (d + 2), by omega⟩ : Fin (s + 2)) =
                ⟨j₂.val + 1, by omega⟩ := Fin.ext (by simp [j₂]; omega)
          rw [hj1eq, hj2eq]
          have h1 := map_eqToHom_face_right (Y := Y) (a := d + 2) (b := s) (q := d + (s + 1) + 1)
            hNface (by omega) ⟨j₁.val, by omega⟩ k₁ (by simp [j₁]; omega) ε₁
            (b.face ⟨j₂.val + 1, by omega⟩ ε₂)
          have h2 := map_eqToHom_face_right (Y := Y) (a := d + 2) (b := s) (q := d + (s + 1) + 1)
            hNface (by omega) ⟨j₂.val, by omega⟩ k₂ (by simp [j₂]; omega) ε₂
            (b.face ⟨j₁.val, by omega⟩ ε₁)
          rw [h1, h2]
          exact congrArg (Y.map (op (eqToHom (congrArg Cube.mk
            (by omega : (d + 2) + s = d + (s + 1) + 1).symm)))) hbc
  obtain ⟨c, hc⟩ := IsHSet.fillBoundary (n := d + r + 1) { face := gface, compat := hcompat }
  let e : Y.obj (op (Cube.mk ((d + 2) + (r + 1)))) :=
    Y.map (op (eqToHom (congrArg Cube.mk (by omega : (d + 2) + (r + 1) = N + 1)))) c
  refine ⟨e, ?_, ?_⟩
  · intro j η
    dsimp only [e]
    let k : Fin (N + 1) := ⟨(d + 2) + j.val, by omega⟩
    have hk : ¬ k.val < d + 2 := by simp [k]
    have hjeq : (⟨k.val - (d + 2), by omega⟩ : Fin (r + 1)) = j := Fin.ext (by simp [k])
    rw [map_comp_op, sumHom_id_face_eqToHom hNface j k (by simp [k]) η, ← map_comp_op, hc k η]
    dsimp only
    rw [gface_ge k hk η, hjeq, map_eqToHom_cancel hNface]
  · intro i ε
    dsimp only [e]
    let k : Fin (N + 1) := ⟨i.val, by omega⟩
    have hk : k.val < d + 2 := i.isLt
    have hieq : (⟨k.val, hk⟩ : Fin (d + 2)) = i := Fin.ext rfl
    rw [map_comp_op, sumHom_face_id_eqToHom hNbdry i k rfl ε, ← map_comp_op, hc k ε]
    dsimp only
    rw [gface_lt k hk ε, hieq, map_eqToHom_cancel hNbdry]

private structure KanFillTower {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {L : C} {d : Nat} {i₀ : Fin (d + 1)} {ε₀ : Bool}
    (B : OpenBox d i₀ ε₀ (((cobar ι).obj G).obj L)) (n : Nat) : Type u where
  val_le : ∀ {k : Nat}, k ≤ n → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
    (G.obj (ι.obj ξₖ)).obj (op (Cube.mk ((d + 1) + k)))
  base_face : ∀ {k : Nat} (hk : k ≤ n) {ξₖ : S} (idx : CobarIndex ι L k ξₖ)
    (i : Fin (d + 1)) (ε : Bool) (h : (i, ε) ≠ (i₀, ε₀)),
    (G.obj (ι.obj ξₖ)).map (op (Cube.sumHom (Cube.face d i ε) (𝟙 (Cube.mk k))))
      (val_le hk idx) = (B.face i ε h).val idx
  cobar_false : ∀ {s : Nat} (hs : s + 1 ≤ n) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ)
    (j : Fin (s + 1)),
    (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk (d + 1))) (Cube.face s j false)))
      (val_le hs idx) = cobarFaceAt (fun hk => val_le (le_trans hk (by omega))) idx j false
  cobar_true : ∀ {s : Nat} (hs : s + 1 ≤ n) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ)
    (j : Fin (s + 1)),
    (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk (d + 1))) (Cube.face s j true)))
      (val_le hs idx) = cobarFaceAt (fun hk => val_le (le_trans hk (by omega))) idx j true

private noncomputable def buildKanFillTower {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} [∀ M, IsKan (G.obj M)]
    {L : C} {d : Nat} {i₀ : Fin (d + 1)} {ε₀ : Bool}
    (B : OpenBox d i₀ ε₀ (((cobar ι).obj G).obj L)) (n : Nat) : KanFillTower B n :=
  Nat.rec (motive := fun m => KanFillTower B m)
    (let step₀ : ∀ {ξ₀ : S} (idx : CobarIndex ι L 0 ξ₀),
        { c : (G.obj (ι.obj ξ₀)).obj (op (Cube.mk (d + 1))) //
          ∀ i ε (h : (i, ε) ≠ (i₀, ε₀)),
            (G.obj (ι.obj ξ₀)).map (op (Cube.face d i ε)) c = (B.face i ε h).val idx } :=
      fun {ξ₀} idx =>
        let B₀ : OpenBox d i₀ ε₀ (G.obj (ι.obj ξ₀)) :=
          { face := fun i ε h => (B.face i ε h).val idx
            compat := fun {m} hn k₁ k₂ hk ε₁ ε₂ h₁ h₂ => by
              subst hn
              have hcomp := congrArg (fun c : CobarCell ι G L m => c.val idx)
                (B.compat rfl k₁ k₂ hk ε₁ ε₂ h₁ h₂)
              simp only [faceCast_rfl] at hcomp ⊢
              have hsum : ∀ (k : Fin (m + 1)) (ε : Bool),
                  Cube.sumHom (Cube.face m k ε) (𝟙 (Cube.mk 0)) = Cube.face m k ε := fun k ε => by
                simpa using Cube.sumHom_face_id m 0 k ε
              change (G.obj (ι.obj ξ₀)).map (op (Cube.sumHom (Cube.face m k₁ ε₁) (𝟙 (Cube.mk 0))))
                  _ = (G.obj (ι.obj ξ₀)).map (op (Cube.sumHom (Cube.face m k₂ ε₂) (𝟙 (Cube.mk 0))))
                  _ at hcomp
              rwa [hsum, hsum] at hcomp }
        ⟨(IsKan.fill B₀).choose, (IsKan.fill B₀).choose_spec⟩
    { val_le := fun {k} hk {ξₖ} idx => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        exact (step₀ idx).1
      base_face := fun {k} hk {ξₖ} idx i ε h => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        have hsum : Cube.sumHom (Cube.face d i ε) (𝟙 (Cube.mk 0)) = Cube.face d i ε := by
          simpa using Cube.sumHom_face_id d 0 i ε
        rw [hsum]
        exact (step₀ idx).2 i ε h
      cobar_false := fun hs => absurd hs (Nat.not_succ_le_zero _)
      cobar_true := fun hs => absurd hs (Nat.not_succ_le_zero _) })
    (fun r prev =>
      let step : ∀ {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ),
          { e : (G.obj (ι.obj ξₙ)).obj (op (Cube.mk ((d + 1) + (r + 1)))) //
            (∀ j η, (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk (d + 1)))
              (Cube.face r j η))) e = cobarFaceAt prev.val_le idx j η) ∧
            (∀ i ε (h : (i, ε) ≠ (i₀, ε₀)),
              (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (Cube.face d i ε) (𝟙 (Cube.mk (r + 1))))) e =
                (B.face i ε h).val idx) } := fun {ξₙ} idx =>
        let b := cobarBdryObj prev.val_le prev.cobar_false prev.cobar_true idx
        let f : OpenBox d i₀ ε₀ ((iterPathSpace (r + 1)).obj (G.obj (ι.obj ξₙ))) :=
          { face := fun i ε h => (B.face i ε h).val idx
            compat := fun {m} hn k₁ k₂ hk ε₁ ε₂ h₁ h₂ => by
              subst hn
              have hcomp := congrArg (fun c : CobarCell ι G L m => c.val idx)
                (B.compat rfl k₁ k₂ hk ε₁ ε₂ h₁ h₂)
              simpa [faceCast_rfl] using hcomp }
        have hmatch : ∀ i ε (h : (i, ε) ≠ (i₀, ε₀)),
            (iterBoundaryMap r (G.obj (ι.obj ξₙ))).app (op (Cube.mk d)) (f.face i ε h) =
              (IterBoundary r (G.obj (ι.obj ξₙ))).map (op (Cube.face d i ε)) b := by
          intro i ε h
          ext j η
          change (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk d)) (Cube.face r j η)))
              ((B.face i ε h).val idx) =
            (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (Cube.face d i ε) (𝟙 (Cube.mk r))))
              (cobarFaceAt prev.val_le idx j η)
          cases η with
          | true =>
            rw [cobarFaceAt_true, (B.face i ε h).face_true idx j,
              prev.base_face (le_refl r) (idx.composeAt j) i ε h]
          | false =>
            rw [cobarFaceAt_false]
            dsimp only [evalCutIndex]
            let ci := cutIndexOf idx j.val (Nat.le_of_lt j.isLt)
            rw [(B.face i ε h).face_false idx j, map_comp_op,
              sumHom_cobarDropLast_comm (Cube.face d i ε) (fin_val_le j),
              ← map_comp_op]
            refine congrArg ((G.obj (ι.obj ξₙ)).map _) ?_
            have hnat := ConcreteCategory.congr_hom
              ((G.map (ι.map ci.tailHom)).naturality
                (op (Cube.sumHom (Cube.face d i ε) (𝟙 (Cube.mk j.val)))))
              (prev.val_le (fin_val_le j) ci.idx)
            refine (congrArg ((G.map (ι.map ci.tailHom)).app _) ?_).trans hnat
            exact (prev.base_face (fin_val_le j) ci.idx i ε h).symm
        let hex := glue_openBox_cobar (G.obj (ι.obj ξₙ)) b f hmatch
        ⟨hex.choose, hex.choose_spec⟩
      let val_le : ∀ {k : Nat}, k ≤ r + 1 → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
          (G.obj (ι.obj ξₖ)).obj (op (Cube.mk ((d + 1) + k))) :=
        fun {k} hk {ξₖ} idx =>
          if hlt : k ≤ r then prev.val_le hlt idx
          else by
            have heq : k = r + 1 := by omega
            subst heq
            exact (step idx).1
      { val_le := val_le
        base_face := fun {k} hk {ξₖ} idx i ε h => by
          dsimp only [val_le]; by_cases hlt : k ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.base_face hlt idx i ε h
          · have heq : k = r + 1 := by omega
            subst heq; simp only [hlt, ↓reduceDIte]; exact (step idx).2.2 i ε h
        cobar_false := fun {s} hs {ξ} idx j => by
          have hprev : (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
              val_le (le_trans hk (by omega)) idx') =
              (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
                prev.val_le (by omega) idx') := by
            funext k hk ξₖ idx'; have hlt : k ≤ r := by omega
            dsimp only [val_le]; simp only [hlt, ↓reduceDIte]
          rw [hprev]; dsimp only [val_le]; by_cases hlt : s + 1 ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.cobar_false hlt idx j
          · have hsr : s = r := by omega
            subst hsr; simp only [hlt, ↓reduceDIte]; exact (step idx).2.1 j false
        cobar_true := fun {s} hs {ξ} idx j => by
          have hprev : (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
              val_le (le_trans hk (by omega)) idx') =
              (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
                prev.val_le (by omega) idx') := by
            funext k hk ξₖ idx'; have hlt : k ≤ r := by omega
            dsimp only [val_le]; simp only [hlt, ↓reduceDIte]
          rw [hprev]; dsimp only [val_le]; by_cases hlt : s + 1 ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.cobar_true hlt idx j
          · have hsr : s = r := by omega
            subst hsr; simp only [hlt, ↓reduceDIte]; exact (step idx).2.1 j true })
    n

private lemma buildKanFillTower_agree {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} [∀ M, IsKan (G.obj M)]
    {L : C} {d : Nat} {i₀ : Fin (d + 1)} {ε₀ : Bool}
    (B : OpenBox d i₀ ε₀ (((cobar ι).obj G).obj L))
    {k n : Nat} (hk : k ≤ n) {ξₖ : S} (idx : CobarIndex ι L k ξₖ) :
    (buildKanFillTower B n).val_le hk idx = (buildKanFillTower B k).val_le (le_refl k) idx := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ r ih =>
    by_cases hlt : k ≤ r
    · change (if h : k ≤ r then (buildKanFillTower B r).val_le h idx else _) = _
      simp only [hlt, ↓reduceDIte]
      exact ih hlt
    · obtain rfl : k = r + 1 := by omega
      rfl

/-- If `G.obj M` is a Kan cubical set for every `M : C`, then `((cobar ι).obj G).obj L` is a Kan
cubical set for every `L : C`. -/
instance instIsKanCobar {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) (G : C ⥤ CubeSet.{u}) [∀ M, IsKan (G.obj M)] (L : C) :
    IsKan (((cobar ι).obj G).obj L) where
  fill {d i₀ ε₀} B := by
    refine ⟨{
      val := fun {n ξₙ} idx => (buildKanFillTower B n).val_le (le_refl n) idx
      face_false := fun {r ξₙ} idx j => by
        have h := (buildKanFillTower B (r + 1)).cobar_false (le_refl (r + 1)) idx j
        rw [cobarFaceAt_false] at h
        dsimp only [evalCutIndex, cutIndexOf] at h
        let c := idx.chain.cut j.val (Nat.le_of_lt j.isLt)
        rw [h, buildKanFillTower_agree B (by omega : j.val ≤ r + 1) ⟨idx.start, idx.hom₀, c.init⟩]
      face_true := fun {r ξₙ} idx j => by
        have h := (buildKanFillTower B (r + 1)).cobar_true (le_refl (r + 1)) idx j
        rw [cobarFaceAt_true] at h
        rw [h, buildKanFillTower_agree B (Nat.le_succ r) (idx.composeAt j)] },
      fun i ε h => ?_⟩
    apply CobarCell.ext
    funext n ξₙ idx
    exact (buildKanFillTower B n).base_face (le_refl n) idx i ε h

private structure HSetFillTower {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {L : C} {d : Nat}
    (B : Boundary (d + 1) (((cobar ι).obj G).obj L)) (n : Nat) : Type u where
  val_le : ∀ {k : Nat}, k ≤ n → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
    (G.obj (ι.obj ξₖ)).obj (op (Cube.mk ((d + 2) + k)))
  base_face : ∀ {k : Nat} (hk : k ≤ n) {ξₖ : S} (idx : CobarIndex ι L k ξₖ)
    (i : Fin (d + 2)) (ε : Bool),
    (G.obj (ι.obj ξₖ)).map (op (Cube.sumHom (Cube.face (d + 1) i ε) (𝟙 (Cube.mk k))))
      (val_le hk idx) = (B.face i ε).val idx
  cobar_false : ∀ {s : Nat} (hs : s + 1 ≤ n) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ)
    (j : Fin (s + 1)),
    (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk (d + 2))) (Cube.face s j false)))
      (val_le hs idx) = cobarFaceAt (fun hk => val_le (le_trans hk (by omega))) idx j false
  cobar_true : ∀ {s : Nat} (hs : s + 1 ≤ n) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ)
    (j : Fin (s + 1)),
    (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk (d + 2))) (Cube.face s j true)))
      (val_le hs idx) = cobarFaceAt (fun hk => val_le (le_trans hk (by omega))) idx j true

private noncomputable def buildHSetFillTower {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    {L : C} {d : Nat}
    (B : Boundary (d + 1) (((cobar ι).obj G).obj L)) (n : Nat) : HSetFillTower B n :=
  Nat.rec (motive := fun m => HSetFillTower B m)
    (let step₀ : ∀ {ξ₀ : S} (idx : CobarIndex ι L 0 ξ₀),
        { c : (G.obj (ι.obj ξ₀)).obj (op (Cube.mk (d + 2))) //
          ∀ i ε, (G.obj (ι.obj ξ₀)).map (op (Cube.face (d + 1) i ε)) c =
            (B.face i ε).val idx } := fun {ξ₀} idx =>
      let B₀ : Boundary (d + 1) (G.obj (ι.obj ξ₀)) :=
        { face := fun i ε => (B.face i ε).val idx
          compat := fun {m} hn k₁ k₂ hk ε₁ ε₂ => by
            have hm : m = d := by omega
            subst hm
            have hcomp := congrArg (fun c : CobarCell ι G L m => c.val idx)
              (B.compat rfl k₁ k₂ hk ε₁ ε₂)
            simp only [faceCast_rfl] at hcomp ⊢
            have hsum : ∀ (k : Fin (m + 1)) (ε : Bool),
                Cube.sumHom (Cube.face m k ε) (𝟙 (Cube.mk 0)) = Cube.face m k ε := fun k ε => by
              simpa using Cube.sumHom_face_id m 0 k ε
            change (G.obj (ι.obj ξ₀)).map (op (Cube.sumHom (Cube.face m k₁ ε₁) (𝟙 (Cube.mk 0)))) _ =
              (G.obj (ι.obj ξ₀)).map (op (Cube.sumHom (Cube.face m k₂ ε₂) (𝟙 (Cube.mk 0)))) _
              at hcomp
            rwa [hsum, hsum] at hcomp }
      ⟨(IsHSet.fillBoundary B₀).choose, (IsHSet.fillBoundary B₀).choose_spec⟩
    { val_le := fun {k} hk {ξₖ} idx => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        exact (step₀ idx).1
      base_face := fun {k} hk {ξₖ} idx i ε => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        have hsum : Cube.sumHom (Cube.face (d + 1) i ε) (𝟙 (Cube.mk 0)) =
            Cube.face (d + 1) i ε := by
          simpa using Cube.sumHom_face_id (d + 1) 0 i ε
        rw [hsum]; exact (step₀ idx).2 i ε
      cobar_false := fun hs => absurd hs (Nat.not_succ_le_zero _)
      cobar_true := fun hs => absurd hs (Nat.not_succ_le_zero _) })
    (fun r prev =>
      let step : ∀ {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ),
          { e : (G.obj (ι.obj ξₙ)).obj (op (Cube.mk ((d + 2) + (r + 1)))) //
            (∀ j η, (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk (d + 2)))
              (Cube.face r j η))) e = cobarFaceAt prev.val_le idx j η) ∧
            (∀ i ε, (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (Cube.face (d + 1) i ε)
              (𝟙 (Cube.mk (r + 1))))) e = (B.face i ε).val idx) } := fun {ξₙ} idx =>
        let b := cobarBdryObj prev.val_le prev.cobar_false prev.cobar_true idx
        let f : Boundary (d + 1) ((iterPathSpace (r + 1)).obj (G.obj (ι.obj ξₙ))) :=
          { face := fun i ε => (B.face i ε).val idx
            compat := fun {m} hn k₁ k₂ hk ε₁ ε₂ => by
              have hm : m = d := by omega
              subst hm
              simpa [faceCast_rfl] using congrArg (fun c : CobarCell ι G L m => c.val idx)
                (B.compat rfl k₁ k₂ hk ε₁ ε₂) }
        have hmatch : ∀ i ε,
            (iterBoundaryMap r (G.obj (ι.obj ξₙ))).app (op (Cube.mk (d + 1))) (f.face i ε) =
              (IterBoundary r (G.obj (ι.obj ξₙ))).map (op (Cube.face (d + 1) i ε)) b := by
          intro i ε; ext j η
          change (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk (d + 1))) (Cube.face r j η)))
              ((B.face i ε).val idx) =
            (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (Cube.face (d + 1) i ε) (𝟙 (Cube.mk r))))
              (cobarFaceAt prev.val_le idx j η)
          cases η with
          | true =>
            rw [cobarFaceAt_true, (B.face i ε).face_true idx j,
              prev.base_face (le_refl r) (idx.composeAt j) i ε]
          | false =>
            rw [cobarFaceAt_false]
            dsimp only [evalCutIndex]
            let ci := cutIndexOf idx j.val (Nat.le_of_lt j.isLt)
            rw [(B.face i ε).face_false idx j, map_comp_op,
              sumHom_cobarDropLast_comm (Cube.face (d + 1) i ε) (fin_val_le j),
              ← map_comp_op]
            refine congrArg ((G.obj (ι.obj ξₙ)).map _) ?_
            have hnat := ConcreteCategory.congr_hom
              ((G.map (ι.map ci.tailHom)).naturality
                (op (Cube.sumHom (Cube.face (d + 1) i ε) (𝟙 (Cube.mk j.val)))))
              (prev.val_le (fin_val_le j) ci.idx)
            exact (congrArg ((G.map (ι.map ci.tailHom)).app _)
              (prev.base_face (fin_val_le j) ci.idx i ε).symm).trans hnat
        let hex := glue_boundary_cobar (G.obj (ι.obj ξₙ)) b f hmatch
        ⟨hex.choose, hex.choose_spec⟩
      let val_le : ∀ {k : Nat}, k ≤ r + 1 → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
          (G.obj (ι.obj ξₖ)).obj (op (Cube.mk ((d + 2) + k))) :=
        fun {k} hk {ξₖ} idx =>
          if hlt : k ≤ r then prev.val_le hlt idx
          else by
            have heq : k = r + 1 := by omega
            subst heq
            exact (step idx).1
      { val_le := val_le
        base_face := fun {k} hk {ξₖ} idx i ε => by
          dsimp only [val_le]; by_cases hlt : k ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.base_face hlt idx i ε
          · have heq : k = r + 1 := by omega
            subst heq; simp only [hlt, ↓reduceDIte]; exact (step idx).2.2 i ε
        cobar_false := fun {s} hs {ξ} idx j => by
          have hprev : (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
              val_le (le_trans hk (by omega)) idx') =
              (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
                prev.val_le (by omega) idx') := by
            funext k hk ξₖ idx'; have hlt : k ≤ r := by omega
            dsimp only [val_le]; simp only [hlt, ↓reduceDIte]
          rw [hprev]; dsimp only [val_le]; by_cases hlt : s + 1 ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.cobar_false hlt idx j
          · have hsr : s = r := by omega
            subst hsr; simp only [hlt, ↓reduceDIte]; exact (step idx).2.1 j false
        cobar_true := fun {s} hs {ξ} idx j => by
          have hprev : (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
              val_le (le_trans hk (by omega)) idx') =
              (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
                prev.val_le (by omega) idx') := by
            funext k hk ξₖ idx'; have hlt : k ≤ r := by omega
            dsimp only [val_le]; simp only [hlt, ↓reduceDIte]
          rw [hprev]; dsimp only [val_le]; by_cases hlt : s + 1 ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.cobar_true hlt idx j
          · have hsr : s = r := by omega
            subst hsr; simp only [hlt, ↓reduceDIte]; exact (step idx).2.1 j true })
    n

private lemma buildHSetFillTower_agree {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    {L : C} {d : Nat} (B : Boundary (d + 1) (((cobar ι).obj G).obj L))
    {k n : Nat} (hk : k ≤ n) {ξₖ : S} (idx : CobarIndex ι L k ξₖ) :
    (buildHSetFillTower B n).val_le hk idx = (buildHSetFillTower B k).val_le (le_refl k) idx := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ r ih =>
    by_cases hlt : k ≤ r
    · change (if h : k ≤ r then (buildHSetFillTower B r).val_le h idx else _) = _
      simp only [hlt, ↓reduceDIte]
      exact ih hlt
    · obtain rfl : k = r + 1 := by omega
      rfl

/-- If `G.obj M` is a Kan homotopy `0`-type (`IsHSet`) for every `M : C`, then
`((cobar ι).obj G).obj L` is a Kan homotopy `0`-type for every `L : C`. -/
instance instIsHSetCobar {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) (G : C ⥤ CubeSet.{u}) [∀ M, IsHSet (G.obj M)] (L : C) :
    IsHSet (((cobar ι).obj G).obj L) where
  fillBoundary {d} B := by
    refine ⟨{
      val := fun {n ξₙ} idx => (buildHSetFillTower B n).val_le (le_refl n) idx
      face_false := fun {r ξₙ} idx j => by
        have h := (buildHSetFillTower B (r + 1)).cobar_false (le_refl (r + 1)) idx j
        rw [cobarFaceAt_false] at h
        dsimp only [evalCutIndex, cutIndexOf] at h
        let c := idx.chain.cut j.val (Nat.le_of_lt j.isLt)
        rw [h, buildHSetFillTower_agree B (by omega : j.val ≤ r + 1) ⟨idx.start, idx.hom₀, c.init⟩]
      face_true := fun {r ξₙ} idx j => by
        have h := (buildHSetFillTower B (r + 1)).cobar_true (le_refl (r + 1)) idx j
        rw [cobarFaceAt_true] at h
        rw [h, buildHSetFillTower_agree B (Nat.le_succ r) (idx.composeAt j)] },
      fun i ε => ?_⟩
    apply CobarCell.ext
    funext n ξₙ idx
    exact (buildHSetFillTower B n).base_face (le_refl n) idx i ε

/-! ### 3. Homotopy Strictification into `(cobar ι).obj G` -/

private structure StrictifyTower {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} (n : Nat) : Type u where
  hom_le : ∀ {k : Nat}, k ≤ n → ∀ {ξ₀ ξₖ : S}, CobarChain S k ξ₀ ξₖ →
    (F.obj (ι.obj ξ₀) ⟶ (iterPathSpace k).obj (G.obj (ι.obj ξₖ)))
  cobar_false : ∀ {s : Nat} (hs : s + 1 ≤ n) {L : C} {m : Nat} (x : (F.obj L).obj (op (Cube.mk m)))
    {ξ : S} (idx : CobarIndex ι L (s + 1) ξ) (j : Fin (s + 1)),
    (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face s j false)))
      ((hom_le hs idx.chain).app (op (Cube.mk m)) ((F.map idx.hom₀).app (op (Cube.mk m)) x)) =
    cobarFaceAt (fun {k} hk {ξₖ} idx' =>
      (hom_le (le_trans hk (by omega)) idx'.chain).app (op (Cube.mk m))
        ((F.map idx'.hom₀).app (op (Cube.mk m)) x)) idx j false
  cobar_true : ∀ {s : Nat} (hs : s + 1 ≤ n) {L : C} {m : Nat} (x : (F.obj L).obj (op (Cube.mk m)))
    {ξ : S} (idx : CobarIndex ι L (s + 1) ξ) (j : Fin (s + 1)),
    (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face s j true)))
      ((hom_le hs idx.chain).app (op (Cube.mk m)) ((F.map idx.hom₀).app (op (Cube.mk m)) x)) =
    cobarFaceAt (fun {k} hk {ξₖ} idx' =>
      (hom_le (le_trans hk (by omega)) idx'.chain).app (op (Cube.mk m))
        ((F.map idx'.hom₀).app (op (Cube.mk m)) x)) idx j true

private def buildStrictifyTower0 {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}}
    (v : ∀ L : C, F.obj L ⟶ G.obj L) : StrictifyTower ι (F := F) (G := G) 0 where
  hom_le {k} hk {_ _} ch :=
    match k, hk, ch with
    | 0, _, .nil ξ => v (ι.obj ξ) ≫ (iterPathSpaceZeroIso (G.obj (ι.obj ξ))).inv
    | _ + 1, hk, _ => absurd hk (Nat.not_succ_le_zero _)
  cobar_false hs := absurd hs (Nat.not_succ_le_zero _)
  cobar_true hs := absurd hs (Nat.not_succ_le_zero _)

private def buildStrictifyTower1 {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}}
    (v : ∀ L : C, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : C} (f : L ⟶ M), Homotopy (v L ≫ G.map f) (F.map f ≫ v M)) :
    StrictifyTower ι (F := F) (G := G) 1 :=
  let hom_le1 : ∀ {k : Nat}, k ≤ 1 → ∀ {ξ₀ ξₖ : S}, CobarChain S k ξ₀ ξₖ →
      (F.obj (ι.obj ξ₀) ⟶ (iterPathSpace k).obj (G.obj (ι.obj ξₖ))) :=
    fun {k} hk {_ _} ch =>
      match k, hk, ch with
      | 0, _, .nil ξ => v (ι.obj ξ) ≫ (iterPathSpaceZeroIso (G.obj (ι.obj ξ))).inv
      | 1, _, .cons f₁ (.nil _) => (hv (ι.map f₁)).hom
      | _ + 2, hk, _ => absurd hk (by omega)
  { hom_le := hom_le1
    cobar_false := fun {s} hs {L m} x {ξ} idx j => by
      obtain rfl : s = 0 := by omega
      rcases j with ⟨_ | _, hj⟩; swap; · omega
      rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, _ | _⟩⟩
      rw [cobarFaceAt_false]
      change (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 0 ⟨0, hj⟩ false)))
          (((hv (ι.map f₁)).hom).app (op (Cube.mk m)) ((F.map f₀).app (op (Cube.mk m)) x)) =
        (G.obj (ι.obj ξ)).map (op (cobarDropLast _))
          ((G.map (ι.map (f₁ ≫ 𝟙 ξ))).app (op (Cube.mk (m + 0)))
            (((v (ι.obj ξ₀) ≫ 𝟙 (G.obj (ι.obj ξ₀))).app (op (Cube.mk m)))
              ((F.map f₀).app (op (Cube.mk m)) x)))
      rw [Category.comp_id, cobarDropLast_rfl, map_id_op, Category.comp_id]
      have hface : Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 0 ⟨0, hj⟩ false) =
          Cube.face m (Fin.last m) false := by
        have hj0 : (⟨0, hj⟩ : Fin 1) = 0 := Fin.ext rfl
        rw [hj0, Cube.sumHom_id_face]; rfl
      rw [hface]
      exact congr_app_apply (hv (ι.map f₁)).hom_d₀ (op (Cube.mk m))
        ((F.map f₀).app (op (Cube.mk m)) x)
    cobar_true := fun {s} hs {L m} x {ξ} idx j => by
      obtain rfl : s = 0 := by omega
      rcases j with ⟨_ | _, hj⟩; swap; · omega
      rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, _ | _⟩⟩
      rw [cobarFaceAt_true]
      change (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 0 ⟨0, hj⟩ true)))
          (((hv (ι.map f₁)).hom).app (op (Cube.mk m)) ((F.map f₀).app (op (Cube.mk m)) x)) =
        ((v (ι.obj ξ) ≫ 𝟙 (G.obj (ι.obj ξ))).app (op (Cube.mk m)))
          ((F.map (f₀ ≫ ι.map f₁)).app (op (Cube.mk m)) x)
      rw [Category.comp_id, F.map_comp]
      have hface : Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 0 ⟨0, hj⟩ true) =
          Cube.face m (Fin.last m) true := by
        have hj0 : (⟨0, hj⟩ : Fin 1) = 0 := Fin.ext rfl
        rw [hj0, Cube.sumHom_id_face]; rfl
      rw [hface]
      exact congr_app_apply (hv (ι.map f₁)).hom_d₁ (op (Cube.mk m))
        ((F.map f₀).app (op (Cube.mk m)) x) }

private noncomputable def buildStrictifyTowerFrom1 {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (v : ∀ L : C, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : C} (f : L ⟶ M), Homotopy (v L ≫ G.map f) (F.map f ≫ v M))
    (m₀ : Nat) : StrictifyTower ι (F := F) (G := G) (m₀ + 1) :=
  Nat.rec (motive := fun r => StrictifyTower ι (F := F) (G := G) (r + 1))
    (buildStrictifyTower1 ι v hv)
    (fun r prev =>
      let stepHom : ∀ {ξ₀ ξₙ : S}, CobarChain S (r + 2) ξ₀ ξₙ →
          (F.obj (ι.obj ξ₀) ⟶ (iterPathSpace (r + 2)).obj (G.obj (ι.obj ξₙ))) :=
        fun {ξ₀ ξₙ} ch =>
          let bdryNat : F.obj (ι.obj ξ₀) ⟶ IterBoundary (r + 1) (G.obj (ι.obj ξₙ)) :=
            { app := fun m => TypeCat.ofHom fun x =>
                cobarBdryObj
                  (fun {k} hk {ξₖ} idx' => (prev.hom_le hk idx'.chain).app (op (Cube.mk m.unop.dim))
                    ((F.map idx'.hom₀).app (op (Cube.mk m.unop.dim)) x))
                  (fun {s} hs {ξ} idx' i => prev.cobar_false hs x idx' i)
                  (fun {s} hs {ξ} idx' i => prev.cobar_true hs x idx' i)
                  ⟨ξ₀, 𝟙 (ι.obj ξ₀), ch⟩
              naturality := fun m₁ m₂ φ => by
                rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩
                ext x i ε
                dsimp only [types_comp_apply, TypeCat.Fun.toFun_apply,
                  TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, unop_op, Cube.mk_dim]
                dsimp only [cobarBdryObj]
                cases ε with
                | true =>
                  rw [cobarFaceAt_true, cobarFaceAt_true]
                  let idx' :=
                    (⟨ξ₀, 𝟙 (ι.obj ξ₀), ch⟩ : CobarIndex ι (ι.obj ξ₀) (r + 2) ξₙ).composeAt i
                  have h1 := ConcreteCategory.congr_hom ((F.map idx'.hom₀).naturality φ) x
                  have h2 := ConcreteCategory.congr_hom
                    ((prev.hom_le (le_refl (r + 1)) idx'.chain).naturality φ)
                    ((F.map idx'.hom₀).app (op (Cube.mk d₁)) x)
                  exact (congrArg _ h1).trans h2
                | false =>
                  rw [cobarFaceAt_false, cobarFaceAt_false]; dsimp only [evalCutIndex]
                  let ci := cutIndexOf (⟨ξ₀, 𝟙 (ι.obj ξ₀), ch⟩ :
                    CobarIndex ι (ι.obj ξ₀) (r + 2) ξₙ) i.val (Nat.le_of_lt i.isLt)
                  have h1 := ConcreteCategory.congr_hom ((F.map ci.idx.hom₀).naturality φ) x
                  have h2 := ConcreteCategory.congr_hom
                    ((prev.hom_le (fin_val_le i) ci.idx.chain).naturality φ)
                    ((F.map ci.idx.hom₀).app (op (Cube.mk d₁)) x)
                  have h3 := ConcreteCategory.congr_hom
                    ((G.map (ι.map ci.tailHom)).naturality
                      (op (Cube.sumHom φ.unop (𝟙 (Cube.mk i.val)))))
                    ((prev.hom_le (fin_val_le i) ci.idx.chain).app (op (Cube.mk d₁))
                      ((F.map ci.idx.hom₀).app (op (Cube.mk d₁)) x))
                  rw [map_comp_op,
                    sumHom_cobarDropLast_comm φ.unop (fin_val_le i), ← map_comp_op]
                  refine congrArg ((G.obj (ι.obj ξₙ)).map _) ?_
                  exact (congrArg ((G.map (ι.map ci.tailHom)).app _)
                    ((congrArg _ h1).trans h2)).trans h3 }
          bdryNat ≫ (exists_section_iterBoundary r (G.obj (ι.obj ξₙ))).choose
      have hstepFace : ∀ {L : C} {m : Nat} (x : (F.obj L).obj (op (Cube.mk m)))
          {ξₙ : S} (idx : CobarIndex ι L (r + 2) ξₙ) (j : Fin (r + 2)) (ε : Bool),
          (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face (r + 1) j ε)))
            ((stepHom idx.chain).app (op (Cube.mk m)) ((F.map idx.hom₀).app (op (Cube.mk m)) x)) =
          cobarFaceAt (fun {k} hk {ξₖ} idx' =>
            (prev.hom_le hk idx'.chain).app (op (Cube.mk m))
              ((F.map idx'.hom₀).app (op (Cube.mk m)) x)) idx j ε := by
        intro L m x ξₙ idx j ε
        let y := (F.map idx.hom₀).app (op (Cube.mk m)) x
        let b₀ : IterBoundaryObj m (r + 1) (G.obj (ι.obj ξₙ)) :=
          cobarBdryObj
            (fun {k} hk {ξₖ} idx' => (prev.hom_le hk idx'.chain).app (op (Cube.mk m))
              ((F.map idx'.hom₀).app (op (Cube.mk m)) y))
            (fun {s} hs {ξ} idx' i => prev.cobar_false hs y idx' i)
            (fun {s} hs {ξ} idx' i => prev.cobar_true hs y idx' i)
            ⟨idx.start, 𝟙 (ι.obj idx.start), idx.chain⟩
        have hb := congrArg (fun z : IterBoundaryObj m (r + 1) (G.obj (ι.obj ξₙ)) => z.face j ε)
          (congr_app_apply (exists_section_iterBoundary r (G.obj (ι.obj ξₙ))).choose_spec
            (op (Cube.mk m)) b₀)
        refine hb.trans ?_
        change b₀.face j ε = _
        dsimp only [b₀, cobarBdryObj]
        cases ε with
        | true =>
          rw [cobarFaceAt_true, cobarFaceAt_true]
          let idx' := (⟨idx.start, 𝟙 (ι.obj idx.start), idx.chain⟩ :
            CobarIndex ι (ι.obj idx.start) (r + 2) ξₙ).composeAt j
          have hcomp : idx.composeAt j = ⟨idx'.start, idx.hom₀ ≫ idx'.hom₀, idx'.chain⟩ := by
            rw [← precomp_mk, ← precomp_composeAt, precomp_mk, Category.comp_id]
          rw [hcomp]; dsimp only [y]; rw [F.map_comp]; rfl
        | false =>
          dsimp only [cobarFaceAt, evalCutIndex, cutIndexOf, y]; rw [F.map_id]; rfl
      let hom_le : ∀ {k : Nat}, k ≤ r + 2 → ∀ {ξ₀ ξₖ : S}, CobarChain S k ξ₀ ξₖ →
          (F.obj (ι.obj ξ₀) ⟶ (iterPathSpace k).obj (G.obj (ι.obj ξₖ))) :=
        fun {k} hk {ξ₀ ξₖ} ch =>
          if hlt : k ≤ r + 1 then prev.hom_le hlt ch
          else by
            have heq : k = r + 2 := by omega
            subst heq
            exact stepHom ch
      { hom_le := hom_le
        cobar_false := fun {s} hs {L m} x {ξ} idx j => by
          have hprev : (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
              (hom_le (le_trans hk (by omega)) idx'.chain).app (op (Cube.mk m))
                ((F.map idx'.hom₀).app (op (Cube.mk m)) x)) =
              (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
                (prev.hom_le (by omega) idx'.chain).app (op (Cube.mk m))
                  ((F.map idx'.hom₀).app (op (Cube.mk m)) x)) := by
            funext k hk ξₖ idx'
            have hlt : k ≤ r + 1 := by omega
            dsimp only [hom_le]
            simp only [hlt, ↓reduceDIte]
          rw [hprev]
          dsimp only [hom_le]
          by_cases hlt : s + 1 ≤ r + 1
          · simp only [hlt, ↓reduceDIte]
            exact prev.cobar_false hlt x idx j
          · have hsr : s = r + 1 := by omega
            subst hsr
            simp only [hlt, ↓reduceDIte]
            exact hstepFace x idx j false
        cobar_true := fun {s} hs {L m} x {ξ} idx j => by
          have hprev : (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
              (hom_le (le_trans hk (by omega)) idx'.chain).app (op (Cube.mk m))
                ((F.map idx'.hom₀).app (op (Cube.mk m)) x)) =
              (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
                (prev.hom_le (by omega) idx'.chain).app (op (Cube.mk m))
                  ((F.map idx'.hom₀).app (op (Cube.mk m)) x)) := by
            funext k hk ξₖ idx'
            have hlt : k ≤ r + 1 := by omega
            dsimp only [hom_le]
            simp only [hlt, ↓reduceDIte]
          rw [hprev]
          dsimp only [hom_le]
          by_cases hlt : s + 1 ≤ r + 1
          · simp only [hlt, ↓reduceDIte]
            exact prev.cobar_true hlt x idx j
          · have hsr : s = r + 1 := by omega
            subst hsr
            simp only [hlt, ↓reduceDIte]
            exact hstepFace x idx j true })
    m₀

private noncomputable def buildStrictifyTower {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (v : ∀ L : C, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : C} (f : L ⟶ M), Homotopy (v L ≫ G.map f) (F.map f ≫ v M)) :
    ∀ n : Nat, StrictifyTower ι (F := F) (G := G) n
  | 0 => buildStrictifyTower0 ι v
  | m + 1 => buildStrictifyTowerFrom1 ι v hv m

private lemma buildStrictifyTower_agree {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (v : ∀ L : C, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : C} (f : L ⟶ M), Homotopy (v L ≫ G.map f) (F.map f ≫ v M))
    {k n : Nat} (hk : k ≤ n) {ξ₀ ξₖ : S} (ch : CobarChain S k ξ₀ ξₖ) :
    (buildStrictifyTower ι v hv n).hom_le hk ch =
      (buildStrictifyTower ι v hv k).hom_le (le_refl k) ch := by
  induction n with
  | zero => obtain rfl : k = 0 := (by omega); rfl
  | succ n' ih =>
    rcases n' with _ | r
    · by_cases hlt : k ≤ 0
      · obtain rfl : k = 0 := (by omega)
        cases ch; rfl
      · obtain rfl : k = 1 := (by omega); rfl
    · by_cases hlt : k ≤ r + 1
      · change (if h : k ≤ r + 1 then
          (buildStrictifyTowerFrom1 ι v hv r).hom_le h ch else _) = _
        simp only [hlt, ↓reduceDIte]; exact ih hlt
      · obtain rfl : k = r + 2 := (by omega); rfl

/-- Canonical strict natural transformation `F ⟶ (cobar ι).obj G` constructed from a
homotopy-coherent family `v : ∀ L, F.obj L ⟶ G.obj L` into a levelwise Kan `0`-type diagram `G`. -/
noncomputable def cobarStrictifyMap {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (v : ∀ L : C, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : C} (f : L ⟶ M), Homotopy (v L ≫ G.map f) (F.map f ≫ v M)) :
    F ⟶ (cobar ι).obj G where
  app L :=
    { app := fun m => TypeCat.ofHom fun x =>
        { val := fun {n ξₙ} idx =>
            ((buildStrictifyTower ι v hv n).hom_le (le_refl n) idx.chain).app
              (op (Cube.mk m.unop.dim))
              ((F.map idx.hom₀).app (op (Cube.mk m.unop.dim)) x)
          face_false := fun {r ξₙ} idx j => by
            rcases m with ⟨⟨d⟩⟩
            dsimp only [unop_op, Cube.mk_dim]
            have h := (buildStrictifyTower ι v hv (r + 1)).cobar_false (le_refl (r + 1)) x idx j
            rw [cobarFaceAt_false] at h
            dsimp only [evalCutIndex, cutIndexOf] at h
            let c := idx.chain.cut j.val (Nat.le_of_lt j.isLt)
            rw [h, buildStrictifyTower_agree ι v hv (by omega : j.val ≤ r + 1) c.init]
          face_true := fun {r ξₙ} idx j => by
            rcases m with ⟨⟨d⟩⟩
            dsimp only [unop_op, Cube.mk_dim]
            have h := (buildStrictifyTower ι v hv (r + 1)).cobar_true (le_refl (r + 1)) x idx j
            rw [cobarFaceAt_true] at h
            rw [h, buildStrictifyTower_agree ι v hv (Nat.le_succ r) (idx.composeAt j).chain] }
      naturality := fun m₁ m₂ φ => by
        rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩
        ext x n ξₙ idx
        change ((buildStrictifyTower ι v hv n).hom_le (le_refl n) idx.chain).app (op (Cube.mk d₂))
            ((F.map idx.hom₀).app (op (Cube.mk d₂)) ((F.obj L).map φ x)) =
          (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk n))))
            (((buildStrictifyTower ι v hv n).hom_le (le_refl n) idx.chain).app (op (Cube.mk d₁))
              ((F.map idx.hom₀).app (op (Cube.mk d₁)) x))
        have h1 := ConcreteCategory.congr_hom ((F.map idx.hom₀).naturality φ) x
        have h2 := ConcreteCategory.congr_hom
          (((buildStrictifyTower ι v hv n).hom_le (le_refl n) idx.chain).naturality φ)
          ((F.map idx.hom₀).app (op (Cube.mk d₁)) x)
        exact (congrArg _ h1).trans h2 }
  naturality {L M} g := by
    ext m x n ξₙ idx
    rcases m with ⟨⟨d⟩⟩
    change ((buildStrictifyTower ι v hv n).hom_le (le_refl n) idx.chain).app (op (Cube.mk d))
        ((F.map idx.hom₀).app (op (Cube.mk d)) ((F.map g).app (op (Cube.mk d)) x)) =
      ((buildStrictifyTower ι v hv n).hom_le (le_refl n) idx.chain).app (op (Cube.mk d))
        ((F.map (g ≫ idx.hom₀)).app (op (Cube.mk d)) x)
    rw [F.map_comp]; rfl

/-- Site evaluation of `cobarStrictifyMap ι v hv` at `ι.obj ξ` recovers `v (ι.obj ξ)` strictly. -/
@[simp]
theorem cobarStrictifyMap_siteEval {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (v : ∀ L : C, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : C} (f : L ⟶ M), Homotopy (v L ≫ G.map f) (F.map f ≫ v M)) (ξ : S) :
    (cobarStrictifyMap ι v hv).app (ι.obj ξ) ≫ cobarSiteEval ι G ξ = v (ι.obj ξ) := by
  ext m x
  rcases m with ⟨⟨d⟩⟩
  change ((v (ι.obj ξ) ≫ 𝟙 (G.obj (ι.obj ξ))).app (op (Cube.mk d)))
      ((F.map (𝟙 (ι.obj ξ))).app (op (Cube.mk d)) x) =
    (v (ι.obj ξ)).app (op (Cube.mk d)) x
  rw [Category.comp_id, F.map_id]
  rfl

end CubeSet

end CategoryTheory
