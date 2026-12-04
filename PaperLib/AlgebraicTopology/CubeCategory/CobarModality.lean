module

public import PaperLib.AlgebraicTopology.CubeCategory.CobarStrictify
public import Mathlib.CategoryTheory.NatIso

/-!
# Cobar Homotopy Coherence, Modality Idempotence, and Constant Diagrams

This module proves that `cobarStrictifyMap` is levelwise homotopic to `v L ≫ (cobarUnit ι G).app L`,
establishes `PresheafHomotopy` uniqueness for natural transformations into `(cobar ι).obj G`,
proves that `(cobar ι).obj G` is `ι`-cobar modal when `ι` is full and essentially surjective,
deduces strictification into arbitrary modal Kan homotopy `0`-types, and proves that `cobarUnit`
is a natural isomorphism on constant diagrams `E ⋙ CubeSet.const`.

## Main declarations

* `CategoryTheory.CubeSet.cobarStrictifyMapHomotopy`, `CategoryTheory.CubeSet.cobar_strictify`:
  levelwise homotopy `v L ≫ (cobarUnit ι G).app L ≃ (cobarStrictifyMap ι v hv).app L` and
  existential strictification theorem.
* `CategoryTheory.CubeSet.cobarPresheafHomotopyOfSiteEval`,
  `CategoryTheory.CubeSet.cobarEvalCobarUnitHomotopy`,
  `CategoryTheory.CubeSet.isCobarModal_cobar`,
  `CategoryTheory.CubeSet.strictify_into_modal`,
  `CategoryTheory.CubeSet.presheafHomotopyOfStrictRetraction`:
  presheaf-homotopy uniqueness, levelwise homotopy equivalence of `cobarUnit`, modality of
  `(cobar ι).obj G`, and strictification into modal diagrams.
* `CategoryTheory.CubeSet.constPresheafCobarIso`,
  `CategoryTheory.CubeSet.constPresheafCobarIso_hom`,
  `CategoryTheory.CubeSet.constPresheafCobarIso_inv_app`,
  `CategoryTheory.CubeSet.isCobarModal_constPresheaf`,
  `CategoryTheory.CubeSet.presheafHomotopyIntoConstPresheaf`:
  natural isomorphism `E ⋙ const ≅ (cobar ι).obj (E ⋙ const)` and modality of constant diagrams.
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
    X.map (op (𝟙 c)) x = x := ConcreteCategory.congr_hom (X.map_id (op c)) x
private lemma map_comp_op {X : CubeSet.{u}} {a b c : Cube} (f : a ⟶ b) (g : b ⟶ c)
    (x : X.obj (op c)) : X.map (op f) (X.map (op g) x) = X.map (op (f ≫ g)) x := by
  rw [← Functor.map_comp_apply]; rfl
private lemma map_eqToHom_cancel {Y : CubeSet.{u}} {a b : Nat} (h : a = b)
    (y : Y.obj (op (Cube.mk a))) :
    Y.map (op (eqToHom (congrArg Cube.mk h)))
      (Y.map (op (eqToHom (congrArg Cube.mk h.symm))) y) = y := by
  subst h; simp only [eqToHom_refl]; rw [map_id_op, map_id_op]

/-! ### 1. Shifted Cobar Boundaries and Homotopy Builders -/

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
    (ch : CobarChain S (r + 2) ξ₀ ξₙ) (i : Fin (r + 1)) : (ch.contractAt i).comp = ch.comp := by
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
    exact congrArg (fun g => CobarChain.cons g tl) (Category.assoc f₁ f₂ f₃).symm
  | succ q' ih =>
    rcases i with ⟨_ | i', hi⟩
    · rcases j with ⟨_ | j', hj⟩
      · rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
        exact congrArg (fun g => CobarChain.cons g tl) (Category.assoc f₁ f₂ f₃).symm
      · rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩; rfl
    · rcases j with ⟨_ | j', hj⟩
      · exfalso; exact Nat.not_lt_zero i' (Fin.le_def.mp hij)
      · rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
        let i₀ : Fin (q' + 1) := ⟨i', Nat.lt_of_succ_lt_succ hi⟩
        let j₀ : Fin (q' + 1) := ⟨j', Nat.lt_of_succ_lt_succ hj⟩
        have hj_succ : (⟨j' + 1, hj⟩ : Fin (q' + 2)).succ = j₀.succ.succ := Fin.ext rfl
        have hi_eq : (⟨i' + 1, hi⟩ : Fin (q' + 2)) = i₀.succ := Fin.ext rfl
        have hic_eq : (⟨i' + 1, hi⟩ : Fin (q' + 2)).castSucc = i₀.castSucc.succ := Fin.ext rfl
        have hj_eq : (⟨j' + 1, hj⟩ : Fin (q' + 2)) = j₀.succ := Fin.ext rfl
        rw [hj_succ, hic_eq, hi_eq, hj_eq, contractAt_cons_succ f₁, contractAt_cons_succ f₁,
          contractAt_cons_succ f₁, contractAt_cons_succ f₁]
        exact congrArg (CobarChain.cons f₁)
          (ih (.cons f₂ (.cons f₃ tl)) (Nat.le_of_succ_le_succ (Fin.le_def.mp hij)))
private lemma composeAt_succ_eq {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {r : Nat} {ξ₀ ξₙ : S} (f₀ : L ⟶ ι.obj ξ₀)
    (ch : CobarChain S (r + 2) ξ₀ ξₙ) (k : Fin (r + 1)) :
    (CobarIndex.mk ξ₀ f₀ ch).composeAt k.succ = ⟨ξ₀, f₀, ch.contractAt k⟩ := by
  rcases k with ⟨kv, hkv⟩; rcases ch with _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩; rfl
private lemma contractAt_zero {S : Type u} [SmallCategory S] {r : Nat} {ξ₀ ξ₁ ξ₂ ξₙ : S}
    (f₁ : ξ₀ ⟶ ξ₁) (f₂ : ξ₁ ⟶ ξ₂) (tl : CobarChain S r ξ₂ ξₙ) (hk : 0 < r + 1) :
    (CobarChain.cons f₁ (.cons f₂ tl)).contractAt ⟨0, hk⟩ = .cons (f₁ ≫ f₂) tl := by cases r <;> rfl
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
      have hj_succ : (⟨j + 1, hk₂⟩ : Fin (q' + 2)).succ = j'.succ.succ := Fin.ext rfl
      have hi_eq : (⟨i + 1, hk₁⟩ : Fin (q' + 2)) = i'.succ := Fin.ext rfl
      have hic_eq : (⟨i + 1, hk₁⟩ : Fin (q' + 2)).castSucc = i'.castSucc.succ := Fin.ext rfl
      have hj_eq : (⟨j + 1, hk₂⟩ : Fin (q' + 2)) = j'.succ := Fin.ext rfl
      rw [hj_succ, hic_eq, hi_eq, hj_eq, composeAt_succ_eq, composeAt_succ_eq,
        composeAt_succ_eq, composeAt_succ_eq]
      exact congrArg (CobarIndex.mk ξ₀ f₀)
        (contractAt_contractAt ch (Nat.le_of_succ_le_succ (Fin.le_def.mp hk)))
private lemma contractAt_cut_le {S : Type u} [SmallCategory S] {r : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S (r + 2) ξ₀ ξₙ) (j : Fin (r + 1)) {d : Nat} (hd : d ≤ j.val) :
    (ch.contractAt j).cut d (by omega) = ch.cut d (by omega) := by
  induction d generalizing r ξ₀ with
  | zero =>
    rw [cut_zero, cut_zero]; exact congrArg (CobarCut.mk ξ₀ (.nil ξ₀)) (contractAt_comp ch j)
  | succ d ih =>
    rcases j with ⟨_ | j', hj⟩; · simp at hd
    rcases r with _ | r'; · omega
    rcases ch with _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩
    exact congrArg (fun c : CobarCut S d _ ξₙ => (⟨c.mid, .cons f₁ c.init, c.tailHom⟩ :
      CobarCut S (d + 1) _ ξₙ))
        (ih (.cons f₂ tl) ⟨j', Nat.lt_of_succ_lt_succ hj⟩ (Nat.le_of_succ_le_succ hd))
private lemma contractAt_cut_gt {S : Type u} [SmallCategory S] {q : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S (q + 3) ξ₀ ξₙ) (i j : Nat) (hij : i ≤ j) (hj : j < q + 1) :
    (ch.contractAt ⟨i, by omega⟩).cut (j + 1) (by omega) =
      let c := ch.cut (j + 2) (by omega); ⟨c.mid, c.init.contractAt ⟨i, by omega⟩, c.tailHom⟩ := by
  induction i generalizing q j ξ₀ with
  | zero =>
    rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
    rcases j with _ | j'; · rfl
    rcases q with _ | q'; · omega
    rfl
  | succ i' ih =>
    rcases j with _ | j'; · omega
    rcases q with _ | q'; · omega
    rcases ch with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
    let sub : CobarChain S (q' + 3) _ ξₙ := .cons f₂ (.cons f₃ tl)
    let c' := sub.cut (j' + 2) (by omega)
    change (let c := (sub.contractAt ⟨i', by omega⟩).cut (j' + 1) (by omega)
      (⟨c.mid, .cons f₁ c.init, c.tailHom⟩ : CobarCut S (j' + 2) _ ξₙ)) =
      ⟨c'.mid, (CobarChain.cons f₁ c'.init).contractAt (⟨i', by omega⟩ : Fin (j' + 1)).succ,
        c'.tailHom⟩
    rw [contractAt_cons_succ f₁ c'.init ⟨i', by omega⟩, ih (q := q') sub j' (by omega) (by omega)]
private structure CutIndex {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) (L : C) (d : Nat) (ξₙ : S) : Type u where
  mid : S
  idx : CobarIndex ι L d mid
  tailHom : mid ⟶ ξₙ
private def cutIndexOf {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {n : Nat} {ξₙ : S} (idx : CobarIndex ι L n ξₙ) (d : Nat) (hd : d ≤ n) :
    CutIndex ι L d ξₙ :=
  let c := idx.chain.cut d hd; ⟨c.mid, ⟨idx.start, idx.hom₀, c.init⟩, c.tailHom⟩
private lemma cutIndexOf_cutIndexOf {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {n : Nat} {ξₙ : S} (idx : CobarIndex ι L n ξₙ) {d₁ d₂ : Nat}
    (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ n) :
    cutIndexOf idx d₁ (le_trans hd₁ hd₂) =
      let c₂ := cutIndexOf idx d₂ hd₂; let c₁ := cutIndexOf c₂.idx d₁ hd₁
      ⟨c₁.mid, c₁.idx, c₁.tailHom ≫ c₂.tailHom⟩ := by
  dsimp only [cutIndexOf]; rw [cut_cut_eq idx.chain hd₁ hd₂]
private lemma cutIndexOf_composeAt_gt {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {q : Nat} {ξₙ : S} (idx : CobarIndex ι L (q + 2) ξₙ)
    {k₁ k₂ : Fin (q + 1)} (hk : k₁ ≤ k₂) :
    cutIndexOf (idx.composeAt k₂.succ) k₁.val (by omega) = cutIndexOf idx k₁.val (by omega) := by
  rcases idx with ⟨ξ₀, f₀, ch⟩; rw [composeAt_succ_eq f₀ ch k₂]; dsimp only [cutIndexOf]
  rw [contractAt_cut_le ch k₂ (Fin.le_def.mp hk)]
private lemma cutIndexOf_composeAt_lt {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {q : Nat} {ξₙ : S} (idx : CobarIndex ι L (q + 2) ξₙ)
    {k₁ k₂ : Fin (q + 1)} (hk : k₁ ≤ k₂) :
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
    {ι : S ⥤ C} {L M : C} {r : Nat} {ξₙ : S} (g : L ⟶ M) (idx : CobarIndex ι M (r + 1) ξₙ)
    (i : Fin (r + 1)) : (idx.precomp g).composeAt i = (idx.composeAt i).precomp g := by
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
        Fin.natAdd m₂ ⟨bv, lt_of_lt_of_le hbv hd⟩ :=
      Fin.ext (by simp only [Fin.val_natAdd]; exact hbv_eq)
    have hj₂ : j = Fin.natAdd m₂ ⟨bv, hbv⟩ :=
      Fin.ext (by simp only [Fin.val_natAdd]; exact hbv_eq)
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
    (ci : CutIndex ι L d ξₙ) : (G.obj (ι.obj ξₙ)).obj (op (Cube.mk (m + r))) :=
  (G.obj (ι.obj ξₙ)).map (op (cobarDropLast (Nat.add_le_add_left hd m)))
    ((G.map (ι.map ci.tailHom)).app (op (Cube.mk (m + d))) (val_d ci.idx))
private def cobarFaceAt {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {L : C} {m r : Nat}
    (val_le : ∀ {k : Nat}, k ≤ r → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
      (G.obj (ι.obj ξₖ)).obj (op (Cube.mk (m + k))))
    {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) (i : Fin (r + 1)) (ε : Bool) :
    (G.obj (ι.obj ξₙ)).obj (op (Cube.mk (m + r))) :=
  if ε then val_le (le_refl r) (idx.composeAt i)
  else evalCutIndex (fin_val_le i) (val_le (fin_val_le i))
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
    cobarFaceAt val_le idx i false = evalCutIndex (fin_val_le i) (val_le (fin_val_le i))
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
    {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) : IterBoundaryObj m r (G.obj (ι.obj ξₙ)) where
  face i ε := cobarFaceAt val_le idx i ε
  compat {q} hr k₁ k₂ hk ε₁ ε₂ := by
    subst hr; simp only [faceCast_rfl]
    rw [show (⟨k₂.val + 1, by omega⟩ : Fin (q + 2)) = k₂.succ from Fin.ext rfl,
      show (⟨k₁.val, by omega⟩ : Fin (q + 2)) = k₁.castSucc from Fin.ext rfl]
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
        rw [map_comp_op, face_cobarDropLast_of_ge k₂ true (Fin.le_def.mp hk) (fin_val_le k₁)]
    | false =>
      cases ε₁ with
      | true =>
        rw [cobarFaceAt_false, cobarFaceAt_true,
          hfalse (le_refl (q + 1)) (idx.composeAt k₁.castSucc) k₂,
          cobarFaceAt_false, cutIndexOf_composeAt_lt idx hk]
        let ci := cutIndexOf idx (k₂.val + 1) (by omega); dsimp only [evalCutIndex, Fin.val_succ]
        rw [map_comp_op, face_cobarDropLast_of_lt k₁ true (by omega : k₁.val < k₂.val + 1)
          (by omega : k₂.val + 1 ≤ q + 1), ← map_comp_op]
        refine congrArg ((G.obj (ι.obj ξₙ)).map _) ?_
        have hnat := ConcreteCategory.congr_hom ((G.map (ι.map ci.tailHom)).naturality
          (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face k₂.val ⟨k₁.val, by omega⟩ true))))
            (val_le (by omega) ci.idx)
        refine hnat.symm.trans (congrArg ((G.map (ι.map ci.tailHom)).app _) ?_)
        exact (htrue (by omega) ci.idx ⟨k₁.val, by omega⟩).trans (cobarFaceAt_true _ _ _)
      | false =>
        rw [cobarFaceAt_false, cobarFaceAt_false]
        dsimp only [evalCutIndex, Fin.val_succ, Fin.val_castSucc]
        let ci := cutIndexOf idx (k₂.val + 1) (by omega)
        conv_lhs => rw [map_comp_op, face_cobarDropLast_of_lt k₁ false
          (by omega : k₁.val < k₂.val + 1) (by omega : k₂.val + 1 ≤ q + 1), ← map_comp_op]
        conv_rhs => rw [map_comp_op,
          face_cobarDropLast_of_ge k₂ false (Fin.le_def.mp hk) (fin_val_le k₁)]
        have hnat₁ := ConcreteCategory.congr_hom ((G.map (ι.map ci.tailHom)).naturality
          (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face k₂.val ⟨k₁.val, by omega⟩ false))))
            (val_le (by omega) ci.idx)
        change (G.obj (ι.obj ξₙ)).map _ (((G.map (ι.map ci.tailHom)).app _ ≫
          (G.obj (ι.obj ξₙ)).map _) _) = _; rw [← hnat₁]
        change (G.obj (ι.obj ξₙ)).map _ ((G.map (ι.map ci.tailHom)).app _
          ((G.obj (ι.obj ci.mid)).map _ (val_le _ ci.idx))) = _
        rw [hfalse (by omega : k₂.val + 1 ≤ q + 1) ci.idx ⟨k₁.val, by omega⟩, cobarFaceAt_false]
        dsimp only [evalCutIndex]; let c₁ := cutIndexOf ci.idx k₁.val (by omega)
        have hnat₂ := ConcreteCategory.congr_hom ((G.map (ι.map ci.tailHom)).naturality
          (op (cobarDropLast (Nat.add_le_add_left (by omega : k₁.val ≤ k₂.val) m))))
            ((G.map (ι.map c₁.tailHom)).app (op (Cube.mk (m + k₁.val))) (val_le (by omega) c₁.idx))
        change (G.obj (ι.obj ξₙ)).map _ (((G.obj (ι.obj ci.mid)).map _ ≫
          (G.map (ι.map ci.tailHom)).app _) _) = _; rw [hnat₂]
        change (G.obj (ι.obj ξₙ)).map _ ((G.obj (ι.obj ξₙ)).map _
          ((G.map (ι.map c₁.tailHom) ≫ G.map (ι.map ci.tailHom)).app _ _)) = _
        rw [map_comp_op, cobarDropLast_comp, ← G.map_comp, ← ι.map_comp]
        change evalCutIndex (fin_val_le k₁) (val_le (by omega))
          ⟨c₁.mid, c₁.idx, c₁.tailHom ≫ ci.tailHom⟩ =
            evalCutIndex (fin_val_le k₁) (val_le (by omega)) (cutIndexOf idx k₁.val (by omega))
        rw [cutIndexOf_cutIndexOf idx (by omega : k₁.val ≤ k₂.val + 1) (by omega)]

private def toIterPath {Y : CubeSet.{u}} {m k : Nat}
    (y : Y.obj (op (Cube.mk ((m + 1) + k)))) : Y.obj (op (Cube.mk (m + (k + 1)))) :=
  Y.map (op (eqToHom (congrArg Cube.mk (by omega : m + (k + 1) = (m + 1) + k)))) y

private def fromIterPath {Y : CubeSet.{u}} {m k : Nat}
    (z : Y.obj (op (Cube.mk (m + (k + 1))))) : Y.obj (op (Cube.mk ((m + 1) + k))) :=
  Y.map (op (eqToHom (congrArg Cube.mk (by omega : (m + 1) + k = m + (k + 1))))) z

private lemma outer_face_toIterPath {Y : CubeSet.{u}} {m k : Nat} (ε : Bool)
    (y : Y.obj (op (Cube.mk ((m + 1) + k)))) :
    Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face k 0 ε))) (toIterPath y) =
      Y.map (op (Cube.sumHom (Cube.face m (Fin.last m) ε) (𝟙 (Cube.mk k)))) y := by
  dsimp only [toIterPath]; rw [map_comp_op]
  refine congrArg (fun φ => Y.map (op φ) y) ?_
  have h1 := Cube.sumHom_face_id m k (Fin.last m) ε
  have h2 := Cube.sumHom_id_face m k 0 ε
  have hidx : (Fin.natAdd m (0 : Fin (k + 1))) = ⟨(Fin.last m).val, by omega⟩ :=
    Fin.ext (by simp)
  rw [h2, hidx, ← h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma outer_face_fromIterPath {Y : CubeSet.{u}} {m k : Nat} (ε : Bool)
    (z : Y.obj (op (Cube.mk (m + (k + 1))))) :
    Y.map (op (Cube.sumHom (Cube.face m (Fin.last m) ε) (𝟙 (Cube.mk k)))) (fromIterPath z) =
      Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face k 0 ε))) z := by
  have h := outer_face_toIterPath ε (fromIterPath z)
  dsimp only [toIterPath, fromIterPath] at h
  rw [map_eqToHom_cancel (by omega : m + (k + 1) = (m + 1) + k)] at h
  exact h.symm

private lemma comp_eqToHom_toFun {N M l : Nat} (h : N = M) (f : Cube.mk l ⟶ Cube.mk N)
    (z : Fin M) :
    (f ≫ eqToHom (congrArg Cube.mk h)).toFun z = f.toFun ⟨z.val, by subst h; exact z.isLt⟩ := by
  subst h; simp
private lemma eqToHom_comp_toFun {N M r : Nat} (h : N = M) (f : Cube.mk M ⟶ Cube.mk r)
    (z : Fin r) :
    (eqToHom (congrArg Cube.mk h) ≫ f).toFun z =
      Sum.map (fun w : Fin M => (⟨w.val, by subst h; exact w.isLt⟩ : Fin N)) id (f.toFun z) := by
  subst h; simp only [eqToHom_refl, Category.id_comp]; cases f.toFun z <;> rfl
private lemma sumHom_id_face_eqToHom {a b N : Nat} (hN : a + b = N) (i : Fin (b + 1))
    (j : Fin (N + 1)) (hj : j.val = a + i.val) (ε : Bool) :
    Cube.sumHom (𝟙 (Cube.mk a)) (Cube.face b i ε) ≫
        eqToHom (congrArg Cube.mk (by omega : a + (b + 1) = N + 1)) =
      eqToHom (congrArg Cube.mk hN) ≫ Cube.face N j ε := by
  subst hN; have hj' : j = Fin.natAdd a i := Fin.ext (by simp [hj])
  rw [hj', Cube.sumHom_id_face]; simp
private lemma inner_face_toIterPath {Y : CubeSet.{u}} {m s : Nat} (j : Fin (s + 1)) (ε : Bool)
    (y : Y.obj (op (Cube.mk ((m + 1) + (s + 1))))) :
    Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face (s + 1) j.succ ε))) (toIterPath y) =
      toIterPath (Y.map (op (Cube.sumHom (𝟙 (Cube.mk (m + 1))) (Cube.face s j ε))) y) := by
  dsimp only [toIterPath]; rw [map_comp_op, map_comp_op]
  refine congrArg (fun φ => Y.map (op φ) y) ?_; rw [Cube.sumHom_id_face (m + 1) s j ε]
  exact sumHom_id_face_eqToHom (by omega : m + (s + 1) = (m + 1) + s) j.succ
    (Fin.natAdd (m + 1) j) (by simp only [Fin.val_natAdd, Fin.val_succ]; omega) ε
private lemma inner_face_fromIterPath {Y : CubeSet.{u}} {m s : Nat} (j : Fin (s + 1)) (ε : Bool)
    (z : Y.obj (op (Cube.mk (m + (s + 2))))) :
    Y.map (op (Cube.sumHom (𝟙 (Cube.mk (m + 1))) (Cube.face s j ε))) (fromIterPath z) =
      fromIterPath (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face (s + 1) j.succ ε))) z) := by
  have h := inner_face_toIterPath j ε (fromIterPath z)
  dsimp only [toIterPath, fromIterPath] at h ⊢
  rw [map_eqToHom_cancel (by omega : m + (s + 2) = (m + 1) + (s + 1))] at h; rw [h]
  exact (map_eqToHom_cancel (by omega : (m + 1) + s = m + (s + 1)) _).symm
private lemma fromIterPath_naturality {Y : CubeSet.{u}} {m₁ m₂ k : Nat}
    (φ : Cube.mk m₂ ⟶ Cube.mk m₁) (z : Y.obj (op (Cube.mk (m₁ + (k + 1))))) :
    Y.map (op (Cube.sumHom (Cube.sumHom φ (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk k)))) (fromIterPath z) =
      fromIterPath (Y.map (op (Cube.sumHom φ (𝟙 (Cube.mk (k + 1))))) z) := by
  dsimp only [fromIterPath]; rw [map_comp_op, map_comp_op]
  refine congrArg (fun ψ => Y.map (op ψ) z) ?_
  ext x; dsimp only [unop_op, Cube.mk_dim] at x
  rw [comp_eqToHom_toFun (by dsimp; omega), eqToHom_comp_toFun (by omega)]
  by_cases hx₁ : x.val < m₁
  · have ha : (⟨x.val, by omega⟩ : Fin ((m₁ + 1) + k)) =
        Fin.castAdd k (Fin.castAdd 1 ⟨x.val, hx₁⟩) := Fin.ext rfl
    have hx' : x = Fin.castAdd (k + 1) ⟨x.val, hx₁⟩ := Fin.ext rfl
    conv_lhs => rw [ha, Cube.sumHom_toFun_mk_castAdd, Cube.sumHom_toFun_mk_castAdd]
    conv_rhs => rw [hx', Cube.sumHom_toFun_mk_castAdd]
    cases φ.toFun ⟨x.val, hx₁⟩ <;> rfl
  · by_cases hx₂ : x.val < m₁ + 1
    · have ha : (⟨x.val, by omega⟩ : Fin ((m₁ + 1) + k)) =
          Fin.castAdd k (Fin.natAdd m₁ ⟨0, by omega⟩) :=
        Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
      have hx' : x = Fin.natAdd m₁ ⟨0, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      conv_lhs => rw [ha, Cube.sumHom_toFun_mk_castAdd, Cube.sumHom_toFun_mk_natAdd, Cube.id_toFun]
      conv_rhs => rw [hx', Cube.sumHom_toFun_mk_natAdd, Cube.id_toFun]
      rfl
    · have ha : (⟨x.val, by omega⟩ : Fin ((m₁ + 1) + k)) =
          Fin.natAdd (m₁ + 1) ⟨x.val - (m₁ + 1), by omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      have hx' : x = Fin.natAdd m₁ ⟨x.val - m₁, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      conv_lhs => rw [ha, Cube.sumHom_toFun_mk_natAdd, Cube.id_toFun]
      conv_rhs => rw [hx', Cube.sumHom_toFun_mk_natAdd, Cube.id_toFun]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))

private lemma toIterPath_naturality {Y : CubeSet.{u}} {m₁ m₂ k : Nat}
    (φ : Cube.mk m₂ ⟶ Cube.mk m₁) (y : Y.obj (op (Cube.mk ((m₁ + 1) + k)))) :
    Y.map (op (Cube.sumHom φ (𝟙 (Cube.mk (k + 1))))) (toIterPath y) =
      toIterPath (Y.map (op (Cube.sumHom (Cube.sumHom φ (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk k)))) y) := by
  have h := fromIterPath_naturality φ (toIterPath y)
  dsimp only [toIterPath, fromIterPath] at h ⊢
  rw [map_eqToHom_cancel (by omega : (m₁ + 1) + k = m₁ + (k + 1))] at h
  rw [h, map_eqToHom_cancel (by omega : m₂ + (k + 1) = (m₂ + 1) + k)]

private def mkHomotopyBoundary {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {L : C} {m r : Nat}
    (α β : CobarCell ι G L m)
    (H_le : ∀ {k : Nat}, k ≤ r → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
      (G.obj (ι.obj ξₖ)).obj (op (Cube.mk ((m + 1) + k))))
    (houter_false : ∀ {k : Nat} (hk : k ≤ r) {ξₖ : S} (idx : CobarIndex ι L k ξₖ),
      (G.obj (ι.obj ξₖ)).map (op (Cube.sumHom (Cube.face m (Fin.last m) false) (𝟙 (Cube.mk k))))
        (H_le hk idx) = α.val idx)
    (houter_true : ∀ {k : Nat} (hk : k ≤ r) {ξₖ : S} (idx : CobarIndex ι L k ξₖ),
      (G.obj (ι.obj ξₖ)).map (op (Cube.sumHom (Cube.face m (Fin.last m) true) (𝟙 (Cube.mk k))))
        (H_le hk idx) = β.val idx)
    (hinner_false : ∀ {s : Nat} (hs : s + 1 ≤ r) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ)
      (j : Fin (s + 1)),
      (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk (m + 1))) (Cube.face s j false)))
        (H_le hs idx) =
        cobarFaceAt (m := m + 1) (fun hk => H_le (le_trans hk (by omega))) idx j false)
    (hinner_true : ∀ {s : Nat} (hs : s + 1 ≤ r) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ)
      (j : Fin (s + 1)),
      (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk (m + 1))) (Cube.face s j true)))
        (H_le hs idx) =
        cobarFaceAt (m := m + 1) (fun hk => H_le (le_trans hk (by omega))) idx j true)
    {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) :
    IterBoundaryObj m (r + 1) (G.obj (ι.obj ξₙ)) :=
  let inner := cobarBdryObj (m := m + 1) H_le hinner_false hinner_true idx
  { face := fun p ε =>
      if hp : p.val = 0 then (if ε then β.val idx else α.val idx)
      else toIterPath (inner.face ⟨p.val - 1, by omega⟩ ε)
    compat := fun {q} hr k₁ k₂ hk ε₁ ε₂ => by
      obtain rfl : r = q := by omega
      simp only [faceCast_rfl]
      rcases k₁ with ⟨_ | j₁, hk₁⟩
      · have hpos : ¬ (⟨k₂.val + 1, by omega⟩ : Fin (r + 2)).val = 0 := by simp
        have hk₁0 : (⟨0, hk₁⟩ : Fin (r + 1)) = 0 := Fin.ext rfl
        simp only [hpos, ↓reduceDIte]
        have hk₂eq : (⟨(⟨k₂.val + 1, by omega⟩ : Fin (r + 2)).val - 1, by omega⟩ : Fin (r + 1)) =
            k₂ := Fin.ext (by simp)
        rw [hk₁0, hk₂eq, outer_face_toIterPath]
        dsimp only [inner, cobarBdryObj]
        cases ε₂ with
        | true =>
          rw [cobarFaceAt_true]
          cases ε₁ with
          | true =>
            simp only [↓reduceIte]; rw [houter_true (le_refl r) (idx.composeAt k₂), β.face_true]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [houter_false (le_refl r) (idx.composeAt k₂), α.face_true]
        | false =>
          rw [cobarFaceAt_false]; dsimp only [evalCutIndex]
          let ci := cutIndexOf idx k₂.val (Nat.le_of_lt k₂.isLt)
          rw [map_comp_op,
            sumHom_cobarDropLast_comm (Cube.face m (Fin.last m) ε₁) (fin_val_le k₂),
            ← map_comp_op]
          have hnat := ConcreteCategory.congr_hom
            ((G.map (ι.map ci.tailHom)).naturality
              (op (Cube.sumHom (Cube.face m (Fin.last m) ε₁) (𝟙 (Cube.mk k₂.val)))))
            (H_le (fin_val_le k₂) ci.idx)
          change (G.obj (ι.obj ξₙ)).map _
            (((G.map (ι.map ci.tailHom)).app _ ≫ (G.obj (ι.obj ξₙ)).map _) _) = _
          rw [← hnat]
          cases ε₁ with
          | true =>
            simp only [↓reduceIte]
            change (G.obj (ι.obj ξₙ)).map _ ((G.map (ι.map ci.tailHom)).app _
              ((G.obj (ι.obj ci.mid)).map _ _)) = _
            rw [houter_true _ ci.idx, β.face_false idx k₂]; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            change (G.obj (ι.obj ξₙ)).map _ ((G.map (ι.map ci.tailHom)).app _
              ((G.obj (ι.obj ci.mid)).map _ _)) = _
            rw [houter_false _ ci.idx, α.face_false idx k₂]; rfl
      · rcases k₂ with ⟨_ | j₂, hk₂⟩
        · exfalso; exact Nat.not_lt_zero j₁ (Fin.le_def.mp hk)
        · rcases r with _ | s; · omega
          have hpos2 : ¬ (⟨(j₂ + 1) + 1, by omega⟩ : Fin (s + 3)).val = 0 := by simp
          have hpos1 : ¬ (⟨j₁ + 1, by omega⟩ : Fin (s + 3)).val = 0 := by simp
          simp only [hpos2, hpos1, ↓reduceDIte]
          have hj₁eq : (⟨j₁ + 1, hk₁⟩ : Fin (s + 2)) = (⟨j₁, by omega⟩ : Fin (s + 1)).succ :=
            Fin.ext rfl
          have hj₂eq : (⟨j₂ + 1, hk₂⟩ : Fin (s + 2)) = (⟨j₂, by omega⟩ : Fin (s + 1)).succ :=
            Fin.ext rfl
          have hsub2 :
              (⟨(⟨(j₂ + 1) + 1, by omega⟩ : Fin (s + 3)).val - 1, by omega⟩ : Fin (s + 2)) =
                ⟨j₂ + 1, by omega⟩ := Fin.ext rfl
          have hsub1 :
              (⟨(⟨j₁ + 1, by omega⟩ : Fin (s + 3)).val - 1, by omega⟩ : Fin (s + 2)) =
                ⟨j₁, by omega⟩ := Fin.ext rfl
          rw [hsub2, hsub1, hj₁eq, hj₂eq, inner_face_toIterPath, inner_face_toIterPath]
          have hc := inner.compat rfl ⟨j₁, by omega⟩ ⟨j₂, by omega⟩
            (Nat.le_of_succ_le_succ (Fin.le_def.mp hk)) ε₁ ε₂
          simp only [faceCast_rfl] at hc
          exact congrArg toIterPath hc }

/-! ### 2. Levelwise and Presheaf Homotopies into `(cobar ι).obj G` -/

private def evalZero {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {L : C} {ξ₀ : S} (f₀ : L ⟶ ι.obj ξ₀) :
    ((cobar ι).obj G).obj L ⟶ G.obj (ι.obj ξ₀) :=
  ((cobar ι).obj G).map f₀ ≫ cobarSiteEval ι G ξ₀

private structure SingleHomotopyTower {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} {X : CubeSet.{u}} {L : C}
    (φ ψ : X ⟶ ((cobar ι).obj G).obj L) (n : Nat) : Type u where
  hom_le : ∀ {k : Nat}, k ≤ n → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
    (X ⟶ (iterPathSpace (k + 1)).obj (G.obj (ι.obj ξₖ)))
  outer_false : ∀ {k : Nat} (hk : k ≤ n) {ξₖ : S} (idx : CobarIndex ι L k ξₖ)
    {m : Nat} (x : X.obj (op (Cube.mk m))),
    (G.obj (ι.obj ξₖ)).map (op (Cube.sumHom (Cube.face m (Fin.last m) false) (𝟙 (Cube.mk k))))
      (fromIterPath ((hom_le hk idx).app (op (Cube.mk m)) x)) =
      (φ.app (op (Cube.mk m)) x).val idx
  outer_true : ∀ {k : Nat} (hk : k ≤ n) {ξₖ : S} (idx : CobarIndex ι L k ξₖ)
    {m : Nat} (x : X.obj (op (Cube.mk m))),
    (G.obj (ι.obj ξₖ)).map (op (Cube.sumHom (Cube.face m (Fin.last m) true) (𝟙 (Cube.mk k))))
      (fromIterPath ((hom_le hk idx).app (op (Cube.mk m)) x)) =
      (ψ.app (op (Cube.mk m)) x).val idx
  inner_false : ∀ {s : Nat} (hs : s + 1 ≤ n) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ)
    (j : Fin (s + 1)) {m : Nat} (x : X.obj (op (Cube.mk m))),
    (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk (m + 1))) (Cube.face s j false)))
      (fromIterPath ((hom_le hs idx).app (op (Cube.mk m)) x)) =
      cobarFaceAt (m := m + 1)
        (fun {k} hk {ξₖ} idx' => fromIterPath ((hom_le (le_trans hk (by omega)) idx').app
          (op (Cube.mk m)) x)) idx j false
  inner_true : ∀ {s : Nat} (hs : s + 1 ≤ n) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ)
    (j : Fin (s + 1)) {m : Nat} (x : X.obj (op (Cube.mk m))),
    (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk (m + 1))) (Cube.face s j true)))
      (fromIterPath ((hom_le hs idx).app (op (Cube.mk m)) x)) =
      cobarFaceAt (m := m + 1)
        (fun {k} hk {ξₖ} idx' => fromIterPath ((hom_le (le_trans hk (by omega)) idx').app
          (op (Cube.mk m)) x)) idx j true

private noncomputable def buildSingleHomotopyTower {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    {X : CubeSet.{u}} {L : C} (φ ψ : X ⟶ ((cobar ι).obj G).obj L)
    (K₀ : ∀ {ξ₀ : S} (f₀ : L ⟶ ι.obj ξ₀), Homotopy (φ ≫ evalZero f₀) (ψ ≫ evalZero f₀))
    (n : Nat) : SingleHomotopyTower φ ψ n :=
  Nat.rec (motive := fun m => SingleHomotopyTower φ ψ m)
    { hom_le := fun {k} hk {ξₖ} idx => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        rcases idx with ⟨ξ₀, f₀, _ | _⟩; exact (K₀ f₀).hom
      outer_false := fun {k} hk {ξₖ} idx {m} x => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        rcases idx with ⟨_, f₀, _ | _⟩; rw [outer_face_fromIterPath]
        have hf : Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 0 0 false) =
            Cube.face m (Fin.last m) false := by rw [Cube.sumHom_id_face]; rfl
        rw [hf]
        exact (congr_app_apply (K₀ f₀).hom_d₀ (op (Cube.mk m)) x).trans
          (congrArg (fun g => (φ.app (op (Cube.mk m)) x).val ⟨ξₖ, g, .nil ξₖ⟩)
            (Category.comp_id f₀))
      outer_true := fun {k} hk {ξₖ} idx {m} x => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        rcases idx with ⟨_, f₀, _ | _⟩; rw [outer_face_fromIterPath]
        have hf : Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 0 0 true) =
            Cube.face m (Fin.last m) true := by rw [Cube.sumHom_id_face]; rfl
        rw [hf]
        exact (congr_app_apply (K₀ f₀).hom_d₁ (op (Cube.mk m)) x).trans
          (congrArg (fun g => (ψ.app (op (Cube.mk m)) x).val ⟨ξₖ, g, .nil ξₖ⟩)
            (Category.comp_id f₀))
      inner_false := fun hs => absurd hs (Nat.not_succ_le_zero _)
      inner_true := fun hs => absurd hs (Nat.not_succ_le_zero _) }
    (fun r prev =>
      let stepHom : ∀ {ξₙ : S}, CobarIndex ι L (r + 1) ξₙ →
          (X ⟶ (iterPathSpace (r + 2)).obj (G.obj (ι.obj ξₙ))) := fun {ξₙ} idx =>
        let bdryNat : X ⟶ IterBoundary (r + 1) (G.obj (ι.obj ξₙ)) :=
          { app := fun m => TypeCat.ofHom fun x =>
              mkHomotopyBoundary (φ.app (op (Cube.mk m.unop.dim)) x)
                (ψ.app (op (Cube.mk m.unop.dim)) x)
                (fun {k} hk {ξₖ} idx' => fromIterPath ((prev.hom_le hk idx').app
                  (op (Cube.mk m.unop.dim)) x))
                (fun {k} hk {ξₖ} idx' => prev.outer_false hk idx' x)
                (fun {k} hk {ξₖ} idx' => prev.outer_true hk idx' x)
                (fun {s} hs {ξ} idx' j => prev.inner_false hs idx' j x)
                (fun {s} hs {ξ} idx' j => prev.inner_true hs idx' j x)
                idx
            naturality := fun m₁ m₂ θ => by
              rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩
              ext x p ε; dsimp only [types_comp_apply, TypeCat.Fun.toFun_apply,
                TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, unop_op, Cube.mk_dim]
              dsimp only [mkHomotopyBoundary]
              by_cases hp : p.val = 0
              · simp only [hp, ↓reduceDIte]
                cases ε
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact congrArg (fun c : CobarCell ι G L d₂ => c.val idx)
                    (ConcreteCategory.congr_hom (φ.naturality θ) x)
                · simp only [↓reduceIte]
                  exact congrArg (fun c : CobarCell ι G L d₂ => c.val idx)
                    (ConcreteCategory.congr_hom (ψ.naturality θ) x)
              · simp only [hp, ↓reduceDIte]; rw [toIterPath_naturality]
                refine congrArg toIterPath ?_
                let i' : Fin (r + 1) := ⟨p.val - 1, by omega⟩
                dsimp only [cobarBdryObj]
                cases ε with
                | true =>
                  rw [cobarFaceAt_true, cobarFaceAt_true, fromIterPath_naturality]
                  exact congrArg fromIterPath (ConcreteCategory.congr_hom
                    ((prev.hom_le (le_refl r) (idx.composeAt i')).naturality θ) x)
                | false =>
                  rw [cobarFaceAt_false, cobarFaceAt_false]; dsimp only [evalCutIndex]
                  let ci := cutIndexOf idx i'.val (Nat.le_of_lt i'.isLt)
                  rw [map_comp_op, sumHom_cobarDropLast_comm (Cube.sumHom θ.unop (𝟙 (Cube.mk 1)))
                    (fin_val_le i'), ← map_comp_op]
                  refine congrArg ((G.obj (ι.obj ξₙ)).map _) ?_
                  have hnat := ConcreteCategory.congr_hom
                    ((G.map (ι.map ci.tailHom)).naturality
                      (op (Cube.sumHom (Cube.sumHom θ.unop (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk i'.val)))))
                    (fromIterPath ((prev.hom_le (fin_val_le i') ci.idx).app (op (Cube.mk d₁)) x))
                  refine (congrArg ((G.map (ι.map ci.tailHom)).app _) ?_).trans hnat
                  change _ = (G.obj (ι.obj ci.mid)).map
                    (op (Cube.sumHom (Cube.sumHom θ.unop (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk i'.val))))
                      (fromIterPath ((prev.hom_le (fin_val_le i') ci.idx).app (op (Cube.mk d₁)) x))
                  rw [fromIterPath_naturality]
                  exact congrArg fromIterPath (ConcreteCategory.congr_hom
                    ((prev.hom_le (fin_val_le i') ci.idx).naturality θ) x) }
        bdryNat ≫ (exists_section_iterBoundary r (G.obj (ι.obj ξₙ))).choose
      have hstep : ∀ {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) {m : Nat}
          (x : X.obj (op (Cube.mk m))) (p : Fin (r + 2)) (ε : Bool),
          (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face (r + 1) p ε)))
            ((stepHom idx).app (op (Cube.mk m)) x) =
          (mkHomotopyBoundary (φ.app (op (Cube.mk m)) x) (ψ.app (op (Cube.mk m)) x)
            (fun {k} hk {ξₖ} idx' => fromIterPath ((prev.hom_le hk idx').app (op (Cube.mk m)) x))
            (fun {k} hk {ξₖ} idx' => prev.outer_false hk idx' x)
            (fun {k} hk {ξₖ} idx' => prev.outer_true hk idx' x)
            (fun {s} hs {ξ} idx' j => prev.inner_false hs idx' j x)
            (fun {s} hs {ξ} idx' j => prev.inner_true hs idx' j x) idx).face p ε := by
        intro ξₙ idx m x p ε
        let b₀ := mkHomotopyBoundary (φ.app (op (Cube.mk m)) x) (ψ.app (op (Cube.mk m)) x)
          (fun {k} hk {ξₖ} idx' => fromIterPath ((prev.hom_le hk idx').app (op (Cube.mk m)) x))
          (fun {k} hk {ξₖ} idx' => prev.outer_false hk idx' x)
          (fun {k} hk {ξₖ} idx' => prev.outer_true hk idx' x)
          (fun {s} hs {ξ} idx' j => prev.inner_false hs idx' j x)
          (fun {s} hs {ξ} idx' j => prev.inner_true hs idx' j x) idx
        exact congrArg (fun z : IterBoundaryObj m (r + 1) (G.obj (ι.obj ξₙ)) => z.face p ε)
          (congr_app_apply (exists_section_iterBoundary r (G.obj (ι.obj ξₙ))).choose_spec
            (op (Cube.mk m)) b₀)
      let hom_le : ∀ {k : Nat}, k ≤ r + 1 → ∀ {ξₖ : S}, CobarIndex ι L k ξₖ →
          (X ⟶ (iterPathSpace (k + 1)).obj (G.obj (ι.obj ξₖ))) :=
        fun {k} hk {ξₖ} idx =>
          if hlt : k ≤ r then prev.hom_le hlt idx
          else by obtain rfl : k = r + 1 := (by omega); exact stepHom idx
      { hom_le := hom_le
        outer_false := fun {k} hk {ξₖ} idx {m} x => by
          dsimp only [hom_le]; by_cases hlt : k ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.outer_false hlt idx x
          · obtain rfl : k = r + 1 := by omega
            simp only [hlt, ↓reduceDIte]; rw [outer_face_fromIterPath, hstep idx x 0 false]; rfl
        outer_true := fun {k} hk {ξₖ} idx {m} x => by
          dsimp only [hom_le]; by_cases hlt : k ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.outer_true hlt idx x
          · obtain rfl : k = r + 1 := by omega
            simp only [hlt, ↓reduceDIte]; rw [outer_face_fromIterPath, hstep idx x 0 true]; rfl
        inner_false := fun {s} hs {ξ} idx j {m} x => by
          have hprev : (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
              fromIterPath ((hom_le (le_trans hk (by omega)) idx').app (op (Cube.mk m)) x)) =
              (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
                fromIterPath ((prev.hom_le (by omega) idx').app (op (Cube.mk m)) x)) := by
            funext k hk ξₖ idx'; have hlt : k ≤ r := by omega
            dsimp only [hom_le]; simp only [hlt, ↓reduceDIte]
          rw [hprev]; dsimp only [hom_le]; by_cases hlt : s + 1 ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.inner_false hlt idx j x
          · obtain rfl : r = s := by omega
            simp only [hlt, ↓reduceDIte]; rw [inner_face_fromIterPath, hstep idx x j.succ false]
            dsimp only [mkHomotopyBoundary]; have hpos : ¬ j.succ.val = 0 := by simp
            have hsub : (⟨j.succ.val - 1, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by simp)
            simp only [hpos, ↓reduceDIte]; rw [hsub]; dsimp only [fromIterPath, toIterPath]
            rw [map_eqToHom_cancel (by omega : (m + 1) + r = m + (r + 1))]; rfl
        inner_true := fun {s} hs {ξ} idx j {m} x => by
          have hprev : (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
              fromIterPath ((hom_le (le_trans hk (by omega)) idx').app (op (Cube.mk m)) x)) =
              (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
                fromIterPath ((prev.hom_le (by omega) idx').app (op (Cube.mk m)) x)) := by
            funext k hk ξₖ idx'; have hlt : k ≤ r := by omega
            dsimp only [hom_le]; simp only [hlt, ↓reduceDIte]
          rw [hprev]; dsimp only [hom_le]; by_cases hlt : s + 1 ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.inner_true hlt idx j x
          · obtain rfl : r = s := by omega
            simp only [hlt, ↓reduceDIte]; rw [inner_face_fromIterPath, hstep idx x j.succ true]
            dsimp only [mkHomotopyBoundary]; have hpos : ¬ j.succ.val = 0 := by simp
            have hsub : (⟨j.succ.val - 1, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by simp)
            simp only [hpos, ↓reduceDIte]; rw [hsub]; dsimp only [fromIterPath, toIterPath]
            rw [map_eqToHom_cancel (by omega : (m + 1) + r = m + (r + 1))]; rfl })
    n

private lemma buildSingleHomotopyTower_agree {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    {X : CubeSet.{u}} {L : C} (φ ψ : X ⟶ ((cobar ι).obj G).obj L)
    (K₀ : ∀ {ξ₀ : S} (f₀ : L ⟶ ι.obj ξ₀), Homotopy (φ ≫ evalZero f₀) (ψ ≫ evalZero f₀))
    {k n : Nat} (hk : k ≤ n) {ξₖ : S} (idx : CobarIndex ι L k ξₖ) :
    (buildSingleHomotopyTower φ ψ K₀ n).hom_le hk idx =
      (buildSingleHomotopyTower φ ψ K₀ k).hom_le (le_refl k) idx := by
  induction n with
  | zero => obtain rfl : k = 0 := (by omega); rfl
  | succ r ih =>
    by_cases hlt : k ≤ r
    · change (if h : k ≤ r then (buildSingleHomotopyTower φ ψ K₀ r).hom_le h idx else _) = _
      simp only [hlt, ↓reduceDIte]; exact ih hlt
    · obtain rfl : k = r + 1 := (by omega); rfl

private noncomputable def cobarHomotopyOfZero {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] {ι : S ⥤ C} {G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    {X : CubeSet.{u}} {L : C} (φ ψ : X ⟶ ((cobar ι).obj G).obj L)
    (K₀ : ∀ {ξ₀ : S} (f₀ : L ⟶ ι.obj ξ₀), Homotopy (φ ≫ evalZero f₀) (ψ ≫ evalZero f₀)) :
    Homotopy φ ψ where
  hom :=
    { app := fun m => TypeCat.ofHom fun x =>
        { val := fun {n ξₙ} idx =>
            fromIterPath (((buildSingleHomotopyTower φ ψ K₀ n).hom_le (le_refl n) idx).app
              (op (Cube.mk m.unop.dim)) x)
          face_false := fun {r ξₙ} idx j => by
            rcases m with ⟨⟨d⟩⟩; dsimp only [unop_op, Cube.mk_dim]
            have h := (buildSingleHomotopyTower φ ψ K₀ (r + 1)).inner_false (le_refl (r + 1))
              idx j x
            rw [cobarFaceAt_false] at h; dsimp only [evalCutIndex, cutIndexOf] at h
            let c := idx.chain.cut j.val (Nat.le_of_lt j.isLt)
            rw [h, buildSingleHomotopyTower_agree φ ψ K₀ (by omega : j.val ≤ r + 1)
              ⟨idx.start, idx.hom₀, c.init⟩]
          face_true := fun {r ξₙ} idx j => by
            rcases m with ⟨⟨d⟩⟩; dsimp only [unop_op, Cube.mk_dim]
            have h := (buildSingleHomotopyTower φ ψ K₀ (r + 1)).inner_true (le_refl (r + 1))
              idx j x
            rw [cobarFaceAt_true] at h
            rw [h, buildSingleHomotopyTower_agree φ ψ K₀ (Nat.le_succ r) (idx.composeAt j)] }
      naturality := fun m₁ m₂ θ => by
        rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩; ext x n ξₙ idx
        change fromIterPath (((buildSingleHomotopyTower φ ψ K₀ n).hom_le (le_refl n) idx).app
            (op (Cube.mk d₂)) (X.map θ x)) =
          (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (Cube.sumHom θ.unop (𝟙 (Cube.mk 1)))
            (𝟙 (Cube.mk n)))) (fromIterPath (((buildSingleHomotopyTower φ ψ K₀ n).hom_le
              (le_refl n) idx).app (op (Cube.mk d₁)) x))
        rw [fromIterPath_naturality]; exact congrArg fromIterPath (ConcreteCategory.congr_hom
          (((buildSingleHomotopyTower φ ψ K₀ n).hom_le (le_refl n) idx).naturality θ) x) }
  hom_d₀ := by
    ext m x n ξₙ idx; rcases m with ⟨⟨d⟩⟩
    exact (buildSingleHomotopyTower φ ψ K₀ n).outer_false (le_refl n) idx x
  hom_d₁ := by
    ext m x n ξₙ idx; rcases m with ⟨⟨d⟩⟩
    exact (buildSingleHomotopyTower φ ψ K₀ n).outer_true (le_refl n) idx x

/-- At every object `L : C`, `v L ≫ (cobarUnit ι G).app L` is cubically homotopic to
`(cobarStrictifyMap ι v hv).app L`. -/
noncomputable def cobarStrictifyMapHomotopy {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (v : ∀ L : C, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : C} (f : L ⟶ M), Homotopy (v L ≫ G.map f) (F.map f ≫ v M)) (L : C) :
    Homotopy (v L ≫ (cobarUnit ι G).app L) ((cobarStrictifyMap ι v hv).app L) :=
  cobarHomotopyOfZero (v L ≫ (cobarUnit ι G).app L) ((cobarStrictifyMap ι v hv).app L)
    fun {ξ₀} f₀ => by
      have hL : (v L ≫ (cobarUnit ι G).app L) ≫ evalZero f₀ = v L ≫ G.map f₀ := by
        dsimp only [evalZero]; rw [Category.assoc, ← Category.assoc ((cobarUnit ι G).app L),
          ← (cobarUnit ι G).naturality f₀, Category.assoc, cobarUnit_cobarSiteEval,
          Category.comp_id]
      have hR : (cobarStrictifyMap ι v hv).app L ≫ evalZero f₀ = F.map f₀ ≫ v (ι.obj ξ₀) := by
        dsimp only [evalZero]; rw [← Category.assoc, ← (cobarStrictifyMap ι v hv).naturality f₀,
          Category.assoc, cobarStrictifyMap_siteEval]
      rw [hL, hR]; exact hv f₀

/-- **Cobar Strictification Theorem**: given morphisms `v L : F.obj L ⟶ G.obj L` commuting with
every `f : L ⟶ M` up to cubical homotopy into a levelwise Kan `0`-type diagram `G`, there exists
a strict natural transformation `w : F ⟶ (cobar ι).obj G` such that `v L ≫ (cobarUnit ι G).app L`
is homotopic to `w.app L` for every `L : C`. -/
theorem cobar_strictify {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (v : ∀ L : C, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : C} (f : L ⟶ M), Homotopy (v L ≫ G.map f) (F.map f ≫ v M)) :
    ∃ w : F ⟶ (cobar ι).obj G, (∀ ξ : S, w.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ = v (ι.obj ξ)) ∧
      (∀ L : C, Nonempty (Homotopy (v L ≫ (cobarUnit ι G).app L) (w.app L))) :=
  ⟨cobarStrictifyMap ι v hv, cobarStrictifyMap_siteEval ι v hv,
    fun L => ⟨cobarStrictifyMapHomotopy ι v hv L⟩⟩

private structure PresheafHomotopyTower {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] {ι : S ⥤ C} {F G : C ⥤ CubeSet.{u}}
    (w₁ w₂ : F ⟶ (cobar ι).obj G) (n : Nat) : Type u where
  hom_le : ∀ {k : Nat}, k ≤ n → ∀ {ξ₀ ξₖ : S}, CobarChain S k ξ₀ ξₖ →
    (F.obj (ι.obj ξ₀) ⟶ (iterPathSpace (k + 1)).obj (G.obj (ι.obj ξₖ)))
  outer_false : ∀ {k : Nat} (hk : k ≤ n) {L : C} {m : Nat} (x : (F.obj L).obj (op (Cube.mk m)))
    {ξₖ : S} (idx : CobarIndex ι L k ξₖ),
    (G.obj (ι.obj ξₖ)).map (op (Cube.sumHom (Cube.face m (Fin.last m) false) (𝟙 (Cube.mk k))))
      (fromIterPath ((hom_le hk idx.chain).app (op (Cube.mk m))
        ((F.map idx.hom₀).app (op (Cube.mk m)) x))) =
      ((w₁.app L).app (op (Cube.mk m)) x).val idx
  outer_true : ∀ {k : Nat} (hk : k ≤ n) {L : C} {m : Nat} (x : (F.obj L).obj (op (Cube.mk m)))
    {ξₖ : S} (idx : CobarIndex ι L k ξₖ),
    (G.obj (ι.obj ξₖ)).map (op (Cube.sumHom (Cube.face m (Fin.last m) true) (𝟙 (Cube.mk k))))
      (fromIterPath ((hom_le hk idx.chain).app (op (Cube.mk m))
        ((F.map idx.hom₀).app (op (Cube.mk m)) x))) =
      ((w₂.app L).app (op (Cube.mk m)) x).val idx
  inner_false : ∀ {s : Nat} (hs : s + 1 ≤ n) {L : C} {m : Nat}
    (x : (F.obj L).obj (op (Cube.mk m))) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ) (j : Fin (s + 1)),
    (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk (m + 1))) (Cube.face s j false)))
      (fromIterPath ((hom_le hs idx.chain).app (op (Cube.mk m))
        ((F.map idx.hom₀).app (op (Cube.mk m)) x))) =
      cobarFaceAt (m := m + 1) (fun {k} hk {ξₖ} idx' =>
        fromIterPath ((hom_le (le_trans hk (by omega)) idx'.chain).app (op (Cube.mk m))
          ((F.map idx'.hom₀).app (op (Cube.mk m)) x))) idx j false
  inner_true : ∀ {s : Nat} (hs : s + 1 ≤ n) {L : C} {m : Nat}
    (x : (F.obj L).obj (op (Cube.mk m))) {ξ : S} (idx : CobarIndex ι L (s + 1) ξ) (j : Fin (s + 1)),
    (G.obj (ι.obj ξ)).map (op (Cube.sumHom (𝟙 (Cube.mk (m + 1))) (Cube.face s j true)))
      (fromIterPath ((hom_le hs idx.chain).app (op (Cube.mk m))
        ((F.map idx.hom₀).app (op (Cube.mk m)) x))) =
      cobarFaceAt (m := m + 1) (fun {k} hk {ξₖ} idx' =>
        fromIterPath ((hom_le (le_trans hk (by omega)) idx'.chain).app (op (Cube.mk m))
          ((F.map idx'.hom₀).app (op (Cube.mk m)) x))) idx j true

private noncomputable def buildPresheafHomotopyTower {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] {ι : S ⥤ C} {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (w₁ w₂ : F ⟶ (cobar ι).obj G)
    (K : ∀ ξ : S, Homotopy (w₁.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ)
      (w₂.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ))
    (n : Nat) : PresheafHomotopyTower w₁ w₂ n :=
  Nat.rec (motive := fun m => PresheafHomotopyTower w₁ w₂ m)
    { hom_le := fun {k} hk {ξ₀ ξₖ} ch => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        cases ch; exact (K _).hom
      outer_false := fun {k} hk {L m} x {ξₖ} idx => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        rcases idx with ⟨_, f₀, _ | _⟩; rw [outer_face_fromIterPath]
        have hf : Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 0 0 false) =
            Cube.face m (Fin.last m) false := by rw [Cube.sumHom_id_face]; rfl
        rw [hf]
        have hd := congr_app_apply (K ξₖ).hom_d₀ (op (Cube.mk m))
          ((F.map f₀).app (op (Cube.mk m)) x)
        have hnat := congrArg (fun c : CobarCell ι G (ι.obj ξₖ) m =>
            c.val ⟨ξₖ, 𝟙 (ι.obj ξₖ), .nil ξₖ⟩)
          (congr_app_apply (w₁.naturality f₀) (op (Cube.mk m)) x)
        exact hd.trans (hnat.trans (congrArg
          (fun g => ((w₁.app L).app (op (Cube.mk m)) x).val ⟨ξₖ, g, .nil ξₖ⟩)
          (Category.comp_id f₀)))
      outer_true := fun {k} hk {L m} x {ξₖ} idx => by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        rcases idx with ⟨_, f₀, _ | _⟩; rw [outer_face_fromIterPath]
        have hf : Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 0 0 true) =
            Cube.face m (Fin.last m) true := by rw [Cube.sumHom_id_face]; rfl
        rw [hf]
        have hd := congr_app_apply (K ξₖ).hom_d₁ (op (Cube.mk m))
          ((F.map f₀).app (op (Cube.mk m)) x)
        have hnat := congrArg (fun c : CobarCell ι G (ι.obj ξₖ) m =>
            c.val ⟨ξₖ, 𝟙 (ι.obj ξₖ), .nil ξₖ⟩)
          (congr_app_apply (w₂.naturality f₀) (op (Cube.mk m)) x)
        exact hd.trans (hnat.trans (congrArg
          (fun g => ((w₂.app L).app (op (Cube.mk m)) x).val ⟨ξₖ, g, .nil ξₖ⟩)
          (Category.comp_id f₀)))
      inner_false := fun hs => absurd hs (Nat.not_succ_le_zero _)
      inner_true := fun hs => absurd hs (Nat.not_succ_le_zero _) }
    (fun r prev =>
      let stepHom : ∀ {ξ₀ ξₙ : S}, CobarChain S (r + 1) ξ₀ ξₙ →
          (F.obj (ι.obj ξ₀) ⟶ (iterPathSpace (r + 2)).obj (G.obj (ι.obj ξₙ))) :=
        fun {ξ₀ ξₙ} ch =>
          let bdryNat : F.obj (ι.obj ξ₀) ⟶ IterBoundary (r + 1) (G.obj (ι.obj ξₙ)) :=
            { app := fun m => TypeCat.ofHom fun x =>
                mkHomotopyBoundary
                  ((w₁.app (ι.obj ξ₀)).app (op (Cube.mk m.unop.dim)) x)
                  ((w₂.app (ι.obj ξ₀)).app (op (Cube.mk m.unop.dim)) x)
                  (fun {k} hk {ξₖ} idx' => fromIterPath ((prev.hom_le hk idx'.chain).app
                    (op (Cube.mk m.unop.dim)) ((F.map idx'.hom₀).app (op (Cube.mk m.unop.dim)) x)))
                  (fun {k} hk {ξₖ} idx' => prev.outer_false hk x idx')
                  (fun {k} hk {ξₖ} idx' => prev.outer_true hk x idx')
                  (fun {s} hs {ξ} idx' j => prev.inner_false hs x idx' j)
                  (fun {s} hs {ξ} idx' j => prev.inner_true hs x idx' j)
                  ⟨ξ₀, 𝟙 (ι.obj ξ₀), ch⟩
              naturality := fun m₁ m₂ θ => by
                rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩
                ext x p ε; dsimp only [types_comp_apply, TypeCat.Fun.toFun_apply,
                  TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, unop_op, Cube.mk_dim]
                dsimp only [mkHomotopyBoundary]
                let idx₀ : CobarIndex ι (ι.obj ξ₀) (r + 1) ξₙ := ⟨ξ₀, 𝟙 (ι.obj ξ₀), ch⟩
                by_cases hp : p.val = 0
                · simp only [hp, ↓reduceDIte]
                  cases ε
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact congrArg (fun c : CobarCell ι G (ι.obj ξ₀) d₂ => c.val idx₀)
                      (ConcreteCategory.congr_hom ((w₁.app (ι.obj ξ₀)).naturality θ) x)
                  · simp only [↓reduceIte]
                    exact congrArg (fun c : CobarCell ι G (ι.obj ξ₀) d₂ => c.val idx₀)
                      (ConcreteCategory.congr_hom ((w₂.app (ι.obj ξ₀)).naturality θ) x)
                · simp only [hp, ↓reduceDIte]; rw [toIterPath_naturality]
                  refine congrArg toIterPath ?_
                  let i' : Fin (r + 1) := ⟨p.val - 1, by omega⟩
                  dsimp only [cobarBdryObj]
                  cases ε with
                  | true =>
                    rw [cobarFaceAt_true, cobarFaceAt_true, fromIterPath_naturality]
                    let idx' := idx₀.composeAt i'
                    refine congrArg fromIterPath ?_
                    have h1 := ConcreteCategory.congr_hom ((F.map idx'.hom₀).naturality θ) x
                    have h2 := ConcreteCategory.congr_hom
                      ((prev.hom_le (le_refl r) idx'.chain).naturality θ)
                      ((F.map idx'.hom₀).app (op (Cube.mk d₁)) x)
                    exact (congrArg _ h1).trans h2
                  | false =>
                    rw [cobarFaceAt_false, cobarFaceAt_false]; dsimp only [evalCutIndex]
                    let ci := cutIndexOf idx₀ i'.val (Nat.le_of_lt i'.isLt)
                    rw [map_comp_op, sumHom_cobarDropLast_comm (Cube.sumHom θ.unop (𝟙 (Cube.mk 1)))
                      (fin_val_le i'), ← map_comp_op]
                    refine congrArg ((G.obj (ι.obj ξₙ)).map _) ?_
                    have h1 := ConcreteCategory.congr_hom ((F.map ci.idx.hom₀).naturality θ) x
                    have h2 := ConcreteCategory.congr_hom
                      ((prev.hom_le (fin_val_le i') ci.idx.chain).naturality θ)
                      ((F.map ci.idx.hom₀).app (op (Cube.mk d₁)) x)
                    have h3 := ConcreteCategory.congr_hom
                      ((G.map (ι.map ci.tailHom)).naturality
                        (op (Cube.sumHom (Cube.sumHom θ.unop (𝟙 (Cube.mk 1)))
                          (𝟙 (Cube.mk i'.val)))))
                      (fromIterPath ((prev.hom_le (fin_val_le i') ci.idx.chain).app
                        (op (Cube.mk d₁)) ((F.map ci.idx.hom₀).app (op (Cube.mk d₁)) x)))
                    refine (congrArg ((G.map (ι.map ci.tailHom)).app _) ?_).trans h3
                    change _ = (G.obj (ι.obj ci.mid)).map
                      (op (Cube.sumHom (Cube.sumHom θ.unop (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk i'.val))))
                        (fromIterPath ((prev.hom_le (fin_val_le i') ci.idx.chain).app
                          (op (Cube.mk d₁)) ((F.map ci.idx.hom₀).app (op (Cube.mk d₁)) x)))
                    rw [fromIterPath_naturality]
                    exact congrArg fromIterPath ((congrArg _ h1).trans h2) }
          bdryNat ≫ (exists_section_iterBoundary r (G.obj (ι.obj ξₙ))).choose
      have hstep : ∀ {L : C} {m : Nat} (x : (F.obj L).obj (op (Cube.mk m)))
          {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) (p : Fin (r + 2)) (ε : Bool),
          (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face (r + 1) p ε)))
            ((stepHom idx.chain).app (op (Cube.mk m)) ((F.map idx.hom₀).app (op (Cube.mk m)) x)) =
          (mkHomotopyBoundary ((w₁.app L).app (op (Cube.mk m)) x)
            ((w₂.app L).app (op (Cube.mk m)) x)
            (fun {k} hk {ξₖ} idx' => fromIterPath ((prev.hom_le hk idx'.chain).app (op (Cube.mk m))
              ((F.map idx'.hom₀).app (op (Cube.mk m)) x)))
            (fun {k} hk {ξₖ} idx' => prev.outer_false hk x idx')
            (fun {k} hk {ξₖ} idx' => prev.outer_true hk x idx')
            (fun {s} hs {ξ} idx' j => prev.inner_false hs x idx' j)
            (fun {s} hs {ξ} idx' j => prev.inner_true hs x idx' j) idx).face p ε := by
        intro L m x ξₙ idx p ε
        let y := (F.map idx.hom₀).app (op (Cube.mk m)) x
        let b₀ : IterBoundaryObj m (r + 1) (G.obj (ι.obj ξₙ)) :=
          mkHomotopyBoundary
            ((w₁.app (ι.obj idx.start)).app (op (Cube.mk m)) y)
            ((w₂.app (ι.obj idx.start)).app (op (Cube.mk m)) y)
            (fun {k} hk {ξₖ} idx' => fromIterPath ((prev.hom_le hk idx'.chain).app
              (op (Cube.mk m)) ((F.map idx'.hom₀).app (op (Cube.mk m)) y)))
            (fun {k} hk {ξₖ} idx' => prev.outer_false hk y idx')
            (fun {k} hk {ξₖ} idx' => prev.outer_true hk y idx')
            (fun {s} hs {ξ} idx' j => prev.inner_false hs y idx' j)
            (fun {s} hs {ξ} idx' j => prev.inner_true hs y idx' j)
            ⟨idx.start, 𝟙 (ι.obj idx.start), idx.chain⟩
        have hb := congrArg (fun z : IterBoundaryObj m (r + 1) (G.obj (ι.obj ξₙ)) => z.face p ε)
          (congr_app_apply (exists_section_iterBoundary r (G.obj (ι.obj ξₙ))).choose_spec
            (op (Cube.mk m)) b₀)
        refine hb.trans ?_; change b₀.face p ε = _; dsimp only [b₀, mkHomotopyBoundary]
        by_cases hp : p.val = 0
        · simp only [hp, ↓reduceDIte]
          cases ε
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hnat := congrArg (fun c : CobarCell ι G (ι.obj idx.start) m =>
                c.val ⟨idx.start, 𝟙 _, idx.chain⟩)
              (congr_app_apply (w₁.naturality idx.hom₀) (op (Cube.mk m)) x)
            exact hnat.trans (congrArg
              (fun g => ((w₁.app L).app (op (Cube.mk m)) x).val ⟨idx.start, g, idx.chain⟩)
              (Category.comp_id idx.hom₀))
          · simp only [↓reduceIte]
            have hnat := congrArg (fun c : CobarCell ι G (ι.obj idx.start) m =>
                c.val ⟨idx.start, 𝟙 _, idx.chain⟩)
              (congr_app_apply (w₂.naturality idx.hom₀) (op (Cube.mk m)) x)
            exact hnat.trans (congrArg
              (fun g => ((w₂.app L).app (op (Cube.mk m)) x).val ⟨idx.start, g, idx.chain⟩)
              (Category.comp_id idx.hom₀))
        · simp only [hp, ↓reduceDIte]; refine congrArg toIterPath ?_
          let j : Fin (r + 1) := ⟨p.val - 1, by omega⟩
          dsimp only [cobarBdryObj]
          cases ε with
          | true =>
            rw [cobarFaceAt_true, cobarFaceAt_true]
            let idx' := (⟨idx.start, 𝟙 (ι.obj idx.start), idx.chain⟩ :
              CobarIndex ι (ι.obj idx.start) (r + 1) ξₙ).composeAt j
            have hcomp : idx.composeAt j = ⟨idx'.start, idx.hom₀ ≫ idx'.hom₀, idx'.chain⟩ := by
              rw [← precomp_mk, ← precomp_composeAt, precomp_mk, Category.comp_id]
            rw [hcomp]; dsimp only [y]; rw [F.map_comp]; rfl
          | false =>
            rw [cobarFaceAt_false, cobarFaceAt_false]; dsimp only [evalCutIndex, cutIndexOf, y]
            rw [F.map_id]; rfl
      let hom_le : ∀ {k : Nat}, k ≤ r + 1 → ∀ {ξ₀ ξₖ : S}, CobarChain S k ξ₀ ξₖ →
          (F.obj (ι.obj ξ₀) ⟶ (iterPathSpace (k + 1)).obj (G.obj (ι.obj ξₖ))) :=
        fun {k} hk {ξ₀ ξₖ} ch =>
          if hlt : k ≤ r then prev.hom_le hlt ch
          else by obtain rfl : k = r + 1 := (by omega); exact stepHom ch
      { hom_le := hom_le
        outer_false := fun {k} hk {L m} x {ξₖ} idx => by
          dsimp only [hom_le]; by_cases hlt : k ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.outer_false hlt x idx
          · obtain rfl : k = r + 1 := by omega
            simp only [hlt, ↓reduceDIte]; rw [outer_face_fromIterPath, hstep x idx 0 false]; rfl
        outer_true := fun {k} hk {L m} x {ξₖ} idx => by
          dsimp only [hom_le]; by_cases hlt : k ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.outer_true hlt x idx
          · obtain rfl : k = r + 1 := by omega
            simp only [hlt, ↓reduceDIte]; rw [outer_face_fromIterPath, hstep x idx 0 true]; rfl
        inner_false := fun {s} hs {L m} x {ξ} idx j => by
          have hprev : (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
              fromIterPath ((hom_le (le_trans hk (by omega)) idx'.chain).app (op (Cube.mk m))
                ((F.map idx'.hom₀).app (op (Cube.mk m)) x))) =
              (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
                fromIterPath ((prev.hom_le (by omega) idx'.chain).app (op (Cube.mk m))
                  ((F.map idx'.hom₀).app (op (Cube.mk m)) x))) := by
            funext k hk ξₖ idx'; have hlt : k ≤ r := by omega
            dsimp only [hom_le]; simp only [hlt, ↓reduceDIte]
          rw [hprev]; dsimp only [hom_le]; by_cases hlt : s + 1 ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.inner_false hlt x idx j
          · obtain rfl : r = s := by omega
            simp only [hlt, ↓reduceDIte]; rw [inner_face_fromIterPath, hstep x idx j.succ false]
            dsimp only [mkHomotopyBoundary]; have hpos : ¬ j.succ.val = 0 := by simp
            have hsub : (⟨j.succ.val - 1, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by simp)
            simp only [hpos, ↓reduceDIte]; rw [hsub]; dsimp only [fromIterPath, toIterPath]
            rw [map_eqToHom_cancel (by omega : (m + 1) + r = m + (r + 1))]; rfl
        inner_true := fun {s} hs {L m} x {ξ} idx j => by
          have hprev : (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
              fromIterPath ((hom_le (le_trans hk (by omega)) idx'.chain).app (op (Cube.mk m))
                ((F.map idx'.hom₀).app (op (Cube.mk m)) x))) =
              (fun {k : Nat} (hk : k ≤ s) {ξₖ : S} (idx' : CobarIndex ι L k ξₖ) =>
                fromIterPath ((prev.hom_le (by omega) idx'.chain).app (op (Cube.mk m))
                  ((F.map idx'.hom₀).app (op (Cube.mk m)) x))) := by
            funext k hk ξₖ idx'; have hlt : k ≤ r := by omega
            dsimp only [hom_le]; simp only [hlt, ↓reduceDIte]
          rw [hprev]; dsimp only [hom_le]; by_cases hlt : s + 1 ≤ r
          · simp only [hlt, ↓reduceDIte]; exact prev.inner_true hlt x idx j
          · obtain rfl : r = s := by omega
            simp only [hlt, ↓reduceDIte]; rw [inner_face_fromIterPath, hstep x idx j.succ true]
            dsimp only [mkHomotopyBoundary]; have hpos : ¬ j.succ.val = 0 := by simp
            have hsub : (⟨j.succ.val - 1, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by simp)
            simp only [hpos, ↓reduceDIte]; rw [hsub]; dsimp only [fromIterPath, toIterPath]
            rw [map_eqToHom_cancel (by omega : (m + 1) + r = m + (r + 1))]; rfl })
    n

private lemma buildPresheafHomotopyTower_agree {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] {ι : S ⥤ C} {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (w₁ w₂ : F ⟶ (cobar ι).obj G)
    (K : ∀ ξ : S, Homotopy (w₁.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ)
      (w₂.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ))
    {k n : Nat} (hk : k ≤ n) {ξ₀ ξₖ : S} (ch : CobarChain S k ξ₀ ξₖ) :
    (buildPresheafHomotopyTower w₁ w₂ K n).hom_le hk ch =
      (buildPresheafHomotopyTower w₁ w₂ K k).hom_le (le_refl k) ch := by
  induction n with
  | zero => obtain rfl : k = 0 := (by omega); rfl
  | succ r ih =>
    by_cases hlt : k ≤ r
    · change (if h : k ≤ r then (buildPresheafHomotopyTower w₁ w₂ K r).hom_le h ch else _) = _
      simp only [hlt, ↓reduceDIte]; exact ih hlt
    · obtain rfl : k = r + 1 := (by omega); rfl

private noncomputable def presheafHomotopyHom {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (w₁ w₂ : F ⟶ (cobar ι).obj G)
    (K : ∀ ξ : S, Homotopy (w₁.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ)
      (w₂.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ)) : F ⟶ (cobar ι).obj G ⋙ pathSpace where
  app L :=
    { app := fun m => TypeCat.ofHom fun x =>
      { val := fun {n ξₙ} idx =>
          fromIterPath (((buildPresheafHomotopyTower w₁ w₂ K n).hom_le (le_refl n)
            idx.chain).app (op (Cube.mk m.unop.dim))
              ((F.map idx.hom₀).app (op (Cube.mk m.unop.dim)) x))
        face_false := fun {r ξₙ} idx j => by
          rcases m with ⟨⟨d⟩⟩; dsimp only [unop_op, Cube.mk_dim]
          have h := (buildPresheafHomotopyTower w₁ w₂ K (r + 1)).inner_false (le_refl (r + 1))
            x idx j
          rw [cobarFaceAt_false] at h; dsimp only [evalCutIndex, cutIndexOf] at h
          rw [h, buildPresheafHomotopyTower_agree w₁ w₂ K (by omega : j.val ≤ r + 1)
            (idx.chain.cut j.val (Nat.le_of_lt j.isLt)).init]
        face_true := fun {r ξₙ} idx j => by
          rcases m with ⟨⟨d⟩⟩; dsimp only [unop_op, Cube.mk_dim]
          have h := (buildPresheafHomotopyTower w₁ w₂ K (r + 1)).inner_true (le_refl (r + 1))
            x idx j
          rw [cobarFaceAt_true] at h; rw [h, buildPresheafHomotopyTower_agree w₁ w₂ K
            (Nat.le_succ r) (idx.composeAt j).chain] }
      naturality := fun m₁ m₂ θ => by
        rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩
        ext x; refine CobarCell.ext (funext fun {n} => funext fun {ξₙ} => funext fun idx => ?_)
        change fromIterPath (((buildPresheafHomotopyTower w₁ w₂ K n).hom_le (le_refl n)
            idx.chain).app (op (Cube.mk d₂))
              ((F.map idx.hom₀).app (op (Cube.mk d₂)) ((F.obj L).map θ x))) =
          (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (Cube.sumHom θ.unop (𝟙 (Cube.mk 1)))
            (𝟙 (Cube.mk n)))) (fromIterPath (((buildPresheafHomotopyTower w₁ w₂ K n).hom_le
              (le_refl n) idx.chain).app (op (Cube.mk d₁))
                ((F.map idx.hom₀).app (op (Cube.mk d₁)) x)))
        rw [fromIterPath_naturality]; refine congrArg fromIterPath ?_
        have h1 := ConcreteCategory.congr_hom ((F.map idx.hom₀).naturality θ) x
        have h2 := ConcreteCategory.congr_hom
          (((buildPresheafHomotopyTower w₁ w₂ K n).hom_le (le_refl n) idx.chain).naturality θ)
          ((F.map idx.hom₀).app (op (Cube.mk d₁)) x)
        exact (congrArg _ h1).trans h2 }
  naturality {L M} g := by
    ext m x; rcases m with ⟨⟨d⟩⟩
    refine CobarCell.ext (funext fun {n} => funext fun {ξₙ} => funext fun idx => ?_)
    change fromIterPath (((buildPresheafHomotopyTower w₁ w₂ K n).hom_le (le_refl n)
        idx.chain).app (op (Cube.mk d))
        ((F.map idx.hom₀).app (op (Cube.mk d)) ((F.map g).app (op (Cube.mk d)) x))) =
      fromIterPath (((buildPresheafHomotopyTower w₁ w₂ K n).hom_le (le_refl n)
        idx.chain).app (op (Cube.mk d)) ((F.map (g ≫ idx.hom₀)).app (op (Cube.mk d)) x))
    rw [F.map_comp]; rfl

private lemma presheafHomotopyHom_val {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (w₁ w₂ : F ⟶ (cobar ι).obj G)
    (K : ∀ ξ : S, Homotopy (w₁.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ)
      (w₂.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ))
    (L : C) (d : Nat) (x : (F.obj L).obj (op (Cube.mk d))) {n : Nat} {ξₙ : S}
    (idx : CobarIndex ι L n ξₙ) :
    (((presheafHomotopyHom ι w₁ w₂ K).app L).app (op (Cube.mk d)) x).val idx =
      fromIterPath (((buildPresheafHomotopyTower w₁ w₂ K n).hom_le (le_refl n) idx.chain).app
        (op (Cube.mk d)) ((F.map idx.hom₀).app (op (Cube.mk d)) x)) := rfl

/-- Any two natural transformations `w₁ w₂ : F ⟶ (cobar ι).obj G` into the cobar construction of a
levelwise Kan `0`-type diagram `G` whose site evaluations at `ι.obj ξ` are homotopic admit a
global `PresheafHomotopy w₁ w₂`. -/
noncomputable def cobarPresheafHomotopyOfSiteEval {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (w₁ w₂ : F ⟶ (cobar ι).obj G)
    (K : ∀ ξ : S, Homotopy (w₁.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ)
      (w₂.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ)) :
    PresheafHomotopy w₁ w₂ where
  hom := presheafHomotopyHom ι w₁ w₂ K
  hom_d₀ L := by
    ext m x n ξₙ idx; rcases m with ⟨⟨d⟩⟩
    change (G.obj (ι.obj ξₙ)).map
        (op (Cube.sumHom (Cube.face d (Fin.last d) false) (𝟙 (Cube.mk n))))
        ((((presheafHomotopyHom ι w₁ w₂ K).app L).app (op (Cube.mk d)) x).val idx) =
      ((w₁.app L).app (op (Cube.mk d)) x).val idx
    rw [presheafHomotopyHom_val]
    exact (buildPresheafHomotopyTower w₁ w₂ K n).outer_false (le_refl n) x idx
  hom_d₁ L := by
    ext m x n ξₙ idx; rcases m with ⟨⟨d⟩⟩
    change (G.obj (ι.obj ξₙ)).map
        (op (Cube.sumHom (Cube.face d (Fin.last d) true) (𝟙 (Cube.mk n))))
        ((((presheafHomotopyHom ι w₁ w₂ K).app L).app (op (Cube.mk d)) x).val idx) =
      ((w₂.app L).app (op (Cube.mk d)) x).val idx
    rw [presheafHomotopyHom_val]
    exact (buildPresheafHomotopyTower w₁ w₂ K n).outer_true (le_refl n) x idx

/-! ### 3. Cobar Modality Idempotence, Modal Strictification, and Constant Diagrams -/

/-- Levelwise homotopy `cobarEval ι G L ≫ (cobarUnit ι G).app L ≃ 𝟙 (((cobar ι).obj G).obj L)`
when `ι` is full and essentially surjective and `G` is levelwise a Kan homotopy `0`-type. -/
noncomputable def cobarEvalCobarUnitHomotopy {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) [ι.Full] [ι.EssSurj]
    (G : C ⥤ CubeSet.{u}) [∀ M, IsHSet (G.obj M)] (L : C) :
    Homotopy (cobarEval ι G L ≫ (cobarUnit ι G).app L) (𝟙 (((cobar ι).obj G).obj L)) :=
  cobarHomotopyOfZero (cobarEval ι G L ≫ (cobarUnit ι G).app L) (𝟙 (((cobar ι).obj G).obj L))
    fun {ξ₀} f₀ =>
      let eL := ι.objObjPreimageIso L
      let g : ι.objPreimage L ⟶ ξ₀ := ι.preimage (eL.hom ≫ f₀)
      { hom :=
          { app := fun m => TypeCat.ofHom fun α =>
              α.val ⟨ι.objPreimage L, eL.inv, .cons g (.nil ξ₀)⟩
            naturality := fun _ _ _ => rfl }
        hom_d₀ := by
          ext m α; rcases m with ⟨⟨d⟩⟩
          change (G.obj (ι.obj ξ₀)).map (op (Cube.face d (Fin.last d) false))
              (α.val ⟨ι.objPreimage L, eL.inv, .cons g (.nil ξ₀)⟩) =
            ((cobarEval ι G L ≫ (cobarUnit ι G).app L ≫ evalZero f₀).app (op (Cube.mk d))) α
          have hunit : (cobarUnit ι G).app L ≫ evalZero f₀ = G.map f₀ := by
            dsimp only [evalZero]
            rw [← Category.assoc, ← (cobarUnit ι G).naturality f₀, Category.assoc,
              cobarUnit_cobarSiteEval, Category.comp_id]
          have hface : Cube.face d (Fin.last d) false =
              Cube.sumHom (𝟙 (Cube.mk d)) (Cube.face 0 0 false) := by rw [Cube.sumHom_id_face]; rfl
          rw [hunit, hface, α.face_false ⟨ι.objPreimage L, eL.inv, .cons g (.nil ξ₀)⟩ 0]
          change (G.obj (ι.obj ξ₀)).map (op (cobarDropLast (le_refl d)))
              ((G.map (ι.map (g ≫ 𝟙 _))).app (op (Cube.mk d))
                (α.val ⟨ι.objPreimage L, eL.inv, .nil _⟩)) =
            (G.map f₀).app (op (Cube.mk d))
              ((G.map eL.hom).app (op (Cube.mk d))
                (α.val ⟨ι.objPreimage L, eL.inv ≫ 𝟙 _, .nil _⟩))
          rw [Category.comp_id, Category.comp_id, cobarDropLast_rfl, map_id_op, ι.map_preimage]
          change ((G.map (eL.hom ≫ f₀)).app (op (Cube.mk d))) _ =
            ((G.map eL.hom ≫ G.map f₀).app (op (Cube.mk d))) _
          rw [G.map_comp]
        hom_d₁ := by
          ext m α; rcases m with ⟨⟨d⟩⟩
          change (G.obj (ι.obj ξ₀)).map (op (Cube.face d (Fin.last d) true))
              (α.val ⟨ι.objPreimage L, eL.inv, .cons g (.nil ξ₀)⟩) =
            α.val ⟨ξ₀, f₀ ≫ 𝟙 (ι.obj ξ₀), .nil ξ₀⟩
          have hface : Cube.face d (Fin.last d) true =
              Cube.sumHom (𝟙 (Cube.mk d)) (Cube.face 0 0 true) := by rw [Cube.sumHom_id_face]; rfl
          rw [hface, α.face_true ⟨ι.objPreimage L, eL.inv, .cons g (.nil ξ₀)⟩ 0]
          have h0 : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
          rw [h0, composeAt_zero, ι.map_preimage, Iso.inv_hom_id_assoc, Category.comp_id] }

/-- When `ι` is full and essentially surjective and `G` is levelwise a Kan homotopy `0`-type,
`(cobar ι).obj G` is `ι`-cobar modal (`IsCobarModal ι ((cobar ι).obj G)`). -/
theorem isCobarModal_cobar {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) [ι.Full] [ι.EssSurj] (G : C ⥤ CubeSet.{u})
    [∀ M, IsKan (G.obj M)] [∀ M, IsHSet (G.obj M)] :
    IsCobarModal ι ((cobar ι).obj G) := by
  let DC := (cobar ι).obj G
  let u : ∀ L : C, ((cobar ι).obj DC).obj L ⟶ G.obj L :=
    fun L => cobarEval ι DC L ≫ cobarEval ι G L
  have hu : ∀ {L M : C} (f : L ⟶ M),
      Homotopy (u L ≫ G.map f) (((cobar ι).obj DC).map f ≫ u M) := fun {L M} f => by
    have H₁ := (cobarEvalNaturalityHomotopy ι G f).whiskerLeft (cobarEval ι DC L)
    have H₂ := (cobarEvalNaturalityHomotopy ι DC f).whiskerRight (cobarEval ι G M)
    rw [← Category.assoc] at H₁; rw [Category.assoc] at H₂; exact H₁.trans H₂
  let r : (cobar ι).obj DC ⟶ DC := cobarStrictifyMap ι u hu
  have Hleft : PresheafHomotopy (cobarUnit ι DC ≫ r) (𝟙 DC) :=
    cobarPresheafHomotopyOfSiteEval ι (cobarUnit ι DC ≫ r) (𝟙 DC) fun ξ => by
      have hlhs : (cobarUnit ι DC ≫ r).app (ι.obj ξ) ≫ cobarSiteEval ι G ξ =
          cobarEval ι G (ι.obj ξ) := by
        change (cobarUnit ι DC).app (ι.obj ξ) ≫ (r.app (ι.obj ξ) ≫ cobarSiteEval ι G ξ) = _
        rw [cobarStrictifyMap_siteEval]; dsimp only [u]
        rw [← Category.assoc, cobarUnit_cobarEval, Category.id_comp]
      rw [hlhs, NatTrans.id_app, Category.id_comp]
      simpa [Category.assoc, cobarUnit_cobarSiteEval] using
        (cobarEvalCobarUnitHomotopy ι G (ι.obj ξ)).whiskerRight (cobarSiteEval ι G ξ)
  have Hright : PresheafHomotopy (r ≫ cobarUnit ι DC) (𝟙 ((cobar ι).obj DC)) :=
    cobarPresheafHomotopyOfSiteEval ι (r ≫ cobarUnit ι DC) (𝟙 ((cobar ι).obj DC)) fun ξ => by
      have hlhs : (r ≫ cobarUnit ι DC).app (ι.obj ξ) ≫ cobarSiteEval ι DC ξ = r.app (ι.obj ξ) := by
        change r.app (ι.obj ξ) ≫ ((cobarUnit ι DC).app (ι.obj ξ) ≫ cobarSiteEval ι DC ξ) = _
        rw [cobarUnit_cobarSiteEval, Category.comp_id]
      rw [hlhs, NatTrans.id_app, Category.id_comp]
      have Ha : Homotopy (cobarEval ι DC (ι.obj ξ) ≫ (cobarUnit ι DC ≫ r).app (ι.obj ξ))
          (r.app (ι.obj ξ)) := by
        simpa [Category.assoc] using
          (cobarEvalCobarUnitHomotopy ι DC (ι.obj ξ)).whiskerRight (r.app (ι.obj ξ))
      have Hb : Homotopy (cobarEval ι DC (ι.obj ξ) ≫ (cobarUnit ι DC ≫ r).app (ι.obj ξ))
          (cobarEval ι DC (ι.obj ξ)) := by
        simpa using (Hleft.levelHomotopy (ι.obj ξ)).whiskerLeft (cobarEval ι DC (ι.obj ξ))
      have Hc : Homotopy (cobarEval ι DC (ι.obj ξ)) (cobarSiteEval ι DC ξ) := by
        simpa [Category.assoc, cobarUnit_cobarSiteEval] using
          (cobarEvalCobarUnitHomotopy ι DC (ι.obj ξ)).whiskerRight (cobarSiteEval ι DC ξ)
      exact (Ha.symm.trans Hb).trans Hc
  exact ⟨r, ⟨Hleft⟩, ⟨Hright⟩⟩

/-- Strictify a homotopy-coherent family `v : ∀ L, F.obj L ⟶ G.obj L` directly into any
`ι`-cobar modal Kan homotopy `0`-type diagram `G`. -/
theorem strictify_into_modal {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsKan (G.obj M)] [∀ M, IsHSet (G.obj M)]
    (hG : IsCobarModal ι G) (v : ∀ L : C, F.obj L ⟶ G.obj L)
    (hv : ∀ {L M : C} (f : L ⟶ M), Homotopy (v L ≫ G.map f) (F.map f ≫ v M)) :
    ∃ w : F ⟶ G, ∀ L : C, Nonempty (Homotopy (v L) (w.app L)) := by
  obtain ⟨r, ⟨Hr⟩, _⟩ := hG; refine ⟨cobarStrictifyMap ι v hv ≫ r, fun L => ⟨?_⟩⟩
  have H₁ : Homotopy (v L) (v L ≫ (cobarUnit ι G).app L ≫ r.app L) := by
    simpa [Category.assoc] using (Hr.levelHomotopy L).symm.whiskerLeft (v L)
  exact H₁.trans (by
    simpa [Category.assoc] using (cobarStrictifyMapHomotopy ι v hv L).whiskerRight (r.app L))

/-- Whenever `cobarUnit ι G` admits a strict natural retraction `r` (`cobarUnit ι G ≫ r = 𝟙 G`),
any two levelwise homotopic natural transformations `w₁ w₂ : F ⟶ G` admit a global
`PresheafHomotopy w₁ w₂`. -/
noncomputable def presheafHomotopyOfStrictRetraction {S : Type u} [SmallCategory S]
    {C : Type v} [Category.{u} C] (ι : S ⥤ C) {F G : C ⥤ CubeSet.{u}} [∀ M, IsHSet (G.obj M)]
    (r : (cobar ι).obj G ⟶ G) (hr : cobarUnit ι G ≫ r = 𝟙 G)
    (w₁ w₂ : F ⟶ G) (K : ∀ L : C, Homotopy (w₁.app L) (w₂.app L)) :
    PresheafHomotopy w₁ w₂ := by
  have H := (cobarPresheafHomotopyOfSiteEval ι (w₁ ≫ cobarUnit ι G) (w₂ ≫ cobarUnit ι G)
    fun ξ => by
      simpa [Category.assoc, cobarUnit_cobarSiteEval] using K (ι.obj ξ)).whiskerRight r
  simpa [Category.assoc, hr] using H

/-- When `ι : S ⥤ C` is full and essentially surjective, the unit `cobarUnit ι (E ⋙ const)` is a
natural isomorphism `E ⋙ const ≅ (cobar ι).obj (E ⋙ const)` for every `E : C ⥤ Type u`. -/
noncomputable def constPresheafCobarIso {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) [ι.Full] [ι.EssSurj] (E : C ⥤ Type u) :
    (E ⋙ const) ≅ (cobar ι).obj (E ⋙ const) :=
  let G : C ⥤ CubeSet.{u} := E ⋙ const
  have hinv : ∀ L : C, cobarEval ι G L ≫ (cobarUnit ι G).app L = 𝟙 (((cobar ι).obj G).obj L) := by
    intro L; ext m α n ξₙ idx; rcases m with ⟨⟨d⟩⟩
    have hstepA : ∀ {k : Nat} {ξₖ : S} (idx' : CobarIndex ι L k ξₖ),
        α.val idx' = E.map (ι.map idx'.chain.comp)
          (α.val ⟨idx'.start, idx'.hom₀, .nil idx'.start⟩) := fun {k ξₖ} idx' => by
      rcases k with _ | s
      · rcases idx' with ⟨_, f₀, _ | _⟩
        have hnil : (CobarChain.nil ξₖ).comp = 𝟙 ξₖ := rfl
        rw [hnil, ι.map_id, E.map_id]; rfl
      · rcases idx' with ⟨ξ₀, f₀, _ | ⟨f, tl⟩⟩; exact α.face_false ⟨ξ₀, f₀, .cons f tl⟩ 0
    have hstepB : ∀ {ξ₀ ξ₁ : S} (f₀ : L ⟶ ι.obj ξ₀) (g : ξ₀ ⟶ ξ₁),
        α.val ⟨ξ₁, f₀ ≫ ι.map g, .nil ξ₁⟩ = E.map (ι.map g) (α.val ⟨ξ₀, f₀, .nil ξ₀⟩) :=
      fun f₀ g => by
        have ht := α.face_true ⟨_, f₀, .cons g (.nil _)⟩ ⟨0, Nat.zero_lt_one⟩
        have hf := α.face_false ⟨_, f₀, .cons g (.nil _)⟩ ⟨0, Nat.zero_lt_one⟩
        rw [composeAt_zero] at ht
        change α.val ⟨_, f₀, .cons g (.nil _)⟩ = α.val ⟨_, f₀ ≫ ι.map g, .nil _⟩ at ht
        change α.val ⟨_, f₀, .cons g (.nil _)⟩ =
          E.map (ι.map (g ≫ 𝟙 _)) (α.val ⟨_, f₀, .nil _⟩) at hf
        rw [← ht, hf, Category.comp_id]
    let eL := ι.objObjPreimageIso L
    let g : ι.objPreimage L ⟶ idx.start := ι.preimage (eL.hom ≫ idx.hom₀)
    change E.map (idx.hom₀ ≫ ι.map idx.chain.comp)
        (E.map eL.hom (α.val ⟨ι.objPreimage L, eL.inv ≫ 𝟙 _, .nil _⟩)) = α.val idx
    rw [Category.comp_id, show E.map (idx.hom₀ ≫ ι.map idx.chain.comp)
        (E.map eL.hom (α.val ⟨ι.objPreimage L, eL.inv, .nil _⟩)) =
      E.map (ι.map idx.chain.comp)
        (E.map (eL.hom ≫ idx.hom₀) (α.val ⟨ι.objPreimage L, eL.inv, .nil _⟩)) by
      rw [← types_comp_apply (E.map eL.hom), ← E.map_comp, ← Category.assoc, E.map_comp,
        types_comp_apply], ← ι.map_preimage (eL.hom ≫ idx.hom₀), ← hstepB eL.inv g]
    have hg : eL.inv ≫ ι.map g = idx.hom₀ := by
      dsimp only [g]; rw [ι.map_preimage, Iso.inv_hom_id_assoc]
    rw [hg, ← hstepA idx]
  { hom := cobarUnit ι G
    inv := { app := fun L => cobarEval ι G L
             naturality := fun {L M} f => by
               calc ((cobar ι).obj G).map f ≫ cobarEval ι G M
                   = (cobarEval ι G L ≫ (cobarUnit ι G).app L) ≫
                       ((cobar ι).obj G).map f ≫ cobarEval ι G M := by rw [hinv L, Category.id_comp]
                 _ = cobarEval ι G L ≫ ((cobarUnit ι G).app L ≫ ((cobar ι).obj G).map f) ≫
                       cobarEval ι G M := by simp only [Category.assoc]
                 _ = cobarEval ι G L ≫ G.map f ≫ ((cobarUnit ι G).app M ≫ cobarEval ι G M) := by
                       rw [← (cobarUnit ι G).naturality f, Category.assoc]
                 _ = cobarEval ι G L ≫ G.map f := by rw [cobarUnit_cobarEval, Category.comp_id] }
    hom_inv_id := NatTrans.ext (funext fun L => cobarUnit_cobarEval ι G L)
    inv_hom_id := NatTrans.ext (funext hinv) }

/-- Forward direction of `constPresheafCobarIso` is `cobarUnit ι (E ⋙ const)`. -/
@[simp] theorem constPresheafCobarIso_hom {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) [ι.Full] [ι.EssSurj] (E : C ⥤ Type u) :
    (constPresheafCobarIso ι E).hom = cobarUnit ι (E ⋙ const) := by rfl

/-- Component at `L` of `(constPresheafCobarIso ι E).inv` is `cobarEval ι (E ⋙ const) L`. -/
@[simp] theorem constPresheafCobarIso_inv_app {S : Type u} [SmallCategory S] {C : Type v}
    [Category.{u} C] (ι : S ⥤ C) [ι.Full] [ι.EssSurj] (E : C ⥤ Type u) (L : C) :
    (constPresheafCobarIso ι E).inv.app L = cobarEval ι (E ⋙ const) L := by rfl

/-- Every constant cubical diagram `E ⋙ const` is `ι`-cobar modal when `ι` is full and essentially
surjective. -/
theorem isCobarModal_constPresheaf {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) [ι.Full] [ι.EssSurj] (E : C ⥤ Type u) : IsCobarModal ι (E ⋙ const) :=
  ⟨(constPresheafCobarIso ι E).inv, ⟨PresheafHomotopy.ofEq (constPresheafCobarIso ι E).hom_inv_id⟩,
    ⟨PresheafHomotopy.ofEq (constPresheafCobarIso ι E).inv_hom_id⟩⟩

/-- Any two levelwise homotopic natural transformations `w₁ w₂ : F ⟶ E ⋙ const` into a constant
cubical diagram admit a global `PresheafHomotopy w₁ w₂` when `ι` is full and essentially
surjective. -/
noncomputable def presheafHomotopyIntoConstPresheaf {S : Type u} [SmallCategory S]
    {C : Type v} [Category.{u} C] (ι : S ⥤ C) [ι.Full] [ι.EssSurj]
    {F : C ⥤ CubeSet.{u}} {E : C ⥤ Type u} (w₁ w₂ : F ⟶ E ⋙ const)
    (K : ∀ L : C, Homotopy (w₁.app L) (w₂.app L)) : PresheafHomotopy w₁ w₂ :=
  have : ∀ M : C, IsHSet ((E ⋙ const).obj M) := fun M => instIsHSetConst (E.obj M)
  presheafHomotopyOfStrictRetraction ι (constPresheafCobarIso ι E).inv
    (constPresheafCobarIso ι E).hom_inv_id w₁ w₂ K

end CubeSet
end CategoryTheory
