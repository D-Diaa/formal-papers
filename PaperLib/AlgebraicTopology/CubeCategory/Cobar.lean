module

public import PaperLib.AlgebraicTopology.CubeCategory.PathGroupoid
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Site-Indexed Cobar Modality and Presheaf Homotopies

This module constructs the site-indexed cobar endofunctor `CategoryTheory.CubeSet.cobar` on
cubical diagrams `C ⥤ CubeSet.{u}` along any functor `ι : S ⥤ C` from a small category `S`,
together with its natural unit `cobarUnit`, site and levelwise evaluations `cobarSiteEval` and
`cobarEval`, natural diagram homotopies `PresheafHomotopy`, and the cobar modality predicate
`IsCobarModal`.

## Main declarations

* `CategoryTheory.CubeSet.CobarChain`, `CategoryTheory.CubeSet.CobarCut`,
  `CategoryTheory.CubeSet.CobarIndex`, `CategoryTheory.CubeSet.CobarCell`:
  composable site chains, chain cuts and contractions, cobar indices, and cobar cells.
* `CategoryTheory.CubeSet.cobar`, `CategoryTheory.CubeSet.cobarUnit`,
  `CategoryTheory.CubeSet.cobarSiteEval`, `CategoryTheory.CubeSet.cobarEval`:
  the site-indexed cobar endofunctor, its natural unit, and levelwise evaluations.
* `CategoryTheory.CubeSet.PresheafHomotopy`, `CategoryTheory.CubeSet.IsCobarModal`:
  natural homotopies of cubical diagrams and cobar-modal diagrams.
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

private lemma sumHom_id_zero {d₁ d₂ : Nat} (ψ : Cube.mk d₂ ⟶ Cube.mk d₁) :
    Cube.sumHom ψ (𝟙 (Cube.mk 0)) = ψ := by
  ext j
  have hj : Fin.castAdd 0 j = j := Fin.ext rfl
  rw [← hj, Cube.sumHom_toFun_mk_castAdd, hj]
  cases ψ.toFun j with
  | inl k => exact congrArg Sum.inl (Fin.ext rfl)
  | inr b => rfl

/-! ### 1. Composable Site Chains, Cuts, Contractions, and Cube Tail Projections -/

/-- A composable chain of `n` morphisms `ξ₀ ⟶ ξ₁ ⟶ ⋯ ⟶ ξₙ` in a small category `S`. -/
inductive CobarChain (S : Type u) [SmallCategory S] : Nat → S → S → Type u where
  /-- Empty chain of `0` morphisms at `ξ`. -/
  | nil (ξ : S) : CobarChain S 0 ξ ξ
  /-- Prepend `f : ξ₀ ⟶ ξ₁` to an `n`-chain from `ξ₁` to `ξₙ`. -/
  | cons {n : Nat} {ξ₀ ξ₁ ξₙ : S} (f : ξ₀ ⟶ ξ₁) (tl : CobarChain S n ξ₁ ξₙ) :
      CobarChain S (n + 1) ξ₀ ξₙ

/-- Total composite morphism `ξ₀ ⟶ ξₙ` of a `CobarChain`. -/
@[expose]
def CobarChain.comp {S : Type u} [SmallCategory S] :
    ∀ {n : Nat} {ξ₀ ξₙ : S}, CobarChain S n ξ₀ ξₙ → (ξ₀ ⟶ ξₙ)
  | 0, ξ, _, .nil _ => 𝟙 ξ
  | _ + 1, _, _, .cons f tl => f ≫ tl.comp

/-- Contract adjacent morphisms `(f_{i+1}, f_{i+2}) ↦ f_{i+1} ≫ f_{i+2}` in an `(r + 2)`-chain. -/
@[expose]
def CobarChain.contractAt {S : Type u} [SmallCategory S] {r : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S (r + 2) ξ₀ ξₙ) (i : Fin (r + 1)) : CobarChain S (r + 1) ξ₀ ξₙ :=
  match i with
  | ⟨0, _⟩ =>
    match ch with
    | .cons f₁ (.cons f₂ tl) => .cons (f₁ ≫ f₂) tl
  | ⟨k + 1, hk⟩ =>
    match r, hk, ch with
    | _ + 1, hk, .cons f₁ (.cons f₂ tl) =>
        .cons f₁ (CobarChain.contractAt (.cons f₂ tl) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Data obtained by cutting a composable chain at length `d`: an intermediate object `mid`,
an initial `d`-chain `init`, and the composite `tailHom` of the remaining morphisms. -/
structure CobarCut (S : Type u) [SmallCategory S] (d : Nat) (ξ₀ ξₙ : S) : Type u where
  /-- Intermediate object at cut position `d`. -/
  mid : S
  /-- Prefix chain of length `d` from `ξ₀` to `mid`. -/
  init : CobarChain S d ξ₀ mid
  /-- Composite of the remaining morphisms from `mid` to `ξₙ`. -/
  tailHom : mid ⟶ ξₙ

/-- Cut an `n`-chain at position `d ≤ n` into a `d`-prefix and a tail composite morphism. -/
@[expose]
def CobarChain.cut {S : Type u} [SmallCategory S] :
    ∀ {n : Nat} {ξ₀ ξₙ : S}, CobarChain S n ξ₀ ξₙ → ∀ (d : Nat), d ≤ n → CobarCut S d ξ₀ ξₙ
  | 0, ξ, _, .nil _, 0, _ => ⟨ξ, .nil ξ, 𝟙 ξ⟩
  | _ + 1, ξ₀, _, .cons f tl, 0, _ => ⟨ξ₀, .nil ξ₀, f ≫ tl.comp⟩
  | _ + 1, _, _, .cons f tl, d + 1, hd =>
      let c := tl.cut d (Nat.le_of_succ_le_succ hd)
      ⟨c.mid, .cons f c.init, c.tailHom⟩

/-- An `n`-step cobar index from `L : C` to `ξₙ : S` along `ι : S ⥤ C`: an initial object
`start : S`, an initial morphism `hom₀ : L ⟶ ι.obj start`, and an `n`-chain to `ξₙ`. -/
structure CobarIndex {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) (L : C) (n : Nat) (ξₙ : S) : Type u where
  /-- Initial site object `ξ₀`. -/
  start : S
  /-- Initial morphism `L ⟶ ι.obj start` in `C`. -/
  hom₀ : L ⟶ ι.obj start
  /-- Composable `n`-chain in `S` from `start` to `ξₙ`. -/
  chain : CobarChain S n start ξₙ

/-- Precompose the initial morphism of a `CobarIndex` with `g : L ⟶ M` in `C`. -/
@[expose]
def CobarIndex.precomp {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L M : C} {n : Nat} {ξₙ : S} (g : L ⟶ M) (idx : CobarIndex ι M n ξₙ) :
    CobarIndex ι L n ξₙ :=
  ⟨idx.start, g ≫ idx.hom₀, idx.chain⟩

/-- Compose an `(r + 1)`-step cobar index at vertex `i : Fin (r + 1)` (forming `f₀ ≫ ι(f₁)` for
`i = 0` and contracting the chain at `i - 1` for `i > 0`). -/
@[expose]
def CobarIndex.composeAt {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {r : Nat} {ξₙ : S}
    (idx : CobarIndex ι L (r + 1) ξₙ) (i : Fin (r + 1)) : CobarIndex ι L r ξₙ :=
  match i with
  | ⟨0, _⟩ =>
    match idx with
    | ⟨_, f₀, .cons f₁ tl⟩ => ⟨_, f₀ ≫ ι.map f₁, tl⟩
  | ⟨k + 1, hk⟩ =>
    match r, hk, idx with
    | _ + 1, hk, ⟨ξ₀, f₀, .cons f₁ (.cons f₂ tl)⟩ =>
        ⟨ξ₀, f₀, CobarChain.contractAt (.cons f₁ (.cons f₂ tl)) ⟨k, Nat.lt_of_succ_lt_succ hk⟩⟩

private lemma precomp_composeAt {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L M : C} {r : Nat} {ξₙ : S} (g : L ⟶ M)
    (idx : CobarIndex ι M (r + 1) ξₙ) (i : Fin (r + 1)) :
    (idx.precomp g).composeAt i = (idx.composeAt i).precomp g := by
  rcases i with ⟨_ | k, hi⟩
  · rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, tl⟩⟩
    exact congrArg (fun h => CobarIndex.mk _ h tl) (Category.assoc g f₀ (ι.map f₁))
  · rcases r with _ | r'
    · omega
    · rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩⟩
      rfl

private lemma cut_zero {S : Type u} [SmallCategory S] {n : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S n ξ₀ ξₙ) (hd : 0 ≤ n) :
    ch.cut 0 hd = ⟨ξ₀, .nil ξ₀, ch.comp⟩ := by
  rcases ch <;> rfl

private lemma cut_comp_eq {S : Type u} [SmallCategory S] {n : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S n ξ₀ ξₙ) (d : Nat) (hd : d ≤ n) :
    (ch.cut d hd).init.comp ≫ (ch.cut d hd).tailHom = ch.comp := by
  induction d generalizing n ξ₀ with
  | zero => rw [cut_zero]; exact Category.id_comp ch.comp
  | succ d ih =>
    rcases n with _ | n'
    · omega
    · rcases ch with _ | ⟨f, tl⟩
      change (f ≫ (tl.cut d _).init.comp) ≫ (tl.cut d _).tailHom = f ≫ tl.comp
      rw [Category.assoc, ih tl (Nat.le_of_succ_le_succ hd)]

private lemma contractAt_comp {S : Type u} [SmallCategory S] {r : Nat} {ξ₀ ξₙ : S}
    (ch : CobarChain S (r + 2) ξ₀ ξₙ) (i : Fin (r + 1)) :
    (ch.contractAt i).comp = ch.comp := by
  induction r generalizing ξ₀ with
  | zero =>
    rcases i with ⟨_ | k, hi⟩
    · rcases ch with _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩
      exact Category.assoc f₁ f₂ tl.comp
    · omega
  | succ r' ih =>
    rcases i with ⟨_ | k, hi⟩
    · rcases ch with _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩
      exact Category.assoc f₁ f₂ tl.comp
    · rcases ch with _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩
      exact congrArg (f₁ ≫ ·) (ih (.cons f₂ tl) ⟨k, Nat.lt_of_succ_lt_succ hi⟩)

private lemma composeAt_total_hom {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    {ι : S ⥤ C} {L : C} {r : Nat} {ξₙ : S}
    (idx : CobarIndex ι L (r + 1) ξₙ) (i : Fin (r + 1)) :
    (idx.composeAt i).hom₀ ≫ ι.map (idx.composeAt i).chain.comp =
      idx.hom₀ ≫ ι.map idx.chain.comp := by
  rcases i with ⟨_ | k, hi⟩
  · rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, tl⟩⟩
    change (f₀ ≫ ι.map f₁) ≫ ι.map tl.comp = f₀ ≫ ι.map (f₁ ≫ tl.comp)
    rw [Category.assoc, ← ι.map_comp]
  · rcases r with _ | r'
    · omega
    · rcases idx with ⟨ξ₀, f₀, _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩⟩
      let ch' : CobarChain S (r' + 2) ξ₀ ξₙ := .cons f₁ (.cons f₂ tl)
      change f₀ ≫ ι.map (ch'.contractAt ⟨k, Nat.lt_of_succ_lt_succ hi⟩).comp =
        f₀ ≫ ι.map ch'.comp
      rw [contractAt_comp]

private lemma fin_val_le {r : Nat} (i : Fin (r + 1)) : i.val ≤ r := by omega

/-- Cube projection `□^b ⟶ □^a` (`a ≤ b`) retaining the first `a` coordinates and degenerating
the last `b - a` coordinates. -/
@[expose]
def cobarDropLast {a b : Nat} (h : a ≤ b) : Cube.mk b ⟶ Cube.mk a where
  toFun j := Sum.inl ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩
  mono hj h₁ h₂ := by
    cases h₁; cases h₂
    exact hj

private lemma cobarDropLast_rfl (a : Nat) : cobarDropLast (le_refl a) = 𝟙 (Cube.mk a) := by
  ext j; rfl

private lemma cobarDropLast_comp {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    cobarDropLast h₂ ≫ cobarDropLast h₁ = cobarDropLast (le_trans h₁ h₂) := by
  ext j; rfl

private lemma sumHom_cobarDropLast_comm {m₁ m₂ d r : Nat} (φ : Cube.mk m₁ ⟶ Cube.mk m₂)
    (hd : d ≤ r) :
    Cube.sumHom φ (𝟙 (Cube.mk r)) ≫ cobarDropLast (Nat.add_le_add_left hd m₂) =
      cobarDropLast (Nat.add_le_add_left hd m₁) ≫ Cube.sumHom φ (𝟙 (Cube.mk d)) := by
  ext j
  have hjlt : j.val < m₂ + d := j.isLt
  by_cases hj : j.val < m₂
  · rcases hja : (⟨j.val, hj⟩ : Fin m₂) with ⟨av, hav⟩
    have hav_eq : j.val = av := congrArg Fin.val hja
    have hj₁ : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_left hd m₂)⟩ : Fin (m₂ + r)) =
        Fin.castAdd r ⟨av, hav⟩ := Fin.ext hav_eq
    have hj₂ : j = Fin.castAdd d ⟨av, hav⟩ := Fin.ext hav_eq
    simp only [Cube.comp_toFun, cobarDropLast, Sum.elim_inl]
    rw [hj₁, hj₂, Cube.sumHom_toFun_mk_castAdd, Cube.sumHom_toFun_mk_castAdd]
    cases φ.toFun ⟨av, hav⟩ <;> rfl
  · have hsub : j.val - m₂ < d := by omega
    rcases hjb : (⟨j.val - m₂, hsub⟩ : Fin d) with ⟨bv, hbv⟩
    have hbv_eq : j.val = m₂ + bv := by
      have h := congrArg Fin.val hjb
      dsimp at h
      omega
    have hj₁ : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_left hd m₂)⟩ : Fin (m₂ + r)) =
        Fin.natAdd m₂ ⟨bv, lt_of_lt_of_le hbv hd⟩ := Fin.ext (by simpa using hbv_eq)
    have hj₂ : j = Fin.natAdd m₂ ⟨bv, hbv⟩ := Fin.ext (by simpa using hbv_eq)
    simp only [Cube.comp_toFun, cobarDropLast, Sum.elim_inl]
    rw [hj₁, hj₂, Cube.sumHom_toFun_mk_natAdd, Cube.sumHom_toFun_mk_natAdd]
    simp [Cube.id_toFun]

private lemma face_cobarDropLast_of_ge {m q d : Nat} (k : Fin (q + 1)) (ε : Bool)
    (hd : d ≤ k.val) (hdq : d ≤ q) :
    Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face q k ε) ≫
        cobarDropLast (Nat.add_le_add_left (by omega : d ≤ q + 1) m) =
      cobarDropLast (Nat.add_le_add_left hdq m) := by
  rw [Cube.sumHom_id_face]
  ext j
  have hjlt : j.val < m + d := j.isLt
  simp only [Cube.comp_toFun, cobarDropLast, Sum.elim_inl]
  have hj : (⟨j.val, by omega⟩ : Fin ((m + q) + 1)) =
      (Fin.natAdd m k).succAbove ⟨j.val, Nat.lt_of_lt_of_le hjlt (Nat.add_le_add_left hdq m)⟩ := by
    ext
    simp only [Cube.val_succAbove, Fin.val_natAdd]
    split_ifs <;> omega
  rw [hj, Cube.face_toFun_succAbove]

/-! ### 2. Cobar Cells, the Cobar Endofunctor, Unit, Evaluation, and Modality -/

/-- An `m`-cell of the cobar construction `(cobar ι G).obj L`: a family of `(m + n)`-cubes in
`G.obj (ι.obj ξₙ)` indexed by `n`-step cobar indices `idx : CobarIndex ι L n ξₙ`, compatible with
chain cuts at `false` and chain compositions at `true`. -/
@[ext]
structure CobarCell {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) (G : C ⥤ CubeSet.{u}) (L : C) (m : Nat) : Type u where
  /-- Assigned `(m + n)`-cube at each `n`-step cobar index. -/
  val : ∀ {n : Nat} {ξₙ : S}, CobarIndex ι L n ξₙ →
    (G.obj (ι.obj ξₙ)).obj (op (Cube.mk (m + n)))
  /-- Cobar `false`-face law: cutting the chain at `i`, pushing forward along the tail, and
  degenerating the remaining path coordinates. -/
  face_false : ∀ {r : Nat} {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) (i : Fin (r + 1)),
    let c := idx.chain.cut i.val (by omega)
    (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face r i false))) (val idx) =
      (G.obj (ι.obj ξₙ)).map
        (op (cobarDropLast (Nat.add_le_add_left (by omega : i.val ≤ r) m)))
        ((G.map (ι.map c.tailHom)).app (op (Cube.mk (m + i.val)))
          (val ⟨idx.start, idx.hom₀, c.init⟩))
  /-- Cobar `true`-face law: composing adjacent morphisms at vertex `i`. -/
  face_true : ∀ {r : Nat} {ξₙ : S} (idx : CobarIndex ι L (r + 1) ξₙ) (i : Fin (r + 1)),
    (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face r i true))) (val idx) =
      val (idx.composeAt i)

/-- The site-indexed cobar endofunctor `cobar ι : (C ⥤ CubeSet.{u}) ⥤ (C ⥤ CubeSet.{u})`. -/
abbrev cobar {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C] (ι : S ⥤ C) :
    (C ⥤ CubeSet.{u}) ⥤ (C ⥤ CubeSet.{u}) where
  obj G :=
    { obj := fun L =>
        { obj := fun m => CobarCell ι G L m.unop.dim
          map := fun {m₁ m₂} φ => TypeCat.ofHom fun α =>
            { val := fun {n ξₙ} idx =>
                (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk n)))) (α.val idx)
              face_false := fun {r ξₙ} idx i => by
                rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩
                dsimp only [unop_op, Cube.mk_dim] at α ⊢
                let ψ : Cube.mk d₂ ⟶ Cube.mk d₁ := φ.unop
                let c := idx.chain.cut i.val (Nat.le_of_lt i.isLt)
                change (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk d₂))
                    (Cube.face r i false)))
                  ((G.obj (ι.obj ξₙ)).map (op (Cube.sumHom ψ (𝟙 (Cube.mk (r + 1)))))
                    (α.val idx)) = _
                rw [map_comp_op, ← Cube.sumHom_comp, Category.comp_id, Category.id_comp,
                  ← Category.comp_id ψ, ← Category.id_comp (Cube.face r i false),
                  Cube.sumHom_comp, ← map_comp_op, α.face_false idx i, map_comp_op,
                  sumHom_cobarDropLast_comm ψ (fin_val_le i), ← map_comp_op]
                refine congrArg ((G.obj (ι.obj ξₙ)).map _) ?_
                exact (ConcreteCategory.congr_hom
                  ((G.map (ι.map c.tailHom)).naturality
                    (op (Cube.sumHom ψ (𝟙 (Cube.mk i.val)))))
                  (α.val ⟨idx.start, idx.hom₀, c.init⟩)).symm
              face_true := fun {r ξₙ} idx i => by
                rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩
                dsimp only [unop_op, Cube.mk_dim] at α ⊢
                let ψ : Cube.mk d₂ ⟶ Cube.mk d₁ := φ.unop
                change (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 (Cube.mk d₂))
                    (Cube.face r i true)))
                  ((G.obj (ι.obj ξₙ)).map (op (Cube.sumHom ψ (𝟙 (Cube.mk (r + 1)))))
                    (α.val idx)) =
                  (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom ψ (𝟙 (Cube.mk r))))
                    (α.val (idx.composeAt i))
                rw [map_comp_op, ← Cube.sumHom_comp, Category.comp_id, Category.id_comp,
                  ← Category.comp_id ψ, ← Category.id_comp (Cube.face r i true),
                  Cube.sumHom_comp, ← map_comp_op, α.face_true idx i, Category.comp_id] }
          map_id := fun m => by
            ext α n ξₙ idx
            change (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (𝟙 m.unop) (𝟙 (Cube.mk n))))
              (α.val idx) = α.val idx
            rw [Cube.sumHom_id, map_id_op]
          map_comp := fun f g => by
            ext α n ξₙ idx
            change (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom (g.unop ≫ f.unop) (𝟙 (Cube.mk n))))
                (α.val idx) =
              (G.obj (ι.obj ξₙ)).map (op (Cube.sumHom g.unop (𝟙 (Cube.mk n))))
                ((G.obj (ι.obj ξₙ)).map (op (Cube.sumHom f.unop (𝟙 (Cube.mk n)))) (α.val idx))
            rw [map_comp_op, Cube.sumHom_comp_left] }
      map := fun {L M} g =>
        { app := fun m => TypeCat.ofHom fun α =>
            { val := fun idx => α.val (idx.precomp g)
              face_false := fun idx i => α.face_false (idx.precomp g) i
              face_true := fun idx i => by
                rw [α.face_true (idx.precomp g) i, precomp_composeAt] }
          naturality := fun _ _ _ => rfl }
      map_id := fun L => by
        ext m α n ξₙ idx
        change α.val ⟨idx.start, 𝟙 L ≫ idx.hom₀, idx.chain⟩ = α.val idx
        rw [Category.id_comp]
      map_comp := fun g h => by
        ext m α n ξₙ idx
        change α.val ⟨idx.start, (g ≫ h) ≫ idx.hom₀, idx.chain⟩ =
          α.val ⟨idx.start, g ≫ h ≫ idx.hom₀, idx.chain⟩
        rw [Category.assoc] }
  map {G₁ G₂} τ :=
    { app := fun L =>
        { app := fun m => TypeCat.ofHom fun α =>
            { val := fun {n ξₙ} idx =>
                (τ.app (ι.obj ξₙ)).app (op (Cube.mk (m.unop.dim + n))) (α.val idx)
              face_false := fun {r ξₙ} idx i => by
                dsimp only
                let c := idx.chain.cut i.val (Nat.le_of_lt i.isLt)
                have h1 := ConcreteCategory.congr_hom
                  ((τ.app (ι.obj ξₙ)).naturality
                    (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face r i false)))) (α.val idx)
                have h2 := ConcreteCategory.congr_hom
                  ((τ.app (ι.obj ξₙ)).naturality
                    (op (cobarDropLast
                      (Nat.add_le_add_left (fin_val_le i) m.unop.dim))))
                  ((G₁.map (ι.map c.tailHom)).app (op (Cube.mk (m.unop.dim + i.val)))
                    (α.val ⟨idx.start, idx.hom₀, c.init⟩))
                dsimp only [types_comp_apply] at h1 h2
                have h3 := congr_app_apply (τ.naturality (ι.map c.tailHom))
                  (op (Cube.mk (m.unop.dim + i.val))) (α.val ⟨idx.start, idx.hom₀, c.init⟩)
                refine h1.symm.trans ?_
                rw [α.face_false idx i]
                exact h2.trans (congrArg ((G₂.obj (ι.obj ξₙ)).map _) h3)
              face_true := fun {r ξₙ} idx i => by
                dsimp only
                have h1 := ConcreteCategory.congr_hom
                  ((τ.app (ι.obj ξₙ)).naturality
                    (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face r i true)))) (α.val idx)
                dsimp only [types_comp_apply] at h1
                exact h1.symm.trans (congrArg _ (α.face_true idx i)) }
          naturality := fun m₁ m₂ φ => by
            ext α n ξₙ idx
            exact ConcreteCategory.congr_hom
              ((τ.app (ι.obj ξₙ)).naturality (op (Cube.sumHom φ.unop (𝟙 (Cube.mk n)))))
              (α.val idx) }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Unit natural transformation `η_G : G ⟶ (cobar ι).obj G` of the cobar endofunctor. -/
@[expose]
def cobarUnit {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) (G : C ⥤ CubeSet.{u}) : G ⟶ (cobar ι).obj G where
  app L :=
    { app := fun m => TypeCat.ofHom fun x =>
        { val := fun {n ξₙ} idx =>
            (G.obj (ι.obj ξₙ)).map
              (op (cobarDropLast (Nat.le_add_right m.unop.dim n)))
              ((G.map (idx.hom₀ ≫ ι.map idx.chain.comp)).app
                (op (Cube.mk m.unop.dim))
                ((G.obj L).map (op (eqToHom (by cases m using Opposite.rec; cases ‹Cube›; rfl)))
                  x))
          face_false := fun {r ξₙ} idx i => by
            rcases m with ⟨⟨d⟩⟩
            dsimp only [unop_op, Cube.mk_dim]
            simp only [eqToHom_refl]
            let c := idx.chain.cut i.val (Nat.le_of_lt i.isLt)
            let x₀ := ((G.obj L).map (op (𝟙 (Cube.mk d)))) x
            have hdrop1 :
                Cube.sumHom (𝟙 (Cube.mk d)) (Cube.face r i false) ≫
                  cobarDropLast (Nat.le_add_right d (r + 1)) =
                  cobarDropLast (Nat.le_add_right d r) := by
              simpa [Nat.add_zero] using
                face_cobarDropLast_of_ge (m := d) (q := r) (d := 0) i false (Nat.zero_le _)
                  (Nat.zero_le _)
            rw [map_comp_op, hdrop1]
            have hnat := ConcreteCategory.congr_hom
              ((G.map (ι.map c.tailHom)).naturality
                (op (cobarDropLast (Nat.le_add_right d i.val))))
              ((G.map (idx.hom₀ ≫ ι.map c.init.comp)).app (op (Cube.mk d)) x₀)
            change _ = (G.obj (ι.obj ξₙ)).map _
              (((G.obj (ι.obj c.mid)).map (op (cobarDropLast (Nat.le_add_right d i.val))) ≫
                (G.map (ι.map c.tailHom)).app (op (Cube.mk (d + i.val))))
                ((G.map (idx.hom₀ ≫ ι.map c.init.comp)).app (op (Cube.mk d)) x₀))
            rw [hnat]
            change _ = (G.obj (ι.obj ξₙ)).map _
              ((G.obj (ι.obj ξₙ)).map (op (cobarDropLast (Nat.le_add_right d i.val)))
                ((G.map (idx.hom₀ ≫ ι.map c.init.comp) ≫ G.map (ι.map c.tailHom)).app
                  (op (Cube.mk d)) x₀))
            rw [map_comp_op, cobarDropLast_comp, ← G.map_comp, Category.assoc,
              ← ι.map_comp, cut_comp_eq]
          face_true := fun {r ξₙ} idx i => by
            rcases m with ⟨⟨d⟩⟩
            dsimp only [unop_op, Cube.mk_dim]
            have hdrop1 :
                Cube.sumHom (𝟙 (Cube.mk d)) (Cube.face r i true) ≫
                  cobarDropLast (Nat.le_add_right d (r + 1)) =
                  cobarDropLast (Nat.le_add_right d r) := by
              simpa [Nat.add_zero] using
                face_cobarDropLast_of_ge (m := d) (q := r) (d := 0) i true (Nat.zero_le _)
                  (Nat.zero_le _)
            rw [map_comp_op, hdrop1, composeAt_total_hom] }
      naturality := fun m₁ m₂ φ => by
        rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩
        ext x n ξₙ idx
        dsimp only [cobar, unop_op, Cube.mk_dim]
        simp only [eqToHom_refl]
        have hcomm := sumHom_cobarDropLast_comm (d := 0) (r := n) φ.unop (Nat.zero_le n)
        have hsum0 : Cube.sumHom φ.unop (𝟙 (Cube.mk 0)) = φ.unop := sumHom_id_zero φ.unop
        have hnat := ConcreteCategory.congr_hom
          ((G.map (idx.hom₀ ≫ ι.map idx.chain.comp)).naturality φ) x
        change (G.obj (ι.obj ξₙ)).map _
            ((G.map _).app _ ((G.obj L).map (op (𝟙 (Cube.mk d₂))) ((G.obj L).map φ x))) =
          (G.obj (ι.obj ξₙ)).map _
            ((G.obj (ι.obj ξₙ)).map _
              ((G.map _).app _ ((G.obj L).map (op (𝟙 (Cube.mk d₁))) x)))
        rw [map_id_op, map_id_op, map_comp_op]
        have hcomm' : Cube.sumHom φ.unop (𝟙 (Cube.mk n)) ≫
            cobarDropLast (Nat.le_add_right d₁ n) =
            cobarDropLast (Nat.le_add_right d₂ n) ≫ φ.unop := by
          simpa [Nat.add_zero, hsum0] using hcomm
        rw [hcomm', ← map_comp_op]
        exact congrArg ((G.obj (ι.obj ξₙ)).map _) hnat }
  naturality {L M} g := by
    ext m x n ξₙ idx
    rcases m with ⟨⟨d⟩⟩
    dsimp only [cobar, CobarIndex.precomp, unop_op, Cube.mk_dim]
    simp only [eqToHom_refl]
    change (G.obj (ι.obj ξₙ)).map _
        ((G.map (idx.hom₀ ≫ ι.map idx.chain.comp)).app (op (Cube.mk d))
          ((G.obj M).map (op (𝟙 (Cube.mk d))) ((G.map g).app (op (Cube.mk d)) x))) =
      (G.obj (ι.obj ξₙ)).map _
        ((G.map ((g ≫ idx.hom₀) ≫ ι.map idx.chain.comp)).app (op (Cube.mk d))
          ((G.obj L).map (op (𝟙 (Cube.mk d))) x))
    rw [map_id_op, map_id_op, Category.assoc, G.map_comp g]
    rfl

/-- Naturality of `cobarUnit ι` with respect to morphisms `τ : G₁ ⟶ G₂` in `C ⥤ CubeSet.{u}`. -/
theorem cobarUnit_naturality {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) {G₁ G₂ : C ⥤ CubeSet.{u}} (τ : G₁ ⟶ G₂) :
    τ ≫ cobarUnit ι G₂ = cobarUnit ι G₁ ≫ (cobar ι).map τ := by
  ext L m x n ξₙ idx
  rcases m with ⟨⟨d⟩⟩
  dsimp only [cobarUnit, cobar, unop_op, Cube.mk_dim]
  simp only [eqToHom_refl]
  change (G₂.obj (ι.obj ξₙ)).map _
      ((G₂.map (idx.hom₀ ≫ ι.map idx.chain.comp)).app (op (Cube.mk d))
        ((G₂.obj L).map (op (𝟙 (Cube.mk d))) ((τ.app L).app (op (Cube.mk d)) x))) =
    (τ.app (ι.obj ξₙ)).app _
      ((G₁.obj (ι.obj ξₙ)).map _
        ((G₁.map (idx.hom₀ ≫ ι.map idx.chain.comp)).app (op (Cube.mk d))
          ((G₁.obj L).map (op (𝟙 (Cube.mk d))) x)))
  rw [map_id_op, map_id_op]
  have h1 := congr_app_apply (τ.naturality (idx.hom₀ ≫ ι.map idx.chain.comp))
    (op (Cube.mk d)) x
  have h2 := ConcreteCategory.congr_hom
    ((τ.app (ι.obj ξₙ)).naturality (op (cobarDropLast (Nat.le_add_right d n))))
    ((G₁.map (idx.hom₀ ≫ ι.map idx.chain.comp)).app (op (Cube.mk d)) x)
  exact (congrArg ((G₂.obj (ι.obj ξₙ)).map _) h1.symm).trans h2.symm

/-- Canonical site evaluation `((cobar ι).obj G).obj (ι.obj ξ) ⟶ G.obj (ι.obj ξ)` evaluating at
the identity `0`-chain `⟨ξ, 𝟙 (ι.obj ξ), .nil ξ⟩`. -/
@[expose]
def cobarSiteEval {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) (G : C ⥤ CubeSet.{u}) (ξ : S) :
    ((cobar ι).obj G).obj (ι.obj ξ) ⟶ G.obj (ι.obj ξ) where
  app m := TypeCat.ofHom fun α => α.val ⟨ξ, 𝟙 (ι.obj ξ), .nil ξ⟩
  naturality m₁ m₂ φ := by
    rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩
    ext α
    dsimp only [cobar, unop_op, Cube.mk_dim]
    change (G.obj (ι.obj ξ)).map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk 0))))
        (α.val ⟨ξ, 𝟙 (ι.obj ξ), .nil ξ⟩) =
      (G.obj (ι.obj ξ)).map φ (α.val ⟨ξ, 𝟙 (ι.obj ξ), .nil ξ⟩)
    rw [sumHom_id_zero φ.unop]; rfl

/-- Strict retraction identity `(cobarUnit ι G).app (ι.obj ξ) ≫ cobarSiteEval ι G ξ = 𝟙 _`. -/
@[simp]
theorem cobarUnit_cobarSiteEval {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) (G : C ⥤ CubeSet.{u}) (ξ : S) :
    (cobarUnit ι G).app (ι.obj ξ) ≫ cobarSiteEval ι G ξ = 𝟙 (G.obj (ι.obj ξ)) := by
  ext m x
  rcases m with ⟨⟨d⟩⟩
  change (G.obj (ι.obj ξ)).map (op (cobarDropLast (le_refl d)))
      ((G.map (𝟙 (ι.obj ξ) ≫ ι.map (𝟙 ξ))).app (op (Cube.mk d))
        ((G.obj (ι.obj ξ)).map (op (𝟙 (Cube.mk d))) x)) =
    NatTrans.app (𝟙 (G.obj (ι.obj ξ))) (op (Cube.mk d)) x
  rw [map_id_op, ι.map_id, Category.comp_id, G.map_id, cobarDropLast_rfl, map_id_op]

/-- Levelwise evaluation `((cobar ι).obj G).obj L ⟶ G.obj L` for an essentially surjective site
functor `ι`, defined via `ι.objObjPreimageIso L : ι.obj (ι.objPreimage L) ≅ L`. -/
@[expose]
noncomputable def cobarEval {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) [ι.EssSurj] (G : C ⥤ CubeSet.{u}) (L : C) :
    ((cobar ι).obj G).obj L ⟶ G.obj L :=
  (((cobar ι).obj G).map (ι.objObjPreimageIso L).inv ≫
    cobarSiteEval ι G (ι.objPreimage L)) ≫ G.map (ι.objObjPreimageIso L).hom

/-- Strict left-inverse law `(cobarUnit ι G).app L ≫ cobarEval ι G L = 𝟙 (G.obj L)`. -/
@[simp]
theorem cobarUnit_cobarEval {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) [ι.EssSurj] (G : C ⥤ CubeSet.{u}) (L : C) :
    (cobarUnit ι G).app L ≫ cobarEval ι G L = 𝟙 (G.obj L) := by
  dsimp only [cobarEval]
  calc (cobarUnit ι G).app L ≫ (((cobar ι).obj G).map (ι.objObjPreimageIso L).inv ≫
          cobarSiteEval ι G (ι.objPreimage L)) ≫ G.map (ι.objObjPreimageIso L).hom
      = ((cobarUnit ι G).app L ≫ ((cobar ι).obj G).map (ι.objObjPreimageIso L).inv) ≫
          cobarSiteEval ι G (ι.objPreimage L) ≫ G.map (ι.objObjPreimageIso L).hom := by
            simp only [Category.assoc]
    _ = (G.map (ι.objObjPreimageIso L).inv ≫ (cobarUnit ι G).app _) ≫
          cobarSiteEval ι G (ι.objPreimage L) ≫ G.map (ι.objObjPreimageIso L).hom := by
            rw [← (cobarUnit ι G).naturality]
    _ = G.map (ι.objObjPreimageIso L).inv ≫
          ((cobarUnit ι G).app _ ≫ cobarSiteEval ι G (ι.objPreimage L)) ≫
          G.map (ι.objObjPreimageIso L).hom := by simp only [Category.assoc]
    _ = 𝟙 (G.obj L) := by
            rw [cobarUnit_cobarSiteEval, Category.id_comp, ← G.map_comp, Iso.inv_hom_id, G.map_id]

/-- Levelwise evaluation `cobarEval ι G` commutes with every morphism `f : L ⟶ M` in `C` up to an
explicit cubical homotopy when `ι` is full and essentially surjective. -/
noncomputable def cobarEvalNaturalityHomotopy {S : Type u} [SmallCategory S]
    {C : Type v} [Category.{u} C] (ι : S ⥤ C) [ι.Full] [ι.EssSurj]
    (G : C ⥤ CubeSet.{u}) {L M : C} (f : L ⟶ M) :
    Homotopy (cobarEval ι G L ≫ G.map f) (((cobar ι).obj G).map f ≫ cobarEval ι G M) where
  hom :=
    let eL := ι.objObjPreimageIso L
    let eM := ι.objObjPreimageIso M
    let g : ι.objPreimage L ⟶ ι.objPreimage M := ι.preimage (eL.hom ≫ f ≫ eM.inv)
    { app := fun m => TypeCat.ofHom fun α =>
        (G.map eM.hom).app (op (Cube.mk (m.unop.dim + 1)))
          (α.val ⟨ι.objPreimage L, eL.inv, .cons g (.nil _)⟩)
      naturality := fun m₁ m₂ φ => by
        rcases m₁ with ⟨⟨d₁⟩⟩; rcases m₂ with ⟨⟨d₂⟩⟩
        ext α
        exact ConcreteCategory.congr_hom
          ((G.map eM.hom).naturality (op (Cube.sumHom φ.unop (𝟙 (Cube.mk 1)))))
          (α.val ⟨ι.objPreimage L, eL.inv, .cons g (.nil _)⟩) }
  hom_d₀ := by
    let eL := ι.objObjPreimageIso L
    let eM := ι.objObjPreimageIso M
    let g : ι.objPreimage L ⟶ ι.objPreimage M := ι.preimage (eL.hom ≫ f ≫ eM.inv)
    ext m α; rcases m with ⟨⟨d⟩⟩
    change (G.obj M).map (op (Cube.face d (Fin.last d) false))
        ((G.map eM.hom).app (op (Cube.mk (d + 1)))
          (α.val ⟨ι.objPreimage L, eL.inv, .cons g (.nil _)⟩)) =
      (G.map f).app (op (Cube.mk d))
        ((G.map eL.hom).app (op (Cube.mk d))
          (α.val ⟨ι.objPreimage L, eL.inv ≫ 𝟙 _, .nil _⟩))
    rw [Category.comp_id]
    have hnat := ConcreteCategory.congr_hom
      ((G.map eM.hom).naturality (op (Cube.face d (Fin.last d) false)))
      (α.val ⟨ι.objPreimage L, eL.inv, .cons g (.nil _)⟩)
    refine hnat.symm.trans ?_
    have hface : Cube.face d (Fin.last d) false =
        Cube.sumHom (𝟙 (Cube.mk d)) (Cube.face 0 0 false) := by
      rw [Cube.sumHom_id_face]; rfl
    change (G.map eM.hom).app (op (Cube.mk d))
      ((G.obj (ι.obj (ι.objPreimage M))).map (op (Cube.face d (Fin.last d) false)) _) = _
    rw [hface, α.face_false ⟨ι.objPreimage L, eL.inv, .cons g (.nil _)⟩ 0]
    change (G.map eM.hom).app (op (Cube.mk d))
      ((G.obj (ι.obj (ι.objPreimage M))).map (op (cobarDropLast (le_refl d)))
        ((G.map (ι.map (g ≫ 𝟙 _))).app (op (Cube.mk d))
          (α.val ⟨ι.objPreimage L, eL.inv, .nil _⟩))) = _
    rw [Category.comp_id, cobarDropLast_rfl, map_id_op, ι.map_preimage]
    change ((G.map (eL.hom ≫ f ≫ eM.inv) ≫ G.map eM.hom).app (op (Cube.mk d))) _ =
      ((G.map eL.hom ≫ G.map f).app (op (Cube.mk d))) _
    rw [← G.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, G.map_comp]
  hom_d₁ := by
    let eL := ι.objObjPreimageIso L
    let eM := ι.objObjPreimageIso M
    let g : ι.objPreimage L ⟶ ι.objPreimage M := ι.preimage (eL.hom ≫ f ≫ eM.inv)
    ext m α; rcases m with ⟨⟨d⟩⟩
    change (G.obj M).map (op (Cube.face d (Fin.last d) true))
        ((G.map eM.hom).app (op (Cube.mk (d + 1)))
          (α.val ⟨ι.objPreimage L, eL.inv, .cons g (.nil _)⟩)) =
      (G.map eM.hom).app (op (Cube.mk d))
        (α.val ⟨ι.objPreimage M, f ≫ (eM.inv ≫ 𝟙 _), .nil _⟩)
    rw [Category.comp_id]
    have hnat := ConcreteCategory.congr_hom
      ((G.map eM.hom).naturality (op (Cube.face d (Fin.last d) true)))
      (α.val ⟨ι.objPreimage L, eL.inv, .cons g (.nil _)⟩)
    refine hnat.symm.trans (congrArg ((G.map eM.hom).app (op (Cube.mk d))) ?_)
    have hface : Cube.face d (Fin.last d) true =
        Cube.sumHom (𝟙 (Cube.mk d)) (Cube.face 0 0 true) := by
      rw [Cube.sumHom_id_face]; rfl
    change (G.obj (ι.obj (ι.objPreimage M))).map (op (Cube.face d (Fin.last d) true)) _ = _
    rw [hface, α.face_true ⟨ι.objPreimage L, eL.inv, .cons g (.nil _)⟩ 0]
    change α.val ⟨ι.objPreimage M, eL.inv ≫ ι.map g, .nil _⟩ = _
    rw [ι.map_preimage, Iso.inv_hom_id_assoc]

/-- A natural homotopy (`PresheafHomotopy φ ψ`) between two natural transformations
`φ ψ : F ⟶ G` in `C ⥤ CubeSet.{u}`, given by a natural transformation `F ⟶ G ⋙ pathSpace`
restricting levelwise to `φ` and `ψ`. -/
@[ext]
structure PresheafHomotopy {C : Type v} [Category.{u} C] {F G : C ⥤ CubeSet.{u}}
    (φ ψ : F ⟶ G) : Type (max u v) where
  /-- Underlying natural transformation into `G ⋙ pathSpace`. -/
  hom : F ⟶ G ⋙ pathSpace
  /-- Levelwise `d₀` endpoint equals `φ`. -/
  hom_d₀ : ∀ L : C, hom.app L ≫ d₀ (G.obj L) = φ.app L
  /-- Levelwise `d₁` endpoint equals `ψ`. -/
  hom_d₁ : ∀ L : C, hom.app L ≫ d₁ (G.obj L) = ψ.app L

/-- Reflexive presheaf homotopy `PresheafHomotopy φ φ`. -/
def PresheafHomotopy.refl {C : Type v} [Category.{u} C] {F G : C ⥤ CubeSet.{u}}
    (φ : F ⟶ G) : PresheafHomotopy φ φ where
  hom :=
    { app := fun L => φ.app L ≫ reflMap (G.obj L)
      naturality := fun L M f => by
        change F.map f ≫ φ.app M ≫ reflMap (G.obj M) =
          (φ.app L ≫ reflMap (G.obj L)) ≫ pathSpace.map (G.map f)
        rw [← Category.assoc, φ.naturality f, Category.assoc, reflMap_naturality (G.map f),
          ← Category.assoc] }
  hom_d₀ L := by rw [Category.assoc, reflMap_d₀, Category.comp_id]
  hom_d₁ L := by rw [Category.assoc, reflMap_d₁, Category.comp_id]

/-- Presheaf homotopy induced by an equality `φ = ψ`. -/
def PresheafHomotopy.ofEq {C : Type v} [Category.{u} C] {F G : C ⥤ CubeSet.{u}}
    {φ ψ : F ⟶ G} (h : φ = ψ) : PresheafHomotopy φ ψ :=
  h ▸ PresheafHomotopy.refl φ

/-- Left whiskering of a presheaf homotopy with `τ : E ⟶ F`. -/
def PresheafHomotopy.whiskerLeft {C : Type v} [Category.{u} C] {E F G : C ⥤ CubeSet.{u}}
    {φ ψ : F ⟶ G} (H : PresheafHomotopy φ ψ) (τ : E ⟶ F) :
    PresheafHomotopy (τ ≫ φ) (τ ≫ ψ) where
  hom := τ ≫ H.hom
  hom_d₀ L := by dsimp; rw [Category.assoc, H.hom_d₀ L]
  hom_d₁ L := by dsimp; rw [Category.assoc, H.hom_d₁ L]

/-- Right whiskering of a presheaf homotopy with `σ : G ⟶ K`. -/
def PresheafHomotopy.whiskerRight {C : Type v} [Category.{u} C] {F G K : C ⥤ CubeSet.{u}}
    {φ ψ : F ⟶ G} (H : PresheafHomotopy φ ψ) (σ : G ⟶ K) :
    PresheafHomotopy (φ ≫ σ) (ψ ≫ σ) where
  hom := H.hom ≫ Functor.whiskerRight σ pathSpace
  hom_d₀ L := by dsimp; rw [Category.assoc, d₀_naturality, ← Category.assoc, H.hom_d₀ L]
  hom_d₁ L := by dsimp; rw [Category.assoc, d₁_naturality, ← Category.assoc, H.hom_d₁ L]

/-- Levelwise cubical homotopy extracted from a `PresheafHomotopy`. -/
def PresheafHomotopy.levelHomotopy {C : Type v} [Category.{u} C] {F G : C ⥤ CubeSet.{u}}
    {φ ψ : F ⟶ G} (H : PresheafHomotopy φ ψ) (L : C) : Homotopy (φ.app L) (ψ.app L) where
  hom := H.hom.app L
  hom_d₀ := H.hom_d₀ L
  hom_d₁ := H.hom_d₁ L

/-- A cubical diagram `G : C ⥤ CubeSet.{u}` is `ι`-cobar modal (`IsCobarModal ι G`) if the unit
`cobarUnit ι G : G ⟶ (cobar ι).obj G` admits a natural retraction `r : (cobar ι).obj G ⟶ G` with
two-sided `PresheafHomotopy` witnesses. -/
@[expose]
def IsCobarModal {S : Type u} [SmallCategory S] {C : Type v} [Category.{u} C]
    (ι : S ⥤ C) (G : C ⥤ CubeSet.{u}) : Prop :=
  ∃ r : (cobar ι).obj G ⟶ G,
    Nonempty (PresheafHomotopy (cobarUnit ι G ≫ r) (𝟙 G)) ∧
      Nonempty (PresheafHomotopy (r ≫ cobarUnit ι G) (𝟙 ((cobar ι).obj G)))

end CubeSet

end CategoryTheory
