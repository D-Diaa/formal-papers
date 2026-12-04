module

public import PaperLib.CategoryTheory.HigherToposAlgebra.SimplicialOperad.Basic

import PaperLib.AlgebraicTopology.Quasicategory.RelativeSlice

/-!
# Associative, Left-Module, and Right-Module $\infty$-Operads and Endomorphism Monads

Foundations (under standard Lean axioms) for Lurie's associative $\infty$-operad
$\mathrm{Assoc}^\otimes$
(Lurie HA Definition 4.1.1.3), left- and right-module $\infty$-operads $\mathcal{LM}^\otimes$ and
$\mathcal{RM}^\otimes$ (Lurie HA Definition 4.2.1.7), the endomorphism $\mathcal{LM}$-operad
$\mathrm{End}^{\mathcal{LM}}(C)$, the $\infty$-category of $\infty$-monads
$\mathrm{Alg}_{\mathrm{Assoc}}(\mathrm{End}(C))$, Eilenberg–Moore left-module
$\infty$-categories $\mathrm{LMod}_T(C)$ (Lurie HA §4.7.1), right-module $\infty$-categories
$\mathrm{RMod}_R(\mathcal{E})$ in symmetric monoidal $\infty$-categories (Lurie HA §4.2.1), and
(under standard Lean axioms) terminal-point witnesses over $\Delta[0]$.

## Main declarations

* **Operad categories**: `CategoryTheory.AssocCat`, `CategoryTheory.ModCat`,
  `CategoryTheory.LModCat`, `CategoryTheory.RModCat`, `CategoryTheory.assocToMod`,
  `CategoryTheory.assocToLMod`, `CategoryTheory.assocToRMod`.
* **Operad nerves & inclusions**: `SSet.assocOperad`, `SSet.lModOperad`, `SSet.rModOperad`,
  `SSet.assocOperadProj`, `SSet.lModOperadProj`, `SSet.rModOperadProj`, `SSet.assocToLModMap`,
  `SSet.assocToRModMap`, `SSet.assocToMod_isInfinityOperadMorphism`,
  `SSet.assocToLMod_isInfinityOperadMorphism`, `SSet.assocToRMod_isInfinityOperadMorphism`.
* **Endomorphism $\mathcal{LM}$-operad, monads & Eilenberg–Moore modules**:
  `SSet.endLModOperad`, `SSet.endLModProj`, `SSet.monadInfty`, `SSet.lModAlgInfty`,
  `SSet.lModAlgToMonad`, `SSet.lModInfty`, `SSet.lModObjAlg`, `SSet.lModObjMod`,
  `SSet.monadUnderlying`, `SSet.lModForget`.
* **Right modules & monoidal unit/tensor predicates**: `SSet.rModRestrictToAssoc`,
  `SSet.rModInfty`, `SSet.rModObjMod`, `SSet.rModForget`, `SSet.assocAlgUnderlying`,
  `SSet.IsMonoidalUnit`, `SSet.IsMonoidalTensor`.
* **Under standard Lean axioms, terminal-point witnesses**:
  `SSet.isTerminalMonadInftyStdSimplexZero`,
  `SSet.isTerminalLModAlgInftyStdSimplexZero`, `SSet.isTerminalLModInftyStdSimplexZero`.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed

universe u

/-! ### 0. Concrete Associative and Left/Right-Module Operad Categories -/

namespace CategoryTheory

/-- An object of the associative operad category $\mathrm{Assoc}^\otimes$ (Lurie HA
Definition 4.1.1.3), given by a pointed finite set `base : PointedFinSet.{u}`. -/
@[ext] structure AssocCat : Type u where
  /-- Underlying object of `PointedFinSet.{u}`. -/
  base : PointedFinSet.{u}

namespace AssocCat

/-- The object $\langle n \rangle$ of `AssocCat.{u}`. -/
abbrev mkObj (n : ℕ) : AssocCat.{u} := ⟨PointedFinSet.mkObj n⟩

/-- A morphism in `AssocCat.{u}`: a morphism `toPointedFinSet` in `PointedFinSet.{u}` together
with a strict linear order `lt` on each non-basepoint fiber. -/
@[ext] structure Hom (m n : AssocCat.{u}) : Type u where
  /-- Underlying morphism in `PointedFinSet.{u}`. -/
  toPointedFinSet : m.base ⟶ n.base
  /-- Strict linear order on each non-basepoint fiber (false outside same non-basepoint fiber). -/
  lt : Fin m.base.arity.down → Fin m.base.arity.down → Prop
  /-- Comparable elements lie in the same non-basepoint fiber. -/
  lt_same_fiber : ∀ {i₁ i₂}, lt i₁ i₂ →
    ∃ j, toPointedFinSet.toFun.down (some i₁) = some j ∧
      toPointedFinSet.toFun.down (some i₂) = some j
  /-- Irreflexivity of `lt`. -/
  lt_irrefl : ∀ i, ¬ lt i i
  /-- Transitivity of `lt`. -/
  lt_trans : ∀ {i₁ i₂ i₃}, lt i₁ i₂ → lt i₂ i₃ → lt i₁ i₃
  /-- Trichotomy on each non-basepoint fiber. -/
  lt_trichotomous : ∀ {j i₁ i₂},
    toPointedFinSet.toFun.down (some i₁) = some j →
    toPointedFinSet.toFun.down (some i₂) = some j →
    lt i₁ i₂ ∨ i₁ = i₂ ∨ lt i₂ i₁

/-- Identity morphism in `AssocCat.{u}`. -/
@[expose] def idHom (m : AssocCat.{u}) : Hom m m where
  toPointedFinSet := 𝟙 m.base
  lt _ _ := False
  lt_same_fiber h := False.elim h
  lt_irrefl _ h := h
  lt_trans h _ := False.elim h
  lt_trichotomous h₁ h₂ := Or.inr (Or.inl (Option.some.inj (h₁.trans h₂.symm)))

/-- Lexicographic composition of morphisms in `AssocCat.{u}`. -/
@[expose] def compHom {k m n : AssocCat.{u}} (f : Hom k m) (g : Hom m n) : Hom k n where
  toPointedFinSet := f.toPointedFinSet ≫ g.toPointedFinSet
  lt i₁ i₂ :=
    (∃ j₁ j₂, f.toPointedFinSet.toFun.down (some i₁) = some j₁ ∧
      f.toPointedFinSet.toFun.down (some i₂) = some j₂ ∧ g.lt j₁ j₂) ∨
    (f.lt i₁ i₂ ∧ ∃ l, (f.toPointedFinSet ≫ g.toPointedFinSet).toFun.down (some i₁) = some l)
  lt_same_fiber {i₁ i₂} h := by
    rcases h with ⟨j₁, j₂, h₁, h₂, hg⟩ | ⟨hf, l, hl⟩
    · obtain ⟨l, gl₁, gl₂⟩ := g.lt_same_fiber hg
      exact ⟨l, by simp [h₁, gl₁], by simp [h₂, gl₂]⟩
    · obtain ⟨j, h₁, h₂⟩ := f.lt_same_fiber hf
      simp only [PointedFinSet.comp_apply, h₁] at hl
      exact ⟨l, by simp [h₁, hl], by simp [h₂, hl]⟩
  lt_irrefl i h := by
    rcases h with ⟨j₁, j₂, h₁, h₂, hg⟩ | ⟨hf, -⟩
    · exact g.lt_irrefl j₁ (Option.some.inj (h₁.symm.trans h₂) ▸ hg)
    · exact f.lt_irrefl i hf
  lt_trans {i₁ i₂ i₃} h₁₂ h₂₃ := by
    rcases h₁₂ with ⟨j₁, j₂, f₁, f₂, g₁₂⟩ | ⟨f₁₂, l, hl⟩
    · rcases h₂₃ with ⟨j₂', j₃, f₂', f₃, g₂₃⟩ | ⟨f₂₃, -⟩
      · exact Or.inl ⟨j₁, j₃, f₁, f₃,
          g.lt_trans g₁₂ ((Option.some.inj (f₂'.symm.trans f₂)) ▸ g₂₃)⟩
      · obtain ⟨j₂', f₂', f₃⟩ := f.lt_same_fiber f₂₃
        exact Or.inl ⟨j₁, j₂, f₁, (Option.some.inj (f₂'.symm.trans f₂)) ▸ f₃, g₁₂⟩
    · obtain ⟨j, f₁, f₂⟩ := f.lt_same_fiber f₁₂
      rcases h₂₃ with ⟨j₂', j₃, f₂', f₃, g₂₃⟩ | ⟨f₂₃, -⟩
      · exact Or.inl ⟨j, j₃, f₁, f₃, (Option.some.inj (f₂'.symm.trans f₂)) ▸ g₂₃⟩
      · exact Or.inr ⟨f.lt_trans f₁₂ f₂₃, l, hl⟩
  lt_trichotomous {l i₁ i₂} h₁ h₂ := by
    simp only [PointedFinSet.comp_apply] at h₁ h₂
    cases f₁ : f.toPointedFinSet.toFun.down (some i₁) with
    | none => rw [f₁, PointedFinSet.hom_map_none] at h₁; exact nomatch h₁
    | some j₁ =>
      cases f₂ : f.toPointedFinSet.toFun.down (some i₂) with
      | none => rw [f₂, PointedFinSet.hom_map_none] at h₂; exact nomatch h₂
      | some j₂ =>
        rw [f₁] at h₁; rw [f₂] at h₂
        rcases g.lt_trichotomous h₁ h₂ with g₁₂ | rfl | g₂₁
        · exact Or.inl (Or.inl ⟨j₁, j₂, rfl, rfl, g₁₂⟩)
        · rcases f.lt_trichotomous f₁ f₂ with f₁₂ | rfl | f₂₁
          · exact Or.inl (Or.inr ⟨f₁₂, l, by simp [f₁, h₁]⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨f₂₁, l, by simp [f₂, h₂]⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨j₂, j₁, rfl, rfl, g₂₁⟩))

/-- Category instance on `AssocCat.{u}`. -/
instance : Category AssocCat.{u} where
  Hom := Hom
  id := idHom
  comp := compHom
  id_comp f := by
    ext : 1
    · exact Category.id_comp f.toPointedFinSet
    · funext i₁ i₂; apply propext; constructor
      · rintro (⟨j₁, j₂, h₁, h₂, hf⟩ | ⟨h, -⟩)
        · exact (Option.some.inj h₁) ▸ (Option.some.inj h₂) ▸ hf
        · exact False.elim h
      · exact fun hf ↦ Or.inl ⟨i₁, i₂, rfl, rfl, hf⟩
  comp_id f := by
    ext : 1
    · exact Category.comp_id f.toPointedFinSet
    · funext i₁ i₂; apply propext; constructor
      · rintro (⟨_, _, _, _, h⟩ | ⟨hf, -⟩)
        · exact False.elim h
        · exact hf
      · intro hf; obtain ⟨j, h₁, -⟩ := f.lt_same_fiber hf
        exact Or.inr ⟨hf, j, by simp [idHom, h₁]⟩
  assoc f g h := by
    ext : 1
    · exact Category.assoc f.toPointedFinSet g.toPointedFinSet h.toPointedFinSet
    · funext i₁ i₂; apply propext; constructor
      · rintro (⟨k₁, k₂, fg₁, fg₂, hh⟩ | ⟨hfg, l, hl⟩)
        · simp only [compHom, PointedFinSet.comp_apply] at fg₁ fg₂
          cases f₁ : f.toPointedFinSet.toFun.down (some i₁) with
          | none => rw [f₁, PointedFinSet.hom_map_none] at fg₁; exact nomatch fg₁
          | some j₁ =>
            cases f₂ : f.toPointedFinSet.toFun.down (some i₂) with
            | none => rw [f₂, PointedFinSet.hom_map_none] at fg₂; exact nomatch fg₂
            | some j₂ =>
              rw [f₁] at fg₁; rw [f₂] at fg₂
              exact Or.inl ⟨j₁, j₂, f₁, f₂, Or.inl ⟨k₁, k₂, fg₁, fg₂, hh⟩⟩
        · rcases hfg with ⟨j₁, j₂, f₁, f₂, hg⟩ | ⟨hf, -⟩
          · exact Or.inl ⟨j₁, j₂, f₁, f₂, Or.inr ⟨hg, l, by
              simpa [compHom, PointedFinSet.comp_apply, f₁] using hl⟩⟩
          · exact Or.inr ⟨hf, l, by simpa [compHom, PointedFinSet.comp_apply] using hl⟩
      · rintro (⟨j₁, j₂, f₁, f₂, hgh⟩ | ⟨hf, l, hl⟩)
        · rcases hgh with ⟨k₁, k₂, g₁, g₂, hh⟩ | ⟨hg, l, hl⟩
          · exact Or.inl ⟨k₁, k₂, by simp [compHom, f₁, g₁], by simp [compHom, f₂, g₂], hh⟩
          · exact Or.inr ⟨Or.inl ⟨j₁, j₂, f₁, f₂, hg⟩, l, by
              simpa [compHom, PointedFinSet.comp_apply, f₁] using hl⟩
        · exact Or.inr ⟨Or.inr ⟨hf, by
            obtain ⟨j, h₁, -⟩ := f.lt_same_fiber hf
            simp only [compHom, PointedFinSet.comp_apply, h₁] at hl
            cases g₁ : g.toPointedFinSet.toFun.down (some j) with
            | none => rw [g₁, PointedFinSet.hom_map_none] at hl; exact nomatch hl
            | some k => exact ⟨k, by simp [h₁, g₁]⟩⟩, l, by
            simpa [compHom, PointedFinSet.comp_apply] using hl⟩

/-- Forgetful functor `AssocCat.{u} ⥤ PointedFinSet.{u}`. -/
@[expose] def toPointedFinSet : AssocCat.{u} ⥤ PointedFinSet.{u} where
  obj m := m.base; map f := f.toPointedFinSet

private def Hom.fiberRel {m n : AssocCat.{u}} (f : Hom m n) (j : Fin n.base.arity.down)
    (a b : {i : Fin m.base.arity.down // f.toPointedFinSet.toFun.down (some i) = some j}) : Prop :=
  f.lt a.1 b.1 ∨ a = b
private lemma Hom.fiberRel_trans {m n : AssocCat.{u}} (f : Hom m n) (j : Fin n.base.arity.down) :
    IsTrans _ (f.fiberRel j) := ⟨fun _ _ _ h₁ h₂ ↦ by
  rcases h₁ with h₁ | rfl <;> rcases h₂ with h₂ | rfl
  · exact Or.inl (f.lt_trans h₁ h₂)
  · exact Or.inl h₁
  · exact Or.inl h₂
  · exact Or.inr rfl⟩
private lemma Hom.fiberRel_antisymm {m n : AssocCat.{u}} (f : Hom m n)
    (j : Fin n.base.arity.down) : Std.Antisymm (f.fiberRel j) := ⟨fun a _ h₁ h₂ ↦ by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact absurd (f.lt_trans h₁ h₂) (f.lt_irrefl a.1)
    · rfl
  · rfl⟩
private lemma Hom.fiberRel_total {m n : AssocCat.{u}} (f : Hom m n)
    (j : Fin n.base.arity.down) : Std.Total (f.fiberRel j) := ⟨fun a b ↦ by
  rcases f.lt_trichotomous a.2 b.2 with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Subtype.ext h))
  · exact Or.inr (Or.inl h)⟩

/-- The strictly ordered list of elements in the fiber of `f : AssocCat.Hom m n` over `some j`. -/
noncomputable def Hom.fiberList {m n : AssocCat.{u}} (f : Hom m n) (j : Fin n.base.arity.down) :
    List (Fin m.base.arity.down) :=
  let _ := Classical.decRel (f.fiberRel j); let _ := f.fiberRel_trans j
  let _ := f.fiberRel_antisymm j; let _ := f.fiberRel_total j
  (Finset.univ.sort (f.fiberRel j)).map Subtype.val

lemma Hom.mem_fiberList_iff {m n : AssocCat.{u}} (f : Hom m n) (j : Fin n.base.arity.down)
    (i : Fin m.base.arity.down) :
    i ∈ f.fiberList j ↔ f.toPointedFinSet.toFun.down (some i) = some j := by
  let _ := Classical.decRel (f.fiberRel j); let _ := f.fiberRel_trans j
  let _ := f.fiberRel_antisymm j; let _ := f.fiberRel_total j
  simp only [Hom.fiberList, List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and,
    Subtype.exists]
  exact ⟨fun ⟨_, hi', hEq⟩ ↦ hEq ▸ hi', fun hi ↦ ⟨i, hi, rfl⟩⟩

lemma Hom.fiberList_id (m : AssocCat.{u}) (j : Fin m.base.arity.down) :
    (𝟙 m : m ⟶ m).fiberList j = [j] := by
  let _ := Classical.decRel ((𝟙 m : m ⟶ m).fiberRel j)
  let _ := (𝟙 m : m ⟶ m).fiberRel_trans j
  let _ := (𝟙 m : m ⟶ m).fiberRel_antisymm j; let _ := (𝟙 m : m ⟶ m).fiberRel_total j
  have hsub : Subsingleton {i : Fin m.base.arity.down //
      (𝟙 m : m ⟶ m).toPointedFinSet.toFun.down (some i) = some j} :=
    ⟨fun a b ↦ Subtype.ext (Option.some.inj (a.2.trans b.2.symm))⟩
  have hcard : (Finset.univ.sort ((𝟙 m : m ⟶ m).fiberRel j)).length = 1 := by
    rw [Finset.length_sort, Finset.card_univ]
    have : Unique {i : Fin m.base.arity.down //
        (𝟙 m : m ⟶ m).toPointedFinSet.toFun.down (some i) = some j} :=
      ⟨⟨⟨j, rfl⟩⟩, fun a ↦ Subsingleton.elim a _⟩
    exact Fintype.card_unique
  cases hl : ((𝟙 m : m ⟶ m).fiberList j) with
  | nil => have := congrArg List.length hl; simp [Hom.fiberList, hcard] at this
  | cons a t =>
    have ht : t = [] := by
      have hlen := congrArg List.length hl
      rw [Hom.fiberList, List.length_map, hcard] at hlen
      exact List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen.symm)
    subst ht
    rw [Option.some.inj (((𝟙 m : m ⟶ m).mem_fiberList_iff j a).1 (by simp [hl]))]

end AssocCat

/-- Parametric module operad category (`isLeft = true` gives $\mathcal{LM}^\otimes$, `isLeft =
false` gives $\mathcal{RM}^\otimes$, Lurie HA Definition 4.2.1.7): a pointed finite set with color
assignment (`false` = algebra $\mathfrak{a}$, `true` = module $\mathfrak{m}$). -/
@[ext] structure ModCat (isLeft : Bool) : Type u where
  /-- Underlying object of `PointedFinSet.{u}`. -/
  base : PointedFinSet.{u}
  /-- Color assignment (`false` = algebra color $\mathfrak{a}$, `true` = module color
  $\mathfrak{m}$). -/
  isMod : Fin base.arity.down → Bool

namespace ModCat

/-- A morphism in `ModCat isLeft`: an `AssocCat` morphism whose algebra fibers have only algebra
colors and whose module fibers have a unique module color that is greatest (`isLeft = true`) or
least (`isLeft = false`) in the fiber linear order. -/
@[ext] structure Hom {isLeft : Bool} (m n : ModCat.{u} isLeft) : Type u where
  /-- Underlying morphism in `AssocCat.{u}`. -/
  toAssoc : AssocCat.mk m.base ⟶ AssocCat.mk n.base
  /-- Algebra fibers contain only algebra colors. -/
  alg_fiber : ∀ {j : Fin n.base.arity.down}, n.isMod j = false →
    ∀ i : Fin m.base.arity.down, toAssoc.toPointedFinSet.toFun.down (some i) = some j →
      m.isMod i = false
  /-- Each module fiber contains a unique module-colored preimage. -/
  mod_fiber : ∀ {j : Fin n.base.arity.down}, n.isMod j = true →
    ∃! i₀ : Fin m.base.arity.down,
      toAssoc.toPointedFinSet.toFun.down (some i₀) = some j ∧ m.isMod i₀ = true
  /-- Extremality of the unique module-colored preimage in its fiber. -/
  mod_extremal : ∀ {j : Fin n.base.arity.down}, n.isMod j = true →
    ∀ {i₀ i : Fin m.base.arity.down},
      toAssoc.toPointedFinSet.toFun.down (some i₀) = some j → m.isMod i₀ = true →
      toAssoc.toPointedFinSet.toFun.down (some i) = some j → i ≠ i₀ →
      if isLeft then toAssoc.lt i i₀ else toAssoc.lt i₀ i

/-- Identity morphism in `ModCat isLeft`. -/
@[expose] def idHom {isLeft : Bool} (m : ModCat.{u} isLeft) : Hom m m where
  toAssoc := 𝟙 (AssocCat.mk m.base)
  alg_fiber hj i hi := by obtain rfl : i = _ := Option.some.inj hi; exact hj
  mod_fiber hj := ⟨_, ⟨rfl, hj⟩, fun _ h ↦ Option.some.inj h.1⟩
  mod_extremal := by
    intro _ _ _ _ h₀ _ h hne; exact absurd (Option.some.inj (h.trans h₀.symm)) hne

/-- Composition of morphisms in `ModCat isLeft`. -/
@[expose] def compHom {isLeft : Bool} {k m n : ModCat.{u} isLeft} (f : Hom k m) (g : Hom m n) :
    Hom k n where
  toAssoc := f.toAssoc ≫ g.toAssoc
  alg_fiber {l} hl i hi := by
    change g.toAssoc.toPointedFinSet.toFun.down
      (f.toAssoc.toPointedFinSet.toFun.down (some i)) = some l at hi
    cases hf : f.toAssoc.toPointedFinSet.toFun.down (some i) with
    | none => rw [hf, PointedFinSet.hom_map_none] at hi; exact nomatch hi
    | some j => rw [hf] at hi; exact f.alg_fiber (g.alg_fiber hl j hi) i hf
  mod_fiber {l} hl := by
    obtain ⟨j₀, ⟨hj₀, hmj₀⟩, hj₀_uniq⟩ := g.mod_fiber hl
    obtain ⟨i₀, ⟨hi₀, hki₀⟩, hi₀_uniq⟩ := f.mod_fiber hmj₀
    refine ⟨i₀, ⟨by simp [CategoryStruct.comp, AssocCat.compHom, hi₀, hj₀], hki₀⟩,
      fun i ⟨hi, hki⟩ ↦ ?_⟩
    change g.toAssoc.toPointedFinSet.toFun.down
      (f.toAssoc.toPointedFinSet.toFun.down (some i)) = some l at hi
    cases hf : f.toAssoc.toPointedFinSet.toFun.down (some i) with
    | none => rw [hf, PointedFinSet.hom_map_none] at hi; exact nomatch hi
    | some j =>
      rw [hf] at hi
      have hmj : m.isMod j = true := by
        cases hm : m.isMod j with
        | false => exact absurd (f.alg_fiber hm i hf) (by simp [hki])
        | true => rfl
      exact hi₀_uniq i ⟨(hj₀_uniq j ⟨hi, hmj⟩) ▸ hf, hki⟩
  mod_extremal {l} hl {i₀ i} hi₀ hki₀ hi hne := by
    change g.toAssoc.toPointedFinSet.toFun.down
      (f.toAssoc.toPointedFinSet.toFun.down (some i₀)) = some l at hi₀
    change g.toAssoc.toPointedFinSet.toFun.down
      (f.toAssoc.toPointedFinSet.toFun.down (some i)) = some l at hi
    cases hf₀ : f.toAssoc.toPointedFinSet.toFun.down (some i₀) with
    | none => rw [hf₀, PointedFinSet.hom_map_none] at hi₀; exact nomatch hi₀
    | some j₀ =>
      cases hf : f.toAssoc.toPointedFinSet.toFun.down (some i) with
      | none => rw [hf, PointedFinSet.hom_map_none] at hi; exact nomatch hi
      | some j =>
        rw [hf₀] at hi₀; rw [hf] at hi
        have hmj₀ : m.isMod j₀ = true := by
          cases hm : m.isMod j₀ with
          | false => exact absurd (f.alg_fiber hm i₀ hf₀) (by simp [hki₀])
          | true => rfl
        cases isLeft with
        | true =>
          by_cases hj : j = j₀
          · subst hj; exact Or.inr ⟨f.mod_extremal hmj₀ hf₀ hki₀ hf hne, l,
              by simp [CategoryStruct.comp, hf, hi]⟩
          · exact Or.inl ⟨j, j₀, hf, hf₀, g.mod_extremal hl hi₀ hmj₀ hi hj⟩
        | false =>
          by_cases hj : j = j₀
          · subst hj; exact Or.inr ⟨f.mod_extremal hmj₀ hf₀ hki₀ hf hne, l,
              by simp [CategoryStruct.comp, hf₀, hi₀]⟩
          · exact Or.inl ⟨j₀, j, hf₀, hf, g.mod_extremal hl hi₀ hmj₀ hi hj⟩

/-- Category instance on `ModCat.{u} isLeft`. -/
instance (isLeft : Bool) : Category (ModCat.{u} isLeft) where
  Hom := Hom; id := idHom; comp := compHom
  id_comp f := Hom.ext (Category.id_comp f.toAssoc)
  comp_id f := Hom.ext (Category.comp_id f.toAssoc)
  assoc f g h := Hom.ext (Category.assoc f.toAssoc g.toAssoc h.toAssoc)
/-- Forgetful functor `ModCat.{u} isLeft ⥤ AssocCat.{u}`. -/
@[expose] def toAssoc (isLeft : Bool) : ModCat.{u} isLeft ⥤ AssocCat.{u} where
  obj m := ⟨m.base⟩; map f := f.toAssoc
/-- Forgetful functor `ModCat.{u} isLeft ⥤ PointedFinSet.{u}`. -/
@[expose] def toPointedFinSet (isLeft : Bool) : ModCat.{u} isLeft ⥤ PointedFinSet.{u} where
  obj m := m.base; map f := f.toAssoc.toPointedFinSet

end ModCat

/-- The left-module operad category $\mathcal{LM}^\otimes$ (Lurie HA Definition 4.2.1.7). -/
abbrev LModCat : Type u := ModCat.{u} true
/-- The right-module operad category $\mathcal{RM}^\otimes$ (Lurie HA Definition 4.2.1.7). -/
abbrev RModCat : Type u := ModCat.{u} false
/-- Canonical algebra-color inclusion `AssocCat.{u} ⥤ ModCat.{u} isLeft`. -/
@[expose] def assocToMod (isLeft : Bool) : AssocCat.{u} ⥤ ModCat.{u} isLeft where
  obj m := ⟨m.base, fun _ ↦ false⟩
  map f := ModCat.Hom.mk f (fun _ _ _ ↦ rfl) (fun h ↦ Bool.noConfusion h)
    (fun h ↦ Bool.noConfusion h)
  map_id _ := ModCat.Hom.ext rfl
  map_comp _ _ := ModCat.Hom.ext rfl
/-- Canonical algebra-color inclusion `AssocCat.{u} ⥤ LModCat.{u}`. -/
abbrev assocToLMod : AssocCat.{u} ⥤ LModCat.{u} := assocToMod.{u} true
/-- Canonical algebra-color inclusion `AssocCat.{u} ⥤ RModCat.{u}`. -/
abbrev assocToRMod : AssocCat.{u} ⥤ RModCat.{u} := assocToMod.{u} false

end CategoryTheory

namespace SSet

/-! ### 0b. Nerves of $\mathrm{Assoc}^\otimes$, $\mathcal{LM}^\otimes$, $\mathcal{RM}^\otimes$ and
Endomorphism $\mathcal{LM}$-Operad -/

/-- The associative $\infty$-operad $N(\mathrm{Assoc}^\otimes)$. -/
abbrev assocOperad : SSet.{u} := nerve AssocCat.{u}
/-- The left-module $\infty$-operad $N(\mathcal{LM}^\otimes)$. -/
abbrev lModOperad : SSet.{u} := nerve LModCat.{u}
/-- The right-module $\infty$-operad $N(\mathcal{RM}^\otimes)$. -/
abbrev rModOperad : SSet.{u} := nerve RModCat.{u}
/-- Canonical projection `assocOperad ⟶ nerve PointedFinSet`. -/
abbrev assocOperadProj : assocOperad.{u} ⟶ nerve PointedFinSet.{u} :=
  CategoryTheory.nerveMap AssocCat.toPointedFinSet.{u}
/-- Canonical projection `lModOperad ⟶ nerve PointedFinSet`. -/
abbrev lModOperadProj : lModOperad.{u} ⟶ nerve PointedFinSet.{u} :=
  CategoryTheory.nerveMap (ModCat.toPointedFinSet.{u} true)
/-- Canonical projection `rModOperad ⟶ nerve PointedFinSet`. -/
abbrev rModOperadProj : rModOperad.{u} ⟶ nerve PointedFinSet.{u} :=
  CategoryTheory.nerveMap (ModCat.toPointedFinSet.{u} false)
/-- Canonical algebra inclusion `assocOperad ⟶ lModOperad`. -/
abbrev assocToLModMap : assocOperad.{u} ⟶ lModOperad.{u} :=
  CategoryTheory.nerveMap assocToLMod.{u}
/-- Canonical algebra inclusion `assocOperad ⟶ rModOperad`. -/
abbrev assocToRModMap : assocOperad.{u} ⟶ rModOperad.{u} :=
  CategoryTheory.nerveMap assocToRMod.{u}

/-- The algebra inclusion `assocToMod isLeft` induces a morphism of $\infty$-operads over
`nerve PointedFinSet` (since `AssocCat` forms a cosieve inside `ModCat isLeft`). -/
theorem assocToMod_isInfinityOperadMorphism (isLeft : Bool) :
    IsInfinityOperadMorphism assocOperadProj.{u}
      (CategoryTheory.nerveMap (ModCat.toPointedFinSet.{u} isLeft))
      (CategoryTheory.nerveMap (assocToMod.{u} isLeft)) := by
  have hcomp : CategoryTheory.nerveMap (assocToMod.{u} isLeft) ≫
      CategoryTheory.nerveMap (ModCat.toPointedFinSet.{u} isLeft) = assocOperadProj.{u} := by
    ext k s; rfl
  refine (isInfinityOperadMorphism_iff ..).2 ⟨hcomp, fun {x y} e _ hcoc ↦ ?_⟩
  rw [Edge.isCocartesian_iff_hornFilling_zero] at hcoc ⊢
  intro n σ₀ τ hcomm hedge
  let proj : nerve (ModCat.{u} isLeft) ⟶ assocOperad.{u} :=
    CategoryTheory.nerveMap (ModCat.toAssoc.{u} isLeft)
  have hret : CategoryTheory.nerveMap (assocToMod.{u} isLeft) ≫ proj = 𝟙 assocOperad.{u} := by
    ext k s; rfl
  have hfalse : ∀ (k : SimplexCategoryᵒᵖ) (s : (Λ[n + 2, 0] : SSet.{u}).obj k)
      (r : Fin (k.unop.len + 1)) (j : Fin ((σ₀.app k s).obj r).base.arity.down),
      ((σ₀.app k s).obj r).isMod j = false := by
    intro k s r j
    let a : Fin (n + 3) := stdSimplex.objEquiv s.1 r
    have hcard : Finset.card {(0 : Fin (n + 3)), 0, a} ≤ n + 2 := by
      calc Finset.card {(0 : Fin (n + 3)), 0, a} = Finset.card {(0 : Fin (n + 3)), a} := by simp
        _ ≤ 2 := Finset.card_le_two
        _ ≤ n + 2 := Nat.le_add_left 2 n
    let e0a := σ₀.app (op ⦋1⦌) (horn.edge (n + 2) 0 0 a (Fin.zero_le a) hcard)
    have h0eq : e0a.obj 0 = ((e.map (CategoryTheory.nerveMap (assocToMod isLeft))).edge).obj 0 := by
      have hv0 : (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
          (horn.edge (n + 2) 0 0 a (Fin.zero_le a) hcard) =
          (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
            (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) :=
        Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
      have h1 := congrArg (fun u ↦ (σ₀.app (op ⦋0⦌) u).obj 0) hv0
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hedge] at h1
      exact h1
    have haeq : e0a.obj 1 = (σ₀.app k s).obj r := by
      have hva : (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
          (horn.edge (n + 2) 0 0 a (Fin.zero_le a) hcard) =
          (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ k.unop r).op s :=
        Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
      have h1 := congrArg (fun u ↦ (σ₀.app (op ⦋0⦌) u).obj 0) hva
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h1
      exact h1
    have hsrc : ∀ i, (e0a.obj 0).isMod i = false := by rw [h0eq]; intro i; rfl
    have htgt : ∀ j' : Fin (e0a.obj 1).base.arity.down, (e0a.obj 1).isMod j' = false := fun j' ↦ by
      cases hm : (e0a.obj 1).isMod j' with
      | false => rfl
      | true =>
        obtain ⟨i₀, ⟨_, hi₀⟩, -⟩ := (e0a.map' 0 1).mod_fiber hm
        exact absurd hi₀ (by simp [hsrc i₀])
    generalize hz : (σ₀.app k s).obj r = z at haeq j ⊢
    subst haeq; exact htgt j
  have hsec : σ₀ ≫ proj ≫ CategoryTheory.nerveMap (assocToMod.{u} isLeft) = σ₀ := by
    have hwhisker : ∀ {k : ℕ} (a : ComposableArrows (ModCat.{u} isLeft) k),
        (∀ r j, (a.obj r).isMod j = false) →
        (a ⋙ ModCat.toAssoc isLeft) ⋙ assocToMod isLeft = a :=
      fun a ha ↦ by
        refine ComposableArrows.ext
          (fun r ↦ ModCat.ext rfl (heq_of_eq (funext fun j ↦ (ha r j).symm)))
          fun r hr ↦ ModCat.Hom.ext ?_
        have h1 : ∀ {x y : ModCat.{u} isLeft} (e : x = y), (eqToHom e).toAssoc =
            eqToHom (congrArg (fun z ↦ AssocCat.mk z.base) e) := fun e ↦ by subst e; rfl
        have h2 : ∀ {x y z : ModCat.{u} isLeft} (f : x ⟶ y) (g : y ⟶ z),
            (f ≫ g).toAssoc = f.toAssoc ≫ g.toAssoc := fun _ _ ↦ rfl
        rw [h2, h2, h1, h1]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    ext k s; exact hwhisker (σ₀.app k s) (hfalse k s)
  have hcomm' : (σ₀ ≫ proj) ≫ assocOperadProj.{u} = Λ[n + 2, 0].ι ≫ τ := by
    calc (σ₀ ≫ proj) ≫ assocOperadProj.{u}
        = (σ₀ ≫ proj ≫ CategoryTheory.nerveMap (assocToMod.{u} isLeft)) ≫
            CategoryTheory.nerveMap (ModCat.toPointedFinSet.{u} isLeft) := by
          rw [← hcomp]; simp only [Category.assoc]
      _ = Λ[n + 2, 0].ι ≫ τ := by rw [hsec, hcomm]
  have hedge' : (σ₀ ≫ proj).app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) = e.edge := by
    change proj.app _ (σ₀.app _ _) = e.edge
    rw [hedge]; exact ConcreteCategory.congr_hom (NatTrans.congr_app hret (op ⦋1⦌)) e.edge
  obtain ⟨σ', hσ'₁, hσ'₂⟩ := hcoc n (σ₀ ≫ proj) τ hcomm' hedge'
  exact ⟨σ' ≫ CategoryTheory.nerveMap (assocToMod.{u} isLeft),
    by rw [← Category.assoc, hσ'₁, Category.assoc, hsec], by rw [Category.assoc, hcomp, hσ'₂]⟩

/-- `assocToLModMap` is a morphism of $\infty$-operads. -/
theorem assocToLMod_isInfinityOperadMorphism :
    IsInfinityOperadMorphism assocOperadProj.{u} lModOperadProj.{u} assocToLModMap.{u} :=
  assocToMod_isInfinityOperadMorphism true
/-- `assocToRModMap` is a morphism of $\infty$-operads. -/
theorem assocToRMod_isInfinityOperadMorphism :
    IsInfinityOperadMorphism assocOperadProj.{u} rModOperadProj.{u} assocToRModMap.{u} :=
  assocToMod_isInfinityOperadMorphism false

/-! ### 0c. Endomorphism $\mathcal{LM}$-Operad, $\infty$-Monads, and Eilenberg–Moore Modules -/

private noncomputable def endMul {C : SSet.{u}} {r : ℕ}
    (f g : ((ihom C).obj C) _⦋r⦌) : ((ihom C).obj C) _⦋r⦌ :=
  (ihomObjEquiv C C).symm (lift (ihomObjEquiv C C g) (snd C Δ[r]) ≫ ihomObjEquiv C C f)
private noncomputable def endOne (C : SSet.{u}) (r : ℕ) : ((ihom C).obj C) _⦋r⦌ :=
  (ihomObjEquiv C C).symm (fst C Δ[r])
private noncomputable def endAct {C : SSet.{u}} {r : ℕ}
    (f : ((ihom C).obj C) _⦋r⦌) (x : C _⦋r⦌) : C _⦋r⦌ :=
  yonedaEquiv (lift (yonedaEquiv.symm x) (𝟙 Δ[r]) ≫ ihomObjEquiv C C f)
private noncomputable def endProd {C : SSet.{u}} {r : ℕ}
    (l : List (((ihom C).obj C) _⦋r⦌)) : ((ihom C).obj C) _⦋r⦌ :=
  l.foldr endMul (endOne C r)

private lemma endMul_one {C : SSet.{u}} {r : ℕ} (f : ((ihom C).obj C) _⦋r⦌) :
    endMul f (endOne C r) = f :=
  (ihomObjEquiv C C).injective (by simp [endMul, endOne, lift_fst_snd])
private lemma endAct_one {C : SSet.{u}} {r : ℕ} (x : C _⦋r⦌) : endAct (endOne C r) x = x :=
  yonedaEquiv.symm.injective (by simp [endAct, endOne])
private lemma endOne_map {C : SSet.{u}} {m r : ℕ} (φ : ⦋m⦌ ⟶ ⦋r⦌) :
    ((ihom C).obj C).map φ.op (endOne C r) = endOne C m :=
  (ihomObjEquiv C C).injective (by simp [endOne])
private lemma endMul_map {C : SSet.{u}} {m r : ℕ} (φ : ⦋m⦌ ⟶ ⦋r⦌)
    (f g : ((ihom C).obj C) _⦋r⦌) : ((ihom C).obj C).map φ.op (endMul f g) =
      endMul (((ihom C).obj C).map φ.op f) (((ihom C).obj C).map φ.op g) :=
  (ihomObjEquiv C C).injective (by simp only [ihomObjEquiv_map, endMul, Equiv.apply_symm_apply,
    comp_lift_assoc, whiskerLeft_snd, ← lift_whiskerLeft_assoc])
private lemma endProd_map {C : SSet.{u}} {m r : ℕ} (φ : ⦋m⦌ ⟶ ⦋r⦌)
    (l : List (((ihom C).obj C) _⦋r⦌)) :
    ((ihom C).obj C).map φ.op (endProd l) = endProd (l.map (((ihom C).obj C).map φ.op)) := by
  induction l with
  | nil => exact endOne_map φ
  | cons a t ih => rw [endProd, List.map_cons, List.foldr_cons, endMul_map, ← endProd, ih]; rfl
private lemma endAct_map {C : SSet.{u}} {m r : ℕ} (φ : ⦋m⦌ ⟶ ⦋r⦌)
    (f : ((ihom C).obj C) _⦋r⦌) (x : C _⦋r⦌) :
    C.map φ.op (endAct f x) = endAct (((ihom C).obj C).map φ.op f) (C.map φ.op x) := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_naturality_left, endAct, endAct, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, ihomObjEquiv_map, ← yonedaEquiv_symm_naturality_left,
    comp_lift_assoc, Category.comp_id]
  conv_lhs => rw [← Category.id_comp (SSet.stdSimplex.map φ)]
  rw [← lift_whiskerLeft_assoc, Category.id_comp]

private def initIncl {r s : ℕ} (hrs : r ≤ s) : ⦋r⦌ ⟶ ⦋s⦌ :=
  SimplexCategory.Hom.mk ⟨fun t ↦ ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.succ_le_succ hrs)⟩,
    fun _ _ h ↦ h⟩
private def subOp {m k : ℕ} (φ : ⦋m⦌ ⟶ ⦋k⦌) (r : Fin (m + 1)) : ⦋r.1⦌ ⟶ ⦋(φ.toOrderHom r).1⦌ :=
  SimplexCategory.Hom.mk ⟨fun t ↦
    ⟨(φ.toOrderHom ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.succ_le_of_lt r.2)⟩).1,
      Nat.lt_succ_of_le (φ.toOrderHom.monotone (Fin.mk_le_mk.2 (Nat.le_of_lt_succ t.2)))⟩,
    fun _ _ h ↦ φ.toOrderHom.monotone h⟩

private noncomputable def evalEndLModFiber {C : SSet.{u}} {r : ℕ} {m n : LModCat.{u}}
    (f : m ⟶ n) (v : ℕ → Option (((ihom C).obj C) _⦋r⦌ ⊕ C _⦋r⦌))
    (j : ℕ) : Option (((ihom C).obj C) _⦋r⦌ ⊕ C _⦋r⦌) :=
  if h : j < n.base.arity.down then
    if hm : n.isMod ⟨j, h⟩ = false then
      some (Sum.inl (endProd ((f.toAssoc.fiberList ⟨j, h⟩).map fun i ↦
        (v i.1).bind Sum.getLeft? |>.getD (endOne C r))))
    else
      let i₀ := (f.mod_fiber (Bool.eq_true_of_not_eq_false hm)).choose
      match v i₀.1 with
      | some (Sum.inr x) =>
        let algL := (f.toAssoc.fiberList ⟨j, h⟩).filter (fun i ↦ decide (i ≠ i₀))
        some (Sum.inr (endAct (endProd (algL.map fun i ↦
          (v i.1).bind Sum.getLeft? |>.getD (endOne C r))) x))
      | _ => none
  else none

private lemma evalEndLModFiber_map {C : SSet.{u}} {p r : ℕ} (φ : ⦋p⦌ ⟶ ⦋r⦌)
    {m n : LModCat.{u}} (f : m ⟶ n) (v : ℕ → Option (((ihom C).obj C) _⦋r⦌ ⊕ C _⦋r⦌)) (j : ℕ) :
    evalEndLModFiber f (fun i ↦ (v i).map (Sum.map (((ihom C).obj C).map φ.op) (C.map φ.op))) j =
      (evalEndLModFiber f v j).map (Sum.map (((ihom C).obj C).map φ.op) (C.map φ.op)) := by
  have hget (i : ℕ) : ((v i).map (Sum.map (((ihom C).obj C).map φ.op) (C.map φ.op))
      |>.bind Sum.getLeft?).getD (endOne C p) =
      ((ihom C).obj C).map φ.op (((v i).bind Sum.getLeft?).getD (endOne C r)) := by
    cases v i with
    | none => exact (endOne_map φ).symm
    | some s => cases s with | inl a => rfl | inr _ => exact (endOne_map φ).symm
  dsimp only [evalEndLModFiber]
  split_ifs with h hm
  · simp only [Option.map_some, Sum.map_inl, endProd_map, List.map_map]
    exact congrArg (some ∘ Sum.inl ∘ endProd) (List.map_congr_left fun i _ ↦ hget i.1)
  · set i₀ := (f.mod_fiber (Bool.eq_true_of_not_eq_false hm)).choose
    cases hv : v i₀.1 with
    | none => rfl
    | some s =>
      cases s with
      | inl _ => rfl
      | inr x =>
        simp only [Option.map_some, Sum.map_inr, endAct_map, endProd_map, List.map_map]
        exact congrArg (fun l ↦ some (Sum.inr (endAct (endProd l) (C.map φ.op x))))
          (List.map_congr_left fun i _ ↦ hget i.1)
  · rfl

private lemma evalEndLModFiber_id {C : SSet.{u}} {r : ℕ} {m : LModCat.{u}}
    (v : ℕ → Option (((ihom C).obj C) _⦋r⦌ ⊕ C _⦋r⦌))
    (hok : ∀ j : ℕ, if h : j < m.base.arity.down then
      (m.isMod ⟨j, h⟩ = false → ∃ a, v j = some (Sum.inl a)) ∧
      (m.isMod ⟨j, h⟩ = true → ∃ x, v j = some (Sum.inr x)) else v j = none)
    (j : ℕ) : evalEndLModFiber (𝟙 m) v j = v j := by
  dsimp only [evalEndLModFiber]; have hj := hok j
  split_ifs at hj ⊢ with h hm
  · obtain ⟨a, ha⟩ := hj.1 hm
    change some (Sum.inl (endProd (((AssocCat.idHom ⟨m.base⟩).fiberList ⟨j, h⟩).map _))) = _
    rw [show AssocCat.idHom ⟨m.base⟩ = 𝟙 (AssocCat.mk m.base) from rfl, AssocCat.Hom.fiberList_id]
    simp [ha, endProd, endMul_one]
  · have hmt : m.isMod ⟨j, h⟩ = true := Bool.eq_true_of_not_eq_false hm
    obtain ⟨x, hx⟩ := hj.2 hmt
    have hi₀ : ((ModCat.idHom m).mod_fiber hmt).choose = ⟨j, h⟩ :=
      Option.some.inj ((ModCat.idHom m).mod_fiber hmt).choose_spec.1.1
    change match v ((ModCat.idHom m).mod_fiber hmt).choose.1 with | _ => _ = _
    rw [hi₀, hx]
    change some (Sum.inr (endAct (endProd ((((AssocCat.idHom ⟨m.base⟩).fiberList ⟨j, h⟩).filter
      (fun i ↦ decide (i ≠ ⟨j, h⟩))).map _)) x)) = _
    rw [show AssocCat.idHom ⟨m.base⟩ = 𝟙 (AssocCat.mk m.base) from rfl, AssocCat.Hom.fiberList_id]
    simp [endProd, endAct_one]
  · exact hj.symm

@[ext] private structure EndLModSimplex (C : SSet.{u}) (k : ℕ) : Type u where
  base : lModOperad.{u} _⦋k⦌
  val : ∀ r : Fin (k + 1), ℕ → Option (((ihom C).obj C) _⦋r.1⦌ ⊕ C _⦋r.1⦌)
  color_ok : ∀ (r : Fin (k + 1)) (j : ℕ),
    if h : j < (base.obj r).base.arity.down then
      ((base.obj r).isMod ⟨j, h⟩ = false → ∃ a, val r j = some (Sum.inl a)) ∧
      ((base.obj r).isMod ⟨j, h⟩ = true → ∃ x, val r j = some (Sum.inr x))
    else val r j = none
  compat : ∀ (r s : Fin (k + 1)) (hrs : r ≤ s) (j : ℕ),
    (val s j).map (Sum.map (((ihom C).obj C).map (initIncl hrs).op) (C.map (initIncl hrs).op)) =
      evalEndLModFiber (base.map (homOfLE hrs)) (val r) j

/-- The canonical endomorphism $\mathcal{LM}$-operad $\mathrm{End}^{\mathcal{LM}}(C)$ of a
simplicial set `C` (Lurie HA §4.7.1). -/
noncomputable def endLModOperad (C : SSet.{u}) : SSet.{u} where
  obj k := EndLModSimplex C k.unop.len
  map {k m} φ := ↾fun τ ↦
    { base := lModOperad.{u}.map φ τ.base
      val r j := (τ.val (φ.unop.toOrderHom r) j).map
        (Sum.map (((ihom C).obj C).map (subOp φ.unop r).op) (C.map (subOp φ.unop r).op))
      color_ok r j := by
        have h := τ.color_ok (φ.unop.toOrderHom r) j
        change if hlt : j < (τ.base.obj (φ.unop.toOrderHom r)).base.arity.down then _ else _
        split_ifs at h ⊢ with hlt
        · exact ⟨fun h0 ↦ let ⟨a, ha⟩ := h.1 h0
              ⟨((ihom C).obj C).map (subOp φ.unop r).op a, by simp [ha]⟩,
            fun h1 ↦ let ⟨x, hx⟩ := h.2 h1; ⟨C.map (subOp φ.unop r).op x, by simp [hx]⟩⟩
        · simp [h]
      compat r s hrs j := by
        have hsub : initIncl hrs ≫ subOp φ.unop s =
            subOp φ.unop r ≫ initIncl (φ.unop.toOrderHom.monotone hrs) := by ext t; rfl
        have hL : ((τ.val (φ.unop.toOrderHom s) j).map
            (Sum.map (((ihom C).obj C).map (subOp φ.unop s).op) (C.map (subOp φ.unop s).op))).map
            (Sum.map (((ihom C).obj C).map (initIncl hrs).op) (C.map (initIncl hrs).op)) =
            ((τ.val (φ.unop.toOrderHom s) j).map
              (Sum.map (((ihom C).obj C).map (initIncl (φ.unop.toOrderHom.monotone hrs)).op)
                (C.map (initIncl (φ.unop.toOrderHom.monotone hrs)).op))).map
              (Sum.map (((ihom C).obj C).map (subOp φ.unop r).op) (C.map (subOp φ.unop r).op)) := by
          cases τ.val (φ.unop.toOrderHom s) j with
          | none => rfl
          | some x => cases x <;> simp only [Option.map_some, Sum.map_inl, Sum.map_inr,
              ← CategoryTheory.Functor.map_comp_apply, ← op_comp, hsub]
        rw [hL, τ.compat _ _ (φ.unop.toOrderHom.monotone hrs) j, ← evalEndLModFiber_map]; rfl }
  map_id k := ConcreteCategory.hom_ext _ _ fun τ ↦
    EndLModSimplex.ext (by simp) (funext fun r ↦ funext fun j ↦ by
      have hsub : (subOp (𝟙 k).unop r).op = 𝟙 (op ⦋r.1⦌) := Quiver.Hom.unop_inj (by ext t; rfl)
      change Option.map _ (τ.val r j) = τ.val r j
      cases τ.val r j with
      | none => rfl
      | some x => cases x with
        | inl a =>
          exact congrArg (some ∘ Sum.inl)
            ((ConcreteCategory.congr_hom (congrArg ((ihom C).obj C).map hsub) a).trans
              (ConcreteCategory.congr_hom (((ihom C).obj C).map_id _) a))
        | inr a =>
          exact congrArg (some ∘ Sum.inr)
            ((ConcreteCategory.congr_hom (congrArg C.map hsub) a).trans
              (ConcreteCategory.congr_hom (C.map_id _) a)))
  map_comp {k m l} φ ψ := ConcreteCategory.hom_ext _ _ fun τ ↦
    EndLModSimplex.ext (by simp) (funext fun r ↦ funext fun j ↦ by
      have hsub : (subOp (φ ≫ ψ).unop r).op =
          (subOp φ.unop (ψ.unop.toOrderHom r)).op ≫ (subOp ψ.unop r).op :=
        Quiver.Hom.unop_inj (by ext t; rfl)
      change Option.map _ (τ.val (φ.unop.toOrderHom (ψ.unop.toOrderHom r)) j) =
        Option.map _ (Option.map _ (τ.val (φ.unop.toOrderHom (ψ.unop.toOrderHom r)) j))
      cases τ.val (φ.unop.toOrderHom (ψ.unop.toOrderHom r)) j with
      | none => rfl
      | some x => cases x with
        | inl a =>
          exact congrArg (some ∘ Sum.inl)
            ((ConcreteCategory.congr_hom (congrArg ((ihom C).obj C).map hsub) a).trans
              (CategoryTheory.Functor.map_comp_apply _ _ _ _))
        | inr a =>
          exact congrArg (some ∘ Sum.inr)
            ((ConcreteCategory.congr_hom (congrArg C.map hsub) a).trans
              (CategoryTheory.Functor.map_comp_apply _ _ _ _)))

/-- Canonical projection `endLModProj C : endLModOperad C ⟶ lModOperad.{u}`. -/
noncomputable def endLModProj (C : SSet.{u}) : endLModOperad C ⟶ lModOperad.{u} where
  app _ := ↾EndLModSimplex.base
  naturality _ _ _ := rfl

/-- The $\infty$-category $\mathrm{Alg}_{\mathrm{Assoc}}(\mathrm{End}(C))$ of $\infty$-monads
on `C`: maps `assocOperad ⟶ endLModOperad C` over `assocToLModMap` sending inert edges to
`endLModProj C`-cocartesian edges. -/
noncomputable def monadInfty (C : SSet.{u}) :
    ((ihom assocOperad.{u}).obj (endLModOperad C)).Subcomplex where
  obj n := {σ | σ ∈ (ihomOver (endLModProj C) assocToLModMap.{u}).obj n ∧
    ∀ (i : Fin (n.unop.len + 1)) (x y : assocOperad.{u} _⦋0⦌) (e : assocOperad.{u}.Edge x y),
      IsInertEdge assocOperadProj.{u} e.edge →
      (e.map (ihomObj₀Equiv _ _ (((ihom assocOperad.{u}).obj (endLModOperad C)).map
        (SimplexCategory.const ⦋0⦌ n.unop i).op σ))).IsCocartesian (endLModProj C)}
  map {m n} f σ hσ := by
    refine ⟨(ihomOver (endLModProj C) assocToLModMap.{u}).map f hσ.1, fun i x y e hin ↦ ?_⟩
    have hf : f ≫ (SimplexCategory.const ⦋0⦌ n.unop i).op =
        (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom i)).op :=
      Quiver.Hom.unop_inj (by ext j; fin_cases j; rfl)
    rw [← CategoryTheory.Functor.map_comp_apply, hf]; exact hσ.2 (f.unop.toOrderHom i) x y e hin

/-- The $\infty$-category of pairs `(T, M)` where `T` is an $\infty$-monad on `C` and `M` is a
left `T`-module in `C` (sections of `endLModProj C` preserving inert cocartesian edges). -/
noncomputable def lModAlgInfty (C : SSet.{u}) :
    ((ihom lModOperad.{u}).obj (endLModOperad C)).Subcomplex where
  obj n := {σ | σ ∈ (ihomOver (endLModProj C) (𝟙 lModOperad.{u})).obj n ∧
    ∀ (i : Fin (n.unop.len + 1)) (x y : lModOperad.{u} _⦋0⦌) (e : lModOperad.{u}.Edge x y),
      IsInertEdge lModOperadProj.{u} e.edge →
      (e.map (ihomObj₀Equiv _ _ (((ihom lModOperad.{u}).obj (endLModOperad C)).map
        (SimplexCategory.const ⦋0⦌ n.unop i).op σ))).IsCocartesian (endLModProj C)}
  map {m n} f σ hσ := by
    refine ⟨(ihomOver (endLModProj C) (𝟙 lModOperad.{u})).map f hσ.1, fun i x y e hin ↦ ?_⟩
    have hf : f ≫ (SimplexCategory.const ⦋0⦌ n.unop i).op =
        (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom i)).op :=
      Quiver.Hom.unop_inj (by ext j; fin_cases j; rfl)
    rw [← CategoryTheory.Functor.map_comp_apply, hf]; exact hσ.2 (f.unop.toOrderHom i) x y e hin

/-- Restriction `lModAlgInfty C ⟶ monadInfty C` forgetting the module object. -/
noncomputable def lModAlgToMonad (C : SSet.{u}) :
    (lModAlgInfty C : SSet.{u}) ⟶ (monadInfty C : SSet.{u}) :=
  Subcomplex.lift ((lModAlgInfty C).ι ≫ (MonoidalClosed.pre assocToLModMap.{u}).app _) <| by
    have hov : Subcomplex.range ((lModAlgInfty C).ι ≫
        (MonoidalClosed.pre assocToLModMap.{u}).app (endLModOperad C)) ≤
        ihomOver (endLModProj C) assocToLModMap.{u} := by
      rw [range_le_ihomOver_iff, uncurry_pre_app, Category.assoc]
      have h1 : uncurry (lModAlgInfty C).ι ≫ endLModProj C = fst lModOperad.{u} _ ≫ 𝟙 _ :=
        (range_le_ihomOver_iff _).1 fun _ _ ⟨z, hz⟩ ↦ hz ▸ z.2.1
      rw [h1, Category.comp_id, whiskerRight_fst]
    rintro n _ ⟨σ, rfl⟩
    refine ⟨hov n ⟨σ, rfl⟩, fun i x y e hin ↦ ?_⟩
    have hnat := NatTrans.naturality_apply
      ((MonoidalClosed.pre assocToLModMap.{u}).app (endLModOperad C))
      (SimplexCategory.const ⦋0⦌ n.unop i).op σ.1
    change (e.map (ihomObj₀Equiv _ _ (((ihom assocOperad.{u}).obj (endLModOperad C)).map
      (SimplexCategory.const ⦋0⦌ n.unop i).op
      (((MonoidalClosed.pre assocToLModMap.{u}).app _).app n σ.1)))).IsCocartesian _
    rw [← hnat]
    set v := ((ihom lModOperad.{u}).obj (endLModOperad C)).map
      (SimplexCategory.const ⦋0⦌ n.unop i).op σ.1
    have hv : ((MonoidalClosed.pre assocToLModMap.{u}).app _).app (op ⦋0⦌) v =
        (ihomObj₀Equiv _ _).symm (assocToLModMap.{u} ≫ ihomObj₀Equiv _ _ v) := by
      conv_lhs => rw [← (ihomObj₀Equiv _ _).symm_apply_apply v]
      exact pre_app_app_ihomObj₀Equiv_symm assocToLModMap.{u} (ihomObj₀Equiv _ _ v)
    rw [hv, Equiv.apply_symm_apply]
    have hin' : IsInertEdge lModOperadProj.{u} (e.map assocToLModMap.{u}).edge := by
      rw [isInertEdge_iff] at hin ⊢; exact hin
    exact (σ.2.2 i _ _ (e.map assocToLModMap.{u}) hin').of_edge_eq rfl

/-- The canonical Eilenberg–Moore $\infty$-category $\mathrm{LMod}_T(C)$ of left $T$-modules in
`C` for an $\infty$-monad `T : (monadInfty C) _⦋0⦌` (Lurie HA §4.7.1). -/
noncomputable abbrev lModInfty (C : SSet.{u}) (T : (monadInfty C : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  (SSet.fiber (lModAlgToMonad C) T : SSet.{u})
/-- Canonical algebra object `(⟨1⟩, ![false])` in `lModOperad.{u}`. -/
def lModObjAlg : lModOperad.{u} _⦋0⦌ := ComposableArrows.mk₀ ⟨PointedFinSet.mkObj 1, fun _ ↦ false⟩
/-- Canonical module object `(⟨1⟩, ![true])` in `lModOperad.{u}`. -/
def lModObjMod : lModOperad.{u} _⦋0⦌ := ComposableArrows.mk₀ ⟨PointedFinSet.mkObj 1, fun _ ↦ true⟩

/-- Underlying endofunctor `C ⟶ C` of an $\infty$-monad `T : (monadInfty C) _⦋0⦌`. -/
noncomputable def monadUnderlying (C : SSet.{u}) (T : (monadInfty C : SSet.{u}) _⦋0⦌) : C ⟶ C :=
  let τ : EndLModSimplex C 0 :=
    (ihomObj₀Equiv _ _ T.1).app (op ⦋0⦌) (ComposableArrows.mk₀ (AssocCat.mkObj 1))
  match τ.val 0 0 with
  | some (Sum.inl a) => ihomObj₀Equiv C C a
  | _ => 𝟙 C

private lemma EndLModSimplex.exists_mod_val {C : SSet.{u}} {k : SimplexCategoryᵒᵖ}
    (τ : EndLModSimplex C k.unop.len)
    (hbase : τ.base = lModOperad.{u}.map (k.unop.const ⦋0⦌ 0).op lModObjMod.{u})
    (r : Fin (k.unop.len + 1)) : ∃ x : C _⦋r.1⦌, τ.val r 0 = some (Sum.inr x) := by
  have hok := τ.color_ok r 0
  have hobj : τ.base.obj r = ⟨PointedFinSet.mkObj 1, fun _ ↦ true⟩ := by rw [hbase]; rfl
  rw [hobj, dite_eq_left (by decide : 0 < 1)] at hok; exact hok.2 rfl

private lemma evalEndLModFiber_const_mod {C : SSet.{u}} {k : SimplexCategoryᵒᵖ}
    {r s : Fin (k.unop.len + 1)} (hrs : r ≤ s) (b : lModOperad.{u} _⦋k.unop.len⦌)
    (hb : b = lModOperad.{u}.map (k.unop.const ⦋0⦌ 0).op lModObjMod.{u})
    (v : ℕ → Option (((ihom C).obj C) _⦋r.1⦌ ⊕ C _⦋r.1⦌))
    (hok : ∀ j, if h : j < (b.obj r).base.arity.down then
      ((b.obj r).isMod ⟨j, h⟩ = false → ∃ a, v j = some (Sum.inl a)) ∧
      ((b.obj r).isMod ⟨j, h⟩ = true → ∃ x, v j = some (Sum.inr x)) else v j = none) :
    evalEndLModFiber (b.map (homOfLE hrs)) v 0 = v 0 := by
  subst hb; exact evalEndLModFiber_id v hok 0

/-- Canonical forgetful functor `lModForget C T : lModInfty C T ⟶ C` evaluating a left
`T`-module at the module color `(⟨1⟩, ![true])`. -/
noncomputable def lModForget (C : SSet.{u}) (T : (monadInfty C : SSet.{u}) _⦋0⦌) :
    lModInfty C T ⟶ C :=
  let toFib : lModInfty C T ⟶ (SSet.fiber (endLModProj C) lModObjMod.{u} : SSet.{u}) :=
    Subcomplex.lift ((SSet.fiber (lModAlgToMonad C) T).ι ≫ (lModAlgInfty C).ι ≫
      evalAt lModObjMod.{u} (endLModOperad C)) ((range_le_fiber_iff _ _ _).2 <| by
        have h1 : uncurry (lModAlgInfty C).ι ≫ endLModProj C = fst lModOperad.{u} _ := by
          simpa using (range_le_ihomOver_iff (p := endLModProj C) (f := 𝟙 lModOperad.{u})
            (lModAlgInfty C).ι).1 fun _ _ ⟨z, hz⟩ ↦ hz ▸ z.2.1
        have h2 : (lModAlgInfty C).ι ≫ evalAt lModObjMod.{u} (endLModOperad C) ≫ endLModProj C =
            const lModObjMod.{u} := by
          conv_lhs => rw [← curry_uncurry (lModAlgInfty C).ι]
          rw [curry_evalAt_assoc, h1, lift_fst]
        rw [Category.assoc, Category.assoc, h2, comp_const])
  let fibToC : (SSet.fiber (endLModProj C) lModObjMod.{u} : SSet.{u}) ⟶ C :=
    { app k := ↾fun τ ↦
        (EndLModSimplex.exists_mod_val τ.1 ((mem_fiber_iff _ _ _).1 τ.2)
          (Fin.last k.unop.len)).choose
      naturality k m φ := by
        ext τ
        have hbase : (τ.1 : EndLModSimplex C k.unop.len).base =
            lModOperad.{u}.map (k.unop.const ⦋0⦌ 0).op lModObjMod.{u} :=
          (mem_fiber_iff _ _ _).1 τ.2
        have hbase' : (((SSet.fiber (endLModProj C) lModObjMod.{u} : SSet.{u}).map φ τ).1 :
            EndLModSimplex C m.unop.len).base =
            lModOperad.{u}.map (m.unop.const ⦋0⦌ 0).op lModObjMod.{u} :=
          (mem_fiber_iff _ _ _).1 ((SSet.fiber (endLModProj C) lModObjMod.{u} : SSet.{u}).map φ τ).2
        let r : Fin (k.unop.len + 1) := φ.unop.toOrderHom (Fin.last m.unop.len)
        have hxL := (EndLModSimplex.exists_mod_val
          ((SSet.fiber (endLModProj C) lModObjMod.{u} : SSet.{u}).map φ τ).1 hbase'
          (Fin.last m.unop.len)).choose_spec
        have hxR := (EndLModSimplex.exists_mod_val τ.1 hbase (Fin.last k.unop.len)).choose_spec
        have hcompat := (τ.1 : EndLModSimplex C k.unop.len).compat r (Fin.last k.unop.len)
          (Fin.le_last r) 0
        rw [evalEndLModFiber_const_mod (Fin.le_last r) _ hbase _
          ((τ.1 : EndLModSimplex C k.unop.len).color_ok r), hxR] at hcompat
        change ((τ.1 : EndLModSimplex C k.unop.len).val r 0).map
            (Sum.map (((ihom C).obj C).map (subOp φ.unop (Fin.last m.unop.len)).op)
              (C.map (subOp φ.unop (Fin.last m.unop.len)).op)) = _ at hxL
        have hφ : subOp φ.unop (Fin.last m.unop.len) ≫ initIncl (Fin.le_last r) = φ.unop := by
          ext t; rfl
        rw [← hcompat] at hxL
        simp only [Option.map_some, Sum.map_inr, ← CategoryTheory.Functor.map_comp_apply,
          ← op_comp, hφ, Option.some.injEq, Sum.inr.injEq] at hxL
        exact hxL.symm }
  toFib ≫ fibToC


/-! ### 0d. Right-Module $\infty$-Categories and Monoidal Unit/Tensor Predicates -/

/-- Restriction $\mathrm{Alg}_{\mathcal{RM}}(\mathcal{E}) \to \mathrm{Alg}_{\mathrm{Assoc}}
(\mathcal{E})$ forgetting the right-module object. -/
noncomputable def rModRestrictToAssoc {E : SSet.{u}} (q : E ⟶ nerve PointedFinSet.{u}) :
    (operadAlgebra rModOperadProj.{u} q : SSet.{u}) ⟶
      (operadAlgebra assocOperadProj.{u} q : SSet.{u}) :=
  Subcomplex.lift ((operadAlgebra rModOperadProj.{u} q).ι ≫
    (MonoidalClosed.pre assocToRModMap.{u}).app E) <| by
    have hov : Subcomplex.range ((operadAlgebra rModOperadProj.{u} q).ι ≫
        (MonoidalClosed.pre assocToRModMap.{u}).app E) ≤ ihomOver q assocOperadProj.{u} := by
      rw [range_le_ihomOver_iff, uncurry_pre_app, Category.assoc]
      have h1 : uncurry (operadAlgebra rModOperadProj.{u} q).ι ≫ q =
          fst rModOperad.{u} _ ≫ rModOperadProj.{u} :=
        (range_le_ihomOver_iff _).1 fun _ _ ⟨z, hz⟩ ↦ hz ▸ ((mem_operadAlgebra_iff _ _ _).1 z.2).1
      rw [h1, whiskerRight_fst_assoc]; rfl
    rintro n _ ⟨σ, rfl⟩
    refine (mem_operadAlgebra_iff _ _ _).2 ⟨hov n ⟨σ, rfl⟩, fun i ↦ ?_⟩
    have hnat := NatTrans.naturality_apply ((MonoidalClosed.pre assocToRModMap.{u}).app E)
      (SimplexCategory.const ⦋0⦌ n.unop i).op σ.1
    change IsInfinityOperadMorphism assocOperadProj.{u} q (ihomObj₀Equiv _ _
      (((ihom assocOperad.{u}).obj E).map (SimplexCategory.const ⦋0⦌ n.unop i).op
        (((MonoidalClosed.pre assocToRModMap.{u}).app E).app n σ.1)))
    rw [← hnat]
    set v := ((ihom rModOperad.{u}).obj E).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ.1
    have hv : ((MonoidalClosed.pre assocToRModMap.{u}).app E).app (op ⦋0⦌) v =
        (ihomObj₀Equiv _ _).symm (assocToRModMap.{u} ≫ ihomObj₀Equiv _ _ v) := by
      conv_lhs => rw [← (ihomObj₀Equiv _ _).symm_apply_apply v]
      exact pre_app_app_ihomObj₀Equiv_symm assocToRModMap.{u} (ihomObj₀Equiv _ _ v)
    rw [hv, Equiv.apply_symm_apply]
    exact assocToRMod_isInfinityOperadMorphism.comp (((mem_operadAlgebra_iff _ _ _).1 σ.2).2 i)

/-- The $\infty$-category $\mathrm{RMod}_R(\mathcal{E})$ of right $R$-modules in a symmetric
monoidal $\infty$-category `q : E ⟶ nerve PointedFinSet` (Lurie HA Definition 4.2.1.13). -/
noncomputable abbrev rModInfty {E : SSet.{u}} (q : E ⟶ nerve PointedFinSet.{u})
    (R : (operadAlgebra assocOperadProj.{u} q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  (SSet.fiber (rModRestrictToAssoc q) R : SSet.{u})
/-- Canonical module object `(⟨1⟩, ![true])` in `rModOperad.{u}`. -/
def rModObjMod : rModOperad.{u} _⦋0⦌ := ComposableArrows.mk₀ ⟨PointedFinSet.mkObj 1, fun _ ↦ true⟩
/-- Forgetful functor $\mathrm{RMod}_R(\mathcal{E}) \to \mathcal{E}_{\langle 1 \rangle}$. -/
noncomputable def rModForget {E : SSet.{u}} (q : E ⟶ nerve PointedFinSet.{u})
    (R : (operadAlgebra assocOperadProj.{u} q : SSet.{u}) _⦋0⦌) :
    rModInfty q R ⟶ (operadFiber q 1 : SSet.{u}) :=
  Subcomplex.lift ((SSet.fiber (rModRestrictToAssoc q) R).ι ≫
    (operadAlgebra rModOperadProj.{u} q).ι ≫ evalAt rModObjMod.{u} E) <|
    (range_le_fiber_iff _ _ _).2 <| by
      have h1 : uncurry (operadAlgebra rModOperadProj.{u} q).ι ≫ q =
          fst rModOperad.{u} _ ≫ rModOperadProj.{u} :=
        (range_le_ihomOver_iff _).1 fun _ _ ⟨z, hz⟩ ↦ hz ▸ ((mem_operadAlgebra_iff _ _ _).1 z.2).1
      let pt1 : (nerve PointedFinSet.{u}) _⦋0⦌ := ComposableArrows.mk₀ (PointedFinSet.mkObj 1)
      have h2 : (operadAlgebra rModOperadProj.{u} q).ι ≫ evalAt rModObjMod.{u} E ≫ q =
          const pt1 := by
        conv_lhs => rw [← curry_uncurry (operadAlgebra rModOperadProj.{u} q).ι]
        rw [curry_evalAt_assoc, h1, lift_fst_assoc]; rfl
      rw [Category.assoc, Category.assoc, h2, comp_const]
/-- Underlying object of an associative algebra `R : (operadAlgebra assocOperadProj q) _⦋0⦌` in
`operadFiber q 1`. -/
noncomputable def assocAlgUnderlying {E : SSet.{u}} (q : E ⟶ nerve PointedFinSet.{u})
    (R : (operadAlgebra assocOperadProj.{u} q : SSet.{u}) _⦋0⦌) :
    (operadFiber q 1 : SSet.{u}) _⦋0⦌ :=
  ⟨(ihomObj₀Equiv _ _ R.1).app (op ⦋0⦌) (ComposableArrows.mk₀ (AssocCat.mkObj 1)), by
    have h1 := ((isInfinityOperadMorphism_iff _ _ _).1
      ((mem_operadAlgebra_obj₀_iff assocOperadProj.{u} q R.1).1 R.2)).1
    exact (mem_fiber_iff q _ _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌))
      (ComposableArrows.mk₀ (AssocCat.mkObj 1)))⟩

/-- `u` is a monoidal unit of `q : E ⟶ nerve PointedFinSet` (a `q`-cocartesian lift of
`activeUnique 0 : ⟨0⟩ ⟶ ⟨1⟩`). -/
def IsMonoidalUnit {E : SSet.{u}} (q : E ⟶ nerve PointedFinSet.{u})
    (u : (operadFiber q 1 : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ (z : (operadFiber q 0 : SSet.{u}) _⦋0⦌) (e : E.Edge z.1 u.1),
    e.IsCocartesian q ∧ q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (PointedFinSet.activeUnique 0)
/-- `m` is a binary tensor product of `q : E ⟶ nerve PointedFinSet` (realizing `q`-cocartesian
lifts of `activeUnique 2 : ⟨2⟩ ⟶ ⟨1⟩`). -/
def IsMonoidalTensor {E : SSet.{u}} (q : E ⟶ nerve PointedFinSet.{u})
    (m : (operadFiber q 1 : SSet.{u}) ⊗ (operadFiber q 1 : SSet.{u}) ⟶
      (operadFiber q 1 : SSet.{u})) : Prop :=
  ∀ x y : (operadFiber q 1 : SSet.{u}) _⦋0⦌,
    ∃ (z : (operadFiber q 2 : SSet.{u}) _⦋0⦌) (e₀ : E.Edge z.1 x.1) (e₁ : E.Edge z.1 y.1)
      (e : E.Edge z.1 (m.app (op ⦋0⦌) (x, y)).1),
      e₀.IsCocartesian q ∧
        q.app (op ⦋1⦌) e₀.edge = ComposableArrows.mk₁ (PointedFinSet.inertProj 2 0) ∧
      e₁.IsCocartesian q ∧
        q.app (op ⦋1⦌) e₁.edge = ComposableArrows.mk₁ (PointedFinSet.inertProj 2 1) ∧
      e.IsCocartesian q ∧
        q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (PointedFinSet.activeUnique 2)

@[simp, grind =] lemma isMonoidalUnit_iff {E : SSet.{u}} (q : E ⟶ nerve PointedFinSet.{u})
    (u : (operadFiber q 1 : SSet.{u}) _⦋0⦌) : IsMonoidalUnit q u ↔
      ∃ (z : (operadFiber q 0 : SSet.{u}) _⦋0⦌) (e : E.Edge z.1 u.1),
        e.IsCocartesian q ∧
          q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (PointedFinSet.activeUnique 0) := Iff.rfl

@[simp, grind =] lemma isMonoidalTensor_iff {E : SSet.{u}} (q : E ⟶ nerve PointedFinSet.{u})
    (m : (operadFiber q 1 : SSet.{u}) ⊗ (operadFiber q 1 : SSet.{u}) ⟶
      (operadFiber q 1 : SSet.{u})) : IsMonoidalTensor q m ↔
      ∀ x y : (operadFiber q 1 : SSet.{u}) _⦋0⦌,
        ∃ (z : (operadFiber q 2 : SSet.{u}) _⦋0⦌) (e₀ : E.Edge z.1 x.1) (e₁ : E.Edge z.1 y.1)
          (e : E.Edge z.1 (m.app (op ⦋0⦌) (x, y)).1),
          e₀.IsCocartesian q ∧
            q.app (op ⦋1⦌) e₀.edge = ComposableArrows.mk₁ (PointedFinSet.inertProj 2 0) ∧
          e₁.IsCocartesian q ∧
            q.app (op ⦋1⦌) e₁.edge = ComposableArrows.mk₁ (PointedFinSet.inertProj 2 1) ∧
          e.IsCocartesian q ∧
            q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (PointedFinSet.activeUnique 2) := Iff.rfl

/-! ### 0e. standard Lean axioms Terminal-Point Witnesses for `monadInfty` and `lModInfty` -/

private lemma subsingleton_stdSimplex_zero_obj (r : ℕ) : Subsingleton ((Δ[0] : SSet.{u}) _⦋r⦌) :=
  ⟨fun _ _ ↦ stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
private lemma subsingleton_ihom_stdSimplex_zero_obj (r : ℕ) :
    Subsingleton (((ihom (Δ[0] : SSet.{u})).obj Δ[0]) _⦋r⦌) :=
  ⟨fun _ _ ↦ (ihomObjEquiv _ _).injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

private lemma endLMod_stdSimplex_zero_uniq {k : ℕ}
    (τ₁ τ₂ : EndLModSimplex (Δ[0] : SSet.{u}) k) (hb : τ₁.base = τ₂.base) : τ₁ = τ₂ := by
  refine EndLModSimplex.ext hb (funext fun r ↦ funext fun j ↦ ?_)
  have h₁ := τ₁.color_ok r j; have h₂ := τ₂.color_ok r j; rw [hb] at h₁
  have _ := subsingleton_stdSimplex_zero_obj.{u} r.1
  have _ := subsingleton_ihom_stdSimplex_zero_obj.{u} r.1
  split_ifs at h₁ h₂ with hlt
  · cases hm : (τ₂.base.obj r).isMod ⟨j, hlt⟩ with
    | false =>
      obtain ⟨a₁, ha₁⟩ := h₁.1 hm; obtain ⟨a₂, ha₂⟩ := h₂.1 hm
      rw [ha₁, ha₂, Subsingleton.elim a₁ a₂]
    | true =>
      obtain ⟨x₁, hx₁⟩ := h₁.2 hm; obtain ⟨x₂, hx₂⟩ := h₂.2 hm
      rw [hx₁, hx₂, Subsingleton.elim x₁ x₂]
  · rw [h₁, h₂]

private noncomputable def endLModInvStdSimplexZero :
    lModOperad.{u} ⟶ endLModOperad (Δ[0] : SSet.{u}) :=
  let secVal (k : ℕ) (b : lModOperad.{u} _⦋k⦌) (r : Fin (k + 1)) (j : ℕ) :
      Option ((((ihom (Δ[0] : SSet.{u})).obj Δ[0]) _⦋r.1⦌) ⊕ (Δ[0] : SSet.{u}) _⦋r.1⦌) :=
    if h : j < (b.obj r).base.arity.down then
      if (b.obj r).isMod ⟨j, h⟩ = false then some (Sum.inl (endOne (Δ[0] : SSet.{u}) r.1))
      else some (Sum.inr (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋r.1⦌ ⦋0⦌ 0)))
    else none
  { app k := ↾fun b ↦
      { base := b
        val := secVal k.unop.len b
        color_ok r j := by
          dsimp only [secVal]; split_ifs with h hm
          · exact ⟨fun _ ↦ ⟨_, rfl⟩, fun ht ↦ Bool.noConfusion (hm.symm.trans ht)⟩
          · exact ⟨fun hf ↦ absurd hf hm, fun _ ↦ ⟨_, rfl⟩⟩
          · rfl
        compat r s hrs j := by
          have _ := subsingleton_stdSimplex_zero_obj.{u} r.1
          have _ := subsingleton_ihom_stdSimplex_zero_obj.{u} r.1
          let b' : ComposableArrows LModCat.{u} k.unop.len := b
          change (secVal k.unop.len b' s j).map _ =
            evalEndLModFiber (b'.map (homOfLE hrs)) (secVal k.unop.len b' r) j
          dsimp only [evalEndLModFiber]
          by_cases h : j < (b'.obj s).base.arity.down
          · rw [dite_eq_left h]; dsimp only [secVal]; rw [dite_eq_left h]
            by_cases hm : (b'.obj s).isMod ⟨j, h⟩ = false
            · rw [ite_eq_left hm, dite_eq_left hm]; simp only [Option.map_some, Sum.map_inl]
              exact congrArg (some ∘ Sum.inl) (Subsingleton.elim _ _)
            · rw [ite_eq_right hm, dite_eq_right hm]
              have hmt : (b'.obj s).isMod ⟨j, h⟩ = true := Bool.eq_true_of_not_eq_false hm
              set i₀ := ((b'.map (homOfLE hrs)).mod_fiber hmt).choose
              have hi₀m : (b'.obj r).isMod i₀ = true :=
                ((b'.map (homOfLE hrs)).mod_fiber hmt).choose_spec.1.2
              have hv : (if h' : i₀.1 < (b'.obj r).base.arity.down then
                  if (b'.obj r).isMod ⟨i₀.1, h'⟩ = false then
                    some (Sum.inl (endOne (Δ[0] : SSet.{u}) r.1))
                  else some (Sum.inr (stdSimplex.objEquiv.symm
                    (SimplexCategory.const ⦋r.1⦌ ⦋0⦌ 0)))
                  else none) = some (Sum.inr (stdSimplex.objEquiv.symm
                    (SimplexCategory.const ⦋r.1⦌ ⦋0⦌ 0))) := by
                rw [dite_eq_left i₀.2, ite_eq_right (by simp [hi₀m])]
              rw [hv]; simp only [Option.map_some, Sum.map_inr]
              exact congrArg (some ∘ Sum.inr) (Subsingleton.elim _ _)
          · rw [dite_eq_right h]; dsimp only [secVal]; rw [dite_eq_right h]; rfl }
    naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
      endLMod_stdSimplex_zero_uniq _ _ (by rfl) }

private lemma endLModProj_comp_inv_stdSimplex_zero :
    endLModProj (Δ[0] : SSet.{u}) ≫ endLModInvStdSimplexZero.{u} = 𝟙 _ := by
  apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro τ
  exact endLMod_stdSimplex_zero_uniq _ _ rfl
private lemma endLModInv_comp_proj_stdSimplex_zero :
    endLModInvStdSimplexZero.{u} ≫ endLModProj (Δ[0] : SSet.{u}) = 𝟙 _ := by
  apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro b; rfl
private lemma isIso_endLModProj_stdSimplex_zero :
    IsIso (endLModProj (Δ[0] : SSet.{u})) :=
  ⟨endLModInvStdSimplexZero.{u}, endLModProj_comp_inv_stdSimplex_zero,
    endLModInv_comp_proj_stdSimplex_zero⟩

/-- `monadInfty Δ[0]` is a terminal simplicial set. -/
noncomputable def isTerminalMonadInftyStdSimplexZero :
    IsTerminal (monadInfty (Δ[0] : SSet.{u}) : SSet.{u}) := by
  have _ : IsIso (endLModProj (Δ[0] : SSet.{u})) := isIso_endLModProj_stdSimplex_zero.{u}
  let g (X : SSet.{u}) : X ⟶ (ihom assocOperad.{u}).obj (endLModOperad (Δ[0] : SSet.{u})) :=
    MonoidalClosed.curry (fst assocOperad.{u} X ≫ assocToLModMap.{u} ≫ endLModInvStdSimplexZero)
  have hle (X : SSet.{u}) : Subcomplex.range (g X) ≤ monadInfty (Δ[0] : SSet.{u}) := by
    have hov : Subcomplex.range (g X) ≤ ihomOver (endLModProj _) assocToLModMap.{u} := by
      rw [range_le_ihomOver_iff, uncurry_curry, Category.assoc, Category.assoc,
        endLModInv_comp_proj_stdSimplex_zero, Category.comp_id]
    rintro n _ ⟨x, rfl⟩
    exact ⟨hov n ⟨x, rfl⟩, fun _ _ _ _ _ ↦ Edge.isCocartesian_of_isIso _ _⟩
  refine IsTerminal.ofUniqueHom (fun X ↦ Subcomplex.lift (g X) (hle X)) (fun X f ↦ ?_)
  apply (cancel_mono (monadInfty (Δ[0] : SSet.{u})).ι).1
  have hf : uncurry (f ≫ (monadInfty _).ι) ≫ endLModProj _ =
      fst assocOperad.{u} X ≫ assocToLModMap :=
    (range_le_ihomOver_iff _).1 fun n _ ⟨x, hx⟩ ↦ hx ▸ (f.app n x).2.1
  rw [Subcomplex.lift_ι (g X) (hle X), ← MonoidalClosed.curry_uncurry (f ≫ (monadInfty _).ι)]
  apply congrArg MonoidalClosed.curry
  calc uncurry (f ≫ (monadInfty _).ι)
      = uncurry (f ≫ (monadInfty _).ι) ≫ endLModProj _ ≫ endLModInvStdSimplexZero := by
        rw [endLModProj_comp_inv_stdSimplex_zero, Category.comp_id]
    _ = fst assocOperad.{u} X ≫ assocToLModMap.{u} ≫ endLModInvStdSimplexZero := by
        rw [← Category.assoc, hf, Category.assoc]

/-- `lModAlgInfty Δ[0]` is a terminal simplicial set. -/
noncomputable def isTerminalLModAlgInftyStdSimplexZero :
    IsTerminal (lModAlgInfty (Δ[0] : SSet.{u}) : SSet.{u}) := by
  have _ : IsIso (endLModProj (Δ[0] : SSet.{u})) := isIso_endLModProj_stdSimplex_zero.{u}
  let g (X : SSet.{u}) : X ⟶ (ihom lModOperad.{u}).obj (endLModOperad (Δ[0] : SSet.{u})) :=
    MonoidalClosed.curry (fst lModOperad.{u} X ≫ endLModInvStdSimplexZero)
  have hle (X : SSet.{u}) : Subcomplex.range (g X) ≤ lModAlgInfty (Δ[0] : SSet.{u}) := by
    have hov : Subcomplex.range (g X) ≤ ihomOver (endLModProj _) (𝟙 lModOperad.{u}) := by
      rw [range_le_ihomOver_iff, uncurry_curry, Category.assoc,
        endLModInv_comp_proj_stdSimplex_zero, Category.comp_id]
    rintro n _ ⟨x, rfl⟩
    exact ⟨hov n ⟨x, rfl⟩, fun _ _ _ _ _ ↦ Edge.isCocartesian_of_isIso _ _⟩
  refine IsTerminal.ofUniqueHom (fun X ↦ Subcomplex.lift (g X) (hle X)) (fun X f ↦ ?_)
  apply (cancel_mono (lModAlgInfty (Δ[0] : SSet.{u})).ι).1
  have hf : uncurry (f ≫ (lModAlgInfty _).ι) ≫ endLModProj _ = fst lModOperad.{u} X := by
    simpa using (range_le_ihomOver_iff (p := endLModProj _) (f := 𝟙 lModOperad.{u})
      (f ≫ (lModAlgInfty _).ι)).1 fun n _ ⟨x, hx⟩ ↦ hx ▸ (f.app n x).2.1
  rw [Subcomplex.lift_ι (g X) (hle X), ← MonoidalClosed.curry_uncurry (f ≫ (lModAlgInfty _).ι)]
  apply congrArg MonoidalClosed.curry
  calc uncurry (f ≫ (lModAlgInfty _).ι)
      = uncurry (f ≫ (lModAlgInfty _).ι) ≫ endLModProj _ ≫ endLModInvStdSimplexZero := by
        rw [endLModProj_comp_inv_stdSimplex_zero, Category.comp_id]
    _ = fst lModOperad.{u} X ≫ endLModInvStdSimplexZero := by rw [← Category.assoc, hf]

/-- `lModInfty Δ[0] T` is a terminal simplicial set for every $\infty$-monad `T` on `Δ[0]`. -/
noncomputable def isTerminalLModInftyStdSimplexZero
    (T : (monadInfty (Δ[0] : SSet.{u}) : SSet.{u}) _⦋0⦌) :
    IsTerminal (lModInfty (Δ[0] : SSet.{u}) T) :=
  IsTerminal.ofUniqueHom (fun X ↦ Subcomplex.lift (isTerminalLModAlgInftyStdSimplexZero.from X)
      ((range_le_fiber_iff _ _ _).2 (isTerminalMonadInftyStdSimplexZero.hom_ext _ _)))
    (fun _ _ ↦ (cancel_mono (SSet.fiber (lModAlgToMonad (Δ[0] : SSet.{u})) T).ι).1
      (isTerminalLModAlgInftyStdSimplexZero.hom_ext _ _))


end SSet
