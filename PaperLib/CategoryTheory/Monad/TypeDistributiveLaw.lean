module

public import PaperLib.CategoryTheory.Monad.DistributiveLaw
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs

import Mathlib.Data.Set.Lattice.Bounded

/-!
# Writer–Exception Distributivity and Plotkin's Powerset–Exception Theorem

Concrete Beck distributive laws and obstructions on `Type u`: the writer monad `X ↦ W × X`
distributes over the exception monad `X ↦ E ⊕ X` via a non-invertible distributive law whenever
`E` is nonempty and `W` is nontrivial, whereas Gordon Plotkin's characterization shows that the
covariant powerset monad `X ↦ Set X` distributes over `X ↦ E ⊕ X` if and only if `E` is a
subsingleton (`Nonempty (DistributiveLaw setTypeMonad (exceptTypeMonad E)) ↔ Subsingleton E`).

## Main declarations

- `CategoryTheory.Monad.writerTypeMonad`, `CategoryTheory.Monad.exceptTypeMonad`,
  `CategoryTheory.Monad.writerExceptDistributiveLaw`,
  `CategoryTheory.Monad.not_isIso_writerExceptDistributiveLaw_toNatTrans`,
  `CategoryTheory.Monad.not_isIso_writerExceptDistributiveLaw_nat_bool`.
- `CategoryTheory.Monad.setTypeMonad`,
  `CategoryTheory.Monad.setExceptDistributiveLawOfSubsingleton`,
  `CategoryTheory.Monad.subsingleton_of_distributiveLaw_setTypeMonad_exceptTypeMonad`,
  `CategoryTheory.Monad.nonempty_distributiveLaw_setTypeMonad_exceptTypeMonad_iff`,
  `CategoryTheory.Monad.isEmpty_distributiveLaw_setTypeMonad_exceptTypeMonad`,
  `CategoryTheory.Monad.isEmpty_distributiveLaw_setTypeMonad_exceptTypeMonad_bool`.
-/

@[expose] public section

namespace CategoryTheory.Monad

universe u

section TypeMonadsAndPlotkin

/-- The writer monad `X ↦ W × X` on `Type u` associated to a monoid `W`. -/
def writerTypeMonad (W : Type u) [Monoid W] : Monad (Type u) where
  toFunctor := { obj X := W × X, map f := ↾fun p ↦ (p.1, f p.2), map_id _ := rfl,
                 map_comp _ _ := rfl }
  η := { app _ := ↾fun x ↦ (1, x), naturality _ _ _ := rfl }
  μ := { app _ := ↾fun p ↦ (p.1 * p.2.1, p.2.2), naturality _ _ _ := rfl }
  assoc _ := by ext ⟨w₁, w₂, w₃, _⟩ <;> [exact (mul_assoc w₁ w₂ w₃).symm; rfl]
  left_unit _ := by ext ⟨w, _⟩ <;> [exact one_mul w; rfl]
  right_unit _ := by ext ⟨w, _⟩ <;> [exact mul_one w; rfl]

/-- Object action of `writerTypeMonad W` at `X`. -/
@[simp, grind =] lemma writerTypeMonad_obj (W X : Type u) [Monoid W] :
    (writerTypeMonad W).obj X = (W × X) := rfl

/-- Morphism action of `writerTypeMonad W` on `f : X ⟶ Y` evaluated at `p : W × X`. -/
@[simp, grind =] lemma writerTypeMonad_map_apply (W : Type u) [Monoid W] {X Y : Type u}
    (f : X ⟶ Y) (p : W × X) : (dsimp% (writerTypeMonad W).map f p) = (p.1, f p.2) := rfl

/-- Unit evaluation of `writerTypeMonad W` at `x : X`. -/
@[simp, grind =] lemma writerTypeMonad_η_app_apply (W X : Type u) [Monoid W] (x : X) :
    (dsimp% (writerTypeMonad W).η.app X x) = ((1 : W), x) := rfl

/-- Multiplication evaluation of `writerTypeMonad W` at `p : W × (W × X)`. -/
@[simp, grind =] lemma writerTypeMonad_μ_app_apply (W X : Type u) [Monoid W] (p : W × (W × X)) :
    (dsimp% (writerTypeMonad W).μ.app X p) = (p.1 * p.2.1, p.2.2) := rfl

/-- The exception monad `X ↦ E ⊕ X` on `Type u` for an exception type `E`. -/
def exceptTypeMonad (E : Type u) : Monad (Type u) where
  toFunctor := { obj X := E ⊕ X, map f := ↾(Sum.map _root_.id f)
                 map_id _ := by ext x; cases x <;> rfl
                 map_comp _ _ := by ext x; cases x <;> rfl }
  η := { app _ := ↾Sum.inr, naturality _ _ _ := rfl }
  μ := { app _ := ↾(Sum.elim Sum.inl _root_.id)
         naturality _ _ _ := by ext x; rcases x with e | (e | x) <;> rfl }
  assoc _ := by ext x; rcases x with e | (e | (e | x)) <;> rfl
  left_unit _ := by ext x; cases x <;> rfl
  right_unit _ := by ext x; cases x <;> rfl

/-- Object action of `exceptTypeMonad E` at `X`. -/
@[simp, grind =] lemma exceptTypeMonad_obj (E X : Type u) :
    (exceptTypeMonad E).obj X = (E ⊕ X) := rfl

/-- Morphism action of `exceptTypeMonad E` on `f : X ⟶ Y` evaluated at `s : E ⊕ X`. -/
@[simp, grind =] lemma exceptTypeMonad_map_apply (E : Type u) {X Y : Type u} (f : X ⟶ Y)
    (s : E ⊕ X) : (dsimp% (exceptTypeMonad E).map f s) = Sum.map _root_.id f s := rfl

/-- Unit evaluation of `exceptTypeMonad E` at `x : X`. -/
@[simp, grind =] lemma exceptTypeMonad_η_app_apply (E X : Type u) (x : X) :
    (dsimp% (exceptTypeMonad E).η.app X x) = (Sum.inr x : E ⊕ X) := rfl

/-- Multiplication evaluation of `exceptTypeMonad E` at `s : E ⊕ (E ⊕ X)`. -/
@[simp, grind =] lemma exceptTypeMonad_μ_app_apply (E X : Type u) (s : E ⊕ (E ⊕ X)) :
    (dsimp% (exceptTypeMonad E).μ.app X s) = Sum.elim Sum.inl _root_.id s := rfl

/-- Canonical distributive law of `writerTypeMonad W` over `exceptTypeMonad E` on `Type u`. -/
def writerExceptDistributiveLaw (W E : Type u) [Monoid W] :
    DistributiveLaw (writerTypeMonad W) (exceptTypeMonad E) where
  app _ := ↾fun p ↦ match p.2 with | Sum.inl e => Sum.inl e | Sum.inr x => Sum.inr (p.1, x)
  naturality _ _ _ := by ext ⟨_, s⟩; cases s <;> rfl
  unit_left _ := by ext s; cases s <;> rfl
  unit_right _ := rfl
  mul_left _ := by ext ⟨_, _, s⟩; cases s <;> rfl
  mul_right _ := by ext ⟨_, s⟩; rcases s with e | (e | x) <;> rfl

/-- Evaluation of `writerExceptDistributiveLaw W E` on an exception `Sum.inl e`. -/
@[simp, grind =] lemma writerExceptDistributiveLaw_app_inl (W E X : Type u) [Monoid W]
    (w : W) (e : E) : (dsimp% (writerExceptDistributiveLaw W E).app X (w, Sum.inl e)) = Sum.inl e :=
  rfl

/-- Evaluation of `writerExceptDistributiveLaw W E` on a value `Sum.inr x`. -/
@[simp, grind =] lemma writerExceptDistributiveLaw_app_inr (W E X : Type u) [Monoid W]
    (w : W) (x : X) :
    (dsimp% (writerExceptDistributiveLaw W E).app X (w, Sum.inr x)) = Sum.inr (w, x) := rfl

/-- When `E` is nonempty and `W` is nontrivial, `(writerExceptDistributiveLaw W E).toNatTrans` is
not a natural isomorphism. -/
theorem not_isIso_writerExceptDistributiveLaw_toNatTrans
    (W E : Type u) [Monoid W] [Nonempty E] [Nontrivial W] :
    ¬ IsIso (C := Type u ⥤ Type u) (writerExceptDistributiveLaw W E).toNatTrans := by
  intro hIso
  let τ : ((exceptTypeMonad E : Type u ⥤ Type u) ⋙ (writerTypeMonad W : Type u ⥤ Type u)) ⟶
      ((writerTypeMonad W : Type u ⥤ Type u) ⋙ (exceptTypeMonad E : Type u ⥤ Type u)) :=
    (writerExceptDistributiveLaw W E).toNatTrans
  have _ : IsIso τ := hIso
  obtain ⟨e₀⟩ := ‹Nonempty E›; obtain ⟨w₁, w₂, hw⟩ := exists_pair_ne W
  let p₁ : ((exceptTypeMonad E : Type u ⥤ Type u) ⋙
      (writerTypeMonad W : Type u ⥤ Type u)).obj PEmpty.{u + 1} := (w₁, Sum.inl e₀)
  let p₂ : ((exceptTypeMonad E : Type u ⥤ Type u) ⋙
      (writerTypeMonad W : Type u ⥤ Type u)).obj PEmpty.{u + 1} := (w₂, Sum.inl e₀)
  have hret := Iso.hom_inv_id (asIso (τ.app PEmpty.{u + 1}))
  have hinj : (w₁, (Sum.inl e₀ : E ⊕ PEmpty.{u + 1})) = (w₂, Sum.inl e₀) :=
    (congrArg (fun f ↦ f p₁) hret).symm.trans ((congrArg (inv (τ.app PEmpty.{u + 1}))
      (rfl : τ.app PEmpty.{u + 1} p₁ = τ.app PEmpty.{u + 1} p₂)).trans
        (congrArg (fun f ↦ f p₂) hret))
  exact hw (Prod.ext_iff.mp hinj).1

/-- The covariant powerset monad `X ↦ Set X` on `Type u`, with `{x}` and `Set.sUnion`. -/
def setTypeMonad : Monad (Type u) where
  toFunctor := { obj X := Set X, map f := ↾(Set.image f)
                 map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext Set.image_id
                 map_comp f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun A ↦
                   (Set.image_image g f A).symm }
  η := { app X := ↾fun x ↦ ({x} : Set X)
         naturality _ _ _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦
           Set.image_singleton.symm }
  μ := { app X := ↾(Set.sUnion : Set (Set X) → Set X)
         naturality _ _ f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ Set.ext fun _ ↦
           ⟨fun ⟨_, ⟨A, hA, rfl⟩, x, hx, hfx⟩ ↦ ⟨x, ⟨A, hA, hx⟩, hfx⟩,
            fun ⟨x, ⟨A, hA, hx⟩, hfx⟩ ↦ ⟨f '' A, ⟨A, hA, rfl⟩, x, hx, hfx⟩⟩ }
  assoc _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ Set.ext fun _ ↦
    ⟨fun ⟨_, ⟨ℬ, hℬ, rfl⟩, B, hB, hx⟩ ↦ ⟨B, ⟨ℬ, hℬ, hB⟩, hx⟩,
     fun ⟨B, ⟨ℬ, hℬ, hB⟩, hx⟩ ↦ ⟨⋃₀ ℬ, ⟨ℬ, hℬ, rfl⟩, B, hB, hx⟩⟩
  left_unit _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun A ↦ Set.ext fun _ ↦
    ⟨fun ⟨_, hBA, hxB⟩ ↦ Set.mem_singleton_iff.mp hBA ▸ hxB, fun hx ↦ ⟨A, rfl, hx⟩⟩
  right_unit _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ Set.ext fun _ ↦
    ⟨fun ⟨_, ⟨x', hx', rfl⟩, hxx'⟩ ↦ Set.mem_singleton_iff.mp hxx' ▸ hx',
     fun hx ↦ ⟨{_}, ⟨_, hx, rfl⟩, rfl⟩⟩

/-- Object action of `setTypeMonad` at `X`. -/
@[simp, grind =] lemma setTypeMonad_obj (X : Type u) : setTypeMonad.obj X = Set X := rfl

/-- Morphism action of `setTypeMonad` on `f : X ⟶ Y` evaluated at `A : Set X`. -/
@[simp, grind =] lemma setTypeMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (A : Set X) :
    (dsimp% setTypeMonad.map f A) = f '' A := rfl

/-- Unit evaluation of `setTypeMonad` at `x : X`. -/
@[simp, grind =] lemma setTypeMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% setTypeMonad.η.app X x) = ({x} : Set X) := rfl

/-- Multiplication evaluation of `setTypeMonad` at `𝒜 : Set (Set X)`. -/
@[simp, grind =] lemma setTypeMonad_μ_app_apply (X : Type u) (𝒜 : Set (Set X)) :
    (dsimp% setTypeMonad.μ.app X 𝒜) = ⋃₀ 𝒜 := rfl

/-- When `E` has at most one element, `setTypeMonad` distributes over `exceptTypeMonad E`. -/
noncomputable def setExceptDistributiveLawOfSubsingleton (E : Type u) [Subsingleton E] :
    DistributiveLaw setTypeMonad (exceptTypeMonad E) := by
  classical
  let m (X : Type u) (S : Set (E ⊕ X)) : E ⊕ Set X :=
    if h : ∃ e : E, Sum.inl e ∈ S then Sum.inl h.choose else Sum.inr {x : X | Sum.inr x ∈ S}
  have mp {X : Type u} (S : Set (E ⊕ X)) (e : E) (he : Sum.inl e ∈ S) : m X S = Sum.inl e := by
    dsimp only [m]; have hex : ∃ e' : E, Sum.inl e' ∈ S := ⟨e, he⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]; exact congrArg Sum.inl (Subsingleton.elim _ _)
  have mn {X : Type u} (S : Set (E ⊕ X)) (h : ¬ ∃ e : E, Sum.inl e ∈ S) :
      m X S = Sum.inr {x : X | Sum.inr x ∈ S} := dite_eq_right_of_eq_false (eq_false h)
  refine { app X := ↾(m X), naturality {X Y} f := ?_, unit_left X := ?_, unit_right X := ?_,
           mul_left X := ?_, mul_right X := ?_ }
  · ext (S : Set (E ⊕ X))
    change m Y (Sum.map _root_.id f '' S) = Sum.map _root_.id (Set.image f) (m X S)
    by_cases h : ∃ e : E, Sum.inl e ∈ S
    · obtain ⟨e, he⟩ := h; rw [mp S e he, mp (Sum.map _root_.id f '' S) e ⟨_, he, rfl⟩]; rfl
    · rw [mn S h, mn (Sum.map _root_.id f '' S) fun ⟨_, s, hs, hse⟩ ↦ by
        cases s with | inl e => exact h ⟨e, hs⟩ | inr _ => cases hse]
      dsimp [Sum.map]; congr 1; ext y; simp only [Set.mem_image]
      refine ⟨fun ⟨s, hs, hsy⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨Sum.inr x, hx, rfl⟩⟩
      cases s with | inl _ => cases hsy | inr x => exact ⟨x, hs, Sum.inr.inj hsy⟩
  · ext (s : E ⊕ X); change m X {s} = Sum.map _root_.id (fun x ↦ ({x} : Set X)) s
    cases s with
    | inl e => exact mp {Sum.inl e} e rfl
    | inr x =>
      rw [mn {Sum.inr x} fun ⟨_, he'⟩ ↦ by cases Set.mem_singleton_iff.mp he']
      congr 1; ext y; simp [eq_comm]
  · ext (A : Set X); change m X (Sum.inr '' A) = Sum.inr A
    rw [mn (Sum.inr '' A) fun ⟨_, _, _, hxe⟩ ↦ by cases hxe]; congr 1; ext x; simp
  · ext (𝒜 : Set (Set (E ⊕ X)))
    change m X (⋃₀ 𝒜) = Sum.map _root_.id Set.sUnion (m (Set X) (m X '' 𝒜))
    by_cases h : ∃ e : E, Sum.inl e ∈ ⋃₀ 𝒜
    · obtain ⟨e, A, hA, heA⟩ := h
      rw [mp (⋃₀ 𝒜) e ⟨A, hA, heA⟩, mp (m X '' 𝒜) e ⟨A, hA, mp A e heA⟩]; rfl
    · rw [mn _ h, mn (m X '' 𝒜) fun ⟨_, A, hA, hAe⟩ ↦ by
        rw [mn A fun ⟨e, he⟩ ↦ h ⟨e, A, hA, he⟩] at hAe; cases hAe]
      dsimp [Sum.map]; congr 1; ext x; simp only [Set.mem_sUnion, Set.mem_image]
      refine ⟨fun ⟨A, hA, hxA⟩ ↦ ⟨_, ⟨A, hA, mn A fun ⟨e, he⟩ ↦ h ⟨e, A, hA, he⟩⟩, hxA⟩,
        fun ⟨B, ⟨A, hA, hAB⟩, hxB⟩ ↦ ?_⟩
      rw [mn A fun ⟨e, he⟩ ↦ h ⟨e, A, hA, he⟩] at hAB
      have hBA : B = {y : X | Sum.inr y ∈ A} := (Sum.inr.inj hAB).symm
      rw [hBA] at hxB; exact ⟨A, hA, hxB⟩
  · ext (S : Set (E ⊕ (E ⊕ X)))
    change m X (Sum.elim Sum.inl _root_.id '' S) =
      Sum.elim Sum.inl _root_.id (Sum.map _root_.id (m X) (m (E ⊕ X) S))
    by_cases h : ∃ e : E, Sum.inl e ∈ Sum.elim Sum.inl _root_.id '' S
    · obtain ⟨e, s, hs, hse⟩ := h; rw [mp (Sum.elim Sum.inl _root_.id '' S) e ⟨s, hs, hse⟩]
      by_cases h1 : ∃ e' : E, Sum.inl e' ∈ S
      · obtain ⟨e', he'⟩ := h1; rw [mp S e' he']; exact congrArg Sum.inl (Subsingleton.elim _ _)
      · rw [mn S h1]; cases s with
        | inl e' => exact False.elim (h1 ⟨e', hs⟩)
        | inr t => dsimp [Sum.elim, Sum.map] at *; subst hse; rw [mp _ e hs]
    · rw [mn _ h, mn S fun ⟨e', he'⟩ ↦ h ⟨e', Sum.inl e', he', rfl⟩]; dsimp [Sum.map]
      rw [mn {u | Sum.inr u ∈ S} fun ⟨e', he'⟩ ↦ h ⟨e', Sum.inr (Sum.inl e'), he', rfl⟩]
      dsimp [Sum.elim]
      congr 1; ext x; simp only [Set.mem_image]
      refine ⟨fun ⟨s, hs, hsx⟩ ↦ ?_, fun hx ↦ ⟨Sum.inr (Sum.inr x), hx, rfl⟩⟩
      cases s with | inl _ => cases hsx | inr t => dsimp [Sum.elim] at hsx; subst hsx; exact hs

/-- Plotkin's obstruction: any distributive law of `setTypeMonad` over `exceptTypeMonad E` forces
`E` to be a subsingleton. -/
theorem subsingleton_of_distributiveLaw_setTypeMonad_exceptTypeMonad {E : Type u}
    (l : DistributiveLaw setTypeMonad (exceptTypeMonad E)) : Subsingleton E := by
  refine ⟨fun e₀ e₁ ↦ ?_⟩
  let appFn (Y : Type u) (S : Set (E ⊕ Y)) : E ⊕ Set Y := l.app Y S
  have hunitL (Y : Type u) (e : E) : appFn Y ({Sum.inl e} : Set (E ⊕ Y)) = Sum.inl e :=
    congrArg (fun f ↦ f (Sum.inl e)) (l.unit_left Y)
  have hunitR (Y : Type u) : appFn Y (∅ : Set (E ⊕ Y)) = Sum.inr ∅ := by
    have hr := congrArg (fun f ↦ f (∅ : Set Y)) (l.unit_right Y)
    change appFn Y (Sum.inr '' (∅ : Set Y)) = Sum.inr ∅ at hr; simpa only [Set.image_empty] using hr
  have hpair_empty (Y : Type u) (e : E) :
      appFn (Set Y) ({Sum.inl e, Sum.inr ∅} : Set (E ⊕ Set Y)) = Sum.inl e := by
    let 𝒜 : Set (Set (E ⊕ Y)) := {{Sum.inl e}, ∅}
    have hml := congrArg (fun f ↦ f 𝒜) (l.mul_left Y)
    change appFn Y (⋃₀ 𝒜) = Sum.map _root_.id Set.sUnion (appFn (Set Y) (appFn Y '' 𝒜)) at hml
    rw [show (⋃₀ 𝒜 : Set (E ⊕ Y)) = {Sum.inl e} by ext z; simp [𝒜], hunitL Y e,
      show (appFn Y '' 𝒜 : Set (E ⊕ Set Y)) = {Sum.inl e, Sum.inr ∅} by
        ext z; simp [𝒜, hunitL Y e, hunitR Y]] at hml
    cases hval : appFn (Set Y) {Sum.inl e, Sum.inr ∅} with
    | inl _ => rw [hval] at hml; exact congrArg Sum.inl (Sum.inl.inj hml).symm
    | inr _ => rw [hval] at hml; cases hml
  have hpair (Y : Type u) (e : E) (y : Y) :
      appFn Y ({Sum.inl e, Sum.inr y} : Set (E ⊕ Y)) = Sum.inl e := by
    have hnat := congrArg (fun f ↦ f ({Sum.inl e, Sum.inr ∅} : Set (E ⊕ Set PUnit.{u + 1})))
      (l.toNatTrans.naturality (↾fun _ : Set PUnit.{u + 1} ↦ y))
    change appFn Y (Sum.map _root_.id (fun _ : Set PUnit.{u + 1} ↦ y) '' _) =
      Sum.map _root_.id (Set.image _) (appFn (Set PUnit.{u + 1}) {Sum.inl e, Sum.inr ∅}) at hnat
    rw [show Sum.map _root_.id (fun _ : Set PUnit.{u + 1} ↦ y) ''
          ({Sum.inl e, Sum.inr ∅} : Set (E ⊕ Set PUnit.{u + 1})) = {Sum.inl e, Sum.inr y} by
        ext z; simp [Sum.map], hpair_empty PUnit.{u + 1} e] at hnat
    exact hnat
  have hmr (a b : E) : appFn PEmpty.{u + 1} ({Sum.inl a, Sum.inl b} : Set (E ⊕ PEmpty.{u + 1})) =
      Sum.inl a := by
    have h := congrArg (fun f ↦ f ({Sum.inl a, Sum.inr (Sum.inl b)} :
      Set (E ⊕ (E ⊕ PEmpty.{u + 1})))) (l.mul_right PEmpty.{u + 1})
    change appFn PEmpty.{u + 1} (Sum.elim Sum.inl _root_.id '' _) = Sum.elim Sum.inl _root_.id
      (Sum.map _root_.id (appFn PEmpty.{u + 1}) (appFn (E ⊕ PEmpty.{u + 1}) _)) at h
    rw [show Sum.elim Sum.inl _root_.id '' ({Sum.inl a, Sum.inr (Sum.inl b)} :
          Set (E ⊕ (E ⊕ PEmpty.{u + 1}))) = {Sum.inl a, Sum.inl b} by ext z; simp,
      hpair (E ⊕ PEmpty.{u + 1}) a (Sum.inl b)] at h
    exact h
  have hswap : ({Sum.inl e₀, Sum.inl e₁} : Set (E ⊕ PEmpty.{u + 1})) = {Sum.inl e₁, Sum.inl e₀} :=
    Set.pair_comm _ _
  exact Sum.inl.inj ((hmr e₀ e₁).symm.trans (hswap ▸ hmr e₁ e₀))

/-- **Plotkin's Characterization of Powerset--Exception Distributivity**: `setTypeMonad`
distributes over `exceptTypeMonad E` on `Type u` if and only if `E` is a subsingleton. -/
theorem nonempty_distributiveLaw_setTypeMonad_exceptTypeMonad_iff (E : Type u) :
    Nonempty (DistributiveLaw setTypeMonad (exceptTypeMonad E)) ↔ Subsingleton E :=
  ⟨fun ⟨l⟩ ↦ subsingleton_of_distributiveLaw_setTypeMonad_exceptTypeMonad l,
   fun _ ↦ ⟨setExceptDistributiveLawOfSubsingleton E⟩⟩

/-- For any nontrivial exception type `E`, there is no Beck distributive law of `setTypeMonad`
over `exceptTypeMonad E`. -/
theorem isEmpty_distributiveLaw_setTypeMonad_exceptTypeMonad (E : Type u) [Nontrivial E] :
    IsEmpty (DistributiveLaw setTypeMonad (exceptTypeMonad E)) :=
  ⟨fun l ↦ not_subsingleton E (subsingleton_of_distributiveLaw_setTypeMonad_exceptTypeMonad l)⟩

/-- Concrete nontrivial witness: there is no Beck distributive law of `setTypeMonad` over
`exceptTypeMonad Bool`. -/
theorem isEmpty_distributiveLaw_setTypeMonad_exceptTypeMonad_bool :
    IsEmpty (DistributiveLaw setTypeMonad (exceptTypeMonad Bool)) :=
  isEmpty_distributiveLaw_setTypeMonad_exceptTypeMonad Bool

/-- Concrete nontrivial witness: the writer–exception distributive law for `W = ℕ` and `E = Bool`
is not a natural isomorphism. -/
theorem not_isIso_writerExceptDistributiveLaw_nat_bool :
    ¬ IsIso (C := Type 0 ⥤ Type 0) (writerExceptDistributiveLaw ℕ Bool).toNatTrans :=
  not_isIso_writerExceptDistributiveLaw_toNatTrans ℕ Bool

end TypeMonadsAndPlotkin
end CategoryTheory.Monad
