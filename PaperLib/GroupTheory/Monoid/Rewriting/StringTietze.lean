module

public import PaperLib.GroupTheory.Monoid.Rewriting.StringRewriting
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Basic.Finite.Sum

/-!
# Elementary Tietze Transformations for String Rewriting Systems

This module formalizes elementary Tietze transformations of types 1–4 for string rewriting
systems (`R : FreeMonoid α → FreeMonoid α → Prop`) over arbitrary alphabets `α : Type u`,
invariance of the presented monoid `PresentedMonoid R` under elementary Tietze sequences,
equivariance and invertibility up to alphabet bijection, Tietze's theorem connecting any two finite
presentations of isomorphic monoids up to alphabet bijection, and concrete nontrivial
finite-presentation witnesses for `Multiplicative (ZMod 2)`.

## Main declarations

* `PaperLib.FreeMonoid.mapHomRel`, `PaperLib.FreeMonoid.elimGenHom`,
  `PaperLib.FreeMonoid.sumRel`, `PaperLib.FreeMonoid.presentedMonoidSumRelEquivCoprod`: relation
  pushforward along monoid homomorphisms, generator-elimination homomorphisms, disjoint-union SRS
  presentations, and the canonical isomorphism
  `PresentedMonoid (sumRel R L) ≃* PresentedMonoid R ∗ PresentedMonoid L`.
* `PaperLib.FreeMonoid.ElementaryTietzeStep`, `PaperLib.FreeMonoid.ElementaryTietzeSeq`: one-step
  elementary Tietze transformations (types 1–4: `addRel`, `delRel`, `addGen`, `delGen`) and their
  reflexive transitive closure on `Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop)`.
* `PaperLib.FreeMonoid.ElementaryTietzeStep.presentedMonoidEquiv`,
  `PaperLib.FreeMonoid.ElementaryTietzeSeq.presentedMonoidEquiv`: invariance of `PresentedMonoid`
  up to monoid isomorphism along elementary Tietze steps and sequences.
* `PaperLib.FreeMonoid.ElementaryTietzeStep.mapEquiv`,
  `PaperLib.FreeMonoid.ElementaryTietzeSeq.mapEquiv`,
  `PaperLib.FreeMonoid.ElementaryTietzeStep.symm`,
  `PaperLib.FreeMonoid.ElementaryTietzeSeq.symm`: equivariance and invertibility of elementary
  Tietze transformations up to alphabet bijection.
* `PaperLib.FreeMonoid.tietze_theorem`: Tietze's theorem showing that any two finite string
  rewriting presentations `(α, R)` and `(β, L)` with isomorphic presented monoids are connected by
  `ElementaryTietzeSeq` up to an alphabet bijection `e : γ ≃ β`.
* `PaperLib.FreeMonoid.zmod2Rel1`, `PaperLib.FreeMonoid.zmod2Rel2`,
  `PaperLib.FreeMonoid.nontrivial_presentedMonoid_zmod2Rel1`,
  `PaperLib.FreeMonoid.nontrivial_presentedMonoid_zmod2Rel2`,
  `PaperLib.FreeMonoid.zmod2Presentation1Equiv`, `PaperLib.FreeMonoid.zmod2Presentation2Equiv`,
  `PaperLib.FreeMonoid.elementaryTietzeSeq_zmod2Rel1_zmod2Rel2`: concrete `[Nontrivial]` finite
  presentations of `Multiplicative (ZMod 2)` connected by `ElementaryTietzeSeq` up to alphabet
  bijection.

## References

* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998,
  ISBN 0-521-77920-0.
* T. Evans, *The Word Problem for Abstract Algebras*, J. London Math. Soc. s1-26 (1951), 64–71,
  doi:10.1112/jlms/s1-26.1.64.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 89, Springer-Verlag, Berlin, 1977, ISBN 3-540-07642-5.
* F. Otto, M. Katsura, and Y. Kobayashi, *Infinite Convergent String-rewriting Systems and
  Cross-sections for Finitely Presented Monoids*, J. Symbolic Comput. 26 (1998), 621–648,
  doi:10.1006/jsco.1998.0230.
* C. C. Squier, *Word problems and a homological finiteness condition for monoids*, J. Pure Appl.
  Algebra 49 (1987), 201–217, doi:10.1016/0022-4049(87)90129-0.
-/

public section

namespace PaperLib.FreeMonoid

open _root_.FreeMonoid

universe u v

section RelationPushforward

/-- Pushforward rule relation `φ_*(R)` on `FreeMonoid β` along a monoid homomorphism
`φ : FreeMonoid α →* FreeMonoid β`. -/
@[expose] def mapHomRel {α : Type u} {β : Type v} (φ : FreeMonoid α →* FreeMonoid β)
    (R : FreeMonoid α → FreeMonoid α → Prop) (u v : FreeMonoid β) : Prop :=
  ∃ l r : FreeMonoid α, R l r ∧ φ l = u ∧ φ r = v

/-- Definitional unfolding of `PaperLib.FreeMonoid.mapHomRel`. -/
theorem mapHomRel_def {α : Type u} {β : Type v} (φ : FreeMonoid α →* FreeMonoid β)
    (R : FreeMonoid α → FreeMonoid α → Prop) (u v : FreeMonoid β) :
    mapHomRel φ R u v = (∃ l r : FreeMonoid α, R l r ∧ φ l = u ∧ φ r = v) := rfl

/-- Characterization of `PaperLib.FreeMonoid.mapHomRel`. -/
@[grind =] theorem mapHomRel_iff {α : Type u} {β : Type v}
    {φ : FreeMonoid α →* FreeMonoid β} {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid β} :
    mapHomRel φ R u v ↔ ∃ l r : FreeMonoid α, R l r ∧ φ l = u ∧ φ r = v := Iff.rfl

/-- Pushing forward along `FreeMonoid.map f` agrees with `PaperLib.FreeMonoid.mapRel f`. -/
theorem mapHomRel_map {α : Type u} {β : Type v} (f : α → β)
    (R : FreeMonoid α → FreeMonoid α → Prop) :
    mapHomRel (FreeMonoid.map f) R = mapRel f R := rfl

/-- Composition law for `PaperLib.FreeMonoid.mapHomRel`. -/
theorem mapHomRel_comp {α : Type u} {β : Type v} {γ : Type*}
    (ψ : FreeMonoid β →* FreeMonoid γ) (φ : FreeMonoid α →* FreeMonoid β)
    (R : FreeMonoid α → FreeMonoid α → Prop) :
    mapHomRel (ψ.comp φ) R = mapHomRel ψ (mapHomRel φ R) := by
  funext u v; apply propext; constructor
  · rintro ⟨l, r, hlr, rfl, rfl⟩; exact ⟨φ l, φ r, ⟨l, r, hlr, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨_, _, ⟨l, r, hlr, rfl, rfl⟩, rfl, rfl⟩; exact ⟨l, r, hlr, rfl, rfl⟩

/-- Composition law for `PaperLib.FreeMonoid.mapRel`. -/
theorem mapRel_comp {α : Type u} {β : Type v} {γ : Type*} (g : β → γ) (f : α → β)
    (R : FreeMonoid α → FreeMonoid α → Prop) :
    mapRel (g ∘ f) R = mapRel g (mapRel f R) := by
  rw [← mapHomRel_map, FreeMonoid.map_comp, mapHomRel_comp, mapHomRel_map, mapHomRel_map]

/-- Identity law for `PaperLib.FreeMonoid.mapRel`. -/
theorem mapRel_id {α : Type u} (R : FreeMonoid α → FreeMonoid α → Prop) :
    mapRel id R = R := by
  funext u v; apply propext; simp [mapRel_iff]

private lemma freeMonoidMap_injective {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (FreeMonoid.map f) := by
  intro x y hxy
  have hlist := List.map_injective_iff.mpr hf (congrArg FreeMonoid.toList hxy)
  rw [← FreeMonoid.ofList_toList x, ← FreeMonoid.ofList_toList y, hlist]

private lemma mapRel_comp_apply {α : Type u} {β : Type v} {γ : Type*} (g : β → γ) (f : α → β)
    (R : FreeMonoid α → FreeMonoid α → Prop) (x y : FreeMonoid γ) :
    mapRel g (mapRel f R) x y ↔ mapRel (g ∘ f) R x y := by rw [mapRel_comp]

private lemma mapRel_or_apply {α : Type u} {β : Type v} (f : α → β)
    (R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop) (x y : FreeMonoid β) :
    mapRel f (fun u v ↦ R₁ u v ∨ R₂ u v) x y ↔ mapRel f R₁ x y ∨ mapRel f R₂ x y := by
  simp only [mapRel_iff]; constructor
  · rintro ⟨l, r, h | h, hl, hr⟩; exacts [Or.inl ⟨l, r, h, hl, hr⟩, Or.inr ⟨l, r, h, hl, hr⟩]
  · rintro (⟨l, r, h, hl, hr⟩ | ⟨l, r, h, hl, hr⟩)
    exacts [⟨l, r, Or.inl h, hl, hr⟩, ⟨l, r, Or.inr h, hl, hr⟩]

private lemma mapRel_singleton_apply {α : Type u} {β : Type v} (f : α → β)
    (a b : FreeMonoid α) (x y : FreeMonoid β) :
    mapRel f (fun u v ↦ u = a ∧ v = b) x y ↔
      x = FreeMonoid.map f a ∧ y = FreeMonoid.map f b := by
  simp only [mapRel_iff]; constructor
  · rintro ⟨l, r, ⟨rfl, rfl⟩, hl, hr⟩; exact ⟨hl.symm, hr.symm⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨a, b, ⟨rfl, rfl⟩, rfl, rfl⟩

private lemma mapRel_diff_singleton_apply {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) (R : FreeMonoid α → FreeMonoid α → Prop)
    (a b : FreeMonoid α) (x y : FreeMonoid β) :
    mapRel f (fun u v ↦ R u v ∧ ¬ (u = a ∧ v = b)) x y ↔
      mapRel f R x y ∧ ¬ (x = FreeMonoid.map f a ∧ y = FreeMonoid.map f b) := by
  simp only [mapRel_iff]; constructor
  · rintro ⟨l, r, ⟨hlr, hne⟩, rfl, rfl⟩
    refine ⟨⟨l, r, hlr, rfl, rfl⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
    exact hne ⟨freeMonoidMap_injective hf ha, freeMonoidMap_injective hf hb⟩
  · rintro ⟨⟨l, r, hlr, rfl, rfl⟩, hne⟩
    exact ⟨l, r, ⟨hlr, fun ⟨ha, hb⟩ ↦ hne ⟨congrArg (FreeMonoid.map f) ha,
      congrArg (FreeMonoid.map f) hb⟩⟩, rfl, rfl⟩

private lemma mapRel_exists_apply {α : Type u} {β : Type v} {ι : Type*} (f : α → β)
    (a b : ι → FreeMonoid α) (x y : FreeMonoid β) :
    mapRel f (fun u v ↦ ∃ i : ι, u = a i ∧ v = b i) x y ↔
      ∃ i : ι, x = FreeMonoid.map f (a i) ∧ y = FreeMonoid.map f (b i) := by
  simp only [mapRel_iff]; constructor
  · rintro ⟨l, r, ⟨i, rfl, rfl⟩, hl, hr⟩; exact ⟨i, hl.symm, hr.symm⟩
  · rintro ⟨i, rfl, rfl⟩; exact ⟨a i, b i, ⟨i, rfl, rfl⟩, rfl, rfl⟩

private lemma mapRel_symm_iff {α : Type u} {β : Type v} (e : α ≃ β)
    (R : FreeMonoid β → FreeMonoid β → Prop) (u v : FreeMonoid α) :
    mapRel e.symm R u v ↔ R (FreeMonoid.map e u) (FreeMonoid.map e v) := by
  simp only [mapRel_iff]; constructor
  · rintro ⟨l, r, hlr, rfl, rfl⟩; simpa using hlr
  · intro h; exact ⟨FreeMonoid.map e u, FreeMonoid.map e v, h, by simp, by simp⟩

private lemma mapRel_equiv_iff {α : Type u} {β : Type v} (e : α ≃ β)
    (R : FreeMonoid α → FreeMonoid α → Prop) (u v : FreeMonoid β) :
    mapRel e R u v ↔ R (FreeMonoid.map e.symm u) (FreeMonoid.map e.symm v) :=
  mapRel_symm_iff e.symm R u v

/-- Generator-elimination monoid homomorphism `FreeMonoid α →* FreeMonoid {x : α // x ≠ a}`
mapping `of a` to `u` and `of x` (`x ≠ a`) to `of ⟨x, hx⟩`. -/
@[expose] noncomputable def elimGenHom {α : Type u} (a : α) (u : FreeMonoid {x : α // x ≠ a}) :
    FreeMonoid α →* FreeMonoid {x : α // x ≠ a} :=
  FreeMonoid.lift fun x ↦ by
    classical
    exact if h : x = a then u else of ⟨x, h⟩

/-- Definitional unfolding of `PaperLib.FreeMonoid.elimGenHom`. -/
theorem elimGenHom_def {α : Type u} (a : α) (u : FreeMonoid {x : α // x ≠ a}) :
    elimGenHom a u = FreeMonoid.lift (fun x ↦ by
      classical
      exact if h : x = a then u else of ⟨x, h⟩) := rfl

/-- Evaluating `PaperLib.FreeMonoid.elimGenHom a u` on the eliminated generator `of a`. -/
@[simp, grind =] theorem elimGenHom_of_eq {α : Type u} (a : α)
    (u : FreeMonoid {x : α // x ≠ a}) : elimGenHom a u (of a) = u := by
  classical
  simp [elimGenHom]

/-- Evaluating `PaperLib.FreeMonoid.elimGenHom a u` on a retained generator `of x` (`x ≠ a`). -/
@[simp, grind =] theorem elimGenHom_of_ne {α : Type u} (a : α)
    (u : FreeMonoid {x : α // x ≠ a}) {x : α} (hx : x ≠ a) :
    elimGenHom a u (of x) = of ⟨x, hx⟩ := by
  classical
  simp [elimGenHom, hx]

/-- `PaperLib.FreeMonoid.elimGenHom a u` is left inverse to `FreeMonoid.map Subtype.val`. -/
@[simp, grind =] theorem elimGenHom_map_subtypeVal {α : Type u} (a : α)
    (u : FreeMonoid {x : α // x ≠ a}) (w : FreeMonoid {x : α // x ≠ a}) :
    elimGenHom a u (FreeMonoid.map Subtype.val w) = w := by
  suffices h : (elimGenHom a u).comp (FreeMonoid.map Subtype.val) = MonoidHom.id _ from
    DFunLike.congr_fun h w
  ext ⟨x, hx⟩; simp [hx]

/-- Every word `w : FreeMonoid α` is Thue-equivalent to `map Subtype.val (elimGenHom a u w)`
whenever `R (of a) (map Subtype.val u)`. -/
theorem thueEquiv_map_subtypeVal_elimGenHom {α : Type u} {a : α}
    {u : FreeMonoid {x : α // x ≠ a}} {R : FreeMonoid α → FreeMonoid α → Prop}
    (hRa : R (of a) (FreeMonoid.map Subtype.val u)) (w : FreeMonoid α) :
    ThueEquiv R w (FreeMonoid.map Subtype.val (elimGenHom a u w)) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp [ThueEquiv.refl]
  | of x =>
    classical
    by_cases hx : x = a
    · subst hx; simpa using ThueEquiv.of_rule hRa
    · simp [hx, ThueEquiv.refl]
  | mul x y ihx ihy => simpa only [map_mul] using ihx.mul ihy

/-- Disjoint union of two string rewriting systems `R` on `FreeMonoid α` and `L` on
`FreeMonoid β` over the sum alphabet `α ⊕ β`. -/
@[expose] def sumRel {α : Type u} {β : Type v} (R : FreeMonoid α → FreeMonoid α → Prop)
    (L : FreeMonoid β → FreeMonoid β → Prop) (u v : FreeMonoid (α ⊕ β)) : Prop :=
  mapRel Sum.inl R u v ∨ mapRel Sum.inr L u v

/-- Definitional unfolding of `PaperLib.FreeMonoid.sumRel`. -/
theorem sumRel_def {α : Type u} {β : Type v} (R : FreeMonoid α → FreeMonoid α → Prop)
    (L : FreeMonoid β → FreeMonoid β → Prop) (u v : FreeMonoid (α ⊕ β)) :
    sumRel R L u v = (mapRel Sum.inl R u v ∨ mapRel Sum.inr L u v) := rfl

/-- Characterization of `PaperLib.FreeMonoid.sumRel`. -/
@[simp, grind =] theorem sumRel_iff {α : Type u} {β : Type v}
    {R : FreeMonoid α → FreeMonoid α → Prop} {L : FreeMonoid β → FreeMonoid β → Prop}
    {u v : FreeMonoid (α ⊕ β)} :
    sumRel R L u v ↔ mapRel Sum.inl R u v ∨ mapRel Sum.inr L u v := Iff.rfl

/-- Canonical monoid isomorphism between `PresentedMonoid (sumRel R L)` and the coproduct
`PresentedMonoid R ∗ PresentedMonoid L`. -/
@[expose] def presentedMonoidSumRelEquivCoprod {α : Type u} {β : Type v}
    (R : FreeMonoid α → FreeMonoid α → Prop) (L : FreeMonoid β → FreeMonoid β → Prop) :
    PresentedMonoid (sumRel R L) ≃* Monoid.Coprod (PresentedMonoid R) (PresentedMonoid L) :=
  let inlM : PresentedMonoid R →* Monoid.Coprod (PresentedMonoid R) (PresentedMonoid L) :=
    Monoid.Coprod.inl
  let inrM : PresentedMonoid L →* Monoid.Coprod (PresentedMonoid R) (PresentedMonoid L) :=
    Monoid.Coprod.inr
  let f : α ⊕ β → Monoid.Coprod (PresentedMonoid R) (PresentedMonoid L) :=
    Sum.elim (fun a ↦ inlM (PresentedMonoid.of R a)) (fun b ↦ inrM (PresentedMonoid.of L b))
  MonoidHom.toMulEquiv
    (PresentedMonoid.lift f (fun u v huv ↦ by
      have hcomp_inl : (FreeMonoid.lift f).comp (FreeMonoid.map Sum.inl) =
          inlM.comp (PresentedMonoid.mk R) := by ext a; rfl
      have hcomp_inr : (FreeMonoid.lift f).comp (FreeMonoid.map Sum.inr) =
          inrM.comp (PresentedMonoid.mk L) := by ext b; rfl
      rcases huv with ⟨l, r, hlr, rfl, rfl⟩ | ⟨l, r, hlr, rfl, rfl⟩
      · change ((FreeMonoid.lift f).comp (FreeMonoid.map Sum.inl)) l =
          ((FreeMonoid.lift f).comp (FreeMonoid.map Sum.inl)) r
        rw [hcomp_inl]; exact congrArg inlM (PresentedMonoid.mk_eq_mk_of_rel hlr)
      · change ((FreeMonoid.lift f).comp (FreeMonoid.map Sum.inr)) l =
          ((FreeMonoid.lift f).comp (FreeMonoid.map Sum.inr)) r
        rw [hcomp_inr]; exact congrArg inrM (PresentedMonoid.mk_eq_mk_of_rel hlr)))
    (Monoid.Coprod.lift
      (PresentedMonoid.lift (fun a ↦ PresentedMonoid.of (sumRel R L) (Sum.inl a))
        (fun l r hlr ↦ by
          have hcomp : FreeMonoid.lift (fun a ↦ PresentedMonoid.of (sumRel R L) (Sum.inl a)) =
              (PresentedMonoid.mk (sumRel R L)).comp (FreeMonoid.map Sum.inl) := by ext a; rfl
          rw [hcomp]; exact PresentedMonoid.mk_eq_mk_of_rel (Or.inl ⟨l, r, hlr, rfl, rfl⟩)))
      (PresentedMonoid.lift (fun b ↦ PresentedMonoid.of (sumRel R L) (Sum.inr b))
        (fun l r hlr ↦ by
          have hcomp : FreeMonoid.lift (fun b ↦ PresentedMonoid.of (sumRel R L) (Sum.inr b)) =
              (PresentedMonoid.mk (sumRel R L)).comp (FreeMonoid.map Sum.inr) := by ext b; rfl
          rw [hcomp]; exact PresentedMonoid.mk_eq_mk_of_rel (Or.inr ⟨l, r, hlr, rfl, rfl⟩))))
    (by ext x; rcases x with a | b <;> rfl)
    (by apply Monoid.Coprod.hom_ext <;> ext _ <;> rfl)

/-- Evaluating `PaperLib.FreeMonoid.presentedMonoidSumRelEquivCoprod` on
`PresentedMonoid.of (sumRel R L)`. -/
@[simp, grind =] theorem presentedMonoidSumRelEquivCoprod_apply_of {α : Type u} {β : Type v}
    (R : FreeMonoid α → FreeMonoid α → Prop) (L : FreeMonoid β → FreeMonoid β → Prop)
    (x : α ⊕ β) :
    presentedMonoidSumRelEquivCoprod R L (PresentedMonoid.of (sumRel R L) x) =
      Sum.elim (fun a ↦ (Monoid.Coprod.inl : PresentedMonoid R →*
        Monoid.Coprod (PresentedMonoid R) (PresentedMonoid L)) (PresentedMonoid.of R a))
        (fun b ↦ (Monoid.Coprod.inr : PresentedMonoid L →*
        Monoid.Coprod (PresentedMonoid R) (PresentedMonoid L)) (PresentedMonoid.of L b)) x := by
  rcases x with a | b <;> rfl

/-- Evaluating the inverse of `PaperLib.FreeMonoid.presentedMonoidSumRelEquivCoprod` on
`Monoid.Coprod.inl`. -/
@[simp, grind =] theorem presentedMonoidSumRelEquivCoprod_symm_apply_inl
    {α : Type u} {β : Type v} (R : FreeMonoid α → FreeMonoid α → Prop)
    (L : FreeMonoid β → FreeMonoid β → Prop) (a : α) :
    (presentedMonoidSumRelEquivCoprod R L).symm
      ((Monoid.Coprod.inl : PresentedMonoid R →*
        Monoid.Coprod (PresentedMonoid R) (PresentedMonoid L)) (PresentedMonoid.of R a)) =
      PresentedMonoid.of (sumRel R L) (Sum.inl a) := rfl

/-- Evaluating the inverse of `PaperLib.FreeMonoid.presentedMonoidSumRelEquivCoprod` on
`Monoid.Coprod.inr`. -/
@[simp, grind =] theorem presentedMonoidSumRelEquivCoprod_symm_apply_inr
    {α : Type u} {β : Type v} (R : FreeMonoid α → FreeMonoid α → Prop)
    (L : FreeMonoid β → FreeMonoid β → Prop) (b : β) :
    (presentedMonoidSumRelEquivCoprod R L).symm
      ((Monoid.Coprod.inr : PresentedMonoid L →*
        Monoid.Coprod (PresentedMonoid R) (PresentedMonoid L)) (PresentedMonoid.of L b)) =
      PresentedMonoid.of (sumRel R L) (Sum.inr b) := rfl

end RelationPushforward

section ElementaryTietze

/-- One-step elementary Tietze transformation (types 1–4) between string rewriting systems
bundled as `Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop)`. -/
inductive ElementaryTietzeStep :
    Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop) →
    Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop) → Prop
  /-- Type 1: adjoin a Thue-equivalent rule `(u, v)` (`ThueEquiv R u v`). -/
  | addRel {α : Type u} (R : FreeMonoid α → FreeMonoid α → Prop) (u v : FreeMonoid α)
      (h : ThueEquiv R u v) :
      ElementaryTietzeStep ⟨α, R⟩ ⟨α, fun x y ↦ R x y ∨ (x = u ∧ y = v)⟩
  /-- Type 2: remove a redundant rule `(u, v)` (`R u v` and `ThueEquiv (R \ {(u, v)}) u v`). -/
  | delRel {α : Type u} (R : FreeMonoid α → FreeMonoid α → Prop) (u v : FreeMonoid α)
      (hR : R u v) (h : ThueEquiv (fun x y ↦ R x y ∧ ¬ (x = u ∧ y = v)) u v) :
      ElementaryTietzeStep ⟨α, R⟩ ⟨α, fun x y ↦ R x y ∧ ¬ (x = u ∧ y = v)⟩
  /-- Type 3: adjoin a fresh generator `Sum.inr () : α ⊕ Unit` with defining rule
  `(of (Sum.inr ()), map Sum.inl a)`. -/
  | addGen {α : Type u} (R : FreeMonoid α → FreeMonoid α → Prop) (a : FreeMonoid α) :
      ElementaryTietzeStep ⟨α, R⟩
        ⟨α ⊕ Unit, fun x y ↦ mapRel Sum.inl R x y ∨ (x = of (Sum.inr ()) ∧ y = map Sum.inl a)⟩
  /-- Type 4: eliminate a generator `a : α` with defining rule `(of a, map Subtype.val u)` where
  `u : FreeMonoid {x : α // x ≠ a}`, pushing remaining rules forward along `elimGenHom a u`. -/
  | delGen {α : Type u} (R : FreeMonoid α → FreeMonoid α → Prop) (a : α)
      (u : FreeMonoid {x : α // x ≠ a}) (hR : R (of a) (FreeMonoid.map Subtype.val u)) :
      ElementaryTietzeStep ⟨α, R⟩
        ⟨{x : α // x ≠ a},
          mapHomRel (elimGenHom a u)
            (fun x y ↦ R x y ∧ ¬ (x = of a ∧ y = FreeMonoid.map Subtype.val u))⟩

/-- Type-1 elementary Tietze step with explicit target relation equality. -/
theorem ElementaryTietzeStep.addRel_of_eq {α : Type u}
    {R L : FreeMonoid α → FreeMonoid α → Prop} (u v : FreeMonoid α)
    (h : ThueEquiv R u v) (hL : L = fun x y ↦ R x y ∨ (x = u ∧ y = v)) :
    ElementaryTietzeStep ⟨α, R⟩ ⟨α, L⟩ := by subst hL; exact .addRel R u v h

/-- Type-2 elementary Tietze step with explicit target relation equality. -/
theorem ElementaryTietzeStep.delRel_of_eq {α : Type u}
    {R L : FreeMonoid α → FreeMonoid α → Prop} (u v : FreeMonoid α)
    (hR : R u v) (h : ThueEquiv (fun x y ↦ R x y ∧ ¬ (x = u ∧ y = v)) u v)
    (hL : L = fun x y ↦ R x y ∧ ¬ (x = u ∧ y = v)) :
    ElementaryTietzeStep ⟨α, R⟩ ⟨α, L⟩ := by subst hL; exact .delRel R u v hR h

/-- Type-3 elementary Tietze step with explicit target relation equality. -/
theorem ElementaryTietzeStep.addGen_of_eq {α : Type u}
    (R : FreeMonoid α → FreeMonoid α → Prop)
    (L : FreeMonoid (α ⊕ Unit) → FreeMonoid (α ⊕ Unit) → Prop) (a : FreeMonoid α)
    (hL : L = fun x y ↦ mapRel Sum.inl R x y ∨ (x = of (Sum.inr ()) ∧ y = map Sum.inl a)) :
    ElementaryTietzeStep ⟨α, R⟩ ⟨α ⊕ Unit, L⟩ := by subst hL; exact .addGen R a

/-- Type-4 elementary Tietze step with explicit target relation equality. -/
theorem ElementaryTietzeStep.delGen_of_eq {α : Type u}
    (R : FreeMonoid α → FreeMonoid α → Prop) (a : α)
    (L : FreeMonoid {x : α // x ≠ a} → FreeMonoid {x : α // x ≠ a} → Prop)
    (u : FreeMonoid {x : α // x ≠ a}) (hR : R (of a) (FreeMonoid.map Subtype.val u))
    (hL : L = mapHomRel (elimGenHom a u)
      (fun x y ↦ R x y ∧ ¬ (x = of a ∧ y = FreeMonoid.map Subtype.val u))) :
    ElementaryTietzeStep ⟨α, R⟩ ⟨{x : α // x ≠ a}, L⟩ := by subst hL; exact .delGen R a u hR

/-- Finite sequence of elementary Tietze transformations
(`Relation.ReflTransGen ElementaryTietzeStep`). -/
@[expose] def ElementaryTietzeSeq :
    Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop) →
    Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop) → Prop :=
  Relation.ReflTransGen ElementaryTietzeStep

/-- Definitional unfolding of `PaperLib.FreeMonoid.ElementaryTietzeSeq`. -/
theorem elementaryTietzeSeq_def :
    (ElementaryTietzeSeq :
      Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop) →
      Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop) → Prop) =
      Relation.ReflTransGen ElementaryTietzeStep := rfl

/-- Characterization of `PaperLib.FreeMonoid.ElementaryTietzeSeq` via `Relation.ReflTransGen`. -/
theorem elementaryTietzeSeq_iff_reflTransGen
    {x y : Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop)} :
    ElementaryTietzeSeq x y ↔ Relation.ReflTransGen ElementaryTietzeStep x y := Iff.rfl

/-- Reflexivity of `PaperLib.FreeMonoid.ElementaryTietzeSeq`. -/
theorem ElementaryTietzeSeq.refl
    (x : Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop)) :
    ElementaryTietzeSeq x x := Relation.ReflTransGen.refl

/-- Single-step inclusion into `PaperLib.FreeMonoid.ElementaryTietzeSeq`. -/
theorem ElementaryTietzeSeq.single
    {x y : Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop)}
    (h : ElementaryTietzeStep x y) : ElementaryTietzeSeq x y :=
  Relation.ReflTransGen.single h

/-- Prepending a step to `PaperLib.FreeMonoid.ElementaryTietzeSeq`. -/
theorem ElementaryTietzeSeq.head
    {x y z : Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop)}
    (hxy : ElementaryTietzeStep x y) (hyz : ElementaryTietzeSeq y z) :
    ElementaryTietzeSeq x z := Relation.ReflTransGen.head hxy hyz

/-- Appending a step to `PaperLib.FreeMonoid.ElementaryTietzeSeq`. -/
theorem ElementaryTietzeSeq.tail
    {x y z : Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop)}
    (hxy : ElementaryTietzeSeq x y) (hyz : ElementaryTietzeStep y z) :
    ElementaryTietzeSeq x z := Relation.ReflTransGen.tail hxy hyz

/-- Transitivity of `PaperLib.FreeMonoid.ElementaryTietzeSeq`. -/
theorem ElementaryTietzeSeq.trans
    {x y z : Sigma (fun α : Type u ↦ FreeMonoid α → FreeMonoid α → Prop)}
    (hxy : ElementaryTietzeSeq x y) (hyz : ElementaryTietzeSeq y z) :
    ElementaryTietzeSeq x z := Relation.ReflTransGen.trans hxy hyz

private noncomputable def presentedMonoidEquivOfHom {α : Type u} {β : Type v}
    {R : FreeMonoid α → FreeMonoid α → Prop} {L : FreeMonoid β → FreeMonoid β → Prop}
    (φ : FreeMonoid α →* FreeMonoid β) (ψ : FreeMonoid β →* FreeMonoid α)
    (hR : ∀ l r, R l r → ThueEquiv L (φ l) (φ r))
    (hL : ∀ l r, L l r → ThueEquiv R (ψ l) (ψ r))
    (hleft : ∀ x : α, ThueEquiv R (ψ (φ (of x))) (of x))
    (hright : ∀ y : β, ThueEquiv L (φ (ψ (of y))) (of y)) :
    PresentedMonoid R ≃* PresentedMonoid L := by
  have hcompR : FreeMonoid.lift (fun x ↦ PresentedMonoid.mk L (φ (of x))) =
      (PresentedMonoid.mk L).comp φ := by ext x; rfl
  have hcompL : FreeMonoid.lift (fun y ↦ PresentedMonoid.mk R (ψ (of y))) =
      (PresentedMonoid.mk R).comp ψ := by ext y; rfl
  let toFun : PresentedMonoid R →* PresentedMonoid L :=
    PresentedMonoid.lift (fun x ↦ PresentedMonoid.mk L (φ (of x))) (fun l r hlr ↦ by
      rw [hcompR]; exact presentedMonoid_mk_eq_iff_thueEquiv.mpr (hR l r hlr))
  let invFun : PresentedMonoid L →* PresentedMonoid R :=
    PresentedMonoid.lift (fun y ↦ PresentedMonoid.mk R (ψ (of y))) (fun l r hlr ↦ by
      rw [hcompL]; exact presentedMonoid_mk_eq_iff_thueEquiv.mpr (hL l r hlr))
  refine MonoidHom.toMulEquiv toFun invFun ?_ ?_
  · apply PresentedMonoid.ext; intro x
    have hlift : invFun (PresentedMonoid.mk L (φ (of x))) = PresentedMonoid.mk R (ψ (φ (of x))) :=
      DFunLike.congr_fun hcompL (φ (of x))
    change invFun (PresentedMonoid.mk L (φ (of x))) = PresentedMonoid.of R x
    rw [hlift]; exact presentedMonoid_mk_eq_iff_thueEquiv.mpr (hleft x)
  · apply PresentedMonoid.ext; intro y
    have hlift : toFun (PresentedMonoid.mk R (ψ (of y))) = PresentedMonoid.mk L (φ (ψ (of y))) :=
      DFunLike.congr_fun hcompR (ψ (of y))
    change toFun (PresentedMonoid.mk R (ψ (of y))) = PresentedMonoid.of L y
    rw [hlift]; exact presentedMonoid_mk_eq_iff_thueEquiv.mpr (hright y)

/-- **Invariance of presented monoids under single elementary Tietze steps**:
if `ElementaryTietzeStep ⟨α, R⟩ ⟨β, L⟩`, then
`Nonempty (PresentedMonoid R ≃* PresentedMonoid L)`. -/
theorem ElementaryTietzeStep.presentedMonoidEquiv {α β : Type u}
    {R : FreeMonoid α → FreeMonoid α → Prop} {L : FreeMonoid β → FreeMonoid β → Prop}
    (h : ElementaryTietzeStep ⟨α, R⟩ ⟨β, L⟩) :
    Nonempty (PresentedMonoid R ≃* PresentedMonoid L) := by
  cases h with
  | addRel _ u v huv =>
    refine ⟨presentedMonoidEquivOfHom (MonoidHom.id _) (MonoidHom.id _) ?_ ?_
      (fun _ ↦ .refl _) (fun _ ↦ .refl _)⟩
    · intro l r hlr; exact .of_rule (Or.inl hlr)
    · rintro l r (hlr | ⟨rfl, rfl⟩); exacts [.of_rule hlr, huv]
  | delRel _ u v _ huv =>
    refine ⟨presentedMonoidEquivOfHom (MonoidHom.id _) (MonoidHom.id _) ?_ ?_
      (fun _ ↦ .refl _) (fun _ ↦ .refl _)⟩
    · intro l r hlr
      by_cases heq : l = u ∧ r = v
      · rcases heq with ⟨rfl, rfl⟩; exact huv
      · exact .of_rule ⟨hlr, heq⟩
    · intro l r hlr; exact .of_rule hlr.1
  | addGen _ a =>
    let ψ : FreeMonoid (α ⊕ Unit) →* FreeMonoid α :=
      FreeMonoid.lift (Sum.elim FreeMonoid.of (fun _ ↦ a))
    have hψ_inl : ∀ w : FreeMonoid α, ψ (FreeMonoid.map Sum.inl w) = w := by
      intro w
      suffices hc : ψ.comp (FreeMonoid.map Sum.inl) = MonoidHom.id _ from
        DFunLike.congr_fun hc w
      ext x; rfl
    refine ⟨presentedMonoidEquivOfHom (FreeMonoid.map Sum.inl) ψ ?_ ?_ ?_ ?_⟩
    · intro l r hlr; exact .of_rule (Or.inl ⟨l, r, hlr, rfl, rfl⟩)
    · rintro l r (⟨l₀, r₀, hlr, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [hψ_inl, hψ_inl]; exact .of_rule hlr
      · simp [ψ, hψ_inl, ThueEquiv.refl]
    · intro x; rw [hψ_inl]; exact .refl _
    · rintro (x | ⟨⟩); exacts [.refl _, (ThueEquiv.of_rule (Or.inr ⟨rfl, rfl⟩)).symm]
  | delGen _ a u hRa =>
    refine ⟨presentedMonoidEquivOfHom (elimGenHom a u) (FreeMonoid.map Subtype.val)
      ?_ ?_ ?_ ?_⟩
    · intro l r hlr
      by_cases heq : l = of a ∧ r = FreeMonoid.map Subtype.val u
      · rcases heq with ⟨rfl, rfl⟩; simp [ThueEquiv.refl]
      · exact .of_rule ⟨l, r, ⟨hlr, heq⟩, rfl, rfl⟩
    · rintro l r ⟨l₀, r₀, hlr, rfl, rfl⟩
      exact (thueEquiv_map_subtypeVal_elimGenHom hRa l₀).symm.trans
        ((ThueEquiv.of_rule hlr.1).trans (thueEquiv_map_subtypeVal_elimGenHom hRa r₀))
    · intro x; exact (thueEquiv_map_subtypeVal_elimGenHom hRa (of x)).symm
    · intro y; rw [FreeMonoid.map_of, elimGenHom_of_ne a u y.2]; exact .refl _

/-- **Invariance of presented monoids under elementary Tietze sequences**:
if `ElementaryTietzeSeq ⟨α, R⟩ ⟨β, L⟩`, then
`Nonempty (PresentedMonoid R ≃* PresentedMonoid L)`. -/
theorem ElementaryTietzeSeq.presentedMonoidEquiv {α β : Type u}
    {R : FreeMonoid α → FreeMonoid α → Prop} {L : FreeMonoid β → FreeMonoid β → Prop}
    (h : ElementaryTietzeSeq ⟨α, R⟩ ⟨β, L⟩) :
    Nonempty (PresentedMonoid R ≃* PresentedMonoid L) := by
  have hgen : ∀ {x y : Sigma (fun γ : Type u ↦ FreeMonoid γ → FreeMonoid γ → Prop)},
      ElementaryTietzeSeq x y → Nonempty (PresentedMonoid x.2 ≃* PresentedMonoid y.2) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨MulEquiv.refl _⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨e₁⟩
      rcases ElementaryTietzeStep.presentedMonoidEquiv (R := b.2) (L := c.2) hbc with ⟨e₂⟩
      exact ⟨e₁.trans e₂⟩
  exact hgen h

/-- Equivariance of single elementary Tietze steps along an alphabet bijection `eα : α ≃ α'`. -/
theorem ElementaryTietzeStep.mapEquiv {α α' β : Type u}
    {R : FreeMonoid α → FreeMonoid α → Prop} {L : FreeMonoid β → FreeMonoid β → Prop}
    (h : ElementaryTietzeStep ⟨α, R⟩ ⟨β, L⟩) (eα : α ≃ α') :
    ∃ (β' : Type u) (eβ : β ≃ β'), ElementaryTietzeStep ⟨α', mapRel eα R⟩ ⟨β', mapRel eβ L⟩ := by
  cases h with
  | addRel _ u v huv =>
    refine ⟨α', eα, .addRel_of_eq (FreeMonoid.map eα u) (FreeMonoid.map eα v) (huv.map eα) ?_⟩
    funext x y; apply propext; simp only [mapRel_or_apply, mapRel_singleton_apply]
  | delRel _ u v hR huv =>
    refine ⟨α', eα, .delRel_of_eq (FreeMonoid.map eα u) (FreeMonoid.map eα v)
      ⟨u, v, hR, rfl, rfl⟩ ?_ ?_⟩
    · have heq : (fun x y ↦ mapRel eα R x y ∧
          ¬ (x = FreeMonoid.map eα u ∧ y = FreeMonoid.map eα v)) =
          mapRel eα (fun x y ↦ R x y ∧ ¬ (x = u ∧ y = v)) := by
        funext x y; apply propext; exact (mapRel_diff_singleton_apply eα.injective R u v x y).symm
      rw [heq]; exact huv.map eα
    · funext x y; apply propext; exact mapRel_diff_singleton_apply eα.injective R u v x y
  | addGen _ a =>
    let eβ : α ⊕ Unit ≃ α' ⊕ Unit := Equiv.sumCongr eα (Equiv.refl Unit)
    refine ⟨α' ⊕ Unit, eβ, .addGen_of_eq (mapRel eα R) _ (FreeMonoid.map eα a) ?_⟩
    have he_inl : (eβ : α ⊕ Unit → α' ⊕ Unit) ∘ Sum.inl = Sum.inl ∘ eα := rfl
    have he_inr : FreeMonoid.map eβ (of (Sum.inr () : α ⊕ Unit)) = of (Sum.inr ()) := rfl
    have he_a : FreeMonoid.map eβ (FreeMonoid.map Sum.inl a) =
        FreeMonoid.map Sum.inl (FreeMonoid.map eα a) := by
      change ((FreeMonoid.map eβ).comp (FreeMonoid.map Sum.inl)) a =
        ((FreeMonoid.map Sum.inl).comp (FreeMonoid.map eα)) a
      rw [← FreeMonoid.map_comp, ← FreeMonoid.map_comp, he_inl]
    funext x y; apply propext
    simp only [mapRel_or_apply, mapRel_singleton_apply, mapRel_comp_apply, he_inl, he_inr, he_a]
  | delGen _ a u hRa =>
    let eβ : {x : α // x ≠ a} ≃ {x' : α' // x' ≠ eα a} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨eα x, eα.injective.ne hx⟩
        invFun := fun ⟨x', hx'⟩ ↦ ⟨eα.symm x', fun h ↦ hx' (by rw [← h, eα.apply_symm_apply])⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eα.symm_apply_apply x)
        right_inv := fun ⟨x', _⟩ ↦ Subtype.ext (eα.apply_symm_apply x') }
    let u' : FreeMonoid {x' : α' // x' ≠ eα a} := FreeMonoid.map eβ u
    have hval_u' : FreeMonoid.map Subtype.val u' =
        FreeMonoid.map eα (FreeMonoid.map Subtype.val u) := by
      change ((FreeMonoid.map Subtype.val).comp (FreeMonoid.map eβ)) u =
        ((FreeMonoid.map eα).comp (FreeMonoid.map Subtype.val)) u
      rw [← FreeMonoid.map_comp, ← FreeMonoid.map_comp]; rfl
    have hRa' : mapRel eα R (of (eα a)) (FreeMonoid.map Subtype.val u') := by
      rw [hval_u']; exact ⟨of a, FreeMonoid.map Subtype.val u, hRa, rfl, rfl⟩
    refine ⟨{x' : α' // x' ≠ eα a}, eβ, .delGen_of_eq (mapRel eα R) (eα a) _ u' hRa' ?_⟩
    have hcomp_elim : (FreeMonoid.map eβ).comp (elimGenHom a u) =
        (elimGenHom (eα a) u').comp (FreeMonoid.map eα) := by
      ext x; by_cases hx : x = a
      · subst hx; simp [u']
      · simp [hx, eβ, eα.injective.ne hx]
    rw [← mapHomRel_map, ← mapHomRel_comp, hcomp_elim, mapHomRel_comp, mapHomRel_map]
    congr 1; funext x y; apply propext
    rw [mapRel_diff_singleton_apply eα.injective R (of a) (FreeMonoid.map Subtype.val u),
      ← hval_u']
    rfl

/-- Equivariance of elementary Tietze sequences along an alphabet bijection `eα : α ≃ α'`. -/
theorem ElementaryTietzeSeq.mapEquiv {α α' β : Type u}
    {R : FreeMonoid α → FreeMonoid α → Prop} {L : FreeMonoid β → FreeMonoid β → Prop}
    (h : ElementaryTietzeSeq ⟨α, R⟩ ⟨β, L⟩) (eα : α ≃ α') :
    ∃ (β' : Type u) (eβ : β ≃ β'), ElementaryTietzeSeq ⟨α', mapRel eα R⟩ ⟨β', mapRel eβ L⟩ := by
  have hgen : ∀ {x y : Sigma (fun γ : Type u ↦ FreeMonoid γ → FreeMonoid γ → Prop)},
      ElementaryTietzeSeq x y → ∀ {α' : Type u} (eα : x.1 ≃ α'),
      ∃ (β' : Type u) (eβ : y.1 ≃ β'),
        ElementaryTietzeSeq ⟨α', mapRel eα x.2⟩ ⟨β', mapRel eβ y.2⟩ := by
    intro x y hxy
    induction hxy with
    | refl => intro α' eα; exact ⟨α', eα, .refl _⟩
    | @tail b c _ hbc ih =>
      intro α' eα
      rcases ih eα with ⟨γ', eγ, h1⟩
      rcases ElementaryTietzeStep.mapEquiv (R := b.2) (L := c.2) hbc eγ with ⟨β', eβ, h2⟩
      exact ⟨β', eβ, h1.tail h2⟩
  exact hgen h eα

end ElementaryTietze

section FinitenessAndSymmetry

private lemma finite_rel_of_sub {α : Type u} (R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop)
    (hsub : ∀ x y, R₁ x y → R₂ x y)
    (h₂ : Finite {p : FreeMonoid α × FreeMonoid α // R₂ p.1 p.2}) :
    Finite {p : FreeMonoid α × FreeMonoid α // R₁ p.1 p.2} :=
  have := h₂
  Finite.of_injective
    (fun (x : {p : FreeMonoid α × FreeMonoid α // R₁ p.1 p.2}) ↦ ⟨x.1, hsub x.1.1 x.1.2 x.2⟩)
    (fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : {p : FreeMonoid α × FreeMonoid α // R₂ p.1 p.2} → _) h))

private lemma finite_rel_or {α : Type u} (R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop)
    (h₁ : Finite {p : FreeMonoid α × FreeMonoid α // R₁ p.1 p.2})
    (h₂ : Finite {p : FreeMonoid α × FreeMonoid α // R₂ p.1 p.2}) :
    Finite {p : FreeMonoid α × FreeMonoid α // R₁ p.1 p.2 ∨ R₂ p.1 p.2} := by
  have := h₁; have := h₂
  refine Finite.of_surjective
    (Sum.elim (fun (x : {p : FreeMonoid α × FreeMonoid α // R₁ p.1 p.2}) ↦ ⟨x.1, Or.inl x.2⟩)
      (fun (x : {p : FreeMonoid α × FreeMonoid α // R₂ p.1 p.2}) ↦ ⟨x.1, Or.inr x.2⟩)) ?_
  rintro ⟨p, h | h⟩; exacts [⟨Sum.inl ⟨p, h⟩, rfl⟩, ⟨Sum.inr ⟨p, h⟩, rfl⟩]

private lemma finite_rel_singleton {α : Type u} (u v : FreeMonoid α) :
    Finite {p : FreeMonoid α × FreeMonoid α // p.1 = u ∧ p.2 = v} := by
  refine Finite.of_surjective
    (fun (_ : Unit) ↦ (⟨(u, v), ⟨rfl, rfl⟩⟩ :
      {p : FreeMonoid α × FreeMonoid α // p.1 = u ∧ p.2 = v})) ?_
  rintro ⟨⟨_, _⟩, ⟨rfl, rfl⟩⟩; exact ⟨(), rfl⟩

private lemma finite_rel_mapHomRel {α : Type u} {β : Type v}
    (φ : FreeMonoid α →* FreeMonoid β) (R : FreeMonoid α → FreeMonoid α → Prop)
    (hR : Finite {p : FreeMonoid α × FreeMonoid α // R p.1 p.2}) :
    Finite {p : FreeMonoid β × FreeMonoid β // mapHomRel φ R p.1 p.2} := by
  have := hR
  refine Finite.of_surjective
    (fun (x : {p : FreeMonoid α × FreeMonoid α // R p.1 p.2}) ↦
      (⟨⟨φ x.1.1, φ x.1.2⟩, ⟨x.1.1, x.1.2, x.2, rfl, rfl⟩⟩ :
        {p : FreeMonoid β × FreeMonoid β // mapHomRel φ R p.1 p.2})) ?_
  rintro ⟨p, l, r, h, hl, hr⟩; exact ⟨⟨(l, r), h⟩, Subtype.ext (Prod.ext hl hr)⟩

private lemma finite_rel_range {α : Type u} {γ : Type*} [Finite γ]
    (f : γ → FreeMonoid α × FreeMonoid α) :
    Finite {p : FreeMonoid α × FreeMonoid α // ∃ c : γ, p.1 = (f c).1 ∧ p.2 = (f c).2} := by
  refine Finite.of_surjective
    (fun c : γ ↦ (⟨f c, ⟨c, rfl, rfl⟩⟩ :
      {p : FreeMonoid α × FreeMonoid α // ∃ c : γ, p.1 = (f c).1 ∧ p.2 = (f c).2})) ?_
  rintro ⟨⟨_, _⟩, ⟨c, h1, h2⟩⟩; exact ⟨c, Subtype.ext (Prod.ext h1.symm h2.symm)⟩

/-- Every single elementary Tietze step preserves finiteness of the rule set. -/
theorem ElementaryTietzeStep.finite_rel {α β : Type u}
    {R : FreeMonoid α → FreeMonoid α → Prop} {L : FreeMonoid β → FreeMonoid β → Prop}
    (h : ElementaryTietzeStep ⟨α, R⟩ ⟨β, L⟩)
    [hR : Finite {p : FreeMonoid α × FreeMonoid α // R p.1 p.2}] :
    Finite {p : FreeMonoid β × FreeMonoid β // L p.1 p.2} := by
  cases h with
  | addRel _ u v _ =>
    exact finite_rel_or R (fun x y ↦ x = u ∧ y = v) hR (finite_rel_singleton u v)
  | delRel _ u v _ _ =>
    exact finite_rel_of_sub (fun x y ↦ R x y ∧ ¬ (x = u ∧ y = v)) R (fun _ _ hxy ↦ hxy.1) hR
  | addGen _ a =>
    exact finite_rel_or (mapRel Sum.inl R) (fun x y ↦ x = of (Sum.inr ()) ∧ y = map Sum.inl a)
      (finite_rel_mapHomRel (FreeMonoid.map (Sum.inl : α → α ⊕ Unit)) R hR)
      (finite_rel_singleton (of (Sum.inr () : α ⊕ Unit)) (FreeMonoid.map Sum.inl a))
  | delGen _ a u _ =>
    exact finite_rel_mapHomRel (elimGenHom a u)
      (fun x y ↦ R x y ∧ ¬ (x = of a ∧ y = FreeMonoid.map Subtype.val u))
      (finite_rel_of_sub (fun x y ↦ R x y ∧ ¬ (x = of a ∧ y = FreeMonoid.map Subtype.val u)) R
        (fun _ _ hxy ↦ hxy.1) hR)

/-- Every elementary Tietze sequence preserves finiteness of the rule set. -/
theorem ElementaryTietzeSeq.finite_rel {α β : Type u}
    {R : FreeMonoid α → FreeMonoid α → Prop} {L : FreeMonoid β → FreeMonoid β → Prop}
    (h : ElementaryTietzeSeq ⟨α, R⟩ ⟨β, L⟩)
    [Finite {p : FreeMonoid α × FreeMonoid α // R p.1 p.2}] :
    Finite {p : FreeMonoid β × FreeMonoid β // L p.1 p.2} := by
  have hgen : ∀ {x y : Sigma (fun γ : Type u ↦ FreeMonoid γ → FreeMonoid γ → Prop)},
      ElementaryTietzeSeq x y →
      Finite {p : FreeMonoid x.1 × FreeMonoid x.1 // x.2 p.1 p.2} →
      Finite {p : FreeMonoid y.1 × FreeMonoid y.1 // y.2 p.1 p.2} := by
    intro x y hxy hx
    induction hxy generalizing hx with
    | refl => exact hx
    | @tail b c _ hbc ih =>
      have hb : Finite {p : FreeMonoid b.1 × FreeMonoid b.1 // b.2 p.1 p.2} := ih hx
      exact ElementaryTietzeStep.finite_rel (R := b.2) (L := c.2) hbc
  exact hgen h inferInstance

private lemma elementaryTietzeSeq_addList {α : Type u}
    (R₀ : FreeMonoid α → FreeMonoid α → Prop)
    (l : List (FreeMonoid α × FreeMonoid α))
    (hl : ∀ p ∈ l, ThueEquiv R₀ p.1 p.2) :
    ElementaryTietzeSeq ⟨α, R₀⟩ ⟨α, fun x y ↦ R₀ x y ∨ (x, y) ∈ l⟩ := by
  induction l with
  | nil =>
    have heq : (fun x y ↦ R₀ x y ∨ (x, y) ∈ ([] : List (FreeMonoid α × FreeMonoid α))) = R₀ := by
      funext x y; simp
    rw [heq]; exact .refl _
  | cons p tl ih =>
    rcases p with ⟨u, v⟩
    have huv : ThueEquiv R₀ u v := hl (u, v) (by simp)
    have htl : ∀ q ∈ tl, ThueEquiv R₀ q.1 q.2 := fun q hq ↦ hl q (by simp [hq])
    refine (ih htl).tail (.addRel_of_eq u v (ThueEquiv.mono (fun _ _ h ↦ Or.inl h) huv) ?_)
    funext x y; apply propext; simp only [List.mem_cons, Prod.mk.injEq]; constructor
    · intro h; rcases h with h | ⟨rfl, rfl⟩ | h
      exacts [Or.inl (Or.inl h), Or.inr ⟨rfl, rfl⟩, Or.inl (Or.inr h)]
    · intro h; rcases h with (h | h) | ⟨rfl, rfl⟩
      exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl ⟨rfl, rfl⟩)]

private lemma elementaryTietzeSeq_delList {α : Type u}
    (R₀ : FreeMonoid α → FreeMonoid α → Prop)
    (l : List (FreeMonoid α × FreeMonoid α))
    (hl : ∀ p ∈ l, ThueEquiv R₀ p.1 p.2) :
    ElementaryTietzeSeq ⟨α, fun x y ↦ R₀ x y ∨ (x, y) ∈ l⟩ ⟨α, R₀⟩ := by
  induction l with
  | nil =>
    have heq : (fun x y ↦ R₀ x y ∨ (x, y) ∈ ([] : List (FreeMonoid α × FreeMonoid α))) = R₀ := by
      funext x y; simp
    rw [heq]; exact .refl _
  | cons p tl ih =>
    rcases p with ⟨u, v⟩
    have huv : ThueEquiv R₀ u v := hl (u, v) (by simp)
    have htl : ∀ q ∈ tl, ThueEquiv R₀ q.1 q.2 := fun q hq ↦ hl q (by simp [hq])
    let R_head : FreeMonoid α → FreeMonoid α → Prop := fun x y ↦ R₀ x y ∨ (x, y) ∈ (u, v) :: tl
    let R_tail : FreeMonoid α → FreeMonoid α → Prop := fun x y ↦ R₀ x y ∨ (x, y) ∈ tl
    have hstep : ElementaryTietzeSeq ⟨α, R_head⟩ ⟨α, R_tail⟩ := by
      classical
      by_cases hmem : R_tail u v
      · have heq : R_head = R_tail := by
          funext x y; apply propext
          simp only [R_head, R_tail, List.mem_cons, Prod.mk.injEq]; constructor
          · rintro (h | ⟨rfl, rfl⟩ | h); exacts [Or.inl h, hmem, Or.inr h]
          · rintro (h | h); exacts [Or.inl h, Or.inr (Or.inr h)]
        rw [heq]; exact .refl _
      · have heq_sub : R_tail = fun x y ↦ R_head x y ∧ ¬ (x = u ∧ y = v) := by
          funext x y; apply propext
          simp only [R_head, R_tail, List.mem_cons, Prod.mk.injEq]; constructor
          · intro h; refine ⟨h.elim Or.inl (fun h₁ ↦ Or.inr (Or.inr h₁)), ?_⟩
            rintro ⟨rfl, rfl⟩; exact hmem h
          · rintro ⟨h | ⟨rfl, rfl⟩ | h, hne⟩
            exacts [Or.inl h, absurd ⟨rfl, rfl⟩ hne, Or.inr h]
        refine .single (.delRel_of_eq (R := R_head) u v (by simp [R_head]) ?_ heq_sub)
        rw [← heq_sub]; exact ThueEquiv.mono (fun _ _ h ↦ Or.inl h) huv
    exact hstep.trans (ih htl)

private lemma exists_list_mem_iff_rel {α : Type u}
    (R : FreeMonoid α → FreeMonoid α → Prop)
    [Finite {p : FreeMonoid α × FreeMonoid α // R p.1 p.2}] :
    ∃ l : List (FreeMonoid α × FreeMonoid α), ∀ x y, (x, y) ∈ l ↔ R x y := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {p : FreeMonoid α × FreeMonoid α // R p.1 p.2}
  refine ⟨(List.finRange n).map (fun i ↦ (e.symm i).1), fun x y ↦ ?_⟩
  simp only [List.mem_map, List.mem_finRange, true_and]; constructor
  · rintro ⟨i, hi⟩; have h := (e.symm i).2; rw [hi] at h; exact h
  · intro hxy; exact ⟨e ⟨(x, y), hxy⟩, by simp⟩

/-- Adjoin a finite family of rules `R₁` that are already Thue-equivalent under `R₀`. -/
theorem elementaryTietzeSeq_addRules {α : Type u}
    (R₀ R₁ : FreeMonoid α → FreeMonoid α → Prop)
    [Finite {p : FreeMonoid α × FreeMonoid α // R₁ p.1 p.2}]
    (hsub : ∀ l r, R₁ l r → ThueEquiv R₀ l r) :
    ElementaryTietzeSeq ⟨α, R₀⟩ ⟨α, fun x y ↦ R₀ x y ∨ R₁ x y⟩ := by
  obtain ⟨l, hl⟩ := exists_list_mem_iff_rel R₁
  have heq : (fun x y ↦ R₀ x y ∨ R₁ x y) = (fun x y ↦ R₀ x y ∨ (x, y) ∈ l) := by
    funext x y; apply propext; simp [hl]
  rw [heq]; exact elementaryTietzeSeq_addList R₀ l (fun p hp ↦ hsub p.1 p.2 ((hl p.1 p.2).mp hp))

/-- Remove a finite family of rules `R₁` that are Thue-equivalent under the base relation `R₀`. -/
theorem elementaryTietzeSeq_delRules {α : Type u}
    (R₀ R₁ : FreeMonoid α → FreeMonoid α → Prop)
    [Finite {p : FreeMonoid α × FreeMonoid α // R₁ p.1 p.2}]
    (hsub : ∀ l r, R₁ l r → ThueEquiv R₀ l r) :
    ElementaryTietzeSeq ⟨α, fun x y ↦ R₀ x y ∨ R₁ x y⟩ ⟨α, R₀⟩ := by
  obtain ⟨l, hl⟩ := exists_list_mem_iff_rel R₁
  have heq : (fun x y ↦ R₀ x y ∨ R₁ x y) = (fun x y ↦ R₀ x y ∨ (x, y) ∈ l) := by
    funext x y; apply propext; simp [hl]
  rw [heq]; exact elementaryTietzeSeq_delList R₀ l (fun p hp ↦ hsub p.1 p.2 ((hl p.1 p.2).mp hp))

private lemma map_sumInl_ne_of_sumInr {α : Type u} (w : FreeMonoid α) :
    FreeMonoid.map (Sum.inl : α → α ⊕ Unit) w ≠ of (Sum.inr ()) := by
  intro h
  have hmem : (Sum.inr () : α ⊕ Unit) ∈ (of (Sum.inr () : α ⊕ Unit)).toList := by simp
  rw [← h] at hmem; simp at hmem

/-- **Invertibility of single elementary Tietze steps up to alphabet bijection**:
if `ElementaryTietzeStep ⟨α, R⟩ ⟨β, L⟩` and `R` is finite, then there exist `α'` and `e : α ≃ α'`
such that `ElementaryTietzeSeq ⟨β, L⟩ ⟨α', mapRel e R⟩`. -/
theorem ElementaryTietzeStep.symm {α β : Type u}
    {R : FreeMonoid α → FreeMonoid α → Prop} {L : FreeMonoid β → FreeMonoid β → Prop}
    (h : ElementaryTietzeStep ⟨α, R⟩ ⟨β, L⟩)
    [hRfin : Finite {p : FreeMonoid α × FreeMonoid α // R p.1 p.2}] :
    ∃ (α' : Type u) (e : α ≃ α'), ElementaryTietzeSeq ⟨β, L⟩ ⟨α', mapRel e R⟩ := by
  cases h with
  | addRel _ u v huv =>
    refine ⟨α, Equiv.refl α, ?_⟩
    rw [Equiv.coe_refl, mapRel_id]
    classical
    by_cases hR : R u v
    · have heq : (fun x y ↦ R x y ∨ (x = u ∧ y = v)) = R := by
        funext x y; apply propext
        exact ⟨fun h ↦ h.elim id (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hR), Or.inl⟩
      rw [heq]; exact .refl _
    · have heq_sub : R = fun x y ↦ (R x y ∨ (x = u ∧ y = v)) ∧ ¬ (x = u ∧ y = v) := by
        funext x y; apply propext
        refine ⟨fun h ↦ ⟨Or.inl h, ?_⟩, fun ⟨h, hne⟩ ↦ ?_⟩
        · rintro ⟨rfl, rfl⟩; exact hR h
        · rcases h with h | hp; exacts [h, absurd hp hne]
      refine .single (.delRel_of_eq
        (R := fun x y ↦ R x y ∨ (x = u ∧ y = v)) u v (Or.inr ⟨rfl, rfl⟩) ?_ heq_sub)
      rw [← heq_sub]; exact huv
  | delRel _ u v hR huv =>
    refine ⟨α, Equiv.refl α, ?_⟩
    rw [Equiv.coe_refl, mapRel_id]
    refine .single (.addRel_of_eq u v huv ?_)
    funext x y; apply propext
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h₁ ↦ h₁.1) (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hR)⟩
    by_cases hp : x = u ∧ y = v
    · exact Or.inr hp
    · exact Or.inl ⟨h, hp⟩
  | addGen _ a =>
    let e₀ : α ≃ {x : α ⊕ Unit // x ≠ Sum.inr ()} :=
      { toFun := fun y ↦ ⟨Sum.inl y, Sum.inl_ne_inr⟩
        invFun := fun ⟨x, hx⟩ ↦ match x with
          | Sum.inl y => y
          | Sum.inr () => absurd rfl hx
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          cases x with
          | inl y => rfl
          | inr u => cases u; exact absurd rfl hx }
    let u : FreeMonoid {x : α ⊕ Unit // x ≠ Sum.inr ()} := FreeMonoid.map e₀ a
    have hval_u : FreeMonoid.map Subtype.val u = FreeMonoid.map Sum.inl a := by
      change (FreeMonoid.map Subtype.val).comp (FreeMonoid.map e₀) a = FreeMonoid.map Sum.inl a
      rw [← FreeMonoid.map_comp]; rfl
    let L₁ : FreeMonoid (α ⊕ Unit) → FreeMonoid (α ⊕ Unit) → Prop :=
      fun x y ↦ mapRel Sum.inl R x y ∨ (x = of (Sum.inr ()) ∧ y = map Sum.inl a)
    have hL₁u : L₁ (of (Sum.inr ())) (FreeMonoid.map Subtype.val u) := by
      rw [hval_u]; exact Or.inr ⟨rfl, rfl⟩
    have hcomp_e₀ : ∀ z : FreeMonoid α,
        elimGenHom (Sum.inr ()) u (FreeMonoid.map Sum.inl z) = FreeMonoid.map e₀ z := by
      intro z
      change ((elimGenHom (Sum.inr ()) u).comp (FreeMonoid.map Sum.inl)) z = FreeMonoid.map e₀ z
      congr 1; ext w; simp [e₀]
    have he₀_id : ∀ z : FreeMonoid {x : α ⊕ Unit // x ≠ Sum.inr ()},
        FreeMonoid.map e₀ (FreeMonoid.map e₀.symm z) = z := by
      intro z
      change ((FreeMonoid.map e₀).comp (FreeMonoid.map e₀.symm)) z = z
      rw [← FreeMonoid.map_comp, Equiv.self_comp_symm, FreeMonoid.map_id, MonoidHom.id_apply]
    refine ⟨{x : α ⊕ Unit // x ≠ Sum.inr ()}, e₀,
      .single (.delGen_of_eq L₁ (Sum.inr ()) _ u hL₁u ?_)⟩
    funext x y; apply propext; rw [mapRel_equiv_iff e₀]
    simp only [mapHomRel_iff, hval_u, L₁]; constructor
    · intro hxy
      exact ⟨FreeMonoid.map Sum.inl (FreeMonoid.map e₀.symm x),
        FreeMonoid.map Sum.inl (FreeMonoid.map e₀.symm y),
        ⟨Or.inl ⟨_, _, hxy, rfl, rfl⟩, fun ⟨hx, _⟩ ↦ map_sumInl_ne_of_sumInr _ hx⟩,
        by rw [hcomp_e₀, he₀_id], by rw [hcomp_e₀, he₀_id]⟩
    · rintro ⟨l, r, ⟨hlr, hne⟩, hl, hr⟩
      rcases hlr with hlr | ⟨hl', hr'⟩
      · rw [mapRel_iff] at hlr; rcases hlr with ⟨l₀, r₀, hlr₀, rfl, rfl⟩
        have hl' : l₀ = FreeMonoid.map e₀.symm x :=
          freeMonoidMap_injective e₀.injective (by rw [← hl, hcomp_e₀, he₀_id])
        have hr' : r₀ = FreeMonoid.map e₀.symm y :=
          freeMonoidMap_injective e₀.injective (by rw [← hr, hcomp_e₀, he₀_id])
        rwa [← hl', ← hr']
      · exact absurd ⟨hl', hr'⟩ hne
  | delGen _ a u hRa =>
    let R' : FreeMonoid α → FreeMonoid α → Prop :=
      fun x y ↦ R x y ∧ ¬ (x = of a ∧ y = FreeMonoid.map Subtype.val u)
    let L₁ : FreeMonoid {x : α // x ≠ a} → FreeMonoid {x : α // x ≠ a} → Prop :=
      mapHomRel (elimGenHom a u) R'
    let e₁ : {x : α // x ≠ a} ⊕ Unit ≃ α :=
      { toFun := Sum.elim Subtype.val (fun _ ↦ a)
        invFun := fun x ↦ by classical exact if h : x = a then Sum.inr () else Sum.inl ⟨x, h⟩
        left_inv := fun x ↦ by classical rcases x with ⟨x, hx⟩ | ⟨⟩ <;> simp_all
        right_inv := fun x ↦ by classical by_cases hx : x = a <;> simp [hx] }
    let ψ : FreeMonoid α →* FreeMonoid α := (FreeMonoid.map Subtype.val).comp (elimGenHom a u)
    let L₂ : FreeMonoid ({x : α // x ≠ a} ⊕ Unit) → FreeMonoid ({x : α // x ≠ a} ⊕ Unit) → Prop :=
      fun x y ↦ mapRel Sum.inl L₁ x y ∨ (x = of (Sum.inr ()) ∧ y = map Sum.inl u)
    have hstep1 : ElementaryTietzeStep ⟨{x : α // x ≠ a}, L₁⟩ ⟨{x : α // x ≠ a} ⊕ Unit, L₂⟩ :=
      .addGen L₁ u
    have he₁_inl : (e₁ : {x : α // x ≠ a} ⊕ Unit → α) ∘ Sum.inl = Subtype.val := rfl
    have he₁_inr : FreeMonoid.map e₁ (of (Sum.inr () : {x : α // x ≠ a} ⊕ Unit)) = of a := rfl
    have he₁_u : FreeMonoid.map e₁ (FreeMonoid.map Sum.inl u) = FreeMonoid.map Subtype.val u := by
      change (FreeMonoid.map e₁).comp (FreeMonoid.map Sum.inl) u = FreeMonoid.map Subtype.val u
      rw [← FreeMonoid.map_comp, he₁_inl]
    have hL₂_eq : L₂ = mapRel e₁.symm
        (fun x y ↦ mapHomRel ψ R' x y ∨ (x = of a ∧ y = FreeMonoid.map Subtype.val u)) := by
      funext x y; apply propext; rw [mapRel_symm_iff e₁]
      have hmap_L₁ : mapRel Sum.inl L₁ x y ↔
          mapHomRel ψ R' (FreeMonoid.map e₁ x) (FreeMonoid.map e₁ y) := by
        dsimp only [L₁, ψ]; rw [← mapHomRel_map, ← mapHomRel_comp]
        have hψe : ∀ w : FreeMonoid α,
            ((FreeMonoid.map Subtype.val).comp (elimGenHom a u)) w =
              FreeMonoid.map e₁ (((FreeMonoid.map Sum.inl).comp (elimGenHom a u)) w) := by
          intro w
          change FreeMonoid.map Subtype.val (elimGenHom a u w) =
            ((FreeMonoid.map e₁).comp (FreeMonoid.map Sum.inl)) (elimGenHom a u w)
          rw [← FreeMonoid.map_comp, he₁_inl]
        simp only [mapHomRel_iff, hψe, (freeMonoidMap_injective e₁.injective).eq_iff]
      have hinj : ∀ x₁ x₂ : FreeMonoid ({x : α // x ≠ a} ⊕ Unit),
          FreeMonoid.map e₁ x₁ = FreeMonoid.map e₁ x₂ ↔ x₁ = x₂ :=
        fun _ _ ↦ (freeMonoidMap_injective e₁.injective).eq_iff
      simp only [L₂, hmap_L₁, ← he₁_inr, ← he₁_u, hinj]
    let R'_pull := mapRel e₁.symm R'
    let ψR'_pull := mapRel e₁.symm (mapHomRel ψ R')
    have hfin_R' : Finite {p : FreeMonoid α × FreeMonoid α // R' p.1 p.2} :=
      finite_rel_of_sub R' R (fun _ _ hxy ↦ hxy.1) hRfin
    have hfin_R'_pull : Finite {p : FreeMonoid ({x : α // x ≠ a} ⊕ Unit) ×
        FreeMonoid ({x : α // x ≠ a} ⊕ Unit) // R'_pull p.1 p.2} :=
      finite_rel_mapHomRel (FreeMonoid.map e₁.symm) R' hfin_R'
    have hfin_ψR' : Finite {p : FreeMonoid α × FreeMonoid α // mapHomRel ψ R' p.1 p.2} :=
      finite_rel_mapHomRel ψ R' hfin_R'
    have hfin_ψR'_pull : Finite {p : FreeMonoid ({x : α // x ≠ a} ⊕ Unit) ×
        FreeMonoid ({x : α // x ≠ a} ⊕ Unit) // ψR'_pull p.1 p.2} :=
      finite_rel_mapHomRel (FreeMonoid.map e₁.symm) (mapHomRel ψ R') hfin_ψR'
    have hthue_L₂ : ∀ w : FreeMonoid α,
        ThueEquiv L₂ (FreeMonoid.map e₁.symm w) (FreeMonoid.map e₁.symm (ψ w)) := by
      intro w
      have hth := thueEquiv_map_subtypeVal_elimGenHom
        (R := fun x y ↦ mapHomRel ψ R' x y ∨ (x = of a ∧ y = FreeMonoid.map Subtype.val u))
        (Or.inr ⟨rfl, rfl⟩) w
      have hmap := hth.map e₁.symm; rwa [← hL₂_eq] at hmap
    have hstep2 : ElementaryTietzeSeq ⟨{x : α // x ≠ a} ⊕ Unit, L₂⟩
        ⟨{x : α // x ≠ a} ⊕ Unit, fun x y ↦ L₂ x y ∨ R'_pull x y⟩ := by
      refine elementaryTietzeSeq_addRules L₂ R'_pull ?_
      rintro l r ⟨l₀, r₀, hlr, rfl, rfl⟩
      have hid : ∀ z : FreeMonoid α, FreeMonoid.map e₁ (FreeMonoid.map e₁.symm z) = z := by
        intro z; change ((FreeMonoid.map e₁).comp (FreeMonoid.map e₁.symm)) z = z
        rw [← FreeMonoid.map_comp, Equiv.self_comp_symm, FreeMonoid.map_id, MonoidHom.id_apply]
      have hψ_rule : L₂ (FreeMonoid.map e₁.symm (ψ l₀)) (FreeMonoid.map e₁.symm (ψ r₀)) := by
        rw [hL₂_eq, mapRel_symm_iff e₁, hid, hid]; exact Or.inl ⟨l₀, r₀, hlr, rfl, rfl⟩
      exact (hthue_L₂ l₀).trans ((ThueEquiv.of_rule hψ_rule).trans (hthue_L₂ r₀).symm)
    have hM_eq : (fun x y ↦ L₂ x y ∨ R'_pull x y) =
        (fun x y ↦ mapRel e₁.symm R x y ∨ ψR'_pull x y) := by
      funext x y; apply propext; rw [hL₂_eq]
      simp only [R'_pull, ψR'_pull, mapRel_symm_iff e₁, R']; constructor
      · rintro ((h | ⟨hxa, hyu⟩) | ⟨h, _⟩); exacts [Or.inr h, Or.inl (hxa ▸ hyu ▸ hRa), Or.inl h]
      · rintro (h | h)
        · by_cases hp : FreeMonoid.map e₁ x = of a ∧
              FreeMonoid.map e₁ y = FreeMonoid.map Subtype.val u
          · exact Or.inl (Or.inr hp)
          · exact Or.inr ⟨h, hp⟩
        · exact Or.inl (Or.inl h)
    have hstep3 : ElementaryTietzeSeq
        ⟨{x : α // x ≠ a} ⊕ Unit, fun x y ↦ mapRel e₁.symm R x y ∨ ψR'_pull x y⟩
        ⟨{x : α // x ≠ a} ⊕ Unit, mapRel e₁.symm R⟩ := by
      refine elementaryTietzeSeq_delRules (mapRel e₁.symm R) ψR'_pull ?_
      rintro s t ⟨s₀, t₀, ⟨l₀, r₀, hlr, rfl, rfl⟩, rfl, rfl⟩
      exact ((thueEquiv_map_subtypeVal_elimGenHom hRa l₀).symm.trans
        ((ThueEquiv.of_rule hlr.1).trans (thueEquiv_map_subtypeVal_elimGenHom hRa r₀))).map e₁.symm
    rw [hM_eq] at hstep2
    exact ⟨{x : α // x ≠ a} ⊕ Unit, e₁.symm,
      (ElementaryTietzeSeq.single hstep1).trans (hstep2.trans hstep3)⟩

/-- **Invertibility of elementary Tietze sequences up to alphabet bijection**:
if `ElementaryTietzeSeq ⟨α, R⟩ ⟨β, L⟩` and `R` is finite, then there exist `α'` and `e : α ≃ α'`
such that `ElementaryTietzeSeq ⟨β, L⟩ ⟨α', mapRel e R⟩`. -/
theorem ElementaryTietzeSeq.symm {α β : Type u}
    {R : FreeMonoid α → FreeMonoid α → Prop} {L : FreeMonoid β → FreeMonoid β → Prop}
    (h : ElementaryTietzeSeq ⟨α, R⟩ ⟨β, L⟩)
    [Finite {p : FreeMonoid α × FreeMonoid α // R p.1 p.2}] :
    ∃ (α' : Type u) (e : α ≃ α'), ElementaryTietzeSeq ⟨β, L⟩ ⟨α', mapRel e R⟩ := by
  have hgen : ∀ {x y : Sigma (fun γ : Type u ↦ FreeMonoid γ → FreeMonoid γ → Prop)},
      ElementaryTietzeSeq x y →
      Finite {p : FreeMonoid x.1 × FreeMonoid x.1 // x.2 p.1 p.2} →
      ∃ (α' : Type u) (e : x.1 ≃ α'), ElementaryTietzeSeq y ⟨α', mapRel e x.2⟩ := by
    intro x y hxy hx
    induction hxy generalizing hx with
    | refl => refine ⟨x.1, Equiv.refl x.1, ?_⟩; rw [Equiv.coe_refl, mapRel_id]; exact .refl _
    | @tail b c hab hbc ih =>
      have hb : Finite {p : FreeMonoid b.1 × FreeMonoid b.1 // b.2 p.1 p.2} :=
        ElementaryTietzeSeq.finite_rel (R := x.2) (L := b.2) hab
      rcases ElementaryTietzeStep.symm (R := b.2) (L := c.2) hbc with ⟨γ', eγ, hcb⟩
      rcases ih hx with ⟨α', eα, hba⟩
      rcases ElementaryTietzeSeq.mapEquiv hba eγ with ⟨α'', eα', hba'⟩
      refine ⟨α'', eα.trans eα', hcb.trans ?_⟩
      rwa [← mapRel_comp] at hba'
  exact hgen h inferInstance

end FinitenessAndSymmetry

section TietzeTheorem

private def addUnitIter : Type u → ℕ → Type u
  | α, 0 => α
  | α, n + 1 => addUnitIter α n ⊕ Unit

private def addFinEquiv {α : Type u} (n : ℕ) : (α ⊕ Fin n) ⊕ Unit ≃ α ⊕ Fin (n + 1) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl a
    | Sum.inl (Sum.inr i) => Sum.inr i.castSucc
    | Sum.inr () => Sum.inr (Fin.last n)
  invFun
    | Sum.inl a => Sum.inl (Sum.inl a)
    | Sum.inr j => Fin.lastCases (Sum.inr ()) (fun i ↦ Sum.inl (Sum.inr i)) j
  left_inv x := by rcases x with (a | i) | ⟨⟩ <;> simp
  right_inv y := by
    rcases y with a | j
    · rfl
    · induction j using Fin.lastCases <;> simp

private def addUnitIterEquiv (α : Type u) : (n : ℕ) → addUnitIter α n ≃ α ⊕ Fin n
  | 0 =>
    { toFun := Sum.inl
      invFun := Sum.elim id Fin.elim0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with a | i
        · rfl
        · exact Fin.elim0 i }
  | n + 1 =>
    (Equiv.sumCongr (addUnitIterEquiv α n) (Equiv.refl Unit)).trans (addFinEquiv (α := α) n)

private lemma mapRel_addFinEquiv_symm {α : Type u}
    (R : FreeMonoid α → FreeMonoid α → Prop) (n : ℕ) (w : Fin (n + 1) → FreeMonoid α) :
    mapRel (addFinEquiv (α := α) n).symm
      (fun x y ↦ mapRel Sum.inl R x y ∨
        (∃ i : Fin (n + 1), x = of (Sum.inr i) ∧ y = map Sum.inl (w i))) =
    fun x y ↦ mapRel Sum.inl
      (fun u v ↦ mapRel Sum.inl R u v ∨
        (∃ i : Fin n, u = of (Sum.inr i) ∧ v = map Sum.inl (w i.castSucc))) x y ∨
      (x = of (Sum.inr ()) ∧ y = map Sum.inl (map Sum.inl (w (Fin.last n)))) := by
  have he_inl :
      ((addFinEquiv (α := α) n : (α ⊕ Fin n) ⊕ Unit → α ⊕ Fin (n + 1)) ∘ Sum.inl) ∘
        Sum.inl = Sum.inl := rfl
  have he_inr_i : ∀ i : Fin n,
      FreeMonoid.map (addFinEquiv (α := α) n) (FreeMonoid.map Sum.inl (of (Sum.inr i))) =
        of (Sum.inr i.castSucc) := fun _ ↦ rfl
  have he_last : FreeMonoid.map (addFinEquiv (α := α) n)
      (of (Sum.inr () : (α ⊕ Fin n) ⊕ Unit)) = of (Sum.inr (Fin.last n)) := rfl
  have hmap_w : ∀ z : FreeMonoid α,
      FreeMonoid.map (addFinEquiv (α := α) n)
        (FreeMonoid.map Sum.inl (FreeMonoid.map Sum.inl z)) = FreeMonoid.map Sum.inl z := by
    intro z
    change (((FreeMonoid.map (addFinEquiv (α := α) n)).comp
      (FreeMonoid.map Sum.inl)).comp (FreeMonoid.map Sum.inl)) z = FreeMonoid.map Sum.inl z
    rw [← FreeMonoid.map_comp, ← FreeMonoid.map_comp, he_inl]
  funext x y; apply propext
  have hmap_R : mapRel Sum.inl R (FreeMonoid.map (addFinEquiv (α := α) n) x)
      (FreeMonoid.map (addFinEquiv (α := α) n) y) ↔ mapRel (Sum.inl ∘ Sum.inl) R x y := by
    rw [← mapRel_symm_iff (addFinEquiv (α := α) n) (mapRel Sum.inl R), ← mapRel_comp]; rfl
  have hinj : ∀ x₁ x₂ : FreeMonoid ((α ⊕ Fin n) ⊕ Unit),
      FreeMonoid.map (addFinEquiv (α := α) n) x₁ =
        FreeMonoid.map (addFinEquiv (α := α) n) x₂ ↔ x₁ = x₂ :=
    fun _ _ ↦ (freeMonoidMap_injective (addFinEquiv (α := α) n).injective).eq_iff
  rw [mapRel_symm_iff (addFinEquiv (α := α) n)]
  simp only [hmap_R, ← hmap_w, hinj, mapRel_or_apply, mapRel_exists_apply, mapRel_comp_apply]
  have inj := freeMonoidMap_injective (addFinEquiv (α := α) n).injective
  constructor
  · rintro (h | ⟨j, hj1, hj2⟩)
    · exact Or.inl (Or.inl h)
    · induction j using Fin.lastCases with
      | last => exact Or.inr ⟨inj (hj1.trans he_last.symm), hj2⟩
      | cast i => exact Or.inl (Or.inr ⟨i, inj (hj1.trans (he_inr_i i).symm), hj2⟩)
  · rintro ((h | ⟨i, rfl, rfl⟩) | ⟨rfl, rfl⟩)
    exacts [Or.inl h, Or.inr ⟨i.castSucc, he_inr_i i, rfl⟩, Or.inr ⟨Fin.last n, he_last, rfl⟩]

private lemma elementaryTietzeSeq_addGen_iter {α : Type u}
    (R : FreeMonoid α → FreeMonoid α → Prop) (n : ℕ) (w : Fin n → FreeMonoid α) :
    ElementaryTietzeSeq ⟨α, R⟩
      ⟨addUnitIter α n, mapRel (addUnitIterEquiv α n).symm
        (fun x y ↦ mapRel Sum.inl R x y ∨
          (∃ i : Fin n, x = of (Sum.inr i) ∧ y = map Sum.inl (w i)))⟩ := by
  induction n with
  | zero =>
    have heq : mapRel (addUnitIterEquiv α 0).symm
        (fun x y ↦ mapRel Sum.inl R x y ∨
          (∃ i : Fin 0, x = of (Sum.inr i) ∧ y = map Sum.inl (w i))) = R := by
      funext x y; apply propext; rw [mapRel_symm_iff (addUnitIterEquiv α 0)]
      have hfin0 : ∀ u v : FreeMonoid (α ⊕ Fin 0),
          (∃ i : Fin 0, u = of (Sum.inr i) ∧ v = map Sum.inl (w i)) ↔ False :=
        fun _ _ ↦ ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i, False.elim⟩
      simp only [hfin0, or_false]
      have hinl : (addUnitIterEquiv α 0 : α → α ⊕ Fin 0) = Sum.inl := rfl
      rw [hinl]; constructor
      · rintro ⟨l, r, hlr, hl, hr⟩
        rw [← freeMonoidMap_injective Sum.inl_injective hl,
          ← freeMonoidMap_injective Sum.inl_injective hr]
        exact hlr
      · intro hxy; exact ⟨x, y, hxy, rfl, rfl⟩
    rw [heq]; exact .refl _
  | succ n ih =>
    let w' : Fin n → FreeMonoid α := fun i ↦ w i.castSucc
    have h1 := ih w'
    let R_fin_n : FreeMonoid (α ⊕ Fin n) → FreeMonoid (α ⊕ Fin n) → Prop :=
      fun x y ↦ mapRel Sum.inl R x y ∨ (∃ i : Fin n, x = of (Sum.inr i) ∧ y = map Sum.inl (w' i))
    let R_n : FreeMonoid (addUnitIter α n) → FreeMonoid (addUnitIter α n) → Prop :=
      mapRel (addUnitIterEquiv α n).symm R_fin_n
    let a_last : FreeMonoid (addUnitIter α n) :=
      FreeMonoid.map (addUnitIterEquiv α n).symm (FreeMonoid.map Sum.inl (w (Fin.last n)))
    have h2 : ElementaryTietzeStep ⟨addUnitIter α n, R_n⟩
        ⟨addUnitIter α (n + 1),
          fun x y ↦ mapRel Sum.inl R_n x y ∨ (x = of (Sum.inr ()) ∧ y = map Sum.inl a_last)⟩ :=
      .addGen R_n a_last
    let e_congr : addUnitIter α n ⊕ Unit ≃ (α ⊕ Fin n) ⊕ Unit :=
      Equiv.sumCongr (addUnitIterEquiv α n) (Equiv.refl Unit)
    have hstep_eq :
        (fun x y ↦ mapRel Sum.inl R_n x y ∨ (x = of (Sum.inr ()) ∧ y = map Sum.inl a_last)) =
          mapRel e_congr.symm
            (fun x y ↦ mapRel Sum.inl R_fin_n x y ∨
              (x = of (Sum.inr ()) ∧ y = map Sum.inl (map Sum.inl (w (Fin.last n))))) := by
      have hinl_comm : (Sum.inl : addUnitIter α n → addUnitIter α n ⊕ Unit) ∘
          (addUnitIterEquiv α n).symm = e_congr.symm ∘ Sum.inl := rfl
      have hmap_inl : mapRel Sum.inl R_n = mapRel e_congr.symm (mapRel Sum.inl R_fin_n) := by
        rw [← mapRel_comp, hinl_comm, mapRel_comp]
      have hof_inr : (of (Sum.inr ()) : FreeMonoid (addUnitIter α n ⊕ Unit)) =
          FreeMonoid.map e_congr.symm (of (Sum.inr ())) := rfl
      have ha_eq : FreeMonoid.map Sum.inl a_last =
          FreeMonoid.map e_congr.symm
            (FreeMonoid.map Sum.inl (FreeMonoid.map Sum.inl (w (Fin.last n)))) := by
        change ((FreeMonoid.map Sum.inl).comp (FreeMonoid.map (addUnitIterEquiv α n).symm))
          (FreeMonoid.map Sum.inl (w (Fin.last n))) =
          ((FreeMonoid.map e_congr.symm).comp (FreeMonoid.map Sum.inl))
            (FreeMonoid.map Sum.inl (w (Fin.last n)))
        rw [← FreeMonoid.map_comp, ← FreeMonoid.map_comp, hinl_comm]
      funext x y; apply propext; rw [hmap_inl, hof_inr, ha_eq]
      simp only [mapRel_or_apply, mapRel_singleton_apply]
    have hcomp_symm :
        mapRel (addUnitIterEquiv α (n + 1)).symm
          (fun x y ↦ mapRel Sum.inl R x y ∨
            (∃ i : Fin (n + 1), x = of (Sum.inr i) ∧ y = map Sum.inl (w i))) =
        mapRel e_congr.symm
          (mapRel (addFinEquiv (α := α) n).symm
            (fun x y ↦ mapRel Sum.inl R x y ∨
              (∃ i : Fin (n + 1), x = of (Sum.inr i) ∧ y = map Sum.inl (w i)))) := by
      rw [← mapRel_comp]; rfl
    rw [hcomp_symm, mapRel_addFinEquiv_symm R n w, ← hstep_eq]
    exact h1.tail h2

private lemma elementaryTietzeSeq_addGen_finite {α β : Type u} [Finite β]
    (R : FreeMonoid α → FreeMonoid α → Prop) (w : β → FreeMonoid α) :
    ∃ (δ : Type u) (eδ : δ ≃ α ⊕ β),
      ElementaryTietzeSeq ⟨α, R⟩
        ⟨δ, mapRel eδ.symm (fun x y ↦
          mapRel Sum.inl R x y ∨ (∃ b : β, x = of (Sum.inr b) ∧ y = map Sum.inl (w b)))⟩ := by
  obtain ⟨n, ⟨eβ⟩⟩ := Finite.exists_equiv_fin β
  have h1 := elementaryTietzeSeq_addGen_iter R n (w ∘ eβ.symm)
  let e_sum : α ⊕ Fin n ≃ α ⊕ β := Equiv.sumCongr (Equiv.refl α) eβ.symm
  let eδ : addUnitIter α n ≃ α ⊕ β := (addUnitIterEquiv α n).trans e_sum
  refine ⟨addUnitIter α n, eδ, ?_⟩
  have he_inl : (e_sum.symm : α ⊕ β → α ⊕ Fin n) ∘ Sum.inl = Sum.inl := rfl
  have he_inr : ∀ b : β, FreeMonoid.map e_sum.symm (of (Sum.inr b : α ⊕ β)) =
      of (Sum.inr (eβ b)) := fun _ ↦ rfl
  have hmap_w : ∀ z : FreeMonoid α,
      FreeMonoid.map e_sum.symm (FreeMonoid.map Sum.inl z) = FreeMonoid.map Sum.inl z := by
    intro z
    change (FreeMonoid.map e_sum.symm).comp (FreeMonoid.map Sum.inl) z = FreeMonoid.map Sum.inl z
    rw [← FreeMonoid.map_comp, he_inl]
  have hsum_eq :
      mapRel e_sum.symm
        (fun x y ↦ mapRel Sum.inl R x y ∨ (∃ b : β, x = of (Sum.inr b) ∧ y = map Sum.inl (w b))) =
      fun x y ↦ mapRel Sum.inl R x y ∨
        (∃ i : Fin n, x = of (Sum.inr i) ∧ y = map Sum.inl ((w ∘ eβ.symm) i)) := by
    funext x y; apply propext
    simp only [mapRel_or_apply, mapRel_exists_apply, mapRel_comp_apply, he_inl, he_inr, hmap_w]
    constructor
    · rintro (h | ⟨b, hx, hy⟩); exacts [Or.inl h, Or.inr ⟨eβ b, by simp [hx], by simp [hy]⟩]
    · rintro (h | ⟨i, hx, hy⟩); exacts [Or.inl h, Or.inr ⟨eβ.symm i, by simp [hx], by simp [hy]⟩]
  have hcomp :
      mapRel eδ.symm
        (fun x y ↦ mapRel Sum.inl R x y ∨ (∃ b : β, x = of (Sum.inr b) ∧ y = map Sum.inl (w b))) =
      mapRel (addUnitIterEquiv α n).symm
        (mapRel e_sum.symm (fun x y ↦
          mapRel Sum.inl R x y ∨ (∃ b : β, x = of (Sum.inr b) ∧ y = map Sum.inl (w b)))) := by
    rw [← mapRel_comp]; rfl
  rw [hcomp, hsum_eq]; exact h1

private def jointRel {α β : Type u} (R : FreeMonoid α → FreeMonoid α → Prop)
    (L : FreeMonoid β → FreeMonoid β → Prop) (w : β → FreeMonoid α) (v : α → FreeMonoid β)
    (x y : FreeMonoid (α ⊕ β)) : Prop :=
  sumRel R L x y ∨
    (∃ b : β, x = of (Sum.inr b) ∧ y = map Sum.inl (w b)) ∨
    (∃ a : α, x = of (Sum.inl a) ∧ y = map Sum.inr (v a))

private lemma jointRel_def {α β : Type u} (R : FreeMonoid α → FreeMonoid α → Prop)
    (L : FreeMonoid β → FreeMonoid β → Prop) (w : β → FreeMonoid α) (v : α → FreeMonoid β) :
    jointRel R L w v = fun x y ↦ sumRel R L x y ∨
      (∃ b : β, x = of (Sum.inr b) ∧ y = map Sum.inl (w b)) ∨
      (∃ a : α, x = of (Sum.inl a) ∧ y = map Sum.inr (v a)) := rfl

private lemma tietze_to_joint {α β : Type u} [Finite α] [Finite β]
    (R : FreeMonoid α → FreeMonoid α → Prop) (L : FreeMonoid β → FreeMonoid β → Prop)
    [hLfin : Finite {p : FreeMonoid β × FreeMonoid β // L p.1 p.2}]
    (e : PresentedMonoid R ≃* PresentedMonoid L)
    (w : β → FreeMonoid α)
    (hw : ∀ b : β, PresentedMonoid.mk R (w b) = e.symm (PresentedMonoid.of L b))
    (v : α → FreeMonoid β)
    (hv : ∀ a : α, PresentedMonoid.mk L (v a) = e (PresentedMonoid.of R a)) :
    ∃ (δ : Type u) (eδ : δ ≃ α ⊕ β),
      ElementaryTietzeSeq ⟨α, R⟩ ⟨δ, mapRel eδ.symm (jointRel R L w v)⟩ := by
  let M₁ : FreeMonoid (α ⊕ β) → FreeMonoid (α ⊕ β) → Prop :=
    fun x y ↦ mapRel Sum.inl R x y ∨ (∃ b : β, x = of (Sum.inr b) ∧ y = map Sum.inl (w b))
  let M₂ : FreeMonoid (α ⊕ β) → FreeMonoid (α ⊕ β) → Prop :=
    fun x y ↦ mapRel Sum.inr L x y ∨ (∃ a : α, x = of (Sum.inl a) ∧ y = map Sum.inr (v a))
  rcases elementaryTietzeSeq_addGen_finite R w with ⟨δ, eδ, h1⟩
  have hfin_M₂ : Finite {p : FreeMonoid (α ⊕ β) × FreeMonoid (α ⊕ β) // M₂ p.1 p.2} :=
    finite_rel_or (mapRel Sum.inr L)
      (fun x y ↦ ∃ a : α, x = of (Sum.inl a) ∧ y = map Sum.inr (v a))
      (finite_rel_mapHomRel (FreeMonoid.map (Sum.inr : β → α ⊕ β)) L hLfin)
      (finite_rel_range (fun a : α ↦ (of (Sum.inl a), FreeMonoid.map Sum.inr (v a))))
  have hfin_M₂_pull : Finite {p : FreeMonoid δ × FreeMonoid δ // mapRel eδ.symm M₂ p.1 p.2} :=
    finite_rel_mapHomRel (FreeMonoid.map eδ.symm) M₂ hfin_M₂
  let g : FreeMonoid (α ⊕ β) →* FreeMonoid α := FreeMonoid.lift (Sum.elim FreeMonoid.of w)
  have hg_thue : ∀ z : FreeMonoid (α ⊕ β), ThueEquiv M₁ z (FreeMonoid.map Sum.inl (g z)) := by
    intro z; induction z using FreeMonoid.inductionOn with
    | one => simp [ThueEquiv.refl]
    | of x => rcases x with a | b <;>
        [simp [g, ThueEquiv.refl]; exact .of_rule (Or.inr ⟨b, rfl, rfl⟩)]
    | mul z₁ z₂ ih₁ ih₂ => simpa only [map_mul] using ih₁.mul ih₂
  have hcomp_e : (e.toMonoidHom.comp (PresentedMonoid.mk R)).comp g =
      (PresentedMonoid.mk L).comp (FreeMonoid.lift (Sum.elim v FreeMonoid.of)) := by
    ext x; rcases x with a | b <;> [simp [g, hv a]; simp [g, hw b]] <;> rfl
  have hthue_M₂ : ∀ x y, M₂ x y → ThueEquiv M₁ x y := by
    intro x y hxy
    suffices heq : PresentedMonoid.mk R (g x) = PresentedMonoid.mk R (g y) by
      have hMinl : ThueEquiv M₁ (FreeMonoid.map Sum.inl (g x)) (FreeMonoid.map Sum.inl (g y)) :=
        ThueEquiv.mono (fun _ _ h ↦ Or.inl h)
          ((presentedMonoid_mk_eq_iff_thueEquiv.mp heq).map Sum.inl)
      exact (hg_thue x).trans (hMinl.trans (hg_thue y).symm)
    apply e.injective
    change ((e.toMonoidHom.comp (PresentedMonoid.mk R)).comp g) x =
      ((e.toMonoidHom.comp (PresentedMonoid.mk R)).comp g) y
    rw [hcomp_e]
    have hsub : (FreeMonoid.lift (Sum.elim v FreeMonoid.of)).comp (FreeMonoid.map Sum.inr) =
        MonoidHom.id (FreeMonoid β) := by ext b; rfl
    rcases hxy with ⟨l, r, hlr, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · change PresentedMonoid.mk L
        (((FreeMonoid.lift (Sum.elim v FreeMonoid.of)).comp (FreeMonoid.map Sum.inr)) l) =
        PresentedMonoid.mk L
          (((FreeMonoid.lift (Sum.elim v FreeMonoid.of)).comp (FreeMonoid.map Sum.inr)) r)
      rw [hsub]; exact PresentedMonoid.mk_eq_mk_of_rel hlr
    · change PresentedMonoid.mk L (v a) = PresentedMonoid.mk L
        (((FreeMonoid.lift (Sum.elim v FreeMonoid.of)).comp (FreeMonoid.map Sum.inr)) (v a))
      rw [hsub]; rfl
  have h2 : ElementaryTietzeSeq ⟨δ, mapRel eδ.symm M₁⟩
      ⟨δ, fun x y ↦ mapRel eδ.symm M₁ x y ∨ mapRel eδ.symm M₂ x y⟩ := by
    refine elementaryTietzeSeq_addRules (mapRel eδ.symm M₁) (mapRel eδ.symm M₂) ?_
    rintro l r ⟨l₀, r₀, hlr, rfl, rfl⟩; exact (hthue_M₂ l₀ r₀ hlr).map eδ.symm
  have heq : (fun x y ↦ mapRel eδ.symm M₁ x y ∨ mapRel eδ.symm M₂ x y) =
      mapRel eδ.symm (jointRel R L w v) := by
    funext x y; apply propext
    rw [mapRel_symm_iff eδ, mapRel_symm_iff eδ, mapRel_symm_iff eδ]
    simp only [M₁, M₂, jointRel, sumRel_iff]; constructor
    · rintro ((h | h) | (h | h))
      exacts [Or.inl (Or.inl h), Or.inr (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inr h)]
    · rintro ((h | h) | h | h)
      exacts [Or.inl (Or.inl h), Or.inr (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inr h)]
  rw [heq] at h2; exact ⟨δ, eδ, h1.trans h2⟩

private lemma mapRel_sumComm_jointRel {α β : Type u}
    (R : FreeMonoid α → FreeMonoid α → Prop) (L : FreeMonoid β → FreeMonoid β → Prop)
    (w : β → FreeMonoid α) (v : α → FreeMonoid β) :
    mapRel (Equiv.sumComm β α) (jointRel L R v w) = jointRel R L w v := by
  have hcomm_inl : (Equiv.sumComm β α : β ⊕ α → α ⊕ β) ∘ Sum.inl = Sum.inr := rfl
  have hcomm_inr : (Equiv.sumComm β α : β ⊕ α → α ⊕ β) ∘ Sum.inr = Sum.inl := rfl
  have hcomm_of_inl : ∀ b : β,
      FreeMonoid.map (Equiv.sumComm β α) (of (Sum.inl b : β ⊕ α)) = of (Sum.inr b) := fun _ ↦ rfl
  have hcomm_of_inr : ∀ a : α,
      FreeMonoid.map (Equiv.sumComm β α) (of (Sum.inr a : β ⊕ α)) = of (Sum.inl a) := fun _ ↦ rfl
  have hcomm_v : ∀ a : α, FreeMonoid.map (Equiv.sumComm β α) (FreeMonoid.map Sum.inl (v a)) =
      FreeMonoid.map Sum.inr (v a) := by
    intro a; change ((FreeMonoid.map (Equiv.sumComm β α)).comp (FreeMonoid.map Sum.inl)) (v a) =
      FreeMonoid.map Sum.inr (v a); rw [← FreeMonoid.map_comp, hcomm_inl]
  have hcomm_w : ∀ b : β, FreeMonoid.map (Equiv.sumComm β α) (FreeMonoid.map Sum.inr (w b)) =
      FreeMonoid.map Sum.inl (w b) := by
    intro b; change ((FreeMonoid.map (Equiv.sumComm β α)).comp (FreeMonoid.map Sum.inr)) (w b) =
      FreeMonoid.map Sum.inl (w b); rw [← FreeMonoid.map_comp, hcomm_inr]
  funext x y; apply propext; rw [jointRel_def]
  simp only [jointRel, sumRel_iff, mapRel_or_apply, mapRel_exists_apply, mapRel_comp_apply,
    hcomm_inl, hcomm_inr, hcomm_of_inl, hcomm_of_inr, hcomm_v, hcomm_w]
  constructor
  · rintro ((h | h) | h | h)
    exacts [Or.inl (Or.inr h), Or.inl (Or.inl h), Or.inr (Or.inr h), Or.inr (Or.inl h)]
  · rintro ((h | h) | h | h)
    exacts [Or.inl (Or.inr h), Or.inl (Or.inl h), Or.inr (Or.inr h), Or.inr (Or.inl h)]

/-- **Tietze's Theorem**: Any two finite string rewriting presentations `(α, R)` and `(β, L)`
whose presented monoids `PresentedMonoid R` and `PresentedMonoid L` are isomorphic are connected
by a finite sequence of elementary Tietze transformations up to an alphabet bijection
`eγ : γ ≃ β`. -/
theorem tietze_theorem {α β : Type u} [Finite α] [Finite β]
    (R : FreeMonoid α → FreeMonoid α → Prop) (L : FreeMonoid β → FreeMonoid β → Prop)
    [Finite {p : FreeMonoid α × FreeMonoid α // R p.1 p.2}]
    [Finite {p : FreeMonoid β × FreeMonoid β // L p.1 p.2}]
    (e : PresentedMonoid R ≃* PresentedMonoid L) :
    ∃ (γ : Type u) (W : FreeMonoid γ → FreeMonoid γ → Prop) (eγ : γ ≃ β),
      ElementaryTietzeSeq ⟨α, R⟩ ⟨γ, W⟩ ∧
        ∀ u v, W u v ↔ L (FreeMonoid.map eγ u) (FreeMonoid.map eγ v) := by
  classical
  have hw_ex : ∀ b : β, ∃ w : FreeMonoid α,
      PresentedMonoid.mk R w = e.symm (PresentedMonoid.of L b) :=
    fun b ↦ PresentedMonoid.surjective_mk (e.symm (PresentedMonoid.of L b))
  have hv_ex : ∀ a : α, ∃ v : FreeMonoid β,
      PresentedMonoid.mk L v = e (PresentedMonoid.of R a) :=
    fun a ↦ PresentedMonoid.surjective_mk (e (PresentedMonoid.of R a))
  let w : β → FreeMonoid α := fun b ↦ Classical.choose (hw_ex b)
  let hw : ∀ b : β, PresentedMonoid.mk R (w b) = e.symm (PresentedMonoid.of L b) :=
    fun b ↦ Classical.choose_spec (hw_ex b)
  let v : α → FreeMonoid β := fun a ↦ Classical.choose (hv_ex a)
  let hv : ∀ a : α, PresentedMonoid.mk L (v a) = e (PresentedMonoid.of R a) :=
    fun a ↦ Classical.choose_spec (hv_ex a)
  rcases tietze_to_joint R L e w hw v hv with ⟨δ₁, e₁, h1⟩
  rcases tietze_to_joint L R e.symm v (fun a ↦ by simp [hv a]) w (fun b ↦ by simp [hw b]) with
    ⟨δ₂, e₂, h2⟩
  rcases h2.symm with ⟨γ₀, eβ₀, h2_inv⟩
  let e₁₂ : δ₂ ≃ δ₁ := e₂.trans ((Equiv.sumComm β α).trans e₁.symm)
  rcases ElementaryTietzeSeq.mapEquiv h2_inv e₁₂ with ⟨γ, eγ₀, h2_trans⟩
  have heq_joint :
      mapRel e₁₂ (mapRel e₂.symm (jointRel L R v w)) =
        mapRel e₁.symm (jointRel R L w v) := by
    have hcomp1 : (e₁₂ : δ₂ → δ₁) ∘ e₂.symm = e₁.symm ∘ (Equiv.sumComm β α) := by
      ext z; simp [e₁₂]
    rw [← mapRel_comp, hcomp1, mapRel_comp, mapRel_sumComm_jointRel]
  rw [heq_joint] at h2_trans
  let eγ : γ ≃ β := (eβ₀.trans eγ₀).symm
  refine ⟨γ, mapRel eγ.symm L, eγ, h1.trans ?_, fun u v ↦ mapRel_symm_iff eγ L u v⟩
  rwa [← mapRel_comp] at h2_trans

end TietzeTheorem

section NontrivialWitnesses

/-- One-generator SRS presentation `{(a², 1)}` on `FreeMonoid Unit` for
`Multiplicative (ZMod 2)`. -/
@[expose] def zmod2Rel1 (l r : FreeMonoid Unit) : Prop := l = of () * of () ∧ r = 1

/-- Definitional unfolding of `PaperLib.FreeMonoid.zmod2Rel1`. -/
theorem zmod2Rel1_def (l r : FreeMonoid Unit) :
    zmod2Rel1 l r = (l = of () * of () ∧ r = 1) := rfl

/-- Characterization of `PaperLib.FreeMonoid.zmod2Rel1`. -/
@[simp, grind =] theorem zmod2Rel1_iff {l r : FreeMonoid Unit} :
    zmod2Rel1 l r ↔ l = of () * of () ∧ r = 1 := Iff.rfl

/-- Two-generator SRS presentation `{(false², 1), (true, false)}` on `FreeMonoid Bool` for
`Multiplicative (ZMod 2)`. -/
@[expose] def zmod2Rel2 (l r : FreeMonoid Bool) : Prop :=
  (l = of false * of false ∧ r = 1) ∨ (l = of true ∧ r = of false)

/-- Definitional unfolding of `PaperLib.FreeMonoid.zmod2Rel2`. -/
theorem zmod2Rel2_def (l r : FreeMonoid Bool) :
    zmod2Rel2 l r = ((l = of false * of false ∧ r = 1) ∨ (l = of true ∧ r = of false)) := rfl

/-- Characterization of `PaperLib.FreeMonoid.zmod2Rel2`. -/
@[simp, grind =] theorem zmod2Rel2_iff {l r : FreeMonoid Bool} :
    zmod2Rel2 l r ↔ (l = of false * of false ∧ r = 1) ∨ (l = of true ∧ r = of false) := Iff.rfl

/-- Finiteness of the rule set `PaperLib.FreeMonoid.zmod2Rel1`. -/
instance instFiniteZMod2Rel1 :
    Finite {p : FreeMonoid Unit × FreeMonoid Unit // zmod2Rel1 p.1 p.2} :=
  finite_rel_singleton (of () * of ()) 1

/-- Finiteness of the rule set `PaperLib.FreeMonoid.zmod2Rel2`. -/
instance instFiniteZMod2Rel2 :
    Finite {p : FreeMonoid Bool × FreeMonoid Bool // zmod2Rel2 p.1 p.2} :=
  finite_rel_or (fun l r ↦ l = of false * of false ∧ r = 1)
    (fun l r ↦ l = of true ∧ r = of false)
    (finite_rel_singleton (of false * of false) 1) (finite_rel_singleton (of true) (of false))

private lemma zmod2_add_dichotomy (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_dichotomy (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  rcases zmod2_add_dichotomy x.toAdd with h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; exact Multiplicative.toAdd.injective (by simpa using h)

private lemma zmod2_ofAdd_one_sq :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide

/-- Explicit monoid isomorphism `PresentedMonoid zmod2Rel1 ≃* Multiplicative (ZMod 2)`. -/
@[expose] def zmod2Presentation1Equiv :
    PresentedMonoid zmod2Rel1 ≃* Multiplicative (ZMod 2) :=
  let toFun : PresentedMonoid zmod2Rel1 →* Multiplicative (ZMod 2) :=
    PresentedMonoid.lift (fun _ ↦ Multiplicative.ofAdd 1) (by
      rintro l r ⟨rfl, rfl⟩; simp [zmod2_ofAdd_one_sq])
  let invFun : Multiplicative (ZMod 2) →* PresentedMonoid zmod2Rel1 :=
    { toFun := fun x ↦ if x.toAdd = 0 then 1 else PresentedMonoid.of zmod2Rel1 ()
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hsq : PresentedMonoid.of zmod2Rel1 () * PresentedMonoid.of zmod2Rel1 () = 1 := by
          simpa [PresentedMonoid.of, ← map_mul] using
            PresentedMonoid.mk_eq_mk_of_rel (rels := zmod2Rel1) ⟨rfl, rfl⟩
        rcases zmod2_dichotomy x with rfl | rfl <;> rcases zmod2_dichotomy y with rfl | rfl <;>
          simp [zmod2_ofAdd_one_sq, hsq] }
  MonoidHom.toMulEquiv toFun invFun
    (by
      apply PresentedMonoid.ext; intro ⟨⟩
      change invFun (Multiplicative.ofAdd 1) = PresentedMonoid.of zmod2Rel1 ()
      simp [invFun])
    (by
      apply MonoidHom.ext; intro x
      rcases zmod2_dichotomy x with rfl | rfl
      · simp
      · change toFun (invFun (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1
        simp [toFun, invFun])

/-- Evaluating `PaperLib.FreeMonoid.zmod2Presentation1Equiv` on
`PresentedMonoid.of zmod2Rel1 ()`. -/
@[simp, grind =] theorem zmod2Presentation1Equiv_apply_of :
    zmod2Presentation1Equiv (PresentedMonoid.of zmod2Rel1 ()) = Multiplicative.ofAdd 1 := rfl

/-- Evaluating the inverse of `PaperLib.FreeMonoid.zmod2Presentation1Equiv`. -/
@[simp, grind =] theorem zmod2Presentation1Equiv_symm_apply (x : Multiplicative (ZMod 2)) :
    zmod2Presentation1Equiv.symm x =
      if x.toAdd = 0 then 1 else PresentedMonoid.of zmod2Rel1 () := rfl

/-- **Concrete `[Nontrivial]` witness (1-generator presentation)**: `PresentedMonoid zmod2Rel1`
is nontrivial. -/
theorem nontrivial_presentedMonoid_zmod2Rel1 : Nontrivial (PresentedMonoid zmod2Rel1) :=
  zmod2Presentation1Equiv.symm.injective.nontrivial

/-- Explicit monoid isomorphism `PresentedMonoid zmod2Rel2 ≃* Multiplicative (ZMod 2)`. -/
@[expose] def zmod2Presentation2Equiv :
    PresentedMonoid zmod2Rel2 ≃* Multiplicative (ZMod 2) :=
  let toFun : PresentedMonoid zmod2Rel2 →* Multiplicative (ZMod 2) :=
    PresentedMonoid.lift (fun _ ↦ Multiplicative.ofAdd 1) (by
      rintro l r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [zmod2_ofAdd_one_sq])
  let invFun : Multiplicative (ZMod 2) →* PresentedMonoid zmod2Rel2 :=
    { toFun := fun x ↦ if x.toAdd = 0 then 1 else PresentedMonoid.of zmod2Rel2 false
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hsq : PresentedMonoid.of zmod2Rel2 false * PresentedMonoid.of zmod2Rel2 false = 1 := by
          simpa [PresentedMonoid.of, ← map_mul] using
            PresentedMonoid.mk_eq_mk_of_rel (rels := zmod2Rel2) (Or.inl ⟨rfl, rfl⟩)
        rcases zmod2_dichotomy x with rfl | rfl <;> rcases zmod2_dichotomy y with rfl | rfl <;>
          simp [zmod2_ofAdd_one_sq, hsq] }
  MonoidHom.toMulEquiv toFun invFun
    (by
      apply PresentedMonoid.ext; intro b
      have htf : PresentedMonoid.of zmod2Rel2 true = PresentedMonoid.of zmod2Rel2 false :=
        PresentedMonoid.mk_eq_mk_of_rel (rels := zmod2Rel2) (Or.inr ⟨rfl, rfl⟩)
      change invFun (Multiplicative.ofAdd 1) = PresentedMonoid.of zmod2Rel2 b
      cases b <;> simp [invFun, htf])
    (by
      apply MonoidHom.ext; intro x
      rcases zmod2_dichotomy x with rfl | rfl
      · simp
      · change toFun (invFun (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1
        simp [toFun, invFun])

/-- Evaluating `PaperLib.FreeMonoid.zmod2Presentation2Equiv` on
`PresentedMonoid.of zmod2Rel2 false`. -/
@[simp, grind =] theorem zmod2Presentation2Equiv_apply_of_false :
    zmod2Presentation2Equiv (PresentedMonoid.of zmod2Rel2 false) = Multiplicative.ofAdd 1 := rfl

/-- Evaluating `PaperLib.FreeMonoid.zmod2Presentation2Equiv` on
`PresentedMonoid.of zmod2Rel2 true`. -/
@[simp, grind =] theorem zmod2Presentation2Equiv_apply_of_true :
    zmod2Presentation2Equiv (PresentedMonoid.of zmod2Rel2 true) = Multiplicative.ofAdd 1 := rfl

/-- Evaluating the inverse of `PaperLib.FreeMonoid.zmod2Presentation2Equiv`. -/
@[simp, grind =] theorem zmod2Presentation2Equiv_symm_apply (x : Multiplicative (ZMod 2)) :
    zmod2Presentation2Equiv.symm x =
      if x.toAdd = 0 then 1 else PresentedMonoid.of zmod2Rel2 false := rfl

/-- **Concrete `[Nontrivial]` witness (2-generator presentation)**: `PresentedMonoid zmod2Rel2`
is nontrivial. -/
theorem nontrivial_presentedMonoid_zmod2Rel2 : Nontrivial (PresentedMonoid zmod2Rel2) :=
  zmod2Presentation2Equiv.symm.injective.nontrivial

private def unitSumUnitEquivBool : Unit ⊕ Unit ≃ Bool where
  toFun | Sum.inl () => false | Sum.inr () => true
  invFun | false => Sum.inl () | true => Sum.inr ()
  left_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  right_inv b := by cases b <;> rfl

/-- **Concrete Tietze-equivalence witness**: the 1-generator and 2-generator presentations
`zmod2Rel1` and `zmod2Rel2` of `Multiplicative (ZMod 2)` are connected by `ElementaryTietzeSeq`
up to the alphabet bijection `Unit ⊕ Unit ≃ Bool`. -/
theorem elementaryTietzeSeq_zmod2Rel1_zmod2Rel2 :
    ∃ (γ : Type) (W : FreeMonoid γ → FreeMonoid γ → Prop) (e : γ ≃ Bool),
      ElementaryTietzeSeq ⟨Unit, zmod2Rel1⟩ ⟨γ, W⟩ ∧
        ∀ u v, W u v ↔ zmod2Rel2 (FreeMonoid.map e u) (FreeMonoid.map e v) := by
  let W : FreeMonoid (Unit ⊕ Unit) → FreeMonoid (Unit ⊕ Unit) → Prop :=
    fun x y ↦ mapRel Sum.inl zmod2Rel1 x y ∨ (x = of (Sum.inr ()) ∧ y = map Sum.inl (of ()))
  refine ⟨Unit ⊕ Unit, W, unitSumUnitEquivBool, .single (.addGen zmod2Rel1 (of ())), fun u v ↦ ?_⟩
  have hz1 : zmod2Rel1 = fun l r ↦ l = of () * of () ∧ r = 1 := rfl
  have h1 : FreeMonoid.map unitSumUnitEquivBool
      (FreeMonoid.map Sum.inl (of () * of ())) = of false * of false := rfl
  have h2 : FreeMonoid.map unitSumUnitEquivBool
      (FreeMonoid.map Sum.inl (1 : FreeMonoid Unit)) = 1 := rfl
  have h3 : FreeMonoid.map unitSumUnitEquivBool (of (Sum.inr () : Unit ⊕ Unit)) = of true := rfl
  have h4 : FreeMonoid.map unitSumUnitEquivBool
      (FreeMonoid.map Sum.inl (of () : FreeMonoid Unit)) = of false := rfl
  have hinj : ∀ a b : FreeMonoid (Unit ⊕ Unit),
      FreeMonoid.map unitSumUnitEquivBool a = FreeMonoid.map unitSumUnitEquivBool b ↔ a = b :=
    fun a b ↦ (freeMonoidMap_injective unitSumUnitEquivBool.injective).eq_iff
  simp only [W, hz1, mapRel_singleton_apply, zmod2Rel2_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨h3, h4⟩]
  · rw [← h1, ← h2, ← h3, ← h4, hinj, hinj, hinj, hinj]; exact id

end NontrivialWitnesses

end PaperLib.FreeMonoid
