module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.DirectLimit

import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation
import PaperLib.ModelTheory.MultiSorted.InductiveTheory
import PaperLib.ModelTheory.MultiSorted.SandwichStep
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Basic
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Substructure
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Equiv.Basic
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Order
import Mathlib.Order.Directed
import Mathlib.Tactic.TFAE

/-!
# Universal-Existential Formulas and the Chang–Łoś–Suszko Theorem

This module develops the Chang–Łoś–Suszko characterization of inductive (`∀∃`) theories over an
arbitrary single-sorted first-order language `L : FirstOrder.Language.{u, v}`, formalized under
standard Lean axioms:

1. **Chang–Łoś–Suszko Theorem**: Single-sorted strictly prenex `∀∃` (`IsUniversalExistential`)
   formulas and inductive theories (`IsInductive`), direct-limit preservation across arbitrary
   universes, and the three-way Chang–Łoś–Suszko equivalence (`∀∃`-axiomatizability ↔ closure
   under directed colimits of embeddings ↔ closure under `ℕ`-chains of embeddings).
2. **Non-Vacuity and Sharpness Witnesses**: Strictly `∀∃` (non-universal) inductive theories and
   failure of `∃∀` sentences under `ℕ`-chain unions.

## References

- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, §3.2.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993, §6.5.
- D. Marker, *Model Theory: An Introduction*, Springer, 2002, §3.1.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012, §3.2.
-/

public section

namespace ModelTheory.SubstructureSkolemQuotient

open FirstOrder FirstOrder.Language

universe u v w w₀ w₁ w₂

/-! ## 1. Universal-Existential Formulas and the Chang–Łoś–Suszko Theorem -/

section ChangLosSuszko

variable {L : Language.{u, v}}

/-- Strictly prenex universal-existential ($\forall^*\exists^*$) single-sorted bounded formulas:
existential bounded formulas closed under universal quantification. -/
inductive IsUniversalExistential {α : Type*} : ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Every existential bounded formula is universal-existential. -/
  | of_isExistential {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsExistential) :
      IsUniversalExistential φ
  /-- Universal quantification preserves `IsUniversalExistential`. -/
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (h : IsUniversalExistential φ) :
      IsUniversalExistential φ.all

/-- Every quantifier-free bounded formula is universal-existential. -/
theorem IsUniversalExistential.of_isQF {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsQF) : IsUniversalExistential φ :=
  .of_isExistential h.isExistential

/-- Every universal bounded formula is universal-existential. -/
theorem IsUniversalExistential.of_isUniversal {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsUniversal) : IsUniversalExistential φ := by
  induction h with
  | of_isQF hq => exact .of_isQF hq
  | all _ ih => exact .all ih

/-- `⊥` is universal-existential. -/
@[simp]
theorem isUniversalExistential_bot {α : Type*} {n : ℕ} :
    IsUniversalExistential (⊥ : L.BoundedFormula α n) :=
  .of_isQF BoundedFormula.isQF_bot

/-- `⊤` is universal-existential. -/
@[simp]
theorem isUniversalExistential_top {α : Type*} {n : ℕ} :
    IsUniversalExistential (⊤ : L.BoundedFormula α n) :=
  .of_isQF BoundedFormula.IsQF.top

private lemma isExistential_castLE {α : Type*} {l n : ℕ} {φ : L.BoundedFormula α l}
    (hφ : φ.IsExistential) {h : l ≤ n} : (φ.castLE h).IsExistential := by
  induction hφ generalizing n with
  | of_isQF hq => exact hq.castLE.isExistential
  | ex _ ih => exact ih.ex

private lemma isExistential_liftAt {α : Type*} {n k m : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistential) : (φ.liftAt k m).IsExistential := by
  induction hφ with
  | of_isQF hq => exact hq.liftAt.isExistential
  | ex _ ih => exact (isExistential_castLE ih).ex

/-- Bound-arity weakening `castLE` preserves `IsUniversalExistential`. -/
theorem IsUniversalExistential.castLE {α : Type*} {l n : ℕ} {φ : L.BoundedFormula α l}
    (hφ : IsUniversalExistential φ) {h : l ≤ n} :
    IsUniversalExistential (φ.castLE h) := by
  induction hφ generalizing n with
  | of_isExistential he => exact .of_isExistential (isExistential_castLE he)
  | all _ ih => exact .all ih

/-- Bound-variable lifting `liftAt` preserves `IsUniversalExistential`. -/
theorem IsUniversalExistential.liftAt {α : Type*} {n k m : ℕ} {φ : L.BoundedFormula α n}
    (hφ : IsUniversalExistential φ) :
    IsUniversalExistential (φ.liftAt k m) := by
  induction hφ with
  | of_isExistential he => exact .of_isExistential (isExistential_liftAt he)
  | all _ ih => exact .all ih.castLE

private lemma exists_isExistential_inf_of_isQF {α : Type*} {n : ℕ}
    {θ₂ : L.BoundedFormula α n} (h₂ : θ₂.IsExistential) :
    ∀ {θ₁ : L.BoundedFormula α n}, θ₁.IsQF →
      ∃ η : L.BoundedFormula α n, η.IsExistential ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  induction h₂ with
  | @of_isQF _ φ₂ hq₂ =>
    intro θ₁ h₁
    exact ⟨θ₁ ⊓ φ₂, (h₁.inf hq₂).isExistential, Theory.Iff.refl _⟩
  | @ex m ψ _ ih =>
    intro θ₁ h₁
    obtain ⟨η, hηE, hηEq⟩ := ih h₁.liftAt
    refine ⟨η.ex, hηE.ex, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_ex]
    have hstep : ∀ a : M,
        ((θ₁.liftAt 1 m ⊓ ψ).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_inf, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    exact ⟨fun ⟨hθ₁, a, hψ⟩ ↦ ⟨a, hθ₁, hψ⟩, fun ⟨a, hθ₁, hψ⟩ ↦ ⟨hθ₁, a, hψ⟩⟩

private lemma exists_isExistential_inf {α : Type*} {n : ℕ}
    {θ₁ θ₂ : L.BoundedFormula α n} (h₁ : θ₁.IsExistential) (h₂ : θ₂.IsExistential) :
    ∃ η : L.BoundedFormula α n, η.IsExistential ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  revert θ₂ h₂
  induction h₁ with
  | of_isQF hq₁ =>
    intro θ₂ h₂
    exact exists_isExistential_inf_of_isQF h₂ hq₁
  | @ex m ψ _ ih =>
    intro θ₂ h₂
    obtain ⟨η, hηE, hηEq⟩ := ih (isExistential_liftAt h₂)
    refine ⟨η.ex, hηE.ex, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_ex]
    have hstep : ∀ a : M,
        ((ψ ⊓ θ₂.liftAt 1 m).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_inf, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    exact ⟨fun ⟨⟨a, hψ⟩, hθ₂⟩ ↦ ⟨a, hψ, hθ₂⟩, fun ⟨a, hψ, hθ₂⟩ ↦ ⟨⟨a, hψ⟩, hθ₂⟩⟩

private lemma exists_isExistential_sup_of_isQF {α : Type*} {n : ℕ}
    {θ₂ : L.BoundedFormula α n} (h₂ : θ₂.IsExistential) :
    ∀ {θ₁ : L.BoundedFormula α n}, θ₁.IsQF →
      ∃ η : L.BoundedFormula α n, η.IsExistential ∧ ((θ₁ ⊔ θ₂) ⇔[∅] η) := by
  induction h₂ with
  | @of_isQF _ φ₂ hq₂ =>
    intro θ₁ h₁
    exact ⟨θ₁ ⊔ φ₂, (h₁.sup hq₂).isExistential, Theory.Iff.refl _⟩
  | @ex m ψ _ ih =>
    intro θ₁ h₁
    obtain ⟨η, hηE, hηEq⟩ := ih h₁.liftAt
    refine ⟨η.ex, hηE.ex, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_ex,
      BoundedFormula.realize_ex]
    have hstep : ∀ a : M,
        ((θ₁.liftAt 1 m ⊔ ψ).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_sup, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    refine ⟨fun h ↦ ?_, fun ⟨a, h⟩ ↦ h.imp id (fun hψ ↦ ⟨a, hψ⟩)⟩
    rcases h with hθ₁ | ⟨a, hψ⟩
    · obtain ⟨a₀⟩ : Nonempty M := inferInstance
      exact ⟨a₀, Or.inl hθ₁⟩
    · exact ⟨a, Or.inr hψ⟩

private lemma exists_isExistential_sup {α : Type*} {n : ℕ}
    {θ₁ θ₂ : L.BoundedFormula α n} (h₁ : θ₁.IsExistential) (h₂ : θ₂.IsExistential) :
    ∃ η : L.BoundedFormula α n, η.IsExistential ∧ ((θ₁ ⊔ θ₂) ⇔[∅] η) := by
  revert θ₂ h₂
  induction h₁ with
  | of_isQF hq₁ =>
    intro θ₂ h₂
    exact exists_isExistential_sup_of_isQF h₂ hq₁
  | @ex m ψ _ ih =>
    intro θ₂ h₂
    obtain ⟨η, hηE, hηEq⟩ := ih (isExistential_liftAt h₂)
    refine ⟨η.ex, hηE.ex, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_ex,
      BoundedFormula.realize_ex]
    have hstep : ∀ a : M,
        ((ψ ⊔ θ₂.liftAt 1 m).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_sup, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    refine ⟨fun h ↦ ?_, fun ⟨a, h⟩ ↦ h.imp (fun hψ ↦ ⟨a, hψ⟩) id⟩
    rcases h with ⟨a, hψ⟩ | hθ₂
    · exact ⟨a, Or.inl hψ⟩
    · obtain ⟨a₀⟩ : Nonempty M := inferInstance
      exact ⟨a₀, Or.inr hθ₂⟩

private lemma exists_isUniversalExistential_inf_of_isEx {α : Type*} {n : ℕ}
    {θ₂ : L.BoundedFormula α n} (h₂ : IsUniversalExistential θ₂) :
    ∀ {θ₁ : L.BoundedFormula α n}, θ₁.IsExistential →
      ∃ η : L.BoundedFormula α n, IsUniversalExistential η ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  induction h₂ with
  | of_isExistential he₂ =>
    intro θ₁ h₁
    obtain ⟨η, hη, heq⟩ := exists_isExistential_inf h₁ he₂
    exact ⟨η, .of_isExistential hη, heq⟩
  | @all m ψ _ ih =>
    intro θ₁ h₁
    obtain ⟨η, hηAE, hηEq⟩ := ih (isExistential_liftAt h₁)
    refine ⟨η.all, hηAE.all, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_all]
    have hstep : ∀ a : M,
        ((θ₁.liftAt 1 m ⊓ ψ).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_inf, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    refine ⟨fun ⟨hθ₁, hψ⟩ a ↦ ⟨hθ₁, hψ a⟩, fun h ↦ ?_⟩
    obtain ⟨a₀⟩ : Nonempty M := inferInstance
    exact ⟨(h a₀).1, fun a ↦ (h a).2⟩

/-- Binary conjunction of two `IsUniversalExistential` bounded formulas is equivalent over `∅`
(on all nonempty `L`-structures) to a strictly prenex `IsUniversalExistential` bounded formula. -/
theorem IsUniversalExistential.exists_inf {α : Type*} {n : ℕ}
    {θ₁ θ₂ : L.BoundedFormula α n}
    (h₁ : IsUniversalExistential θ₁) (h₂ : IsUniversalExistential θ₂) :
    ∃ η : L.BoundedFormula α n, IsUniversalExistential η ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  revert θ₂ h₂
  induction h₁ with
  | of_isExistential he₁ =>
    intro θ₂ h₂
    exact exists_isUniversalExistential_inf_of_isEx h₂ he₁
  | @all m ψ _ ih =>
    intro θ₂ h₂
    obtain ⟨η, hηAE, hηEq⟩ := ih h₂.liftAt
    refine ⟨η.all, hηAE.all, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_all]
    have hstep : ∀ a : M,
        ((ψ ⊓ θ₂.liftAt 1 m).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_inf, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    refine ⟨fun ⟨hψ, hθ₂⟩ a ↦ ⟨hψ a, hθ₂⟩, fun h ↦ ?_⟩
    obtain ⟨a₀⟩ : Nonempty M := inferInstance
    exact ⟨fun a ↦ (h a).1, (h a₀).2⟩

private lemma exists_isUniversalExistential_sup_of_isEx {α : Type*} {n : ℕ}
    {θ₂ : L.BoundedFormula α n} (h₂ : IsUniversalExistential θ₂) :
    ∀ {θ₁ : L.BoundedFormula α n}, θ₁.IsExistential →
      ∃ η : L.BoundedFormula α n, IsUniversalExistential η ∧ ((θ₁ ⊔ θ₂) ⇔[∅] η) := by
  induction h₂ with
  | of_isExistential he₂ =>
    intro θ₁ h₁
    obtain ⟨η, hη, heq⟩ := exists_isExistential_sup h₁ he₂
    exact ⟨η, .of_isExistential hη, heq⟩
  | @all m ψ _ ih =>
    intro θ₁ h₁
    obtain ⟨η, hηAE, hηEq⟩ := ih (isExistential_liftAt h₁)
    refine ⟨η.all, hηAE.all, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_all,
      BoundedFormula.realize_all]
    have hstep : ∀ a : M,
        ((θ₁.liftAt 1 m ⊔ ψ).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_sup, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    refine ⟨fun h a ↦ h.imp id (fun hψ ↦ hψ a), fun h ↦ ?_⟩
    by_cases hθ₁ : θ₁.Realize v xs
    · exact Or.inl hθ₁
    · exact Or.inr fun a ↦ (h a).resolve_left hθ₁

/-- Binary disjunction of two `IsUniversalExistential` bounded formulas is equivalent over `∅`
(on all nonempty `L`-structures) to a strictly prenex `IsUniversalExistential` bounded formula. -/
theorem IsUniversalExistential.exists_sup {α : Type*} {n : ℕ}
    {θ₁ θ₂ : L.BoundedFormula α n}
    (h₁ : IsUniversalExistential θ₁) (h₂ : IsUniversalExistential θ₂) :
    ∃ η : L.BoundedFormula α n, IsUniversalExistential η ∧ ((θ₁ ⊔ θ₂) ⇔[∅] η) := by
  revert θ₂ h₂
  induction h₁ with
  | of_isExistential he₁ =>
    intro θ₂ h₂
    exact exists_isUniversalExistential_sup_of_isEx h₂ he₁
  | @all m ψ _ ih =>
    intro θ₂ h₂
    obtain ⟨η, hηAE, hηEq⟩ := ih h₂.liftAt
    refine ⟨η.all, hηAE.all, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_all,
      BoundedFormula.realize_all]
    have hstep : ∀ a : M,
        ((ψ ⊔ θ₂.liftAt 1 m).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_sup, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    refine ⟨fun h a ↦ h.imp (fun hψ ↦ hψ a) id, fun h ↦ ?_⟩
    by_cases hθ₂ : θ₂.Realize v xs
    · exact Or.inr hθ₂
    · exact Or.inl fun a ↦ (h a).resolve_right hθ₂

private lemma realize_isUniversalExistential_directLimit_aux
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G fun i j h ↦ f i j h]
    {n : ℕ} {φ : L.BoundedFormula Empty n} (hφ : IsUniversalExistential φ) :
    ∀ (i : ι) (xs : Fin n → G i),
      (∀ j (hij : i ≤ j), φ.Realize default (f i j hij ∘ xs)) →
        φ.Realize default (Language.DirectLimit.of L ι G f i ∘ xs) := by
  induction hφ with
  | @of_isExistential n ψ hE =>
    intro i xs hxs
    have hself := hxs i le_rfl
    have hcomp : f i i le_rfl ∘ xs = xs := by
      funext k
      exact DirectedSystem.map_self (f := fun a b h ↦ (f a b h : G a → G b)) (xs k)
    rw [hcomp] at hself
    have hmap := hE.realize_embedding (Language.DirectLimit.of L ι G f i) hself
    rwa [Unique.eq_default (Language.DirectLimit.of L ι G f i ∘ default)] at hmap
  | @all n ψ _ ih =>
    intro i xs hxs
    rw [BoundedFormula.realize_all]
    intro z
    obtain ⟨j, a, rfl⟩ := Language.DirectLimit.exists_of z
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    let ys : Fin (n + 1) → G k := Fin.snoc (f i k hik ∘ xs) (f j k hjk a)
    have hsnoc :
        Language.DirectLimit.of L ι G f k ∘ ys =
          Fin.snoc (Language.DirectLimit.of L ι G f i ∘ xs)
            (Language.DirectLimit.of L ι G f j a) := by
      funext m
      refine Fin.lastCases ?_ (fun m₀ ↦ ?_) m
      · dsimp only [ys]
        rw [Function.comp_apply, Fin.snoc_last, Fin.snoc_last]
        exact Language.DirectLimit.of_f (hij := hjk)
      · dsimp only [ys]
        rw [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply,
          Function.comp_apply]
        exact Language.DirectLimit.of_f (hij := hik)
    rw [← hsnoc]
    refine ih k ys fun l hkl ↦ ?_
    have hl := hxs l (hik.trans hkl)
    rw [BoundedFormula.realize_all] at hl
    have hys :
        f k l hkl ∘ ys =
          Fin.snoc (f i l (hik.trans hkl) ∘ xs) (f k l hkl (f j k hjk a)) := by
      funext m
      refine Fin.lastCases ?_ (fun m₀ ↦ ?_) m
      · simp [ys]
      · simp only [Function.comp_apply, ys, Fin.snoc_castSucc]
        exact DirectedSystem.map_map (f := fun a b h ↦ (f a b h : G a → G b)) hik hkl (xs m₀)
    rw [hys]
    exact hl (f k l hkl (f j k hjk a))

/-- Every universal-existential ($\forall^*\exists^*$) sentence is preserved under arbitrary
directed colimits (`FirstOrder.Language.DirectLimit`) of `L`-embeddings in every universe. -/
theorem IsUniversalExistential.realize_directLimit
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G fun i j h ↦ f i j h]
    {φ : L.Sentence} (hφ : IsUniversalExistential φ) (hG : ∀ i, G i ⊨ φ) :
    Language.DirectLimit G f ⊨ φ := by
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  have h := realize_isUniversalExistential_directLimit_aux G f hφ i₀ Fin.elim0 fun j _ ↦ by
    have hj : BoundedFormula.Realize (M := G j) φ default default := hG j
    rwa [Subsingleton.elim (f i₀ j _ ∘ Fin.elim0) (default : Fin 0 → G j)]
  change BoundedFormula.Realize (M := Language.DirectLimit G f) φ default default
  rwa [Subsingleton.elim (default : Fin 0 → Language.DirectLimit G f)
    (Language.DirectLimit.of L ι G f i₀ ∘ Fin.elim0)]

/-- A single-sorted theory `T : L.Theory` is *inductive* (`IsInductive`) when it is semantically
equivalent on nonempty `L`-structures in `Type (max u v)` to a theory of universal-existential
($\forall^*\exists^*$) sentences. -/
@[expose] def IsInductive (T : L.Theory) : Prop :=
  ∃ T₀ : L.Theory, (∀ φ ∈ T₀, IsUniversalExistential φ) ∧
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T₀

/-- Definitional unfolding of `IsInductive`. -/
theorem isInductive_def (T : L.Theory) :
    IsInductive T ↔
      ∃ T₀ : L.Theory, (∀ φ ∈ T₀, IsUniversalExistential φ) ∧
        ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T₀ :=
  Iff.rfl

/-- Characterization of `IsInductive` via universal-existential axiomatizability. -/
@[simp]
theorem isInductive_iff {T : L.Theory} :
    IsInductive T ↔
      ∃ T₀ : L.Theory, (∀ φ ∈ T₀, IsUniversalExistential φ) ∧
        ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T₀ :=
  Iff.rfl

/-- Closure of the class of nonempty models of `T` in `Type (max u v)` under directed colimits
(`Language.DirectLimit`) of `L`-embeddings. -/
@[expose] def IsDirectedColimitClosed (T : L.Theory) : Prop :=
  ∀ (ι : Type (max u v)) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type (max u v)) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
    (∀ i, G i ⊨ T) → Language.DirectLimit G f ⊨ T

/-- Definitional unfolding of `IsDirectedColimitClosed`. -/
theorem isDirectedColimitClosed_def (T : L.Theory) :
    IsDirectedColimitClosed T ↔
      ∀ (ι : Type (max u v)) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
        (G : ι → Type (max u v)) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
        (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
        (∀ i, G i ⊨ T) → Language.DirectLimit G f ⊨ T :=
  Iff.rfl

/-- Characterization of `IsDirectedColimitClosed`. -/
@[simp]
theorem isDirectedColimitClosed_iff {T : L.Theory} :
    IsDirectedColimitClosed T ↔
      ∀ (ι : Type (max u v)) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
        (G : ι → Type (max u v)) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
        (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
        (∀ i, G i ⊨ T) → Language.DirectLimit G f ⊨ T :=
  Iff.rfl

/-- Closure of the class of nonempty models of `T` in `Type (max u v)` under colimits of
`ℕ`-chains of `L`-embeddings. -/
@[expose] def IsNatChainClosed (T : L.Theory) : Prop :=
  ∀ (G : ℕ → Type (max u v)) [∀ n, L.Structure (G n)] [∀ n, Nonempty (G n)]
    (f : ∀ n : ℕ, G n ↪[L] G (n + 1)),
    (∀ n, G n ⊨ T) → Language.DirectLimit G (DirectedSystem.natLERec f) ⊨ T

/-- Definitional unfolding of `IsNatChainClosed`. -/
theorem isNatChainClosed_def (T : L.Theory) :
    IsNatChainClosed T ↔
      ∀ (G : ℕ → Type (max u v)) [∀ n, L.Structure (G n)] [∀ n, Nonempty (G n)]
        (f : ∀ n : ℕ, G n ↪[L] G (n + 1)),
        (∀ n, G n ⊨ T) → Language.DirectLimit G (DirectedSystem.natLERec f) ⊨ T :=
  Iff.rfl

/-- Characterization of `IsNatChainClosed`. -/
@[simp]
theorem isNatChainClosed_iff {T : L.Theory} :
    IsNatChainClosed T ↔
      ∀ (G : ℕ → Type (max u v)) [∀ n, L.Structure (G n)] [∀ n, Nonempty (G n)]
        (f : ∀ n : ℕ, G n ↪[L] G (n + 1)),
        (∀ n, G n ⊨ T) → Language.DirectLimit G (DirectedSystem.natLERec f) ⊨ T :=
  Iff.rfl

@[instance_reducible]
private def unitSingleStructure {L : Language.{u, v}} (N' : Unit → Type w)
    (inst' : (MSLanguage.ofSingleSorted L).MSStructure N') : L.Structure (N' ()) where
  funMap := fun {n} F x ↦
    @MSLanguage.MSStructure.funMap Unit (MSLanguage.ofSingleSorted L) N' inst'
      n (fun _ ↦ ()) () F x
  RelMap := fun {n} R x ↦
    x ∈ @MSLanguage.MSStructure.relMap Unit (MSLanguage.ofSingleSorted L) N' inst'
      n (fun _ ↦ ()) R

private def msUnitEquivConst {L : Language.{u, v}} (N' : Unit → Type w)
    (inst' : (MSLanguage.ofSingleSorted L).MSStructure N') :
    @MSLanguage.Equiv Unit (MSLanguage.ofSingleSorted L) N' (fun _ : Unit ↦ N' ()) inst'
      (@MSLanguage.MSStructure.ofSingleSorted L (N' ()) (unitSingleStructure N' inst')) :=
  @MSLanguage.Equiv.mk Unit (MSLanguage.ofSingleSorted L) N' (fun _ : Unit ↦ N' ()) inst'
    (@MSLanguage.MSStructure.ofSingleSorted L (N' ()) (unitSingleStructure N' inst'))
    (fun s ↦ match s with | () => _root_.Equiv.refl (N' ()))
    (by
      intro n σ s F x
      cases s
      have hσ : σ = fun _ ↦ () := funext fun i ↦ Subsingleton.elim (σ i) ()
      subst hσ
      rfl)
    (by
      intro n σ R x
      have hσ : σ = fun _ ↦ () := funext fun i ↦ Subsingleton.elim (σ i) ()
      subst hσ
      rfl)

private def existsSelfEqSentence (L : Language.{u, v}) : L.Sentence :=
  (Term.var (Sum.inr (0 : Fin 1)) =' Term.var (Sum.inr (0 : Fin 1))).ex

private lemma realize_existsSelfEqSentence_iff (M : Type w) [L.Structure M] :
    M ⊨ existsSelfEqSentence L ↔ Nonempty M := by
  simp only [existsSelfEqSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual]
  exact ⟨fun ⟨a, _⟩ ↦ ⟨a⟩, fun ⟨a⟩ ↦ ⟨a, trivial⟩⟩

private lemma models_iff_of_small_equiv {T T₀ : L.Theory}
    (hT₀ : ∀ (M₀ : Type (max u v)) [L.Structure M₀] [Nonempty M₀], M₀ ⊨ T ↔ M₀ ⊨ T₀)
    (M : Type w) [L.Structure M] [hneM : Nonempty M] :
    M ⊨ T ↔ M ⊨ T₀ := by
  let L' := MSLanguage.ofSingleSorted L
  obtain ⟨M_s, inst_s, ⟨g⟩⟩ :=
    MSLanguage.exists_small_elementaryEmbedding (L := L') (fun _ : Unit ↦ M)
  let N : Type (max u v) := M_s ()
  let instN : L.Structure N := unitSingleStructure M_s inst_s
  let _ : L.Structure N := instN
  let _ : L'.MSStructure M_s := inst_s
  let eN := msUnitEquivConst (L := L) M_s inst_s
  let g_el : MSLanguage.ElementaryEmbedding L' (fun _ : Unit ↦ N) (fun _ : Unit ↦ M) :=
    g.comp eN.symm.toElementaryEmbedding
  let g₁ : N ↪ₑ[L] M := MSLanguage.ElementaryEmbedding.equivSingleSorted g_el
  have hneN : Nonempty N :=
    (realize_existsSelfEqSentence_iff N).mp
      ((g₁.map_sentence (existsSelfEqSentence L)).mpr
        ((realize_existsSelfEqSentence_iff M).mpr hneM))
  exact (g₁.theory_model_iff T).symm.trans ((hT₀ N).trans (g₁.theory_model_iff T₀))

/-- Every inductive theory is preserved under arbitrary directed colimits of `L`-embeddings
between nonempty models in every universe. -/
theorem IsInductive.models_directLimit {T : L.Theory} (hT : IsInductive T)
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h]
    (hG : ∀ i, G i ⊨ T) :
    Language.DirectLimit G f ⊨ T := by
  obtain ⟨T₀, hT₀_ae, hT₀_iff⟩ := hT
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  have hneDL : Nonempty (Language.DirectLimit G f) :=
    ⟨Language.DirectLimit.of L ι G f i₀ (Classical.arbitrary (G i₀))⟩
  rw [models_iff_of_small_equiv hT₀_iff (Language.DirectLimit G f), Theory.model_iff]
  intro φ hφ
  exact (hT₀_ae φ hφ).realize_directLimit G f fun i ↦ by
    have hi := (models_iff_of_small_equiv hT₀_iff (G i)).mp (hG i)
    exact (Theory.model_iff T₀).mp hi φ hφ

/-- Every inductive theory is closed under directed colimits (`IsDirectedColimitClosed`). -/
theorem IsInductive.isDirectedColimitClosed {T : L.Theory} (hT : IsInductive T) :
    IsDirectedColimitClosed T :=
  fun _ _ _ _ G _ _ f _ hG ↦ hT.models_directLimit G f hG

/-- Every directed-colimit-closed theory is closed under `ℕ`-chains (`IsNatChainClosed`). -/
theorem IsDirectedColimitClosed.isNatChainClosed {T : L.Theory}
    (hT : IsDirectedColimitClosed T) : IsNatChainClosed T := by
  intro G _ _ f hG
  let ιU := ULift.{max u v} ℕ
  let _ : Preorder ιU := Preorder.lift ULift.down
  have hdirU : IsDirected ιU (· ≤ ·) :=
    ⟨fun a b ↦ ⟨ULift.up (max a.down b.down), le_max_left _ _, le_max_right _ _⟩⟩
  have hneU : Nonempty ιU := ⟨ULift.up 0⟩
  let GU : ιU → Type (max u v) := fun i ↦ G i.down
  let _ : ∀ i, L.Structure (GU i) := fun i ↦ inferInstance
  let _ : ∀ i, Nonempty (GU i) := fun i ↦ inferInstance
  let fU : ∀ i j : ιU, i ≤ j → GU i ↪[L] GU j :=
    fun i j hij ↦ DirectedSystem.natLERec f i.down j.down hij
  have hsysU : DirectedSystem GU (fun i j h ↦ fU i j h) :=
    { map_self := fun i x ↦
        DirectedSystem.map_self (f := fun m n h ↦ (DirectedSystem.natLERec f m n h : G m → G n)) x
      map_map := fun i j k hij hjk x ↦
        DirectedSystem.map_map (f := fun m n h ↦ (DirectedSystem.natLERec f m n h : G m → G n))
          hij hjk x }
  have hmodU : Language.DirectLimit GU fU ⊨ T := hT ιU GU fU fun i ↦ hG i.down
  let toU : Language.DirectLimit G (DirectedSystem.natLERec f) ↪[L] Language.DirectLimit GU fU :=
    Language.DirectLimit.lift L ℕ G (DirectedSystem.natLERec f)
      (fun n ↦ Language.DirectLimit.of L ιU GU fU (ULift.up n))
      (fun m n hmn x ↦ Language.DirectLimit.of_f (f := fU) (hij := hmn))
  let fromU : Language.DirectLimit GU fU ↪[L] Language.DirectLimit G (DirectedSystem.natLERec f) :=
    Language.DirectLimit.lift L ιU GU fU
      (fun i ↦ Language.DirectLimit.of L ℕ G (DirectedSystem.natLERec f) i.down)
      (fun i j hij x ↦ Language.DirectLimit.of_f (f := DirectedSystem.natLERec f) (hij := hij))
  let iso : Language.DirectLimit G (DirectedSystem.natLERec f) ≃[L] Language.DirectLimit GU fU :=
    { toFun := toU
      invFun := fromU
      left_inv := fun z ↦ by
        obtain ⟨n, x, rfl⟩ := Language.DirectLimit.exists_of z
        change fromU (toU (Language.DirectLimit.of L ℕ G (DirectedSystem.natLERec f) n x)) = _
        rw [Language.DirectLimit.lift_of, Language.DirectLimit.lift_of]
      right_inv := fun z ↦ by
        obtain ⟨i, x, rfl⟩ := Language.DirectLimit.exists_of z
        change toU (fromU (Language.DirectLimit.of L ιU GU fU i x)) = _
        rw [Language.DirectLimit.lift_of, Language.DirectLimit.lift_of]
      map_fun' := toU.map_fun'
      map_rel' := toU.map_rel' }
  exact (iso.toElementaryEmbedding.theory_model_iff T).mpr hmodU

private lemma msIsExistential_exists_singleSorted {α : Type*} {n : ℕ}
    {φ : (MSLanguage.ofSingleSorted L).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ())}
    (hφ : φ.IsExistential) :
    ∃ η : L.BoundedFormula α n, η.IsExistential ∧ (φ.toSingleSorted ⇔[∅] η) := by
  have hgen : ∀ {Γ : List Unit}
      {ψ : (MSLanguage.ofSingleSorted L).MSBoundedFormula (fun _ : Unit ↦ α) Γ},
      ψ.IsExistential → ∀ (m : ℕ) (hΓ : Γ = List.replicate m ()),
        ∃ η : L.BoundedFormula α m, η.IsExistential ∧
          ((hΓ ▸ ψ).toSingleSorted ⇔[∅] η) := by
    intro Γ ψ hψ
    induction hψ with
    | @of_isQF Γ' ψ' hq =>
      intro m hΓ; subst hΓ
      have hqf : ψ'.toSingleSorted.IsQF := by
        change (MSLanguage.MSBoundedFormula.equivSingleSorted m ψ').IsQF
        exact (MSLanguage.MSBoundedFormula.isQF_equivSingleSorted_iff (n := m) ψ').mpr hq
      exact ⟨ψ'.toSingleSorted, hqf.isExistential, Theory.Iff.refl _⟩
    | bot =>
      intro m hΓ; subst hΓ
      rw [MSLanguage.MSBoundedFormula.toSingleSorted_bot]
      exact ⟨⊥, BoundedFormula.isQF_bot.isExistential, Theory.Iff.refl _⟩
    | top =>
      intro m hΓ; subst hΓ
      rw [MSLanguage.MSBoundedFormula.toSingleSorted_top]
      exact ⟨⊤, BoundedFormula.IsQF.top.isExistential, Theory.Iff.refl _⟩
    | inf _ _ ih₁ ih₂ =>
      intro m hΓ; subst hΓ
      rw [MSLanguage.MSBoundedFormula.toSingleSorted_inf]
      obtain ⟨η₁, hη₁, heq₁⟩ := ih₁ m rfl
      obtain ⟨η₂, hη₂, heq₂⟩ := ih₂ m rfl
      obtain ⟨η, hη, heq⟩ := exists_isExistential_inf hη₁ hη₂
      refine ⟨η, hη, fun M v xs ↦ ?_⟩
      rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf,
        heq₁.realize_bd_iff, heq₂.realize_bd_iff]
      simpa [BoundedFormula.realize_inf] using heq.realize_bd_iff (M := M) (v := v) (xs := xs)
    | sup _ _ ih₁ ih₂ =>
      intro m hΓ; subst hΓ
      rw [MSLanguage.MSBoundedFormula.toSingleSorted_sup]
      obtain ⟨η₁, hη₁, heq₁⟩ := ih₁ m rfl
      obtain ⟨η₂, hη₂, heq₂⟩ := ih₂ m rfl
      obtain ⟨η, hη, heq⟩ := exists_isExistential_sup hη₁ hη₂
      refine ⟨η, hη, fun M v xs ↦ ?_⟩
      rw [BoundedFormula.realize_iff, BoundedFormula.realize_sup,
        heq₁.realize_bd_iff, heq₂.realize_bd_iff]
      simpa [BoundedFormula.realize_sup] using heq.realize_bd_iff (M := M) (v := v) (xs := xs)
    | ex s _ ih =>
      intro m hΓ; subst hΓ; cases s
      rw [MSLanguage.MSBoundedFormula.toSingleSorted_ex]
      obtain ⟨η, hη, heq⟩ := ih (m + 1) rfl
      refine ⟨η.ex, hη.ex, fun M v xs ↦ ?_⟩
      rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex, BoundedFormula.realize_ex]
      exact exists_congr fun a ↦ heq.realize_bd_iff
  exact hgen hφ n rfl

private lemma msIsUniversalExistential_exists_singleSorted {α : Type*} {n : ℕ}
    {φ : (MSLanguage.ofSingleSorted L).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ())}
    (hφ : φ.IsUniversalExistential) :
    ∃ η : L.BoundedFormula α n, IsUniversalExistential η ∧ (φ.toSingleSorted ⇔[∅] η) := by
  have hgen : ∀ {Γ : List Unit}
      {ψ : (MSLanguage.ofSingleSorted L).MSBoundedFormula (fun _ : Unit ↦ α) Γ},
      ψ.IsUniversalExistential → ∀ (m : ℕ) (hΓ : Γ = List.replicate m ()),
        ∃ η : L.BoundedFormula α m, IsUniversalExistential η ∧
          ((hΓ ▸ ψ).toSingleSorted ⇔[∅] η) := by
    intro Γ ψ hψ
    induction hψ with
    | of_isExistential he =>
      intro m hΓ; subst hΓ
      obtain ⟨η, hη, heq⟩ := msIsExistential_exists_singleSorted (L := L) he
      exact ⟨η, .of_isExistential hη, heq⟩
    | bot =>
      intro m hΓ; subst hΓ
      rw [MSLanguage.MSBoundedFormula.toSingleSorted_bot]
      exact ⟨⊥, isUniversalExistential_bot, Theory.Iff.refl _⟩
    | top =>
      intro m hΓ; subst hΓ
      rw [MSLanguage.MSBoundedFormula.toSingleSorted_top]
      exact ⟨⊤, isUniversalExistential_top, Theory.Iff.refl _⟩
    | inf _ _ ih₁ ih₂ =>
      intro m hΓ; subst hΓ
      rw [MSLanguage.MSBoundedFormula.toSingleSorted_inf]
      obtain ⟨η₁, hη₁, heq₁⟩ := ih₁ m rfl
      obtain ⟨η₂, hη₂, heq₂⟩ := ih₂ m rfl
      obtain ⟨η, hη, heq⟩ := hη₁.exists_inf hη₂
      refine ⟨η, hη, fun M v xs ↦ ?_⟩
      rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf,
        heq₁.realize_bd_iff, heq₂.realize_bd_iff]
      simpa [BoundedFormula.realize_inf] using heq.realize_bd_iff (M := M) (v := v) (xs := xs)
    | sup _ _ ih₁ ih₂ =>
      intro m hΓ; subst hΓ
      rw [MSLanguage.MSBoundedFormula.toSingleSorted_sup]
      obtain ⟨η₁, hη₁, heq₁⟩ := ih₁ m rfl
      obtain ⟨η₂, hη₂, heq₂⟩ := ih₂ m rfl
      obtain ⟨η, hη, heq⟩ := hη₁.exists_sup hη₂
      refine ⟨η, hη, fun M v xs ↦ ?_⟩
      rw [BoundedFormula.realize_iff, BoundedFormula.realize_sup,
        heq₁.realize_bd_iff, heq₂.realize_bd_iff]
      simpa [BoundedFormula.realize_sup] using heq.realize_bd_iff (M := M) (v := v) (xs := xs)
    | all s _ ih =>
      intro m hΓ; subst hΓ; cases s
      rw [MSLanguage.MSBoundedFormula.toSingleSorted_all]
      obtain ⟨η, hη, heq⟩ := ih (m + 1) rfl
      refine ⟨η.all, hη.all, fun M v xs ↦ ?_⟩
      rw [BoundedFormula.realize_iff, BoundedFormula.realize_all, BoundedFormula.realize_all]
      exact forall_congr' fun a ↦ heq.realize_bd_iff
  exact hgen hφ n rfl

private structure SingleSortedCLSState (L : Language.{u, v})
    (T : (MSLanguage.ofSingleSorted L).MSTheory) where
  A : Unit → Type (max u v)
  B : Unit → Type (max u v)
  strA : (MSLanguage.ofSingleSorted L).MSStructure A
  strB : (MSLanguage.ofSingleSorted L).MSStructure B
  e : @MSLanguage.Embedding Unit (MSLanguage.ofSingleSorted L) A B strA strB
  modelsB : @MSLanguage.MSTheory.Models Unit (MSLanguage.ofSingleSorted L) B strB T
  aeA : ∀ φ : (MSLanguage.ofSingleSorted L).MSSentence, φ.IsUniversalExistential →
    MSLanguage.MSTheory.ModelsBoundedFormula T φ →
      @MSLanguage.MSSentence.Realize Unit (MSLanguage.ofSingleSorted L) A strA φ
  reflE : ∀ {Δ : List Unit} (ψ : (MSLanguage.ofSingleSorted L).MSFormula (MSLanguage.BVar Δ)),
    ψ.IsExistential → ∀ v : (∀ s, MSLanguage.BVar Δ s → A s),
      @MSLanguage.MSFormula.Realize Unit (MSLanguage.ofSingleSorted L) B strB _ ψ
          (fun s u ↦ e s (v s u)) →
        @MSLanguage.MSFormula.Realize Unit (MSLanguage.ofSingleSorted L) A strA _ ψ v

private lemma singleSortedCLSState_next
    {T : (MSLanguage.ofSingleSorted L).MSTheory} (P : SingleSortedCLSState L T) :
    ∃ (P' : SingleSortedCLSState L T)
      (j : @MSLanguage.ElementaryEmbedding Unit (MSLanguage.ofSingleSorted L) P.A P'.A
        P.strA P'.strA)
      (g : @MSLanguage.Embedding Unit (MSLanguage.ofSingleSorted L) P.B P'.A P.strB P'.strA),
      @MSLanguage.Embedding.comp Unit (MSLanguage.ofSingleSorted L) P.A P.B P'.A
          P.strA P.strB P'.strA g P.e =
        @MSLanguage.ElementaryEmbedding.toEmbedding Unit (MSLanguage.ofSingleSorted L)
          P.A P'.A P.strA P'.strA j := by
  obtain ⟨A₁, strA₁, j, g, hcomm⟩ :=
    @MSLanguage.exists_elementary_sandwich_step Unit (MSLanguage.ofSingleSorted L)
      P.A P.B P.strA P.strB P.e P.reflE
  have hae₁ : ∀ φ : (MSLanguage.ofSingleSorted L).MSSentence, φ.IsUniversalExistential →
      MSLanguage.MSTheory.ModelsBoundedFormula T φ →
        @MSLanguage.MSSentence.Realize Unit (MSLanguage.ofSingleSorted L) A₁ strA₁ φ :=
    fun φ hφ hmod ↦
      (@MSLanguage.ElementaryEmbedding.map_sentence Unit (MSLanguage.ofSingleSorted L)
        P.A A₁ P.strA strA₁ j φ).mp (P.aeA φ hφ hmod)
  obtain ⟨B₁, strB₁, e₁, hTB₁, hrefl₁⟩ :=
    @MSLanguage.exists_model_reflecting_existential Unit (MSLanguage.ofSingleSorted L)
      T A₁ strA₁ hae₁
  exact ⟨⟨A₁, B₁, strA₁, strB₁, e₁, hTB₁, hae₁, hrefl₁⟩, j, g, hcomm⟩

private lemma natLERec_eq_natChainEmbedding
    (G : ℕ → Type w) [∀ n, L.Structure (G n)]
    (f : ∀ n : ℕ, G n ↪[L] G (n + 1)) :
    let L' := MSLanguage.ofSingleSorted L
    let G' : ℕ → Unit → Type w := fun n _ ↦ G n
    let f' : ∀ n : ℕ, MSLanguage.Embedding L' (G' n) (G' (n + 1)) :=
      fun n ↦ MSLanguage.Embedding.equivSingleSorted.symm (f n)
    ∀ (m n : ℕ) (h : m ≤ n) (x : G m),
      DirectedSystem.natLERec f m n h x = MSLanguage.natChainEmbedding f' m n h () x := by
  intro L' G' f' m n h
  induction h with
  | refl =>
    intro x
    have h1 : DirectedSystem.natLERec f m m le_rfl x = x :=
      DirectedSystem.map_self
        (f := fun a b hab ↦ (DirectedSystem.natLERec f a b hab : G a → G b)) x
    rw [h1, MSLanguage.natChainEmbedding_refl]
    rfl
  | @step k hmk ih =>
    intro x
    have h1 : DirectedSystem.natLERec f m (k + 1) (Nat.le_succ_of_le hmk) x =
        f k (DirectedSystem.natLERec f m k hmk x) := by
      simp only [DirectedSystem.coe_natLERec]
      exact Nat.leRecOn_succ hmk x
    rw [h1, ih x, MSLanguage.natChainEmbedding_succ]
    rfl

private noncomputable def directLimitEquivMSDirectLimitNat
    (G : ℕ → Type w) [∀ n, L.Structure (G n)]
    (f : ∀ n : ℕ, G n ↪[L] G (n + 1)) :
    let L' := MSLanguage.ofSingleSorted L
    let G' : ℕ → Unit → Type w := fun n _ ↦ G n
    let f' : ∀ n : ℕ, MSLanguage.Embedding L' (G' n) (G' (n + 1)) :=
      fun n ↦ MSLanguage.Embedding.equivSingleSorted.symm (f n)
    let hf' := MSLanguage.isMSDirectedSystem_natChainEmbedding f'
    let D := MSLanguage.MSDirectLimit G' (MSLanguage.natChainEmbedding f') hf'
    let instD : L.Structure (D ()) := unitSingleStructure D inferInstance
    @Language.Equiv L (Language.DirectLimit G (DirectedSystem.natLERec f)) (D ())
      inferInstance instD := by
  intro L' G' f' hf' D instD
  let _ : L.Structure (D ()) := instD
  let eD := msUnitEquivConst (L := L) D inferInstance
  let ofMS : ∀ n, G n ↪[L] D () := fun n ↦
    MSLanguage.Embedding.equivSingleSorted
      (eD.toEmbedding.comp (MSLanguage.MSDirectLimit.of hf' n))
  let toMS : Language.DirectLimit G (DirectedSystem.natLERec f) ↪[L] D () :=
    Language.DirectLimit.lift L ℕ G (DirectedSystem.natLERec f) ofMS fun m n hmn x ↦ by
      rw [natLERec_eq_natChainEmbedding G f m n hmn x]
      change MSLanguage.MSDirectLimit.ofStage hf' n ()
          (MSLanguage.natChainEmbedding f' m n hmn () x) =
        MSLanguage.MSDirectLimit.ofStage hf' m () x
      exact MSLanguage.MSDirectLimit.ofStage_map hf' hmn () x
  let fromMS_ms : MSLanguage.Embedding L' D
      (fun _ : Unit ↦ Language.DirectLimit G (DirectedSystem.natLERec f)) :=
    MSLanguage.MSDirectLimit.lift hf'
      (fun n ↦ MSLanguage.Embedding.equivSingleSorted.symm
        (Language.DirectLimit.of L ℕ G (DirectedSystem.natLERec f) n))
      (fun m n hmn s x ↦ by
        cases s
        change Language.DirectLimit.of L ℕ G (DirectedSystem.natLERec f) n
            (MSLanguage.natChainEmbedding f' m n hmn () x) =
          Language.DirectLimit.of L ℕ G (DirectedSystem.natLERec f) m x
        rw [← natLERec_eq_natChainEmbedding G f m n hmn x]
        exact Language.DirectLimit.of_f (hij := hmn))
  refine
    { toFun := toMS
      invFun := fromMS_ms ()
      left_inv := fun z ↦ by
        obtain ⟨n, x, rfl⟩ := Language.DirectLimit.exists_of z
        change fromMS_ms ()
          (toMS (Language.DirectLimit.of L ℕ G (DirectedSystem.natLERec f) n x)) = _
        rw [Language.DirectLimit.lift_of]
        change fromMS_ms () (MSLanguage.MSDirectLimit.of hf' n () x) = _
        exact MSLanguage.MSDirectLimit.lift_of_apply hf' _ _ n () x
      right_inv := fun z ↦ by
        obtain ⟨n, x, rfl⟩ := MSLanguage.MSDirectLimit.exists_ofStage hf' () z
        change toMS (fromMS_ms () (MSLanguage.MSDirectLimit.of hf' n () x)) = _
        rw [MSLanguage.MSDirectLimit.lift_of_apply hf']
        exact Language.DirectLimit.lift_of (L := L) (ι := ℕ) (G := G)
          (f := DirectedSystem.natLERec f) (g := ofMS) _ x
      map_fun' := toMS.map_fun'
      map_rel' := toMS.map_rel' }

private lemma msModels_iff_singleSorted_symm (T : L.Theory) (M : Type w) [L.Structure M] :
    MSLanguage.MSTheory.Models (fun _ : Unit ↦ M) (MSLanguage.MSTheory.equivSingleSorted.symm T) ↔
      M ⊨ T := by
  have h := MSLanguage.MSTheory.models_equivSingleSorted (L₀ := L) (M := M)
    (MSLanguage.MSTheory.equivSingleSorted.symm T)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private lemma realize_sentence_iff_of_emptyIff {φ ψ : L.Sentence} (h : φ ⇔[∅] ψ)
    (M : Type w) [L.Structure M] [Nonempty M] :
    M ⊨ φ ↔ M ⊨ ψ := by
  have hbd := h.realize_bd_iff (M := M) (v := (default : Empty → M)) (xs := (default : Fin 0 → M))
  exact hbd

/-- If a theory `T : L.Theory` is closed under colimits of `ℕ`-chains of nonempty models, then
`T` is inductive (`IsInductive T`). -/
theorem IsNatChainClosed.isInductive {T : L.Theory} (hnat : IsNatChainClosed T) :
    IsInductive T := by
  classical
  let L' := MSLanguage.ofSingleSorted L
  let T_ne : L.Theory := insert (existsSelfEqSentence L) T
  let T_ms : L'.MSTheory := MSLanguage.MSTheory.equivSingleSorted.symm T_ne
  have hconv : ∀ (φ : L'.MSSentence), φ.IsUniversalExistential →
      ∃ η : L.Sentence, IsUniversalExistential η ∧ (φ.toSingleSorted ⇔[∅] η) :=
    fun φ hφ ↦ msIsUniversalExistential_exists_singleSorted (L := L) (n := 0) hφ
  let T₀ : L.Theory :=
    { η : L.Sentence | ∃ (φ : L'.MSSentence) (hφ : φ.IsUniversalExistential),
        MSLanguage.MSTheory.ModelsBoundedFormula T_ms φ ∧
        η = Classical.choose (hconv φ hφ) }
  refine ⟨T₀, fun η ⟨φ, hφ, _, hη⟩ ↦ hη ▸ (Classical.choose_spec (hconv φ hφ)).1,
    fun M₀ instM₀ hneM₀ ↦ ⟨fun hM₀ ↦ ?_, fun hM₀_T₀ ↦ ?_⟩⟩
  · rw [Theory.model_iff]
    intro η ⟨φ, hφ, hmod, hη⟩
    have hM₀_ne : M₀ ⊨ T_ne := by
      rw [Theory.model_iff]
      intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψT
      · exact (realize_existsSelfEqSentence_iff M₀).mpr hneM₀
      · exact (Theory.model_iff T).mp hM₀ ψ hψT
    have hM₀_ms : MSLanguage.MSTheory.Models (fun _ : Unit ↦ M₀) T_ms :=
      (msModels_iff_singleSorted_symm T_ne M₀).mpr hM₀_ne
    have hφ_M₀ : MSLanguage.MSSentence.Realize (fun _ : Unit ↦ M₀) φ :=
      hmod (fun _ ↦ M₀) hM₀_ms (fun _ ↦ Empty.elim) MSLanguage.BVar.elimNil
    have hφ_s : M₀ ⊨ φ.toSingleSorted :=
      (MSLanguage.MSSentence.realize_equivSingleSorted (M := M₀) φ).mpr hφ_M₀
    have heq := realize_sentence_iff_of_emptyIff (Classical.choose_spec (hconv φ hφ)).2 M₀
    exact hη ▸ heq.mp hφ_s
  · have hae₀ : ∀ φ : L'.MSSentence, φ.IsUniversalExistential →
        MSLanguage.MSTheory.ModelsBoundedFormula T_ms φ →
          MSLanguage.MSSentence.Realize (fun _ : Unit ↦ M₀) φ := by
      intro φ hφ hmod
      have hη_mem : Classical.choose (hconv φ hφ) ∈ T₀ := ⟨φ, hφ, hmod, rfl⟩
      have hη_M₀ : M₀ ⊨ Classical.choose (hconv φ hφ) := (Theory.model_iff T₀).mp hM₀_T₀ _ hη_mem
      have heq := realize_sentence_iff_of_emptyIff (Classical.choose_spec (hconv φ hφ)).2 M₀
      exact (MSLanguage.MSSentence.realize_equivSingleSorted (M := M₀) φ).mp (heq.mpr hη_M₀)
    let A₀ : Unit → Type (max u v) := fun _ ↦ M₀
    let strA₀ : L'.MSStructure A₀ := MSLanguage.MSStructure.ofSingleSorted instM₀
    obtain ⟨B₀, strB₀, e₀, hTB₀, hrefl₀⟩ :=
      @MSLanguage.exists_model_reflecting_existential Unit L' T_ms A₀ strA₀ hae₀
    let P₀ : SingleSortedCLSState L T_ms := ⟨A₀, B₀, strA₀, strB₀, e₀, hTB₀, hae₀, hrefl₀⟩
    choose nextState nextJ nextG hnextComm using
      fun P : SingleSortedCLSState L T_ms ↦ singleSortedCLSState_next (L := L) P
    let st : ℕ → SingleSortedCLSState L T_ms := fun n ↦ Nat.rec P₀ (fun _ Q ↦ nextState Q) n
    let carA : ℕ → Unit → Type (max u v) := fun n ↦ (st n).A
    let carB : ℕ → Unit → Type (max u v) := fun n ↦ (st n).B
    let strA_n : ∀ n, L'.MSStructure (carA n) := fun n ↦ (st n).strA
    let strB_n : ∀ n, L'.MSStructure (carB n) := fun n ↦ (st n).strB
    let _ : ∀ n, L'.MSStructure (carA n) := strA_n
    let _ : ∀ n, L'.MSStructure (carB n) := strB_n
    let e_n : ∀ n, @MSLanguage.Embedding Unit L' (carA n) (carB n) (strA_n n) (strB_n n) :=
      fun n ↦ (st n).e
    let g_n : ∀ n, @MSLanguage.Embedding Unit L' (carB n) (carA (n + 1))
        (strB_n n) (strA_n (n + 1)) := fun n ↦ nextG (st n)
    let j_n : ∀ n, @MSLanguage.ElementaryEmbedding Unit L' (carA n) (carA (n + 1))
        (strA_n n) (strA_n (n + 1)) := fun n ↦ nextJ (st n)
    let fA : ∀ n, @MSLanguage.Embedding Unit L' (carA n) (carA (n + 1))
        (strA_n n) (strA_n (n + 1)) :=
      fun n ↦ @MSLanguage.ElementaryEmbedding.toEmbedding Unit L' _ _
        (strA_n n) (strA_n (n + 1)) (j_n n)
    let fB : ∀ n, @MSLanguage.Embedding Unit L' (carB n) (carB (n + 1))
        (strB_n n) (strB_n (n + 1)) :=
      fun n ↦ @MSLanguage.Embedding.comp Unit L' _ _ _
        (strB_n n) (strA_n (n + 1)) (strB_n (n + 1)) (e_n (n + 1)) (g_n n)
    have hA_comm : ∀ n,
        @MSLanguage.Embedding.comp Unit L' _ _ _ (strA_n n) (strB_n n) (strA_n (n + 1))
          (g_n n) (e_n n) = fA n := fun n ↦ hnextComm (st n)
    have hB_comm : ∀ n,
        @MSLanguage.Embedding.comp Unit L' _ _ _ (strB_n n) (strA_n (n + 1)) (strB_n (n + 1))
          (e_n (n + 1)) (g_n n) = fB n := fun _ ↦ rfl
    let hfA := MSLanguage.isMSDirectedSystem_natChainEmbedding fA
    let hfB := MSLanguage.isMSDirectedSystem_natChainEmbedding fB
    let isoLim := MSLanguage.MSDirectLimit.intertwinedNatChainEquiv e_n g_n hA_comm hB_comm
    let Gs : ℕ → Type (max u v) := fun n ↦ carB n ()
    let instGs : ∀ n, L.Structure (Gs n) := fun n ↦ unitSingleStructure (carB n) (strB_n n)
    let _ : ∀ n, L.Structure (Gs n) := instGs
    have hGs_ne_T : ∀ n, Gs n ⊨ T_ne := by
      intro n
      let eB := msUnitEquivConst (L := L) (carB n) (strB_n n)
      have hmodB : @MSLanguage.MSTheory.Models Unit L' (fun _ : Unit ↦ Gs n)
          (@MSLanguage.MSStructure.ofSingleSorted L (Gs n) (instGs n)) T_ms :=
        fun φ hφ ↦ (@MSLanguage.Equiv.realize_sentence Unit L' (carB n) (fun _ ↦ Gs n)
          (strB_n n) (@MSLanguage.MSStructure.ofSingleSorted L (Gs n) (instGs n)) eB φ).mp
          ((st n).modelsB φ hφ)
      exact (msModels_iff_singleSorted_symm T_ne (Gs n)).mp hmodB
    have hGs_ne : ∀ n, Nonempty (Gs n) := fun n ↦
      (realize_existsSelfEqSentence_iff (Gs n)).mp
        ((Theory.model_iff T_ne).mp (hGs_ne_T n) _ (Set.mem_insert _ _))
    have hGs_T : ∀ n, Gs n ⊨ T := fun n ↦ by
      rw [Theory.model_iff]
      intro ψ hψ
      exact (Theory.model_iff T_ne).mp (hGs_ne_T n) ψ (Set.mem_insert_of_mem _ hψ)
    let _ : ∀ n, Nonempty (Gs n) := hGs_ne
    let fs : ∀ n, @Language.Embedding L (Gs n) (Gs (n + 1)) (instGs n) (instGs (n + 1)) :=
      fun n ↦
        let _ : L.Structure (Gs n) := instGs n
        let _ : L.Structure (Gs (n + 1)) := instGs (n + 1)
        let _ : L'.MSStructure (carB n) := strB_n n
        let _ : L'.MSStructure (carB (n + 1)) := strB_n (n + 1)
        MSLanguage.Embedding.equivSingleSorted
          (((@MSLanguage.Equiv.toEmbedding Unit L' (carB (n + 1)) (fun _ ↦ Gs (n + 1))
              (strB_n (n + 1))
              (@MSLanguage.MSStructure.ofSingleSorted L (Gs (n + 1)) (instGs (n + 1)))
              (msUnitEquivConst (L := L) (carB (n + 1)) (strB_n (n + 1)))).comp (fB n)).comp
            (@MSLanguage.Equiv.toEmbedding Unit L' (fun _ ↦ Gs n) (carB n)
              (@MSLanguage.MSStructure.ofSingleSorted L (Gs n) (instGs n)) (strB_n n)
              (msUnitEquivConst (L := L) (carB n) (strB_n n)).symm))
    have hmod_limS : Language.DirectLimit Gs (DirectedSystem.natLERec fs) ⊨ T := hnat Gs fs hGs_T
    have hne_limS : Nonempty (Language.DirectLimit Gs (DirectedSystem.natLERec fs)) :=
      ⟨Language.DirectLimit.of L ℕ Gs (DirectedSystem.natLERec fs) 0
        (@Classical.arbitrary (Gs 0) (hGs_ne 0))⟩
    have hmod_limS_ne : Language.DirectLimit Gs (DirectedSystem.natLERec fs) ⊨ T_ne := by
      rw [Theory.model_iff]
      intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψT
      · exact (realize_existsSelfEqSentence_iff _).mpr hne_limS
      · exact (Theory.model_iff T).mp hmod_limS ψ hψT
    let fs' : ∀ n, @MSLanguage.Embedding Unit L' (fun _ : Unit ↦ Gs n) (fun _ : Unit ↦ Gs (n + 1))
        (@MSLanguage.MSStructure.ofSingleSorted L (Gs n) (instGs n))
        (@MSLanguage.MSStructure.ofSingleSorted L (Gs (n + 1)) (instGs (n + 1))) :=
      fun n ↦
        let _ : L.Structure (Gs n) := instGs n
        let _ : L.Structure (Gs (n + 1)) := instGs (n + 1)
        MSLanguage.Embedding.equivSingleSorted.symm (fs n)
    let Gs' : ℕ → Unit → Type (max u v) := fun n _ ↦ Gs n
    let hfs' := MSLanguage.isMSDirectedSystem_natChainEmbedding (G := Gs') fs'
    let isoDL := directLimitEquivMSDirectLimitNat Gs fs
    have hmod_DGs : MSLanguage.MSTheory.Models
        (MSLanguage.MSDirectLimit Gs' (MSLanguage.natChainEmbedding fs') hfs') T_ms := by
      let DGs := MSLanguage.MSDirectLimit Gs' (MSLanguage.natChainEmbedding fs') hfs'
      let instDGs : L.Structure (DGs ()) := unitSingleStructure DGs inferInstance
      let _ : L.Structure (DGs ()) := instDGs
      have hD_ne : DGs () ⊨ T_ne :=
        (isoDL.toElementaryEmbedding.theory_model_iff T_ne).mp hmod_limS_ne
      have hD_ms : MSLanguage.MSTheory.Models (fun _ : Unit ↦ DGs ()) T_ms :=
        (msModels_iff_singleSorted_symm T_ne (DGs ())).mpr hD_ne
      let eD := msUnitEquivConst (L := L) DGs inferInstance
      exact fun φ hφ ↦ (eD.realize_sentence φ).mpr (hD_ms φ hφ)
    have hstep_comm : ∀ m n (hmn : m ≤ n) s (x : carB m s),
        msUnitEquivConst (L := L) (carB n) (strB_n n) s
            (MSLanguage.natChainEmbedding fB m n hmn s x) =
          MSLanguage.natChainEmbedding fs' m n hmn s
            (msUnitEquivConst (L := L) (carB m) (strB_n m) s x) := by
      intro m n hmn
      induction hmn with
      | refl =>
        intro s x
        rw [MSLanguage.natChainEmbedding_refl, MSLanguage.natChainEmbedding_refl]
        rfl
      | @step k hmk ih =>
        intro s x
        cases s
        rw [MSLanguage.natChainEmbedding_succ, MSLanguage.natChainEmbedding_succ]
        change msUnitEquivConst (L := L) (carB (k + 1)) (strB_n (k + 1)) ()
            (fB k () (MSLanguage.natChainEmbedding fB m k hmk () x)) =
          fs' k () (MSLanguage.natChainEmbedding fs' m k hmk ()
            (msUnitEquivConst (L := L) (carB m) (strB_n m) () x))
        rw [← ih () x]
        rfl
    let toDGs : MSLanguage.Embedding L'
        (MSLanguage.MSDirectLimit carB (MSLanguage.natChainEmbedding fB) hfB)
        (MSLanguage.MSDirectLimit Gs' (MSLanguage.natChainEmbedding fs') hfs') :=
      MSLanguage.MSDirectLimit.lift hfB
        (fun n ↦ (MSLanguage.MSDirectLimit.of hfs' n).comp
          (msUnitEquivConst (L := L) (carB n) (strB_n n)).toEmbedding)
        (fun m n hmn s x ↦ by
          change MSLanguage.MSDirectLimit.of hfs' n s
              (msUnitEquivConst (L := L) (carB n) (strB_n n) s
                (MSLanguage.natChainEmbedding fB m n hmn s x)) =
            MSLanguage.MSDirectLimit.of hfs' m s
              (msUnitEquivConst (L := L) (carB m) (strB_n m) s x)
          rw [hstep_comm m n hmn s x]
          exact MSLanguage.MSDirectLimit.ofStage_map hfs' hmn s _)
    let fromDGs : MSLanguage.Embedding L'
        (MSLanguage.MSDirectLimit Gs' (MSLanguage.natChainEmbedding fs') hfs')
        (MSLanguage.MSDirectLimit carB (MSLanguage.natChainEmbedding fB) hfB) :=
      MSLanguage.MSDirectLimit.lift hfs'
        (fun n ↦ (MSLanguage.MSDirectLimit.of hfB n).comp
          (msUnitEquivConst (L := L) (carB n) (strB_n n)).symm.toEmbedding)
        (fun m n hmn s x ↦ by
          cases s
          have hinv := congrArg
            (fun y ↦ (msUnitEquivConst (L := L) (carB n) (strB_n n)).symm () y)
            (hstep_comm m n hmn ()
              ((msUnitEquivConst (L := L) (carB m) (strB_n m)).symm () x))
          have hsimp : (msUnitEquivConst (L := L) (carB n) (strB_n n)).symm ()
              (MSLanguage.natChainEmbedding fs' m n hmn () x) =
            MSLanguage.natChainEmbedding fB m n hmn ()
              ((msUnitEquivConst (L := L) (carB m) (strB_n m)).symm () x) := by
            simpa using hinv.symm
          change MSLanguage.MSDirectLimit.of hfB n ()
              ((msUnitEquivConst (L := L) (carB n) (strB_n n)).symm ()
                (MSLanguage.natChainEmbedding fs' m n hmn () x)) = _
          rw [hsimp]
          exact MSLanguage.MSDirectLimit.ofStage_map hfB hmn () _)
    let isoB : MSLanguage.Equiv L'
        (MSLanguage.MSDirectLimit carB (MSLanguage.natChainEmbedding fB) hfB)
        (MSLanguage.MSDirectLimit Gs' (MSLanguage.natChainEmbedding fs') hfs') :=
      { toEquiv := fun s ↦
          { toFun := toDGs s
            invFun := fromDGs s
            left_inv := fun z ↦ by
              obtain ⟨n, y, rfl⟩ := MSLanguage.MSDirectLimit.exists_ofStage hfB s z
              cases s
              change fromDGs () (toDGs () (MSLanguage.MSDirectLimit.of hfB n () y)) = _
              rw [MSLanguage.MSDirectLimit.lift_of_apply]
              change fromDGs () (MSLanguage.MSDirectLimit.of hfs' n () _) = _
              rw [MSLanguage.MSDirectLimit.lift_of_apply]
              rfl
            right_inv := fun z ↦ by
              obtain ⟨n, y, rfl⟩ := MSLanguage.MSDirectLimit.exists_ofStage hfs' s z
              cases s
              change toDGs () (fromDGs () (MSLanguage.MSDirectLimit.of hfs' n () y)) = _
              rw [MSLanguage.MSDirectLimit.lift_of_apply]
              change toDGs () (MSLanguage.MSDirectLimit.of hfB n () _) = _
              rw [MSLanguage.MSDirectLimit.lift_of_apply]
              rfl }
        map_fun' := toDGs.map_fun'
        map_rel' := toDGs.map_rel' }
    have hmod_limB : MSLanguage.MSTheory.Models
        (MSLanguage.MSDirectLimit carB (MSLanguage.natChainEmbedding fB) hfB) T_ms :=
      fun φ hφ ↦ (isoB.realize_sentence φ).mpr (hmod_DGs φ hφ)
    have hmod_limA : MSLanguage.MSTheory.Models
        (MSLanguage.MSDirectLimit carA (MSLanguage.natChainEmbedding fA) hfA) T_ms :=
      fun φ hφ ↦ (isoLim.realize_sentence φ).mpr (hmod_limB φ hφ)
    have helem_fA : ∀ m n (hmn : m ≤ n) {Δ : List Unit} (φ : L'.MSFormula (MSLanguage.BVar Δ))
        (v : ∀ s, MSLanguage.BVar Δ s → carA m s),
        φ.Realize (fun s u ↦ MSLanguage.natChainEmbedding fA m n hmn s (v s u)) ↔
          φ.Realize v := by
      intro m n hmn
      induction hmn with
      | refl => intro Δ φ v; simp
      | @step k hmk ih =>
        intro Δ φ v
        let _ : L'.MSStructure (carA (k + 1)) := strA_n (k + 1)
        have hstep_elem := (j_n k).map_formula' φ
          (fun s u ↦ MSLanguage.natChainEmbedding fA m k hmk s (v s u))
        have heq_fn :
            (fun s u ↦ MSLanguage.natChainEmbedding fA m (k + 1) (Nat.le_succ_of_le hmk) s
              (v s u)) =
            fun s u ↦ j_n k s (MSLanguage.natChainEmbedding fA m k hmk s (v s u)) := by
          funext s u
          rw [MSLanguage.natChainEmbedding_succ fA hmk]
          rfl
        rw [heq_fn]
        exact hstep_elem.trans (ih φ v)
    let elem0 : MSLanguage.ElementaryEmbedding L' A₀
        (MSLanguage.MSDirectLimit carA (MSLanguage.natChainEmbedding fA) hfA) :=
      MSLanguage.MSDirectLimit.ofElementary hfA helem_fA 0
    have hA₀_ms : MSLanguage.MSTheory.Models A₀ T_ms :=
      fun φ hφ ↦ (elem0.map_sentence φ).mpr (hmod_limA φ hφ)
    have hM₀_ne : M₀ ⊨ T_ne := (msModels_iff_singleSorted_symm T_ne M₀).mp hA₀_ms
    rw [Theory.model_iff]
    intro ψ hψ
    exact (Theory.model_iff T_ne).mp hM₀_ne ψ (Set.mem_insert_of_mem _ hψ)

/-- **Chang–Łoś–Suszko Theorem**: a single-sorted first-order theory `T : L.Theory` is
$\forall\exists$-axiomatizable (`IsInductive T`) if and only if its class of nonempty models is
closed under directed colimits (`Language.DirectLimit`) of `L`-embeddings. -/
theorem changLosSuszko_universalAxiomatizable_iff {T : L.Theory} :
    IsInductive T ↔ IsDirectedColimitClosed T :=
  ⟨IsInductive.isDirectedColimitClosed, fun h ↦ h.isNatChainClosed.isInductive⟩

/-- **Chang–Łoś–Suszko Three-Way Equivalence**: for every single-sorted theory `T : L.Theory`,
the following are equivalent:
1. `T` is $\forall\exists$-axiomatizable (`IsInductive T`);
2. the nonempty models of `T` are closed under directed colimits of embeddings
   (`IsDirectedColimitClosed T`);
3. the nonempty models of `T` are closed under `ℕ`-chains of embeddings (`IsNatChainClosed T`). -/
theorem changLosSuszko_inductive_tfae (T : L.Theory) :
    List.TFAE [IsInductive T, IsDirectedColimitClosed T, IsNatChainClosed T] := by
  tfae_have 1 → 2 := IsInductive.isDirectedColimitClosed
  tfae_have 2 → 3 := IsDirectedColimitClosed.isNatChainClosed
  tfae_have 3 → 1 := IsNatChainClosed.isInductive
  tfae_finish

end ChangLosSuszko


/-! ## 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The universal-existential sentence `∀ x, ∃ y, y ≠ x` in `Language.empty`. -/
@[expose] def nontrivialSentence : Language.empty.Sentence :=
  (∼(Term.var (Sum.inr (1 : Fin 2)) =' Term.var (Sum.inr (0 : Fin 2)))).ex.all

/-- **Non-Vacuity and Separation Witness (Inductive vs. Universal Theories)**: in
`Language.empty`, the singleton theory `{∀ x, ∃ y, y ≠ x}` is strictly `∀∃` (`IsInductive`),
satisfiable by `ℕ`, closed under directed colimits and `ℕ`-chains, and NOT universally
axiomatizable (since `PUnit` embeds into `ℕ` yet fails the sentence). -/
theorem exists_inductive_theory_witness :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    let T : Language.empty.Theory := {nontrivialSentence}
    IsUniversalExistential nontrivialSentence ∧
      IsInductive T ∧
      IsDirectedColimitClosed T ∧
      IsNatChainClosed T ∧
      (ℕ ⊨ T) ∧
      ¬ ∃ T' : Language.empty.Theory, T'.IsUniversal ∧
        ∀ (M : Type) [Language.empty.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T' := by
  intro _ T
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let _ : Language.empty.Structure PUnit := Language.emptyStructure
  have hAE : IsUniversalExistential nontrivialSentence :=
    .all (.of_isExistential (.ex (.of_isQF (BoundedFormula.IsQF.not
      (BoundedFormula.IsAtomic.equal _ _).isQF))))
  have hInd : IsInductive T :=
    ⟨T, fun φ hφ ↦ by rcases Set.mem_singleton_iff.mp hφ with rfl; exact hAE,
      fun _ _ _ ↦ Iff.rfl⟩
  have hDC : IsDirectedColimitClosed T := hInd.isDirectedColimitClosed
  have hNC : IsNatChainClosed T := hDC.isNatChainClosed
  have hNat : ℕ ⊨ T := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases Set.mem_singleton_iff.mp hφ with rfl
    simp only [nontrivialSentence, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
    intro a
    exact ⟨a + 1, Nat.succ_ne_self a⟩
  refine ⟨hAE, hInd, hDC, hNC, hNat, fun ⟨T', hT', hiff⟩ ↦ ?_⟩
  have hEmb : PUnit ↪[Language.empty] ℕ :=
    { toFun := fun _ ↦ 0
      inj' := fun _ _ _ ↦ rfl
      map_fun' := fun f ↦ f.elim
      map_rel' := fun r ↦ r.elim }
  have hNatT' : ℕ ⊨ T' := (hiff ℕ).mp hNat
  have hUnitT' : PUnit ⊨ T' := hT'.models_of_embedding hEmb
  have hUnitT : PUnit ⊨ T := (hiff PUnit).mpr hUnitT'
  have hphi := (Theory.model_iff T).mp hUnitT _ (Set.mem_singleton nontrivialSentence)
  simp only [nontrivialSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at hphi
  obtain ⟨y, hy⟩ := hphi PUnit.unit
  exact hy trivial

/-- **Negative Sharpness Witness (`∃∀` Sentence Failing `ℕ`-Chain Preservation)**: there exist a
first-order language `L` (namely `Language.order`) and a strictly `∃∀` sentence `φ` (namely
`∃ x, ∀ y, y ≤ x`) realized in every stage of a nontrivial `ℕ`-chain of `L`-embeddings yet
failing in their `Language.DirectLimit`; hence `{φ}` is neither `IsNatChainClosed` nor
`IsInductive`. -/
theorem exists_ea_sentence_not_preserved_under_natChain :
    ∃ (L : Language.{0, 0}) (φ : L.Sentence),
      (∃ ψ : L.BoundedFormula Empty 2, ψ.IsQF ∧ φ = ψ.all.ex) ∧
      (∃ (G : ℕ → Type) (_ : ∀ n, L.Structure (G n)) (_ : ∀ n, Nontrivial (G n))
          (f : ∀ n : ℕ, G n ↪[L] G (n + 1)),
        (∀ n, G n ⊨ φ) ∧ ¬ Language.DirectLimit G (DirectedSystem.natLERec f) ⊨ φ) ∧
      ¬ IsNatChainClosed ({φ} : L.Theory) ∧ ¬ IsInductive ({φ} : L.Theory) := by
  let ψ : Language.order.BoundedFormula Empty 2 :=
    (Term.var (Sum.inr (1 : Fin 2))).le (Term.var (Sum.inr (0 : Fin 2)))
  let φ : Language.order.Sentence := ψ.all.ex
  let G : ℕ → Type := fun n ↦ Fin (n + 2)
  let instG : ∀ n, Language.order.Structure (G n) := fun n ↦ Language.orderStructure (G n)
  let _ : ∀ n, Language.order.Structure (G n) := instG
  let f : ∀ n : ℕ, G n ↪[Language.order] G (n + 1) := fun n ↦
    { toFun := Fin.castSucc
      inj' := Fin.castSucc_injective (n + 2)
      map_fun' := fun fn ↦ fn.elim
      map_rel' := by
        intro k r x
        cases r
        exact Fin.castSucc_le_castSucc_iff (a := x 0) (b := x 1) }
  have hstages : ∀ n : ℕ, G n ⊨ φ := by
    intro n
    simp only [φ, ψ, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex, BoundedFormula.realize_all]
    exact ⟨Fin.last (n + 1), fun y ↦ Fin.le_last y⟩
  have hnotLim : ¬ Language.DirectLimit G (DirectedSystem.natLERec f) ⊨ φ := by
    intro hmax
    simp only [φ, ψ, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex, BoundedFormula.realize_all,
      Term.le, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr] at hmax
    obtain ⟨z, hz⟩ := hmax
    obtain ⟨n, x, rfl⟩ := Language.DirectLimit.exists_of z
    have hle := hz (Language.DirectLimit.of Language.order ℕ G (DirectedSystem.natLERec f)
      (n + 1) (Fin.last (n + 2)))
    have hstep :
        Language.DirectLimit.of Language.order ℕ G (DirectedSystem.natLERec f) n x =
          Language.DirectLimit.of Language.order ℕ G (DirectedSystem.natLERec f) (n + 1)
            (f n x) := by
      have hf1 : DirectedSystem.natLERec f n (n + 1) (Nat.le_succ n) x = f n x := by
        simp only [DirectedSystem.coe_natLERec]
        rw [Nat.leRecOn_succ (le_refl n), Nat.leRecOn_self]
      rw [← hf1]
      exact (Language.DirectLimit.of_f (hij := Nat.le_succ n)).symm
    rw [hstep] at hle
    have hrel :=
      (Language.DirectLimit.of Language.order ℕ G (DirectedSystem.natLERec f) (n + 1)).map_rel
        leSymb ![Fin.last (n + 2), f n x]
    have hfin : (Fin.last (n + 2) : Fin (n + 3)) ≤ Fin.castSucc x := by
      have h1 : Structure.RelMap (L := Language.order) leSymb
          (Language.DirectLimit.of Language.order ℕ G (DirectedSystem.natLERec f) (n + 1) ∘
            ![Fin.last (n + 2), f n x]) := by
        have htuple :
            ![Language.DirectLimit.of Language.order ℕ G (DirectedSystem.natLERec f) (n + 1)
                (Fin.last (n + 2)),
              Language.DirectLimit.of Language.order ℕ G (DirectedSystem.natLERec f) (n + 1)
                (f n x)] =
              Language.DirectLimit.of Language.order ℕ G (DirectedSystem.natLERec f) (n + 1) ∘
                ![Fin.last (n + 2), f n x] := by
          ext i; fin_cases i <;> rfl
        have hle' : Structure.RelMap (L := Language.order) leSymb
            ![Language.DirectLimit.of Language.order ℕ G (DirectedSystem.natLERec f) (n + 1)
                (Fin.last (n + 2)),
              Language.DirectLimit.of Language.order ℕ G (DirectedSystem.natLERec f) (n + 1)
                (f n x)] := hle
        exact htuple ▸ hle'
      exact hrel.mp h1
    have hlt : x.val < n + 2 := x.isLt
    have hge : n + 2 ≤ x.val := hfin
    omega
  have hnotNC : ¬ IsNatChainClosed ({φ} : Language.order.Theory) := by
    intro hnc
    have hlim :
        Language.DirectLimit G (DirectedSystem.natLERec f) ⊨ ({φ} : Language.order.Theory) :=
      hnc G f fun n ↦ by
        rw [Theory.model_iff]
        intro χ hχ
        rcases Set.mem_singleton_iff.mp hχ with rfl
        exact hstages n
    exact hnotLim
      ((Theory.model_iff ({φ} : Language.order.Theory)).mp hlim φ (Set.mem_singleton φ))
  refine ⟨Language.order, φ, ⟨ψ, Relations.isQF _ _, rfl⟩,
    ⟨G, instG, fun _ ↦ inferInstance, f, hstages, hnotLim⟩,
    hnotNC, fun hInd ↦ hnotNC hInd.isDirectedColimitClosed.isNatChainClosed⟩

end Witnesses

end ModelTheory.SubstructureSkolemQuotient
