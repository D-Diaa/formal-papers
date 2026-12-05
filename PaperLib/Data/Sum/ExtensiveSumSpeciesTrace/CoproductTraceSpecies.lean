module

public import Mathlib.Data.PFun
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.PowerSeries.Exp
public import PaperLib.CategoryTheory.Operad.SyntaxTree

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Use

/-!
# Coproduct Traced Feedback and Combinatorial Species

Develops two complementary structures using standard Lean axioms:
1. **JSV coproduct feedback trace (`PFun.fix`)**: `coproductTrace`, `coproductTotalTrace`, sum
   combinators, all six JSV axioms (`coproduct_joyalTrace_yankingVanishing`), well-founded
   termination, and `Bool ⊕ Fin 2` witnesses.
2. **Joyal finite combinatorial species (`FiniteLabelSpecies`)**: `transport`, `card`,
   constructors, `SpeciesEquiv`, bidirectional bridge to coordinate-free
   `CategoryTheory.Species` (`PaperLib.CategoryTheory.Operad.SyntaxTree`), Leibniz rule
   `speciesDerivMulEquiv`, `speciesEgf` homomorphism (defined directly via `PowerSeries.mk`),
   and `speciesFixedCount` Burnside counting.

## Main declarations

- `Data.CaprettaRuttenSpecies.{coproductTrace, coproductTotalTrace, sumMapPFun, sumSwapPFun,
  sumAssocPFun, sumAssocSymmPFun, coproduct_joyalTrace_yankingVanishing, coproductTraceTotal,
  coproductTotalTraceTotal}`
- `Data.CaprettaRuttenSpecies.{FiniteLabelSpecies, SpeciesEquiv, SpeciesEquiv.ext,
  FiniteLabelSpecies.toCategorySpecies, FiniteLabelSpecies.ofCategorySpecies,
  SpeciesEquiv.toCategorySpeciesIso, FiniteLabelSpecies.ofCategorySpeciesToCategorySpeciesEquiv,
  FiniteLabelSpecies.toCategorySpeciesOfCategorySpeciesIso, speciesZero, speciesOne, speciesX,
  speciesSet, speciesPerm, speciesAdd, speciesMul, speciesDeriv, speciesDerivMulEquiv,
  speciesEgf, speciesSum_prod_egfHomomorphism, speciesFixedCount, speciesFixedCount_conj,
  sum_speciesFixedCount_eq_factorial_mul_card_orbits}`
-/

public section

namespace Data.CaprettaRuttenSpecies

universe u v w

/-! ### Part 1: Joyal–Street–Verity Partial and Total Coproduct Feedback Trace -/

@[local simp]
private theorem mem_bind_pfun_iff {α β : Type*} {p : Part α} {f : α →. β} {b : β} :
    b ∈ p.bind f ↔ ∃ a ∈ p, b ∈ f a := Part.mem_bind_iff

@[local simp]
private theorem bind_some_pfun {α β : Type*} (a : α) (f : α →. β) :
    (Part.some a).bind f = f a := Part.bind_some a f

@[local simp]
private theorem bind_map_pfun {α β γ : Type*} (g : α → β) (p : Part α) (f : β →. γ) :
    (p.map g).bind f = p.bind fun y ↦ f (g y) := Part.bind_map g p f

private theorem bind_assoc_pfun {α β γ : Type*} (p : Part α) (f : α →. β) (g : β → Part γ) :
    (p.bind f).bind g = p.bind fun x ↦ (f x).bind g := Part.bind_assoc p f g

private theorem bind_assoc_pfun₂ {α β γ : Type*} (p : Part α) (f : α → Part β) (g : β →. γ) :
    (p.bind f).bind g = p.bind fun x ↦ (f x).bind g := Part.bind_assoc p f g

private lemma mem_comp_pfun {α β γ : Type*} {g : β →. γ} {f : α →. β} {a : α} {c : γ} :
    c ∈ g.comp f a ↔ ∃ b ∈ f a, c ∈ g b := by rw [PFun.comp_apply, mem_bind_pfun_iff]

private lemma mem_elim_inl {α β : Type*} {f : α → Part β} {b b' : β}
    (h : b ∈ Sum.elim Part.some f (.inl b')) : b = b' := Part.mem_some_iff.mp h

section SumPFunCombinators
/-- Coproduct functoriality on partial functions `A ⊕ C →. B ⊕ D`. -/
def sumMapPFun {A B C D : Type*} (f : A →. B) (g : C →. D) : A ⊕ C →. B ⊕ D :=
  Sum.elim (fun a ↦ (f a).map Sum.inl) (fun c ↦ (g c).map Sum.inr)

/-- Definitional unfolding of `sumMapPFun`. -/
theorem sumMapPFun_def {A B C D : Type*} (f : A →. B) (g : C →. D) : sumMapPFun f g =
    Sum.elim (fun a ↦ (f a).map Sum.inl) (fun c ↦ (g c).map Sum.inr) := by rfl

/-- Evaluation of `sumMapPFun` on `Sum.inl`. -/
@[simp, grind =] theorem sumMapPFun_inl {A B C D : Type*} (f : A →. B) (g : C →. D) (a : A) :
    sumMapPFun f g (.inl a) = (f a).map .inl := by rfl

/-- Evaluation of `sumMapPFun` on `Sum.inr`. -/
@[simp, grind =] theorem sumMapPFun_inr {A B C D : Type*} (f : A →. B) (g : C →. D) (c : C) :
    sumMapPFun f g (.inr c) = (g c).map .inr := by rfl

/-- `sumMapPFun` agrees with `Sum.map` on coerced total functions. -/
theorem sumMapPFun_coe {A B C D : Type*} (f : A → B) (g : C → D) : sumMapPFun (f : A →. B)
    (g : C →. D) = ((Sum.map f g : A ⊕ C → B ⊕ D) : A ⊕ C →. B ⊕ D) := by
  ext (_ | _) (_ | _) <;> simp

/-- Coproduct symmetry braiding as a partial function `A ⊕ B →. B ⊕ A`. -/
def sumSwapPFun {A B : Type*} : A ⊕ B →. B ⊕ A :=
  ((Equiv.sumComm A B : A ⊕ B → B ⊕ A) : A ⊕ B →. B ⊕ A)

/-- Definitional unfolding of `sumSwapPFun`. -/
theorem sumSwapPFun_def {A B : Type*} : (sumSwapPFun : A ⊕ B →. B ⊕ A) =
    ((Equiv.sumComm A B : A ⊕ B → B ⊕ A) : A ⊕ B →. B ⊕ A) := by rfl

/-- Evaluation of `sumSwapPFun` on `Sum.inl`. -/
@[simp, grind =] theorem sumSwapPFun_inl {A B : Type*} (a : A) :
    (sumSwapPFun : A ⊕ B →. B ⊕ A) (.inl a) = Part.some (.inr a) := by rfl

/-- Evaluation of `sumSwapPFun` on `Sum.inr`. -/
@[simp, grind =] theorem sumSwapPFun_inr {A B : Type*} (b : B) :
    (sumSwapPFun : A ⊕ B →. B ⊕ A) (.inr b) = Part.some (.inl b) := by rfl

/-- Left-to-right coproduct associator `(A ⊕ B) ⊕ C →. A ⊕ (B ⊕ C)`. -/
def sumAssocPFun {A B C : Type*} : (A ⊕ B) ⊕ C →. A ⊕ (B ⊕ C) :=
  ((Equiv.sumAssoc A B C : (A ⊕ B) ⊕ C → A ⊕ (B ⊕ C)) : (A ⊕ B) ⊕ C →. A ⊕ (B ⊕ C))

/-- Definitional unfolding of `sumAssocPFun`. -/
theorem sumAssocPFun_def {A B C : Type*} : (sumAssocPFun : (A ⊕ B) ⊕ C →. A ⊕ (B ⊕ C)) =
    ((Equiv.sumAssoc A B C : (A ⊕ B) ⊕ C → A ⊕ (B ⊕ C)) : (A ⊕ B) ⊕ C →. A ⊕ (B ⊕ C)) := by rfl

/-- Evaluation of `sumAssocPFun` on `Sum.inl (Sum.inl a)`. -/
@[simp, grind =] theorem sumAssocPFun_inl_inl {A B C : Type*} (a : A) :
    (sumAssocPFun : (A ⊕ B) ⊕ C →. A ⊕ (B ⊕ C)) (.inl (.inl a)) = Part.some (.inl a) := by rfl

/-- Evaluation of `sumAssocPFun` on `Sum.inl (Sum.inr b)`. -/
@[simp, grind =] theorem sumAssocPFun_inl_inr {A B C : Type*} (b : B) : (sumAssocPFun :
    (A ⊕ B) ⊕ C →. A ⊕ (B ⊕ C)) (.inl (.inr b)) = Part.some (.inr (.inl b)) := by rfl

/-- Evaluation of `sumAssocPFun` on `Sum.inr c`. -/
@[simp, grind =] theorem sumAssocPFun_inr {A B C : Type*} (c : C) :
    (sumAssocPFun : (A ⊕ B) ⊕ C →. A ⊕ (B ⊕ C)) (.inr c) = Part.some (.inr (.inr c)) := by rfl

/-- Right-to-left coproduct associator `A ⊕ (B ⊕ C) →. (A ⊕ B) ⊕ C`. -/
def sumAssocSymmPFun {A B C : Type*} : A ⊕ (B ⊕ C) →. (A ⊕ B) ⊕ C :=
  (((Equiv.sumAssoc A B C).symm : A ⊕ (B ⊕ C) → (A ⊕ B) ⊕ C) : A ⊕ (B ⊕ C) →. (A ⊕ B) ⊕ C)

/-- Definitional unfolding of `sumAssocSymmPFun`. -/
theorem sumAssocSymmPFun_def {A B C : Type*} : (sumAssocSymmPFun : A ⊕ (B ⊕ C) →. (A ⊕ B) ⊕ C) =
    (((Equiv.sumAssoc A B C).symm : A ⊕ (B ⊕ C) → (A ⊕ B) ⊕ C) :
      A ⊕ (B ⊕ C) →. (A ⊕ B) ⊕ C) := by rfl

/-- Evaluation of `sumAssocSymmPFun` on `Sum.inl a`. -/
@[simp, grind =] theorem sumAssocSymmPFun_inl {A B C : Type*} (a : A) : (sumAssocSymmPFun :
    A ⊕ (B ⊕ C) →. (A ⊕ B) ⊕ C) (.inl a) = Part.some (.inl (.inl a)) := by rfl

/-- Evaluation of `sumAssocSymmPFun` on `Sum.inr (Sum.inl b)`. -/
@[simp, grind =] theorem sumAssocSymmPFun_inr_inl {A B C : Type*} (b : B) : (sumAssocSymmPFun :
    A ⊕ (B ⊕ C) →. (A ⊕ B) ⊕ C) (.inr (.inl b)) = Part.some (.inl (.inr b)) := by rfl

/-- Evaluation of `sumAssocSymmPFun` on `Sum.inr (Sum.inr c)`. -/
@[simp, grind =] theorem sumAssocSymmPFun_inr_inr {A B C : Type*} (c : C) :
    (sumAssocSymmPFun : A ⊕ (B ⊕ C) →. (A ⊕ B) ⊕ C) (.inr (.inr c)) = Part.some (.inr c) := by rfl
end SumPFunCombinators

section CoproductTraceDef
/-- Coproduct feedback trace on partial functions `A ⊕ U →. B ⊕ U` via `PFun.fix`. -/
noncomputable def coproductTrace {A B U : Type*} (f : A ⊕ U →. B ⊕ U) : A →. B :=
  fun a ↦ (f (.inl a)).bind (Sum.elim Part.some (PFun.fix fun u ↦ f (.inr u)))

/-- Definitional unfolding of `coproductTrace`. -/
theorem coproductTrace_def {A B U : Type*} (f : A ⊕ U →. B ⊕ U) : coproductTrace f =
    fun a ↦ (f (.inl a)).bind (Sum.elim Part.some (PFun.fix fun u ↦ f (.inr u))) := by rfl

/-- Pointwise evaluation of `coproductTrace`. -/
@[simp, grind =] theorem coproductTrace_apply {A B U : Type*} (f : A ⊕ U →. B ⊕ U) (a : A) :
    coproductTrace f a =
      (f (.inl a)).bind (Sum.elim Part.some (PFun.fix fun u ↦ f (.inr u))) := by rfl

/-- Membership characterization for `coproductTrace`. -/
theorem mem_coproductTrace_iff {A B U : Type*} (f : A ⊕ U →. B ⊕ U) (a : A) (b : B) :
    b ∈ coproductTrace f a ↔ Sum.inl b ∈ f (.inl a) ∨
      ∃ u : U, Sum.inr u ∈ f (.inl a) ∧ b ∈ PFun.fix (fun x ↦ f (.inr x)) u := by
  rw [coproductTrace_apply, Part.mem_bind_iff]; constructor
  · rintro ⟨b' | u, hy, hb⟩
    exacts [Or.inl (mem_elim_inl hb ▸ hy), Or.inr ⟨u, hy, hb⟩]
  · rintro (h | ⟨u, hu, hb⟩)
    exacts [⟨.inl b, h, Part.mem_some b⟩, ⟨.inr u, hu, hb⟩]

/-- Total-function coproduct feedback trace `A ⊕ U → B ⊕ U` producing `A →. B`. -/
noncomputable def coproductTotalTrace {A B U : Type*} (f : A ⊕ U → B ⊕ U) : A →. B :=
  coproductTrace (f : A ⊕ U →. B ⊕ U)

/-- Definitional unfolding of `coproductTotalTrace`. -/
theorem coproductTotalTrace_def {A B U : Type*} (f : A ⊕ U → B ⊕ U) :
    coproductTotalTrace f = coproductTrace (f : A ⊕ U →. B ⊕ U) := by rfl

/-- Pointwise evaluation of `coproductTotalTrace`. -/
@[simp, grind =] theorem coproductTotalTrace_apply {A B U : Type*} (f : A ⊕ U → B ⊕ U) (a : A) :
    coproductTotalTrace f a = coproductTrace (f : A ⊕ U →. B ⊕ U) a := by rfl
end CoproductTraceDef

section JSVPartialAxioms
private theorem fix_postcomp_left {B B' U : Type*} (k : U →. B ⊕ U) (h : B →. B') (u : U) :
    PFun.fix (fun x ↦ (sumMapPFun h (PFun.id U)).comp k x) u = h.comp (PFun.fix k) u := by
  ext b'; rw [mem_comp_pfun]; constructor
  · intro hb'; refine PFun.fixInduction' hb' (C := fun x ↦ ∃ b ∈ PFun.fix k x, b' ∈ h b) ?_ ?_
    · intro _ hu₀; rcases mem_comp_pfun.mp hu₀ with ⟨b | _, hku, hb⟩ <;> [skip; simp at hb]
      simp only [sumMapPFun_inl, Part.mem_map_iff, Sum.inl.injEq] at hb
      rcases hb with ⟨_, hb₀, rfl⟩; exact ⟨b, PFun.fix_stop hku, hb₀⟩
    · intro _ u₁ _ hu₀ ih; rcases mem_comp_pfun.mp hu₀ with ⟨_ | _, hku, hu⟩ <;> [simp at hu; skip]
      simp only [sumMapPFun_inr, PFun.id_apply, Part.map_some, Part.mem_some_iff,
        Sum.inr.injEq] at hu; subst hu; rcases ih with ⟨b, hfix, hb⟩
      exact ⟨b, PFun.mem_fix_iff.mpr (Or.inr ⟨u₁, hku, hfix⟩), hb⟩
  · rintro ⟨b, hfix, hb'⟩; refine PFun.fixInduction' hfix (C := fun x ↦ b' ∈ PFun.fix (fun y ↦
      (sumMapPFun h (PFun.id U)).comp k y) x)
      (fun _ hu₀ ↦ PFun.fix_stop (mem_comp_pfun.mpr ⟨.inl b, hu₀, by simp [hb']⟩))
      fun _ u₁ _ hu₀ ih ↦ PFun.mem_fix_iff.mpr
        (Or.inr ⟨u₁, mem_comp_pfun.mpr ⟨.inr u₁, hu₀, by simp⟩, ih⟩)

/-- Left tightening (left naturality) of `coproductTrace` on partial functions. -/
theorem coproductTrace_tightening_left {A A' B U : Type*} (f : A ⊕ U →. B ⊕ U) (g : A' →. A) :
    coproductTrace (f.comp (sumMapPFun g (PFun.id U))) = (coproductTrace f).comp g := by
  have hstep : (fun u : U ↦ (f.comp (sumMapPFun g (PFun.id U))) (.inr u)) =
      fun u ↦ f (.inr u) := funext fun u ↦ by simp [PFun.comp_apply]
  ext a' b; rw [coproductTrace_apply, hstep, PFun.comp_apply, sumMapPFun_inl, bind_map_pfun]
  simp [PFun.comp_apply, coproductTrace_apply, Part.bind_assoc]

/-- Right tightening (right naturality) of `coproductTrace` on partial functions. -/
theorem coproductTrace_tightening_right {A B B' U : Type*} (f : A ⊕ U →. B ⊕ U) (h : B →. B') :
    coproductTrace ((sumMapPFun h (PFun.id U)).comp f) = h.comp (coproductTrace f) := by
  have hfix : (PFun.fix fun x ↦ ((sumMapPFun h (PFun.id U)).comp f) (.inr x)) =
      h.comp (PFun.fix fun x ↦ f (.inr x)) := funext fun u ↦ fix_postcomp_left _ h u
  funext a; rw [PFun.comp_apply, coproductTrace_apply, coproductTrace_apply, PFun.comp_apply,
    hfix, bind_assoc_pfun, bind_assoc_pfun₂]; congr 1; funext y; rcases y with b | _
  · rw [sumMapPFun_inl, Part.bind_map]
    change (h b).bind Part.some = (Part.some b).bind h; rw [Part.bind_some_right, bind_some_pfun]
  · rw [sumMapPFun_inr, PFun.id_apply, Part.map_some, Part.bind_some]; rfl

private theorem sliding_fwd {B U V : Type*} (step : U →. B ⊕ V) (k : V →. U) (u : U) (b : B)
    (hb : b ∈ PFun.fix (fun x ↦ (sumMapPFun (PFun.id B) k).comp step x) u) :
    ∃ y ∈ step u, b ∈ Sum.elim Part.some (PFun.fix fun v ↦ (k v).bind step) y := by
  refine PFun.fixInduction' hb ?_ ?_
  · intro _ hu₀; rcases mem_comp_pfun.mp hu₀ with ⟨_ | _, hs, hb'⟩ <;> [skip; simp at hb']
    simp only [sumMapPFun_inl, PFun.id_apply, Part.map_some, Part.mem_some_iff,
      Sum.inl.injEq] at hb'; subst hb'; exact ⟨.inl b, hs, Part.mem_some b⟩
  · intro _ u₁ _ hu₀ ih; rcases mem_comp_pfun.mp hu₀ with ⟨_ | v₀, hs, hu₁⟩ <;> [simp at hu₁; skip]
    simp only [sumMapPFun_inr, Part.mem_map_iff, Sum.inr.injEq, exists_eq_right] at hu₁
    refine ⟨.inr v₀, hs, ?_⟩; rcases ih with ⟨_ | v₁, hs₁, hb'⟩
    · cases mem_elim_inl hb'; exact PFun.fix_stop (mem_bind_pfun_iff.mpr ⟨u₁, hu₁, hs₁⟩)
    · exact PFun.mem_fix_iff.mpr (Or.inr ⟨v₁, mem_bind_pfun_iff.mpr ⟨u₁, hu₁, hs₁⟩, hb'⟩)

private theorem sliding_bwd {B U V : Type*} (step : U →. B ⊕ V) (k : V →. U) (v : V) (b : B)
    (hb : b ∈ PFun.fix (fun x ↦ (k x).bind step) v) :
    ∃ u ∈ k v, b ∈ PFun.fix (fun x ↦ (sumMapPFun (PFun.id B) k).comp step x) u := by
  refine PFun.fixInduction' hb (fun _ hv₀ ↦ let ⟨u₀, hkv₀, hs⟩ := mem_bind_pfun_iff.mp hv₀
      ⟨u₀, hkv₀, PFun.fix_stop (mem_comp_pfun.mpr ⟨.inl b, hs, by simp⟩)⟩)
    fun _ v₁ _ hv₀ ⟨u₁, hkv₁, hfix⟩ ↦ let ⟨u₀, hkv₀, hs⟩ := mem_bind_pfun_iff.mp hv₀
      ⟨u₀, hkv₀, PFun.mem_fix_iff.mpr (Or.inr
        ⟨u₁, mem_comp_pfun.mpr ⟨.inr v₁, hs, by simp [hkv₁]⟩, hfix⟩)⟩

/-- Sliding (dinaturality) of `coproductTrace` on partial functions. -/
theorem coproductTrace_sliding {A B U V : Type*} (f : A ⊕ U →. B ⊕ V) (k : V →. U) :
    coproductTrace ((sumMapPFun (PFun.id B) k).comp f) =
      coproductTrace (f.comp (sumMapPFun (PFun.id A) k)) := by
  have hrhs : (fun v : V ↦ (f.comp (sumMapPFun (PFun.id A) k)) (.inr v)) =
      fun v ↦ (k v).bind (fun u ↦ f (.inr u)) := funext fun v ↦ by simp [PFun.comp_apply]
  have hinl : ∀ a : A, (f.comp (sumMapPFun (PFun.id A) k)) (.inl a) = f (.inl a) :=
    fun a ↦ by simp [PFun.comp_apply]
  ext a b; rw [mem_coproductTrace_iff, mem_coproductTrace_iff, hrhs, hinl a]; constructor
  · rintro (h | ⟨u, hu, hfix⟩)
    · rcases mem_comp_pfun.mp h with ⟨_ | _, hfa, hb'⟩ <;> [skip; simp at hb']
      simp only [sumMapPFun_inl, PFun.id_apply, Part.map_some, Part.mem_some_iff,
        Sum.inl.injEq] at hb'; exact Or.inl (hb' ▸ hfa)
    · rcases mem_comp_pfun.mp hu with ⟨_ | v, hfa, hu'⟩ <;> [simp at hu'; skip]
      simp only [sumMapPFun_inr, Part.mem_map_iff, Sum.inr.injEq, exists_eq_right] at hu'
      rcases sliding_fwd (fun x ↦ f (.inr x)) k u b hfix with ⟨_ | v', hs, hb'⟩
      · cases mem_elim_inl hb'
        exact Or.inr ⟨v, hfa, PFun.fix_stop (mem_bind_pfun_iff.mpr ⟨u, hu', hs⟩)⟩
      · exact Or.inr ⟨v, hfa,
          PFun.mem_fix_iff.mpr (Or.inr ⟨v', mem_bind_pfun_iff.mpr ⟨u, hu', hs⟩, hb'⟩)⟩
  · rintro (h | ⟨v, hv, hfix⟩)
    · exact Or.inl (mem_comp_pfun.mpr ⟨.inl b, h, by simp⟩)
    · rcases sliding_bwd (fun x ↦ f (.inr x)) k v b hfix with ⟨u, huk, hfix_u⟩
      exact Or.inr ⟨u, mem_comp_pfun.mpr ⟨.inr v, hv, by simp [huk]⟩, hfix_u⟩

/-- Vanishing at an empty feedback type (`[IsEmpty w]`) for `coproductTrace`. -/
theorem coproductTrace_vanishing_pempty {A B : Type*} {w : Type _} [IsEmpty w]
    (f : A ⊕ w →. B ⊕ w) : coproductTrace f = ((Equiv.sumEmpty B w : B ⊕ w → B) :
      B ⊕ w →. B).comp (f.comp ((Equiv.sumEmpty A w).symm : A → A ⊕ w)) := by
  ext a b; rw [mem_coproductTrace_iff, PFun.comp_apply, PFun.comp_apply]
  simp only [PFun.coe_val, Equiv.sumEmpty_symm_apply, bind_some_pfun, mem_bind_pfun_iff,
    Part.mem_some_iff]; constructor
  · rintro (h | ⟨u, _, _⟩); exacts [⟨.inl b, h, rfl⟩, isEmptyElim u]
  · rintro ⟨_ | u, hfa, heq⟩; exacts [Or.inl (by simpa using heq ▸ hfa), isEmptyElim u]

private noncomputable def vanishingStep {B U V : Type*} (f : U →. (B ⊕ U) ⊕ V)
    (g : V →. (B ⊕ U) ⊕ V) : U ⊕ V →. B ⊕ (U ⊕ V) :=
  Sum.elim (fun u ↦ (f u).map (Equiv.sumAssoc B U V)) (fun v ↦ (g v).map (Equiv.sumAssoc B U V))

private noncomputable def nestedStep {B U V : Type*} (f : U →. (B ⊕ U) ⊕ V)
    (g : V →. (B ⊕ U) ⊕ V) : U →. B ⊕ U := fun x ↦ (f x).bind (Sum.elim Part.some (PFun.fix g))

private theorem vanishing_sum_fwd {B U V : Type*} (f : U →. (B ⊕ U) ⊕ V) (g : V →. (B ⊕ U) ⊕ V)
    (uv : U ⊕ V) (b : B) (hb : b ∈ PFun.fix (vanishingStep f g) uv) : Sum.elim
      (fun u ↦ b ∈ PFun.fix (nestedStep f g) u)
      (fun v ↦ b ∈ (PFun.fix g v).bind (Sum.elim Part.some (PFun.fix (nestedStep f g)))) uv := by
  refine PFun.fixInduction' hb (C := Sum.elim (fun u ↦ b ∈ PFun.fix (nestedStep f g) u)
    (fun v ↦ b ∈ (PFun.fix g v).bind (Sum.elim Part.some (PFun.fix (nestedStep f g))))) ?_ ?_
  · rintro (u | v) h <;> simp only [vanishingStep, Sum.elim_inl, Sum.elim_inr,
      Part.mem_map_iff] at h <;> rcases h with ⟨((_ | _) | _), hfg, heq⟩ <;> cases heq
    exacts [PFun.fix_stop (Part.mem_bind_iff.mpr ⟨.inl (.inl b), hfg, Part.mem_some _⟩),
      Part.mem_bind_iff.mpr ⟨.inl b, PFun.fix_stop hfg, Part.mem_some b⟩]
  · rintro (u | v) (u' | v') _ h ih <;> simp only [vanishingStep, Sum.elim_inl, Sum.elim_inr,
      Part.mem_map_iff] at h <;> rcases h with ⟨((_ | _) | _), hfg, heq⟩ <;> cases heq
    · exact PFun.mem_fix_iff.mpr
        (Or.inr ⟨u', Part.mem_bind_iff.mpr ⟨.inl (.inr u'), hfg, Part.mem_some _⟩, ih⟩)
    · dsimp at ih; rw [Part.mem_bind_iff] at ih; rcases ih with ⟨_ | u₁, hgv, hbu⟩
      · cases mem_elim_inl hbu; exact PFun.fix_stop (Part.mem_bind_iff.mpr ⟨.inr v', hfg, hgv⟩)
      · exact PFun.mem_fix_iff.mpr (Or.inr ⟨u₁, Part.mem_bind_iff.mpr ⟨.inr v', hfg, hgv⟩, hbu⟩)
    · exact Part.mem_bind_iff.mpr ⟨.inr u', PFun.fix_stop hfg, ih⟩
    · dsimp at ih ⊢; rw [Part.mem_bind_iff] at ih ⊢; rcases ih with ⟨y, hgv', hby⟩
      exact ⟨y, PFun.mem_fix_iff.mpr (Or.inr ⟨v', hfg, hgv'⟩), hby⟩

private theorem vanishing_sum_bwd_inner {B U V : Type*} (f : U →. (B ⊕ U) ⊕ V)
    (g : V →. (B ⊕ U) ⊕ V) (v : V) (y : B ⊕ U) (hy : y ∈ PFun.fix g v) (b : B)
    (hb : b ∈ Sum.elim Part.some (fun u ↦ PFun.fix (vanishingStep f g) (.inl u)) y) :
    b ∈ PFun.fix (vanishingStep f g) (.inr v) := by
  refine PFun.fixInduction' hy (C := fun v₀ ↦ b ∈ PFun.fix (vanishingStep f g) (.inr v₀))
    (fun _ hv₀ ↦ ?_) fun _ v₁ _ hv₀ ih ↦
      PFun.mem_fix_iff.mpr (Or.inr ⟨.inr v₁, by simp [vanishingStep, hv₀], ih⟩)
  rcases y with _ | u'
  · cases mem_elim_inl hb; exact PFun.fix_stop (by simp [vanishingStep, hv₀])
  · exact PFun.mem_fix_iff.mpr (Or.inr ⟨.inl u', by simp [vanishingStep, hv₀], hb⟩)

private theorem vanishing_sum_bwd_outer {B U V : Type*} (f : U →. (B ⊕ U) ⊕ V)
    (g : V →. (B ⊕ U) ⊕ V) (u : U) (b : B) (hb : b ∈ PFun.fix (nestedStep f g) u) :
    b ∈ PFun.fix (vanishingStep f g) (.inl u) := by
  refine PFun.fixInduction' hb (C := fun u₀ ↦ b ∈ PFun.fix (vanishingStep f g) (.inl u₀))
    (fun _ hu₀ ↦ ?_) (fun _ u₁ _ hu₀ ih ↦ ?_) <;> rw [nestedStep, Part.mem_bind_iff] at hu₀
  · rcases hu₀ with ⟨(_ | _) | v', hf, h⟩
    · cases mem_elim_inl h; exact PFun.fix_stop (by simp [vanishingStep, hf])
    · cases mem_elim_inl h
    · exact PFun.mem_fix_iff.mpr (Or.inr ⟨.inr v', by simp [vanishingStep, hf],
        vanishing_sum_bwd_inner f g v' (.inl b) h b (Part.mem_some b)⟩)
  · rcases hu₀ with ⟨(_ | _) | v', hf, h⟩
    · cases mem_elim_inl h
    · cases mem_elim_inl h
      exact PFun.mem_fix_iff.mpr (Or.inr ⟨.inl u₁, by simp [vanishingStep, hf], ih⟩)
    · exact PFun.mem_fix_iff.mpr (Or.inr ⟨.inr v', by simp [vanishingStep, hf],
        vanishing_sum_bwd_inner f g v' (.inr u₁) h b ih⟩)

/-- Vanishing on coproducts (`U ⊕ V`) for `coproductTrace`. -/
theorem coproductTrace_vanishing_sum {A B U V : Type*} (f : (A ⊕ U) ⊕ V →. (B ⊕ U) ⊕ V) :
    coproductTrace (coproductTrace f) =
      coproductTrace (sumAssocPFun.comp (f.comp sumAssocSymmPFun)) := by
  let fU : U →. (B ⊕ U) ⊕ V := fun u ↦ f (.inl (.inr u))
  let gV : V →. (B ⊕ U) ⊕ V := fun v ↦ f (.inr v)
  have hstep : (fun x : U ⊕ V ↦ (sumAssocPFun.comp (f.comp sumAssocSymmPFun)) (.inr x)) =
      vanishingStep fU gV := by
    funext x; rcases x with _ | _ <;> ext z <;>
      simp [PFun.comp_apply, sumAssocPFun_def, vanishingStep, fU, gV, eq_comm]
  have hinl : ∀ a : A, (sumAssocPFun.comp (f.comp sumAssocSymmPFun)) (.inl a) =
      (f (.inl (.inl a))).map (Equiv.sumAssoc B U V) := by
    intro a; ext z; simp [PFun.comp_apply, sumAssocPFun_def, eq_comm]
  ext a b; rw [mem_coproductTrace_iff (f := sumAssocPFun.comp (f.comp sumAssocSymmPFun)),
    hstep, hinl, mem_coproductTrace_iff (f := coproductTrace f)]
  simp only [mem_coproductTrace_iff, Part.mem_map_iff]; constructor
  · rintro ((h | ⟨v, hv, hfv⟩) | ⟨u, (h | ⟨v, hv, hfv⟩), hfix⟩)
    exacts [Or.inl ⟨.inl (.inl b), h, rfl⟩, Or.inr ⟨.inr v, ⟨.inr v, hv, rfl⟩,
        vanishing_sum_bwd_inner fU gV v (.inl b) hfv b (Part.mem_some b)⟩,
      Or.inr ⟨.inl u, ⟨.inl (.inr u), h, rfl⟩, vanishing_sum_bwd_outer fU gV u b hfix⟩,
      Or.inr ⟨.inr v, ⟨.inr v, hv, rfl⟩, vanishing_sum_bwd_inner fU gV v (.inr u) hfv b
        (vanishing_sum_bwd_outer fU gV u b hfix)⟩]
  · rintro (⟨(_ | _) | _, hfaa, heq⟩ | ⟨_, ⟨(_ | u₀) | v₀, hfaa, heq⟩, hfix⟩) <;> cases heq
    · exact Or.inl (Or.inl hfaa)
    · exact Or.inr ⟨u₀, Or.inl hfaa, vanishing_sum_fwd fU gV (.inl u₀) b hfix⟩
    · have hbv := vanishing_sum_fwd fU gV (.inr v₀) b hfix
      dsimp at hbv; rw [Part.mem_bind_iff] at hbv; rcases hbv with ⟨_ | u, hfv, hbu⟩
      · cases mem_elim_inl hbu; exact Or.inl (Or.inr ⟨v₀, hfaa, hfv⟩)
      · exact Or.inr ⟨u, Or.inr ⟨v₀, hfaa, hfv⟩, hbu⟩

private def sumRightSwapPFun {X Y Z : Type*} : (X ⊕ Y) ⊕ Z →. (X ⊕ Z) ⊕ Y :=
  sumAssocSymmPFun.comp ((sumMapPFun (PFun.id X) sumSwapPFun).comp sumAssocPFun)

private lemma sumRightSwap_postcomp_inl {B D U : Type*} (p : Part (B ⊕ U)) :
    (p.bind fun y ↦ (sumRightSwapPFun : (B ⊕ U) ⊕ D →. (B ⊕ D) ⊕ U) (.inl y)) =
      p.map (Sum.map Sum.inl id) := by
  rw [show (fun y ↦ (sumRightSwapPFun : (B ⊕ U) ⊕ D →. (B ⊕ D) ⊕ U) (.inl y)) =
      fun y ↦ Part.some (Sum.map Sum.inl id y) from funext fun y ↦ by
        cases y <;> simp [sumRightSwapPFun, PFun.comp_apply], Part.bind_some_eq_map]

private lemma sumRightSwap_comp_left {A B C D U : Type*} (f : A ⊕ U →. B ⊕ U) (g : C →. D)
    (x : A ⊕ U) : (sumRightSwapPFun.comp ((sumMapPFun f g).comp sumRightSwapPFun))
      (Sum.elim (fun a ↦ .inl (.inl a)) .inr x) =
    (f x).map (Sum.map (Sum.inl : B → B ⊕ D) id) := by
  have hsr : (sumRightSwapPFun : (A ⊕ C) ⊕ U →. (A ⊕ U) ⊕ C)
      (Sum.elim (fun a ↦ .inl (.inl a)) .inr x) = Part.some (.inl x) := by
    rcases x with a | u <;> simp [sumRightSwapPFun, PFun.comp_apply]
  rw [PFun.comp_apply, PFun.comp_apply, hsr, bind_some_pfun, sumMapPFun_inl, bind_map_pfun,
    sumRightSwap_postcomp_inl]

private theorem fix_map_inl {B D U : Type*} (k : U →. B ⊕ U) (u : U) :
    PFun.fix (fun x ↦ (k x).map (Sum.map (Sum.inl : B → B ⊕ D) id)) u =
      (PFun.fix k u).map Sum.inl := by
  have hk : (fun x ↦ (k x).map (Sum.map (Sum.inl : B → B ⊕ D) id)) =
      fun x ↦ (sumMapPFun ((Sum.inl : B → B ⊕ D) : B →. B ⊕ D) (PFun.id U)).comp k x :=
    funext fun x ↦ by ext z; simp [PFun.comp_apply, eq_comm]
  rw [hk, fix_postcomp_left]; ext z; simp [PFun.comp_apply, eq_comm]

/-- Superposing (tensoring) of `coproductTrace` with an untraced partial function `g : C →. D`. -/
theorem coproductTrace_superposing {A B C D U : Type*} (f : A ⊕ U →. B ⊕ U) (g : C →. D) :
    coproductTrace
      ((sumAssocSymmPFun.comp ((sumMapPFun (PFun.id B) sumSwapPFun).comp sumAssocPFun)).comp
        ((sumMapPFun f g).comp
          (sumAssocSymmPFun.comp ((sumMapPFun (PFun.id A) sumSwapPFun).comp sumAssocPFun)))) =
      sumMapPFun (coproductTrace f) g := by
  change coproductTrace (sumRightSwapPFun.comp ((sumMapPFun f g).comp sumRightSwapPFun)) =
    sumMapPFun (coproductTrace f) g
  have hbody : (fun u : U ↦ (sumRightSwapPFun.comp ((sumMapPFun f g).comp sumRightSwapPFun))
      (.inr u)) = fun u ↦ (f (.inr u)).map (Sum.map (Sum.inl : B → B ⊕ D) id) :=
    funext fun u ↦ sumRightSwap_comp_left f g (.inr u)
  ext (a | c) bd
  · have hfa : (sumRightSwapPFun.comp ((sumMapPFun f g).comp sumRightSwapPFun)) (.inl (.inl a)) =
        (f (.inl a)).map (Sum.map (Sum.inl : B → B ⊕ D) id) := sumRightSwap_comp_left f g (.inl a)
    rw [mem_coproductTrace_iff, hbody, hfa, sumMapPFun_inl, Part.mem_map_iff]
    simp only [Part.mem_map_iff, mem_coproductTrace_iff]; constructor
    · rintro (⟨b₀ | _, hfa, heq⟩ | ⟨_, ⟨_ | u₁, hfa, heq⟩, hfix⟩) <;> cases heq
      · exact ⟨b₀, Or.inl hfa, rfl⟩
      · rw [fix_map_inl (D := D) (fun x ↦ f (.inr x)), Part.mem_map_iff] at hfix
        rcases hfix with ⟨b₀, hb₀, rfl⟩; exact ⟨b₀, Or.inr ⟨u₁, hfa, hb₀⟩, rfl⟩
    · rintro ⟨b₀, h | ⟨u₀, hfa, hb₀⟩, rfl⟩
      · exact Or.inl ⟨.inl b₀, h, rfl⟩
      · refine Or.inr ⟨u₀, ⟨.inr u₀, hfa, rfl⟩, ?_⟩
        rw [fix_map_inl (D := D) (fun x ↦ f (.inr x)), Part.mem_map_iff]; exact ⟨b₀, hb₀, rfl⟩
  · have hgc : (sumRightSwapPFun.comp ((sumMapPFun f g).comp sumRightSwapPFun)) (.inl (.inr c)) =
        (g c).map (fun d ↦ Sum.inl (Sum.inr d)) := by
      simp [sumRightSwapPFun, PFun.comp_apply, Part.bind_some_eq_map]
    rw [mem_coproductTrace_iff, hbody, hgc, sumMapPFun_inr, Part.mem_map_iff]
    simp only [Part.mem_map_iff]; constructor
    · rintro (⟨d, hgc, heq⟩ | ⟨_, ⟨d, hgc, heq⟩, _⟩) <;> cases heq; exact ⟨d, hgc, rfl⟩
    · rintro ⟨d, hgc, rfl⟩; exact Or.inl ⟨d, hgc, rfl⟩

/-- Yanking axiom of `coproductTrace` on the coproduct symmetry `sumSwapPFun`. -/
theorem coproductTrace_yanking (A : Type*) :
    coproductTrace (sumSwapPFun : A ⊕ A →. A ⊕ A) = PFun.id A := by
  ext a b; rw [mem_coproductTrace_iff]; constructor
  · rintro (h | ⟨u, hu, hfix⟩) <;> [simp at h; skip]
    simp only [sumSwapPFun_inl, Part.mem_some_iff, Sum.inr.injEq] at hu; subst hu
    rw [PFun.mem_fix_iff (f := fun x ↦ (sumSwapPFun : A ⊕ A →. A ⊕ A) (.inr x))] at hfix
    rcases hfix with h | ⟨_, hu', _⟩
    exacts [Part.mem_some_iff.mpr (by simpa using h), by simp at hu']
  · intro h; simp only [PFun.id_apply, Part.mem_some_iff] at h; subst h
    exact Or.inr ⟨b, by simp,
      PFun.fix_stop (f := fun x ↦ (sumSwapPFun : A ⊕ A →. A ⊕ A) (.inr x)) (by simp)⟩
end JSVPartialAxioms

section JSVTotalAxiomsAndPackage
/-- Sliding (dinaturality) for `coproductTotalTrace` on total functions. -/
theorem coproductTotalTrace_sliding {A B U V : Type*} (f : A ⊕ U → B ⊕ V) (k : V → U) :
    coproductTotalTrace (Sum.map id k ∘ f) = coproductTotalTrace (f ∘ Sum.map id k) := by
  simp only [coproductTotalTrace_def, PFun.coe_comp, ← sumMapPFun_coe, PFun.coe_id]
  exact coproductTrace_sliding _ _

/-- Headline JSV traced symmetric monoidal category axiom package for both partial functions
`A ⊕ U →. B ⊕ U` and total functions `A ⊕ U → B ⊕ U` (via `coproductTotalTrace`). -/
theorem coproduct_joyalTrace_yankingVanishing {A A' B B' C D U V : Type*} :
    (coproductTrace (sumSwapPFun : A ⊕ A →. A ⊕ A) = PFun.id A) ∧
    (coproductTotalTrace (Equiv.sumComm A A) = PFun.id A) ∧
    (∀ f : A ⊕ PEmpty →. B ⊕ PEmpty, coproductTrace f =
      ((Equiv.sumEmpty B PEmpty : B ⊕ PEmpty → B) : B ⊕ PEmpty →. B).comp
        (f.comp ((Equiv.sumEmpty A PEmpty).symm : A → A ⊕ PEmpty))) ∧
    (∀ f : A ⊕ PEmpty → B ⊕ PEmpty, coproductTotalTrace f =
      ((Equiv.sumEmpty B PEmpty ∘ f ∘ (Equiv.sumEmpty A PEmpty).symm : A → B) : A →. B)) ∧
    (∀ f : (A ⊕ U) ⊕ V →. (B ⊕ U) ⊕ V, coproductTrace (coproductTrace f) =
      coproductTrace (sumAssocPFun.comp (f.comp sumAssocSymmPFun))) ∧
    (∀ f : (A ⊕ U) ⊕ V → (B ⊕ U) ⊕ V, coproductTrace (coproductTotalTrace f) =
      coproductTotalTrace (Equiv.sumAssoc B U V ∘ f ∘ (Equiv.sumAssoc A U V).symm)) ∧
    (∀ (f : A ⊕ U →. B ⊕ U) (g : C →. D), coproductTrace ((sumAssocSymmPFun.comp ((sumMapPFun
        (PFun.id B) sumSwapPFun).comp sumAssocPFun)).comp ((sumMapPFun f g).comp
          (sumAssocSymmPFun.comp ((sumMapPFun (PFun.id A) sumSwapPFun).comp sumAssocPFun)))) =
        sumMapPFun (coproductTrace f) g) ∧
    (∀ (f : A ⊕ U → B ⊕ U) (g : C → D), coproductTotalTrace (((Equiv.sumAssoc B D U).symm ∘
        Sum.map id (Equiv.sumComm U D) ∘ Equiv.sumAssoc B U D) ∘ Sum.map f g ∘
          ((Equiv.sumAssoc A U C).symm ∘ Sum.map id (Equiv.sumComm C U) ∘ Equiv.sumAssoc A C U)) =
        sumMapPFun (coproductTotalTrace f) (g : C →. D)) ∧
    (∀ (f : A ⊕ U →. B ⊕ U) (g : A' →. A) (h : B →. B'),
      coproductTrace (f.comp (sumMapPFun g (PFun.id U))) = (coproductTrace f).comp g ∧
      coproductTrace ((sumMapPFun h (PFun.id U)).comp f) = h.comp (coproductTrace f)) ∧
    (∀ (f : A ⊕ U → B ⊕ U) (g : A' → A) (h : B → B'),
      coproductTotalTrace (f ∘ Sum.map g id) = (coproductTotalTrace f).comp g ∧
      coproductTotalTrace (Sum.map h id ∘ f) = (h : B →. B').comp (coproductTotalTrace f)) := by
  refine ⟨coproductTrace_yanking A, ?_, coproductTrace_vanishing_pempty, ?_,
    coproductTrace_vanishing_sum, ?_, coproductTrace_superposing, ?_,
    fun f g h ↦ ⟨coproductTrace_tightening_left f g, coproductTrace_tightening_right f h⟩,
    fun f g h ↦ ⟨?_, ?_⟩⟩
  · rw [coproductTotalTrace_def, ← sumSwapPFun_def]; exact coproductTrace_yanking A
  · intro f; ext a b; simp only [coproductTotalTrace_apply, mem_coproductTrace_iff,
      PFun.coe_val, Part.mem_some_iff]
    rcases h : f (.inl a) with _ | u; exacts [by simp [h, eq_comm], isEmptyElim u]
  · intro f; rw [coproductTotalTrace_def, coproductTotalTrace_def, coproductTrace_vanishing_sum]
    simp only [PFun.coe_comp, sumAssocPFun_def, sumAssocSymmPFun_def]
  · intro f g
    let sI : (A ⊕ C) ⊕ U → (A ⊕ U) ⊕ C :=
      (Equiv.sumAssoc A U C).symm ∘ Sum.map id (Equiv.sumComm C U) ∘ Equiv.sumAssoc A C U
    let sO : (B ⊕ U) ⊕ D → (B ⊕ D) ⊕ U :=
      (Equiv.sumAssoc B D U).symm ∘ Sum.map id (Equiv.sumComm U D) ∘ Equiv.sumAssoc B U D
    have hcomp : ((sO ∘ Sum.map f g ∘ sI : (A ⊕ C) ⊕ U → (B ⊕ D) ⊕ U) :
        (A ⊕ C) ⊕ U →. (B ⊕ D) ⊕ U) = (sO : (B ⊕ U) ⊕ D →. (B ⊕ D) ⊕ U).comp
          ((sumMapPFun (f : _ →. _) (g : _ →. _)).comp (sI : (A ⊕ C) ⊕ U →. (A ⊕ U) ⊕ C)) := by
      ext x y; simp [PFun.comp_apply, sumMapPFun_coe]
    rw [coproductTotalTrace_def, hcomp,
      show (sI : (A ⊕ C) ⊕ U →. (A ⊕ U) ⊕ C) = sumAssocSymmPFun.comp
        ((sumMapPFun (PFun.id A) sumSwapPFun).comp sumAssocPFun) by
        ext ((_ | _) | _) _ <;> simp [sI, PFun.comp_apply],
      show (sO : (B ⊕ U) ⊕ D →. (B ⊕ D) ⊕ U) = sumAssocSymmPFun.comp
        ((sumMapPFun (PFun.id B) sumSwapPFun).comp sumAssocPFun) by
        ext ((_ | _) | _) _ <;> simp [sO, PFun.comp_apply]]
    exact coproductTrace_superposing _ _
  · rw [coproductTotalTrace_def, PFun.coe_comp, ← sumMapPFun_coe, PFun.coe_id]
    exact coproductTrace_tightening_left _ _
  · rw [coproductTotalTrace_def, PFun.coe_comp, ← sumMapPFun_coe, PFun.coe_id]
    exact coproductTrace_tightening_right _ _
end JSVTotalAxiomsAndPackage

section WellFoundedTermination
private theorem fix_dom_of_wellFounded {A B U : Type*} {f : A ⊕ U →. B ⊕ U}
    (hwf : WellFounded (fun u' u : U ↦ Sum.inr u' ∈ f (.inr u)))
    (hdom : ∀ u : U, (f (.inr u)).Dom) (u : U) : (PFun.fix (fun x ↦ f (.inr x)) u).Dom :=
  hwf.induction (C := fun x ↦ (PFun.fix (fun y ↦ f (.inr y)) x).Dom) u fun u ih ↦ by
    rcases e : (f (.inr u)).get (hdom u) with b | u'
    · exact Part.dom_iff_mem.mpr ⟨b, PFun.fix_stop ⟨hdom u, e⟩⟩
    · obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (ih u' ⟨hdom u, e⟩)
      exact Part.dom_iff_mem.mpr ⟨b, PFun.mem_fix_iff.mpr (Or.inr ⟨u', ⟨hdom u, e⟩, hb⟩)⟩

/-- Well-founded internal feedback and total `f` yield `(coproductTrace f).Dom = Set.univ`. -/
theorem coproductTrace_dom_eq_univ_of_wellFounded {A B U : Type*} {f : A ⊕ U →. B ⊕ U}
    (hwf : WellFounded (fun u' u : U ↦ Sum.inr u' ∈ f (.inr u)))
    (hdom : ∀ x : A ⊕ U, (f x).Dom) : (coproductTrace f).Dom = Set.univ := by
  ext a; simp only [Set.mem_univ, iff_true]; rcases e : (f (.inl a)).get (hdom (.inl a)) with b | u
  · exact Part.dom_iff_mem.mpr ⟨b, (mem_coproductTrace_iff f a b).mpr (Or.inl ⟨hdom _, e⟩)⟩
  · obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (fix_dom_of_wellFounded hwf (fun x ↦ hdom (.inr x)) u)
    exact Part.dom_iff_mem.mpr ⟨b, (mem_coproductTrace_iff f a b).mpr (Or.inr ⟨u, ⟨hdom _, e⟩, hb⟩)⟩

/-- Total internal feedback resolver extracted from `PFun.fix` under well-foundedness. -/
noncomputable def coproductFixTotal {A B U : Type*} (f : A ⊕ U →. B ⊕ U)
    (hwf : WellFounded (fun u' u : U ↦ Sum.inr u' ∈ f (.inr u)))
    (hdom : ∀ x : A ⊕ U, (f x).Dom) (u : U) : B :=
  (PFun.fix (fun x ↦ f (.inr x)) u).get (fix_dom_of_wellFounded hwf (fun y ↦ hdom (.inr y)) u)

/-- Total traced map `A → B` extracted from `coproductTrace f` under well-foundedness. -/
noncomputable def coproductTraceTotal {A B U : Type*} (f : A ⊕ U →. B ⊕ U)
    (hwf : WellFounded (fun u' u : U ↦ Sum.inr u' ∈ f (.inr u)))
    (hdom : ∀ x : A ⊕ U, (f x).Dom) (a : A) : B :=
  (coproductTrace f a).get
    ((Set.ext_iff.mp (coproductTrace_dom_eq_univ_of_wellFounded hwf hdom) a).mpr trivial)

/-- `coproductFixTotal` satisfies the internal feedback fixed-point equation. -/
theorem coproductFixTotal_eq_sum_elim {A B U : Type*} (f : A ⊕ U →. B ⊕ U)
    (hwf : WellFounded (fun u' u : U ↦ Sum.inr u' ∈ f (.inr u)))
    (hdom : ∀ x : A ⊕ U, (f x).Dom) (u : U) : coproductFixTotal f hwf hdom u =
      Sum.elim id (coproductFixTotal f hwf hdom) ((f (.inr u)).get (hdom (.inr u))) := by
  have hm : coproductFixTotal f hwf hdom u ∈ PFun.fix (fun x ↦ f (.inr x)) u := Part.get_mem _
  rcases e : (f (.inr u)).get (hdom (.inr u)) with b | u'
  exacts [Part.mem_unique hm (PFun.fix_stop ⟨hdom _, e⟩),
    Part.mem_unique hm (PFun.mem_fix_iff.mpr (Or.inr ⟨u', ⟨hdom _, e⟩, Part.get_mem _⟩))]

/-- `coproductTraceTotal` satisfies the external feedback fixed-point equation. -/
theorem coproductTraceTotal_eq_sum_elim {A B U : Type*} (f : A ⊕ U →. B ⊕ U)
    (hwf : WellFounded (fun u' u : U ↦ Sum.inr u' ∈ f (.inr u)))
    (hdom : ∀ x : A ⊕ U, (f x).Dom) (a : A) : coproductTraceTotal f hwf hdom a =
      Sum.elim id (coproductFixTotal f hwf hdom) ((f (.inl a)).get (hdom (.inl a))) := by
  have hm : coproductTraceTotal f hwf hdom a ∈ coproductTrace f a := Part.get_mem _
  rcases e : (f (.inl a)).get (hdom (.inl a)) with b | u
  exacts [Part.mem_unique hm ((mem_coproductTrace_iff f a b).mpr (Or.inl ⟨hdom _, e⟩)),
    Part.mem_unique hm ((mem_coproductTrace_iff f a _).mpr (Or.inr ⟨u, ⟨hdom _, e⟩,
      Part.get_mem _⟩))]

private lemma wf_of_total {A B U : Type*} {f : A ⊕ U → B ⊕ U}
    (hwf : WellFounded (fun u' u : U ↦ f (.inr u) = .inr u')) :
    WellFounded (fun u' u : U ↦ Sum.inr u' ∈ (f : A ⊕ U →. B ⊕ U) (.inr u)) :=
  Subrelation.wf (fun h ↦ (Part.mem_some_iff.mp h).symm) hwf

/-- Total map with well-founded feedback has `(coproductTotalTrace f).Dom = Set.univ`. -/
theorem coproductTotalTrace_dom_eq_univ_of_wellFounded {A B U : Type*} {f : A ⊕ U → B ⊕ U}
    (hwf : WellFounded (fun u' u : U ↦ f (.inr u) = .inr u')) :
    (coproductTotalTrace f).Dom = Set.univ :=
  coproductTrace_dom_eq_univ_of_wellFounded (wf_of_total hwf) (fun _ ↦ trivial)

/-- Total function `A → B` extracted from a well-founded total feedback map `A ⊕ U → B ⊕ U`. -/
noncomputable def coproductTotalTraceTotal {A B U : Type*} (f : A ⊕ U → B ⊕ U)
    (hwf : WellFounded (fun u' u : U ↦ f (.inr u) = .inr u')) (a : A) : B :=
  coproductTraceTotal (f : A ⊕ U →. B ⊕ U) (wf_of_total hwf) (fun _ ↦ trivial) a

/-- Fixed-point characterization of `coproductTotalTraceTotal` for total feedback maps. -/
theorem coproductTotalTraceTotal_eq {A B U : Type*} (f : A ⊕ U → B ⊕ U)
    (hwf : WellFounded (fun u' u : U ↦ f (.inr u) = .inr u')) :
    ∃ k : U → B, (∀ a : A, coproductTotalTraceTotal f hwf a = Sum.elim id k (f (.inl a))) ∧
      (∀ u : U, k u = Sum.elim id k (f (.inr u))) := by
  use coproductFixTotal (f : A ⊕ U →. B ⊕ U) (wf_of_total hwf) (fun _ ↦ trivial)
  exact ⟨fun a ↦ by simpa [coproductTotalTraceTotal, PFun.coe_val] using
      coproductTraceTotal_eq_sum_elim _ (wf_of_total hwf) (fun _ ↦ trivial) a,
    fun u ↦ by simpa [PFun.coe_val] using
      coproductFixTotal_eq_sum_elim _ (wf_of_total hwf) (fun _ ↦ trivial) u⟩

/-- Terminating feedback witness on `Bool ⊕ Fin 2`. -/
def sampleTerminatingFeedback : Bool ⊕ Fin 2 → Bool ⊕ Fin 2
  | .inl true => .inl true | .inl false => .inr 0 | .inr 0 => .inr 1 | .inr 1 => .inl false

/-- Well-foundedness of `sampleTerminatingFeedback`. -/
theorem sampleTerminatingFeedback_wf :
    WellFounded (fun u' u : Fin 2 ↦ sampleTerminatingFeedback (.inr u) = .inr u') :=
  ⟨fun u ↦ by
    have h1 : Acc (fun u' u : Fin 2 ↦ sampleTerminatingFeedback (.inr u) = .inr u') 1 :=
      ⟨1, fun _ hv ↦ by simp [sampleTerminatingFeedback] at hv⟩
    fin_cases u; exacts [⟨0, fun _ hv ↦ by
      simp only [sampleTerminatingFeedback, Sum.inr.injEq] at hv; subst hv; exact h1⟩, h1]⟩

/-- Termination and concrete output evaluation of `sampleTerminatingFeedback`. -/
theorem sampleTerminatingFeedback_spec :
    (coproductTotalTrace sampleTerminatingFeedback).Dom = Set.univ ∧
    true ∈ coproductTotalTrace sampleTerminatingFeedback true ∧
    false ∈ coproductTotalTrace sampleTerminatingFeedback false :=
  ⟨coproductTotalTrace_dom_eq_univ_of_wellFounded sampleTerminatingFeedback_wf,
    (mem_coproductTrace_iff _ _ _).mpr (Or.inl (by simp [sampleTerminatingFeedback])),
    (mem_coproductTrace_iff _ _ _).mpr (Or.inr ⟨0, by simp [sampleTerminatingFeedback],
      PFun.mem_fix_iff.mpr (Or.inr ⟨1, by simp [sampleTerminatingFeedback],
        PFun.fix_stop (by simp [sampleTerminatingFeedback])⟩)⟩)⟩

/-- Non-terminating feedback witness on `Bool ⊕ Fin 2`: `inl _ ↦ inr 0 ↔ inr 1`. -/
def sampleLoopingFeedback : Bool ⊕ Fin 2 → Bool ⊕ Fin 2
  | .inl _ => .inr 0 | .inr 0 => .inr 1 | .inr 1 => .inr 0

/-- Divergence and non-well-foundedness of `sampleLoopingFeedback`. -/
theorem sampleLoopingFeedback_diverges :
    (∀ a : Bool, ¬ (coproductTotalTrace sampleLoopingFeedback a).Dom) ∧
    (coproductTotalTrace sampleLoopingFeedback).Dom ≠ Set.univ ∧
    ¬ WellFounded (fun u' u : Fin 2 ↦ sampleLoopingFeedback (.inr u) = .inr u') := by
  have hnotdom : ∀ a : Bool, ¬ (coproductTotalTrace sampleLoopingFeedback a).Dom := by
    intro a hdom; obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hdom
    rw [coproductTotalTrace_apply, mem_coproductTrace_iff] at hb
    rcases hb with h | ⟨u, _, hfix⟩ <;> [simp [sampleLoopingFeedback] at h; skip]
    refine PFun.fixInduction' hfix (C := fun _ ↦ False) ?_ (fun _ _ _ _ ih ↦ ih)
    intro u₀ hu₀; fin_cases u₀ <;> simp [sampleLoopingFeedback] at hu₀
  refine ⟨hnotdom, ?_, fun hwf ↦ ?_⟩
  · by_contra heq; exact hnotdom true ((Set.ext_iff.mp heq true).mpr trivial)
  · exact (fun u (hacc : Acc (fun u' u : Fin 2 ↦ sampleLoopingFeedback (.inr u) = .inr u') u) ↦
      by induction hacc with | intro x _ ih => fin_cases x <;> [exact ih 1 rfl; exact ih 0 rfl])
      0 (hwf.apply 0)
end WellFoundedTermination

/-! ### Part 2: Joyal Finite Combinatorial Species, EGF Homomorphism, and Burnside Orbits -/

section SpeciesCore
/-- A finite-label Joyal combinatorial species `FiniteLabelSpecies.{v}`. -/
structure FiniteLabelSpecies where
  /-- Type of `F`-structures on a finite label set `I`. -/
  Obj : (I : Type) → [Fintype I] → Type v
  /-- Finiteness witness for `F.Obj I`. -/
  fintypeObj : ∀ (I : Type) [Fintype I], Fintype (Obj I)
  /-- Transport of structures along a bijection `I ≃ I'`. -/
  mapEquiv : {I I' : Type} → [Fintype I] → [Fintype I'] → (I ≃ I') → Obj I → Obj I'
  /-- Functoriality on identity bijections. -/
  mapEquiv_refl : ∀ {I : Type} [Fintype I] (s : Obj I), mapEquiv (Equiv.refl I) s = s
  /-- Functoriality on compositions of bijections. -/
  mapEquiv_trans : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (e₁ : I ≃ J) (e₂ : J ≃ K) (s : Obj I), mapEquiv (e₁.trans e₂) s = mapEquiv e₂ (mapEquiv e₁ s)
attribute [simp] FiniteLabelSpecies.mapEquiv_refl
/-- Canonical `Fintype` instance on `F.Obj I`. -/
instance instFintypeSpeciesObj (F : FiniteLabelSpecies.{v}) (I : Type) [Fintype I] :
    Fintype (F.Obj I) := F.fintypeObj I

/-- Transporting along `e` then `e.symm` recovers the structure. -/
@[simp] theorem mapEquiv_symm_mapEquiv (F : FiniteLabelSpecies.{v}) {I I' : Type} [Fintype I]
    [Fintype I'] (e : I ≃ I') (s : F.Obj I) : F.mapEquiv e.symm (F.mapEquiv e s) = s := by
  rw [← F.mapEquiv_trans, Equiv.self_trans_symm, F.mapEquiv_refl]

/-- Transporting along `e.symm` then `e` recovers the structure. -/
@[simp] theorem mapEquiv_mapEquiv_symm (F : FiniteLabelSpecies.{v}) {I I' : Type} [Fintype I]
    [Fintype I'] (e : I ≃ I') (s : F.Obj I') : F.mapEquiv e (F.mapEquiv e.symm s) = s := by
  rw [← F.mapEquiv_trans, Equiv.symm_trans_self, F.mapEquiv_refl]

/-- Equivalence `F.Obj I ≃ F.Obj I'` induced by `e : I ≃ I'`. -/
def transport (F : FiniteLabelSpecies.{v}) {I I' : Type} [Fintype I] [Fintype I']
    (e : I ≃ I') : F.Obj I ≃ F.Obj I' :=
  ⟨F.mapEquiv e, F.mapEquiv e.symm, mapEquiv_symm_mapEquiv F e, mapEquiv_mapEquiv_symm F e⟩

/-- Evaluation of `transport F e`. -/
@[simp, grind =] theorem transport_apply (F : FiniteLabelSpecies.{v}) {I I' : Type} [Fintype I]
    [Fintype I'] (e : I ≃ I') (s : F.Obj I) : transport F e s = F.mapEquiv e s := by rfl

/-- Evaluation of `(transport F e).symm`. -/
@[simp, grind =] theorem transport_symm_apply (F : FiniteLabelSpecies.{v}) {I I' : Type}
    [Fintype I] [Fintype I'] (e : I ≃ I') (s : F.Obj I') :
    (transport F e).symm s = F.mapEquiv e.symm s := by rfl

/-- Cardinality `|F[n]|` of `F`-structures on `Fin n`. -/
def card (F : FiniteLabelSpecies.{v}) (n : ℕ) : ℕ := Fintype.card (F.Obj (Fin n))

/-- Definitional unfolding of `card`. -/
theorem card_def (F : FiniteLabelSpecies.{v}) (n : ℕ) :
    card F n = Fintype.card (F.Obj (Fin n)) := by rfl

/-- Equivalent label sets carry equinumerous sets of `F`-structures. -/
theorem card_eq_of_equiv (F : FiniteLabelSpecies.{v}) {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) : Fintype.card (F.Obj I) = Fintype.card (F.Obj J) :=
  Fintype.card_congr (transport F e)

/-- Cardinality of `F.Obj I` depends only on `Fintype.card I`. -/
theorem card_obj_eq_card (F : FiniteLabelSpecies.{v}) (I : Type) [Fintype I] :
    Fintype.card (F.Obj I) = card F (Fintype.card I) := card_eq_of_equiv F (Fintype.equivFin I)
end SpeciesCore

section SpeciesConstructors
/-- Empty species `0`. -/
def speciesZero : FiniteLabelSpecies.{0} :=
  ⟨fun _ _ ↦ Empty, fun _ _ ↦ inferInstance, fun _ x ↦ x, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Unit species `1`. -/
def speciesOne : FiniteLabelSpecies.{0} :=
  ⟨fun I _ ↦ { _u : Unit // Fintype.card I = 0 }, fun _ _ ↦ inferInstance,
   fun e x ↦ ⟨x.1, (Fintype.card_congr e).symm.trans x.2⟩, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Singleton species `X`. -/
def speciesX : FiniteLabelSpecies.{0} :=
  ⟨fun I _ ↦ { _x : I // Fintype.card I = 1 }, fun _ _ ↦ inferInstance,
   fun e x ↦ ⟨e x.1, (Fintype.card_congr e).symm.trans x.2⟩, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Uniform species of sets `E`. -/
def speciesSet : FiniteLabelSpecies.{0} :=
  ⟨fun _ _ ↦ Unit, fun _ _ ↦ inferInstance, fun _ x ↦ x, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Species of permutations `S`, with conjugation transport. -/
noncomputable def speciesPerm : FiniteLabelSpecies.{0} :=
  ⟨fun I _ ↦ Equiv.Perm I, fun I _ ↦ by let _ := Classical.decEq I; exact inferInstance,
   fun e π ↦ e.symm.trans (π.trans e), fun _ ↦ Equiv.ext fun _ ↦ rfl,
   fun _ _ _ ↦ Equiv.ext fun _ ↦ rfl⟩

/-- Combinatorial sum `F + G` given by `F[I] ⊕ G[I]`. -/
def speciesAdd (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v}) :
    FiniteLabelSpecies.{max u v} :=
  ⟨fun I _ ↦ F.Obj I ⊕ G.Obj I, fun _ _ ↦ inferInstance,
   fun e ↦ Sum.map (F.mapEquiv e) (G.mapEquiv e), fun s ↦ by cases s <;> simp,
   fun _ _ s ↦ by cases s <;> simp [F.mapEquiv_trans, G.mapEquiv_trans]⟩

@[instance_reducible] private noncomputable def complFintype {I : Type} [Fintype I]
    (A : Finset I) : Fintype { x : I // x ∉ A } :=
  @Subtype.fintype I (fun x ↦ x ∉ A) (fun _ ↦ Classical.propDecidable _) inferInstance

@[instance_reducible] private noncomputable def complSumUnitFintype {I : Type} [Fintype I]
    (A : Finset I) : Fintype ({ x : I // x ∉ A } ⊕ Unit) :=
  @instFintypeSum _ Unit (complFintype A) inferInstance

private noncomputable def finsetMapEquiv {I I' : Type} (e : I ≃ I') (A : Finset I) :
    A ≃ A.map e.toEmbedding :=
  ⟨fun x ↦ ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩,
   fun y ↦ ⟨e.symm y.1, Finset.mem_map_equiv.mp y.2⟩,
   fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩

private def finsetComplMapEquiv {I I' : Type} (e : I ≃ I') (A : Finset I) :
    { x : I // x ∉ A } ≃ { y : I' // y ∉ A.map e.toEmbedding } :=
  ⟨fun x ↦ ⟨e x.1, fun h ↦ x.2 (by simpa using Finset.mem_map_equiv.mp h)⟩,
   fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (Finset.mem_map_equiv.mpr (by simpa using h))⟩,
   fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩

private lemma speciesMul_sigma_eq {I : Type} [Fintype I]
    {F : FiniteLabelSpecies.{u}} {G : FiniteLabelSpecies.{v}}
    {A₁ A₂ : Finset I} (hA : A₁ = A₂) {f₁ : F.Obj A₁} {f₂ : F.Obj A₂}
    {g₁ : @G.Obj { x : I // x ∉ A₁ } (complFintype A₁)}
    {g₂ : @G.Obj { x : I // x ∉ A₂ } (complFintype A₂)}
    (hf : F.mapEquiv (Equiv.subtypeEquiv (Equiv.refl I) fun _ ↦ by subst hA; rfl) f₁ = f₂)
    (hg : @G.mapEquiv _ _ (complFintype A₁) (complFintype A₂)
      (Equiv.subtypeEquiv (Equiv.refl I) fun _ ↦ by subst hA; rfl) g₁ = g₂) :
    (⟨A₁, f₁, g₁⟩ : (A : Finset I) × F.Obj A ×
      @G.Obj { x : I // x ∉ A } (complFintype A)) = ⟨A₂, f₂, g₂⟩ := by
  subst hA; rw [show Equiv.subtypeEquiv (Equiv.refl I) (fun _ ↦ Iff.rfl) = Equiv.refl _ from
    Equiv.ext fun _ ↦ rfl] at hf hg
  rw [F.mapEquiv_refl] at hf; rw [@G.mapEquiv_refl _ (complFintype A₁)] at hg; subst hf hg; rfl

/-- Combinatorial product `F * G` partitioning `I` into `(A, I \ A)`. -/
noncomputable def speciesMul (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v}) :
    FiniteLabelSpecies.{max u v} where
  Obj I _ := (A : Finset I) × F.Obj A × @G.Obj { x : I // x ∉ A } (complFintype A)
  fintypeObj I _ :=
    let _ := Classical.decEq I
    let _ : ∀ A : Finset I, Fintype (F.Obj A × @G.Obj _ (complFintype A)) := fun A ↦
      @instFintypeProd _ _ (F.fintypeObj A) (@G.fintypeObj _ (complFintype A))
    inferInstance
  mapEquiv e s := ⟨s.1.map e.toEmbedding, F.mapEquiv (finsetMapEquiv e s.1) s.2.1,
    @G.mapEquiv _ _ (complFintype s.1) (complFintype (s.1.map e.toEmbedding))
      (finsetComplMapEquiv e s.1) s.2.2⟩
  mapEquiv_refl {I} _ s := speciesMul_sigma_eq (by ext; simp)
    (by rw [← F.mapEquiv_trans, show (finsetMapEquiv (Equiv.refl I) s.1).trans (Equiv.subtypeEquiv
        (Equiv.refl I) fun _ ↦ by simp) = Equiv.refl _ from Equiv.ext fun _ ↦ Subtype.ext rfl,
      F.mapEquiv_refl])
    (by rw [← @G.mapEquiv_trans _ _ _ (complFintype _) (complFintype _) (complFintype _),
        show (finsetComplMapEquiv (Equiv.refl I) s.1).trans (Equiv.subtypeEquiv (Equiv.refl I)
          fun _ ↦ by simp) = Equiv.refl _ from Equiv.ext fun _ ↦ Subtype.ext rfl,
      @G.mapEquiv_refl _ (complFintype _)])
  mapEquiv_trans _ _ _ := speciesMul_sigma_eq (by ext x; simp only [Finset.mem_map_equiv]; rfl)
    (by rw [← F.mapEquiv_trans, ← F.mapEquiv_trans]; congr 1)
    (by rw [← @G.mapEquiv_trans _ _ _ (complFintype _) (complFintype _) (complFintype _),
      ← @G.mapEquiv_trans _ _ _ (complFintype _) (complFintype _) (complFintype _)]; congr 1)

/-- Pointed derivative species `∂F` given by `F[I ⊕ Unit]`. -/
def speciesDeriv (F : FiniteLabelSpecies.{u}) : FiniteLabelSpecies.{u} where
  Obj I _ := F.Obj (I ⊕ Unit); fintypeObj _ _ := inferInstance
  mapEquiv e := F.mapEquiv (Equiv.sumCongr e (Equiv.refl Unit))
  mapEquiv_refl _ := by rw [Equiv.sumCongr_refl, F.mapEquiv_refl]
  mapEquiv_trans e₁ e₂ _ := by rw [← F.mapEquiv_trans, Equiv.sumCongr_trans, Equiv.refl_trans]

/-- Fiber description of `speciesZero`. -/
theorem speciesZero_Obj_def (I : Type) [Fintype I] : speciesZero.Obj I = Empty := by rfl

/-- Fiber description of `speciesOne`. -/
theorem speciesOne_Obj_def (I : Type) [Fintype I] :
    speciesOne.Obj I = { _u : Unit // Fintype.card I = 0 } := by rfl

/-- Fiber description of `speciesX`. -/
theorem speciesX_Obj_def (I : Type) [Fintype I] :
    speciesX.Obj I = { _x : I // Fintype.card I = 1 } := by rfl

/-- Fiber description of `speciesSet`. -/
theorem speciesSet_Obj_def (I : Type) [Fintype I] : speciesSet.Obj I = Unit := by rfl

/-- Fiber description of `speciesPerm`. -/
theorem speciesPerm_Obj_def (I : Type) [Fintype I] : speciesPerm.Obj I = Equiv.Perm I := by rfl

/-- Fiber description of `speciesAdd`. -/
theorem speciesAdd_Obj_def (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v})
    (I : Type) [Fintype I] : (speciesAdd F G).Obj I = (F.Obj I ⊕ G.Obj I) := by rfl

/-- Fiber description of `speciesDeriv`. -/
theorem speciesDeriv_Obj_def (F : FiniteLabelSpecies.{u}) (I : Type) [Fintype I] :
    (speciesDeriv F).Obj I = F.Obj (I ⊕ Unit) := by rfl

/-- Natural isomorphism of finite-label species. -/
structure SpeciesEquiv (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v}) :
    Type (max 1 u v) where
  /-- Component bijection on every finite label type `I`. -/
  equiv : ∀ (I : Type) [Fintype I], F.Obj I ≃ G.Obj I
  /-- Naturality with respect to label bijections `I ≃ I'`. -/
  naturality : ∀ {I I' : Type} [Fintype I] [Fintype I'] (e : I ≃ I') (s : F.Obj I),
    equiv I' (F.mapEquiv e s) = G.mapEquiv e (equiv I s)

/-- Componentwise extensionality for natural equivalences of finite-label species. -/
@[ext] theorem SpeciesEquiv.ext {F : FiniteLabelSpecies.{u}} {G : FiniteLabelSpecies.{v}}
    {α β : SpeciesEquiv F G}
    (h : ∀ (I : Type) [Fintype I] (s : F.Obj I), α.equiv I s = β.equiv I s) : α = β := by
  cases α; cases β; congr 1
  funext I _; exact Equiv.ext (h I)

/-- Reflexivity of `SpeciesEquiv`. -/
def SpeciesEquiv.refl (F : FiniteLabelSpecies.{u}) : SpeciesEquiv F F :=
  ⟨fun I _ ↦ Equiv.refl (F.Obj I), fun _ _ ↦ rfl⟩

/-- Symmetry of `SpeciesEquiv`. -/
def SpeciesEquiv.symm {F : FiniteLabelSpecies.{u}} {G : FiniteLabelSpecies.{v}}
    (α : SpeciesEquiv F G) : SpeciesEquiv G F :=
  ⟨fun I _ ↦ (α.equiv I).symm, fun {I I'} _ _ e s ↦ (α.equiv I').injective
    (by rw [Equiv.apply_symm_apply, α.naturality, Equiv.apply_symm_apply])⟩

/-- Transitivity of `SpeciesEquiv`. -/
def SpeciesEquiv.trans {F : FiniteLabelSpecies.{u}} {G : FiniteLabelSpecies.{v}}
    {H : FiniteLabelSpecies.{w}} (α : SpeciesEquiv F G) (β : SpeciesEquiv G H) :
    SpeciesEquiv F H :=
  ⟨fun I _ ↦ (α.equiv I).trans (β.equiv I),
   fun e s ↦ by simp only [Equiv.trans_apply, α.naturality, β.naturality]⟩

/-- Equivalent species have equal cardinality sequences. -/
theorem SpeciesEquiv.card_eq {F : FiniteLabelSpecies.{u}} {G : FiniteLabelSpecies.{v}}
    (α : SpeciesEquiv F G) (n : ℕ) : card F n = card G n := Fintype.card_congr (α.equiv (Fin n))
end SpeciesConstructors

section CategorySpeciesBridge
/-- View a finite-label species `F` as a coordinate-free `CategoryTheory.Species` by choosing
`Fintype.ofFinite I` on each finite set `I` and transporting contravariantly along `e.symm`. -/
@[expose] noncomputable def FiniteLabelSpecies.toCategorySpecies
    (F : FiniteLabelSpecies.{v}) : CategoryTheory.Species.{v} where
  Obj I _ := @F.Obj I (Fintype.ofFinite I)
  reindex {_ _} _ _ e s := @F.mapEquiv _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) e.symm s
  reindex_refl {_} _ s := by
    rw [Equiv.refl_symm]
    exact @F.mapEquiv_refl _ (Fintype.ofFinite _) s
  reindex_trans {_ _ _} _ _ _ e₁ e₂ s := by
    rw [Equiv.symm_trans]
    exact @F.mapEquiv_trans _ _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) (Fintype.ofFinite _)
      e₂.symm e₁.symm s

/-- Fiber object of `F.toCategorySpecies` on a finite type `I`. -/
@[simp] theorem FiniteLabelSpecies.toCategorySpecies_obj (F : FiniteLabelSpecies.{v})
    (I : Type) [Finite I] : F.toCategorySpecies.Obj I = @F.Obj I (Fintype.ofFinite I) := rfl

/-- Contravariant reindexing action of `F.toCategorySpecies` along `e : I' ≃ I`. -/
@[simp] theorem FiniteLabelSpecies.toCategorySpecies_reindex (F : FiniteLabelSpecies.{v})
    {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (s : @F.Obj I (Fintype.ofFinite I)) :
    F.toCategorySpecies.reindex e s =
      @F.mapEquiv I I' (Fintype.ofFinite I) (Fintype.ofFinite I') e.symm s := rfl

/-- Canonical `Fintype` instance on `F.toCategorySpecies.Obj I` for any `[Finite I]`. -/
noncomputable instance instFintypeToCategorySpeciesObj (F : FiniteLabelSpecies.{v})
    (I : Type) [Finite I] : Fintype (F.toCategorySpecies.Obj I) :=
  @F.fintypeObj I (Fintype.ofFinite I)

/-- Natural equivalence of finite-label species induces a categorical isomorphism in
`CategoryTheory.Species`. -/
noncomputable def SpeciesEquiv.toCategorySpeciesIso
    {F : FiniteLabelSpecies.{v}} {G : FiniteLabelSpecies.{v}} (α : SpeciesEquiv F G) :
    F.toCategorySpecies ≅ G.toCategorySpecies :=
  CategoryTheory.Species.isoMk
    (fun {I} _ ↦ @α.equiv I (Fintype.ofFinite I))
    (fun {I I'} _ _ σ s ↦
      @α.naturality I I' (Fintype.ofFinite I) (Fintype.ofFinite I') σ.symm s)

/-- Forward component of `SpeciesEquiv.toCategorySpeciesIso`. -/
@[simp] theorem SpeciesEquiv.toCategorySpeciesIso_hom_app
    {F : FiniteLabelSpecies.{v}} {G : FiniteLabelSpecies.{v}} (α : SpeciesEquiv F G)
    {I : Type} [Finite I] (s : @F.Obj I (Fintype.ofFinite I)) :
    α.toCategorySpeciesIso.hom.app s = @α.equiv I (Fintype.ofFinite I) s := by rfl

/-- Inverse component of `SpeciesEquiv.toCategorySpeciesIso`. -/
@[simp] theorem SpeciesEquiv.toCategorySpeciesIso_inv_app
    {F : FiniteLabelSpecies.{v}} {G : FiniteLabelSpecies.{v}} (α : SpeciesEquiv F G)
    {I : Type} [Finite I] (s : @G.Obj I (Fintype.ofFinite I)) :
    α.toCategorySpeciesIso.inv.app s = (@α.equiv I (Fintype.ofFinite I)).symm s := by rfl

/-- `SpeciesEquiv.toCategorySpeciesIso` sends `SpeciesEquiv.refl` to `Iso.refl`. -/
theorem SpeciesEquiv.toCategorySpeciesIso_refl (F : FiniteLabelSpecies.{v}) :
    (SpeciesEquiv.refl F).toCategorySpeciesIso =
      CategoryTheory.Iso.refl F.toCategorySpecies :=
  CategoryTheory.Iso.ext (CategoryTheory.Species.hom_ext fun _ ↦ rfl)

/-- `SpeciesEquiv.toCategorySpeciesIso` preserves symmetry (`Iso.symm`). -/
theorem SpeciesEquiv.toCategorySpeciesIso_symm
    {F : FiniteLabelSpecies.{v}} {G : FiniteLabelSpecies.{v}} (α : SpeciesEquiv F G) :
    α.symm.toCategorySpeciesIso = α.toCategorySpeciesIso.symm :=
  CategoryTheory.Iso.ext (CategoryTheory.Species.hom_ext fun _ ↦ rfl)

/-- `SpeciesEquiv.toCategorySpeciesIso` preserves composition (`≪≫`). -/
theorem SpeciesEquiv.toCategorySpeciesIso_trans
    {F : FiniteLabelSpecies.{v}} {G : FiniteLabelSpecies.{v}} {H : FiniteLabelSpecies.{v}}
    (α : SpeciesEquiv F G) (β : SpeciesEquiv G H) :
    (α.trans β).toCategorySpeciesIso = α.toCategorySpeciesIso ≪≫ β.toCategorySpeciesIso :=
  CategoryTheory.Iso.ext (CategoryTheory.Species.hom_ext fun _ ↦ rfl)

/-- Convert a coordinate-free `CategoryTheory.Species` equipped with finite-component witnesses
into a `FiniteLabelSpecies`. -/
@[expose] def FiniteLabelSpecies.ofCategorySpecies (S : CategoryTheory.Species.{v})
    (hfin : ∀ (I : Type) [Fintype I], Fintype (S.Obj I)) : FiniteLabelSpecies.{v} where
  Obj I _ := S.Obj I
  fintypeObj I _ := hfin I
  mapEquiv {_ _} _ _ e s := S.reindex e.symm s
  mapEquiv_refl {_} _ s := by
    rw [Equiv.refl_symm]
    exact S.reindex_refl s
  mapEquiv_trans {_ _ _} _ _ _ e₁ e₂ s := by
    rw [Equiv.symm_trans]
    exact S.reindex_trans e₂.symm e₁.symm s

/-- Fiber object of `FiniteLabelSpecies.ofCategorySpecies S hfin`. -/
@[simp] theorem FiniteLabelSpecies.ofCategorySpecies_obj (S : CategoryTheory.Species.{v})
    (hfin : ∀ (I : Type) [Fintype I], Fintype (S.Obj I)) (I : Type) [Fintype I] :
    (FiniteLabelSpecies.ofCategorySpecies S hfin).Obj I = S.Obj I := rfl

/-- Transport map of `FiniteLabelSpecies.ofCategorySpecies S hfin` along `e : I ≃ I'`. -/
@[simp] theorem FiniteLabelSpecies.ofCategorySpecies_mapEquiv (S : CategoryTheory.Species.{v})
    (hfin : ∀ (I : Type) [Fintype I], Fintype (S.Obj I)) {I I' : Type} [Fintype I] [Fintype I']
    (e : I ≃ I') (s : S.Obj I) :
    (FiniteLabelSpecies.ofCategorySpecies S hfin).mapEquiv e s = S.reindex e.symm s := rfl

private def objEquivOfFintypeEq (F : FiniteLabelSpecies.{v}) {I : Type}
    (inst₁ inst₂ : Fintype I) : @F.Obj I inst₁ ≃ @F.Obj I inst₂ :=
  Equiv.cast (congrArg (@F.Obj I) (Subsingleton.elim inst₁ inst₂))

private theorem objEquivOfFintypeEq_naturality (F : FiniteLabelSpecies.{v}) {I I' : Type}
    (inst₁ inst₂ : Fintype I) (inst₁' inst₂' : Fintype I') (e : I ≃ I')
    (s : @F.Obj I inst₁) :
    objEquivOfFintypeEq F inst₁' inst₂' (@F.mapEquiv I I' inst₁ inst₁' e s) =
      @F.mapEquiv I I' inst₂ inst₂' e (objEquivOfFintypeEq F inst₁ inst₂ s) := by
  obtain rfl := Subsingleton.elim inst₁ inst₂
  obtain rfl := Subsingleton.elim inst₁' inst₂'
  rfl

/-- Natural equivalence between `ofCategorySpecies F.toCategorySpecies hfin` and `F`,
reconciling `Fintype.ofFinite I` with the ambient `[Fintype I]` instance. -/
noncomputable def FiniteLabelSpecies.ofCategorySpeciesToCategorySpeciesEquiv
    (F : FiniteLabelSpecies.{v})
    (hfin : ∀ (I : Type) [Fintype I], Fintype (F.toCategorySpecies.Obj I)) :
    SpeciesEquiv (FiniteLabelSpecies.ofCategorySpecies F.toCategorySpecies hfin) F where
  equiv I instI := objEquivOfFintypeEq F (Fintype.ofFinite I) instI
  naturality {_ _} instI instI' e s :=
    objEquivOfFintypeEq_naturality F (Fintype.ofFinite _) instI (Fintype.ofFinite _) instI' e s

/-- Round-trip isomorphism `(ofCategorySpecies S hfin).toCategorySpecies ≅ S` in
`CategoryTheory.Species`. -/
noncomputable def FiniteLabelSpecies.toCategorySpeciesOfCategorySpeciesIso
    (S : CategoryTheory.Species.{v})
    (hfin : ∀ (I : Type) [Fintype I], Fintype (S.Obj I)) :
    (FiniteLabelSpecies.ofCategorySpecies S hfin).toCategorySpecies ≅ S :=
  CategoryTheory.Species.isoMk (fun {_} _ ↦ Equiv.refl _) (fun _ _ ↦ rfl)

/-- Categorical isomorphism in `CategoryTheory.Species` induces a natural equivalence of
`FiniteLabelSpecies`. -/
def FiniteLabelSpecies.speciesEquivOfIso {S₁ S₂ : CategoryTheory.Species.{v}}
    (e : S₁ ≅ S₂) (h₁ : ∀ (I : Type) [Fintype I], Fintype (S₁.Obj I))
    (h₂ : ∀ (I : Type) [Fintype I], Fintype (S₂.Obj I)) :
    SpeciesEquiv (FiniteLabelSpecies.ofCategorySpecies S₁ h₁)
      (FiniteLabelSpecies.ofCategorySpecies S₂ h₂) where
  equiv _ _ :=
    ⟨fun s ↦ e.hom.app s, fun s ↦ e.inv.app s,
     fun s ↦ congrArg (fun k : S₁ ⟶ S₁ ↦ k.app s) e.hom_inv_id,
     fun s ↦ congrArg (fun k : S₂ ⟶ S₂ ↦ k.app s) e.inv_hom_id⟩
  naturality {_ _} _ _ σ s := e.hom.map_reindex σ.symm s
end CategorySpeciesBridge

section CombinatorialLeibniz
private noncomputable def preimageInl {I : Type} (A : Finset (I ⊕ Unit)) : Finset I :=
  A.preimage Sum.inl Sum.inl_injective.injOn

@[local simp]
private lemma mem_preimageInl {I : Type} (A : Finset (I ⊕ Unit)) (i : I) :
    i ∈ preimageInl A ↔ Sum.inl i ∈ A := Finset.mem_preimage

private def finsetLiftInl {I : Type} (A₀ : Finset I) : Finset (I ⊕ Unit) :=
  A₀.map ⟨Sum.inl, Sum.inl_injective⟩

@[local simp]
private lemma mem_finsetLiftInl {I : Type} (A₀ : Finset I) (i : I) :
    Sum.inl i ∈ finsetLiftInl A₀ ↔ i ∈ A₀ := by simp [finsetLiftInl]

@[local simp]
private lemma not_mem_finsetLiftInl_inr {I : Type} (A₀ : Finset I) :
    Sum.inr () ∉ finsetLiftInl A₀ := by simp [finsetLiftInl]

private def finsetLiftInlWithUnit {I : Type} (A₀ : Finset I) : Finset (I ⊕ Unit) :=
  Finset.cons (Sum.inr ()) (finsetLiftInl A₀) (not_mem_finsetLiftInl_inr A₀)

@[local simp]
private lemma mem_finsetLiftInlWithUnit_inl {I : Type} (A₀ : Finset I) (i : I) :
    Sum.inl i ∈ finsetLiftInlWithUnit A₀ ↔ i ∈ A₀ := by simp [finsetLiftInlWithUnit]

@[local simp]
private lemma mem_finsetLiftInlWithUnit_inr {I : Type} (A₀ : Finset I) :
    Sum.inr () ∈ finsetLiftInlWithUnit A₀ := by simp [finsetLiftInlWithUnit]

private def sumSubtypeWithInr {I : Type} (P : I ⊕ Unit → Prop) (Q : I → Prop)
    (hQ : ∀ i, P (.inl i) ↔ Q i) (hr : P (.inr ())) : { x // P x } ≃ { i // Q i } ⊕ Unit :=
  ⟨fun | ⟨.inl i, hi⟩ => .inl ⟨i, (hQ i).mp hi⟩ | ⟨.inr (), _⟩ => .inr (),
   fun | .inl ⟨i, hi⟩ => ⟨.inl i, (hQ i).mpr hi⟩ | .inr () => ⟨.inr (), hr⟩,
   fun | ⟨.inl _, _⟩ => rfl | ⟨.inr (), _⟩ => rfl, fun | .inl _ | .inr () => rfl⟩

private def sumSubtypeWithoutInr {I : Type} (P : I ⊕ Unit → Prop) (Q : I → Prop)
    (hQ : ∀ i, P (.inl i) ↔ Q i) (hr : ¬ P (.inr ())) : { x // P x } ≃ { i // Q i } :=
  ⟨fun | ⟨.inl i, hi⟩ => ⟨i, (hQ i).mp hi⟩ | ⟨.inr (), h⟩ => absurd h hr,
   fun y ↦ ⟨.inl y.1, (hQ y.1).mpr y.2⟩,
   fun | ⟨.inl _, _⟩ => rfl | ⟨.inr (), h⟩ => absurd h hr, fun _ ↦ rfl⟩

private noncomputable def leibnizToFun (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v})
    (I : Type) [Fintype I] (s : (speciesDeriv (speciesMul F G)).Obj I) :
    (speciesAdd (speciesMul (speciesDeriv F) G) (speciesMul F (speciesDeriv G))).Obj I :=
  let _ := Classical.propDecidable (Sum.inr () ∈ s.1)
  if h : Sum.inr () ∈ s.1 then
    .inl ⟨preimageInl s.1, F.mapEquiv (sumSubtypeWithInr (· ∈ s.1) (· ∈ preimageInl s.1)
      (fun i ↦ (mem_preimageInl s.1 i).symm) h) s.2.1, @G.mapEquiv _ _ (complFintype s.1)
      (complFintype (preimageInl s.1)) (sumSubtypeWithoutInr (· ∉ s.1) (· ∉ preimageInl s.1)
        (fun i ↦ not_congr (mem_preimageInl s.1 i).symm) (not_not.mpr h)) s.2.2⟩
  else
    .inr ⟨preimageInl s.1, F.mapEquiv (sumSubtypeWithoutInr (· ∈ s.1) (· ∈ preimageInl s.1)
      (fun i ↦ (mem_preimageInl s.1 i).symm) h) s.2.1, @G.mapEquiv _ _ (complFintype s.1)
      (complSumUnitFintype (preimageInl s.1)) (sumSubtypeWithInr (· ∉ s.1) (· ∉ preimageInl s.1)
        (fun i ↦ not_congr (mem_preimageInl s.1 i).symm) h) s.2.2⟩

private noncomputable def leibnizInvFun (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v})
    (I : Type) [Fintype I] :
    (speciesAdd (speciesMul (speciesDeriv F) G) (speciesMul F (speciesDeriv G))).Obj I →
    (speciesDeriv (speciesMul F G)).Obj I
  | .inl s => ⟨finsetLiftInlWithUnit s.1, F.mapEquiv (sumSubtypeWithInr
      (· ∈ finsetLiftInlWithUnit s.1) (· ∈ s.1) (mem_finsetLiftInlWithUnit_inl s.1)
      (mem_finsetLiftInlWithUnit_inr s.1)).symm s.2.1,
    @G.mapEquiv _ _ (complFintype s.1) (complFintype (finsetLiftInlWithUnit s.1))
      (sumSubtypeWithoutInr (· ∉ finsetLiftInlWithUnit s.1) (· ∉ s.1)
        (fun i ↦ not_congr (mem_finsetLiftInlWithUnit_inl s.1 i))
        (not_not.mpr (mem_finsetLiftInlWithUnit_inr s.1))).symm s.2.2⟩
  | .inr s => ⟨finsetLiftInl s.1, F.mapEquiv (sumSubtypeWithoutInr (· ∈ finsetLiftInl s.1)
      (· ∈ s.1) (mem_finsetLiftInl s.1) (not_mem_finsetLiftInl_inr s.1)).symm s.2.1,
    @G.mapEquiv _ _ (complSumUnitFintype s.1) (complFintype (finsetLiftInl s.1))
      (sumSubtypeWithInr (· ∉ finsetLiftInl s.1) (· ∉ s.1)
        (fun i ↦ not_congr (mem_finsetLiftInl s.1 i)) (not_mem_finsetLiftInl_inr s.1)).symm s.2.2⟩

private lemma preimageInl_map_sumCongr {I I' : Type} (e : I ≃ I') (A : Finset (I ⊕ Unit)) :
    preimageInl (A.map (Equiv.sumCongr e (Equiv.refl Unit)).toEmbedding) =
      (preimageInl A).map e.toEmbedding := by
  ext i'; simp only [mem_preimageInl, Finset.mem_map, Equiv.coe_toEmbedding]; constructor
  · rintro ⟨x | ⟨⟩, hx, he⟩ <;> [skip; simp at he]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at he; exact ⟨x, hx, he⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨.inl i, hi, rfl⟩

private lemma mapEquiv_tri_refl (F : FiniteLabelSpecies.{u}) {I J K : Type}
    {instI : Fintype I} {instJ : Fintype J} {instK : Fintype K}
    (e₁ : I ≃ J) (e₂ : J ≃ K) (e₃ : K ≃ I) (h : ∀ x, e₃ (e₂ (e₁ x)) = x) (s : F.Obj I) :
    F.mapEquiv e₃ (F.mapEquiv e₂ (F.mapEquiv e₁ s)) = s := by
  rw [← F.mapEquiv_trans, ← F.mapEquiv_trans,
    show e₁.trans (e₂.trans e₃) = Equiv.refl I from Equiv.ext h, F.mapEquiv_refl]

private lemma mapEquiv_quad_eq (F : FiniteLabelSpecies.{u}) {I J K L M : Type}
    {instI : Fintype I} {instJ : Fintype J} {instK : Fintype K} {instL : Fintype L}
    {instM : Fintype M} (e₁ : I ≃ J) (e₂ : J ≃ K) (e₃ : K ≃ M) (f₁ : I ≃ L) (f₂ : L ≃ M)
    (h : ∀ x, e₃ (e₂ (e₁ x)) = f₂ (f₁ x)) (s : F.Obj I) :
    F.mapEquiv e₃ (F.mapEquiv e₂ (F.mapEquiv e₁ s)) = F.mapEquiv f₂ (F.mapEquiv f₁ s) := by
  rw [← F.mapEquiv_trans, ← F.mapEquiv_trans, ← F.mapEquiv_trans,
    show e₁.trans (e₂.trans e₃) = f₁.trans f₂ from Equiv.ext h]

/-- Combinatorial Leibniz isomorphism `∂(F * G) ≃ (∂F) * G + F * (∂G)`. -/
noncomputable def speciesDerivMulEquiv (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v}) :
    SpeciesEquiv (speciesDeriv (speciesMul F G))
      (speciesAdd (speciesMul (speciesDeriv F) G) (speciesMul F (speciesDeriv G))) where
  equiv I _ :=
    { toFun := leibnizToFun F G I, invFun := leibnizInvFun F G I
      left_inv := fun ⟨A, f, g⟩ ↦ by
        classical
        by_cases h : Sum.inr () ∈ A <;> simp only [leibnizToFun, h, ↓reduceDIte, leibnizInvFun] <;>
          exact speciesMul_sigma_eq
            (by ext x; cases x with | inl _ => simp | inr u => cases u; simp [h])
            (mapEquiv_tri_refl F _ _ _ (fun ⟨x, hx⟩ ↦ by
              cases x with | inl _ => rfl | inr u => cases u; first | rfl | exact absurd hx h) f)
            (mapEquiv_tri_refl G _ _ _ (fun ⟨x, hx⟩ ↦ by
              cases x with | inl _ => rfl | inr u => cases u; first | rfl | exact absurd h hx) g)
      right_inv := by
        classical
        rintro (⟨A₀, f, g⟩ | ⟨A₀, f, g⟩) <;>
          simp only [leibnizInvFun, leibnizToFun, mem_finsetLiftInlWithUnit_inr,
            not_mem_finsetLiftInl_inr, ↓reduceDIte] <;> congr 1
        · exact speciesMul_sigma_eq (F := speciesDeriv F) (G := G) (by ext; simp)
            (mapEquiv_tri_refl F _ _ _ (fun y ↦ by rcases y with ⟨_, _⟩ | ⟨⟩ <;> rfl) f)
            (mapEquiv_tri_refl G _ _ _ (fun _ ↦ rfl) g)
        · exact speciesMul_sigma_eq (F := F) (G := speciesDeriv G) (by ext; simp)
            (mapEquiv_tri_refl F _ _ _ (fun _ ↦ rfl) f)
            (mapEquiv_tri_refl G _ _ _ (fun y ↦ by rcases y with ⟨_, _⟩ | ⟨⟩ <;> rfl) g) }
  naturality {I I'} _ _ e s := by
    classical
    rcases s with ⟨A, f, g⟩
    change leibnizToFun F G I' ((speciesDeriv (speciesMul F G)).mapEquiv e ⟨A, f, g⟩) =
      (speciesAdd (speciesMul (speciesDeriv F) G) (speciesMul F (speciesDeriv G))).mapEquiv
        e (leibnizToFun F G I ⟨A, f, g⟩)
    by_cases h : Sum.inr () ∈ A
    · have h' : Sum.inr () ∈ A.map (Equiv.sumCongr e (Equiv.refl Unit)).toEmbedding := by
        simpa [Finset.mem_map_equiv] using h
      dsimp only [speciesDeriv, speciesMul, speciesAdd, leibnizToFun]
      simp only [h, h', ↓reduceDIte, Sum.map_inl]; congr 1
      exact speciesMul_sigma_eq (F := speciesDeriv F) (G := G) (preimageInl_map_sumCongr e A)
        (mapEquiv_quad_eq F _ _ _ _ _ (fun | ⟨.inl _, _⟩ => rfl | ⟨.inr (), _⟩ => rfl) f)
        (mapEquiv_quad_eq G _ _ _ _ _ (fun | ⟨.inl _, _⟩ => rfl | ⟨.inr (), hx⟩ => absurd h hx) g)
    · have h' : Sum.inr () ∉ A.map (Equiv.sumCongr e (Equiv.refl Unit)).toEmbedding := by
        simpa [Finset.mem_map_equiv] using h
      dsimp only [speciesDeriv, speciesMul, speciesAdd, leibnizToFun]
      simp only [h, h', ↓reduceDIte, Sum.map_inr]; congr 1
      exact speciesMul_sigma_eq (F := F) (G := speciesDeriv G) (preimageInl_map_sumCongr e A)
        (mapEquiv_quad_eq F _ _ _ _ _ (fun | ⟨.inl _, _⟩ => rfl | ⟨.inr (), hx⟩ => absurd hx h) f)
        (mapEquiv_quad_eq G _ _ _ _ _ (fun | ⟨.inl _, _⟩ => rfl | ⟨.inr (), _⟩ => rfl) g)
end CombinatorialLeibniz

section CardinalityAndEGF
/-- Cardinality of `speciesZero` at size `n` is `0`. -/
@[simp] theorem card_speciesZero (n : ℕ) : card speciesZero n = 0 :=
  (Fintype.card_congr (Equiv.cast (speciesZero_Obj_def (Fin n)))).trans Fintype.card_empty

/-- Cardinality of `speciesOne` at size `n` is `if n = 0 then 1 else 0`. -/
@[simp] theorem card_speciesOne (n : ℕ) : card speciesOne n = if n = 0 then 1 else 0 := by
  rw [card_def, Fintype.card_congr ((Equiv.cast (speciesOne_Obj_def (Fin n))).trans
    (Equiv.subtypeEquivRight (q := fun _ ↦ n = 0) fun _ ↦ by simp))]
  by_cases hn : n = 0 <;> simp [hn]

/-- Cardinality of `speciesX` at size `n` is `if n = 1 then 1 else 0`. -/
@[simp] theorem card_speciesX (n : ℕ) : card speciesX n = if n = 1 then 1 else 0 := by
  rw [card_def, Fintype.card_congr ((Equiv.cast (speciesX_Obj_def (Fin n))).trans
    (Equiv.subtypeEquivRight (q := fun _ ↦ n = 1) fun _ ↦ by simp))]
  by_cases hn : n = 1 <;> simp [hn]

/-- Cardinality of `speciesSet` at size `n` is `1`. -/
@[simp] theorem card_speciesSet (n : ℕ) : card speciesSet n = 1 :=
  (Fintype.card_congr (Equiv.cast (speciesSet_Obj_def (Fin n)))).trans Fintype.card_unit

/-- Cardinality of `speciesPerm` at size `n` is `n!`. -/
@[simp] theorem card_speciesPerm (n : ℕ) : card speciesPerm n = n.factorial := by
  rw [card_def, Fintype.card_congr (Equiv.cast (speciesPerm_Obj_def (Fin n))),
    Fintype.card_perm, Fintype.card_fin]

/-- Cardinality of `speciesAdd F G` at size `n` is `card F n + card G n`. -/
@[simp] theorem card_speciesAdd (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v})
    (n : ℕ) : card (speciesAdd F G) n = card F n + card G n := by
  rw [card_def, Fintype.card_congr (Equiv.cast (speciesAdd_Obj_def F G (Fin n))),
    Fintype.card_sum, card_def, card_def]

/-- Cardinality of `speciesMul F G` at size `n` is the binomial convolution over
`Finset.antidiagonal n`. -/
theorem card_speciesMul (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v}) (n : ℕ) :
    card (speciesMul F G) n =
      ∑ ij ∈ Finset.antidiagonal n, n.choose ij.1 * card F ij.1 * card G ij.2 := by
  classical
  let _ : ∀ A : Finset (Fin n), Fintype (F.Obj A × @G.Obj _ (complFintype A)) := fun A ↦
    @instFintypeProd _ _ (F.fintypeObj A) (@G.fintypeObj _ (complFintype A))
  rw [show card (speciesMul F G) n = Fintype.card ((A : Finset (Fin n)) × F.Obj A ×
      @G.Obj _ (complFintype A)) from Fintype.card_congr (Equiv.cast rfl), Fintype.card_sigma]
  have hterm : ∀ A : Finset (Fin n), Fintype.card (F.Obj A × @G.Obj _ (complFintype A)) =
      card F A.card * card G (n - A.card) := fun A ↦ by
    have hsum : Fintype.card { x : Fin n // x ∈ A } +
        @Fintype.card { x : Fin n // x ∉ A } (complFintype A) = n := by
      rw [← @Fintype.card_sum _ _ _ (complFintype A), @Fintype.card_congr _ _
        (@instFintypeSum _ _ _ (complFintype A)) _ (Equiv.sumCompl (· ∈ A)), Fintype.card_fin]
    rw [@Fintype.card_prod _ _ (F.fintypeObj A) (@G.fintypeObj _ (complFintype A)),
      card_obj_eq_card, @card_obj_eq_card G _ (complFintype A), Fintype.card_coe]
    congr 2; have := Fintype.card_coe A; omega
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := Finset.card) (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by simpa using Finset.card_le_univ A))), Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2],
      show Finset.univ.filter (fun A : Finset (Fin n) ↦ A.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k by ext; simp [Finset.mem_powersetCard],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← mul_assoc],
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ n.choose k * card F k * card G m)]

/-- Cardinality of `speciesDeriv F` at size `n` is `card F (n + 1)`. -/
@[simp] theorem card_speciesDeriv (F : FiniteLabelSpecies.{u}) (n : ℕ) :
    card (speciesDeriv F) n = card F (n + 1) := by
  rw [card_def, card_def]; exact Fintype.card_congr
    ((Equiv.cast (speciesDeriv_Obj_def F (Fin n))).trans
      (transport F (Fintype.equivFinOfCardEq (by simp))))

/-- Exponential generating series `∑_{n ≥ 0} (|F[n]| / n!) X^n` of `F` via `PowerSeries.mk`. -/
noncomputable def speciesEgf (R : Type*) [CommRing R] [Algebra ℚ R]
    (F : FiniteLabelSpecies.{v}) : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / n.factorial) * (card F n : R)

/-- Definitional unfolding of `speciesEgf`. -/
theorem speciesEgf_def (R : Type*) [CommRing R] [Algebra ℚ R] (F : FiniteLabelSpecies.{v}) :
    speciesEgf R F =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / n.factorial) * (card F n : R) := by rfl

/-- The `n`-th coefficient of `speciesEgf R F`. -/
@[simp, grind =] theorem coeff_speciesEgf (R : Type*) [CommRing R] [Algebra ℚ R]
    (F : FiniteLabelSpecies.{v}) (n : ℕ) : PowerSeries.coeff n (speciesEgf R F) =
      algebraMap ℚ R (1 / n.factorial) * (card F n : R) := by
  rw [speciesEgf_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `speciesEgf R F`. -/
@[simp, grind =] theorem constantCoeff_speciesEgf (R : Type*) [CommRing R] [Algebra ℚ R]
    (F : FiniteLabelSpecies.{v}) : PowerSeries.constantCoeff (speciesEgf R F) = (card F 0 : R) := by
  rw [speciesEgf_def, PowerSeries.constantCoeff_mk]; simp

/-- Natural equivalence of species preserves exponential generating series. -/
theorem SpeciesEquiv.egf_eq {F : FiniteLabelSpecies.{u}} {G : FiniteLabelSpecies.{v}}
    (α : SpeciesEquiv F G) (R : Type*) [CommRing R] [Algebra ℚ R] :
    speciesEgf R F = speciesEgf R G := by ext n; simp [α.card_eq n]

/-- Exponential generating series of `speciesZero` is `0`. -/
@[simp] theorem speciesEgf_speciesZero (R : Type*) [CommRing R] [Algebra ℚ R] :
    speciesEgf R speciesZero = 0 := by ext n; simp

/-- Exponential generating series of `speciesOne` is `1`. -/
@[simp] theorem speciesEgf_speciesOne (R : Type*) [CommRing R] [Algebra ℚ R] :
    speciesEgf R speciesOne = 1 := by ext n; rcases n with _ | n <;> simp

/-- Exponential generating series of `speciesX` is `PowerSeries.X`. -/
@[simp] theorem speciesEgf_speciesX (R : Type*) [CommRing R] [Algebra ℚ R] :
    speciesEgf R speciesX = PowerSeries.X := by
  ext n; rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]

/-- Exponential generating series of `speciesSet` is `PowerSeries.exp R`. -/
@[simp] theorem speciesEgf_speciesSet (R : Type*) [CommRing R] [Algebra ℚ R] :
    speciesEgf R speciesSet = PowerSeries.exp R := by ext n; simp [PowerSeries.coeff_exp]

/-- Exponential generating series of `speciesPerm` is `PowerSeries.mk 1`. -/
@[simp] theorem speciesEgf_speciesPerm (R : Type*) [CommRing R] [Algebra ℚ R] :
    speciesEgf R speciesPerm = PowerSeries.mk 1 := by
  ext n; rw [coeff_speciesEgf, card_speciesPerm, PowerSeries.coeff_mk, Pi.one_apply,
    ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

/-- Exponential generating series preserves `speciesAdd`. -/
theorem speciesEgf_speciesAdd (R : Type*) [CommRing R] [Algebra ℚ R]
    (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v}) :
    speciesEgf R (speciesAdd F G) = speciesEgf R F + speciesEgf R G := by
  ext n; simp [mul_add]

/-- Exponential generating series preserves `speciesMul`. -/
theorem speciesEgf_speciesMul (R : Type*) [CommRing R] [Algebra ℚ R]
    (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v}) :
    speciesEgf R (speciesMul F G) = speciesEgf R F * speciesEgf R G := by
  ext n
  rw [coeff_speciesEgf, card_speciesMul, Nat.cast_sum, Finset.mul_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [coeff_speciesEgf, coeff_speciesEgf]
  have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  have hbinom_nat : (n.choose ij.1 * ij.1.factorial * ij.2.factorial : ℕ) = n.factorial := by
    simpa [show n - ij.1 = ij.2 by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : ij.1 ≤ n)
  have hbinom_rat : (1 / (ij.1.factorial : ℚ)) * (1 / (ij.2.factorial : ℚ)) =
      (1 / (n.factorial : ℚ)) * (n.choose ij.1 : ℚ) := by
    have hi : (ij.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj : (ij.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_mul_div_comm, one_mul, one_div_mul_eq_div, div_eq_div_iff (mul_ne_zero hi hj) hn,
      one_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc, hbinom_nat]
  have hbinom_R :
      algebraMap ℚ R (1 / ij.1.factorial) * algebraMap ℚ R (1 / ij.2.factorial) =
        algebraMap ℚ R (1 / n.factorial) * (n.choose ij.1 : R) := by
    rw [← map_mul, hbinom_rat, map_mul, map_natCast]
  rw [Nat.cast_mul, Nat.cast_mul]
  calc algebraMap ℚ R (1 / n.factorial) *
        ((n.choose ij.1 : R) * (card F ij.1 : R) * (card G ij.2 : R))
      = (algebraMap ℚ R (1 / n.factorial) * (n.choose ij.1 : R)) *
          ((card F ij.1 : R) * (card G ij.2 : R)) := by ring
    _ = (algebraMap ℚ R (1 / ij.1.factorial) * algebraMap ℚ R (1 / ij.2.factorial)) *
          ((card F ij.1 : R) * (card G ij.2 : R)) := by rw [hbinom_R]
    _ = (algebraMap ℚ R (1 / ij.1.factorial) * (card F ij.1 : R)) *
          (algebraMap ℚ R (1 / ij.2.factorial) * (card G ij.2 : R)) := by ring

open scoped PowerSeries in
/-- Exponential generating series sends `speciesDeriv F` to `d⁄dX (speciesEgf R F)`. -/
theorem speciesEgf_speciesDeriv (R : Type*) [CommRing R] [Algebra ℚ R]
    (F : FiniteLabelSpecies.{u}) : speciesEgf R (speciesDeriv F) = d⁄dX (speciesEgf R F) := by
  ext n
  rw [coeff_speciesEgf, card_speciesDeriv, PowerSeries.coeff_derivative, coeff_speciesEgf]
  have hcast : (n + 1 : R) = algebraMap ℚ R (n + 1) := by rw [map_add, map_natCast, map_one]
  have hfac : algebraMap ℚ R (1 / ↑(n + 1).factorial) * (n + 1 : R) =
      algebraMap ℚ R (1 / ↑n.factorial) := by
    rw [hcast, ← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    congr 1
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [one_div_mul_eq_div, div_eq_div_iff (mul_ne_zero hn1 hnf) hnf, one_mul]
  calc algebraMap ℚ R (1 / n.factorial) * (card F (n + 1) : R)
      = (algebraMap ℚ R (1 / ↑(n + 1).factorial) * (n + 1 : R)) * (card F (n + 1) : R) := by
          rw [hfac]
    _ = (algebraMap ℚ R (1 / ↑(n + 1).factorial) * (card F (n + 1) : R)) * (n + 1 : R) := by
          ring

open scoped PowerSeries in
/-- Headline exponential generating series homomorphism for finite-label species. -/
theorem speciesSum_prod_egfHomomorphism (R : Type*) [CommRing R] [Algebra ℚ R]
    (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v}) :
    (speciesEgf R speciesZero = 0) ∧ (speciesEgf R speciesOne = 1) ∧
    (speciesEgf R speciesX = PowerSeries.X) ∧
    (speciesEgf R (speciesAdd F G) = speciesEgf R F + speciesEgf R G) ∧
    (speciesEgf R (speciesMul F G) = speciesEgf R F * speciesEgf R G) ∧
    (speciesEgf R (speciesDeriv F) = d⁄dX (speciesEgf R F)) ∧
    (speciesEgf R speciesSet = PowerSeries.exp R) ∧ (speciesEgf R speciesPerm = PowerSeries.mk 1) :=
  ⟨speciesEgf_speciesZero R, speciesEgf_speciesOne R, speciesEgf_speciesX R,
   speciesEgf_speciesAdd R F G, speciesEgf_speciesMul R F G, speciesEgf_speciesDeriv R F,
   speciesEgf_speciesSet R, speciesEgf_speciesPerm R⟩
end CardinalityAndEGF

section SymmetricActionAndBurnside
/-- Left action of `Equiv.Perm I` on `F.Obj I` via `F.mapEquiv`. -/
instance instMulActionPermSpeciesObj (F : FiniteLabelSpecies.{v}) (I : Type) [Fintype I] :
    MulAction (Equiv.Perm I) (F.Obj I) where
  smul σ s := F.mapEquiv σ s; one_smul := F.mapEquiv_refl; mul_smul τ σ := F.mapEquiv_trans σ τ

/-- Evaluation of the symmetric-group scalar action on `F.Obj I`. -/
@[simp] theorem perm_smul_speciesObj_def (F : FiniteLabelSpecies.{v}) (I : Type) [Fintype I]
    (σ : Equiv.Perm I) (s : F.Obj I) : σ • s = F.mapEquiv σ s := by rfl

/-- Number of `F`-structures on `Fin n` fixed by `σ : Equiv.Perm (Fin n)`. -/
noncomputable def speciesFixedCount (F : FiniteLabelSpecies.{v}) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : ℕ := @Fintype.card { s : F.Obj (Fin n) // F.mapEquiv σ s = s }
      (@Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) (F.fintypeObj (Fin n)))

/-- Definitional characterization of `speciesFixedCount` via `Nat.card`. -/
theorem speciesFixedCount_eq_natCard (F : FiniteLabelSpecies.{v}) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : speciesFixedCount F σ =
      Nat.card { s : F.Obj (Fin n) // F.mapEquiv σ s = s } := by
  classical
  rw [speciesFixedCount, Nat.card_eq_fintype_card]

/-- Naturally equivalent species have equal fixed-point counts. -/
theorem SpeciesEquiv.fixedCount_eq {F : FiniteLabelSpecies.{u}} {G : FiniteLabelSpecies.{v}}
    (α : SpeciesEquiv F G) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    speciesFixedCount F σ = speciesFixedCount G σ := by
  simp only [speciesFixedCount_eq_natCard]
  refine Nat.card_congr (Equiv.subtypeEquiv (α.equiv (Fin n)) fun s ↦ ?_)
  rw [← α.naturality]; exact ⟨fun h ↦ by rw [h], fun h ↦ (α.equiv (Fin n)).injective h⟩

/-- Fixed-point counts are invariant under conjugation in `Equiv.Perm (Fin n)`. -/
theorem speciesFixedCount_conj (F : FiniteLabelSpecies.{v}) {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) : speciesFixedCount F (τ * σ * τ⁻¹) = speciesFixedCount F σ := by
  simp only [speciesFixedCount_eq_natCard]
  refine Nat.card_congr (Equiv.subtypeEquiv (transport F τ.symm) fun s ↦ ?_)
  rw [transport_apply, show τ.symm = τ⁻¹ from rfl, ← perm_smul_speciesObj_def,
    ← perm_smul_speciesObj_def, ← perm_smul_speciesObj_def, mul_smul, mul_smul]
  exact ⟨fun h ↦ by rw [← inv_smul_smul τ (σ • τ⁻¹ • s), h], fun h ↦ by rw [h, smul_inv_smul]⟩

/-- Fixed-point counts are additive under `speciesAdd`. -/
theorem speciesFixedCount_speciesAdd (F : FiniteLabelSpecies.{u}) (G : FiniteLabelSpecies.{v})
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    speciesFixedCount (speciesAdd F G) σ = speciesFixedCount F σ + speciesFixedCount G σ := by
  classical
  simp only [speciesFixedCount_eq_natCard, Nat.card_eq_fintype_card]; rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.symm
    ⟨Sum.elim (fun x ↦ ⟨.inl x.1, by simp [speciesAdd, x.2]⟩)
       (fun y ↦ ⟨.inr y.1, by simp [speciesAdd, y.2]⟩),
     fun | ⟨.inl s, hs⟩ => .inl ⟨s, by simpa [speciesAdd] using hs⟩
         | ⟨.inr t, ht⟩ => .inr ⟨t, by simpa [speciesAdd] using ht⟩,
     fun | .inl _ | .inr _ => rfl, fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl⟩)

/-- Fixed-point count at the identity permutation equals `card F n`. -/
@[simp] theorem speciesFixedCount_one (F : FiniteLabelSpecies.{v}) (n : ℕ) :
    speciesFixedCount F (1 : Equiv.Perm (Fin n)) = card F n := by
  classical
  rw [speciesFixedCount_eq_natCard, Nat.card_eq_fintype_card, card_def]
  exact Fintype.card_congr ⟨Subtype.val, fun s ↦ ⟨s, F.mapEquiv_refl s⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Burnside orbit-counting identity for a finite-label species `F`. -/
theorem sum_speciesFixedCount_eq_factorial_mul_card_orbits (F : FiniteLabelSpecies.{v}) (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), speciesFixedCount F σ) = n.factorial *
      Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (F.Obj (Fin n))) := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (F.Obj (Fin n))
  simp_rw [show ∀ σ : Equiv.Perm (Fin n), Fintype.card (MulAction.fixedBy (F.Obj (Fin n)) σ) =
      speciesFixedCount F σ from fun σ ↦ by
    rw [speciesFixedCount_eq_natCard, Nat.card_eq_fintype_card]
    exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩]
    at hburn
  rw [hburn, Fintype.card_perm, Fintype.card_fin, Nat.card_eq_fintype_card, mul_comm]

/-- Non-vacuity witness: `speciesSet` has fixed count `1` and `1` orbit at every size `n`. -/
theorem speciesSet_fixedCount_and_orbits (n : ℕ) :
    (∀ σ : Equiv.Perm (Fin n), speciesFixedCount speciesSet σ = 1) ∧
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (speciesSet.Obj (Fin n))) = 1 := by
  have hfix : ∀ σ : Equiv.Perm (Fin n), speciesFixedCount speciesSet σ = 1 := fun σ ↦ by
    rw [speciesFixedCount_eq_natCard, Nat.card_congr (⟨fun _ ↦ (), fun _ ↦ ⟨(), rfl⟩,
      fun ⟨(), _⟩ ↦ rfl, fun () ↦ rfl⟩ : _ ≃ Unit), Nat.card_unique]
  have hburn := sum_speciesFixedCount_eq_factorial_mul_card_orbits speciesSet n
  simp only [hfix, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul, mul_one] at hburn
  exact ⟨hfix, Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) (by simpa using hburn.symm)⟩

/-- Non-vacuity witness: pointed sets `speciesMul speciesX speciesSet`. -/
theorem pointedSet_card_and_egf (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    card (speciesMul speciesX speciesSet) n = n ∧
    speciesEgf R (speciesMul speciesX speciesSet) = PowerSeries.X * PowerSeries.exp R := by
  refine ⟨?_, by rw [speciesEgf_speciesMul, speciesEgf_speciesX, speciesEgf_speciesSet]⟩
  rw [card_speciesMul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k m ↦ n.choose k * card speciesX k * card speciesSet m)]
  simp only [card_speciesX, card_speciesSet, mul_one]; rcases n with _ | n; · simp
  rw [Finset.sum_eq_single 1 (fun k _ hk ↦ by simp [hk])
    (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]; simp

/-- Non-vacuity witness: `speciesPerm` at size `2` has 2 structures and 2 conjugacy orbits. -/
theorem speciesPerm_two_orbits : card speciesPerm 2 = 2 ∧
    speciesFixedCount speciesPerm (1 : Equiv.Perm (Fin 2)) = 2 ∧
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 2)) (speciesPerm.Obj (Fin 2))) = 2 := by
  have hconj : ∀ σ π : Equiv.Perm (Fin 2), σ.symm.trans (π.trans σ) = π := by decide
  have hfix : ∀ σ : Equiv.Perm (Fin 2), speciesFixedCount speciesPerm σ = 2 := fun σ ↦ by
    rw [speciesFixedCount_eq_natCard]
    refine (Nat.card_congr (⟨Subtype.val, fun s ↦ ⟨s, hconj σ s⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩ : _ ≃ Equiv.Perm (Fin 2))).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num
  have hburn := sum_speciesFixedCount_eq_factorial_mul_card_orbits speciesPerm 2
  simp only [hfix, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul, Nat.factorial_two] at hburn
  exact ⟨by simp, by simp [speciesFixedCount_one], by omega⟩
end SymmetricActionAndBurnside

end Data.CaprettaRuttenSpecies
