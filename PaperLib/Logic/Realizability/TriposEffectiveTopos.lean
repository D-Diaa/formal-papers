module

public import PaperLib.CategoryTheory.Logic.TriposExponential
public import PaperLib.Computability.Realizability.Kleene

import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
import PaperLib.CategoryTheory.Logic.ElementaryTopos
import PaperLib.CategoryTheory.Logic.Hyperdoctrine
import PaperLib.CategoryTheory.Logic.ToposExactness
import PaperLib.CategoryTheory.Logic.ToposExactnessExt
import PaperLib.CategoryTheory.Logic.TriposClassifier
import PaperLib.CategoryTheory.Logic.TriposLimits
import PaperLib.CategoryTheory.Logic.TriposToTopos
import PaperLib.Computability.Realizability.Assembly
import PaperLib.Computability.Realizability.Defs
import PaperLib.Computability.Realizability.Logic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Order.Antisymmetrization

/-!
# Heyting Prealgebra Triposes, Realizability Triposes, and Hyland's Effective Topos

Develops Heyting prealgebra triposes (`FirstOrderTripos`), their poset-reflection equivalence with
`CategoryTheory.SetTripos`, relative and absolute realizability triposes over arbitrary partial
combinatory algebras (`PartialCombinatoryAlgebra`) and elementary sub-PCAs (`ElementarySubPCA`),
PER quotients and exactness of `TriposSet P`, and Hyland's Effective Topos `effectiveTopos` with
internal Countable Choice and failure of Excluded Middle for Turing's PCA (`KleeneFirst`).
All results in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Logic.Realizability.Tripos.HeytingPrealgebra`,
  `PaperLib.Logic.Realizability.Tripos.HeytingPrealgebraHom`: Heyting prealgebras up to mutual
  entailment and their morphisms, with poset reflection `antisymmetrizationHeytingAlgebra`.
- `PaperLib.Logic.Realizability.Tripos.FirstOrderTripos`: Heyting-prealgebra first-order triposes
  over `Type u`, with poset reflection `FirstOrderTripos.toSetTripos`.
- `PaperLib.Logic.Realizability.Tripos.pcaRealizabilityPreorder`,
  `PaperLib.Logic.Realizability.Tripos.RelRealizabilityPred`,
  `PaperLib.Logic.Realizability.Tripos.relRealizabilityTripos`,
  `PaperLib.Logic.Realizability.Tripos.pcaRealizabilityTripos`: relative and absolute realizability
  triposes over arbitrary PCAs and elementary sub-PCAs.
- `PaperLib.Logic.Realizability.Tripos.effectiveTopos`,
  `PaperLib.Logic.Realizability.Tripos.relRealizabilityTopos`,
  `PaperLib.Logic.Realizability.Tripos.TriposPEREquivRel`,
  `PaperLib.Logic.Realizability.Tripos.natPER`: Hyland's Effective Topos, relative realizability
  toposes, internal equivalence relations, and the internal natural numbers object.

## Main results

- `PaperLib.Logic.Realizability.Tripos.firstOrderTriposPosetReflectionIso`: poset-reflection
  equivalence between `FirstOrderTripos` and `CategoryTheory.SetTripos`.
- `PaperLib.Logic.Realizability.Tripos.pcaRealizabilityTripos_beckChevalley_generic`: certification
  of quantifier adjunctions, Frobenius reciprocity, pullback Beck–Chevalley, and predicate
  classification for `pcaRealizabilityTripos A`.
- `PaperLib.Logic.Realizability.Tripos.relRealizabilityPreTripos_kleeneSecond_strictRefinement`:
  strict refinement of relative realizability over `(KleeneSecond, effectiveSubPCA)`.
- `PaperLib.Logic.Realizability.Tripos.triposPEREffectiveEquivalenceCoequalizer`,
  `PaperLib.Logic.Realizability.Tripos.triposPERCategory_finiteLimits_exact`: exactness and
  elementary topos structure of `TriposSet P`.
- `PaperLib.Logic.Realizability.Tripos.effectiveTopos_countableChoice`: internal Countable Choice
  (`AC_ω`) in `effectiveTopos A` over any PCA `A`.
- `PaperLib.Logic.Realizability.Tripos.kleeneFirst_not_excludedMiddle_effectiveTopos`,
  `PaperLib.Logic.Realizability.Tripos.kleeneSecond_effective_not_excludedMiddle_terminal`: failure
  of Excluded Middle and non-Booleanness of the subobject classifier.

## References

- J. M. E. Hyland, P. T. Johnstone, A. M. Pitts (1980), *Tripos theory*, Math. Proc. Camb. Phil.
  Soc. 88(2), 205–231.
- J. M. E. Hyland (1982), *The effective topos*, in *L.E.J. Brouwer Centenary Symposium*, 165–216.
- A. M. Pitts (2002), *Tripos theory in retrospect*, Math. Struct. Comput. Sci. 12(3), 265–279.
- L. Birkedal and J. van Oosten (2002), *Relative and modified relative realizability*,
  Ann. Pure Appl. Logic 118(1–2), 115–132.
- J. van Oosten (2008), *Realizability: An Introduction to its Categorical Side*, Elsevier.
-/

public section

universe w v u

open CategoryTheory Realizability Realizability.PartialCombinatoryAlgebra

namespace PaperLib.Logic.Realizability.Tripos

/-! ### 1. Heyting Prealgebras and Heyting-Prealgebra Triposes -/

section HeytingPrealgebraSection

/-- A Heyting prealgebra is a preorder with `⊥`, `⊤`, `⊓`, `⊔`, `⇨`, and `ᶜ` satisfying the
Heyting algebra axioms up to mutual entailment (`AntisymmRel (· ≤ ·)`). -/
class HeytingPrealgebra (α : Type u) where
  /-- Underlying preorder on `α`. -/
  toPreorder : Preorder α
  /-- Bottom element of `α`. -/
  toBot : Bot α
  /-- Top element of `α`. -/
  toTop : Top α
  /-- Binary meet operation on `α`. -/
  toMin : Min α
  /-- Binary join operation on `α`. -/
  toMax : Max α
  /-- Heyting implication operation on `α`. -/
  toHImp : HImp α
  /-- Pseudocomplement operation on `α`. -/
  toCompl : Compl α
  bot_le : let _ := toPreorder; let _ := toBot; ∀ a : α, ⊥ ≤ a
  le_top : let _ := toPreorder; let _ := toTop; ∀ a : α, a ≤ ⊤
  inf_le_left : let _ := toPreorder; let _ := toMin; ∀ a b : α, a ⊓ b ≤ a
  inf_le_right : let _ := toPreorder; let _ := toMin; ∀ a b : α, a ⊓ b ≤ b
  le_inf : let _ := toPreorder; let _ := toMin; ∀ a b c : α, a ≤ b → a ≤ c → a ≤ b ⊓ c
  le_sup_left : let _ := toPreorder; let _ := toMax; ∀ a b : α, a ≤ a ⊔ b
  le_sup_right : let _ := toPreorder; let _ := toMax; ∀ a b : α, b ≤ a ⊔ b
  sup_le : let _ := toPreorder; let _ := toMax; ∀ a b c : α, a ≤ c → b ≤ c → a ⊔ b ≤ c
  le_himp_iff' : let _ := toPreorder; let _ := toMin; let _ := toHImp;
    ∀ a b c : α, a ≤ b ⇨ c ↔ a ⊓ b ≤ c
  compl_le_himp_bot : let _ := toPreorder; let _ := toBot; let _ := toHImp; let _ := toCompl;
    ∀ a : α, aᶜ ≤ a ⇨ ⊥
  himp_bot_le_compl : let _ := toPreorder; let _ := toBot; let _ := toHImp; let _ := toCompl;
    ∀ a : α, a ⇨ ⊥ ≤ aᶜ

namespace HeytingPrealgebra

/-- Scoped `Preorder` projection for `HeytingPrealgebra`. -/
@[instance_reducible] scoped instance (priority := 100) instPreorder
    {α : Type u} [h : HeytingPrealgebra α] : Preorder α := h.toPreorder
/-- Scoped `Bot` projection for `HeytingPrealgebra`. -/
@[instance_reducible] scoped instance (priority := 100) instBot
    {α : Type u} [h : HeytingPrealgebra α] : Bot α := h.toBot
/-- Scoped `Top` projection for `HeytingPrealgebra`. -/
@[instance_reducible] scoped instance (priority := 100) instTop
    {α : Type u} [h : HeytingPrealgebra α] : Top α := h.toTop
/-- Scoped `Min` projection for `HeytingPrealgebra`. -/
@[instance_reducible] scoped instance (priority := 100) instMin
    {α : Type u} [h : HeytingPrealgebra α] : Min α := h.toMin
/-- Scoped `Max` projection for `HeytingPrealgebra`. -/
@[instance_reducible] scoped instance (priority := 100) instMax
    {α : Type u} [h : HeytingPrealgebra α] : Max α := h.toMax
/-- Scoped `HImp` projection for `HeytingPrealgebra`. -/
@[instance_reducible] scoped instance (priority := 100) instHImp
    {α : Type u} [h : HeytingPrealgebra α] : HImp α := h.toHImp
/-- Scoped `Compl` projection for `HeytingPrealgebra`. -/
@[instance_reducible] scoped instance (priority := 100) instCompl
    {α : Type u} [h : HeytingPrealgebra α] : Compl α := h.toCompl

open scoped HeytingPrealgebra

section Ops
variable {α : Type u} [HeytingPrealgebra α]

/-- Heyting residuation `a ≤ b ⇨ c ↔ a ⊓ b ≤ c`. -/
@[simp, grind =]
theorem le_himp_iff {a b c : α} : a ≤ b ⇨ c ↔ a ⊓ b ≤ c := HeytingPrealgebra.le_himp_iff' a b c

/-- Modus ponens `(a ⇨ b) ⊓ a ≤ b`. -/
theorem himp_inf_le (a b : α) : (a ⇨ b) ⊓ a ≤ b := le_himp_iff.mp le_rfl

/-- Mutual entailment between `aᶜ` and `a ⇨ ⊥`. -/
theorem compl_antisymmRel (a : α) : AntisymmRel (· ≤ ·) aᶜ (a ⇨ ⊥) :=
  ⟨HeytingPrealgebra.compl_le_himp_bot a, HeytingPrealgebra.himp_bot_le_compl a⟩

/-- Pseudocomplement adjunction `a ≤ bᶜ ↔ a ⊓ b ≤ ⊥`. -/
@[simp, grind =]
theorem le_compl_iff {a b : α} : a ≤ bᶜ ↔ a ⊓ b ≤ ⊥ :=
  ⟨fun h ↦ le_himp_iff.mp (h.trans (HeytingPrealgebra.compl_le_himp_bot b)),
   fun h ↦ (le_himp_iff.mpr h).trans (HeytingPrealgebra.himp_bot_le_compl b)⟩

/-- Monotonicity of meet in a Heyting prealgebra. -/
theorem inf_mono {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ ⊓ b₁ ≤ a₂ ⊓ b₂ :=
  HeytingPrealgebra.le_inf _ _ _
    ((HeytingPrealgebra.inf_le_left _ _).trans ha) ((HeytingPrealgebra.inf_le_right _ _).trans hb)

/-- Monotonicity of join in a Heyting prealgebra. -/
theorem sup_mono {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ ⊔ b₁ ≤ a₂ ⊔ b₂ :=
  HeytingPrealgebra.sup_le _ _ _
    (ha.trans (HeytingPrealgebra.le_sup_left _ _)) (hb.trans (HeytingPrealgebra.le_sup_right _ _))

/-- Mixed variance monotonicity of Heyting implication in a Heyting prealgebra. -/
theorem himp_mono {a₁ a₂ b₁ b₂ : α} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) : a₁ ⇨ b₁ ≤ a₂ ⇨ b₂ :=
  le_himp_iff.mpr ((inf_mono le_rfl ha).trans ((himp_inf_le a₁ b₁).trans hb))

/-- Antitonicity of pseudocomplement in a Heyting prealgebra. -/
theorem compl_antitone {a b : α} (h : a ≤ b) : bᶜ ≤ aᶜ :=
  le_compl_iff.mpr ((inf_mono le_rfl h).trans (le_compl_iff.mp le_rfl))

end Ops

/-- View any `HeytingAlgebra` as a `HeytingPrealgebra` (explicit `def`, not a global instance). -/
@[expose, instance_reducible]
def ofHeytingAlgebra (β : Type u) [HeytingAlgebra β] : HeytingPrealgebra β where
  toPreorder := inferInstance; toBot := inferInstance; toTop := inferInstance
  toMin := inferInstance; toMax := inferInstance; toHImp := inferInstance
  toCompl := inferInstance
  bot_le (_ : β) := _root_.bot_le; le_top _ := _root_.le_top
  inf_le_left _ _ := _root_.inf_le_left; inf_le_right _ _ := _root_.inf_le_right
  le_inf _ _ _ := _root_.le_inf
  le_sup_left _ _ := _root_.le_sup_left; le_sup_right _ _ := _root_.le_sup_right
  sup_le _ _ _ := _root_.sup_le; le_himp_iff' _ _ _ := _root_.le_himp_iff
  compl_le_himp_bot a := (himp_bot a).ge; himp_bot_le_compl a := (himp_bot a).le

/-- Poset reflection of a Heyting prealgebra: canonical `HeytingAlgebra` on `Antisymmetrization`. -/
@[expose, instance_reducible]
def antisymmetrizationHeytingAlgebra (α : Type u) [HeytingPrealgebra α] :
    HeytingAlgebra (Antisymmetrization α (· ≤ ·)) where
  bot := toAntisymmetrization (· ≤ ·) (⊥ : α); top := toAntisymmetrization (· ≤ ·) (⊤ : α)
  bot_le := Antisymmetrization.ind _ fun a ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.mpr (HeytingPrealgebra.bot_le a)
  le_top := Antisymmetrization.ind _ fun a ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.mpr (HeytingPrealgebra.le_top a)
  inf := Quotient.lift₂ (fun a b ↦ toAntisymmetrization (· ≤ ·) (a ⊓ b)) fun _ _ _ _ h₁ h₂ ↦
    (toAntisymmetrization_eq _ _ _).mpr ⟨inf_mono h₁.1 h₂.1, inf_mono h₁.2 h₂.2⟩
  inf_le_left := Antisymmetrization.ind _ fun a ↦ Antisymmetrization.ind _ fun b ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.mpr (HeytingPrealgebra.inf_le_left a b)
  inf_le_right := Antisymmetrization.ind _ fun a ↦ Antisymmetrization.ind _ fun b ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.mpr (HeytingPrealgebra.inf_le_right a b)
  le_inf := Antisymmetrization.ind _ fun a ↦ Antisymmetrization.ind _ fun b ↦
    Antisymmetrization.ind _ fun c hab hac ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mpr
      (HeytingPrealgebra.le_inf a b c (toAntisymmetrization_le_toAntisymmetrization_iff.mp hab)
        (toAntisymmetrization_le_toAntisymmetrization_iff.mp hac))
  sup := Quotient.lift₂ (fun a b ↦ toAntisymmetrization (· ≤ ·) (a ⊔ b)) fun _ _ _ _ h₁ h₂ ↦
    (toAntisymmetrization_eq _ _ _).mpr ⟨sup_mono h₁.1 h₂.1, sup_mono h₁.2 h₂.2⟩
  le_sup_left := Antisymmetrization.ind _ fun a ↦ Antisymmetrization.ind _ fun b ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.mpr (HeytingPrealgebra.le_sup_left a b)
  le_sup_right := Antisymmetrization.ind _ fun a ↦ Antisymmetrization.ind _ fun b ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.mpr (HeytingPrealgebra.le_sup_right a b)
  sup_le := Antisymmetrization.ind _ fun a ↦ Antisymmetrization.ind _ fun b ↦
    Antisymmetrization.ind _ fun c hac hbc ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mpr
      (HeytingPrealgebra.sup_le a b c (toAntisymmetrization_le_toAntisymmetrization_iff.mp hac)
        (toAntisymmetrization_le_toAntisymmetrization_iff.mp hbc))
  himp := Quotient.lift₂ (fun a b ↦ toAntisymmetrization (· ≤ ·) (a ⇨ b)) fun _ _ _ _ h₁ h₂ ↦
    (toAntisymmetrization_eq _ _ _).mpr ⟨himp_mono h₁.2 h₂.1, himp_mono h₁.1 h₂.2⟩
  le_himp_iff := Antisymmetrization.ind _ fun _ ↦ Antisymmetrization.ind _ fun _ ↦
    Antisymmetrization.ind _ fun _ ↦ toAntisymmetrization_le_toAntisymmetrization_iff.trans
      (le_himp_iff.trans toAntisymmetrization_le_toAntisymmetrization_iff.symm)
  compl := Quotient.lift (fun a ↦ toAntisymmetrization (· ≤ ·) aᶜ) fun _ _ h ↦
    (toAntisymmetrization_eq _ _ _).mpr ⟨compl_antitone h.2, compl_antitone h.1⟩
  himp_bot := Antisymmetrization.ind _ fun a ↦
    (toAntisymmetrization_eq _ _ _).mpr (compl_antisymmRel a).symm

end HeytingPrealgebra

open scoped HeytingPrealgebra

/-- Bundled monotone map of Heyting prealgebras preserving `⊥, ⊤, ⊓, ⊔, ⇨, ᶜ` up to `AntisymmRel`.
-/
structure HeytingPrealgebraHom (α : Type u) (β : Type v)
    [HeytingPrealgebra α] [HeytingPrealgebra β] where
  /-- Underlying function of a Heyting prealgebra homomorphism. -/
  toFun : α → β
  monotone' : Monotone toFun
  map_bot' : AntisymmRel (· ≤ ·) (toFun ⊥) ⊥
  map_top' : AntisymmRel (· ≤ ·) (toFun ⊤) ⊤
  map_inf' : ∀ a b : α, AntisymmRel (· ≤ ·) (toFun (a ⊓ b)) (toFun a ⊓ toFun b)
  map_sup' : ∀ a b : α, AntisymmRel (· ≤ ·) (toFun (a ⊔ b)) (toFun a ⊔ toFun b)
  map_himp' : ∀ a b : α, AntisymmRel (· ≤ ·) (toFun (a ⇨ b)) (toFun a ⇨ toFun b)
  map_compl' : ∀ a : α, AntisymmRel (· ≤ ·) (toFun aᶜ) (toFun a)ᶜ

namespace HeytingPrealgebraHom

/-- Identity Heyting prealgebra homomorphism. -/
@[expose] def id (α : Type u) [HeytingPrealgebra α] : HeytingPrealgebraHom α α :=
  ⟨_root_.id, monotone_id, AntisymmRel.rfl, AntisymmRel.rfl, fun _ _ ↦ AntisymmRel.rfl,
    fun _ _ ↦ AntisymmRel.rfl, fun _ _ ↦ AntisymmRel.rfl, fun _ ↦ AntisymmRel.rfl⟩

variable {α : Type u} {β : Type v} {γ : Type w}
  [HeytingPrealgebra α] [HeytingPrealgebra β] [HeytingPrealgebra γ]

/-- `FunLike` instance for `HeytingPrealgebraHom`. -/
instance instFunLike : FunLike (HeytingPrealgebraHom α β) α β where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

/-- Function extensionality for Heyting prealgebra homomorphisms. -/
@[ext] theorem ext {f g : HeytingPrealgebraHom α β} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h
/-- Monotonicity of a Heyting prealgebra homomorphism. -/
theorem monotone (f : HeytingPrealgebraHom α β) : Monotone f := f.monotone'
/-- Underlying order homomorphism of a Heyting prealgebra homomorphism. -/
@[expose] def toOrderHom (f : HeytingPrealgebraHom α β) : α →o β := ⟨f.toFun, f.monotone'⟩
/-- Composition of Heyting prealgebra homomorphisms. -/
@[expose] def comp (g : HeytingPrealgebraHom β γ) (f : HeytingPrealgebraHom α β) :
    HeytingPrealgebraHom α γ :=
  ⟨fun a ↦ g (f a), g.monotone.comp f.monotone, (f.map_bot'.image g.monotone).trans g.map_bot',
    (f.map_top'.image g.monotone).trans g.map_top',
    fun a b ↦ ((f.map_inf' a b).image g.monotone).trans (g.map_inf' (f a) (f b)),
    fun a b ↦ ((f.map_sup' a b).image g.monotone).trans (g.map_sup' (f a) (f b)),
    fun a b ↦ ((f.map_himp' a b).image g.monotone).trans (g.map_himp' (f a) (f b)),
    fun a ↦ ((f.map_compl' a).image g.monotone).trans (g.map_compl' (f a))⟩
/-- Lift a `HeytingPrealgebraHom` to a `HeytingHom` between poset reflections. -/
def toHeytingHom (f : HeytingPrealgebraHom α β) :
    let _ := HeytingPrealgebra.antisymmetrizationHeytingAlgebra α
    let _ := HeytingPrealgebra.antisymmetrizationHeytingAlgebra β
    HeytingHom (Antisymmetrization α (· ≤ ·)) (Antisymmetrization β (· ≤ ·)) :=
  let _ := HeytingPrealgebra.antisymmetrizationHeytingAlgebra α
  let _ := HeytingPrealgebra.antisymmetrizationHeytingAlgebra β
  ⟨⟨⟨f.toOrderHom.antisymmetrization, Antisymmetrization.ind _ fun _ ↦
      Antisymmetrization.ind _ fun _ ↦ (toAntisymmetrization_eq _ _ _).mpr (f.map_sup' _ _)⟩,
    Antisymmetrization.ind _ fun _ ↦ Antisymmetrization.ind _ fun _ ↦
      (toAntisymmetrization_eq _ _ _).mpr (f.map_inf' _ _)⟩,
    (toAntisymmetrization_eq _ _ _).mpr f.map_bot', Antisymmetrization.ind _ fun _ ↦
      Antisymmetrization.ind _ fun _ ↦ (toAntisymmetrization_eq _ _ _).mpr (f.map_himp' _ _)⟩

end HeytingPrealgebraHom

/-- A Heyting-prealgebra first-order tripos over `Type u`: fibers `fiber I` are Heyting
prealgebras, reindexing preserves Heyting structure up to `AntisymmRel`, `∃_f ⊣ f^* ⊣ ∀_f`,
Frobenius reciprocity and pullback Beck–Chevalley hold up to `AntisymmRel`, and `genericPred :
fiber propObj` classifies every predicate up to `AntisymmRel`. -/
structure FirstOrderTripos : Type (max (u + 1) (w + 1)) where
  /-- Fiber prealgebra of predicates over an index type `I`. -/
  fiber : Type u → Type w
  [instHeytingPrealgebra : ∀ I : Type u, HeytingPrealgebra (fiber I)]
  /-- Reindexing (substitution) homomorphism along `f : I → J`. -/
  reindex : ∀ {I J : Type u}, (I → J) → HeytingPrealgebraHom (fiber J) (fiber I)
  reindex_id : ∀ (I : Type u) (φ : fiber I), AntisymmRel (· ≤ ·) (reindex id φ) φ
  reindex_comp : ∀ {I J K : Type u} (f : I → J) (g : J → K) (φ : fiber K),
    AntisymmRel (· ≤ ·) (reindex (g ∘ f) φ) (reindex f (reindex g φ))
  /-- Existential quantification along `f : I → J`. -/
  existsQuant : ∀ {I J : Type u}, (I → J) → fiber I → fiber J
  existsQuant_le_iff : ∀ {I J : Type u} (f : I → J) (φ : fiber I) (ψ : fiber J),
    existsQuant f φ ≤ ψ ↔ φ ≤ reindex f ψ
  /-- Universal quantification along `f : I → J`. -/
  forallQuant : ∀ {I J : Type u}, (I → J) → fiber I → fiber J
  le_forallQuant_iff : ∀ {I J : Type u} (f : I → J) (ψ : fiber J) (φ : fiber I),
    ψ ≤ forallQuant f φ ↔ reindex f ψ ≤ φ
  frobenius : ∀ {I J : Type u} (f : I → J) (φ : fiber I) (ψ : fiber J),
    AntisymmRel (· ≤ ·) (existsQuant f (φ ⊓ reindex f ψ)) (existsQuant f φ ⊓ ψ)
  beckChevalley_exists : ∀ {W I J' J : Type u} (g' : W → I) (f' : W → J')
    (f : I → J) (g : J' → J), (∀ w, f (g' w) = g (f' w)) →
    (∀ {w₁ w₂}, g' w₁ = g' w₂ → f' w₁ = f' w₂ → w₁ = w₂) →
    (∀ (x : I) (y' : J'), f x = g y' → ∃ w : W, g' w = x ∧ f' w = y') →
    ∀ φ : fiber I,
      AntisymmRel (· ≤ ·) (reindex g (existsQuant f φ)) (existsQuant f' (reindex g' φ))
  /-- Generic proposition object (weak subobject classifier base). -/
  propObj : Type u
  /-- Generic predicate over `propObj` classifying all predicates up to `AntisymmRel`. -/
  genericPred : fiber propObj
  classifies : ∀ {I : Type u} (φ : fiber I),
    ∃ χ : I → propObj, AntisymmRel (· ≤ ·) (reindex χ genericPred) φ

attribute [instance] FirstOrderTripos.instHeytingPrealgebra

namespace FirstOrderTripos

variable (P : FirstOrderTripos.{w, u})

/-- Monotonicity of existential quantification along a fiber. -/
theorem monotone_existsQuant {I J : Type u} (f : I → J) : Monotone (P.existsQuant f) :=
  fun _ _ h ↦ (P.existsQuant_le_iff f _ _).mpr (h.trans ((P.existsQuant_le_iff f _ _).mp le_rfl))

/-- Monotonicity of universal quantification along a fiber. -/
theorem monotone_forallQuant {I J : Type u} (f : I → J) : Monotone (P.forallQuant f) :=
  fun _ _ h ↦ (P.le_forallQuant_iff f _ _).mpr (((P.le_forallQuant_iff f _ _).mp le_rfl).trans h)

/-- Poset reflection `FirstOrderTripos.{w, u} → CategoryTheory.SetTripos.{w, u}`. -/
@[expose]
def toSetTripos (P : FirstOrderTripos.{w, u}) : CategoryTheory.SetTripos.{w, u} where
  fiber X := Antisymmetrization (P.fiber X) (· ≤ ·)
  instHeytingAlgebra X := HeytingPrealgebra.antisymmetrizationHeytingAlgebra (P.fiber X)
  reindex {X Y} f := (P.reindex f.hom).toOrderHom.antisymmetrization
  reindex_id X := Antisymmetrization.ind _ fun φ ↦
    (toAntisymmetrization_eq _ _ _).mpr (P.reindex_id X φ)
  reindex_comp {X Y Z} f g := Antisymmetrization.ind _ fun φ ↦
    (toAntisymmetrization_eq _ _ _).mpr (P.reindex_comp f.hom g.hom φ)
  existsQuant {X Y} f := (⟨P.existsQuant f.hom,
    P.monotone_existsQuant f.hom⟩ : P.fiber X →o P.fiber Y).antisymmetrization
  gc_exists {X Y} f := Antisymmetrization.ind _ fun φ ↦ Antisymmetrization.ind _ fun ψ ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.trans
      ((P.existsQuant_le_iff f.hom φ ψ).trans toAntisymmetrization_le_toAntisymmetrization_iff.symm)
  forallQuant {X Y} f := (⟨P.forallQuant f.hom,
    P.monotone_forallQuant f.hom⟩ : P.fiber X →o P.fiber Y).antisymmetrization
  gc_forall {X Y} f := Antisymmetrization.ind _ fun ψ ↦ Antisymmetrization.ind _ fun φ ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.trans
      ((P.le_forallQuant_iff f.hom ψ φ).symm.trans
        toAntisymmetrization_le_toAntisymmetrization_iff.symm)
  hasFrobenius {X Y} f := Antisymmetrization.ind _ fun φ ↦ Antisymmetrization.ind _ fun ψ ↦
    (toAntisymmetrization_eq _ _ _).mpr (P.frobenius f.hom φ ψ)
  hasPullbackBeckChevalley {W X Y' Y} {g' f' f g} hpb := by
    have hspec := (Limits.Types.isPullback_iff g' f f' g).mp hpb
    exact ⟨Antisymmetrization.ind _ fun φ ↦ (toAntisymmetrization_eq _ _ _).mpr
      (P.beckChevalley_exists g'.hom f'.hom f.hom g.hom (fun w ↦ ConcreteCategory.congr_hom
        hspec.1 w) (fun h1 h2 ↦ hspec.2.1 _ _ ⟨h1, h2⟩) hspec.2.2 φ)⟩
  genericCarrier := P.propObj
  genericPred := toAntisymmetrization (· ≤ ·) P.genericPred
  classifies {X} := Antisymmetrization.ind _ fun φ ↦
    let ⟨χ, hχ⟩ := P.classifies φ; ⟨χ, (toAntisymmetrization_eq _ _ _).mpr hχ⟩

/-- Universal Beck–Chevalley in any `FirstOrderTripos` up to `AntisymmRel`. -/
theorem beckChevalley_forall {W I J' J : Type u} (g' : W → I) (f' : W → J')
    (f : I → J) (g : J' → J) (hcomm : ∀ w, f (g' w) = g (f' w))
    (huniq : ∀ {w₁ w₂}, g' w₁ = g' w₂ → f' w₁ = f' w₂ → w₁ = w₂)
    (hex : ∀ (x : I) (y' : J'), f x = g y' → ∃ w : W, g' w = x ∧ f' w = y') (φ : P.fiber I) :
    AntisymmRel (· ≤ ·) (P.reindex g (P.forallQuant f φ)) (P.forallQuant f' (P.reindex g' φ)) := by
  rw [← toAntisymmetrization_eq (· ≤ ·)]
  exact P.toSetTripos.subst_fa_of_types g' f' f g hcomm huniq hex (toAntisymmetrization (· ≤ ·) φ)

end FirstOrderTripos

/-- View any `CategoryTheory.SetTripos` as a `FirstOrderTripos`. -/
@[expose]
def SetTripos.toFirstOrderTripos (P : CategoryTheory.SetTripos.{w, u}) :
    FirstOrderTripos.{w, u} where
  fiber := P.fiber
  instHeytingPrealgebra X := HeytingPrealgebra.ofHeytingAlgebra (P.fiber X)
  reindex {I J} f :=
    let _ := HeytingPrealgebra.ofHeytingAlgebra (P.fiber J)
    let _ := HeytingPrealgebra.ofHeytingAlgebra (P.fiber I)
    ⟨P.subst f, (P.subst f).monotone, AntisymmRel.of_eq (P.subst_bot f),
      AntisymmRel.of_eq (P.subst_top f), fun a b ↦ AntisymmRel.of_eq (P.subst_inf f a b),
      fun a b ↦ AntisymmRel.of_eq (P.subst_sup f a b),
      fun a b ↦ AntisymmRel.of_eq (P.subst_himp f a b),
      fun a ↦ AntisymmRel.of_eq ((P.hasFrobenius (TypeCat.ofHom f)).reindex_compl a)⟩
  reindex_id _ φ := AntisymmRel.of_eq (P.subst_id φ)
  reindex_comp f g φ := AntisymmRel.of_eq (P.subst_comp f g φ)
  existsQuant f := P.ex f; existsQuant_le_iff f φ ψ := P.ex_le_iff f φ ψ
  forallQuant f := P.fa f; le_forallQuant_iff f ψ φ := P.le_fa_iff f ψ φ
  frobenius f φ ψ := AntisymmRel.of_eq (P.ex_inf_subst f φ ψ)
  beckChevalley_exists g' f' f g hcomm huniq hex φ :=
    AntisymmRel.of_eq (P.subst_ex_of_types g' f' f g hcomm huniq hex φ)
  propObj := P.genericCarrier; genericPred := P.genericPred
  classifies φ := let ⟨χ, hχ⟩ := P.classifies φ; ⟨χ, AntisymmRel.of_eq hχ⟩

/-- Poset reflection equivalence: `P` and `(SetTripos.toFirstOrderTripos P).toSetTripos` are
naturally isomorphic via `CategoryTheory.TriposIso`. -/
noncomputable def firstOrderTriposPosetReflectionIso (P : CategoryTheory.SetTripos.{w, u}) :
    CategoryTheory.TriposIso P.toHyperdoctrine
      (SetTripos.toFirstOrderTripos P).toSetTripos.toHyperdoctrine where
  fiberIso _ :=
    ⟨⟨toAntisymmetrization (· ≤ ·), ofAntisymmetrization (· ≤ ·),
      fun a ↦ antisymmRel_iff_eq.mp ((toAntisymmetrization_eq _ _ _).mp
        (toAntisymmetrization_ofAntisymmetrization (r := (· ≤ ·))
          (toAntisymmetrization (· ≤ ·) a))),
      fun q ↦ toAntisymmetrization_ofAntisymmetrization (r := (· ≤ ·)) q⟩,
      toAntisymmetrization_le_toAntisymmetrization_iff⟩
  reindex_natural _ _ := rfl

/-- Poset reflection is idempotent up to `CategoryTheory.TriposIso`. -/
noncomputable def firstOrderTriposToSetTriposIdempotentIso (P : FirstOrderTripos.{w, u}) :
    CategoryTheory.TriposIso P.toSetTripos.toHyperdoctrine
      (SetTripos.toFirstOrderTripos P.toSetTripos).toSetTripos.toHyperdoctrine :=
  firstOrderTriposPosetReflectionIso P.toSetTripos

end HeytingPrealgebraSection

open scoped HeytingPrealgebra

/-! ### 2. Realizability Triposes over Arbitrary PCAs and Relative Realizability -/

section RealizabilityTriposSection

/-- Uniform realizability preorder on `I → Set A` relative to an elementary sub-PCA `A'`. -/
@[expose]
def pcaRealizabilityPreorder {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) (I : Type u) (φ ψ : I → Set A) : Prop :=
  ∃ e ∈ A', ∀ i : I, ∀ a ∈ φ i, ∃ b ∈ papp e a, b ∈ ψ i

/-- Definitional characterization of `pcaRealizabilityPreorder`. -/
@[grind =]
lemma pcaRealizabilityPreorder_iff {A : Type u} [PartialCombinatoryAlgebra A]
    {A' : ElementarySubPCA A} {I : Type u} {φ ψ : I → Set A} :
    pcaRealizabilityPreorder A' I φ ψ ↔
      ∃ e ∈ A', ∀ i : I, ∀ a ∈ φ i, ∃ b ∈ papp e a, b ∈ ψ i := Iff.rfl

/-- Reflexivity of `pcaRealizabilityPreorder`. -/
theorem pcaRealizabilityPreorder_refl {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) (I : Type u) (φ : I → Set A) : pcaRealizabilityPreorder A' I φ φ :=
  ⟨iComb, iComb_mem A', fun i ↦
    Realizability.mem_rzTruthImp_iff.mp (Realizability.iComb_mem_rzTruthImp (φ i))⟩

/-- Transitivity of `pcaRealizabilityPreorder`. -/
theorem pcaRealizabilityPreorder_trans {A : Type u} [PartialCombinatoryAlgebra A]
    {A' : ElementarySubPCA A} {I : Type u} {φ ψ χ : I → Set A}
    (h₁ : pcaRealizabilityPreorder A' I φ ψ) (h₂ : pcaRealizabilityPreorder A' I ψ χ) :
    pcaRealizabilityPreorder A' I φ χ := by
  rcases h₁ with ⟨e₁, he₁, h1⟩; rcases h₂ with ⟨e₂, he₂, h2⟩
  exact ⟨bCombApp₂ e₂ e₁, bCombApp₂_mem he₂ he₁, fun i ↦
    Realizability.mem_rzTruthImp_iff.mp (Realizability.bCombApp₂_mem_rzTruthImp
      (Realizability.mem_rzTruthImp_iff.mpr (h1 i))
      (Realizability.mem_rzTruthImp_iff.mpr (h2 i)))⟩

/-- Monotonicity of `pcaRealizabilityPreorder` under enlargement of the sub-PCA. -/
theorem pcaRealizabilityPreorder_mono_subPCA {A : Type u} [PartialCombinatoryAlgebra A]
    {A₁' A₂' : ElementarySubPCA A} (hA : A₁' ≤ A₂') {I : Type u} {φ ψ : I → Set A}
    (h : pcaRealizabilityPreorder A₁' I φ ψ) : pcaRealizabilityPreorder A₂' I φ ψ :=
  let ⟨e, he, hle⟩ := h; ⟨e, hA he, hle⟩

/-- Indexed realizability predicate `I → Set A` over a PCA `A` relative to `A'`. -/
@[ext]
structure RelRealizabilityPred {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) (I : Type u) : Type u where
  /-- Underlying indexed family of realizer subsets `I → Set A`. -/
  val : I → Set A

private lemma mem_eval_app_local {A : Type u} [PartialCombinatoryAlgebra A] {n : ℕ}
    {t₁ t₂ : PCATerm A n} {env : Fin n → A} {u v w : A}
    (hu : u ∈ t₁.eval env) (hv : v ∈ t₂.eval env) (hw : w ∈ papp u v) :
    w ∈ (PCATerm.app t₁ t₂).eval env := mem_pappPart_iff.mpr ⟨u, hu, v, hv, hw⟩

private lemma mem_eval_pair_local {A : Type u} [PartialCombinatoryAlgebra A] {n : ℕ}
    {t₁ t₂ : PCATerm A n} {env : Fin n → A} {u v : A}
    (hu : u ∈ t₁.eval env) (hv : v ∈ t₂.eval env) :
    pair u v ∈ (PCATerm.app (.app (.const pairComb) t₁) t₂).eval env :=
  let ⟨f, hf, hfv⟩ := mem_papp₂_iff.mp (by simp : pair u v ∈ papp₂ pairComb u v)
  mem_eval_app_local (mem_eval_app_local (Part.mem_some _) hu hf) hv hfv

private lemma mem_eval_fst_local {A : Type u} [PartialCombinatoryAlgebra A] {n : ℕ}
    {t : PCATerm A n} {env : Fin n → A} {x y : A} (h : pair x y ∈ t.eval env) :
    x ∈ (PCATerm.app (.const fstComb) t).eval env :=
  mem_eval_app_local (Part.mem_some fstComb) h (by simp)

private lemma mem_eval_snd_local {A : Type u} [PartialCombinatoryAlgebra A] {n : ℕ}
    {t : PCATerm A n} {env : Fin n → A} {x y : A} (h : pair x y ∈ t.eval env) :
    y ∈ (PCATerm.app (.const sndComb) t).eval env :=
  mem_eval_app_local (Part.mem_some sndComb) h (by simp)

private def relDisjThunk {A : Type u} [PartialCombinatoryAlgebra A] (e : A) : PCATerm A 1 :=
  (PCATerm.app (.const e) (.app (.const sndComb) (.var (0 : Fin 1).castSucc)) :
    PCATerm A 2).abstractLast

private lemma mem_papp_relDisjThunk {A : Type u} [PartialCombinatoryAlgebra A] {e r a w : A}
    (ha : a ∈ papp sndComb r) (hw : w ∈ papp e a) :
    ∃ th ∈ (relDisjThunk e).eval ![r], w ∈ papp th iComb := by
  let u : PCATerm A 2 := .app (.const e) (.app (.const sndComb) (.var (0 : Fin 1).castSucc))
  obtain ⟨th, hth⟩ := Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast u ![r])
  have hm := PCATerm.mem_eval_abstractLast_papp (mem_eval_app_local (Part.mem_some e)
    (mem_eval_app_local (Part.mem_some sndComb) (by simp) ha) hw : w ∈ u.eval (Fin.snoc ![r] iComb))
  rw [Part.eq_some_iff.mpr hth, Part.bind_some] at hm; exact ⟨th, hth, hm⟩

private lemma mem_papp_branch_disj {A : Type u} [PartialCombinatoryAlgebra A]
    {e₁ e₂ tag x thF thG w : A}
    (hF : thF ∈ (relDisjThunk e₁).eval ![pair tag x])
    (hG : thG ∈ (relDisjThunk e₂).eval ![pair tag x])
    (hbr : w ∈ papp₃ branchZeroComb tag thF thG) :
    w ∈ papp (abst₁ (.app (.app (.app (.const branchZeroComb)
      (.app (.const fstComb) (.var 0))) (relDisjThunk e₁)) (relDisjThunk e₂))) (pair tag x) := by
  rcases mem_papp₃_iff.mp hbr with ⟨u₂, hu₂, hwu⟩; rcases mem_papp₂_iff.mp hu₂ with ⟨u₁, hu₁, hu₁₂⟩
  exact mem_papp_abst₁ (mem_eval_app_local (mem_eval_app_local
    (mem_eval_app_local (Part.mem_some _) (mem_eval_fst_local (Part.mem_some _)) hu₁)
    hF hu₁₂) hG hwu)

namespace RelRealizabilityPred

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A} {I : Type u}

/-- Preorder instance on `RelRealizabilityPred A' I`. -/
@[instance_reducible] instance instPreorder : Preorder (RelRealizabilityPred A' I) where
  le φ ψ := pcaRealizabilityPreorder A' I φ.val ψ.val
  le_refl φ := pcaRealizabilityPreorder_refl A' I φ.val
  le_trans _ _ _ h₁ h₂ := pcaRealizabilityPreorder_trans h₁ h₂
/-- Bottom element instance on `RelRealizabilityPred A' I`. -/
@[instance_reducible] instance instBot : Bot (RelRealizabilityPred A' I) := ⟨⟨fun _ ↦ ∅⟩⟩
/-- Top element instance on `RelRealizabilityPred A' I`. -/
@[instance_reducible] instance instTop : Top (RelRealizabilityPred A' I) := ⟨⟨fun _ ↦ Set.univ⟩⟩
/-- Binary meet instance on `RelRealizabilityPred A' I`. -/
@[instance_reducible] instance instMin : Min (RelRealizabilityPred A' I) :=
  ⟨fun φ ψ ↦ ⟨fun i ↦ {r : A | ∃ a ∈ φ.val i, ∃ b ∈ ψ.val i, r = pair a b}⟩⟩
/-- Binary join instance on `RelRealizabilityPred A' I`. -/
@[instance_reducible] instance instMax : Max (RelRealizabilityPred A' I) :=
  ⟨fun φ ψ ↦ ⟨fun i ↦
    {r : A | (∃ a ∈ φ.val i, r = pair (numeral 0) a) ∨ (∃ b ∈ ψ.val i, r = pair (numeral 1) b)}⟩⟩
/-- Heyting implication instance on `RelRealizabilityPred A' I`. -/
@[instance_reducible] instance instHImp : HImp (RelRealizabilityPred A' I) :=
  ⟨fun φ ψ ↦ ⟨fun i ↦ {e : A | ∀ a ∈ φ.val i, ∃ b ∈ papp e a, b ∈ ψ.val i}⟩⟩
/-- Pseudocomplement instance on `RelRealizabilityPred A' I`. -/
@[instance_reducible] instance instCompl : Compl (RelRealizabilityPred A' I) :=
  ⟨fun φ ↦ ⟨fun i ↦ {e : A | ∀ a ∈ φ.val i, ∃ b ∈ papp e a, b ∈ (∅ : Set A)}⟩⟩

/-- Canonical `HeytingPrealgebra` structure on `RelRealizabilityPred A' I`. -/
instance instHeytingPrealgebra : HeytingPrealgebra (RelRealizabilityPred A' I) where
  toPreorder := inferInstance; toBot := inferInstance; toTop := inferInstance
  toMin := inferInstance; toMax := inferInstance; toHImp := inferInstance
  toCompl := inferInstance
  bot_le _ := ⟨iComb, iComb_mem A', fun _ _ ↦ False.elim⟩
  le_top _ := ⟨iComb, iComb_mem A', fun _ a _ ↦ ⟨a, by simp, trivial⟩⟩
  inf_le_left _ _ := ⟨fstComb, fstComb_mem A', fun _ _ ⟨a, ha, _, _, hr⟩ ↦
    ⟨a, by rw [hr, papp_fstComb_pair]; exact Part.mem_some a, ha⟩⟩
  inf_le_right _ _ := ⟨sndComb, sndComb_mem A', fun _ _ ⟨_, _, b, hb, hr⟩ ↦
    ⟨b, by rw [hr, papp_sndComb_pair]; exact Part.mem_some b, hb⟩⟩
  le_inf _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨e₁, he₁, h1⟩; rcases h₂ with ⟨e₂, he₂, h2⟩
    refine ⟨abst₁ (.app (.app (.const pairComb) (.app (.const e₁) (.var 0)))
        (.app (.const e₂) (.var 0))),
      abst₁_mem ⟨⟨pairComb_mem A', he₁, trivial⟩, he₂, trivial⟩, fun i c hc ↦ ?_⟩
    obtain ⟨a, ha, haφ⟩ := h1 i c hc; obtain ⟨b, hb, hbψ⟩ := h2 i c hc
    exact ⟨pair a b, mem_papp_abst₁ (mem_eval_pair_local
      (mem_eval_app_local (Part.mem_some _) (Part.mem_some _) ha)
      (mem_eval_app_local (Part.mem_some _) (Part.mem_some _) hb)), a, haφ, b, hbψ, rfl⟩
  le_sup_left _ _ := by
    exact ⟨abst₁ (.app (.app (.const pairComb) (.const (numeral 0))) (.var 0)), abst₁_mem
      ⟨⟨pairComb_mem A', numeral_mem A' 0⟩, trivial⟩, fun _ a ha ↦ ⟨pair (numeral 0) a,
        mem_papp_abst₁ (mem_eval_pair_local (Part.mem_some _) (Part.mem_some _)),
        Or.inl ⟨a, ha, rfl⟩⟩⟩
  le_sup_right _ _ := by
    exact ⟨abst₁ (.app (.app (.const pairComb) (.const (numeral 1))) (.var 0)), abst₁_mem
      ⟨⟨pairComb_mem A', numeral_mem A' 1⟩, trivial⟩, fun _ b hb ↦ ⟨pair (numeral 1) b,
        mem_papp_abst₁ (mem_eval_pair_local (Part.mem_some _) (Part.mem_some _)),
        Or.inr ⟨b, hb, rfl⟩⟩⟩
  sup_le _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨e₁, he₁, h1⟩; rcases h₂ with ⟨e₂, he₂, h2⟩
    refine ⟨abst₁ (.app (.app (.app (.const branchZeroComb)
        (.app (.const fstComb) (.var 0))) (relDisjThunk e₁)) (relDisjThunk e₂)),
      abst₁_mem ⟨⟨⟨branchZeroComb_mem A', fstComb_mem A', trivial⟩,
        PCATerm.constsIn_abstractLast ⟨he₁, sndComb_mem A', trivial⟩⟩,
        PCATerm.constsIn_abstractLast ⟨he₂, sndComb_mem A', trivial⟩⟩, fun i r hr ↦ ?_⟩
    rcases hr with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨w, hw, hwχ⟩ := h1 i a ha
      obtain ⟨thF, hthF, hwF⟩ := mem_papp_relDisjThunk (r := pair (numeral 0) a)
        (by rw [papp_sndComb_pair]; exact Part.mem_some a) hw
      obtain ⟨thG, hthG⟩ :=
        Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast _ ![pair (numeral 0) a])
      exact ⟨w, mem_papp_branch_disj hthF hthG (mem_papp₃_branchZeroComb_zero hwF), hwχ⟩
    · obtain ⟨w, hw, hwχ⟩ := h2 i b hb
      obtain ⟨thG, hthG, hwG⟩ := mem_papp_relDisjThunk (r := pair (numeral 1) b)
        (by rw [papp_sndComb_pair]; exact Part.mem_some b) hw
      obtain ⟨thF, hthF⟩ :=
        Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast _ ![pair (numeral 1) b])
      exact ⟨w, mem_papp_branch_disj hthF hthG (mem_papp₃_branchZeroComb_succ (n := 0) hwG), hwχ⟩
  le_himp_iff' χ φ ψ := by
    refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun ⟨e, he, h⟩ ↦ ?_⟩
    · refine ⟨abst₁ (.app (.app (.const e) (.app (.const fstComb) (.var 0)))
          (.app (.const sndComb) (.var 0))),
        abst₁_mem ⟨⟨he, fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩,
        fun i r ⟨c, hc, a, ha, hr⟩ ↦ ?_⟩
      subst hr; obtain ⟨f, hf, hfimp⟩ := h i c hc; obtain ⟨b, hb, hbψ⟩ := hfimp a ha
      exact ⟨b, mem_papp_abst₁ (mem_eval_app_local (mem_eval_app_local (Part.mem_some e)
        (mem_eval_fst_local (Part.mem_some _)) hf) (mem_eval_snd_local (Part.mem_some _)) hb), hbψ⟩
    · let t : PCATerm A 2 := .app (.const e) (.app (.app (.const pairComb) (.var 0)) (.var 1))
      refine ⟨abst₂ t, abst₂_mem ⟨he, ⟨pairComb_mem A', trivial⟩, trivial⟩, fun i c hc ↦
        ⟨abst₂App₁ t c, by rw [papp_abst₂]; exact Part.mem_some _, fun a ha ↦ ?_⟩⟩
      obtain ⟨b, hb, hbψ⟩ := h i (pair c a) ⟨c, hc, a, ha, rfl⟩
      exact ⟨b, mem_papp_abst₂App₁ (mem_eval_app_local (Part.mem_some e)
        (mem_eval_pair_local (Part.mem_some c) (Part.mem_some a)) hb), hbψ⟩
  compl_le_himp_bot _ := pcaRealizabilityPreorder_refl A' I _
  himp_bot_le_compl _ := pcaRealizabilityPreorder_refl A' I _

/-- Preorder characterization on `RelRealizabilityPred`. -/
@[grind =] lemma le_iff {φ ψ : RelRealizabilityPred A' I} :
    φ ≤ ψ ↔ ∃ e ∈ A', ∀ i : I, ∀ a ∈ φ.val i, ∃ b ∈ papp e a, b ∈ ψ.val i := Iff.rfl

/-- Pointwise fibers of the pseudocomplement in `RelRealizabilityPred`. -/
@[simp, grind =] lemma compl_val (φ : RelRealizabilityPred A' I) (i : I) :
    (φᶜ).val i = {e : A | ∀ a ∈ φ.val i, ∃ b ∈ papp e a, b ∈ (∅ : Set A)} := rfl

/-- Pointwise characterization of negation: `r ∈ φᶜ.val i ↔ φ.val i = ∅`. -/
theorem mem_compl_val_iff {φ : RelRealizabilityPred A' I} {i : I} {r : A} :
    r ∈ (φᶜ).val i ↔ φ.val i = ∅ := by
  simp only [compl_val, Set.mem_ofPred_eq, Set.mem_empty_iff_false, and_false,
    exists_false, Set.eq_empty_iff_forall_notMem]

end RelRealizabilityPred

/-- The relative realizability Heyting-prealgebra tripos over `(A, A')` with thunked universal
quantification and generic predicate `id : Set A → Set A`. -/
@[expose]
def relRealizabilityPreTripos {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) : FirstOrderTripos.{u, u} where
  fiber I := RelRealizabilityPred A' I
  instHeytingPrealgebra _ := RelRealizabilityPred.instHeytingPrealgebra
  reindex {I J} f :=
    ⟨fun φ ↦ ⟨fun i ↦ φ.val (f i)⟩, fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, fun i a ha ↦ h (f i) a ha⟩,
      AntisymmRel.rfl, AntisymmRel.rfl, fun _ _ ↦ AntisymmRel.rfl, fun _ _ ↦ AntisymmRel.rfl,
      fun _ _ ↦ AntisymmRel.rfl, fun _ ↦ AntisymmRel.rfl⟩
  reindex_id _ _ := AntisymmRel.rfl
  reindex_comp _ _ _ := AntisymmRel.rfl
  existsQuant {I J} f φ := ⟨fun j ↦ {a : A | ∃ i : I, f i = j ∧ a ∈ φ.val i}⟩
  existsQuant_le_iff f φ ψ :=
    ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, fun i a ha ↦ h (f i) a ⟨i, rfl, ha⟩⟩,
     fun ⟨e, he, h⟩ ↦ ⟨e, he, fun _ a ⟨i, hfi, ha⟩ ↦ hfi ▸ h i a ha⟩⟩
  forallQuant {I J} f φ :=
    ⟨fun j ↦ {b : A | ∀ i : I, f i = j → ∃ c ∈ papp b kComb, c ∈ φ.val i}⟩
  le_forallQuant_iff f ψ φ := by
    refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun ⟨e, he, h⟩ ↦ ?_⟩
    · refine ⟨abst₁ (.app (.app (.const e) (.var 0)) (.const kComb)),
        abst₁_mem ⟨⟨he, trivial⟩, A'.kComb_mem⟩, fun i a ha ↦ ?_⟩
      obtain ⟨b, hb, hbf⟩ := h (f i) a ha; obtain ⟨c, hc, hcφ⟩ := hbf i rfl
      exact ⟨c, mem_papp_abst₁ (mem_eval_app_local (mem_eval_app_local (Part.mem_some e)
        (Part.mem_some a) hb) (Part.mem_some kComb) hc), hcφ⟩
    · let t : PCATerm A 2 := .app (.const e) (.var 0)
      refine ⟨abst₂ t, abst₂_mem ⟨he, trivial⟩, fun j a ha ↦
        ⟨abst₂App₁ t a, by rw [papp_abst₂]; exact Part.mem_some _, fun i hfi ↦ ?_⟩⟩
      obtain ⟨c, hc, hcφ⟩ := h i a (by change a ∈ ψ.val (f i); rwa [hfi])
      exact ⟨c, mem_papp_abst₂App₁ (mem_eval_app_local (Part.mem_some e) (Part.mem_some a) hc), hcφ⟩
  frobenius {I J} f φ ψ := AntisymmRel.of_eq <| by
    ext j r
    exact ⟨fun ⟨i, h, a, ha, b, hb, hr⟩ ↦ ⟨a, ⟨i, h, ha⟩, b, by subst h; exact hb, hr⟩,
      fun ⟨a, ⟨i, h, ha⟩, b, hb, hr⟩ ↦ ⟨i, h, a, ha, b, by subst h; exact hb, hr⟩⟩
  beckChevalley_exists g' f' f g hcomm _ hex φ := AntisymmRel.of_eq <| by
    ext y' a
    exact ⟨fun ⟨x, hfx, ha⟩ ↦ let ⟨w, hw1, hw2⟩ := hex x y' hfx
        ⟨w, hw2, by change a ∈ φ.val (g' w); rwa [hw1]⟩,
      fun ⟨w, hfw, ha⟩ ↦ ⟨g' w, hfw ▸ hcomm w, ha⟩⟩
  propObj := Set A; genericPred := ⟨id⟩; classifies φ := ⟨φ.val, AntisymmRel.rfl⟩

/-- Relative realizability set-based tripos over `(A, A')`. -/
@[expose] def relRealizabilityTripos {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) : CategoryTheory.SetTripos.{u, u} :=
  (relRealizabilityPreTripos A').toSetTripos

/-- Absolute PCA realizability Heyting-prealgebra tripos over `A` (`A' = ⊤`). -/
@[expose] def pcaRealizabilityPreTripos (A : Type u) [PartialCombinatoryAlgebra A] :
    FirstOrderTripos.{u, u} := relRealizabilityPreTripos (⊤ : ElementarySubPCA A)

/-- Absolute PCA realizability set-based tripos over `A` (Hyland–Johnstone–Pitts). -/
@[expose] def pcaRealizabilityTripos (A : Type u) [PartialCombinatoryAlgebra A] :
    CategoryTheory.SetTripos.{u, u} := (pcaRealizabilityPreTripos A).toSetTripos

/-- Certification of `pcaRealizabilityTripos A`: `∃_f ⊣ f^* ⊣ ∀_f`, Frobenius reciprocity,
pullback Beck–Chevalley, and generic predicate `tr = id` over `Set A` for any PCA `A`. -/
theorem pcaRealizabilityTripos_beckChevalley_generic (A : Type u) [PartialCombinatoryAlgebra A] :
    (∀ {I J : Type u} (f : I → J) (φ : (pcaRealizabilityTripos A).fiber I)
        (ψ : (pcaRealizabilityTripos A).fiber J),
      ((pcaRealizabilityTripos A).ex f φ ≤ ψ ↔ φ ≤ (pcaRealizabilityTripos A).subst f ψ) ∧
      (ψ ≤ (pcaRealizabilityTripos A).fa f φ ↔ (pcaRealizabilityTripos A).subst f ψ ≤ φ)) ∧
    (pcaRealizabilityTripos A).toHyperdoctrine.HasFrobenius ∧
    (pcaRealizabilityTripos A).toHyperdoctrine.HasPullbackBeckChevalley ∧
    ((pcaRealizabilityTripos A).genericCarrier = Set A ∧
      ∀ {I : Type u} (φ : (pcaRealizabilityTripos A).fiber I),
        ∃ χ : I → Set A,
          (pcaRealizabilityTripos A).subst χ (pcaRealizabilityTripos A).genericPred = φ) :=
  ⟨fun f φ ψ ↦ ⟨(pcaRealizabilityTripos A).ex_le_iff f φ ψ,
      (pcaRealizabilityTripos A).le_fa_iff f ψ φ⟩,
   (pcaRealizabilityTripos A).hasFrobenius, (pcaRealizabilityTripos A).hasPullbackBeckChevalley,
   rfl, fun φ ↦ (pcaRealizabilityTripos A).classifies φ⟩

/-- Relative realizability over `(KleeneSecond, KleeneSecond.effectiveSubPCA)` strictly refines
full function realizability over `KleeneSecond`. -/
theorem relRealizabilityPreTripos_kleeneSecond_strictRefinement :
    ∃ (φ ψ : ℕ → Set Realizability.KleeneSecond),
      pcaRealizabilityPreorder (⊤ : ElementarySubPCA Realizability.KleeneSecond) ℕ φ ψ ∧
      ¬ pcaRealizabilityPreorder Realizability.KleeneSecond.effectiveSubPCA ℕ φ ψ := by
  let φ : ℕ → Set Realizability.KleeneSecond := fun n ↦ {numeral n}
  let ψ : ℕ → Set Realizability.KleeneSecond :=
    fun n ↦ {numeral (Realizability.KleeneSecond.diagSeq n)}
  refine ⟨φ, ψ, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := Realizability.KleeneSecond.exists_realizer_natFun
      Realizability.KleeneSecond.diagSeq
    refine ⟨r, trivial, fun n a ha ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp ha]
    exact ⟨numeral (Realizability.KleeneSecond.diagSeq n),
      by rw [hr n]; exact Part.mem_some _, Set.mem_singleton _⟩
  · rintro ⟨r, hr, h⟩
    exact Realizability.KleeneSecond.not_computable_diagSeq
      (Realizability.KleeneSecond.exists_effective_realizer_natFun_iff.mp ⟨r, hr, fun n ↦ by
        obtain ⟨b, hb, hbψ⟩ := h n (numeral n) (Set.mem_singleton _)
        rw [Set.mem_singleton_iff.mp hbψ] at hb; exact Part.eq_some_iff.mpr hb⟩)

private noncomputable def assemblyToTriposSetAux {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) (S : Realizability.Assembly.{u, u} A) :
    CategoryTheory.TriposSet (relRealizabilityTripos A') where
  carrier := S.carrier
  rel := let _ := Classical.decEq S.carrier
    toAntisymmetrization (· ≤ ·) ⟨fun p ↦ if p.1 = p.2 then S.existencePred p.1 else ∅⟩
  symm := by
    classical
    refine toAntisymmetrization_le_toAntisymmetrization_iff.mpr ⟨iComb, iComb_mem A', ?_⟩
    rintro ⟨x, y⟩ a ha; change a ∈ (if y = x then S.existencePred y else ∅) at ha
    split_ifs at ha with h
    · subst h; exact ⟨a, by simp, by simp [ha]⟩
    · exact False.elim ha
  trans := by
    classical
    refine toAntisymmetrization_le_toAntisymmetrization_iff.mpr ⟨fstComb, fstComb_mem A', ?_⟩
    rintro ⟨x, y, z⟩ r ⟨a, ha, b, hb, rfl⟩
    change a ∈ (if x = y then S.existencePred x else ∅) at ha
    change b ∈ (if y = z then S.existencePred y else ∅) at hb
    split_ifs at ha with hxy <;> split_ifs at hb with hyz
    · subst hxy; subst hyz
      exact ⟨a, by simp, by change a ∈ (if x = x then S.existencePred x else ∅); simp [ha]⟩
    all_goals exact False.elim (by assumption)

/-- Canonical discrete (`∇`) PER in `TriposSet (relRealizabilityTripos A')` via `Assembly.nabla`.
-/
noncomputable def nablaTriposSet {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) (X : Type u) :
    CategoryTheory.TriposSet (relRealizabilityTripos A') :=
  assemblyToTriposSetAux A' (Realizability.Assembly.nabla A X)

end RealizabilityTriposSection

/-! ### 3. Effective Topos, PER Exactness, Countable Choice, and Failure of Excluded Middle -/

section EffectiveToposSection

/-- Hyland's Effective Topos over an arbitrary PCA `A`. -/
abbrev effectiveTopos (A : Type u) [PartialCombinatoryAlgebra A] : Type (u + 1) :=
  CategoryTheory.TriposSet (pcaRealizabilityTripos A)

/-- Relative realizability topos over `(A, A')`. -/
abbrev relRealizabilityTopos {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) : Type (u + 1) :=
  CategoryTheory.TriposSet (relRealizabilityTripos A')

/-- Internal equivalence relation on `X : CategoryTheory.TriposSet P`. -/
structure TriposPEREquivRel {P : CategoryTheory.SetTripos.{w, u}}
    (X : CategoryTheory.TriposSet P) : Type w where
  /-- Predicate in `P.fiber (X.carrier × X.carrier)` representing the internal relation. -/
  rel : P.fiber (X.carrier × X.carrier)
  strict : rel ≤ P.subst _root_.Prod.fst X.eqDiag ⊓ P.subst _root_.Prod.snd X.eqDiag
  refl : X.rel ≤ rel
  symm : P.subst _root_.Prod.swap rel ≤ rel
  trans :
    P.subst (fun t : X.carrier × X.carrier × X.carrier ↦ (t.1, t.2.1)) rel ⊓
        P.subst (fun t : X.carrier × X.carrier × X.carrier ↦ (t.2.1, t.2.2)) rel ≤
      P.subst (fun t : X.carrier × X.carrier × X.carrier ↦ (t.1, t.2.2)) rel

/-- Quotient PER `⟨X.carrier, R.rel⟩` of `X` modulo an internal equivalence relation `R`. -/
abbrev triposPERQuotientObj {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) :
    CategoryTheory.TriposSet P := ⟨X.carrier, R.rel, R.symm, R.trans⟩

private lemma triposPER_quotientObj_eqDiag {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) :
    (triposPERQuotientObj R).eqDiag = X.eqDiag := by
  refine le_antisymm ?_
    (by rw [TriposSet.eqDiag_def]; exact (P.subst (fun x : X.carrier ↦ (x, x))).monotone R.refl)
  have h1 := ((P.subst (fun x : X.carrier ↦ (x, x))).monotone R.strict).trans
    ((P.subst _).monotone inf_le_left)
  simpa only [TriposSet.eqDiag_def, ← P.subst_comp, Function.comp_def, P.subst_id] using h1

/-- Functional relation realizing the quotient map `X ⟶ triposPERQuotientObj R`. -/
def triposPERQuotientRel {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) :
    TriposSet.FunctionalRel X (triposPERQuotientObj R) where
  rel := R.rel
  strict := by rw [triposPER_quotientObj_eqDiag]; exact R.strict
  relExt := by
    let Q := triposPERQuotientObj R; let C := X.carrier
    change P.subst (fun t : C × C × C × C ↦ (t.1, t.2.1)) X.rel ⊓
        P.subst (fun t ↦ (t.2.1, t.2.2.1)) Q.rel ⊓ P.subst (fun t ↦ (t.2.2.1, t.2.2.2)) Q.rel ≤
      P.subst (fun t ↦ (t.1, t.2.2.2)) Q.rel
    have h1 := (P.subst (fun t : C × C × C × C ↦ (t.1, t.2.1))).monotone R.refl
    exact (inf_le_inf_right _ ((inf_le_inf_right _ h1).trans
      (Q.subst_trans_rel (fun t : C × C × C × C ↦ t.1) _ _))).trans
      (Q.subst_trans_rel (fun t : C × C × C × C ↦ t.1) _ _)
  singleValued := by
    let Q := triposPERQuotientObj R; let C := X.carrier
    change P.subst (fun t : C × C × C ↦ (t.1, t.2.1)) Q.rel ⊓
        P.subst (fun t ↦ (t.1, t.2.2)) Q.rel ≤ P.subst (fun t ↦ (t.2.1, t.2.2)) Q.rel
    exact (inf_le_inf_right _ (Q.subst_swap_rel (fun t : C × C × C ↦ t.1) _)).trans
      (Q.subst_trans_rel (fun t : C × C × C ↦ t.2.1) _ _)
  total := by
    change X.eqDiag ≤ P.ex _root_.Prod.fst R.rel; rw [← P.subst_id (P.ex _root_.Prod.fst R.rel)]
    exact P.le_subst_ex_of_witness _root_.id _root_.Prod.fst (fun x ↦ (x, x)) rfl
      (by change X.eqDiag ≤ (triposPERQuotientObj R).eqDiag; rw [triposPER_quotientObj_eqDiag])
/-- Quotient morphism `X ⟶ triposPERQuotientObj R`. -/
def triposPERQuotientHom {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) :
    X ⟶ triposPERQuotientObj R :=
  Quotient.mk (TriposSet.functionalRelSetoid X (triposPERQuotientObj R)) (triposPERQuotientRel R)
/-- Extensionality of an internal equivalence relation `R` on `X × X`. -/
theorem TriposPEREquivRel.extensional {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X)
    {Γ : Type u} (a₁ a₂ : Γ → (TriposSet.prodObj X X).carrier) :
    P.subst a₁ R.rel ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) (TriposSet.prodObj X X).rel ≤
      P.subst a₂ R.rel := by
  let Q := triposPERQuotientObj R
  rw [TriposSet.prodObj_rel, P.subst_inf, ← P.subst_comp, ← P.subst_comp]
  dsimp only [Function.comp_def]
  have hL : P.subst (fun γ ↦ ((a₁ γ).1, (a₂ γ).1)) X.rel ≤
      P.subst (fun γ ↦ ((a₂ γ).1, (a₁ γ).1)) Q.rel :=
    ((P.subst _).monotone R.refl).trans (Q.subst_swap_rel (fun γ ↦ (a₁ γ).1) (fun γ ↦ (a₂ γ).1))
  have hR : P.subst (fun γ ↦ ((a₁ γ).2, (a₂ γ).2)) X.rel ≤
      P.subst (fun γ ↦ ((a₁ γ).2, (a₂ γ).2)) Q.rel := (P.subst _).monotone R.refl
  exact (le_inf ((le_inf (inf_le_right.trans (inf_le_left.trans hL)) inf_le_left).trans
      (Q.subst_trans_rel (fun γ ↦ (a₂ γ).1) (fun γ ↦ (a₁ γ).1) (fun γ ↦ (a₁ γ).2)))
    (inf_le_right.trans (inf_le_right.trans hR))).trans
    (Q.subst_trans_rel (fun γ ↦ (a₂ γ).1) (fun γ ↦ (a₁ γ).2) (fun γ ↦ (a₂ γ).2))
/-- Subobject of `X × X` representing the internal equivalence relation `R`. -/
abbrev triposPEREquivObj {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) : CategoryTheory.TriposSet P :=
  TriposSet.restrictObj (TriposSet.prodObj X X) R.rel R.extensional
/-- First projection functional relation from `triposPEREquivObj R` to `X`. -/
def triposPEREquivFstRel {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) :
    TriposSet.FunctionalRel (triposPEREquivObj R) X :=
  TriposSet.FunctionalRel.comp
    (TriposSet.restrictIncl (TriposSet.prodObj X X) R.rel R.extensional) (TriposSet.prodFst X X)
/-- Second projection functional relation from `triposPEREquivObj R` to `X`. -/
def triposPEREquivSndRel {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) :
    TriposSet.FunctionalRel (triposPEREquivObj R) X :=
  TriposSet.FunctionalRel.comp
    (TriposSet.restrictIncl (TriposSet.prodObj X X) R.rel R.extensional) (TriposSet.prodSnd X X)
/-- First projection morphism `triposPEREquivObj R ⟶ X`. -/
def triposPEREquivFstHom {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) : triposPEREquivObj R ⟶ X :=
  Quotient.mk _ (triposPEREquivFstRel R)
/-- Second projection morphism `triposPEREquivObj R ⟶ X`. -/
def triposPEREquivSndHom {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) : triposPEREquivObj R ⟶ X :=
  Quotient.mk _ (triposPEREquivSndRel R)
private lemma triposPER_strict_diag {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) {Γ : Type u}
    (f : Γ → X.carrier × X.carrier) :
    (P.subst f R.rel ≤ P.subst (fun γ ↦ (f γ).1) X.eqDiag ∧
     P.subst f R.rel ≤ P.subst (fun γ ↦ ((f γ).1, (f γ).1)) X.rel) ∧
    (P.subst f R.rel ≤ P.subst (fun γ ↦ (f γ).2) X.eqDiag ∧
     P.subst f R.rel ≤ P.subst (fun γ ↦ ((f γ).2, (f γ).2)) X.rel) := by
  have h1 : P.subst f R.rel ≤ P.subst (fun γ ↦ (f γ).1) X.eqDiag := by
    simpa only [← P.subst_comp] using ((P.subst f).monotone R.strict).trans
      ((P.subst _).monotone inf_le_left)
  have h2 : P.subst f R.rel ≤ P.subst (fun γ ↦ (f γ).2) X.eqDiag := by
    simpa only [← P.subst_comp] using ((P.subst f).monotone R.strict).trans
      ((P.subst _).monotone inf_le_right)
  exact ⟨⟨h1, by simpa only [TriposSet.eqDiag_def, ← P.subst_comp] using h1⟩,
    ⟨h2, by simpa only [TriposSet.eqDiag_def, ← P.subst_comp] using h2⟩⟩
private lemma triposPER_equivRel_eq_aux {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) :
    (triposPEREquivFstRel R).rel =
      P.subst (fun p : (X.carrier × X.carrier) × X.carrier ↦ p.1) R.rel ⊓
        P.subst (fun p : (X.carrier × X.carrier) × X.carrier ↦ (p.1.1, p.2)) X.rel ∧
    (triposPEREquivSndRel R).rel =
      P.subst (fun p : (X.carrier × X.carrier) × X.carrier ↦ p.1) R.rel ⊓
        P.subst (fun p : (X.carrier × X.carrier) × X.carrier ↦ (p.1.2, p.2)) X.rel := by
  have ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := triposPER_strict_diag R
    (fun p : (X.carrier × X.carrier) × X.carrier ↦ p.1)
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · change (TriposSet.FunctionalRel.comp _ (TriposSet.prodFst X X)).rel ≤ _
    rw [TriposSet.FunctionalRel.comp_rel, P.ex_le_iff, TriposSet.restrictIncl_rel,
      TriposSet.prodObj_rel, TriposSet.prodFst_rel]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact le_inf (inf_le_left.trans inf_le_right) ((le_inf (inf_le_left.trans
      (inf_le_left.trans inf_le_left)) (inf_le_right.trans inf_le_left)).trans
      (X.subst_trans_rel (fun t : (X.carrier × X.carrier) × (X.carrier × X.carrier) × X.carrier ↦
        t.1.1) _ _))
  · change _ ≤ (TriposSet.FunctionalRel.comp _ (TriposSet.prodFst X X)).rel
    rw [TriposSet.FunctionalRel.comp_rel, ← P.subst_id (P.ex _ _)]
    refine P.le_subst_ex_of_witness _root_.id _ (fun p ↦ (p.1, p.1, p.2)) rfl ?_
    rw [TriposSet.restrictIncl_rel, TriposSet.prodObj_rel, TriposSet.prodFst_rel]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact le_inf (le_inf (le_inf (inf_le_left.trans h1') (inf_le_left.trans h2')) inf_le_left)
      (le_inf inf_le_right (inf_le_left.trans h2))
  · change (TriposSet.FunctionalRel.comp _ (TriposSet.prodSnd X X)).rel ≤ _
    rw [TriposSet.FunctionalRel.comp_rel, P.ex_le_iff, TriposSet.restrictIncl_rel,
      TriposSet.prodObj_rel, TriposSet.prodSnd_rel]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact le_inf (inf_le_left.trans inf_le_right) ((le_inf (inf_le_left.trans
      (inf_le_left.trans inf_le_right)) (inf_le_right.trans inf_le_right)).trans
      (X.subst_trans_rel (fun t : (X.carrier × X.carrier) × (X.carrier × X.carrier) × X.carrier ↦
        t.1.2) _ _))
  · change _ ≤ (TriposSet.FunctionalRel.comp _ (TriposSet.prodSnd X X)).rel
    rw [TriposSet.FunctionalRel.comp_rel, ← P.subst_id (P.ex _ _)]
    refine P.le_subst_ex_of_witness _root_.id _ (fun p ↦ (p.1, p.1, p.2)) rfl ?_
    rw [TriposSet.restrictIncl_rel, TriposSet.prodObj_rel, TriposSet.prodSnd_rel]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact le_inf (le_inf (le_inf (inf_le_left.trans h1') (inf_le_left.trans h2')) inf_le_left)
      (le_inf (inf_le_left.trans h1) inf_le_right)
/-- The quotient morphism `triposPERQuotientHom R` coequalizes the equivalence pair. -/
theorem triposPER_quotient_condition {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) :
    triposPEREquivFstHom R ≫ triposPERQuotientHom R =
      triposPEREquivSndHom R ≫ triposPERQuotientHom R := by
  refine congrArg (Quotient.mk _) (TriposSet.FunctionalRel.eq_of_le ?_)
  let Q := triposPERQuotientObj R; let T := (X.carrier × X.carrier) × X.carrier × X.carrier
  rw [TriposSet.FunctionalRel.comp_rel, TriposSet.FunctionalRel.comp_rel,
    (triposPER_equivRel_eq_aux R).1, (triposPER_equivRel_eq_aux R).2, P.ex_le_iff]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  refine P.le_subst_ex_of_witness (fun t : T ↦ (t.1, t.2.2)) (fun t : T ↦ (t.1, t.2.2))
    (fun t ↦ (t.1, t.1.2, t.2.2)) rfl ?_
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  have h12 : P.subst (fun t : T ↦ t.1) R.rel ⊓ P.subst (fun t : T ↦ (t.1.1, t.2.1)) X.rel ⊓
      P.subst (fun t : T ↦ (t.2.1, t.2.2)) Q.rel ≤ P.subst (fun t : T ↦ (t.1.2, t.2.2)) Q.rel :=
    (le_inf ((le_inf (inf_le_left.trans (inf_le_left.trans (Q.subst_swap_rel _ _)))
        (inf_le_left.trans (inf_le_right.trans ((P.subst _).monotone R.refl)))).trans
        (Q.subst_trans_rel (fun t : T ↦ t.1.2) _ _)) inf_le_right).trans
      (Q.subst_trans_rel (fun t : T ↦ t.1.2) _ _)
  exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans (inf_le_left.trans
    (triposPER_strict_diag R (fun t : T ↦ t.1)).2.2))) h12
/-- Cofork witnessing the quotient of `X` by an internal equivalence relation `R`. -/
def triposPERQuotientCofork {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) :
    Limits.Cofork (triposPEREquivFstHom R) (triposPEREquivSndHom R) :=
  Limits.Cofork.ofπ (triposPERQuotientHom R) (triposPER_quotient_condition R)
/-- **Effectiveness / Exactness of PER Quotients**: `triposPERQuotientHom R` is the coequalizer
of `(triposPEREquivFstHom R, triposPEREquivSndHom R)`. -/
noncomputable def triposPEREffectiveEquivalenceCoequalizer {P : CategoryTheory.SetTripos.{w, u}}
    {X : CategoryTheory.TriposSet P} (R : TriposPEREquivRel X) :
    Limits.IsColimit (triposPERQuotientCofork R) :=
  let Q := triposPERQuotientObj R; let q := triposPERQuotientRel R
  have hcomp_q : ∀ {Z : TriposSet P} (K : TriposSet.FunctionalRel Q Z),
      (TriposSet.FunctionalRel.comp q K).rel = K.rel := fun {Z} K ↦ le_antisymm
    (by rw [TriposSet.FunctionalRel.comp_rel, P.ex_le_iff]
        exact (le_inf le_rfl (inf_le_right.trans (K.subst_strict_rel_right
          (fun t : Q.carrier × Q.carrier × Z.carrier ↦ t.2.1) (fun t ↦ t.2.2)))).trans
          (K.subst_relExt (fun t : Q.carrier × Q.carrier × Z.carrier ↦ t.1) _ _ _))
    (by rw [TriposSet.FunctionalRel.comp_rel, ← P.subst_id (P.ex _ _)]
        refine P.le_subst_ex_of_witness _root_.id _ (fun p : Q.carrier × Z.carrier ↦
          (p.1, p.1, p.2)) rfl ?_
        rw [P.subst_inf, ← P.subst_comp, ← P.subst_comp]
        have hK := K.subst_strict_rel_left _root_.Prod.fst _root_.Prod.snd
        change P.subst _root_.id K.rel ≤ _ at hK; rw [P.subst_id] at hK
        exact le_inf hK (by change K.rel ≤ P.subst _root_.id K.rel; rw [P.subst_id]))
  let descRel : ∀ {Z : TriposSet P} (H : TriposSet.FunctionalRel X Z),
      TriposSet.FunctionalRel.comp (triposPEREquivFstRel R) H =
        TriposSet.FunctionalRel.comp (triposPEREquivSndRel R) H →
      TriposSet.FunctionalRel Q Z := fun {Z} H hcond ↦ {
    rel := H.rel, strict := by rw [triposPER_quotientObj_eqDiag]; exact H.strict
    relExt := by
      let U := X.carrier × X.carrier × Z.carrier × Z.carrier
      let k : U → (X.carrier × X.carrier) × Z.carrier := fun t ↦ ((t.1, t.2.1), t.2.2.1)
      have hstep : P.subst (fun t : U ↦ (t.1, t.2.1)) R.rel ⊓
          P.subst (fun t : U ↦ (t.2.1, t.2.2.1)) H.rel ≤
          P.subst (fun t : U ↦ (t.1, t.2.2.1)) H.rel := by
        have hle_snd : P.subst (fun t : U ↦ (t.1, t.2.1)) R.rel ⊓
            P.subst (fun t : U ↦ (t.2.1, t.2.2.1)) H.rel ≤
            P.subst k (TriposSet.FunctionalRel.comp (triposPEREquivSndRel R) H).rel := by
          rw [TriposSet.FunctionalRel.comp_rel, (triposPER_equivRel_eq_aux R).2]
          refine P.le_subst_ex_of_witness k _ (fun t : U ↦ ((t.1, t.2.1), t.2.1, t.2.2.1)) rfl ?_
          simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
          exact le_inf (le_inf inf_le_left (inf_le_right.trans (H.subst_strict_rel_left _ _)))
            inf_le_right
        have hfst_le : (TriposSet.FunctionalRel.comp (triposPEREquivFstRel R) H).rel ≤
            P.subst (fun p : (X.carrier × X.carrier) × Z.carrier ↦ (p.1.1, p.2)) H.rel := by
          rw [TriposSet.FunctionalRel.comp_rel, (triposPER_equivRel_eq_aux R).1, P.ex_le_iff]
          simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
          exact (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
            (inf_le_right.trans (H.subst_strict_rel_right _ _))).trans (H.subst_relExt
              (fun t : (X.carrier × X.carrier) × X.carrier × Z.carrier ↦ t.1.1) _ _ _)
        have hcomp := (P.subst k).monotone hfst_le
        rw [← P.subst_comp] at hcomp; exact hle_snd.trans (hcond ▸ hcomp)
      exact (le_inf (le_inf ((inf_le_left.trans hstep).trans (H.subst_strict_rel_left _ _))
        (inf_le_left.trans hstep)) inf_le_right).trans (H.subst_relExt (fun t : U ↦ t.1) _ _ _)
    singleValued := H.singleValued
    total := by rw [triposPER_quotientObj_eqDiag]; exact H.total }
  Limits.Cofork.IsColimit.mk _
    (fun s ↦ Quotient.mk _ (descRel (Quotient.out s.π) (by
      have hs := s.condition; rw [← Quotient.out_eq s.π] at hs
      exact TriposSet.functionalRelSetoid_rel_eq (Quotient.exact hs))))
    (fun s ↦ (congrArg (Quotient.mk _) (TriposSet.FunctionalRel.ext (hcomp_q _))).trans
      (Quotient.out_eq s.π))
    (fun s m hm ↦ by
      let m' : Q ⟶ s.pt := m; rcases Quotient.exists_rep m' with ⟨K, hK⟩
      have hqK : TriposSet.FunctionalRel.comp q K = Quotient.out s.π := by
        refine TriposSet.functionalRelSetoid_rel_eq (Quotient.exact ?_); rw [Quotient.out_eq]
        change (triposPERQuotientHom R) ≫ Quotient.mk (TriposSet.functionalRelSetoid Q s.pt) K = s.π
        rw [hK]; exact hm
      change m' = _; rw [← hK]; exact congrArg (Quotient.mk _) (TriposSet.FunctionalRel.ext
        ((hcomp_q K).symm.trans (congrArg TriposSet.FunctionalRel.rel hqK))))

/-- **Exactness and Elementary Topos Structure of `TriposSet P`**: finite limits, subobject
classifier, power objects, elementary topos, regularity, regular-epi category, and coequalizers
for all internal equivalence relations. -/
theorem triposPERCategory_finiteLimits_exact (P : CategoryTheory.SetTripos.{w, u}) :
    Limits.HasFiniteLimits (CategoryTheory.TriposSet P) ∧
    HasSubobjectClassifier (CategoryTheory.TriposSet P) ∧
    HasPowerObjects (CategoryTheory.TriposSet P) ∧
    IsElementaryTopos (CategoryTheory.TriposSet P) ∧
    Regular (CategoryTheory.TriposSet P) ∧
    IsRegularEpiCategory (CategoryTheory.TriposSet P) ∧
    ∀ (X : CategoryTheory.TriposSet P) (R : TriposPEREquivRel X),
      Nonempty (Limits.IsColimit (triposPERQuotientCofork R)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
   regularOfIsElementaryTopos (CategoryTheory.TriposSet P), isRegularEpiCategory_of_hasPowerObjects,
   fun _ R ↦ ⟨triposPEREffectiveEquivalenceCoequalizer R⟩⟩

/-- Natural numbers object PER `ℕ` in `effectiveTopos A` over any PCA `A`. -/
@[expose]
def natPER (A : Type u) [PartialCombinatoryAlgebra A] : effectiveTopos A where
  carrier := ULift.{u} ℕ
  rel := toAntisymmetrization (· ≤ ·)
    ⟨fun p ↦ {r : A | p.1.down = p.2.down ∧ r = numeral p.1.down}⟩
  symm := by
    refine toAntisymmetrization_le_toAntisymmetrization_iff.mpr ⟨iComb, trivial, ?_⟩
    rintro ⟨m, n⟩ r ⟨hmn, hr⟩; exact ⟨r, by simp, hmn.symm, hr.trans (congrArg numeral hmn)⟩
  trans := by
    refine toAntisymmetrization_le_toAntisymmetrization_iff.mpr ⟨fstComb, trivial, ?_⟩
    rintro ⟨m, n, k⟩ r ⟨a, ⟨hmn, ha⟩, b, ⟨hnk, _⟩, rfl⟩; exact ⟨a, by simp, hmn.trans hnk, ha⟩

/-- **Internal Countable Choice (`AC_ω`) in the Effective Topos**: over any PCA `A`, every strict,
`Y`-extensional, total relation `R` from `natPER A` to `Y : effectiveTopos A` contains the graph
of a functional relation `F : FunctionalRel (natPER A) Y`. -/
theorem effectiveTopos_countableChoice (A : Type u) [PartialCombinatoryAlgebra A]
    (Y : effectiveTopos A) (R : (pcaRealizabilityTripos A).fiber ((natPER A).carrier × Y.carrier))
    (hstrict : R ≤ (pcaRealizabilityTripos A).subst _root_.Prod.fst (natPER A).eqDiag ⊓
      (pcaRealizabilityTripos A).subst _root_.Prod.snd Y.eqDiag)
    (hYext : (pcaRealizabilityTripos A).subst
        (fun t : (natPER A).carrier × Y.carrier × Y.carrier ↦ (t.1, t.2.1)) R ⊓
        (pcaRealizabilityTripos A).subst
          (fun t : (natPER A).carrier × Y.carrier × Y.carrier ↦ (t.2.1, t.2.2)) Y.rel ≤
      (pcaRealizabilityTripos A).subst
        (fun t : (natPER A).carrier × Y.carrier × Y.carrier ↦ (t.1, t.2.2)) R)
    (htotal : (natPER A).eqDiag ≤ (pcaRealizabilityTripos A).ex _root_.Prod.fst R) :
    ∃ F : TriposSet.FunctionalRel (natPER A) Y, F.rel ≤ R := by
  rcases Y with ⟨Yc, Yrel_q, Ysymm, Ytrans⟩
  refine Antisymmetrization.induction_on (r := (· ≤ ·)) Yrel_q (fun E_Y ↦ ?_) Ysymm Ytrans
    R hstrict hYext htotal
  intro Ysymm Ytrans R
  refine Antisymmetrization.induction_on (r := (· ≤ ·)) R fun R₀ hstrict hYext htotal ↦ ?_
  let Yobj : effectiveTopos A := ⟨Yc, toAntisymmetrization (· ≤ ·) E_Y, Ysymm, Ytrans⟩
  obtain ⟨e_tot, _, hetot⟩ := toAntisymmetrization_le_toAntisymmetrization_iff.mp htotal
  obtain ⟨e_ext, _, heext⟩ := toAntisymmetrization_le_toAntisymmetrization_iff.mp hYext
  obtain ⟨e_sr, _, hesr⟩ :=
    toAntisymmetrization_le_toAntisymmetrization_iff.mp (hstrict.trans inf_le_right)
  obtain ⟨e_sym, _, hesym⟩ := toAntisymmetrization_le_toAntisymmetrization_iff.mp Ysymm
  obtain ⟨e_tr, _, hetr⟩ := toAntisymmetrization_le_toAntisymmetrization_iff.mp Ytrans
  obtain ⟨e_Ysr, _, heYsr⟩ := toAntisymmetrization_le_toAntisymmetrization_iff.mp
    (Yobj.subst_rel_le_eqDiag_right _root_.Prod.fst _root_.Prod.snd)
  have hchoose : ∀ n : ULift.{u} ℕ,
      ∃ y : Yc, ∃ b ∈ papp e_tot (numeral n.down), b ∈ R₀.val (n, y) := fun n ↦ by
    obtain ⟨b, hb, ⟨⟨n', y⟩, hn', hbR⟩⟩ := hetot n (numeral n.down) ⟨rfl, rfl⟩
    dsimp only at hn'; subst hn'; exact ⟨y, b, hb, hbR⟩
  choose y_fn b_fn hb_app hb_mem using hchoose
  let F₀ : RelRealizabilityPred (⊤ : ElementarySubPCA A) (ULift.{u} ℕ × Yc) :=
    ⟨fun p ↦ {r : A | ∃ u ∈ E_Y.val (y_fn p.1, p.2), r = pair (numeral p.1.down) u}⟩
  let fstT (t : PCATerm A 1) : PCATerm A 1 := .app (.const fstComb) t
  let sndT (t : PCATerm A 1) : PCATerm A 1 := .app (.const sndComb) t
  let pairT (t₁ t₂ : PCATerm A 1) : PCATerm A 1 := .app (.app (.const pairComb) t₁) t₂
  let ap := @mem_eval_app_local A _; let pr := @mem_eval_pair_local A _
  let fs := @mem_eval_fst_local A _; let sn := @mem_eval_snd_local A _; let ms := @Part.mem_some A
  let F : TriposSet.FunctionalRel (natPER A) Yobj := {
    rel := toAntisymmetrization (· ≤ ·) F₀
    strict := le_inf
      (toAntisymmetrization_le_toAntisymmetrization_iff.mpr ⟨fstComb, trivial,
        fun ⟨n, _⟩ _ ⟨_, _, hr⟩ ↦ ⟨numeral n.down, by rw [hr]; simp, rfl, rfl⟩⟩)
      (toAntisymmetrization_le_toAntisymmetrization_iff.mpr ⟨bCombApp₂ e_Ysr sndComb, trivial,
        fun ⟨n, y⟩ _ ⟨u, hu, hr⟩ ↦ let ⟨v, hv, hvY⟩ := heYsr (y_fn n, y) u hu
          ⟨v, mem_papp_bCombApp₂ (by rw [hr]; simp) hv, hvY⟩⟩)
    relExt := toAntisymmetrization_le_toAntisymmetrization_iff.mpr
      ⟨abst₁ (pairT (fstT (fstT (.var 0)))
        (.app (.const e_tr) (pairT (sndT (sndT (fstT (.var 0)))) (sndT (.var 0))))), trivial, by
        rintro ⟨n₁, n₂, y₁, y₂⟩ _ ⟨_, ⟨_, ⟨hn, rfl⟩, _, ⟨u₁, hu₁, rfl⟩, rfl⟩, s, hs, rfl⟩
        obtain rfl : n₁ = n₂ := ULift.ext hn
        obtain ⟨u₂, hu₂, hu₂E⟩ := hetr (y_fn n₁, y₁, y₂) (pair u₁ s) ⟨u₁, hu₁, s, hs, rfl⟩
        exact ⟨pair (numeral n₁.down) u₂, mem_papp_abst₁ (pr (fs (fs (ms _)))
          (ap (ms e_tr) (pr (sn (sn (fs (ms _)))) (sn (ms _))) hu₂)), u₂, hu₂E, rfl⟩⟩
    singleValued := toAntisymmetrization_le_toAntisymmetrization_iff.mpr
      ⟨abst₁ (.app (.const e_tr) (pairT (.app (.const e_sym) (sndT (fstT (.var 0))))
        (sndT (sndT (.var 0))))), trivial, by
        rintro ⟨n, y₁, y₂⟩ _ ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
        obtain ⟨u₁', hu₁', hu₁'E⟩ := hesym (y₁, y_fn n) u₁ hu₁
        obtain ⟨u₃, hu₃, hu₃E⟩ := hetr (y₁, y_fn n, y₂) (pair u₁' u₂) ⟨u₁', hu₁'E, u₂, hu₂, rfl⟩
        exact ⟨u₃, mem_papp_abst₁ (ap (ms e_tr)
          (pr (ap (ms e_sym) (sn (fs (ms _))) hu₁') (sn (sn (ms _)))) hu₃), hu₃E⟩⟩
    total := toAntisymmetrization_le_toAntisymmetrization_iff.mpr
      ⟨abst₁ (pairT (.var 0) (.app (.const e_sr) (.app (.const e_tot) (.var 0)))), trivial, by
        rintro n _ ⟨_, rfl⟩
        obtain ⟨v, hv, hvE⟩ := hesr (n, y_fn n) (b_fn n) (hb_mem n)
        exact ⟨pair (numeral n.down) v, mem_papp_abst₁ (pr (ms _)
          (ap (ms e_sr) (ap (ms e_tot) (ms _) (hb_app n)) hv)), ⟨(n, y_fn n), rfl, v, hvE, rfl⟩⟩⟩ }
  refine ⟨F, toAntisymmetrization_le_toAntisymmetrization_iff.mpr
    ⟨abst₁ (.app (.const e_ext) (pairT (.app (.const e_tot) (fstT (.var 0))) (sndT (.var 0)))),
     trivial, ?_⟩⟩
  rintro ⟨n, y⟩ _ ⟨u, hu, rfl⟩
  obtain ⟨w, hw, hwR⟩ := heext (n, y_fn n, y) (pair (b_fn n) u) ⟨b_fn n, hb_mem n, u, hu, rfl⟩
  exact ⟨w, mem_papp_abst₁ (ap (ms e_ext)
    (pr (ap (ms e_tot) (fs (ms _)) (hb_app n)) (sn (ms _))) hw), hwR⟩

/-- **Failure of Excluded Middle in the Turing Realizability Tripos**: in
`pcaRealizabilityTripos Realizability.KleeneFirst`, `φ ⊔ φᶜ ≠ ⊤` on `Bool`. -/
theorem kleeneFirst_not_excludedMiddle_tripos :
    ∃ φ : (pcaRealizabilityTripos Realizability.KleeneFirst).fiber Bool, φ ⊔ φᶜ ≠ ⊤ := by
  let φ₀ : RelRealizabilityPred (⊤ : ElementarySubPCA Realizability.KleeneFirst) Bool :=
    ⟨fun b ↦ if b then {kComb} else ∅⟩
  refine ⟨toAntisymmetrization (· ≤ ·) φ₀, fun h ↦ ?_⟩
  rcases toAntisymmetrization_le_toAntisymmetrization_iff.mp h.ge with ⟨e, _, he⟩
  obtain ⟨r₁, hr₁, hr₁mem⟩ := he true kComb trivial
  obtain ⟨r₂, hr₂, hr₂mem⟩ := he false kComb trivial
  have hreq : r₁ = r₂ := Part.mem_unique hr₁ hr₂; subst hreq
  have hfst₁ : papp fstComb r₁ = Part.some (numeral 0) := by
    rcases hr₁mem with ⟨_, _, rfl⟩ | ⟨_, hb, rfl⟩
    · exact papp_fstComb_pair _ _
    · have hk : (kComb : Realizability.KleeneFirst) ∈ φ₀.val true := by simp [φ₀]
      rw [RelRealizabilityPred.mem_compl_val_iff.mp hb] at hk; exact False.elim hk
  have hfst₂ : papp fstComb r₁ = Part.some (numeral 1) := by
    rcases hr₂mem with ⟨_, ha, rfl⟩ | ⟨_, _, rfl⟩
    · simp [φ₀] at ha
    · exact papp_fstComb_pair _ _
  exact Nat.zero_ne_one (numeral_injective (Part.some_inj.mp (hfst₁.symm.trans hfst₂)))

private abbrev IsExtPred {P : CategoryTheory.SetTripos.{w, u}} (X : TriposSet P)
    (φ : P.fiber X.carrier) : Prop :=
  ∀ {Γ : Type u} (a₁ a₂ : Γ → X.carrier),
    P.subst a₁ φ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel ≤ P.subst a₂ φ

private lemma omegaObj_genericPred_ext (P : CategoryTheory.SetTripos.{w, u}) :
    IsExtPred (TriposSet.omegaObj P) P.genericPred := fun _ _ ↦ by
  rw [TriposSet.omegaObj_rel]
  simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def]
  exact (le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans himp_inf_le

private lemma omegaObj_compl_ext (P : CategoryTheory.SetTripos.{w, u}) :
    IsExtPred (TriposSet.omegaObj P) P.genericPredᶜ := fun {Γ} a₁ a₂ ↦ by
  rw [TriposSet.omegaObj_rel]
  simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def]
  have hc : ∀ x : Γ → P.genericCarrier, P.subst x P.genericPredᶜ = (P.subst x P.genericPred)ᶜ :=
    fun x ↦ (P.hasFrobenius (TypeCat.ofHom x)).reindex_compl P.genericPred
  rw [hc a₁, hc a₂, le_compl_iff_disjoint_right, disjoint_iff, ← le_bot_iff]
  exact (le_inf ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right).trans
    himp_inf_le) (inf_le_left.trans inf_le_left)).trans inf_compl_eq_bot.le

private lemma omegaObj_em_ext (P : CategoryTheory.SetTripos.{w, u}) :
    IsExtPred (TriposSet.omegaObj P) (P.genericPred ⊔ P.genericPredᶜ) := fun a₁ a₂ ↦ by
  rw [P.subst_sup, P.subst_sup, inf_sup_right]
  exact sup_le ((omegaObj_genericPred_ext P a₁ a₂).trans le_sup_left)
    ((omegaObj_compl_ext P a₁ a₂).trans le_sup_right)

private lemma omegaObj_imgPred_ext {P : CategoryTheory.SetTripos.{w, u}}
    {W : TriposSet P} (M : TriposSet.FunctionalRel W (TriposSet.omegaObj P)) :
    IsExtPred (TriposSet.omegaObj P) (P.ex _root_.Prod.snd M.rel) := fun {Γ} a₁ a₂ ↦ by
  refine P.subst_ex_inf_le a₁ _root_.Prod.snd M.rel _ _ ?_
  let Q := {q : Γ × W.carrier × (TriposSet.omegaObj P).carrier // a₁ q.1 = q.2.2}
  rw [(P.subst_comp (fun q : Q ↦ q.1.1) a₂ _).symm]
  refine P.le_subst_ex_of_witness (fun q : Q ↦ a₂ q.1.1) _root_.Prod.snd
    (fun q : Q ↦ (q.1.2.1, a₂ q.1.1)) rfl ?_
  have hsub : P.subst (fun q : Q ↦ q.1.2) M.rel = P.subst (fun q : Q ↦ (q.1.2.1, a₁ q.1.1)) M.rel :=
    by congr 2; funext q; exact Prod.ext rfl q.2.symm
  rw [← P.subst_comp, hsub]
  exact (le_inf (le_inf (inf_le_left.trans (M.subst_strict_rel_left _ _)) inf_le_left)
    inf_le_right).trans (M.subst_relExt (fun q : Q ↦ q.1.2.1) _ _ _)

private lemma restrictIncl_mono {P : CategoryTheory.SetTripos.{w, u}} (X : TriposSet P)
    (φ : P.fiber X.carrier) (hφ : IsExtPred X φ) :
    @Mono (TriposSet P) _ (TriposSet.restrictObj X φ hφ) X
      (Quotient.mk (TriposSet.functionalRelSetoid (TriposSet.restrictObj X φ hφ) X)
        (TriposSet.restrictIncl X φ hφ)) := by
  refine TriposSet.mono_of_injective (TriposSet.restrictIncl X φ hφ) ?_
  rw [TriposSet.restrictIncl_rel, TriposSet.restrictObj_rel]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  exact le_inf ((le_inf (inf_le_left.trans inf_le_left) ((inf_le_right.trans inf_le_left).trans
    (X.subst_swap_rel _ _))).trans (X.subst_trans_rel (fun t : X.carrier × X.carrier × X.carrier ↦
    t.1) _ _)) (inf_le_left.trans inf_le_right)

private def restrictSubobj {P : CategoryTheory.SetTripos.{w, u}} (X : TriposSet P)
    (φ : P.fiber X.carrier) (hφ : IsExtPred X φ) : Subobject X :=
  have _ := restrictIncl_mono X φ hφ
  Subobject.mk (Quotient.mk (TriposSet.functionalRelSetoid _ _) (TriposSet.restrictIncl X φ hφ) :
    TriposSet.restrictObj X φ hφ ⟶ X)

private lemma restrictSubobj_mono {P : CategoryTheory.SetTripos.{w, u}} (X : TriposSet P)
    {φ₁ φ₂ : P.fiber X.carrier} (hle : φ₁ ≤ φ₂) (h₁ : IsExtPred X φ₁) (h₂ : IsExtPred X φ₂) :
    restrictSubobj X φ₁ h₁ ≤ restrictSubobj X φ₂ h₂ := by
  dsimp only [restrictSubobj]; have _ := restrictIncl_mono X φ₁ h₁
  have _ := restrictIncl_mono X φ₂ h₂
  let R₁ := TriposSet.restrictObj X φ₁ h₁; let R₂ := TriposSet.restrictObj X φ₂ h₂
  refine Subobject.mk_le_mk_of_comm (Quotient.mk _ ({
    rel := (TriposSet.restrictIncl X φ₁ h₁).rel
    strict := by
      rw [TriposSet.restrictIncl_rel, TriposSet.restrictObj_eqDiag, TriposSet.restrictObj_eqDiag,
        P.subst_inf, P.subst_inf]
      have hL : X.rel ≤ P.subst _root_.Prod.fst X.eqDiag := by
        simpa only [P.subst_id] using X.subst_rel_le_eqDiag_left _root_.Prod.fst _root_.Prod.snd
      have hR : X.rel ≤ P.subst _root_.Prod.snd X.eqDiag := by
        simpa only [P.subst_id] using X.subst_rel_le_eqDiag_right _root_.Prod.fst _root_.Prod.snd
      have h12 : P.subst _root_.Prod.fst φ₁ ⊓ X.rel ≤ P.subst _root_.Prod.snd φ₁ := by
        simpa only [P.subst_id] using h₁ _root_.Prod.fst _root_.Prod.snd
      exact le_inf (le_inf (inf_le_left.trans hL) inf_le_right) (le_inf (inf_le_left.trans hR)
        (((le_inf inf_le_right inf_le_left).trans h12).trans ((P.subst _).monotone hle)))
    relExt := by
      rw [TriposSet.restrictIncl_rel, TriposSet.restrictObj_rel, TriposSet.restrictObj_rel]
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      exact le_inf ((le_inf ((le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans (X.subst_trans_rel
        (fun t : X.carrier × X.carrier × X.carrier × X.carrier ↦ t.1) _ _))
        (inf_le_right.trans inf_le_left)).trans (X.subst_trans_rel
        (fun t : X.carrier × X.carrier × X.carrier × X.carrier ↦ t.1) _ _))
        (inf_le_left.trans (inf_le_left.trans inf_le_right))
    singleValued := by
      rw [TriposSet.restrictIncl_rel, TriposSet.restrictObj_rel]
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      exact le_inf ((le_inf ((inf_le_left.trans inf_le_left).trans (X.subst_swap_rel _ _))
        (inf_le_right.trans inf_le_left)).trans (X.subst_trans_rel
        (fun t : X.carrier × X.carrier × X.carrier ↦ t.2.1) _ _))
        (((le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_left)).trans
          (h₁ _ _)).trans ((P.subst _).monotone hle))
    total := (TriposSet.restrictIncl X φ₁ h₁).total } : TriposSet.FunctionalRel R₁ R₂))
    (congrArg (Quotient.mk _) (TriposSet.FunctionalRel.eq_of_le ?_))
  rw [TriposSet.FunctionalRel.comp_rel, TriposSet.restrictIncl_rel, TriposSet.restrictIncl_rel,
    P.ex_le_iff]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  exact le_inf ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
    (X.subst_trans_rel (fun t : X.carrier × X.carrier × X.carrier ↦ t.1) _ _))
    (inf_le_left.trans inf_le_right)

private lemma omegaObj_le_of_restrictSubobj_le {P : CategoryTheory.SetTripos.{w, u}}
    {φ₁ φ₂ : P.fiber (TriposSet.omegaObj P).carrier} (h₁ : IsExtPred (TriposSet.omegaObj P) φ₁)
    (h₂ : IsExtPred (TriposSet.omegaObj P) φ₂)
    (hle : restrictSubobj (TriposSet.omegaObj P) φ₁ h₁ ≤
      restrictSubobj (TriposSet.omegaObj P) φ₂ h₂) : φ₁ ≤ φ₂ := by
  let Ω := TriposSet.omegaObj P
  let f₁ : TriposSet.restrictObj Ω φ₁ h₁ ⟶ Ω := Quotient.mk _ (TriposSet.restrictIncl Ω φ₁ h₁)
  let f₂ : TriposSet.restrictObj Ω φ₂ h₂ ⟶ Ω := Quotient.mk _ (TriposSet.restrictIncl Ω φ₂ h₂)
  have _ : Mono f₁ := restrictIncl_mono Ω φ₁ h₁; have _ := restrictIncl_mono Ω φ₂ h₂
  have hle' : Subobject.mk f₁ ≤ Subobject.mk f₂ := hle
  let k' : TriposSet.restrictObj Ω φ₁ h₁ ⟶ TriposSet.restrictObj Ω φ₂ h₂ :=
    (Subobject.underlyingIso f₁).inv ≫ Subobject.ofLE (Subobject.mk f₁) (Subobject.mk f₂) hle' ≫
      (Subobject.underlyingIso f₂).hom
  rcases Quotient.exists_rep k' with ⟨K, hK⟩
  have hcomp : TriposSet.FunctionalRel.comp K (TriposSet.restrictIncl Ω φ₂ h₂) =
      TriposSet.restrictIncl Ω φ₁ h₁ := by
    refine TriposSet.functionalRelSetoid_rel_eq (Quotient.exact ?_)
    change Quotient.mk _ K ≫ f₂ = f₁; rw [hK]; simp only [k', Category.assoc]
    rw [Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow,
      ← Subobject.underlyingIso_hom_comp_eq_mk, Iso.inv_hom_id_assoc]
  have hsub : (TriposSet.FunctionalRel.comp K (TriposSet.restrictIncl Ω φ₂ h₂)).rel ≤
      P.subst _root_.Prod.snd φ₂ := by
    rw [TriposSet.FunctionalRel.comp_rel, TriposSet.restrictIncl_rel, P.ex_le_iff]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact (le_inf (inf_le_right.trans inf_le_right) (inf_le_right.trans inf_le_left)).trans (h₂ _ _)
  rw [hcomp, TriposSet.restrictIncl_rel] at hsub
  have hdiag := (P.subst (fun x : Ω.carrier ↦ (x, x))).monotone hsub
  rw [P.subst_inf, ← P.subst_comp, ← P.subst_comp, ← TriposSet.eqDiag_def,
    TriposSet.omegaObj_eqDiag, top_inf_eq] at hdiag
  simpa only [Function.comp_def, P.subst_id] using hdiag

private lemma omegaObj_subobj_eq_restrictSubobj {P : CategoryTheory.SetTripos.{w, u}}
    (c : Subobject (TriposSet.omegaObj P))
    (M : TriposSet.FunctionalRel (c : TriposSet P) (TriposSet.omegaObj P))
    (hM : (Quotient.mk (TriposSet.functionalRelSetoid (c : TriposSet P) (TriposSet.omegaObj P)) M :
      (c : TriposSet P) ⟶ TriposSet.omegaObj P) = c.arrow) :
    c = restrictSubobj (TriposSet.omegaObj P) (P.ex _root_.Prod.snd M.rel)
      (omegaObj_imgPred_ext M) := by
  let Ω := TriposSet.omegaObj P; let C : TriposSet P := c; let ψ := P.ex _root_.Prod.snd M.rel
  have hψ : IsExtPred Ω ψ := omegaObj_imgPred_ext M
  let Rψ := TriposSet.restrictObj Ω ψ hψ; let iψ := TriposSet.restrictIncl Ω ψ hψ
  let f : Rψ ⟶ Ω := Quotient.mk _ iψ; have _ : Mono f := restrictIncl_mono Ω ψ hψ
  have hMmono : @Mono (TriposSet P) _ C Ω (Quotient.mk _ M) := by rw [hM]; infer_instance
  change c = Subobject.mk f; refine le_antisymm ?_ ?_
  · refine Subobject.le_of_comm (Quotient.mk _ ({
      rel := M.rel, total := M.total
      strict := by rw [TriposSet.restrictObj_eqDiag, TriposSet.omegaObj_eqDiag, top_inf_eq]
                   exact le_inf (M.strict.trans inf_le_left) ((P.ex_le_iff _ _ _).mp le_rfl)
      relExt := by rw [TriposSet.restrictObj_rel]
                   simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
                   exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans M.relExt
      singleValued := by
        rw [TriposSet.restrictObj_rel]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        have hm := (P.subst (fun t : C.carrier × Ω.carrier × Ω.carrier ↦
          (t.1, t.2.1))).monotone ((P.ex_le_iff _root_.Prod.snd M.rel ψ).mp le_rfl)
        rw [← P.subst_comp] at hm; exact le_inf M.singleValued (inf_le_left.trans hm) } :
      TriposSet.FunctionalRel C Rψ) ≫ (Subobject.underlyingIso f).inv) ?_
    rw [Category.assoc, ← Subobject.underlyingIso_hom_comp_eq_mk, Iso.inv_hom_id_assoc, ← hM]
    refine congrArg (Quotient.mk _) (TriposSet.FunctionalRel.eq_of_le ?_)
    rw [TriposSet.FunctionalRel.comp_rel, TriposSet.restrictIncl_rel, P.ex_le_iff]
    exact (le_inf (le_inf (inf_le_left.trans (M.subst_strict_rel_left _ _)) inf_le_left)
      (inf_le_right.trans ((P.subst _).monotone inf_le_left))).trans
      (M.subst_relExt (fun t : C.carrier × Ω.carrier × Ω.carrier ↦ t.1) _ _ _)
  · let L : TriposSet.FunctionalRel Rψ C := {
      rel := P.subst _root_.Prod.fst ψ ⊓ P.subst _root_.Prod.swap M.rel
      strict := by rw [TriposSet.restrictObj_eqDiag, TriposSet.omegaObj_eqDiag, top_inf_eq]
                   exact le_inf inf_le_left (inf_le_right.trans (M.subst_strict_left _ _))
      relExt := by
        rw [TriposSet.restrictObj_rel]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        exact le_inf ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
          ((inf_le_left.trans (inf_le_left.trans inf_le_left)).trans
            (Ω.subst_swap_rel _ _))).trans (hψ _ _))
          ((le_inf (le_inf (inf_le_right.trans (C.subst_swap_rel _ _))
            (inf_le_left.trans (inf_le_right.trans inf_le_right)))
            ((inf_le_left.trans (inf_le_left.trans inf_le_left)).trans
              (Ω.subst_swap_rel _ _))).trans (M.subst_relExt
            (fun t : Ω.carrier × Ω.carrier × C.carrier × C.carrier ↦ t.2.2.2) _ _ _))
      singleValued := by
        have h := (P.subst (fun t : Ω.carrier × C.carrier × C.carrier ↦
          (t.2.1, t.2.2, t.1))).monotone (@TriposSet.injective_of_mono P _ _ M hMmono)
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def] at h ⊢
        exact (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)).trans h
      total := by
        rw [TriposSet.restrictObj_eqDiag, TriposSet.omegaObj_eqDiag, top_inf_eq]
        calc ψ = ψ ⊓ P.ex _root_.Prod.snd M.rel := (inf_idem ψ).symm
          _ = P.ex _root_.Prod.snd (M.rel ⊓ P.subst _root_.Prod.snd ψ) := by
              rw [inf_comm, P.ex_inf_subst]
          _ ≤ P.ex _root_.Prod.fst (P.subst _root_.Prod.fst ψ ⊓ P.subst _root_.Prod.swap M.rel) :=
              (P.ex_le_iff _ _ _).mpr (P.le_subst_ex_of_witness _root_.Prod.snd _root_.Prod.fst
                _root_.Prod.swap rfl (by
                  rw [P.subst_inf, ← P.subst_comp, ← P.subst_comp,
                    show (_root_.Prod.swap ∘ _root_.Prod.swap : C.carrier × Ω.carrier → _) =
                      _root_.id from funext fun _ ↦ rfl, P.subst_id]
                  exact le_inf inf_le_right inf_le_left)) }
    refine Subobject.le_of_comm ((Subobject.underlyingIso f).hom ≫ Quotient.mk _ L) ?_
    rw [Category.assoc, ← hM, ← Subobject.underlyingIso_hom_comp_eq_mk]; congr 1
    refine congrArg (Quotient.mk _) (TriposSet.FunctionalRel.eq_of_le ?_)
    rw [TriposSet.FunctionalRel.comp_rel, TriposSet.restrictIncl_rel, P.ex_le_iff]; dsimp only [L]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact le_inf ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
      (M.subst_singleValued (fun t : Ω.carrier × C.carrier × Ω.carrier ↦ t.2.1) _ _))
      (inf_le_left.trans inf_le_left)

/-- **Non-Booleanness of `TriposSet.omegaObj P` from Failure of Excluded Middle in `P`**:
if some fiber `P.fiber X` fails `φ ⊔ φᶜ = ⊤`, then the generic subobject of `TriposSet.omegaObj P`
has no Boolean complement in `Subobject (TriposSet.omegaObj P)`. -/
theorem omegaObj_not_boolean_of_not_excludedMiddle (P : CategoryTheory.SetTripos.{w, u})
    (hEM : ∃ (X : Type u) (φ : P.fiber X), φ ⊔ φᶜ ≠ ⊤) :
    ∃ m : Subobject (TriposSet.omegaObj P), ∀ c : Subobject (TriposSet.omegaObj P),
      (∀ b : Subobject (TriposSet.omegaObj P), b ≤ m → b ≤ c → ∀ y, b ≤ y) →
      ∃ u : Subobject (TriposSet.omegaObj P), m ≤ u ∧ c ≤ u ∧ u ≠ ⊤ := by
  let Ω := TriposSet.omegaObj P
  refine ⟨restrictSubobj Ω P.genericPred (omegaObj_genericPred_ext P), fun c hdisj ↦ ?_⟩
  rcases Quotient.exists_rep c.arrow with ⟨M, hM⟩
  have hc_eq := omegaObj_subobj_eq_restrictSubobj c M hM
  let ψ : P.fiber Ω.carrier := P.ex _root_.Prod.snd M.rel
  have hθ_ext : IsExtPred Ω (P.genericPred ⊓ ψ) := fun a₁ a₂ ↦ by
    rw [P.subst_inf a₁, P.subst_inf a₂]
    exact le_inf ((inf_le_inf_right _ inf_le_left).trans (omegaObj_genericPred_ext P a₁ a₂))
      ((inf_le_inf_right _ inf_le_right).trans (omegaObj_imgPred_ext M a₁ a₂))
  have hbot_ext : IsExtPred Ω ⊥ := fun _ _ ↦ by rw [P.subst_bot, bot_inf_eq]; exact bot_le
  have hθ_bot : P.genericPred ⊓ ψ ≤ ⊥ := omegaObj_le_of_restrictSubobj_le hθ_ext hbot_ext
    (hdisj (restrictSubobj Ω (P.genericPred ⊓ ψ) hθ_ext)
      (restrictSubobj_mono Ω inf_le_left hθ_ext (omegaObj_genericPred_ext P))
      (hc_eq ▸ restrictSubobj_mono Ω inf_le_right hθ_ext (omegaObj_imgPred_ext M))
      (restrictSubobj Ω ⊥ hbot_ext))
  have hψ_le_compl : ψ ≤ P.genericPredᶜ :=
    le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (le_bot_iff.mp hθ_bot))
  have htop_ext : IsExtPred Ω ⊤ := fun _ _ ↦ by rw [P.subst_top, P.subst_top]; exact le_top
  refine ⟨restrictSubobj Ω (P.genericPred ⊔ P.genericPredᶜ) (omegaObj_em_ext P),
    restrictSubobj_mono Ω le_sup_left (omegaObj_genericPred_ext P) (omegaObj_em_ext P),
    hc_eq ▸ restrictSubobj_mono Ω (hψ_le_compl.trans le_sup_right) (omegaObj_imgPred_ext M)
      (omegaObj_em_ext P), fun hutop ↦ ?_⟩
  have htop_le : (⊤ : P.fiber Ω.carrier) ≤ P.genericPred ⊔ P.genericPredᶜ :=
    omegaObj_le_of_restrictSubobj_le htop_ext (omegaObj_em_ext P) (by rw [hutop]; exact le_top)
  rcases hEM with ⟨X, φ, hφ⟩; obtain ⟨χ, hχ⟩ := P.classifies φ
  have hsub := (P.subst χ).monotone htop_le
  rw [P.subst_top, P.subst_sup, (P.hasFrobenius (TypeCat.ofHom χ)).reindex_compl, hχ] at hsub
  exact hφ (top_unique hsub)
/-- **Failure of Excluded Middle in Hyland's Effective Topos**: in `effectiveTopos KleeneFirst`,
the subobject classifier `TriposSet.omegaObj _` is non-Boolean. -/
theorem kleeneFirst_not_excludedMiddle_effectiveTopos :
    ∃ m : Subobject (TriposSet.omegaObj (pcaRealizabilityTripos Realizability.KleeneFirst)),
      ∀ c : Subobject (TriposSet.omegaObj (pcaRealizabilityTripos Realizability.KleeneFirst)),
        (∀ b : Subobject (TriposSet.omegaObj (pcaRealizabilityTripos Realizability.KleeneFirst)),
          b ≤ m → b ≤ c → ∀ y, b ≤ y) →
        ∃ u : Subobject (TriposSet.omegaObj (pcaRealizabilityTripos Realizability.KleeneFirst)),
          m ≤ u ∧ c ≤ u ∧ u ≠ ⊤ :=
  omegaObj_not_boolean_of_not_excludedMiddle (pcaRealizabilityTripos Realizability.KleeneFirst)
    ⟨Bool, kleeneFirst_not_excludedMiddle_tripos⟩
/-- In relative realizability over `(KleeneSecond, KleeneSecond.effectiveSubPCA)`, Excluded Middle
fails already on the terminal fiber `P(1)`. -/
theorem kleeneSecond_effective_not_excludedMiddle_terminal :
    ∃ φ : (relRealizabilityTripos Realizability.KleeneSecond.effectiveSubPCA).fiber PUnit.{1},
      φ ⊔ φᶜ ≠ ⊤ := by
  let A' := Realizability.KleeneSecond.effectiveSubPCA
  let d := Realizability.KleeneSecond.ofSeq Realizability.KleeneSecond.diagSeq
  let φ₀ : RelRealizabilityPred A' PUnit.{1} := ⟨fun _ ↦ {d}⟩
  refine ⟨toAntisymmetrization (· ≤ ·) φ₀, fun h ↦ ?_⟩
  rcases toAntisymmetrization_le_toAntisymmetrization_iff.mp h.ge with ⟨e, he, htop⟩
  obtain ⟨r, hr, hrmem⟩ := htop PUnit.unit kComb trivial
  have hrA' : r ∈ A' := A'.papp_mem he A'.kComb_mem hr
  rcases hrmem with ⟨a, ha, rfl⟩ | ⟨_, hb, rfl⟩
  · obtain rfl : a = d := Set.mem_singleton_iff.mp ha
    exact Realizability.KleeneSecond.not_computable_diagSeq
      (Realizability.KleeneSecond.mem_effectiveSubPCA_iff.mp
        (A'.papp_mem (sndComb_mem A') hrA' (by rw [papp_sndComb_pair]; exact Part.mem_some d)))
  · have hd : d ∈ φ₀.val PUnit.unit := Set.mem_singleton d
    rw [RelRealizabilityPred.mem_compl_val_iff.mp hb] at hd; exact hd
/-- **Joint Non-Vacuity Witness for Hyland's Effective Topos**: over `Realizability.KleeneFirst`,
`effectiveTopos KleeneFirst` simultaneously has finite limits, subobject classifier, power
objects, elementary-topos and regular-category structure, internal Countable Choice, and failure
of Excluded Middle in both the tripos and `omegaObj`. -/
theorem exists_nontrivial_effectiveTopos_choice_nonClassical :
    let P := pcaRealizabilityTripos Realizability.KleeneFirst
    Limits.HasFiniteLimits (effectiveTopos Realizability.KleeneFirst) ∧
    HasSubobjectClassifier (effectiveTopos Realizability.KleeneFirst) ∧
    HasPowerObjects (effectiveTopos Realizability.KleeneFirst) ∧
    IsElementaryTopos (effectiveTopos Realizability.KleeneFirst) ∧
    Regular (effectiveTopos Realizability.KleeneFirst) ∧
    (∀ (Y : effectiveTopos Realizability.KleeneFirst)
        (R : P.fiber ((natPER Realizability.KleeneFirst).carrier × Y.carrier)),
      R ≤ P.subst _root_.Prod.fst (natPER Realizability.KleeneFirst).eqDiag ⊓
        P.subst _root_.Prod.snd Y.eqDiag →
      P.subst (fun t : (natPER Realizability.KleeneFirst).carrier × Y.carrier × Y.carrier ↦
          (t.1, t.2.1)) R ⊓
        P.subst (fun t : (natPER Realizability.KleeneFirst).carrier × Y.carrier × Y.carrier ↦
          (t.2.1, t.2.2)) Y.rel ≤
        P.subst (fun t : (natPER Realizability.KleeneFirst).carrier × Y.carrier × Y.carrier ↦
          (t.1, t.2.2)) R →
      (natPER Realizability.KleeneFirst).eqDiag ≤ P.ex _root_.Prod.fst R →
      ∃ F : TriposSet.FunctionalRel (natPER Realizability.KleeneFirst) Y, F.rel ≤ R) ∧
    (∃ φ : P.fiber Bool, φ ⊔ φᶜ ≠ ⊤) ∧
    (∃ m : Subobject (TriposSet.omegaObj P), ∀ c : Subobject (TriposSet.omegaObj P),
      (∀ b : Subobject (TriposSet.omegaObj P), b ≤ m → b ≤ c → ∀ y, b ≤ y) →
      ∃ u : Subobject (TriposSet.omegaObj P), m ≤ u ∧ c ≤ u ∧ u ≠ ⊤) := by
  have hex := triposPERCategory_finiteLimits_exact
    (pcaRealizabilityTripos Realizability.KleeneFirst)
  exact ⟨hex.1, hex.2.1, hex.2.2.1, hex.2.2.2.1, hex.2.2.2.2.1,
    fun Y R hs he ht ↦ effectiveTopos_countableChoice Realizability.KleeneFirst Y R hs he ht,
    kleeneFirst_not_excludedMiddle_tripos, kleeneFirst_not_excludedMiddle_effectiveTopos⟩
end EffectiveToposSection
end PaperLib.Logic.Realizability.Tripos
