module

public import PaperLib.ModelTheory.Algebra.DivisibleGroup
public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
public import PaperLib.ModelTheory.Algebra.Module
public import PaperLib.ModelTheory.UniversalAlgebra.Product
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.ModelTheory.DirectLimit

import PaperLib.ModelTheory.Algebra.ModelCompleteness
import PaperLib.ModelTheory.Stability.Categoricity.Basic
import PaperLib.ModelTheory.Stability.Categoricity.Defs
import PaperLib.ModelTheory.Semantics.Diagram.Basic
import PaperLib.ModelTheory.Semantics.Diagram.LosTarski
import PaperLib.ModelTheory.Semantics.DirectPower
import PaperLib.ModelTheory.Semantics.Preservation
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Equivalence
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.TFAE

/-!
# Chang–Łoś–Suszko Preservation, Łoś–Vaught Test, and Feferman–Vaught Theorems

Formalized under standard Lean axioms in three sections:
1. **$\Pi_2$ / Chang–Łoś–Suszko Preservation and Keisler Sandwiches**: `IsPiTwoFormula`,
   `IsUniversalExistential`, direct-limit and substructure chain-union preservation,
   `keislerSandwich_pi2_iff_preservedDownward`, `changLosSuszko_pi2_iff_unionChainClosed`,
   universe-unrestricted transfer, and `noTopOrderSentence` / `hasTopOrderSentence` witnesses.
2. **Łoś–Vaught Categoricity Completeness Test**: `losVaughtTest_kappaCategorical_complete`
   instantiated on `dlo`, `Theory.ACF p`, `Theory.torsionFreeDivisibleGroup`, and infinite
   vector spaces over finite division rings and `GaloisField p n` (`infiniteVecSpaceTheory`).
3. **Feferman–Vaught Theorems and Horn Preservation**: Cartesian products, direct powers,
   finite products, tagged disjoint sums (`taggedDisjointSumLang`), universal atomic Horn
   preservation bridges, and `ℚ` / `ℝ` / `PUnit` witnesses.
-/

public section

namespace PaperLib.ModelTheory.AECHanfRadoSelection

open _root_.Cardinal _root_.FirstOrder _root_.FirstOrder.Language

/-! ### 1. Universal-Existential (`Π₂`) Formulas, Chain Unions, and Keisler Sandwiches -/

section PiTwoAndUniversalExistential
universe u v u' w
variable {L : Language.{u, v}} {α : Type u'}

/-- A bounded `L`-formula is syntactically $\Pi_2$ (`IsPiTwoFormula`) when it belongs to level `2`
of the syntactic prenex hierarchy (`BoundedFormula.IsPi 2`). -/
def IsPiTwoFormula {n : ℕ} (φ : L.BoundedFormula α n) : Prop := φ.IsPi 2

/-- Definitional unfolding of `IsPiTwoFormula`. -/
theorem isPiTwoFormula_def {n : ℕ} (φ : L.BoundedFormula α n) :
    IsPiTwoFormula φ = φ.IsPi 2 := by rfl

/-- A bounded formula satisfies `IsPiTwoFormula` iff it satisfies `BoundedFormula.IsPi 2`. -/
@[simp, grind =] theorem isPiTwoFormula_iff {n : ℕ} (φ : L.BoundedFormula α n) :
    IsPiTwoFormula φ ↔ φ.IsPi 2 := Iff.rfl

private lemma isSigma_one_iff_isExistential {n : ℕ} {φ : L.BoundedFormula α n} :
    φ.IsSigma 1 ↔ φ.IsExistential :=
  ⟨fun h ↦ by induction h with | base hb => exact hb.isExistential | ex _ ih => exact ih.ex,
   fun h ↦ by induction h with | of_isQF hq => exact hq.isSigma 1 | ex _ ih => exact ih.ex⟩

/-- The positive Boolean and universal closure of existential bounded `L`-formulas: generated from
`BoundedFormula.IsExistential` under `all`, `⊓`, and `⊔`. -/
inductive IsUniversalExistential {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | of_isExistential {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsExistential) :
      IsUniversalExistential φ
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsUniversalExistential φ) :
      IsUniversalExistential φ.all
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n} (hφ : IsUniversalExistential φ)
      (hψ : IsUniversalExistential ψ) : IsUniversalExistential (φ ⊓ ψ)
  | sup {n : ℕ} {φ ψ : L.BoundedFormula α n} (hφ : IsUniversalExistential φ)
      (hψ : IsUniversalExistential ψ) : IsUniversalExistential (φ ⊔ ψ)

/-- `⊥` is universal-existential. -/
@[simp] theorem isUniversalExistential_bot {n : ℕ} :
    IsUniversalExistential (⊥ : L.BoundedFormula α n) :=
  .of_isExistential BoundedFormula.isQF_bot.isExistential

/-- `⊤` is universal-existential. -/
@[simp] theorem isUniversalExistential_top {n : ℕ} :
    IsUniversalExistential (⊤ : L.BoundedFormula α n) :=
  .of_isExistential BoundedFormula.IsQF.top.isExistential

/-- Every quantifier-free formula is universal-existential. -/
theorem isUniversalExistential_of_isQF {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    IsUniversalExistential φ := .of_isExistential hφ.isExistential

/-- Every existential formula is universal-existential. -/
@[simp] theorem isUniversalExistential_of_isExistential {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistential) : IsUniversalExistential φ := .of_isExistential hφ

/-- Universal quantification preserves `IsUniversalExistential`. -/
@[simp] theorem isUniversalExistential_all {n : ℕ} {φ : L.BoundedFormula α (n + 1)}
    (hφ : IsUniversalExistential φ) : IsUniversalExistential φ.all := .all hφ

/-- Conjunction preserves `IsUniversalExistential`. -/
@[simp] theorem isUniversalExistential_inf {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (hφ : IsUniversalExistential φ) (hψ : IsUniversalExistential ψ) :
    IsUniversalExistential (φ ⊓ ψ) := .inf hφ hψ

/-- Disjunction preserves `IsUniversalExistential`. -/
@[simp] theorem isUniversalExistential_sup {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (hφ : IsUniversalExistential φ) (hψ : IsUniversalExistential ψ) :
    IsUniversalExistential (φ ⊔ ψ) := .sup hφ hψ

/-- Every syntactic $\Pi_2$ formula (`BoundedFormula.IsPi 2`) is universal-existential. -/
@[simp] theorem isUniversalExistential_of_isPi_two {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsPi 2) : IsUniversalExistential φ := by
  induction hφ with
  | base hb => exact .of_isExistential (isSigma_one_iff_isExistential.mp hb)
  | all _ ih => exact .all ih

/-- `⊥` is syntactically $\Pi_2$. -/
theorem isPiTwoFormula_bot {n : ℕ} : IsPiTwoFormula (⊥ : L.BoundedFormula α n) :=
  BoundedFormula.isQF_bot.isPi 2

/-- `⊤` is syntactically $\Pi_2$. -/
theorem isPiTwoFormula_top {n : ℕ} : IsPiTwoFormula (⊤ : L.BoundedFormula α n) :=
  BoundedFormula.IsQF.top.isPi 2

/-- Universal quantification preserves `IsPiTwoFormula`. -/
theorem IsPiTwoFormula.all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsPiTwoFormula φ) :
    IsPiTwoFormula φ.all := BoundedFormula.IsPi.all hφ

/-- Every existential bounded formula is syntactically $\Pi_2$. -/
theorem IsPiTwoFormula.of_isExistential {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistential) : IsPiTwoFormula φ := (isSigma_one_iff_isExistential.mpr hφ).isPi_succ

private lemma pull_all_inf {n : ℕ} (θ : L.BoundedFormula α n) (ψ η : L.BoundedFormula α (n + 1))
    (h : (θ.liftAt 1 n ⊓ ψ) ⇔[∅] η) : (θ ⊓ ψ.all) ⇔[∅] η.all := fun M v xs ↦ by
  simp only [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_all]
  simp_rw [← h.realize_bd_iff (M := M) (v := v), BoundedFormula.realize_inf,
    BoundedFormula.realize_liftAt_one_self, Fin.snoc_comp_castSucc]
  obtain ⟨a₀⟩ : Nonempty M := inferInstance
  exact ⟨fun ⟨h1, h2⟩ a ↦ ⟨h1, h2 a⟩, fun h' ↦ ⟨(h' a₀).1, fun a ↦ (h' a).2⟩⟩

private lemma pull_all_sup {n : ℕ} (θ : L.BoundedFormula α n) (ψ η : L.BoundedFormula α (n + 1))
    (h : (θ.liftAt 1 n ⊔ ψ) ⇔[∅] η) : (θ ⊔ ψ.all) ⇔[∅] η.all := fun M v xs ↦ by
  simp only [BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_all]
  simp_rw [← h.realize_bd_iff (M := M) (v := v), BoundedFormula.realize_sup,
    BoundedFormula.realize_liftAt_one_self, Fin.snoc_comp_castSucc]
  by_cases hθ : θ.Realize v xs <;> simp [hθ]

private lemma exists_isPi_two_inf_ex {n : ℕ} {θ₂ : L.BoundedFormula α n} (h₂ : θ₂.IsPi 2) :
    ∀ {θ₁ : L.BoundedFormula α n}, θ₁.IsExistential →
      ∃ η : L.BoundedFormula α n, η.IsPi 2 ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  induction h₂ with
  | base hb => intro _ h₁; have ⟨η, hE, hEq⟩ := h₁.exists_inf (isSigma_one_iff_isExistential.mp hb)
               exact ⟨η, IsPiTwoFormula.of_isExistential hE, hEq⟩
  | all _ ih => intro _ h₁; obtain ⟨η, hP, hEq⟩ := ih h₁.liftAt
                exact ⟨η.all, BoundedFormula.IsPi.all hP, pull_all_inf _ _ _ hEq⟩

/-- Binary conjunction of syntactic $\Pi_2$ formulas is equivalent over `∅` to a $\Pi_2$ formula. -/
theorem IsPiTwoFormula.exists_inf {n : ℕ} {φ₁ φ₂ : L.BoundedFormula α n}
    (h₁ : φ₁.IsPi 2) (h₂ : φ₂.IsPi 2) :
    ∃ η : L.BoundedFormula α n, η.IsPi 2 ∧ ((φ₁ ⊓ φ₂) ⇔[∅] η) := by
  revert φ₂ h₂; induction h₁ with
  | base hb => exact fun h₂ ↦ exists_isPi_two_inf_ex h₂ (isSigma_one_iff_isExistential.mp hb)
  | all _ ih =>
    intro _ h₂; obtain ⟨η, hηP, hηEq⟩ := ih (BoundedFormula.IsPi.liftAt h₂)
    have hc : ∀ {k} (a b : L.BoundedFormula α k), (a ⊓ b) ⇔[∅] (b ⊓ a) := fun _ _ _ _ _ ↦ by
      simp only [BoundedFormula.realize_iff, BoundedFormula.realize_inf, and_comm]
    exact ⟨η.all, BoundedFormula.IsPi.all hηP,
      (hc _ _).trans (pull_all_inf _ _ _ ((hc _ _).trans hηEq))⟩

private lemma exists_isPi_two_sup_ex {n : ℕ} {θ₂ : L.BoundedFormula α n} (h₂ : θ₂.IsPi 2) :
    ∀ {θ₁ : L.BoundedFormula α n}, θ₁.IsExistential →
      ∃ η : L.BoundedFormula α n, η.IsPi 2 ∧ ((θ₁ ⊔ θ₂) ⇔[∅] η) := by
  induction h₂ with
  | base hb => intro _ h₁; have ⟨η, hE, hEq⟩ := h₁.exists_sup (isSigma_one_iff_isExistential.mp hb)
               exact ⟨η, IsPiTwoFormula.of_isExistential hE, hEq⟩
  | all _ ih => intro _ h₁; obtain ⟨η, hP, hEq⟩ := ih h₁.liftAt
                exact ⟨η.all, BoundedFormula.IsPi.all hP, pull_all_sup _ _ _ hEq⟩

/-- Binary disjunction of syntactic $\Pi_2$ formulas is equivalent over `∅` to a $\Pi_2$ formula. -/
theorem IsPiTwoFormula.exists_sup {n : ℕ} {φ₁ φ₂ : L.BoundedFormula α n}
    (h₁ : φ₁.IsPi 2) (h₂ : φ₂.IsPi 2) :
    ∃ η : L.BoundedFormula α n, η.IsPi 2 ∧ ((φ₁ ⊔ φ₂) ⇔[∅] η) := by
  revert φ₂ h₂; induction h₁ with
  | base hb => exact fun h₂ ↦ exists_isPi_two_sup_ex h₂ (isSigma_one_iff_isExistential.mp hb)
  | all _ ih =>
    intro _ h₂; obtain ⟨η, hηP, hηEq⟩ := ih (BoundedFormula.IsPi.liftAt h₂)
    have hc : ∀ {k} (a b : L.BoundedFormula α k), (a ⊔ b) ⇔[∅] (b ⊔ a) := fun _ _ _ _ _ ↦ by
      simp only [BoundedFormula.realize_iff, BoundedFormula.realize_sup, or_comm]
    exact ⟨η.all, BoundedFormula.IsPi.all hηP,
      (hc _ _).trans (pull_all_sup _ _ _ ((hc _ _).trans hηEq))⟩

/-- Every universal-existential formula (`IsUniversalExistential`) is equivalent over `∅` to a
syntactic $\Pi_2$ formula (`BoundedFormula.IsPi 2`). -/
theorem IsUniversalExistential.exists_isPi_two {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : IsUniversalExistential φ) : ∃ ψ : L.BoundedFormula α n, ψ.IsPi 2 ∧ (φ ⇔[∅] ψ) := by
  induction hφ with
  | of_isExistential hE => exact ⟨_, IsPiTwoFormula.of_isExistential hE, Theory.Iff.refl _⟩
  | all _ ih => obtain ⟨ψ, hψ, h⟩ := ih; exact ⟨ψ.all, BoundedFormula.IsPi.all hψ, Theory.Iff.all h⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨_, hψ₁, h₁⟩ := ih₁; obtain ⟨_, hψ₂, h₂⟩ := ih₂
    obtain ⟨η, hη, heq⟩ := IsPiTwoFormula.exists_inf hψ₁ hψ₂
    exact ⟨η, hη, (Theory.Iff.inf h₁ h₂).trans heq⟩
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨_, hψ₁, h₁⟩ := ih₁; obtain ⟨_, hψ₂, h₂⟩ := ih₂
    obtain ⟨η, hη, heq⟩ := IsPiTwoFormula.exists_sup hψ₁ hψ₂
    exact ⟨η, hη, (Theory.Iff.sup h₁ h₂).trans heq⟩

/-- Semantic equivalence between `BoundedFormula.IsPi 2` and `IsUniversalExistential` over `∅`. -/
theorem exists_isPi_two_iff_exists_isUniversalExistential {n : ℕ} (φ : L.BoundedFormula α n) :
    (∃ ψ : L.BoundedFormula α n, ψ.IsPi 2 ∧ (φ ⇔[∅] ψ)) ↔
      (∃ ψ : L.BoundedFormula α n, IsUniversalExistential ψ ∧ (φ ⇔[∅] ψ)) :=
  ⟨fun ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, isUniversalExistential_of_isPi_two hψ, heq⟩,
   fun ⟨_, hψ, heq⟩ ↦ let ⟨χ, hχ, heq'⟩ := hψ.exists_isPi_two; ⟨χ, hχ, heq.trans heq'⟩⟩

/-- Every finite set of $\Pi_2$ sentences is equivalent on nonempty models to a single $\Pi_2$
sentence. -/
theorem exists_isPi_two_iff_finset {s : Finset L.Sentence} (hs : ∀ ψ ∈ s, ψ.IsPi 2) :
    ∃ ψ : L.Sentence, ψ.IsPi 2 ∧
      (∀ (M : Type*) [L.Structure M] [Nonempty M], M ⊨ ψ ↔ M ⊨ (s : L.Theory)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, isPiTwoFormula_top, fun M _ _ ↦ by simp⟩
  | @insert φ s' _ ih =>
    obtain ⟨η, hηP, hηM⟩ := ih fun χ hχ ↦ hs χ (Finset.mem_insert_of_mem hχ)
    obtain ⟨ψ, hψP, hψEq⟩ := IsPiTwoFormula.exists_inf (hs φ (Finset.mem_insert_self φ s')) hηP
    exact ⟨ψ, hψP, fun M _ _ ↦ by rw [← hψEq.models_sentence_iff (M := M), Sentence.realize_inf,
      hηM M, Finset.coe_insert, Theory.model_insert_iff]⟩

end PiTwoAndUniversalExistential

section ChainUnionPreservation
universe u v u' w w₀ w₁ w₂ w₃
variable {L : Language.{u, v}}

/-- A theory `T` is closed under unions of chains (`IsUnionChainClosed`) if every nonempty
linearly ordered directed system of `L`-embeddings of models of `T` in `Type (max u v w)` has its
direct limit modeling `T`. -/
def IsUnionChainClosed (T : L.Theory) : Prop :=
  ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι] (G : ι → Type (max u v w))
    [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G (fun i j h ↦ ⇑(f i j h))], (∀ i, G i ⊨ T) → Language.DirectLimit G f ⊨ T

/-- Definitional unfolding of `IsUnionChainClosed`. -/
theorem isUnionChainClosed_def (T : L.Theory) :
    IsUnionChainClosed.{u, v, w} T = ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι]
      (G : ι → Type (max u v w)) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
      (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G (fun i j h ↦ ⇑(f i j h))],
      (∀ i, G i ⊨ T) → Language.DirectLimit G f ⊨ T := by rfl

/-- Characterization of `IsUnionChainClosed`. -/
theorem isUnionChainClosed_iff (T : L.Theory) :
    IsUnionChainClosed.{u, v, w} T ↔ ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι]
      (G : ι → Type (max u v w)) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
      (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G (fun i j h ↦ ⇑(f i j h))],
      (∀ i, G i ⊨ T) → Language.DirectLimit G f ⊨ T := Iff.rfl

/-- An elementary sandwich `M ⊆ N ⊆ P` consists of `L`-embeddings `f : M ↪[L] N` and
`g : N ↪[L] P` whose composite `g.comp f` is an elementary embedding `M ↪ₑ[L] P`. -/
def IsElementarySandwich (L : Language.{u, v}) {M : Type w₁} {N : Type w₂} {P : Type w₃}
    [L.Structure M] [L.Structure N] [L.Structure P] (f : M ↪[L] N) (g : N ↪[L] P) : Prop :=
  ∃ e : M ↪ₑ[L] P, e.toEmbedding = g.comp f

/-- Definitional unfolding of `IsElementarySandwich`. -/
theorem isElementarySandwich_def (L : Language.{u, v}) {M : Type w₁} {N : Type w₂} {P : Type w₃}
    [L.Structure M] [L.Structure N] [L.Structure P] (f : M ↪[L] N) (g : N ↪[L] P) :
    IsElementarySandwich L f g = (∃ e : M ↪ₑ[L] P, e.toEmbedding = g.comp f) := by rfl

/-- Equivalent characterization of `IsElementarySandwich`. -/
@[grind =] theorem isElementarySandwich_iff (L : Language.{u, v})
    {M : Type w₁} {N : Type w₂} {P : Type w₃} [L.Structure M] [L.Structure N] [L.Structure P]
    (f : M ↪[L] N) (g : N ↪[L] P) :
    IsElementarySandwich L f g ↔ ∃ e : M ↪ₑ[L] P, e.toEmbedding = g.comp f := Iff.rfl

/-- Any chain `E ≤ N ≤ P` with `E : L.ElementarySubstructure P` forms an elementary sandwich. -/
theorem isElementarySandwich_of_substructure {P : Type w} [L.Structure P]
    (E : L.ElementarySubstructure P) (N : L.Substructure P) (hEN : E.toSubstructure ≤ N) :
    IsElementarySandwich L (Substructure.inclusion hEN) N.subtype :=
  ⟨E.subtype, Embedding.ext fun _ ↦ rfl⟩

private lemma snoc_comp_fin {A B : Type*} {n : ℕ} (g : A → B) (xs : Fin n → A) (a : A) :
    g ∘ Fin.snoc xs a = Fin.snoc (g ∘ xs) (g a) := by
  ext i; cases i using Fin.lastCases <;> simp

private lemma directLimit_of_comp {ι : Type w₀} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)] {f : ∀ i j, i ≤ j → G i ↪[L] G j}
    [DirectedSystem G (fun i j h ↦ ⇑(f i j h))] {i j : ι} (hij : i ≤ j) {γ : Type*}
    (v : γ → G i) : Language.DirectLimit.of L ι G f j ∘ (f i j hij ∘ v) =
      Language.DirectLimit.of L ι G f i ∘ v := funext fun _ ↦ Language.DirectLimit.of_f

/-- Every universal-existential formula satisfied cofinally in a directed system holds in the
`Language.DirectLimit`. -/
theorem IsUniversalExistential.realize_directLimit {α : Type u'}
    {ι : Type w₀} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type w}
    [∀ i, L.Structure (G i)] {f : ∀ i j, i ≤ j → G i ↪[L] G j}
    [DirectedSystem G (fun i j h ↦ ⇑(f i j h))] :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, IsUniversalExistential φ →
      ∀ {i₀ : ι} {v₀ : α → G i₀} {xs₀ : Fin n → G i₀},
      (∀ j : ι, i₀ ≤ j → ∃ k : ι, j ≤ k ∧ ∃ hik : i₀ ≤ k,
        φ.Realize (f i₀ k hik ∘ v₀) (f i₀ k hik ∘ xs₀)) →
      φ.Realize (Language.DirectLimit.of L ι G f i₀ ∘ v₀)
        (Language.DirectLimit.of L ι G f i₀ ∘ xs₀)
  | _, _, .of_isExistential hE, i₀, v₀, xs₀, hcof => by
    obtain ⟨k, _, hik, hk⟩ := hcof i₀ le_rfl
    rw [← directLimit_of_comp hik v₀, ← directLimit_of_comp hik xs₀]
    exact hE.realize_embedding _ hk
  | _, _, .inf hφ₁ hφ₂, i₀, v₀, xs₀, hcof => BoundedFormula.realize_inf.mpr
    ⟨hφ₁.realize_directLimit fun j hj ↦
        let ⟨k, hjk, hik, hk⟩ := hcof j hj; ⟨k, hjk, hik, (BoundedFormula.realize_inf.mp hk).1⟩,
     hφ₂.realize_directLimit fun j hj ↦
        let ⟨k, hjk, hik, hk⟩ := hcof j hj; ⟨k, hjk, hik, (BoundedFormula.realize_inf.mp hk).2⟩⟩
  | _, _, .sup (φ := φ₁) hφ₁ hφ₂, i₀, v₀, xs₀, hcof => by
    rw [BoundedFormula.realize_sup]
    by_cases h1 : ∀ j : ι, i₀ ≤ j → ∃ k : ι, j ≤ k ∧ ∃ hik : i₀ ≤ k,
        φ₁.Realize (f i₀ k hik ∘ v₀) (f i₀ k hik ∘ xs₀)
    · exact Or.inl (hφ₁.realize_directLimit h1)
    · push Not at h1; obtain ⟨j₁, _, hj₁⟩ := h1; right; refine hφ₂.realize_directLimit fun j hj ↦ ?_
      obtain ⟨m, hjm, hj₁m⟩ := directed_of (· ≤ ·) j j₁
      obtain ⟨k, hmk, hik, hk⟩ := hcof m (hj.trans hjm); rw [BoundedFormula.realize_sup] at hk
      exact hk.elim (fun h ↦ (hj₁ k (hj₁m.trans hmk) hik h).elim) (⟨k, hjm.trans hmk, hik, ·⟩)
  | _, _, .all hφ, i₀, v₀, xs₀, hcof => BoundedFormula.realize_all.mpr fun z ↦ by
    obtain ⟨i₁, y₁, rfl⟩ := Language.DirectLimit.exists_of z
    obtain ⟨m, him₀, him₁⟩ := directed_of (· ≤ ·) i₀ i₁
    rw [← directLimit_of_comp him₀ v₀, ← directLimit_of_comp him₀ xs₀,
      ← Language.DirectLimit.of_f (L := L) (f := f) (hij := him₁), ← snoc_comp_fin]
    refine hφ.realize_directLimit fun j hmj ↦ ?_
    obtain ⟨k, hjk, hik, hk⟩ := hcof j (him₀.trans hmj); have hmk := hmj.trans hjk
    have hm : ∀ {a} (hab : a ≤ m) (x : G a), f m k hmk (f a m hab x) = f a k (hab.trans hmk) x :=
      fun hab x ↦ DirectedSystem.map_map (f := fun i j h ↦ ⇑(f i j h)) hab hmk x
    refine ⟨k, hjk, hmk, ?_⟩
    rw [show f m k hmk ∘ (f i₀ m him₀ ∘ v₀) = f i₀ k hik ∘ v₀ from funext fun _ ↦ hm him₀ _,
      snoc_comp_fin, show f m k hmk ∘ (f i₀ m him₀ ∘ xs₀) = f i₀ k hik ∘ xs₀ from
        funext fun _ ↦ hm him₀ _, hm him₁]; exact (BoundedFormula.realize_all.mp hk) _

namespace IsPiTwo

/-- Every syntactic $\Pi_2$ sentence satisfied by every structure in a directed system holds in
the `Language.DirectLimit`. -/
theorem realize_directLimit {ι : Type w₀} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)]
    {f : ∀ i j, i ≤ j → G i ↪[L] G j} [DirectedSystem G (fun i j h ↦ ⇑(f i j h))]
    {φ : L.Sentence} (hφ : φ.IsPi 2) (hG : ∀ i, G i ⊨ φ) : Language.DirectLimit G f ⊨ φ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hreal := (isUniversalExistential_of_isPi_two hφ).realize_directLimit
    (G := G) (f := f) (i₀ := i₀) (v₀ := default) (xs₀ := default) fun j hj ↦ ⟨j, le_rfl, hj, by
      have h := hG j; rwa [Sentence.Realize, Formula.Realize, ← Subsingleton.elim (f i₀ j _ ∘
        default) default, ← Subsingleton.elim (f i₀ j _ ∘ default) default] at h⟩
  rwa [Subsingleton.elim (_ ∘ default) default, Subsingleton.elim (_ ∘ default) default] at hreal

/-- Every $\Pi_2$ sentence satisfied by every substructure in a directed family holds in
`iSup S`. -/
theorem realize_chainUnion {ι : Type w₀} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {M : Type w} [L.Structure M] (S : ι →o L.Substructure M)
    {φ : L.Sentence} (hφ : φ.IsPi 2) (hS : ∀ i, S i ⊨ φ) : (iSup S : L.Substructure M) ⊨ φ :=
  (StrongHomClass.realize_sentence (Language.DirectLimit.Equiv_iSup S) φ).mp
    (realize_directLimit hφ hS)

end IsPiTwo

/-- Every syntactic $\Pi_2$ sentence is preserved downward in any elementary sandwich
`M ⊆ N ⊆ P`. -/
theorem IsPiTwoFormula.models_of_elementarySandwich
    {M : Type w₁} {N : Type w₂} {P : Type w₃} [L.Structure M] [L.Structure N] [L.Structure P]
    {f : M ↪[L] N} {g : N ↪[L] P} (hsand : IsElementarySandwich L f g)
    {φ : L.Sentence} (hφ : φ.IsPi 2) (hN : N ⊨ φ) : M ⊨ φ := by
  obtain ⟨e, he⟩ := hsand
  have hcomp : ∀ (k : ℕ) (ψ : L.BoundedFormula Empty k), ψ.IsPi 2 →
      ∀ xs : Fin k → M, ψ.Realize default (f ∘ xs) → ψ.Realize default xs := fun k ψ hψ ↦ by
    induction hψ with
    | base hχ =>
      intro xs hNχ; have hPχ := (isSigma_one_iff_isExistential.mp hχ).realize_embedding g
        (v := default) (xs := f ∘ xs) hNχ
      rw [Subsingleton.elim (g ∘ default) default, (funext fun i ↦
        (congrFun (congrArg DFunLike.coe he) (xs i)).symm : g ∘ (f ∘ xs) = e ∘ xs)] at hPχ
      rwa [← Subsingleton.elim (e ∘ default) default, e.map_boundedFormula] at hPχ
    | all _ ih =>
      intro xs hNall; rw [BoundedFormula.realize_all] at hNall ⊢
      exact fun a ↦ ih (Fin.snoc xs a) ((snoc_comp_fin f xs a).symm ▸ hNall (f a))
  exact hcomp 0 φ hφ default (by rwa [Subsingleton.elim (f ∘ (default : Fin 0 → M)) default])

end ChainUnionPreservation

section KeislerSandwichAndChangLosSuszko
universe u v w w₀ w₁ w₂ w₃
variable {L : Language.{u, v}}

private def universalDiagram (L : Language.{u, v}) (M : Type w) [L.Structure M] : L[[M]].Theory :=
  {ξ : L[[M]].Sentence | ξ.IsUniversal ∧ M ⊨ ξ}

private lemma isUniversal_mapTermRel {L₁ L₂ : Language} {α β : Type*}
    (ft : ∀ n, L₁.Term (α ⊕ Fin n) → L₂.Term (β ⊕ Fin n))
    (fr : ∀ n, L₁.Relations n → L₂.Relations n) : ∀ {n : ℕ} {φ : L₁.BoundedFormula α n},
      φ.IsUniversal → (φ.mapTermRel ft fr fun _ ↦ id).IsUniversal
  | _, _, .of_isQF hq => (@BoundedFormula.IsQF.mapTermRel _ _ _ _ _ ft fr _ hq).isUniversal
  | _, _, .all h => (isUniversal_mapTermRel ft fr h).all

private lemma isQF_restrictFreeVar {α β : Type*} [DecidableEq α] : ∀ {n : ℕ}
    {φ : L.BoundedFormula α n}, φ.IsQF → (f : ↥φ.freeVarFinset → β) → (φ.restrictFreeVar f).IsQF
  | _, _, .falsum, _ => BoundedFormula.isQF_bot
  | _, _, .of_isAtomic (.equal _ _), _ => (BoundedFormula.IsAtomic.equal _ _).isQF
  | _, _, .of_isAtomic (.rel _ _), _ => (BoundedFormula.IsAtomic.rel _ _).isQF
  | _, _, .imp h₁ h₂, _ => (isQF_restrictFreeVar h₁ _).imp (isQF_restrictFreeVar h₂ _)

private lemma isUniversal_restrictFreeVar {α β : Type*} [DecidableEq α] : ∀ {n : ℕ}
    {φ : L.BoundedFormula α n},
      φ.IsUniversal → (f : ↥φ.freeVarFinset → β) → (φ.restrictFreeVar f).IsUniversal
  | _, _, .of_isQF hq, _ => (isQF_restrictFreeVar hq _).isUniversal
  | _, _, .all h, _ => (isUniversal_restrictFreeVar h _).all

private lemma isPiTwo_alls {α : Type*} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), φ.IsPi 2 → φ.alls.IsPi 2
  | 0, _, h => h | _ + 1, φ, h => isPiTwo_alls φ.all (BoundedFormula.IsPi.all h)

private lemma exists_sandwich_of_piTwoConseq {T : L.Theory} {M : Type (max u v w)}
    [L.Structure M] [Nonempty M] (hpi2 : ∀ ψ : L.Sentence, ψ.IsPi 2 → T ⊨ᵇ ψ → M ⊨ ψ) :
    ∃ (N P : Type (max u v w)) (_ : L.Structure N) (_ : L.Structure P) (_ : Nonempty N)
      (_ : Nonempty P) (f : M ↪[L] N) (g : N ↪[L] P), N ⊨ T ∧ IsElementarySandwich L f g := by
  have hsat₁ : ((L.lhomWithConstants M).onTheory T ∪ universalDiagram L M).IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF; classical
    let D : Finset L[[M]].Sentence := F.filter (· ∈ universalDiagram L M)
    obtain ⟨δ, hδU, hδM⟩ := Theory.exists_isUniversal_iff_finset (s := D) fun _ h ↦
      (Finset.mem_filter.mp h).2.1
    let ψ : L.Formula M := Formula.equivSentence.symm δ
    let θ : L.Sentence :=
      (Formula.relabel Sum.inr (BoundedFormula.pushNeg (ψ.restrictFreeVar id))).iAlls _
    have hθP : θ.IsPi 2 := isPiTwo_alls _ (BoundedFormula.IsPi.relabel
      (IsPiTwoFormula.of_isExistential ((isUniversal_restrictFreeVar (isUniversal_mapTermRel _ _
        (isUniversal_mapTermRel _ _ hδU)) id).isExistential_pushNeg.relabel _)) _)
    have hMnotθ : ¬ M ⊨ θ := fun hall ↦ by
      have hsub := (Formula.realize_iAlls.mp hall) Subtype.val
      rw [Formula.realize_relabel, Formula.Realize, BoundedFormula.realize_pushNeg,
        BoundedFormula.realize_not] at hsub
      exact hsub ((BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id) (v := Subtype.val)
        (xs := default) id fun _ ↦ rfl).mpr ((Formula.realize_equivSentence_symm_con M δ).mpr
          ((hδM M).mpr ⟨fun _ hξ ↦ (Finset.mem_filter.mp hξ).2.2⟩)))
    obtain ⟨N₀⟩ := Classical.not_not.mp
      ((Theory.models_iff_not_satisfiable θ).not.mp fun hTθ ↦ hMnotθ (hpi2 θ hθP hTθ))
    let N₁ := Theory.ModelType.ulift.{u, v, max u v, w} N₀
    obtain ⟨v₀, hv₀⟩ := not_forall.mp <| Formula.realize_iAlls.not.mp <| (Sentence.realize_not
      N₁).mp (Theory.realize_sentence_of_mem (T ∪ {θ.not}) (Set.mem_union_right _ rfl))
    rw [Formula.realize_relabel, Formula.Realize, BoundedFormula.realize_pushNeg,
      BoundedFormula.realize_not, not_not] at hv₀
    let v : M → N₁ := fun m ↦
      if hm : m ∈ ψ.freeVarFinset then v₀ ⟨m, hm⟩ else Classical.choice N₁.nonempty'
    have hN₁ψ : ψ.Realize v := (BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
      (v := v₀) (xs := default) v fun a ↦ by simp [v]).mp
      (by simpa only [Formula.Realize, Function.comp_def, Sum.elim_inr] using hv₀)
    let _ : (constantsOn M).Structure N₁ := constantsOn.structure v
    have _ := (LHom.onTheory_model (L.lhomWithConstants M) T).mpr
      (N₁.is_model.mono Set.subset_union_left)
    have _ : (N₁ : Type _) ⊨ (D : L[[M]].Theory) := (hδM N₁).mp
      ((Formula.realize_equivSentence_symm (M := (N₁ : Type _)) δ v).mp hN₁ψ)
    have _ : (N₁ : Type _) ⊨ (F : L[[M]].Theory) := ⟨fun _ hξF ↦ (hF hξF).elim
      (Theory.realize_sentence_of_mem _) fun hξD ↦ Theory.realize_sentence_of_mem
        (D : L[[M]].Theory) (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hξF, hξD⟩))⟩
    exact Theory.Model.isSatisfiable (N₁ : Type _)
  obtain ⟨N₀⟩ := hsat₁; let _ : L.Structure N₀ := (L.lhomWithConstants M).reduct N₀
  have _ := (L.lhomWithConstants M).isExpansionOn_reduct N₀
  have hNT := (LHom.onTheory_model (L.lhomWithConstants M) T).mp
    (N₀.is_model.mono Set.subset_union_left)
  have hNUD : (N₀ : Type _) ⊨ universalDiagram L M := N₀.is_model.mono Set.subset_union_right
  have _ : (N₀ : Type _) ⊨ L.diagram M := ⟨fun _ hξ ↦ @Theory.realize_sentence_of_mem L[[M]]
    N₀ _ (universalDiagram L M) hNUD _ ⟨(mem_diagram.mp hξ).1.isUniversal, (mem_diagram.mp hξ).2⟩⟩
  let f : M ↪[L] (N₀ : Type (max u v w)) := Embedding.ofModelsDiagram L M N₀
  have hex : ∀ (χ : L.Formula M), χ.IsExistential → χ.Realize f → χ.Realize (id : M → M) := by
    intro χ hχE hNχ; by_contra hMnotχ; let uχ : L.Formula M := BoundedFormula.pushNeg χ
    have hNξ : (N₀ : Type (max u v w)) ⊨ Formula.equivSentence uχ :=
      @Theory.realize_sentence_of_mem L[[M]] N₀ _ (universalDiagram L M) hNUD _
        ⟨isUniversal_mapTermRel _ _ (isUniversal_mapTermRel _ _ hχE.isUniversal_pushNeg),
         (Formula.realize_equivSentence M uχ).mpr (by
           have hconM : (fun a : M ↦ (↑(L.con a) : M)) = id := rfl
           simpa [uχ, hconM, BoundedFormula.realize_pushNeg, Formula.Realize] using hMnotχ)⟩
    have hNu : uχ.Realize f := (funext fun m ↦ (Embedding.ofModelsDiagram_apply L M N₀ m).symm :
      (fun m : M ↦ (↑(L.con m) : (N₀ : Type (max u v w)))) = f) ▸
      (Formula.realize_equivSentence (N₀ : Type (max u v w)) uχ).mp hNξ
    exact (by simpa [uχ, BoundedFormula.realize_pushNeg, Formula.Realize] using hNu : ¬ χ.Realize f)
      hNχ
  obtain ⟨P, _, _, e, g, hcomm⟩ := exists_embedding_into_elementary_extension_of_existential_imp f
    id hex
  exact ⟨N₀, P, inferInstance, inferInstance, inferInstance, inferInstance, f, g, hNT, e,
    Embedding.ext fun m ↦ (hcomm m).symm⟩

/-- **Keisler's Elementary Sandwich Theorem**. -/
theorem keislerSandwich_pi2_iff_preservedDownward (T : L.Theory) (φ : L.Sentence) :
    (∃ ψ : L.Sentence, ψ.IsPi 2 ∧ (φ ⇔[T] ψ)) ↔
      ∀ (M N P : Type (max u v)) [L.Structure M] [L.Structure N] [L.Structure P]
        [Nonempty M] [Nonempty N] [Nonempty P] [M ⊨ T] [N ⊨ T] [P ⊨ T]
        (f : M ↪[L] N) (g : N ↪[L] P), IsElementarySandwich L f g → N ⊨ φ → M ⊨ φ := by
  constructor
  · rintro ⟨ψ, hψP, hiff⟩ M N _ _ _ _ _ _ _ _ _ _ f g hsand hNφ
    exact (hiff.models_sentence_iff (M := M)).mpr (IsPiTwoFormula.models_of_elementarySandwich
      hsand hψP ((hiff.models_sentence_iff (M := N)).mp hNφ))
  · intro hpres; let piTh : L.Theory := {ψ : L.Sentence | ψ.IsPi 2 ∧ (T ∪ {φ}) ⊨ᵇ ψ}
    have hTpi : (T ∪ piTh) ⊨ᵇ φ := by
      rw [Theory.models_iff_not_satisfiable]; rintro ⟨M₀⟩
      have hM₀T := (M₀.is_model.mono Set.subset_union_left).mono Set.subset_union_left
      have _ := (M₀.is_model.mono Set.subset_union_left).mono Set.subset_union_right
      obtain ⟨N, P, _, _, _, _, f, g, hNTφ, e, he⟩ :=
        exists_sandwich_of_piTwoConseq (T := T ∪ {φ}) (M := (M₀ : Type (max u v)))
          fun _ hψP hcon ↦ Theory.realize_sentence_of_mem piTh ⟨hψP, hcon⟩
      have _ := hNTφ.mono Set.subset_union_left; have _ := (e.theory_model_iff T).mp hM₀T
      exact ((Sentence.realize_not M₀).mp (Theory.realize_sentence_of_mem ((T ∪ piTh) ∪ {φ.not})
        (Set.mem_union_right _ rfl))) (hpres M₀ N P f g ⟨e, he⟩
          (Theory.model_singleton_iff.mp (hNTφ.mono Set.subset_union_right)))
    obtain ⟨F, hFsub, hFφ⟩ := Theory.models_iff_finset_models.mp hTpi; classical
    let piFin : Finset L.Sentence := F.filter (· ∈ piTh)
    have hTpi₀φ : (T ∪ (piFin : L.Theory)) ⊨ᵇ φ := Theory.models_of_models_theory (fun _ hχ ↦
      Theory.models_sentence_of_mem ((hFsub hχ).imp id fun h ↦
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hχ, h⟩))) hFφ
    obtain ⟨ψ, hψP, hψM⟩ := exists_isPi_two_iff_finset (s := piFin) fun _ hη ↦
      (Finset.mem_filter.mp hη).2.1
    refine ⟨ψ, hψP, Theory.Iff.symm (Theory.models_sentence_iff.mpr fun M ↦ ?_)⟩
    rw [Sentence.realize_iff]; refine ⟨fun hMψ ↦ ?_, fun hMφ ↦ ?_⟩
    · have _ := M.is_model.union ((hψM M).mp hMψ); exact hTpi₀φ.realize_sentence M
    · have _ := M.is_model.union (Theory.model_singleton_iff.mpr hMφ)
      exact (hψM M).mpr ⟨fun _ hη ↦ (Finset.mem_filter.mp hη).2.2.realize_sentence M⟩

private structure SandwichNode (L : Language.{u, v}) (T : L.Theory) where
  (M N P : Type (max u v w)) [strM : L.Structure M] [strN : L.Structure N] [strP : L.Structure P]
  [neM : Nonempty M] [neN : Nonempty N] [neP : Nonempty P]
  (f : M ↪[L] N) (g : N ↪[L] P) (e : M ↪ₑ[L] P)
  (comp_eq : e.toEmbedding = g.comp f) (modN : N ⊨ T)
  (pi2M : ∀ ψ : L.Sentence, ψ.IsPi 2 → T ⊨ᵇ ψ → M ⊨ ψ)
attribute [local instance] SandwichNode.strM SandwichNode.strN SandwichNode.strP
  SandwichNode.neM SandwichNode.neN SandwichNode.neP

private structure SandwichLink (L : Language.{u, v}) (T : L.Theory)
    (S₀ S₁ : SandwichNode.{u, v, w} L T) where
  (elemM : S₀.M ↪ₑ[L] S₁.M) (embN : S₀.N ↪[L] S₁.N) (gStep : S₀.N ↪[L] S₁.M)
  (step_fg : ∀ x, gStep (S₀.f x) = elemM x) (step_gf : ∀ y, S₁.f (gStep y) = embN y)

private noncomputable def nextSandwichNode (T : L.Theory) (S : SandwichNode.{u, v, w} L T) :
    Σ S' : SandwichNode.{u, v, w} L T, SandwichLink.{u, v, w} L T S S' := Classical.choice <| by
  have hpi2M' : ∀ ψ : L.Sentence, ψ.IsPi 2 → T ⊨ᵇ ψ → S.P ⊨ ψ := fun ψ hψ hT ↦
    (S.e.map_sentence ψ).mp (S.pi2M ψ hψ hT)
  obtain ⟨N', P', _, _, _, _, f', g', hN'T, e', he'⟩ :=
    exists_sandwich_of_piTwoConseq (T := T) (M := S.P) hpi2M'
  exact ⟨⟨⟨S.P, N', P', f', g', e', he', hN'T, hpi2M'⟩, ⟨S.e, f'.comp S.g, S.g,
    fun x ↦ congrFun (congrArg DFunLike.coe S.comp_eq.symm) x, fun _ ↦ rfl⟩⟩⟩

private noncomputable def sandwichSeq (T : L.Theory) (S₀ : SandwichNode.{u, v, w} L T) :
    ℕ → SandwichNode.{u, v, w} L T
  | 0 => S₀ | k + 1 => (nextSandwichNode T (sandwichSeq T S₀ k)).1

private noncomputable def sandwichSeqLink (T : L.Theory) (S₀ : SandwichNode.{u, v, w} L T)
    (k : ℕ) : SandwichLink.{u, v, w} L T (sandwichSeq T S₀ k) (sandwichSeq T S₀ (k + 1)) :=
  (nextSandwichNode T (sandwichSeq T S₀ k)).2

private lemma natLERec_self_apply {G : ℕ → Type*} [∀ k, L.Structure (G k)]
    (f : ∀ k, G k ↪[L] G (k + 1)) (i : ℕ) (x : G i) : DirectedSystem.natLERec f i i le_rfl x = x :=
  by simp only [DirectedSystem.coe_natLERec, Nat.leRecOn_self]

private lemma natLERec_succ_apply {G : ℕ → Type*} [∀ k, L.Structure (G k)]
    (f : ∀ k, G k ↪[L] G (k + 1)) {i j : ℕ} (hij : i ≤ j) (x : G i) :
    DirectedSystem.natLERec f i (j + 1) (Nat.le_succ_of_le hij) x =
      f j (DirectedSystem.natLERec f i j hij x) :=
  by simp only [DirectedSystem.coe_natLERec, Nat.leRecOn_succ hij]

private lemma natLERec_of_succ {G : ℕ → Type w} [∀ k, L.Structure (G k)]
    (f : ∀ k, G k ↪[L] G (k + 1)) (i : ℕ) (x : G i) :
    Language.DirectLimit.of L ℕ G (DirectedSystem.natLERec f) (i + 1) (f i x) =
      Language.DirectLimit.of L ℕ G (DirectedSystem.natLERec f) i x := by
  rw [show f i x = DirectedSystem.natLERec f i (i + 1) (Nat.le_succ i) x by
    rw [natLERec_succ_apply f le_rfl, natLERec_self_apply], Language.DirectLimit.of_f]

private lemma natLERec_comm {A B : ℕ → Type*} [∀ k, L.Structure (A k)] [∀ k, L.Structure (B k)]
    (fA : ∀ k, A k ↪[L] A (k + 1)) (fB : ∀ k, B k ↪[L] B (k + 1)) (φ : ∀ k, A k → B k)
    (hstep : ∀ k x, φ (k + 1) (fA k x) = fB k (φ k x)) {i j : ℕ} (hij : i ≤ j) (x : A i) :
    φ j (DirectedSystem.natLERec fA i j hij x) = DirectedSystem.natLERec fB i j hij (φ i x) := by
  induction hij with
  | refl => simp [natLERec_self_apply]
  | @step j hij ih => rw [natLERec_succ_apply fA hij, natLERec_succ_apply fB hij, hstep, ih]

private lemma natLERec_elementary (G : ℕ → Type w) [∀ k, L.Structure (G k)]
    (e : ∀ k, G k ↪ₑ[L] G (k + 1)) {i j : ℕ} (hij : i ≤ j) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (xs : Fin n → G i),
      φ.Realize default (DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) i j hij ∘ xs) ↔
        φ.Realize default xs := by
  induction hij with
  | refl => intro _ _ _; rw [show DirectedSystem.natLERec _ i i le_rfl ∘ _ = _ from
      funext fun _ ↦ natLERec_self_apply _ i _]
  | @step j hij ih =>
    intro _ φ xs; have heq := (e j).map_boundedFormula φ default
      (DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding) i j hij ∘ xs)
    rw [Subsingleton.elim (⇑(e j) ∘ default) default] at heq
    rw [show DirectedSystem.natLERec _ i (j + 1) (Nat.le_succ_of_le hij) ∘ xs = e j ∘
        (DirectedSystem.natLERec _ i j hij ∘ xs) from
      funext fun _ ↦ natLERec_succ_apply _ hij _, heq, ih]

private lemma directLimit_natElem (G : ℕ → Type w) [∀ k, L.Structure (G k)]
    (e : ∀ k, G k ↪ₑ[L] G (k + 1)) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (i₀ : ℕ) (xs : Fin n → G i₀),
      φ.Realize default (Language.DirectLimit.of L ℕ G
        (DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding)) i₀ ∘ xs) ↔ φ.Realize default xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, i₀, xs => by
    have h := (BoundedFormula.IsAtomic.equal t₁ t₂).isQF.realize_embedding (Language.DirectLimit.of
      L ℕ G (DirectedSystem.natLERec fun k ↦ (e k).toEmbedding) i₀) (v := default) (xs := xs)
    rwa [Subsingleton.elim (_ ∘ default) default] at h
  | _, .rel R ts, i₀, xs => by
    have h := (BoundedFormula.IsAtomic.rel R ts).isQF.realize_embedding (Language.DirectLimit.of
      L ℕ G (DirectedSystem.natLERec fun k ↦ (e k).toEmbedding) i₀) (v := default) (xs := xs)
    rwa [Subsingleton.elim (_ ∘ default) default] at h
  | _, .imp φ₁ φ₂, i₀, xs => by
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr (directLimit_natElem G e φ₁ i₀ xs) (directLimit_natElem G e φ₂ i₀ xs)
  | _, .all ψ, i₀, xs => by
    let fM := DirectedSystem.natLERec (fun k ↦ (e k).toEmbedding)
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]; refine ⟨fun h a ↦ ?_, fun h z ↦ ?_⟩
    · exact (directLimit_natElem G e ψ i₀ (Fin.snoc xs a)).mp
        ((snoc_comp_fin (Language.DirectLimit.of L ℕ G fM i₀) xs a) ▸ h _)
    · obtain ⟨i₁, y₁, rfl⟩ := Language.DirectLimit.exists_of z
      let m := max i₀ i₁; have him₀ := le_max_left i₀ i₁; have him₁ := le_max_right i₀ i₁
      rw [← directLimit_of_comp him₀ xs, ← Language.DirectLimit.of_f (L := L) (f := fM)
        (hij := him₁), ← snoc_comp_fin, directLimit_natElem G e ψ m _]
      exact (BoundedFormula.realize_all.mp ((natLERec_elementary G e him₀ ψ.all xs).mpr h)) _

/-- **Chang–Łoś–Suszko Preservation Theorem** (`List.TFAE`). -/
theorem changLosSuszko_pi2_iff_unionChainClosed (T : L.Theory) :
    List.TFAE
      [∃ T' : L.Theory, (∀ ψ ∈ T', ψ.IsPi 2) ∧
         ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T',
       IsUnionChainClosed.{u, v, w} T,
       ∀ (G : ℕ → Type (max u v w)) [∀ k, L.Structure (G k)] [∀ k, Nonempty (G k)]
         (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G (fun i j h ↦ ⇑(f i j h))],
         (∀ k, G k ⊨ T) → Language.DirectLimit G f ⊨ T,
       ∀ (M N P : Type (max u v w)) [L.Structure M] [L.Structure N] [L.Structure P]
         [Nonempty M] [Nonempty N] [Nonempty P] (f : M ↪[L] N) (g : N ↪[L] P),
         IsElementarySandwich L f g → N ⊨ T → M ⊨ T] := by
  tfae_have 1 → 2 := by
    rintro ⟨T', hT'P, hiff⟩ ι _ _ G _ _ f _ hGT
    obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨x₀⟩ := ‹∀ i, Nonempty (G i)› i₀
    have _ : Nonempty (Language.DirectLimit G f) := ⟨Language.DirectLimit.of L ι G f i₀ x₀⟩
    exact (hiff _).mpr ⟨fun ψ hψ ↦ IsPiTwo.realize_directLimit (hT'P ψ hψ)
      fun i ↦ @Theory.realize_sentence_of_mem L (G i) _ T' ((hiff (G i)).mp (hGT i)) ψ hψ⟩
  tfae_have 2 → 3 := by
    intro hUCC G _ _ f ds hGT; let ι := ULift.{max u v w} ℕ
    let G' : ι → Type (max u v w) := fun i ↦ G i.down
    let f' : ∀ i j : ι, i ≤ j → G' i ↪[L] G' j := fun i j h ↦ f i.down j.down h
    have _ : DirectedSystem G' (fun i j h ↦ ⇑(f' i j h)) :=
      ⟨fun {_} x ↦ ds.map_self x, fun {_ _ _} hij hjk x ↦ ds.map_map hij hjk x⟩
    have _ : Language.DirectLimit G' f' ⊨ T := hUCC ι G' f' fun i ↦ hGT i.down
    let toF := Language.DirectLimit.lift L ℕ G f (fun i ↦ Language.DirectLimit.of L ι G' f' ⟨i⟩)
      fun _ _ _ _ ↦ Language.DirectLimit.of_f (L := L) (ι := ι) (G := G') (f := f')
    let fromF := Language.DirectLimit.lift L ι G' f'
      (fun i ↦ Language.DirectLimit.of L ℕ G f i.down)
      fun _ _ _ _ ↦ Language.DirectLimit.of_f (L := L) (ι := ℕ) (G := G) (f := f)
    let iso : Language.DirectLimit G f ≃[L] Language.DirectLimit G' f' :=
      { toFun := toF, invFun := fromF, map_fun' := toF.map_fun', map_rel' := toF.map_rel'
        left_inv := fun z ↦ by obtain ⟨_, _, rfl⟩ := Language.DirectLimit.exists_of z
                               simp only [toF, fromF, Language.DirectLimit.lift_of]
        right_inv := fun z ↦ by obtain ⟨⟨_⟩, _, rfl⟩ := Language.DirectLimit.exists_of z
                                simp only [toF, fromF, Language.DirectLimit.lift_of] }
    exact StrongHomClass.theory_model iso.symm
  tfae_have 3 → 4 := by
    intro hNat M N P _ _ _ _ _ _ f g ⟨e, he⟩ hNT
    let S₀ : SandwichNode.{u, v, w} L T := ⟨M, N, P, f, g, e, he, hNT, fun ψ hψ hT ↦
      IsPiTwoFormula.models_of_elementarySandwich ⟨e, he⟩ hψ (hT.realize_sentence N)⟩
    let C := sandwichSeq T S₀; let eM := fun k ↦ (sandwichSeqLink T S₀ k).elemM
    let eMEmb : ∀ k, (C k).M ↪[L] (C (k + 1)).M := fun k ↦ (eM k).toEmbedding
    let fN := fun k ↦ (sandwichSeqLink T S₀ k).embN
    let fM := DirectedSystem.natLERec eMEmb; let hN := DirectedSystem.natLERec fN
    have _ := hNat (fun k ↦ (C k).N) hN fun k ↦ (C k).modN
    have hcomm_f : ∀ i j (hij : i ≤ j) x, (C j).f (fM i j hij x) = hN i j hij ((C i).f x) :=
      fun _ _ hij x ↦ natLERec_comm eMEmb fN (fun k ↦ (C k).f) (fun k a ↦ by
        change (C (k + 1)).f (eM k a) = fN k ((C k).f a)
        rw [← (sandwichSeqLink T S₀ k).step_fg, (sandwichSeqLink T S₀ k).step_gf]) hij x
    have hcomm_g : ∀ i j (hij : i ≤ j) y, fM (i + 1) (j + 1) (Nat.add_le_add_right hij 1)
        ((sandwichSeqLink T S₀ i).gStep y) = (sandwichSeqLink T S₀ j).gStep (hN i j hij y) := by
      intro i j hij; induction hij with
      | refl => intro y; simp [fM, hN, natLERec_self_apply]
      | @step j hij ih =>
        intro y; rw [natLERec_succ_apply eMEmb (Nat.add_le_add_right hij 1),
          natLERec_succ_apply fN hij, ih y]
        change eM (j + 1) ((sandwichSeqLink T S₀ j).gStep (hN i j hij y)) =
          (sandwichSeqLink T S₀ (j + 1)).gStep (fN j (hN i j hij y))
        rw [← (sandwichSeqLink T S₀ (j + 1)).step_fg _, (sandwichSeqLink T S₀ j).step_gf _]
    let Φ := Language.DirectLimit.lift L ℕ (fun k ↦ (C k).M) fM
      (fun i ↦ (Language.DirectLimit.of L ℕ (fun k ↦ (C k).N) hN i).comp (C i).f) fun _ _ _ _ ↦ by
        rw [Embedding.comp_apply, Embedding.comp_apply, hcomm_f, Language.DirectLimit.of_f]
    let Ψ := Language.DirectLimit.lift L ℕ (fun k ↦ (C k).N) hN
      (fun i ↦ (Language.DirectLimit.of L ℕ (fun k ↦ (C k).M) fM (i + 1)).comp
        (sandwichSeqLink T S₀ i).gStep) fun _ _ _ _ ↦ by
          rw [Embedding.comp_apply, Embedding.comp_apply, ← hcomm_g, Language.DirectLimit.of_f]
    let iso : Language.DirectLimit (fun k ↦ (C k).M) fM ≃[L]
        Language.DirectLimit (fun k ↦ (C k).N) hN :=
      { toFun := Φ, invFun := Ψ, map_fun' := Φ.map_fun', map_rel' := Φ.map_rel'
        left_inv := fun z ↦ by
          obtain ⟨i, x, rfl⟩ := Language.DirectLimit.exists_of z
          simp only [Φ, Ψ, Language.DirectLimit.lift_of, Embedding.comp_apply]
          rw [(sandwichSeqLink T S₀ i).step_fg x]; exact natLERec_of_succ eMEmb i x
        right_inv := fun z ↦ by
          obtain ⟨i, y, rfl⟩ := Language.DirectLimit.exists_of z
          simp only [Φ, Ψ, Language.DirectLimit.lift_of, Embedding.comp_apply]
          rw [(sandwichSeqLink T S₀ i).step_gf y]; exact natLERec_of_succ fN i y }
    refine ⟨fun φ hφ ↦ (directLimit_natElem (fun k ↦ (C k).M) eM φ 0 default).mp ?_⟩
    have h0 := @Theory.realize_sentence_of_mem L (Language.DirectLimit (fun k ↦ (C k).M) fM)
      _ T (StrongHomClass.theory_model iso.symm) φ hφ
    rw [Sentence.Realize, Formula.Realize] at h0; rwa [Subsingleton.elim (_ ∘ default) default]
  tfae_have 4 → 1 := by
    intro hsand; let T' : L.Theory := {ψ : L.Sentence | ψ.IsPi 2 ∧ T ⊨ᵇ ψ}
    refine ⟨T', fun _ hψ ↦ hψ.1, fun M _ _ ↦ ⟨fun _ ↦ ⟨fun _ hψ ↦ hψ.2.realize_sentence M⟩,
      fun _ ↦ ?_⟩⟩
    obtain ⟨N, P, _, _, _, _, f, g, hNT, hsandM⟩ := exists_sandwich_of_piTwoConseq (T := T)
      (M := M) fun ψ hψ hcon ↦ Theory.realize_sentence_of_mem T' ⟨hψ, hcon⟩
    exact hsand M N P f g hsandM hNT
  tfae_finish

/-- Equivalence between `IsUnionChainClosed T` and substructure chain-union closure. -/
theorem isUnionChainClosed_iff_substructureChain (T : L.Theory) :
    IsUnionChainClosed.{u, v, w} T ↔
      ∀ (M : Type (max u v w)) [L.Structure M] (ι : Type (max u v w)) [LinearOrder ι]
        [Nonempty ι] (S : ι →o L.Substructure M),
        (∀ i, Nonempty (S i)) → (∀ i, S i ⊨ T) → (iSup S : L.Substructure M) ⊨ T := by
  constructor
  · intro hUCC M _ ι _ _ S _ hST
    have _ := hUCC ι (fun i ↦ S i) (fun _ _ h ↦ Substructure.inclusion (S.monotone h)) hST
    exact StrongHomClass.theory_model (Language.DirectLimit.Equiv_iSup S)
  · intro hSub ι _ _ G _ _ f _ hGT; let M := Language.DirectLimit G f
    let S : ι →o L.Substructure M := ⟨fun i ↦ (Language.DirectLimit.of L ι G f i).toHom.range,
      fun i j hij _ ⟨y, hy⟩ ↦ ⟨f i j hij y, hy ▸ Language.DirectLimit.of_f⟩⟩
    have _ : (iSup S : L.Substructure M) ⊨ T := hSub M ι S
      (fun i ↦ ⟨⟨Language.DirectLimit.of L ι G f i (Classical.choice inferInstance), ⟨_, rfl⟩⟩⟩)
      fun i ↦ StrongHomClass.theory_model (Language.DirectLimit.of L ι G f i).equivRange
    have _ : (⊤ : L.Substructure M) ⊨ T := by
      rwa [← Language.DirectLimit.iSup_range_of_eq_top (L := L) (ι := ι) (G := G) (f := f)]
    exact StrongHomClass.theory_model (Substructure.topEquiv (L := L) (M := M))

/-- Universe-unrestricted transfer for syntactic $\Pi_2$-axiomatizability. -/
theorem exists_isPiTwo_any_universe {T T' : L.Theory}
    (hagree : ∀ (M₀ : Type (max u v)) [L.Structure M₀] [Nonempty M₀], M₀ ⊨ T ↔ M₀ ⊨ T')
    (M : Type w) [L.Structure M] [Nonempty M] : M ⊨ T ↔ M ⊨ T' := by
  have hsub : ∀ {A B : L.Theory},
      (∀ (M₀ : Type (max u v)) [L.Structure M₀] [Nonempty M₀], M₀ ⊨ A → M₀ ⊨ B) →
      (M ⊨ A → M ⊨ B) := fun {A B} hAB hMA ↦ ⟨fun φ hφ ↦ by
    by_contra hnotφ
    have _ := hMA.union (Theory.model_singleton_iff.mpr ((Sentence.realize_not M).mpr hnotφ))
    obtain ⟨M₀⟩ := Theory.Model.isSatisfiable (T := A ∪ {φ.not}) M
    have _ : (M₀ : Type (max u v)) ⊨ B := hAB M₀ (M₀.is_model.mono Set.subset_union_left)
    exact ((Sentence.realize_not M₀).mp (Theory.realize_sentence_of_mem (A ∪ {φ.not})
      (Set.mem_union_right _ rfl))) (Theory.realize_sentence_of_mem B hφ)⟩
  exact ⟨hsub fun M₀ _ _ h ↦ (hagree M₀).mp h, hsub fun M₀ _ _ h ↦ (hagree M₀).mpr h⟩

/-- Universe-unrestricted direct-limit closure across all universes. -/
theorem isUnionChainClosed_any_universe {T : L.Theory} (hUCC : IsUnionChainClosed.{u, v, 0} T)
    {ι : Type w₀} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (G : ι → Type w)
    [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G (fun i j h ↦ ⇑(f i j h))] (hGT : ∀ i, G i ⊨ T) :
    Language.DirectLimit G f ⊨ T := by
  obtain ⟨T', hT'P, hiff⟩ := ((changLosSuszko_pi2_iff_unionChainClosed.{u, v, 0} T).out 2 1).mp hUCC
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨x₀⟩ := ‹∀ i, Nonempty (G i)› i₀
  have _ : Nonempty (Language.DirectLimit G f) := ⟨Language.DirectLimit.of L ι G f i₀ x₀⟩
  exact (exists_isPiTwo_any_universe hiff (Language.DirectLimit G f)).mpr ⟨fun _ hψ ↦
    IsPiTwo.realize_directLimit (hT'P _ hψ) fun i ↦ @Theory.realize_sentence_of_mem L (G i) _ T'
      ((exists_isPiTwo_any_universe hiff (G i)).mp (hGT i)) _ hψ⟩

/-- Universe-unrestricted downward preservation in elementary sandwiches. -/
theorem models_of_elementarySandwich_any_universe {T : L.Theory}
    (hUCC : IsUnionChainClosed.{u, v, 0} T) {M : Type w₁} {N : Type w₂} {P : Type w₃}
    [L.Structure M] [L.Structure N] [L.Structure P] [Nonempty M] [Nonempty N]
    {f : M ↪[L] N} {g : N ↪[L] P} (hsand : IsElementarySandwich L f g) (hNT : N ⊨ T) : M ⊨ T := by
  obtain ⟨T', hT'P, hiff⟩ := ((changLosSuszko_pi2_iff_unionChainClosed.{u, v, 0} T).out 2 1).mp hUCC
  exact (exists_isPiTwo_any_universe hiff M).mpr ⟨fun _ hψ ↦
    IsPiTwoFormula.models_of_elementarySandwich hsand (hT'P _ hψ) (@Theory.realize_sentence_of_mem
      L N _ T' ((exists_isPiTwo_any_universe hiff N).mp hNT) _ hψ)⟩

end KeislerSandwichAndChangLosSuszko

section ChainPreservationWitnesses

/-- The `noTopOrderSentence` in `Language.order` is syntactically $\Pi_2$. -/
theorem isPiTwo_noTopOrderSentence : (Language.order.noTopOrderSentence).IsPi 2 :=
  BoundedFormula.IsPi.all (IsPiTwoFormula.of_isExistential
    (.ex (BoundedFormula.IsQF.not (Relations.isQF _ _)).isExistential))

/-- Positive witness for `IsUnionChainClosed`: `{noTopOrderSentence}` is union-chain closed. -/
theorem isUnionChainClosed_noTopOrderSentence.{w} :
    IsUnionChainClosed.{0, 0, w} ({Language.order.noTopOrderSentence} : Language.order.Theory) := by
  refine ((changLosSuszko_pi2_iff_unionChainClosed.{0, 0, w}
    ({Language.order.noTopOrderSentence} : Language.order.Theory)).out 1 2).mp ?_
  exact ⟨{Language.order.noTopOrderSentence}, fun _ h ↦ h ▸ isPiTwo_noTopOrderSentence,
    fun _ _ _ ↦ Iff.rfl⟩

/-- Positive chain-union preservation witness for `noTopOrderSentence`. -/
theorem realize_chainUnion_noTopOrderSentence {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {M : Type*} [Language.Structure Language.order M]
    (S : ι →o Language.order.Substructure M) (hS : ∀ i, S i ⊨ Language.order.noTopOrderSentence) :
    (iSup S : Language.order.Substructure M) ⊨ Language.order.noTopOrderSentence :=
  IsPiTwo.realize_chainUnion S isPiTwo_noTopOrderSentence hS

/-- The $\Sigma_2$ boundedness sentence `∃ x ∀ y, y ≤ x` over `Language.order`. -/
@[expose] def hasTopOrderSentence : Language.order.Sentence :=
  ∃' ∀' ((&1 : Language.order.Term (Empty ⊕ Fin 2)).le &0)

/-- Definitional unfolding of `hasTopOrderSentence`. -/
theorem hasTopOrderSentence_def :
    hasTopOrderSentence = ∃' ∀' ((&1 : Language.order.Term (Empty ⊕ Fin 2)).le &0) := rfl

/-- Realizing `hasTopOrderSentence` in an ordered structure `M` means `M` has a top element. -/
@[grind =] theorem realize_hasTopOrderSentence_iff (M : Type*) [LE M]
    [Language.Structure Language.order M] [Language.order.OrderedStructure M] :
    M ⊨ hasTopOrderSentence ↔ ∃ x : M, ∀ y : M, y ≤ x := by
  simp [hasTopOrderSentence_def, Sentence.Realize, Formula.Realize, Term.realize_le, Fin.snoc]

private def intIicSubstructure (n : ℕ) :
    @Language.Substructure Language.order ℤ (Language.orderStructure ℤ) :=
  @Substructure.mk Language.order ℤ (Language.orderStructure ℤ) (Set.Iic (n : ℤ))
    (fun {_} f _ ↦ Empty.elim f)

/-- Negative chain-union witness for `{hasTopOrderSentence}`. -/
theorem not_isUnionChainClosed_hasTopOrderSentence :
    ¬ IsUnionChainClosed.{0, 0, 0} ({hasTopOrderSentence} : Language.order.Theory) ∧
      ¬ ∃ ψ : Language.order.Sentence, ψ.IsPi 2 ∧ (hasTopOrderSentence ⇔[∅] ψ) := by
  let _ := Language.orderStructure ℤ
  have _ : Language.order.OrderedStructure ℤ := ⟨fun _ ↦ Iff.rfl⟩
  let S : ℕ →o Language.order.Substructure ℤ :=
    ⟨intIicSubstructure, fun _ _ hmn _ hx ↦ le_trans hx (Int.ofNat_le.mpr hmn)⟩
  have hsup : iSup S = (⊤ : Language.order.Substructure ℤ) :=
    le_antisymm le_top fun x _ ↦ le_iSup S x.toNat (Set.mem_Iic.mpr (Int.self_le_toNat x))
  have hnotUCC :
      ¬ IsUnionChainClosed.{0, 0, 0} ({hasTopOrderSentence} : Language.order.Theory) := by
    intro hUCC
    have _ := (isUnionChainClosed_iff_substructureChain _).mp hUCC ℤ ℕ S
      (fun n ↦ ⟨⟨n, Set.mem_Iic.mpr le_rfl⟩⟩) fun n ↦ by
        rw [Theory.model_singleton_iff, realize_hasTopOrderSentence_iff]
        exact ⟨⟨n, Set.mem_Iic.mpr le_rfl⟩, fun y ↦ y.2⟩
    obtain ⟨m, hm⟩ := (realize_hasTopOrderSentence_iff ℤ).mp ((StrongHomClass.realize_sentence
      (Substructure.topEquiv (L := Language.order) (M := ℤ)) hasTopOrderSentence).mp
      (hsup ▸ Theory.realize_sentence_of_mem {hasTopOrderSentence} rfl))
    have := hm (m + 1); omega
  refine ⟨hnotUCC, fun ⟨ψ, hψP, hiff⟩ ↦ hnotUCC <|
    ((changLosSuszko_pi2_iff_unionChainClosed.{0, 0, 0}
      ({hasTopOrderSentence} : Language.order.Theory)).out 1 2).mp ?_⟩
  exact ⟨{ψ}, fun _ h ↦ h ▸ hψP, fun M _ _ ↦ by
    simp only [Theory.model_singleton_iff]; exact hiff.models_sentence_iff⟩

end ChainPreservationWitnesses

/-! ### 2. The Łoś–Vaught Categoricity Completeness Test -/

section LosVaughtTest
universe u v u₀ w w₁ w₂

/-- **Łoś–Vaught Categoricity Completeness Test**. -/
theorem losVaughtTest_kappaCategorical_complete {L : Language.{u, v}} {T : L.Theory}
    {κ : Cardinal.{w}} (hcat : κ.Categorical T) (h1 : ℵ₀ ≤ κ)
    (h2 : Cardinal.lift.{w, max u v} L.card ≤ Cardinal.lift.{max u v, w} κ) (hS : T.IsSatisfiable)
    (hnoFin : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Nonempty M], Infinite M) :
    T.IsComplete ∧ ∀ (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
      [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N], M ≅[L] N :=
  have hcomp := PaperLib.Cardinal.Categorical.isComplete_of_infinite_models hcat h1 h2 hS hnoFin
  ⟨hcomp, fun M N _ _ _ _ _ _ ↦ hcomp.models_elementarily_equivalent M N⟩

/-- Canonical Łoś–Vaught instantiation 1: `Language.order.dlo`. -/
theorem dlo_isComplete_via_losVaught :
    Language.order.dlo.IsComplete ∧
      ∀ (M : Type w₁) (N : Type w₂) [Language.order.Structure M] [Language.order.Structure N]
        [M ⊨ Language.order.dlo] [N ⊨ Language.order.dlo] [Nonempty M] [Nonempty N],
        M ≅[Language.order] N := by
  let _ := Language.orderStructure ℚ
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  have _ : ℚ ⊨ Language.order.dlo := inferInstance
  exact losVaughtTest_kappaCategorical_complete Language.aleph0_categorical_dlo.{0} le_rfl
    (by simp [Cardinal.one_le_aleph0]) (Theory.Model.isSatisfiable ℚ) (fun M _ _ _ ↦ inferInstance)

/-- Canonical Łoś–Vaught instantiation 2: `Theory.ACF p`. -/
theorem ACF_isComplete_via_losVaught {p : ℕ} (hp : p.Prime ∨ p = 0) :
    (Theory.ACF p).IsComplete ∧
      ∀ (K : Type w₁) (F : Type w₂) [Language.ring.Structure K] [Language.ring.Structure F]
        [K ⊨ Theory.ACF p] [F ⊨ Theory.ACF p], K ≅[Language.ring] F := by
  have hLV := losVaughtTest_kappaCategorical_complete.{0, 0, 0, w₁, w₂}
    (FirstOrder.Field.ACF_categorical.{0} (p := p) (Order.succ ℵ₀) (Order.lt_succ ℵ₀))
    (Order.le_succ ℵ₀)
    (Cardinal.lift_le.mpr <| by simp only [FirstOrder.Ring.card_ring]
                                exact (Cardinal.lt_aleph0_of_finite _).le.trans (Order.le_succ ℵ₀))
    (FirstOrder.Field.ACF_isSatisfiable hp) fun M _ _ _ ↦ by
      let _ := FirstOrder.Field.fieldOfModelACF p M
      let _ := FirstOrder.Field.modelField_of_modelACF p M
      let _ := FirstOrder.Field.compatibleRingOfModelField M
      have _ := FirstOrder.Field.isAlgClosed_of_model_ACF p M; exact inferInstance
  refine ⟨hLV.1, fun K F _ _ _ _ ↦ ?_⟩
  let _ := FirstOrder.Field.fieldOfModelACF p K; let _ := FirstOrder.Field.fieldOfModelACF p F
  exact hLV.2 K F

/-- Canonical Łoś–Vaught instantiation 3: `Theory.torsionFreeDivisibleGroup`. -/
theorem torsionFreeDivisibleGroup_isComplete_via_losVaught :
    Theory.torsionFreeDivisibleGroup.IsComplete ∧
      ∀ (G : Type w₁) (H : Type w₂) [Language.group.Structure G] [Language.group.Structure H]
        [G ⊨ Theory.torsionFreeDivisibleGroup] [H ⊨ Theory.torsionFreeDivisibleGroup],
        G ≅[Language.group] H := by
  have hLV := losVaughtTest_kappaCategorical_complete.{0, 0, 0, w₁, w₂}
    (Theory.categorical_torsionFreeDivisibleGroup.{0} (Order.lt_succ (ℵ₀ : Cardinal.{0})))
    (Order.le_succ ℵ₀)
    (Cardinal.lift_le.mpr <| by simp only [Language.group.card_group]
                                exact (Cardinal.lt_aleph0_of_finite _).le.trans (Order.le_succ ℵ₀))
    Theory.isSatisfiable_torsionFreeDivisibleGroup
    (fun G _ _ _ ↦ Language.group.infinite_of_model_torsionFreeDivisibleGroup G)
  refine ⟨hLV.1, fun G H _ _ _ _ ↦ ?_⟩
  have _ := Language.group.nontrivial_of_model_torsionFreeDivisibleGroup G
  have _ := Language.group.nontrivial_of_model_torsionFreeDivisibleGroup H; exact hLV.2 G H

/-- A vector space of finite rank over a finite division ring is finite (`#V < ℵ₀`). -/
theorem card_module_lt_aleph0 (K : Type u) [DivisionRing K] [Finite K]
    (V : Type w) [AddCommGroup V] [Module K V] (hdim : Module.rank K V < ℵ₀) : #V < ℵ₀ := by
  have _ := Module.Free.of_divisionRing K V
  have _ : Finite (Module.Free.ChooseBasisIndex K V) := Cardinal.lt_aleph0_iff_finite.mp <| by
    simpa [← Module.Free.rank_eq_card_chooseBasisIndex K V] using hdim
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex K V)
  have _ : Finite (Module.Free.ChooseBasisIndex K V →₀ K) :=
    Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  have _ : Finite V := Finite.of_equiv _ (Module.Free.chooseBasis K V).repr.toEquiv.symm
  exact Cardinal.lt_aleph0_of_finite V

private lemma rank_eq_card_of_infinite_finite_field (K : Type u) [DivisionRing K] [Finite K]
    (V : Type w) [AddCommGroup V] [Module K V] [Infinite V] : Module.rank K V = #V := by
  have _ := Module.Free.of_divisionRing K V; let ι := Module.Free.ChooseBasisIndex K V
  have hι_inf : Infinite ι := by
    rw [Cardinal.infinite_iff, ← Module.Free.rank_eq_card_chooseBasisIndex K V]
    exact not_lt.mp fun h ↦
      @not_finite V _ (Cardinal.lt_aleph0_iff_finite.mp (card_module_lt_aleph0 K V h))
  have hKlt : Cardinal.lift.{w, u} #K < Cardinal.lift.{u, w} #ι :=
    (Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite K)).trans_le
      (Cardinal.aleph0_le_lift.mpr (Cardinal.infinite_iff.mp hι_inf))
  have h := Cardinal.lift_mk_eq'.mpr ⟨(Module.Free.chooseBasis K V).repr.toEquiv⟩
  have hVι : Cardinal.lift.{u, w} #V = #(ι →₀ K) :=
    (congrFun Cardinal.lift_umax.{w, u} #V).symm.trans (h.trans (Cardinal.lift_id'.{w, u} _))
  rw [Module.Free.rank_eq_card_chooseBasisIndex K V, ← Cardinal.lift_inj.{w, u}, hVι,
    Cardinal.mk_finsupp_lift_of_infinite, max_eq_left hKlt.le]

/-- First-order theory of infinite `K`-modules (`Theory.module K ∪ infiniteTheory`). -/
def infiniteVecSpaceTheory (K : Type u) [Ring K] :
    (PaperLib.FirstOrder.Language.module K).Theory :=
  PaperLib.FirstOrder.Language.Theory.module K ∪
    (PaperLib.FirstOrder.Language.module K).infiniteTheory

/-- Definitional unfolding of `infiniteVecSpaceTheory`. -/
theorem infiniteVecSpaceTheory_def (K : Type u) [Ring K] :
    infiniteVecSpaceTheory K =
      PaperLib.FirstOrder.Language.Theory.module K ∪
        (PaperLib.FirstOrder.Language.module K).infiniteTheory := by rfl

/-- A `(PaperLib.FirstOrder.Language.module K)`-structure `V` models `infiniteVecSpaceTheory K`
iff it models `PaperLib.FirstOrder.Language.Theory.module K` and `V` is `Infinite`. -/
@[grind =] theorem model_infiniteVecSpaceTheory_iff {K : Type u} [Ring K]
    (V : Type w) [(PaperLib.FirstOrder.Language.module K).Structure V] :
    V ⊨ infiniteVecSpaceTheory K ↔
      V ⊨ PaperLib.FirstOrder.Language.Theory.module K ∧ Infinite V := by
  rw [infiniteVecSpaceTheory_def, Theory.model_union_iff, Language.model_infiniteTheory_iff]

/-- Over a finite division ring `K`, `infiniteVecSpaceTheory K` is `κ`-categorical for every
infinite cardinal `κ`. -/
theorem categorical_infiniteVecSpaceTheory (K : Type u) [DivisionRing K] [Finite K]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) : κ.Categorical (infiniteVecSpaceTheory K) := by
  rw [PaperLib.Cardinal.categorical_iff]; intro V₁ V₂ _ _ hV₁m hV₂m _ _ hV₁c hV₂c
  have _ := ((model_infiniteVecSpaceTheory_iff V₁).mp hV₁m).1
  have _ := ((model_infiniteVecSpaceTheory_iff V₂).mp hV₂m).1
  have _ : Infinite V₁ := Cardinal.infinite_iff.mpr (hV₁c ▸ hκ)
  have _ : Infinite V₂ := Cardinal.infinite_iff.mpr (hV₂c ▸ hκ)
  let instA₁ := PaperLib.FirstOrder.Module.addCommGroupOfModelModule K V₁
  let instM₁ := PaperLib.FirstOrder.Module.moduleOfModelModule K V₁
  let instA₂ := PaperLib.FirstOrder.Module.addCommGroupOfModelModule K V₂
  let instM₂ := PaperLib.FirstOrder.Module.moduleOfModelModule K V₂
  have _ := Module.Free.of_divisionRing K V₁; have _ := Module.Free.of_divisionRing K V₂
  have hrank : Module.rank K V₁ = Module.rank K V₂ :=
    (rank_eq_card_of_infinite_finite_field K V₁).trans
      ((hV₁c.trans hV₂c.symm).trans (rank_eq_card_of_infinite_finite_field K V₂).symm)
  exact (PaperLib.FirstOrder.Module.structureModule_of_model K V₁) ▸
    (PaperLib.FirstOrder.Module.structureModule_of_model K V₂) ▸
    ⟨(@PaperLib.FirstOrder.Language.moduleEquivEquiv K V₁ V₂ _ instA₁ instM₁ instA₂ instM₂).symm
      (LinearEquiv.ofRankEq V₁ V₂ hrank)⟩

/-- Canonical Łoś–Vaught instantiation 4: infinite vector spaces over a finite division ring `K`. -/
theorem vecSpace_isComplete_via_losVaught (K : Type u) [DivisionRing K] [Finite K] :
    (infiniteVecSpaceTheory K).IsComplete ∧
      ∀ (V₁ : Type w₁) (V₂ : Type w₂) [(PaperLib.FirstOrder.Language.module K).Structure V₁]
        [(PaperLib.FirstOrder.Language.module K).Structure V₂] [V₁ ⊨ infiniteVecSpaceTheory K]
        [V₂ ⊨ infiniteVecSpaceTheory K], V₁ ≅[PaperLib.FirstOrder.Language.module K] V₂ := by
  have _ : Infinite (ℕ →₀ K) :=
    Infinite.of_injective _ (Finsupp.single_left_injective (one_ne_zero : (1 : K) ≠ 0))
  have _ : (ℕ →₀ K) ⊨ infiniteVecSpaceTheory K :=
    (model_infiniteVecSpaceTheory_iff (ℕ →₀ K)).mpr ⟨inferInstance, inferInstance⟩
  have hcard : Cardinal.lift.{u, max u 0} (PaperLib.FirstOrder.Language.module K).card ≤
      Cardinal.lift.{max u 0, u} (ℵ₀ : Cardinal.{u}) := Cardinal.lift_le.mpr
    ((PaperLib.FirstOrder.Language.card_module_le_max K).trans_eq
      (max_eq_right (Cardinal.lt_aleph0_of_finite K).le))
  have hLV := losVaughtTest_kappaCategorical_complete.{u, 0, u, w₁, w₂}
    (categorical_infiniteVecSpaceTheory K (le_rfl : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀)) le_rfl hcard
    (Theory.Model.isSatisfiable (ℕ →₀ K))
    fun M _ hM _ ↦ ((model_infiniteVecSpaceTheory_iff M).mp hM).2
  refine ⟨hLV.1, fun V₁ V₂ _ _ h₁ h₂ ↦ @hLV.2 V₁ V₂ _ _ _ _
    ((model_infiniteVecSpaceTheory_iff V₁).mp h₁).2.nonempty
    ((model_infiniteVecSpaceTheory_iff V₂).mp h₂).2.nonempty⟩

/-- Any two infinite vector spaces over a finite division ring `K` are elementarily equivalent. -/
theorem vecSpace_elemEquiv_of_infinite (K : Type u) [DivisionRing K] [Finite K]
    (V₁ : Type w₁) (V₂ : Type w₂) [AddCommGroup V₁] [Module K V₁] [Infinite V₁]
    [AddCommGroup V₂] [Module K V₂] [Infinite V₂] :
    V₁ ≅[PaperLib.FirstOrder.Language.module K] V₂ :=
  @(vecSpace_isComplete_via_losVaught.{u, w₁, w₂} K).2 V₁ V₂ _ _
    ((model_infiniteVecSpaceTheory_iff V₁).mpr ⟨inferInstance, inferInstance⟩)
    ((model_infiniteVecSpaceTheory_iff V₂).mpr ⟨inferInstance, inferInstance⟩)

/-- Canonical Łoś–Vaught instantiation for infinite $\mathbb{F}_{p^n}$-vector spaces over
`GaloisField p n` ($p$ prime, $n \neq 0$). -/
theorem galoisFieldVecSpace_isComplete_via_losVaught (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    (infiniteVecSpaceTheory (GaloisField p n)).IsComplete ∧
      (∀ (V₁ : Type w₁) (V₂ : Type w₂)
        [(PaperLib.FirstOrder.Language.module (GaloisField p n)).Structure V₁]
        [(PaperLib.FirstOrder.Language.module (GaloisField p n)).Structure V₂]
        [V₁ ⊨ infiniteVecSpaceTheory (GaloisField p n)]
        [V₂ ⊨ infiniteVecSpaceTheory (GaloisField p n)],
        V₁ ≅[PaperLib.FirstOrder.Language.module (GaloisField p n)] V₂) ∧
      Nat.card (GaloisField p n) = p ^ n :=
  ⟨(vecSpace_isComplete_via_losVaught.{0, 0, 0} (GaloisField p n)).1,
   fun V₁ V₂ _ _ _ _ ↦ (vecSpace_isComplete_via_losVaught.{0, w₁, w₂} (GaloisField p n)).2 V₁ V₂,
   GaloisField.card p n hn⟩

end LosVaughtTest

/-! ### 3. Horn Preservation Bridge and Feferman–Vaught Product / Disjoint-Sum Theorems -/

section FefermanVaughtAndHornBridge
universe u v u₀ w w₁ w₂ w₃ w₄

/-- **Feferman–Vaught Theorem for arbitrary Cartesian products**: elementary equivalence is
preserved by `Π i, M i`. -/
theorem fefermanVaught_piProduct_elemEquiv {L : Language.{u, v}} {ι : Type u₀}
    {M : ι → Type w₁} {N : ι → Type w₂}
    [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)] (h : ∀ i, M i ≅[L] N i) :
    (∀ i, M i) ≅[L] (∀ i, N i) := by
  rw [elementarilyEquivalent_iff]; intro φ
  obtain ⟨m, θ, hθ⟩ := Sentence.exists_fefermanVaught_determining φ
  exact hθ fun j ↦ by ext i; exact (h i).realize_sentence (θ j)

/-- **Feferman–Vaught Theorem for direct powers**: elementary equivalence is preserved
by `I → M`. -/
theorem fefermanVaught_directPower_elemEquiv {L : Language.{u, v}} (I : Type u₀)
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] (h : M ≅[L] N) :
    (I → M) ≅[L] (I → N) :=
  fefermanVaught_piProduct_elemEquiv fun _ ↦ h

private lemma ulift_elemEquiv {L : Language.{u, v}} (M : Type w₁) [L.Structure M] :
    @ElementarilyEquivalent L M (ULift.{w₂} M) _
      ((_root_.Equiv.ulift.symm : M ≃ ULift.{w₂} M).inducedStructure (L := L)) :=
  let _ := (_root_.Equiv.ulift.symm : M ≃ ULift.{w₂} M).inducedStructure (L := L)
  StrongHomClass.elementarilyEquivalent
    ((_root_.Equiv.ulift.symm : M ≃ ULift.{w₂} M).inducedStructureEquiv (L := L))

private noncomputable def prodULiftPi {L : Language.{u, v}} (A : Type w₁) (B : Type w₂)
    [L.Structure A] [L.Structure B] :
    let _ := (_root_.Equiv.ulift.symm : A ≃ ULift.{w₂} A).inducedStructure (L := L)
    let _ := (_root_.Equiv.ulift.symm : B ≃ ULift.{w₁} B).inducedStructure (L := L)
    (A × B) ≃[L] (∀ b : Bool, bif b then ULift.{w₂} A else ULift.{w₁} B) :=
  let _ := (_root_.Equiv.ulift.symm : A ≃ ULift.{w₂} A).inducedStructure (L := L)
  let _ := (_root_.Equiv.ulift.symm : B ≃ ULift.{w₁} B).inducedStructure (L := L)
  (Equiv.prodEquivPiBool (L := L)).comp (Language.Equiv.prodCongr
    (_root_.Equiv.ulift.symm : A ≃ ULift.{w₂} A).inducedStructureEquiv
    (_root_.Equiv.ulift.symm : B ≃ ULift.{w₁} B).inducedStructureEquiv)

/-- **Feferman–Vaught Theorem for binary products**: `M₁ × M₂ ≅[L] N₁ × N₂`. -/
theorem fefermanVaught_finiteProduct_elemEquiv {L : Language.{u, v}}
    {M₁ : Type w₁} {N₁ : Type w₂} {M₂ : Type w₃} {N₂ : Type w₄}
    [L.Structure M₁] [L.Structure N₁] [L.Structure M₂] [L.Structure N₂]
    (h₁ : M₁ ≅[L] N₁) (h₂ : M₂ ≅[L] N₂) : (M₁ × M₂) ≅[L] (N₁ × N₂) := by
  let _ := (_root_.Equiv.ulift.symm : M₁ ≃ ULift.{w₃} M₁).inducedStructure (L := L)
  let _ := (_root_.Equiv.ulift.symm : M₂ ≃ ULift.{w₁} M₂).inducedStructure (L := L)
  let _ := (_root_.Equiv.ulift.symm : N₁ ≃ ULift.{w₄} N₁).inducedStructure (L := L)
  let _ := (_root_.Equiv.ulift.symm : N₂ ≃ ULift.{w₂} N₂).inducedStructure (L := L)
  have hB : ∀ b : Bool, (bif b then ULift.{w₃} M₁ else ULift.{w₁} M₂) ≅[L]
      (bif b then ULift.{w₄} N₁ else ULift.{w₂} N₂)
    | true => (ulift_elemEquiv M₁).symm.trans (h₁.trans (ulift_elemEquiv N₁))
    | false => (ulift_elemEquiv M₂).symm.trans (h₂.trans (ulift_elemEquiv N₂))
  exact (StrongHomClass.elementarilyEquivalent (prodULiftPi M₁ M₂)).trans
    ((fefermanVaught_piProduct_elemEquiv hB).trans
      (StrongHomClass.elementarilyEquivalent (prodULiftPi N₁ N₂).symm))

/-- The tagged disjoint-sum relational language expanding a relational language `L` with unary
summand-membership predicates `Sum.inr true` and `Sum.inr false`. -/
@[expose] def taggedDisjointSumLang (L : Language.{u, v}) : Language.{0, v} where
  Functions _ := Empty
  Relations | 1 => L.Relations 1 ⊕ Bool | k => L.Relations k

/-- Definitional unfolding of `taggedDisjointSumLang`. -/
theorem taggedDisjointSumLang_def (L : Language.{u, v}) : taggedDisjointSumLang L =
    ⟨fun _ ↦ Empty, fun n ↦ match n with | 1 => L.Relations 1 ⊕ Bool | k => L.Relations k⟩ := rfl

/-- `taggedDisjointSumLang L` is always relational. -/
instance instIsRelationalTaggedDisjointSumLang (L : Language.{u, v}) :
    (taggedDisjointSumLang L).IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Disjoint-sum interpretation of an `L`-relation `r` on `M ⊕ N`. -/
@[expose] def disjointSumRelPred {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {n : ℕ} (r : L.Relations n) (x : Fin n → M ⊕ N) : Prop :=
  (∃ y : Fin n → M, x = Sum.inl ∘ y ∧ Structure.RelMap r y) ∨
    (∃ z : Fin n → N, x = Sum.inr ∘ z ∧ Structure.RelMap r z)

/-- Definitional unfolding of `disjointSumRelPred`. -/
theorem disjointSumRelPred_def {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {n : ℕ} (r : L.Relations n) (x : Fin n → M ⊕ N) :
    disjointSumRelPred r x = ((∃ y : Fin n → M, x = Sum.inl ∘ y ∧ Structure.RelMap r y) ∨
      (∃ z : Fin n → N, x = Sum.inr ∘ z ∧ Structure.RelMap r z)) := rfl

/-- Canonical `(taggedDisjointSumLang L).Structure` on `M ⊕ N`. -/
instance taggedDisjointSumStructure (L : Language.{u, v}) (M : Type w₁) (N : Type w₂)
    [L.Structure M] [L.Structure N] : (taggedDisjointSumLang L).Structure (M ⊕ N) where
  funMap f _ := Empty.elim f
  RelMap {n} r x := match n, r with
    | 1, .inr true => ∃ a : M, x 0 = Sum.inl a | 1, .inr false => ∃ b : N, x 0 = Sum.inr b
    | 1, .inl r₁ => disjointSumRelPred (L := L) r₁ x
    | 0, r₀ => disjointSumRelPred (L := L) (r₀ : L.Relations 0) x
    | k + 2, rₙ => disjointSumRelPred (L := L) (rₙ : L.Relations (k + 2)) x

/-- Definitional unfolding of `taggedDisjointSumStructure`. -/
theorem taggedDisjointSumStructure_def (L : Language.{u, v}) (M : Type w₁) (N : Type w₂)
    [L.Structure M] [L.Structure N] : taggedDisjointSumStructure L M N =
      ⟨fun f _ ↦ Empty.elim f, fun {n} r x ↦ match n, r with
        | 1, .inr true => ∃ a : M, x 0 = Sum.inl a | 1, .inr false => ∃ b : N, x 0 = Sum.inr b
        | 1, .inl r₁ => disjointSumRelPred (L := L) r₁ x
        | 0, r₀ => disjointSumRelPred (L := L) (r₀ : L.Relations 0) x
        | k + 2, rₙ => disjointSumRelPred (L := L) (rₙ : L.Relations (k + 2)) x⟩ := rfl

/-- Left-summand tag evaluation in `taggedDisjointSumStructure`. -/
@[simp, grind =] theorem taggedDisjointSumStructure_relMap_tag_true (L : Language.{u, v})
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N] (x : Fin 1 → M ⊕ N) :
    @Structure.RelMap (taggedDisjointSumLang L) (M ⊕ N) _ 1
      (Sum.inr true : L.Relations 1 ⊕ Bool) x ↔ ∃ a : M, x 0 = Sum.inl a := Iff.rfl

/-- Right-summand tag evaluation in `taggedDisjointSumStructure`. -/
@[simp, grind =] theorem taggedDisjointSumStructure_relMap_tag_false (L : Language.{u, v})
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N] (x : Fin 1 → M ⊕ N) :
    @Structure.RelMap (taggedDisjointSumLang L) (M ⊕ N) _ 1
      (Sum.inr false : L.Relations 1 ⊕ Bool) x ↔ ∃ b : N, x 0 = Sum.inr b := Iff.rfl

/-- Lifted unary `L`-relation evaluation in `taggedDisjointSumStructure`. -/
@[simp, grind =] theorem taggedDisjointSumStructure_relMap_inl (L : Language.{u, v})
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N] (r : L.Relations 1)
    (x : Fin 1 → M ⊕ N) : @Structure.RelMap (taggedDisjointSumLang L) (M ⊕ N) _ 1
      (Sum.inl r : L.Relations 1 ⊕ Bool) x ↔ disjointSumRelPred (L := L) r x := Iff.rfl

/-- Nullary `L`-relation evaluation in `taggedDisjointSumStructure`. -/
@[simp, grind =] theorem taggedDisjointSumStructure_relMap_zero (L : Language.{u, v})
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    (r : (taggedDisjointSumLang L).Relations 0) (x : Fin 0 → M ⊕ N) :
    @Structure.RelMap (taggedDisjointSumLang L) (M ⊕ N) _ 0 r x ↔
      disjointSumRelPred (L := L) (r : L.Relations 0) x := Iff.rfl

/-- `(k + 2)`-ary `L`-relation evaluation in `taggedDisjointSumStructure`. -/
@[simp, grind =] theorem taggedDisjointSumStructure_relMap_add_two (L : Language.{u, v})
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N] {k : ℕ}
    (r : (taggedDisjointSumLang L).Relations (k + 2)) (x : Fin (k + 2) → M ⊕ N) :
    @Structure.RelMap (taggedDisjointSumLang L) (M ⊕ N) _ (k + 2) r x ↔
      disjointSumRelPred (L := L) (r : L.Relations (k + 2)) x := Iff.rfl

private def evalSum {M₁ : Type w₁} {M₂ : Type w₂} {βL βR : Type}
    (vL : βL → M₁) (vR : βR → M₂) : βL ⊕ βR → M₁ ⊕ M₂ := Sum.elim (Sum.inl ∘ vL) (Sum.inr ∘ vR)

private def evalDNF {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {βL βR : Type} (vL : βL → M₁) (vR : βR → M₂)
    (S : List (L.Formula βL × L.Formula βR)) : Prop := ∃ p ∈ S, p.1.Realize vL ∧ p.2.Realize vR

private def andDNF {L : Language.{u, v}} {βL βR : Type}
    (S₁ S₂ : List (L.Formula βL × L.Formula βR)) : List (L.Formula βL × L.Formula βR) :=
  S₁.flatMap fun p ↦ S₂.map fun q ↦ (p.1 ⊓ q.1, p.2 ⊓ q.2)

private def notDNF {L : Language.{u, v}} {βL βR : Type} :
    List (L.Formula βL × L.Formula βR) → List (L.Formula βL × L.Formula βR)
  | [] => [(⊤, ⊤)] | p :: S => andDNF [(∼p.1, ⊤), (⊤, ∼p.2)] (notDNF S)

private noncomputable def allDNF {L : Language.{u, v}} {βL βR : Type}
    (SL : List (L.Formula (βL ⊕ Unit) × L.Formula βR))
    (SR : List (L.Formula βL × L.Formula (βR ⊕ Unit))) : List (L.Formula βL × L.Formula βR) :=
  andDNF (notDNF ((notDNF SL).map fun p ↦ (p.1.iExs Unit, p.2)))
    (notDNF ((notDNF SR).map fun p ↦ (p.1, p.2.iExs Unit)))

private lemma evalDNF_append {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {βL βR : Type} (vL : βL → M₁) (vR : βR → M₂)
    (S₁ S₂ : List (L.Formula βL × L.Formula βR)) :
    evalDNF vL vR (S₁ ++ S₂) ↔ evalDNF vL vR S₁ ∨ evalDNF vL vR S₂ := by
  simp only [evalDNF, List.mem_append, or_and_right, exists_or]

private lemma evalDNF_andDNF {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {βL βR : Type} (vL : βL → M₁) (vR : βR → M₂)
    (S₁ S₂ : List (L.Formula βL × L.Formula βR)) :
    evalDNF vL vR (andDNF S₁ S₂) ↔ evalDNF vL vR S₁ ∧ evalDNF vL vR S₂ := by
  simp only [evalDNF, andDNF, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨_, ⟨p, hp, q, hq, rfl⟩, h1, h2⟩ ↦
      ⟨⟨p, hp, (Formula.realize_inf.mp h1).1, (Formula.realize_inf.mp h2).1⟩,
       ⟨q, hq, (Formula.realize_inf.mp h1).2, (Formula.realize_inf.mp h2).2⟩⟩,
    fun ⟨⟨p, hp, h1, h3⟩, ⟨q, hq, h2, h4⟩⟩ ↦
      ⟨_, ⟨p, hp, q, hq, rfl⟩, Formula.realize_inf.mpr ⟨h1, h2⟩, Formula.realize_inf.mpr ⟨h3, h4⟩⟩⟩

private lemma evalDNF_notDNF {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {βL βR : Type} (vL : βL → M₁) (vR : βR → M₂) :
    ∀ S : List (L.Formula βL × L.Formula βR), evalDNF vL vR (notDNF S) ↔ ¬ evalDNF vL vR S
  | [] => by simp [evalDNF, notDNF]
  | _ :: S => by
    rw [notDNF, evalDNF_andDNF, evalDNF_notDNF vL vR S]; simp only [evalDNF, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Formula.realize_not,
      Formula.realize_top, and_true, true_and, not_or, not_and_or]

private lemma evalDNF_allDNF {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {βL βR : Type} (vL : βL → M₁) (vR : βR → M₂)
    (SL : List (L.Formula (βL ⊕ Unit) × L.Formula βR))
    (SR : List (L.Formula βL × L.Formula (βR ⊕ Unit))) :
    evalDNF vL vR (allDNF SL SR) ↔ (∀ a : M₁, evalDNF (Sum.elim vL fun _ ↦ a) vR SL) ∧
      (∀ b : M₂, evalDNF vL (Sum.elim vR fun _ ↦ b) SR) := by
  have hL : evalDNF vL vR ((notDNF SL).map fun p ↦ (p.1.iExs Unit, p.2)) ↔
      ∃ a : M₁, evalDNF (Sum.elim vL fun _ ↦ a) vR (notDNF SL) := by
    simp only [evalDNF, List.mem_map]
    exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, h1, h2⟩ ↦ let ⟨f, hf⟩ := Formula.realize_iExs.mp h1; ⟨f (), p, hp,
        (funext fun _ ↦ rfl : f = fun _ ↦ f ()) ▸ hf, h2⟩,
      fun ⟨_, p, hp, h1, h2⟩ ↦ ⟨_, ⟨p, hp, rfl⟩, Formula.realize_iExs.mpr ⟨_, h1⟩, h2⟩⟩
  have hR : evalDNF vL vR ((notDNF SR).map fun p ↦ (p.1, p.2.iExs Unit)) ↔
      ∃ b : M₂, evalDNF vL (Sum.elim vR fun _ ↦ b) (notDNF SR) := by
    simp only [evalDNF, List.mem_map]
    exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, h1, h2⟩ ↦ let ⟨f, hf⟩ := Formula.realize_iExs.mp h2; ⟨f (), p, hp,
        h1, (funext fun _ ↦ rfl : f = fun _ ↦ f ()) ▸ hf⟩,
      fun ⟨_, p, hp, h1, h2⟩ ↦ ⟨_, ⟨p, hp, rfl⟩, h1, Formula.realize_iExs.mpr ⟨_, h2⟩⟩⟩
  rw [allDNF, evalDNF_andDNF, evalDNF_notDNF, evalDNF_notDNF, hL, hR]
  simp only [evalDNF_notDNF, not_exists, not_not]

private def termVar {L : Language.{u, v}} {n : ℕ} :
    (taggedDisjointSumLang L).Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => e.elim | .var (.inr k) => k | .func f _ => Empty.elim f

private lemma realize_termVar {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {n : ℕ} (xs : Fin n → M₁ ⊕ M₂)
    (t : (taggedDisjointSumLang L).Term (Empty ⊕ Fin n)) :
    t.realize (Sum.elim Empty.elim xs) = xs (termVar t) := by
  cases t with | func f _ => exact f.elim | var x => cases x with
    | inl e => exact e.elim | inr _ => rfl

private noncomputable def liftRelDNF {L : Language.{u, v}} {βL βR : Type} {k : ℕ}
    (r : L.Relations k) (f : Fin k → βL ⊕ βR) : List (L.Formula βL × L.Formula βR) :=
  let _ := Classical.propDecidable
  (if h : ∀ j, ∃ a, f j = .inl a then
      [(Relations.formula r (fun j ↦ Term.var (h j).choose), ⊤)] else []) ++
    (if h : ∀ j, ∃ b, f j = .inr b then
      [(⊤, Relations.formula r (fun j ↦ Term.var (h j).choose))] else [])

private lemma evalDNF_liftRelDNF {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {βL βR : Type}
    (vL : βL → M₁) (vR : βR → M₂) {k : ℕ} (r : L.Relations k) (f : Fin k → βL ⊕ βR) :
    evalDNF vL vR (liftRelDNF r f) ↔ disjointSumRelPred r (fun j ↦ evalSum vL vR (f j)) := by
  classical
  rw [liftRelDNF, evalDNF_append, disjointSumRelPred]; refine or_congr ?_ ?_
  · split_ifs with h
    · simp only [evalDNF, List.mem_singleton, exists_eq_left, Formula.realize_rel,
        Formula.realize_top, and_true, Function.comp_def, Term.realize_var]
      exact ⟨fun hr ↦ ⟨_, funext fun j ↦ congrArg (evalSum vL vR) (h j).choose_spec, hr⟩,
        fun ⟨_, hy, hr⟩ ↦ by rwa [show (fun j ↦ vL (h j).choose) = _ from funext fun j ↦
          Sum.inl.inj <| (congrArg (evalSum vL vR) (h j).choose_spec).symm.trans (congrFun hy j)]⟩
    · simp only [evalDNF, List.not_mem_nil, false_and, exists_false, false_iff, not_exists]
      exact fun _ ⟨hy, _⟩ ↦ h fun j ↦ match hj : f j with
        | .inl a => ⟨a, rfl⟩ | .inr _ => by have h0 := congrFun hy j; simp [evalSum, hj] at h0
  · split_ifs with h
    · simp only [evalDNF, List.mem_singleton, exists_eq_left, Formula.realize_rel,
        Formula.realize_top, true_and, Function.comp_def, Term.realize_var]
      exact ⟨fun hr ↦ ⟨_, funext fun j ↦ congrArg (evalSum vL vR) (h j).choose_spec, hr⟩,
        fun ⟨_, hy, hr⟩ ↦ by rwa [show (fun j ↦ vR (h j).choose) = _ from funext fun j ↦
          Sum.inr.inj <| (congrArg (evalSum vL vR) (h j).choose_spec).symm.trans (congrFun hy j)]⟩
    · simp only [evalDNF, List.not_mem_nil, false_and, exists_false, false_iff, not_exists]
      exact fun _ ⟨hy, _⟩ ↦ h fun j ↦ match hj : f j with
        | .inl _ => by have h0 := congrFun hy j; simp [evalSum, hj] at h0 | .inr b => ⟨b, rfl⟩

private noncomputable def disjointSumDNF {L : Language.{u, v}} :
    ∀ {n : ℕ}, (taggedDisjointSumLang L).BoundedFormula Empty n →
      ∀ {βL βR : Type}, (Fin n → βL ⊕ βR) → List (L.Formula βL × L.Formula βR)
  | _, .falsum, _, _, _ => []
  | _, .equal t₁ t₂, _, _, loc => match loc (termVar t₁), loc (termVar t₂) with
    | .inl a₁, .inl a₂ => [((Term.var a₁).equal (Term.var a₂), ⊤)]
    | .inr b₁, .inr b₂ => [(⊤, (Term.var b₁).equal (Term.var b₂))] | _, _ => []
  | _, .rel (l := 0) r _, _, _, _ => liftRelDNF r Fin.elim0
  | _, .rel (l := 1) r ts, _, _, loc => match (r : L.Relations 1 ⊕ Bool) with
    | .inr true => match loc (termVar (ts 0)) with | .inl _ => [(⊤, ⊤)] | .inr _ => []
    | .inr false => match loc (termVar (ts 0)) with | .inr _ => [(⊤, ⊤)] | .inl _ => []
    | .inl r₁ => liftRelDNF r₁ (fun j ↦ loc (termVar (ts j)))
  | _, .rel (l := _ + 2) r ts, _, _, loc => liftRelDNF r (fun j ↦ loc (termVar (ts j)))
  | _, .imp φ₁ φ₂, _, _, loc => notDNF (disjointSumDNF φ₁ loc) ++ disjointSumDNF φ₂ loc
  | _, .all ψ, _, _, loc =>
    allDNF (disjointSumDNF ψ (Fin.snoc (Sum.map Sum.inl id ∘ loc) (Sum.inl (Sum.inr ()))))
      (disjointSumDNF ψ (Fin.snoc (Sum.map id Sum.inl ∘ loc) (Sum.inr (Sum.inr ()))))

private lemma evalDNF_disjointSumDNF {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] :
    ∀ {n : ℕ} (φ : (taggedDisjointSumLang L).BoundedFormula Empty n)
      {βL βR : Type} (vL : βL → M₁) (vR : βR → M₂) (loc : Fin n → βL ⊕ βR),
      evalDNF vL vR (disjointSumDNF φ loc) ↔ φ.Realize Empty.elim (fun k ↦ evalSum vL vR (loc k))
  | _, .falsum, _, _, _, _, _ => by simp [disjointSumDNF, evalDNF, BoundedFormula.Realize]
  | _, .equal t₁ t₂, _, _, vL, vR, loc => by
    dsimp only [BoundedFormula.Realize]; rw [realize_termVar, realize_termVar]
    cases h1 : loc (termVar t₁) <;> cases h2 : loc (termVar t₂) <;>
      simp [disjointSumDNF, h1, h2, evalDNF, evalSum, Formula.realize_equal]
  | _, .rel (l := 0) r _, _, _, vL, vR, _ => by
    dsimp only [BoundedFormula.Realize]; rw [taggedDisjointSumStructure_relMap_zero]
    simpa [disjointSumDNF, Subsingleton.elim (fun _j : Fin 0 ↦ _) Fin.elim0] using
      evalDNF_liftRelDNF (L := L) vL vR r Fin.elim0
  | _, .rel (l := 1) r ts, _, _, vL, vR, loc => by
    dsimp only [BoundedFormula.Realize]; rcases (r : L.Relations 1 ⊕ Bool) with r₁ | b
    · rw [taggedDisjointSumStructure_relMap_inl]; simpa [disjointSumDNF, realize_termVar] using
        evalDNF_liftRelDNF vL vR r₁ fun j ↦ loc (termVar (ts j))
    · cases b <;> simp_rw [realize_termVar] <;> cases h0 : loc (termVar (ts 0)) <;>
        simp [disjointSumDNF, h0, evalDNF, evalSum]
  | _, .rel (l := _ + 2) r ts, _, _, vL, vR, loc => by
    dsimp only [BoundedFormula.Realize]; rw [taggedDisjointSumStructure_relMap_add_two]
    simpa [disjointSumDNF, realize_termVar] using
      evalDNF_liftRelDNF (L := L) vL vR r fun j ↦ loc (termVar (ts j))
  | _, .imp φ₁ φ₂, _, _, vL, vR, loc => by
    rw [disjointSumDNF, evalDNF_append, evalDNF_notDNF, evalDNF_disjointSumDNF φ₁,
      evalDNF_disjointSumDNF φ₂, BoundedFormula.realize_imp, imp_iff_not_or]
  | _, .all ψ, βL, βR, vL, vR, loc => by
    rw [disjointSumDNF, evalDNF_allDNF, BoundedFormula.realize_all, Sum.forall]
    refine and_congr (forall_congr' fun a ↦ ?_) (forall_congr' fun b ↦ ?_)
    · have hL : (fun k ↦ evalSum (Sum.elim vL fun _ : Unit ↦ a) vR (Fin.snoc
          (α := fun _ ↦ (βL ⊕ Unit) ⊕ βR) (Sum.map Sum.inl id ∘ loc) (.inl (.inr ())) k)) =
          Fin.snoc (fun k ↦ evalSum vL vR (loc k)) (.inl a) := by
        ext k; cases k using Fin.lastCases with
        | last => simp [evalSum] | cast k => cases h : loc k <;> simp [evalSum, h]
      rw [evalDNF_disjointSumDNF ψ, hL]
    · have hR : (fun k ↦ evalSum vL (Sum.elim vR fun _ : Unit ↦ b) (Fin.snoc
          (α := fun _ ↦ βL ⊕ (βR ⊕ Unit)) (Sum.map id Sum.inl ∘ loc) (.inr (.inr ())) k)) =
          Fin.snoc (fun k ↦ evalSum vL vR (loc k)) (.inr b) := by
        ext k; cases k using Fin.lastCases with
        | last => simp [evalSum] | cast k => cases h : loc k <;> simp [evalSum, h]
      rw [evalDNF_disjointSumDNF ψ, hR]

private lemma disjointSum_sentence_iff_evalDNF {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (φ : (taggedDisjointSumLang L).Sentence) : (A ⊕ B) ⊨ φ ↔
      evalDNF (Empty.elim : Empty → A) (Empty.elim : Empty → B) (disjointSumDNF φ Fin.elim0) := by
  have h0 := (evalDNF_disjointSumDNF φ (Empty.elim : Empty → A) (Empty.elim : Empty → B)
    Fin.elim0).symm
  rwa [Subsingleton.elim (Empty.elim : Empty → _) default,
    Subsingleton.elim (fun k : Fin 0 ↦ evalSum _ _ (Fin.elim0 k)) default] at h0

/-- **Feferman–Vaught Theorem for tagged disjoint sums**: for any language `L`,
`M₁ ≅[L] N₁` and `M₂ ≅[L] N₂` imply `(M₁ ⊕ M₂) ≅[taggedDisjointSumLang L] (N₁ ⊕ N₂)`. -/
theorem fefermanVaught_disjointSum_elemEquiv {L : Language.{u, v}}
    {M₁ : Type w₁} {N₁ : Type w₂} {M₂ : Type w₃} {N₂ : Type w₄}
    [L.Structure M₁] [L.Structure N₁] [L.Structure M₂] [L.Structure N₂]
    (h₁ : M₁ ≅[L] N₁) (h₂ : M₂ ≅[L] N₂) : (M₁ ⊕ M₂) ≅[taggedDisjointSumLang L] (N₁ ⊕ N₂) := by
  rw [elementarilyEquivalent_iff]; intro φ
  rw [disjointSum_sentence_iff_evalDNF, disjointSum_sentence_iff_evalDNF]; simp only [evalDNF]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ and_congr
    (by simpa only [Sentence.Realize, Subsingleton.elim (Empty.elim : Empty → _) default] using
      h₁.realize_sentence p.1)
    (by simpa only [Sentence.Realize, Subsingleton.elim (Empty.elim : Empty → _) default] using
      h₂.realize_sentence p.2)

/-- **Direct-Power Horn Preservation Bridge**: universal atomic sentences hold in `I → M`
iff they hold in `M`. -/
theorem directPower_realize_atomic_alls_iff {L : Language.{u, v}} (I : Type u₀) [Nonempty I]
    {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    {φ : L.BoundedFormula Empty n} (hφ : φ.IsAtomic) : (I → M) ⊨ φ.alls ↔ M ⊨ φ.alls :=
  Sentence.IsPositiveHorn.realize_power_iff hφ.isPositiveHorn.alls

/-- **Product Horn Preservation Corollary**: universal atomic sentences are preserved by
`Π i, M i`. -/
theorem piProduct_realize_atomic_alls {L : Language.{u, v}} {ι : Type u₀} [Nonempty ι]
    {M : ι → Type w} [∀ i, L.Structure (M i)] {n : ℕ} {φ : L.BoundedFormula Empty n}
    (hφ : φ.IsAtomic) (h : ∀ i, M i ⊨ φ.alls) : (∀ i, M i) ⊨ φ.alls :=
  Sentence.realize_pi_of_isHorn hφ.isPositiveHorn.alls.isHorn h

private lemma rat_order_elemEquiv_real :
    let _ := Language.orderStructure ℚ; let _ := Language.orderStructure ℝ
    ℚ ≅[Language.order] ℝ :=
  let _ := Language.orderStructure ℚ; let _ := Language.orderStructure ℝ
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  have _ : Language.order.OrderedStructure ℝ := ⟨fun _ ↦ Iff.rfl⟩
  dlo_isComplete_via_losVaught.2 ℚ ℝ

/-- Positive Feferman–Vaught product witness: `(ℚ × ℚ) ≅[Language.order] (ℝ × ℝ)`. -/
theorem elementarilyEquivalent_prod_rat_real :
    let _ := Language.orderStructure ℚ; let _ := Language.orderStructure ℝ
    (ℚ × ℚ) ≅[Language.order] (ℝ × ℝ) :=
  let _ := Language.orderStructure ℚ; let _ := Language.orderStructure ℝ
  fefermanVaught_finiteProduct_elemEquiv rat_order_elemEquiv_real rat_order_elemEquiv_real

/-- Positive Feferman–Vaught disjoint-sum witness: `(ℚ ⊕ ℚ) ≅ (ℝ ⊕ ℝ)`. -/
theorem elementarilyEquivalent_disjointSum_rat_real :
    let _ := Language.orderStructure ℚ; let _ := Language.orderStructure ℝ
    (ℚ ⊕ ℚ) ≅[taggedDisjointSumLang Language.order] (ℝ ⊕ ℝ) :=
  let _ := Language.orderStructure ℚ; let _ := Language.orderStructure ℝ
  fefermanVaught_disjointSum_elemEquiv rat_order_elemEquiv_real rat_order_elemEquiv_real

/-- Negative disjoint-sum witness: `ℚ ⊕ ℚ` and `ℚ ⊕ PUnit` are not elementarily equivalent in
`taggedDisjointSumLang Language.order`. -/
theorem not_elemEquiv_disjointSum_rat_punit :
    let _ := Language.orderStructure ℚ
    ¬ ((ℚ ⊕ ℚ) ≅[taggedDisjointSumLang Language.order] (ℚ ⊕ PUnit)) := by
  intro _ heq; let tagR : (taggedDisjointSumLang Language.order).Relations 1 := Sum.inr false
  let φ : (taggedDisjointSumLang Language.order).Sentence := ∃' ∃'
    ((BoundedFormula.rel tagR ![&0] ⊓ BoundedFormula.rel tagR ![&1]) ⊓ ∼((&0).bdEqual &1))
  have hQP := (heq.realize_sentence φ).mp <| BoundedFormula.realize_ex.mpr ⟨.inr (0 : ℚ),
    BoundedFormula.realize_ex.mpr ⟨.inr (1 : ℚ), by
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, Term.realize_var, Function.comp_apply, Sum.elim_inr,
        Fin.snoc]; exact ⟨⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, by decide⟩⟩⟩
  simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc] at hQP
  obtain ⟨_, _, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hne⟩ := hQP
  exact hne (ha.trans (congrArg Sum.inr (Subsingleton.elim a b) |>.trans hb.symm))

end FefermanVaughtAndHornBridge

end PaperLib.ModelTheory.AECHanfRadoSelection
