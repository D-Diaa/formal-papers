module

public import PaperLib.ModelTheory.Semantics.Preservation

import TauCeti.ModelTheory.Complexity

/-!
# Direct Power Semantics, Positive Horn Preservation, and Feferman–Vaught Decomposition

This module develops three closely connected components of the model theory of direct products and
direct powers over an arbitrary first-order language `L`:

1. **Positive Horn formulas (`BoundedFormula.IsPositiveHorn`)**: the smallest syntactic fragment
   generated from atomic formulas by binary conjunction `⊓`, existential quantification `ex`, and
   universal quantification `all`. Every positive Horn formula is simultaneously positive and strict
   Horn. Over any indexed family `(M i)` of nonempty `L`-structures, positive Horn bounded formulas,
   sentences, and direct powers satisfy a full coordinatewise equivalence (`realize_pi_iff`,
   `realize_power_iff`), strengthening McKinsey–Horn forward preservation to a biconditional.
2. **Boolean-valued direct-power semantics (`BoundedFormula.bvRealizeSub`,
   `BoundedFormula.bvRealize`)**: given an `L`-structure `A`, an index set `I`, and an arbitrary
   subdomain `N : Set (I → A)`, each bounded formula is assigned a truth-value subset of `I` in the
   complete Boolean algebra `Set I` by interpreting quantifiers as indexed intersections and unions
   over `N`. Whenever `N` contains all constant functions `Set.range (Function.const I)`, the
   Boolean truth value collapses pointwise to the set of coordinates satisfying the formula
   (`bvRealizeSub_eq_setOf_realize`), yielding diagonal embedding transfer
   (`Formula.bvModelsSub_const_iff`, `Sentence.bvModelsSub_iff`, `Theory.bvModelsSub_iff`) for
   nonempty `I`.
3. **Feferman–Vaught theorem for direct products
   (`BoundedFormula.exists_fefermanVaught_determining`, `BoundedFormula.fefermanVaught`)**: for
   every bounded formula `φ : L.BoundedFormula α n`, there exist finitely many determining bounded
   formulas `θ : Fin m → L.BoundedFormula α n` such that
   realization of `φ` in any indexed direct product `∀ i, M i` depends solely on the tuple of
   truth-value subsets `{i | (θ j).Realize v_i xs_i} : Set ι` (and, equivalently, is determined by
   a predicate on `Fin m → Set ι` independent of the structures and valuations).

## Main declarations

- `FirstOrder.Language.BoundedFormula.IsPositiveHorn`,
  `FirstOrder.Language.BoundedFormula.IsAtomic.isPositiveHorn`,
  `FirstOrder.Language.BoundedFormula.IsPositiveHorn.isStrictHorn`,
  `FirstOrder.Language.BoundedFormula.IsPositiveHorn.isPositive`,
  `FirstOrder.Language.BoundedFormula.IsPositiveHorn.isHorn`,
  `FirstOrder.Language.BoundedFormula.IsPositiveHorn.realize_pi_iff`,
  `FirstOrder.Language.Sentence.IsPositiveHorn.realize_pi_iff`,
  `FirstOrder.Language.BoundedFormula.IsPositiveHorn.realize_power_iff`,
  `FirstOrder.Language.Sentence.IsPositiveHorn.realize_power_iff`.
- `FirstOrder.Language.BoundedFormula.bvRealizeSub`,
  `FirstOrder.Language.BoundedFormula.bvRealize`,
  `FirstOrder.Language.Formula.bvRealizeSub`, `FirstOrder.Language.Formula.bvRealize`,
  `FirstOrder.Language.Sentence.bvRealizeSub`, `FirstOrder.Language.Sentence.bvRealize`,
  `FirstOrder.Language.Formula.bvModelsSub`, `FirstOrder.Language.Formula.bvModels`,
  `FirstOrder.Language.Sentence.bvModelsSub`, `FirstOrder.Language.Sentence.bvModels`,
  `FirstOrder.Language.Theory.bvModelsSub`, `FirstOrder.Language.Theory.bvModels`,
  `FirstOrder.Language.BoundedFormula.bvRealizeSub_eq_setOf_realize`,
  `FirstOrder.Language.BoundedFormula.bvRealize_eq_setOf_realize`,
  `FirstOrder.Language.BoundedFormula.bvRealizeSub_eq_bvRealize`,
  `FirstOrder.Language.Formula.bvModelsSub_const_iff`,
  `FirstOrder.Language.Sentence.bvModelsSub_iff`,
  `FirstOrder.Language.Theory.bvModelsSub_iff`,
  `FirstOrder.Language.Sentence.bvModels_iff`,
  `FirstOrder.Language.Theory.bvModels_iff`.
- `FirstOrder.Language.BoundedFormula.exists_fefermanVaught_determining`,
  `FirstOrder.Language.Formula.exists_fefermanVaught_determining`,
  `FirstOrder.Language.Sentence.exists_fefermanVaught_determining`,
  `FirstOrder.Language.BoundedFormula.fefermanVaught`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure

/-! ### 1. Positive Horn Fragment and Coordinatewise Product Equivalence -/

namespace BoundedFormula

section PositiveHorn

variable {L L' : Language} {α β : Type*} {l m n : ℕ}

/-- A bounded `L`-formula is *positive Horn* if it belongs to the smallest family across all bound
arities containing atomic formulas and closed under binary conjunction `⊓`, existential
quantification `ex`, and universal quantification `all`. -/
inductive IsPositiveHorn {L : Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Every atomic bounded formula is positive Horn. -/
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : IsPositiveHorn φ
  /-- Positive Horn formulas are closed under binary conjunction `⊓`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsPositiveHorn φ) (hψ : IsPositiveHorn ψ) : IsPositiveHorn (φ ⊓ ψ)
  /-- Positive Horn formulas are closed under existential quantification `ex`. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsPositiveHorn φ) : IsPositiveHorn φ.ex
  /-- Positive Horn formulas are closed under universal quantification `all`. -/
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsPositiveHorn φ) : IsPositiveHorn φ.all

/-- Every atomic bounded formula is positive Horn. -/
theorem IsAtomic.isPositiveHorn {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : φ.IsPositiveHorn :=
  .of_isAtomic h

/-- Every positive Horn bounded formula is strict Horn. -/
theorem IsPositiveHorn.isStrictHorn {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveHorn) :
    φ.IsStrictHorn :=
  IsPositiveHorn.recOn hφ (fun h ↦ .of_isAtomic h) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂)
    (fun _ ih ↦ ih.ex) fun _ ih ↦ ih.all

/-- Every positive Horn bounded formula is positive. -/
theorem IsPositiveHorn.isPositive {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveHorn) :
    φ.IsPositive :=
  IsPositiveHorn.recOn hφ (fun h ↦ .of_isAtomic h) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂)
    (fun _ ih ↦ ih.ex) fun _ ih ↦ ih.all

/-- Every positive Horn bounded formula is Horn. -/
theorem IsPositiveHorn.isHorn {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveHorn) : φ.IsHorn :=
  hφ.isStrictHorn.isHorn

/-- Positive Horn formulas are closed under free-variable relabeling. -/
theorem IsPositiveHorn.relabel {k : ℕ} {φ : L.BoundedFormula α k} (hφ : φ.IsPositiveHorn)
    (g : α → β ⊕ Fin m) : (φ.relabel g).IsPositiveHorn :=
  IsPositiveHorn.recOn hφ (fun h ↦ .of_isAtomic (h.relabel g)) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂)
    (fun _ ih ↦ by rw [relabel_ex]; exact ih.ex) fun _ ih ↦ by rw [relabel_all]; exact ih.all

/-- Positive Horn formulas are closed under bound-slot weakening `BoundedFormula.castLE`. -/
theorem IsPositiveHorn.castLE {φ : L.BoundedFormula α l} (hφ : φ.IsPositiveHorn) :
    ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsPositiveHorn :=
  IsPositiveHorn.recOn
    (motive := @fun l φ _ ↦ ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsPositiveHorn) hφ
    (fun ha ↦ .of_isAtomic ha.castLE) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂)
    (fun _ ih ↦ ih.ex) fun _ ih ↦ ih.all

/-- Positive Horn formulas are closed under bound-slot lifting `BoundedFormula.liftAt`. -/
theorem IsPositiveHorn.liftAt {k : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveHorn) :
    (φ.liftAt k m).IsPositiveHorn :=
  IsPositiveHorn.recOn hφ (fun ha ↦ .of_isAtomic ha.liftAt) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂)
    (fun _ ih ↦ ih.castLE.ex) fun _ ih ↦ ih.castLE.all

/-- Positive Horn formulas are closed under free-variable term substitution. -/
theorem IsPositiveHorn.subst {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveHorn)
    (tf : α → L.Term β) : (φ.subst tf).IsPositiveHorn :=
  IsPositiveHorn.recOn hφ (fun ha ↦ .of_isAtomic (isAtomic_subst_iff.mpr ha))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ ih ↦ ih.ex) fun _ ih ↦ ih.all

/-- Positive Horn formulas are closed under translation along a language homomorphism. -/
theorem IsPositiveHorn.onBoundedFormula {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveHorn)
    (ϕ : L →ᴸ L') : (ϕ.onBoundedFormula φ).IsPositiveHorn :=
  IsPositiveHorn.recOn hφ (fun ha ↦ .of_isAtomic (ha.onBoundedFormula ϕ))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ ih ↦ ih.ex) fun _ ih ↦ ih.all

/-- Iterated existential closure of a positive Horn bounded formula is positive Horn. -/
theorem IsPositiveHorn.exs {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveHorn) :
    φ.exs.IsPositiveHorn := by
  induction n with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.ex

/-- Iterated universal closure of a positive Horn bounded formula is positive Horn. -/
theorem IsPositiveHorn.alls {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveHorn) :
    φ.alls.IsPositiveHorn := by
  induction n with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.all

private lemma proj_surjective {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] (i : ι) : Function.Surjective (Hom.proj L M i) := by
  classical
  intro y
  refine ⟨fun j ↦ if h : j = i then h ▸ y else Classical.arbitrary (M j), ?_⟩
  simp

/-- Pointwise direct-product equivalence for positive Horn bounded formulas: over any family of
nonempty `L`-structures `M i`, a positive Horn bounded formula holds in `∀ i, M i` if and only if
it holds in every factor `M i`. -/
theorem IsPositiveHorn.realize_pi_iff {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveHorn)
    {v : α → ∀ i, M i} {xs : Fin n → ∀ i, M i} :
    φ.Realize v xs ↔ ∀ i, φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i) :=
  ⟨fun h i ↦ hφ.isPositive.realize_hom_of_surjective (proj_surjective i) h,
    fun h ↦ hφ.isStrictHorn.realize_pi h⟩

/-- Pointwise direct-power equivalence for positive Horn bounded formulas: over any nonempty
`L`-structure `A` and arbitrary index type `I`, a positive Horn bounded formula holds in the direct
power `I → A` if and only if it holds at every coordinate `i : I`. -/
theorem IsPositiveHorn.realize_power_iff {I A : Type*} [L.Structure A] [Nonempty A]
    {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveHorn)
    {v : α → I → A} {xs : Fin n → I → A} :
    φ.Realize v xs ↔ ∀ i : I, φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i) :=
  hφ.realize_pi_iff

end PositiveHorn

end BoundedFormula

section SentencePositiveHorn

variable {L : Language}

/-- Pointwise direct-product equivalence for positive Horn sentences: over any family of nonempty
`L`-structures `M i`, a positive Horn sentence holds in `∀ i, M i` if and only if it holds in every
factor `M i`. -/
theorem Sentence.IsPositiveHorn.realize_pi_iff {ι : Type*} {M : ι → Type*}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] {φ : L.Sentence} (hφ : φ.IsPositiveHorn) :
    (∀ i, M i) ⊨ φ ↔ ∀ i, M i ⊨ φ := by
  simp only [Sentence.Realize, Formula.Realize]
  rw [hφ.realize_pi_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Unique.eq_default (fun a : Empty ↦ (default : Empty → ∀ j, M j) a i),
    Unique.eq_default (fun k : Fin 0 ↦ (default : Fin 0 → ∀ j, M j) k i)]

/-- Pointwise direct-power equivalence for positive Horn sentences: over any nonempty `L`-structure
`A` and nonempty index type `I`, a positive Horn sentence holds in the direct power `I → A` if and
only if it holds in `A`. -/
theorem Sentence.IsPositiveHorn.realize_power_iff {I A : Type*} [L.Structure A] [Nonempty A]
    [Nonempty I] {φ : L.Sentence} (hφ : φ.IsPositiveHorn) :
    (I → A) ⊨ φ ↔ A ⊨ φ := by
  rw [Sentence.IsPositiveHorn.realize_pi_iff hφ, forall_const]

end SentencePositiveHorn

/-! ### 2. Boolean-Valued Semantics of Direct Powers (`Set I`) -/

section BooleanValuedDirectPower

variable {L : Language} {I A : Type*} [L.Structure A] {α : Type*}

namespace BoundedFormula

/-- Boolean-valued truth set `⟦φ⟧_N(v, xs) ⊆ I` of a bounded `L`-formula in a subdomain
`N : Set (I → A)` of the direct power `I → A`, with quantifiers ranging over `N`. -/
def bvRealizeSub (N : Set (I → A)) :
    ∀ {n : ℕ}, L.BoundedFormula α n → (α → I → A) → (Fin n → I → A) → Set I
  | _, falsum, _, _ => ∅
  | _, equal t₁ t₂, v, xs =>
      {i : I | t₁.realize (Sum.elim (fun a ↦ v a i) (fun k ↦ xs k i)) =
        t₂.realize (Sum.elim (fun a ↦ v a i) (fun k ↦ xs k i))}
  | _, rel R ts, v, xs =>
      {i : I | RelMap R fun j ↦ (ts j).realize (Sum.elim (fun a ↦ v a i) (fun k ↦ xs k i))}
  | _, imp φ₁ φ₂, v, xs => (bvRealizeSub N φ₁ v xs)ᶜ ∪ bvRealizeSub N φ₂ v xs
  | _, all ψ, v, xs => ⋂ u : N, bvRealizeSub N ψ v (Fin.snoc xs u.1)

/-- Definitional unfolding of `bvRealizeSub` on `⊥`. -/
theorem bvRealizeSub_falsum_def (N : Set (I → A)) {n : ℕ} (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N (falsum : L.BoundedFormula α n) v xs = ∅ := rfl

@[simp, grind =]
theorem bvRealizeSub_bot (N : Set (I → A)) {n : ℕ} (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N (⊥ : L.BoundedFormula α n) v xs = ∅ := rfl

@[simp, grind =]
theorem bvRealizeSub_bdEqual (N : Set (I → A)) {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n))
    (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N (t₁.bdEqual t₂) v xs =
      {i : I | t₁.realize (Sum.elim (fun a ↦ v a i) (fun k ↦ xs k i)) =
        t₂.realize (Sum.elim (fun a ↦ v a i) (fun k ↦ xs k i))} := rfl

@[simp, grind =]
theorem bvRealizeSub_rel (N : Set (I → A)) {n k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N (BoundedFormula.rel R ts) v xs =
      {i : I | RelMap R fun j ↦ (ts j).realize (Sum.elim (fun a ↦ v a i) (fun k ↦ xs k i))} := rfl

@[simp, grind =]
theorem bvRealizeSub_imp (N : Set (I → A)) {n : ℕ} (φ₁ φ₂ : L.BoundedFormula α n)
    (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N (φ₁.imp φ₂) v xs = (bvRealizeSub N φ₁ v xs)ᶜ ∪ bvRealizeSub N φ₂ v xs := rfl

@[simp, grind =]
theorem bvRealizeSub_all (N : Set (I → A)) {n : ℕ} (ψ : L.BoundedFormula α (n + 1))
    (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N ψ.all v xs = ⋂ u : N, bvRealizeSub N ψ v (Fin.snoc xs u.1) := rfl

@[simp, grind =]
theorem bvRealizeSub_not (N : Set (I → A)) {n : ℕ} (φ : L.BoundedFormula α n)
    (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N φ.not v xs = (bvRealizeSub N φ v xs)ᶜ := by
  change (bvRealizeSub N φ v xs)ᶜ ∪ ∅ = (bvRealizeSub N φ v xs)ᶜ
  exact Set.union_empty _

@[simp, grind =]
theorem bvRealizeSub_top (N : Set (I → A)) {n : ℕ} (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N (⊤ : L.BoundedFormula α n) v xs = Set.univ := by
  change (bvRealizeSub N (⊥ : L.BoundedFormula α n) v xs)ᶜ ∪ ∅ = Set.univ
  simp

@[simp, grind =]
theorem bvRealizeSub_inf (N : Set (I → A)) {n : ℕ} (φ₁ φ₂ : L.BoundedFormula α n)
    (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N (φ₁ ⊓ φ₂) v xs = bvRealizeSub N φ₁ v xs ∩ bvRealizeSub N φ₂ v xs := by
  change ((bvRealizeSub N φ₁ v xs)ᶜ ∪ ((bvRealizeSub N φ₂ v xs)ᶜ ∪ ∅))ᶜ ∪ ∅ = _
  simp

@[simp, grind =]
theorem bvRealizeSub_sup (N : Set (I → A)) {n : ℕ} (φ₁ φ₂ : L.BoundedFormula α n)
    (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N (φ₁ ⊔ φ₂) v xs = bvRealizeSub N φ₁ v xs ∪ bvRealizeSub N φ₂ v xs := by
  change ((bvRealizeSub N φ₁ v xs)ᶜ ∪ ∅)ᶜ ∪ bvRealizeSub N φ₂ v xs = _
  simp

@[simp, grind =]
theorem bvRealizeSub_iff (N : Set (I → A)) {n : ℕ} (φ₁ φ₂ : L.BoundedFormula α n)
    (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N (φ₁.iff φ₂) v xs =
      ((bvRealizeSub N φ₁ v xs)ᶜ ∪ bvRealizeSub N φ₂ v xs) ∩
        ((bvRealizeSub N φ₂ v xs)ᶜ ∪ bvRealizeSub N φ₁ v xs) := by
  rw [BoundedFormula.iff, bvRealizeSub_inf, bvRealizeSub_imp, bvRealizeSub_imp]

@[simp, grind =]
theorem bvRealizeSub_ex (N : Set (I → A)) {n : ℕ} (ψ : L.BoundedFormula α (n + 1))
    (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N ψ.ex v xs = ⋃ u : N, bvRealizeSub N ψ v (Fin.snoc xs u.1) := by
  rw [BoundedFormula.ex, bvRealizeSub_not, bvRealizeSub_all]
  simp_rw [bvRealizeSub_not, Set.compl_iInter, compl_compl]

/-- Full Boolean-valued truth set `⟦φ⟧(v, xs) ⊆ I` of a bounded `L`-formula in the full direct
power `I → A`. -/
def bvRealize {n : ℕ} (φ : L.BoundedFormula α n) (v : α → I → A) (xs : Fin n → I → A) : Set I :=
  bvRealizeSub Set.univ φ v xs

/-- Definitional unfolding of `BoundedFormula.bvRealize`. -/
theorem bvRealize_def {n : ℕ} (φ : L.BoundedFormula α n) (v : α → I → A) (xs : Fin n → I → A) :
    φ.bvRealize v xs = bvRealizeSub Set.univ φ v xs := rfl

private lemma snoc_apply_i {n : ℕ} (xs : Fin n → I → A) (u : I → A) (i : I) :
    (fun k ↦ (Fin.snoc xs u : Fin (n + 1) → I → A) k i) = Fin.snoc (fun k ↦ xs k i) (u i) :=
  funext (Fin.lastCases (by simp) fun k ↦ by simp)

/-- Fundamental pointwise evaluation lemma for Boolean-valued direct-power semantics: whenever the
subdomain `N : Set (I → A)` contains all constant functions `Function.const I a`, the Boolean truth
set `bvRealizeSub N φ v xs` coincides with `{i : I | φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i)}`.
-/
theorem bvRealizeSub_eq_setOf_realize {N : Set (I → A)}
    (hconst : Set.range (Function.const I) ⊆ N) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → I → A) (xs : Fin n → I → A),
      bvRealizeSub N φ v xs = {i : I | φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i)}
  | _, falsum, _, _ => by
      ext i
      rfl
  | _, equal t₁ t₂, v, xs => by
      ext i
      rfl
  | _, rel R ts, v, xs => by
      ext i
      rfl
  | _, imp φ₁ φ₂, v, xs => by
      rw [bvRealizeSub_imp, bvRealizeSub_eq_setOf_realize hconst φ₁,
        bvRealizeSub_eq_setOf_realize hconst φ₂]
      ext i
      simp [imp_iff_not_or]
  | _, all ψ, v, xs => by
      rw [bvRealizeSub_all]
      ext i
      simp only [Set.mem_iInter, bvRealizeSub_eq_setOf_realize hconst ψ, Set.mem_ofPred_eq,
        realize_all]
      refine ⟨fun h a ↦ ?_, fun h u ↦ ?_⟩
      · have hu : Function.const I a ∈ N := hconst ⟨a, rfl⟩
        simpa only [snoc_apply_i, Function.const_apply] using h ⟨Function.const I a, hu⟩
      · simpa only [snoc_apply_i] using h (u.1 i)

/-- In the full direct power `I → A`, the Boolean truth set `φ.bvRealize v xs` equals the set of
coordinates `i : I` at which `φ` holds pointwise. -/
theorem bvRealize_eq_setOf_realize {n : ℕ} (φ : L.BoundedFormula α n)
    (v : α → I → A) (xs : Fin n → I → A) :
    φ.bvRealize v xs = {i : I | φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i)} :=
  bvRealizeSub_eq_setOf_realize (Set.subset_univ _) φ v xs

/-- Whenever `N : Set (I → A)` contains all constant functions, the subdomain Boolean truth set
`bvRealizeSub N φ v xs` coincides with the full Boolean truth set `φ.bvRealize v xs`. -/
theorem bvRealizeSub_eq_bvRealize {N : Set (I → A)}
    (hconst : Set.range (Function.const I) ⊆ N) {n : ℕ} (φ : L.BoundedFormula α n)
    (v : α → I → A) (xs : Fin n → I → A) :
    bvRealizeSub N φ v xs = φ.bvRealize v xs := by
  rw [bvRealizeSub_eq_setOf_realize hconst, bvRealize_eq_setOf_realize]

end BoundedFormula

namespace Formula

/-- Boolean-valued truth set of an `L`-formula in a subdomain `N : Set (I → A)` of `I → A`. -/
def bvRealizeSub (N : Set (I → A)) (φ : L.Formula α) (v : α → I → A) : Set I :=
  BoundedFormula.bvRealizeSub N φ v default

/-- Definitional unfolding of `Formula.bvRealizeSub`. -/
theorem bvRealizeSub_def (N : Set (I → A)) (φ : L.Formula α) (v : α → I → A) :
    φ.bvRealizeSub N v = BoundedFormula.bvRealizeSub N φ v default := rfl

/-- Boolean-valued truth set of an `L`-formula in the full direct power `I → A`. -/
def bvRealize (φ : L.Formula α) (v : α → I → A) : Set I :=
  BoundedFormula.bvRealize φ v default

/-- Definitional unfolding of `Formula.bvRealize`. -/
theorem bvRealize_def (φ : L.Formula α) (v : α → I → A) :
    φ.bvRealize v = BoundedFormula.bvRealize φ v default := rfl

/-- Boolean-valued validity of an `L`-formula at `v` in a subdomain `N : Set (I → A)` of `I → A`:
its truth set is all of `I`. -/
def bvModelsSub (N : Set (I → A)) (φ : L.Formula α) (v : α → I → A) : Prop :=
  φ.bvRealizeSub N v = Set.univ

/-- Definitional unfolding of `Formula.bvModelsSub`. -/
@[simp, grind =]
theorem bvModelsSub_iff (N : Set (I → A)) (φ : L.Formula α) (v : α → I → A) :
    φ.bvModelsSub N v ↔ φ.bvRealizeSub N v = Set.univ := Iff.rfl

/-- Boolean-valued validity of an `L`-formula at `v` in the full direct power `I → A`. -/
def bvModels (φ : L.Formula α) (v : α → I → A) : Prop :=
  φ.bvRealize v = Set.univ

/-- Definitional unfolding of `Formula.bvModels`. -/
@[simp, grind =]
theorem bvModels_iff (φ : L.Formula α) (v : α → I → A) :
    φ.bvModels v ↔ φ.bvRealize v = Set.univ := Iff.rfl

/-- Pointwise evaluation of `Formula.bvRealizeSub` when `N` contains all constant functions. -/
theorem bvRealizeSub_eq_setOf_realize {N : Set (I → A)}
    (hconst : Set.range (Function.const I) ⊆ N) (φ : L.Formula α) (v : α → I → A) :
    φ.bvRealizeSub N v = {i : I | φ.Realize fun a ↦ v a i} := by
  rw [bvRealizeSub_def, BoundedFormula.bvRealizeSub_eq_setOf_realize hconst]
  ext i
  simp only [Set.mem_ofPred_eq, Formula.Realize,
    Unique.eq_default (fun k : Fin 0 ↦ (default : Fin 0 → I → A) k i)]

/-- Diagonal embedding transfer for formulas: over a nonempty index set `I` and a subdomain `N`
containing all constant functions, a formula `φ` is Boolean-valid in `N` at the constant valuation
`fun a _ ↦ v a` if and only if `φ.Realize v` holds in `A`. -/
theorem bvModelsSub_const_iff [Nonempty I] {N : Set (I → A)}
    (hconst : Set.range (Function.const I) ⊆ N) (φ : L.Formula α) (v : α → A) :
    φ.bvModelsSub N (fun a _ ↦ v a) ↔ φ.Realize v := by
  rw [bvModelsSub_iff, bvRealizeSub_eq_setOf_realize hconst, Set.eq_univ_iff_forall]
  exact forall_const I

/-- Diagonal embedding transfer for formulas in the full direct power `I → A` over a nonempty index
set `I`. -/
theorem bvModels_const_iff (I : Type*) [Nonempty I] (φ : L.Formula α) (v : α → A) :
    φ.bvModels (fun a (_ : I) ↦ v a) ↔ φ.Realize v :=
  bvModelsSub_const_iff (Set.subset_univ _) φ v

end Formula

end BooleanValuedDirectPower

namespace Sentence

section Subdomain

variable {L : Language} {I A : Type*} [L.Structure A]

/-- Boolean-valued truth set of an `L`-sentence in a subdomain `N : Set (I → A)` of `I → A`. -/
def bvRealizeSub (N : Set (I → A)) (φ : L.Sentence) : Set I :=
  Formula.bvRealizeSub N φ default

/-- Definitional unfolding of `Sentence.bvRealizeSub`. -/
theorem bvRealizeSub_def (N : Set (I → A)) (φ : L.Sentence) :
    φ.bvRealizeSub N = Formula.bvRealizeSub N φ default := rfl

/-- Boolean-valued satisfaction of an `L`-sentence in a subdomain `N : Set (I → A)` of `I → A`. -/
def bvModelsSub (N : Set (I → A)) (φ : L.Sentence) : Prop :=
  φ.bvRealizeSub N = Set.univ

/-- Definitional unfolding of `Sentence.bvModelsSub`. -/
theorem bvModelsSub_def (N : Set (I → A)) (φ : L.Sentence) :
    φ.bvModelsSub N ↔ φ.bvRealizeSub N = Set.univ := Iff.rfl

/-- Sentence transfer for Boolean-valued direct-power semantics: over a nonempty index set `I` and
a subdomain `N` containing all constant functions, `φ` is Boolean-satisfied in `N` if and only if
`A ⊨ φ`. -/
theorem bvModelsSub_iff [Nonempty I] {N : Set (I → A)}
    (hconst : Set.range (Function.const I) ⊆ N) (φ : L.Sentence) :
    φ.bvModelsSub N ↔ A ⊨ φ := by
  have hdef : (default : Empty → I → A) = fun a _ ↦ (default : Empty → A) a :=
    funext fun a ↦ a.elim
  rw [bvModelsSub_def, bvRealizeSub_def, Sentence.Realize, hdef]
  exact Formula.bvModelsSub_const_iff hconst φ default

end Subdomain

section Full

variable {L : Language}

/-- Boolean-valued truth set of an `L`-sentence in the full direct power `I → A`. -/
def bvRealize (I A : Type*) [L.Structure A] (φ : L.Sentence) : Set I :=
  Formula.bvRealize (I := I) (A := A) φ default

/-- Definitional unfolding of `Sentence.bvRealize`. -/
theorem bvRealize_def (I A : Type*) [L.Structure A] (φ : L.Sentence) :
    φ.bvRealize I A = Formula.bvRealize (I := I) (A := A) φ default := rfl

/-- Boolean-valued satisfaction of an `L`-sentence in the full direct power `I → A`. -/
def bvModels (I A : Type*) [L.Structure A] (φ : L.Sentence) : Prop :=
  φ.bvRealize I A = Set.univ

/-- Definitional unfolding of `Sentence.bvModels`. -/
theorem bvModels_def (I A : Type*) [L.Structure A] (φ : L.Sentence) :
    φ.bvModels I A ↔ φ.bvRealize I A = Set.univ := Iff.rfl

/-- Sentence transfer for full Boolean-valued direct-power semantics over a nonempty index set `I`.
-/
theorem bvModels_iff {I A : Type*} [L.Structure A] [Nonempty I] (φ : L.Sentence) :
    φ.bvModels I A ↔ A ⊨ φ :=
  bvModelsSub_iff (Set.subset_univ _) φ

end Full

end Sentence

namespace Theory

section Subdomain

variable {L : Language} {I A : Type*} [L.Structure A]

/-- Boolean-valued satisfaction of an `L`-theory in a subdomain `N : Set (I → A)` of `I → A`. -/
def bvModelsSub (N : Set (I → A)) (T : L.Theory) : Prop :=
  ∀ φ ∈ T, φ.bvModelsSub N

/-- Definitional unfolding of `Theory.bvModelsSub`. -/
theorem bvModelsSub_def (N : Set (I → A)) (T : L.Theory) :
    T.bvModelsSub N ↔ ∀ φ ∈ T, φ.bvModelsSub N := Iff.rfl

/-- Theory transfer for Boolean-valued direct-power semantics: over a nonempty index set `I` and
a subdomain `N` containing all constant functions, `T` is Boolean-satisfied in `N` if and only if
`A ⊨ T`. -/
theorem bvModelsSub_iff [Nonempty I] {N : Set (I → A)}
    (hconst : Set.range (Function.const I) ⊆ N) (T : L.Theory) :
    T.bvModelsSub N ↔ A ⊨ T := by
  rw [bvModelsSub_def, Theory.model_iff]
  exact forall₂_congr fun φ _ ↦ Sentence.bvModelsSub_iff hconst φ

end Subdomain

section Full

variable {L : Language}

/-- Boolean-valued satisfaction of an `L`-theory in the full direct power `I → A`. -/
def bvModels (I A : Type*) [L.Structure A] (T : L.Theory) : Prop :=
  ∀ φ ∈ T, φ.bvModels I A

/-- Definitional unfolding of `Theory.bvModels`. -/
theorem bvModels_def (I A : Type*) [L.Structure A] (T : L.Theory) :
    T.bvModels I A ↔ ∀ φ ∈ T, φ.bvModels I A := Iff.rfl

/-- Theory transfer for full Boolean-valued direct-power semantics over a nonempty index set `I`. -/
theorem bvModels_iff {I A : Type*} [L.Structure A] [Nonempty I] (T : L.Theory) :
    T.bvModels I A ↔ A ⊨ T :=
  bvModelsSub_iff (Set.subset_univ _) T

end Full

end Theory

/-! ### 3. Feferman–Vaught Theorem for Direct Products -/

section FefermanVaught

variable {L : Language}

namespace BoundedFormula

private noncomputable def fvAtomEquiv {α : Type*} {m n : ℕ}
    (θ : Fin m → L.BoundedFormula α (n + 1)) (s : Fin m → Bool) :
    L.BoundedFormula α (n + 1) :=
  BoundedFormula.iInf fun j : Fin m ↦ if s j then θ j else (θ j).not

private lemma realize_fvAtomEquiv {M : Type*} [L.Structure M] {α : Type*} {m n : ℕ}
    (θ : Fin m → L.BoundedFormula α (n + 1)) (s : Fin m → Bool) (v : α → M)
    (xs : Fin (n + 1) → M) :
    (fvAtomEquiv θ s).Realize v xs ↔ ∀ j : Fin m, (θ j).Realize v xs ↔ s j = true := by
  simp only [fvAtomEquiv, BoundedFormula.realize_iInf]
  refine forall_congr' fun j ↦ ?_
  cases h : s j <;> simp

private lemma snoc_eval_i {ι : Type*} {M : ι → Type*} {n : ℕ} (xs : Fin n → ∀ i, M i)
    (a : ∀ i, M i) (i : ι) :
    (fun r ↦ (Fin.snoc xs a : Fin (n + 1) → ∀ j, M j) r i) = Fin.snoc (fun r ↦ xs r i) (a i) :=
  funext (Fin.lastCases (by simp) fun r ↦ by simp)

private lemma fv_all_step.{u, v, uα, uι, w₁, w₂} {L : Language.{u, v}} {α : Type uα} {n m : ℕ}
    {ψ : L.BoundedFormula α (n + 1)} {θ : Fin m → L.BoundedFormula α (n + 1)}
    (hψ : ∀ {ι : Type uι} {M₁ : ι → Type w₁} {M₂ : ι → Type w₂}
      [∀ i, L.Structure (M₁ i)] [∀ i, L.Structure (M₂ i)]
      (v₁ : α → ∀ i, M₁ i) (xs₁ : Fin (n + 1) → ∀ i, M₁ i)
      (v₂ : α → ∀ i, M₂ i) (xs₂ : Fin (n + 1) → ∀ i, M₂ i),
      (∀ j : Fin m,
        {i : ι | (θ j).Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i)} =
          {i : ι | (θ j).Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i)}) →
      (ψ.Realize v₁ xs₁ ↔ ψ.Realize v₂ xs₂))
    (e : Fin (Fintype.card (Fin m → Bool)) ≃ (Fin m → Bool))
    {ι : Type uι} {N₁ : ι → Type w₁} {N₂ : ι → Type w₂}
    [∀ i, L.Structure (N₁ i)] [∀ i, L.Structure (N₂ i)]
    (w₁ : α → ∀ i, N₁ i) (ys₁ : Fin n → ∀ i, N₁ i)
    (w₂ : α → ∀ i, N₂ i) (ys₂ : Fin n → ∀ i, N₂ i)
    (heq : ∀ k : Fin (Fintype.card (Fin m → Bool)),
      {i : ι | (fvAtomEquiv θ (e k)).ex.Realize (fun a ↦ w₁ a i) (fun r ↦ ys₁ r i)} =
        {i : ι | (fvAtomEquiv θ (e k)).ex.Realize (fun a ↦ w₂ a i) (fun r ↦ ys₂ r i)})
    (h1 : ψ.all.Realize w₁ ys₁) : ψ.all.Realize w₂ ys₂ := by
  classical
  rw [realize_all] at h1 ⊢
  intro a₂
  have hex : ∀ i : ι, ∃ b : N₁ i, ∀ j : Fin m,
      (θ j).Realize (fun a ↦ w₁ a i) (Fin.snoc (fun r ↦ ys₁ r i) b) ↔
        (θ j).Realize (fun a ↦ w₂ a i) (Fin.snoc (fun r ↦ ys₂ r i) (a₂ i)) := by
    intro i
    let s : Fin m → Bool :=
      fun j ↦ decide ((θ j).Realize (fun a ↦ w₂ a i) (Fin.snoc (fun r ↦ ys₂ r i) (a₂ i)))
    have hi₂ : i ∈ {i : ι | (fvAtomEquiv θ (e (e.symm s))).ex.Realize
        (fun a ↦ w₂ a i) (fun r ↦ ys₂ r i)} := by
      simp only [Set.mem_ofPred_eq, e.apply_symm_apply, realize_ex, realize_fvAtomEquiv]
      refine ⟨a₂ i, fun j ↦ ?_⟩
      simp [s]
    have hi₁ : i ∈ {i : ι | (fvAtomEquiv θ (e (e.symm s))).ex.Realize
        (fun a ↦ w₁ a i) (fun r ↦ ys₁ r i)} := by
      rw [heq (e.symm s)]; exact hi₂
    simp only [Set.mem_ofPred_eq, e.apply_symm_apply, realize_ex, realize_fvAtomEquiv] at hi₁
    obtain ⟨b, hb⟩ := hi₁
    refine ⟨b, fun j ↦ ?_⟩
    rw [hb j]
    simp [s]
  choose a₁ ha₁ using hex
  have hsets : ∀ j : Fin m,
      {i : ι | (θ j).Realize (fun a ↦ w₁ a i)
          (fun r ↦ (Fin.snoc ys₁ a₁ : Fin (n + 1) → ∀ i, N₁ i) r i)} =
        {i : ι | (θ j).Realize (fun a ↦ w₂ a i)
          (fun r ↦ (Fin.snoc ys₂ a₂ : Fin (n + 1) → ∀ i, N₂ i) r i)} := by
    intro j
    ext i
    simp only [Set.mem_ofPred_eq, snoc_eval_i]
    exact ha₁ i j
  exact (hψ w₁ (Fin.snoc ys₁ a₁) w₂ (Fin.snoc ys₂ a₂) hsets).mp (h1 a₁)

/-- **Feferman–Vaught determining-sequence theorem for direct products**: for every bounded
`L`-formula `φ : L.BoundedFormula α n`, there exist a finite length `m : ℕ` and determining
bounded formulas `θ : Fin m → L.BoundedFormula α n` such that for any index type `ι`, any two
`ι`-indexed families of `L`-structures `M₁, M₂`, and any valuations `(v₁, xs₁)` and `(v₂, xs₂)` into
`∀ i, M₁ i` and `∀ i, M₂ i`, equality of the `m` coordinatewise truth sets
`{i | (θ j).Realize v₁_i xs₁_i} = {i | (θ j).Realize v₂_i xs₂_i}` implies
`φ.Realize v₁ xs₁ ↔ φ.Realize v₂ xs₂`. -/
theorem exists_fefermanVaught_determining.{u, v, uα, uι, w₁, w₂} {L : Language.{u, v}}
    {α : Type uα} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      ∃ (m : ℕ) (θ : Fin m → L.BoundedFormula α n),
        ∀ {ι : Type uι} {M₁ : ι → Type w₁} {M₂ : ι → Type w₂}
          [∀ i, L.Structure (M₁ i)] [∀ i, L.Structure (M₂ i)]
          (v₁ : α → ∀ i, M₁ i) (xs₁ : Fin n → ∀ i, M₁ i)
          (v₂ : α → ∀ i, M₂ i) (xs₂ : Fin n → ∀ i, M₂ i),
          (∀ j : Fin m,
            {i : ι | (θ j).Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i)} =
              {i : ι | (θ j).Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i)}) →
          (φ.Realize v₁ xs₁ ↔ φ.Realize v₂ xs₂)
  | _, falsum => ⟨0, Fin.elim0, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | _, equal t₁ t₂ =>
      ⟨1, ![t₁.bdEqual t₂], fun v₁ xs₁ v₂ xs₂ h ↦ by
        have h0 := h 0
        simp only [Matrix.cons_val_zero, Set.ext_iff, Set.mem_ofPred_eq] at h0
        change (t₁.bdEqual t₂).Realize v₁ xs₁ ↔ (t₁.bdEqual t₂).Realize v₂ xs₂
        rw [(BoundedFormula.IsAtomic.equal t₁ t₂).realize_pi,
          (BoundedFormula.IsAtomic.equal t₁ t₂).realize_pi]
        exact forall_congr' h0⟩
  | _, rel R ts =>
      ⟨1, ![BoundedFormula.rel R ts], fun v₁ xs₁ v₂ xs₂ h ↦ by
        have h0 := h 0
        simp only [Matrix.cons_val_zero, Set.ext_iff, Set.mem_ofPred_eq] at h0
        change (R.boundedFormula ts).Realize v₁ xs₁ ↔ (R.boundedFormula ts).Realize v₂ xs₂
        rw [(BoundedFormula.IsAtomic.rel R ts).realize_pi,
          (BoundedFormula.IsAtomic.rel R ts).realize_pi]
        exact forall_congr' h0⟩
  | _, imp φ₁ φ₂ => by
      obtain ⟨m₁, θ₁, h₁⟩ := exists_fefermanVaught_determining φ₁
      obtain ⟨m₂, θ₂, h₂⟩ := exists_fefermanVaught_determining φ₂
      refine ⟨m₁ + m₂, Fin.append θ₁ θ₂, fun v₁ xs₁ v₂ xs₂ h ↦ ?_⟩
      have hθ₁ : ∀ j : Fin m₁,
          {i | (θ₁ j).Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i)} =
            {i | (θ₁ j).Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i)} := fun j ↦ by
        simpa only [Fin.append_left] using h (Fin.castAdd m₂ j)
      have hθ₂ : ∀ j : Fin m₂,
          {i | (θ₂ j).Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i)} =
            {i | (θ₂ j).Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i)} := fun j ↦ by
        simpa only [Fin.append_right] using h (Fin.natAdd m₁ j)
      rw [realize_imp, realize_imp]
      exact imp_congr (h₁ v₁ xs₁ v₂ xs₂ hθ₁) (h₂ v₁ xs₁ v₂ xs₂ hθ₂)
  | _, all ψ => by
      obtain ⟨m, θ, hψ⟩ := exists_fefermanVaught_determining ψ
      let e : Fin (Fintype.card (Fin m → Bool)) ≃ (Fin m → Bool) := (Fintype.equivFin _).symm
      refine ⟨Fintype.card (Fin m → Bool), fun k ↦ (fvAtomEquiv θ (e k)).ex,
        fun v₁ xs₁ v₂ xs₂ h ↦
          ⟨fv_all_step hψ e v₁ xs₁ v₂ xs₂ h,
            fv_all_step (fun v₂' xs₂' v₁' xs₁' hs ↦ (hψ v₁' xs₁' v₂' xs₂' fun j ↦ (hs j).symm).symm)
              e v₂ xs₂ v₁ xs₁ fun k ↦ (h k).symm⟩⟩

/-- **Feferman–Vaught theorem in explicit Boolean-predicate form** (fixed universe level `w` for
factor structures): for every bounded formula `φ : L.BoundedFormula α n` and index type `ι`, there
exist finitely many determining formulas `θ : Fin m → L.BoundedFormula α n` and a Boolean predicate
`P : (Fin m → Set ι) → Prop` such that for every family `M : ι → Type w` of `L`-structures and all
valuations `v, xs`, `φ` holds in `∀ i, M i` if and only if `P` holds of the tuple of coordinatewise
truth sets `fun j ↦ {i : ι | (θ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i)}`. -/
theorem fefermanVaught.{u, v, uα, uι, w} {L : Language.{u, v}} {α : Type uα} {n : ℕ}
    (φ : L.BoundedFormula α n) (ι : Type uι) :
    ∃ (m : ℕ) (θ : Fin m → L.BoundedFormula α n) (P : (Fin m → Set ι) → Prop),
      ∀ (M : ι → Type w) [∀ i, L.Structure (M i)] (v : α → ∀ i, M i) (xs : Fin n → ∀ i, M i),
        φ.Realize v xs ↔
          P fun j ↦ {i : ι | (θ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i)} := by
  obtain ⟨m, θ, hθ⟩ := exists_fefermanVaught_determining φ
  refine ⟨m, θ, fun S ↦ ∃ (M : ι → Type w) (_ : ∀ i, L.Structure (M i))
      (v : α → ∀ i, M i) (xs : Fin n → ∀ i, M i),
      (∀ j, {i : ι | (θ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i)} = S j) ∧
        φ.Realize v xs,
    fun M _ v xs ↦ ⟨fun hφ ↦ ⟨M, inferInstance, v, xs, fun _ ↦ rfl, hφ⟩,
      fun ⟨M', _, v', xs', hS, hφ'⟩ ↦ (hθ v' xs' v xs hS).mp hφ'⟩⟩

end BoundedFormula

/-- **Feferman–Vaught determining-sequence theorem for formulas** in direct products. -/
theorem Formula.exists_fefermanVaught_determining {α : Type*} (φ : L.Formula α) :
    ∃ (m : ℕ) (θ : Fin m → L.Formula α),
      ∀ {ι : Type*} {M₁ M₂ : ι → Type*} [∀ i, L.Structure (M₁ i)] [∀ i, L.Structure (M₂ i)]
        (v₁ : α → ∀ i, M₁ i) (v₂ : α → ∀ i, M₂ i),
        (∀ j : Fin m,
          {i : ι | (θ j).Realize fun a ↦ v₁ a i} = {i : ι | (θ j).Realize fun a ↦ v₂ a i}) →
        (φ.Realize v₁ ↔ φ.Realize v₂) := by
  obtain ⟨m, θ, hθ⟩ := BoundedFormula.exists_fefermanVaught_determining φ
  refine ⟨m, θ, fun {ι M₁ M₂} _ _ v₁ v₂ h ↦ ?_⟩
  simp only [Formula.Realize] at h ⊢
  refine hθ v₁ default v₂ default fun j ↦ ?_
  have h1 : ∀ i : ι, (fun r : Fin 0 ↦ (default : Fin 0 → ∀ k, M₁ k) r i) = default := fun _ ↦
    Unique.eq_default _
  have h2 : ∀ i : ι, (fun r : Fin 0 ↦ (default : Fin 0 → ∀ k, M₂ k) r i) = default := fun _ ↦
    Unique.eq_default _
  simpa only [h1, h2] using h j

/-- **Feferman–Vaught determining-sequence theorem for sentences** in direct products: for every
sentence `φ : L.Sentence`, there exist finitely many determining sentences `θ : Fin m → L.Sentence`
such that satisfaction of `φ` in `∀ i, M i` depends only on the truth sets
`{i | M i ⊨ θ j}`. -/
theorem Sentence.exists_fefermanVaught_determining (φ : L.Sentence) :
    ∃ (m : ℕ) (θ : Fin m → L.Sentence),
      ∀ {ι : Type*} {M₁ M₂ : ι → Type*} [∀ i, L.Structure (M₁ i)] [∀ i, L.Structure (M₂ i)],
        (∀ j : Fin m, {i : ι | M₁ i ⊨ θ j} = {i : ι | M₂ i ⊨ θ j}) →
        ((∀ i, M₁ i) ⊨ φ ↔ (∀ i, M₂ i) ⊨ φ) := by
  obtain ⟨m, θ, hθ⟩ := Formula.exists_fefermanVaught_determining φ
  refine ⟨m, θ, fun {ι M₁ M₂} _ _ h ↦ ?_⟩
  simp only [Sentence.Realize] at h ⊢
  refine hθ default default fun j ↦ ?_
  have h1 : ∀ i : ι, (fun a : Empty ↦ (default : Empty → ∀ k, M₁ k) a i) = default := fun _ ↦
    Unique.eq_default _
  have h2 : ∀ i : ι, (fun a : Empty ↦ (default : Empty → ∀ k, M₂ k) a i) = default := fun _ ↦
    Unique.eq_default _
  simpa only [h1, h2] using h j

end FefermanVaught

/-! ### 4. Nontrivial Positive and Negative Separation Witnesses -/

section SharpnessWitnesses

/-- The positive Horn sentence `∀ x, x = x` over `Language.ring`. -/
def ringForallSelfEqSentence : Language.ring.Sentence := ∀' ((&0).bdEqual &0)

/-- `ringForallSelfEqSentence` is positive Horn. -/
theorem isPositiveHorn_ringForallSelfEqSentence : ringForallSelfEqSentence.IsPositiveHorn :=
  (BoundedFormula.IsAtomic.equal _ _).isPositiveHorn.all

/-- Falsum `⊥` is not positive Horn (strictly separating `IsPositiveHorn` from `IsPositive` and
`IsHorn`). -/
theorem not_isPositiveHorn_bot {L : Language} {α : Type*} {n : ℕ} :
    ¬ (⊥ : L.BoundedFormula α n).IsPositiveHorn := by
  intro h
  cases h with
  | of_isAtomic ha => cases ha

/-- Verum `⊤` is not positive Horn (strictly separating `IsPositiveHorn` from `IsStrictHorn` and
`IsPositive`). -/
theorem not_isPositiveHorn_top {L : Language} {α : Type*} {n : ℕ} :
    ¬ (⊤ : L.BoundedFormula α n).IsPositiveHorn := by
  intro h
  cases h with
  | of_isAtomic ha => cases ha

/-- The positive disjunctive bounded formula `(&0 = 0) ⊔ (&0 = 1)` over `Language.ring`. -/
def ringZeroOrOneFormula : Language.ring.BoundedFormula Empty 1 :=
  ((&0).bdEqual 0) ⊔ ((&0).bdEqual 1)

/-- `ringZeroOrOneFormula` is positive. -/
theorem isPositive_ringZeroOrOneFormula : ringZeroOrOneFormula.IsPositive :=
  (BoundedFormula.IsAtomic.equal _ _).isPositive.sup (BoundedFormula.IsAtomic.equal _ _).isPositive

/-- `ringZeroOrOneFormula` is not positive Horn: on the nontrivial ring `ZMod 2`, it holds at every
coordinate of `![(fun b : Bool ↦ if b then (0 : ZMod 2) else 1)]`, yet fails in `Bool → ZMod 2`. -/
theorem not_isPositiveHorn_ringZeroOrOneFormula : ¬ ringZeroOrOneFormula.IsPositiveHorn := by
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  intro hph
  let f : Bool → ZMod 2 := fun b ↦ bif b then 0 else 1
  have hcoord : ∀ b : Bool,
      ringZeroOrOneFormula.Realize (fun a : Empty ↦ a.elim) (fun k : Fin 1 ↦ ![f] k b) := by
    intro b
    cases b <;> simp [ringZeroOrOneFormula, f]
  have hprod : ringZeroOrOneFormula.Realize Empty.elim ![f] :=
    hph.realize_power_iff.mpr hcoord
  simp only [ringZeroOrOneFormula, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual] at hprod
  rcases hprod with h0 | h1
  · have hfalse := congrFun h0 false
    simp [f] at hfalse
  · have htrue := congrFun h1 true
    simp [f] at htrue

/-- Summary separation witness on the nontrivial carrier `ZMod 2`: `ringForallSelfEqSentence` is
positive Horn, whereas `⊥` (Horn and positive), `⊤` (strict Horn and positive), and
`ringZeroOrOneFormula` (positive) are not positive Horn. -/
theorem exists_positiveHorn_separation_witnesses :
    Nontrivial (ZMod 2) ∧
      ringForallSelfEqSentence.IsPositiveHorn ∧
      (⊥ : Language.ring.Sentence).IsHorn ∧
      ¬ (⊥ : Language.ring.Sentence).IsPositiveHorn ∧
      (⊤ : Language.ring.Sentence).IsStrictHorn ∧
      ¬ (⊤ : Language.ring.Sentence).IsPositiveHorn ∧
      ringZeroOrOneFormula.IsPositive ∧
      ¬ ringZeroOrOneFormula.IsPositiveHorn :=
  ⟨inferInstance, isPositiveHorn_ringForallSelfEqSentence, .bot, not_isPositiveHorn_bot, .top,
    not_isPositiveHorn_top, isPositive_ringZeroOrOneFormula,
    not_isPositiveHorn_ringZeroOrOneFormula⟩

/-- Over any nonempty structure `A` and nonempty index type `I`, evaluating the existentially
quantified sentence `∃' ⊤` in the empty subdomain `∅ : Set (I → A)` yields `∅ ≠ Set.univ`, showing
the necessity of the constant-function hypothesis in `bvRealizeSub_eq_setOf_realize`. -/
theorem bvRealizeSub_empty_ex_top_ne_univ {L : Language} {I A : Type*} [L.Structure A]
    [Nonempty I] :
    BoundedFormula.bvRealizeSub (L := L) (I := I) (A := A) (∅ : Set (I → A))
        (∃' (⊤ : L.BoundedFormula Empty 1)) Empty.elim default = ∅ ∧
      BoundedFormula.bvRealizeSub (L := L) (I := I) (A := A) (∅ : Set (I → A))
        (∃' (⊤ : L.BoundedFormula Empty 1)) Empty.elim default ≠ Set.univ := by
  have hempty :
      BoundedFormula.bvRealizeSub (L := L) (I := I) (A := A) (∅ : Set (I → A))
        (∃' (⊤ : L.BoundedFormula Empty 1)) Empty.elim default = ∅ := by
    rw [BoundedFormula.bvRealizeSub_ex]
    simp
  refine ⟨hempty, ?_⟩
  rw [hempty]
  exact Set.empty_ne_univ

/-- Concrete nontrivial witness on `ℤ` and `Bool` showing that `∃' ⊤` has Boolean truth value
`Set.univ` in the full direct power `Bool → ℤ`, yet truth value `∅ ≠ Set.univ` in the empty
subdomain `∅ : Set (Bool → ℤ)`. -/
theorem exists_bvRealizeSub_empty_subdomain_witness :
    Nontrivial ℤ ∧ Nontrivial Bool ∧
      @Sentence.bvModels Language.ring Bool ℤ (Ring.compatibleRingOfRing ℤ).toStructure (∃' ⊤) ∧
      ¬ @Sentence.bvModelsSub Language.ring Bool ℤ (Ring.compatibleRingOfRing ℤ).toStructure
          (∅ : Set (Bool → ℤ)) (∃' ⊤) := by
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · rw [Sentence.bvModels_iff]
    simp [Sentence.Realize, Formula.Realize]
  · rw [Sentence.bvModelsSub_def, Sentence.bvRealizeSub_def, Formula.bvRealizeSub_def]
    have h := (bvRealizeSub_empty_ex_top_ne_univ (L := Language.ring) (I := Bool) (A := ℤ)).2
    simpa [Unique.eq_default (Empty.elim : Empty → Bool → ℤ)] using h

end SharpnessWitnesses

end FirstOrder.Language
