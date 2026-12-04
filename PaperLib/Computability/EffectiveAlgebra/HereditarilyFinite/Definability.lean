module

public import PaperLib.Computability.EffectiveAlgebra.HereditarilyFinite.Basic
public import Mathlib.Data.PFun

import Mathlib.ModelTheory.Order
import Mathlib.Tactic.FinCases

/-!
# $\Sigma$-Definability in Hereditarily Finite Superstructures $\mathbb{HF}(M)$

This module develops semantic $\Sigma$-definability over $\mathbb{HF}(M)$ under standard Lean
axioms for an arbitrary first-order structure `(L : Language) (M : Type u) [L.Structure M]`,
building on `PaperLib.Computability.EffectiveAlgebra.HereditarilyFinite.Basic`:

1. **$\Sigma$-predicates and $\Sigma$-partial functions**:
   `PaperLib.FirstOrder.Language.IsHFSigmaPred`, `PaperLib.FirstOrder.Language.IsHFSigmaFun`,
   `PaperLib.FirstOrder.Language.IsHFSigmaTotalFun`, and
   `PaperLib.FirstOrder.Language.IsHFDelta0Pred` on `HFSet M`, together with parameter-set
   monotonicity and base-structure definability lemmas.
2. **Closure laws for $\Sigma$-predicates and $\Sigma$-functions**: closure under conjunction,
   disjunction, bounded universal and existential quantification over `HFSet` sets, unbounded
   existential projection, preimage along $\Sigma$-functions, composition of $\Sigma$-functions,
   guarded conditional branching, and graph-to-function extraction.
3. **$\Sigma$-closure of set-theoretic constructors on `HFSet M`**: $\Sigma$-definability of
   `∅`, `insert`, singleton `{·}`, unordered pair `upair`, Kuratowski pair `pair`, projections
   `hfFst` and `hfSnd`, and the $\Delta_0$-definability of von Neumann finite ordinals `isNat`.
4. **$\Delta_0$ vs $\Sigma$ separation witness**: an explicit finite-structure separation theorem
   showing that unbounded existential $\Sigma$-predicates strictly extend $\Delta_0$-predicates
   (`PaperLib.FirstOrder.Language.exists_isHFSigmaPred_not_isHFDelta0Pred`).

## Main definitions

- `PaperLib.FirstOrder.Language.IsHFDelta0Pred`, `PaperLib.FirstOrder.Language.IsHFSigmaPred`,
  `PaperLib.FirstOrder.Language.IsHFSigmaFun`, `PaperLib.FirstOrder.Language.IsHFSigmaTotalFun`,
  `PaperLib.FirstOrder.Language.partOfFunctionalGraph`, `PaperLib.FirstOrder.Language.hfFst`,
  `PaperLib.FirstOrder.Language.hfSnd`

## Main results

- `PaperLib.FirstOrder.Language.IsHFSigmaPred.and`,
  `PaperLib.FirstOrder.Language.IsHFSigmaPred.or`,
  `PaperLib.FirstOrder.Language.IsHFSigmaPred.ex`,
  `PaperLib.FirstOrder.Language.IsHFSigmaPred.bdAllMem`,
  `PaperLib.FirstOrder.Language.IsHFSigmaPred.bdExMem`,
  `PaperLib.FirstOrder.Language.IsHFSigmaPred.preimage_of_isHFSigmaFun`
- `PaperLib.FirstOrder.Language.IsHFSigmaFun.comp`,
  `PaperLib.FirstOrder.Language.IsHFSigmaFun.ite`,
  `PaperLib.FirstOrder.Language.isHFSigmaFun_partOfFunctionalGraph`
- `PaperLib.FirstOrder.Language.isHFSigmaFun_insert`,
  `PaperLib.FirstOrder.Language.isHFSigmaFun_pair`,
  `PaperLib.FirstOrder.Language.isHFSigmaFun_hfFst`,
  `PaperLib.FirstOrder.Language.isHFSigmaFun_hfSnd`,
  `PaperLib.FirstOrder.Language.isHFDelta0Pred_isNat`,
  `PaperLib.FirstOrder.Language.exists_isHFSigmaPred_not_isHFDelta0Pred`

## References

- Jon Barwise, *Admissible Sets and Structures*, Perspectives in Mathematical Logic, Springer,
  1975, DOI: 10.1007/978-3-662-11035-5.
- Yuri L. Ershov, *Definability and Computability*, Siberian School of Algebra and Logic,
  Consultants Bureau / Springer, 1996.
-/

public section

namespace PaperLib.FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language
open _root_.FirstOrder.Language.BoundedFormula
open PaperLib.FirstOrder.Language PaperLib.FirstOrder.Language.BoundedFormula
  PaperLib.FirstOrder.Language.hf PaperLib.FirstOrder.HFSet

universe u v w

namespace Language

section DefinabilityDefs

/-- A predicate `P : (Fin k → HFSet M) → Prop` is $\Delta_0$-definable in $\mathbb{HF}(M)$ with
parameters `A : Set (HFSet M)` if it is realized by an `IsHFDelta0` formula of `hf L` with
parameters from `A`. -/
@[expose] def IsHFDelta0Pred (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set (HFSet M)) {k : ℕ} (P : (Fin k → HFSet M) → Prop) : Prop :=
  ∃ φ : (hf L).BoundedFormula A k, IsHFDelta0 φ ∧
    ∀ xs : Fin k → HFSet M, P xs ↔ φ.Realize (fun a ↦ (a : HFSet M)) xs

/-- Definitional equation unfolding `IsHFDelta0Pred`. -/
theorem isHFDelta0Pred_def {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (A : Set (HFSet M)) {k : ℕ} (P : (Fin k → HFSet M) → Prop) :
    IsHFDelta0Pred L A P = (∃ φ : (hf L).BoundedFormula A k, IsHFDelta0 φ ∧
      ∀ xs : Fin k → HFSet M, P xs ↔ φ.Realize (fun a ↦ (a : HFSet M)) xs) := rfl

/-- Equivalent existential-formula characterization of `IsHFDelta0Pred`. -/
@[grind =] theorem isHFDelta0Pred_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set (HFSet M)} {k : ℕ} {P : (Fin k → HFSet M) → Prop} :
    IsHFDelta0Pred L A P ↔ ∃ φ : (hf L).BoundedFormula A k, IsHFDelta0 φ ∧
      ∀ xs : Fin k → HFSet M, P xs ↔ φ.Realize (fun a ↦ (a : HFSet M)) xs := Iff.rfl

/-- A predicate `P : (Fin k → HFSet M) → Prop` is $\Sigma$-definable in $\mathbb{HF}(M)$ with
parameters `A : Set (HFSet M)` if it is realized by a syntactic $\Sigma$-formula `IsHFSigma` of
`hf L` with parameters from `A`. -/
@[expose] def IsHFSigmaPred (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set (HFSet M)) {k : ℕ} (P : (Fin k → HFSet M) → Prop) : Prop :=
  ∃ φ : (hf L).BoundedFormula A k, IsHFSigma φ ∧
    ∀ xs : Fin k → HFSet M, P xs ↔ φ.Realize (fun a ↦ (a : HFSet M)) xs

/-- Definitional equation unfolding `IsHFSigmaPred`. -/
theorem isHFSigmaPred_def {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (A : Set (HFSet M)) {k : ℕ} (P : (Fin k → HFSet M) → Prop) :
    IsHFSigmaPred L A P = (∃ φ : (hf L).BoundedFormula A k, IsHFSigma φ ∧
      ∀ xs : Fin k → HFSet M, P xs ↔ φ.Realize (fun a ↦ (a : HFSet M)) xs) := rfl

/-- Equivalent existential-formula characterization of `IsHFSigmaPred`. -/
@[grind =] theorem isHFSigmaPred_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set (HFSet M)} {k : ℕ} {P : (Fin k → HFSet M) → Prop} :
    IsHFSigmaPred L A P ↔ ∃ φ : (hf L).BoundedFormula A k, IsHFSigma φ ∧
      ∀ xs : Fin k → HFSet M, P xs ↔ φ.Realize (fun a ↦ (a : HFSet M)) xs := Iff.rfl

/-- A partial function `f : (Fin k → HFSet M) →. HFSet M` is $\Sigma$-definable in
$\mathbb{HF}(M)$ with parameters `A` if its graph `{(xs, y) | y ∈ f xs}` is $\Sigma$-definable. -/
@[expose] def IsHFSigmaFun (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set (HFSet M)) {k : ℕ} (f : (Fin k → HFSet M) →. HFSet M) : Prop :=
  IsHFSigmaPred L A (fun xs : Fin (k + 1) → HFSet M ↦
    xs (Fin.last k) ∈ f (fun i ↦ xs i.castSucc))

/-- Definitional equation unfolding `IsHFSigmaFun`. -/
theorem isHFSigmaFun_def {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (A : Set (HFSet M)) {k : ℕ} (f : (Fin k → HFSet M) →. HFSet M) :
    IsHFSigmaFun L A f = IsHFSigmaPred L A (fun xs : Fin (k + 1) → HFSet M ↦
      xs (Fin.last k) ∈ f (fun i ↦ xs i.castSucc)) := rfl

/-- Equivalent graph-formula characterization of `IsHFSigmaFun`. -/
@[grind =] theorem isHFSigmaFun_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set (HFSet M)} {k : ℕ} {f : (Fin k → HFSet M) →. HFSet M} :
    IsHFSigmaFun L A f ↔ ∃ φ : (hf L).BoundedFormula A (k + 1), IsHFSigma φ ∧
      ∀ (xs : Fin k → HFSet M) (y : HFSet M),
        y ∈ f xs ↔ φ.Realize (fun a ↦ (a : HFSet M)) (Fin.snoc xs y) := by
  rw [isHFSigmaFun_def, isHFSigmaPred_iff]
  constructor
  · rintro ⟨φ, hφ, hreal⟩
    refine ⟨φ, hφ, fun xs y ↦ ?_⟩
    have h0 := hreal (Fin.snoc xs y)
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h0
    exact h0
  · rintro ⟨φ, hφ, hreal⟩
    refine ⟨φ, hφ, fun xs ↦ ?_⟩
    have heq : Fin.snoc (fun i : Fin k ↦ xs i.castSucc) (xs (Fin.last k)) = xs := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    simpa [heq] using hreal (fun i ↦ xs i.castSucc) (xs (Fin.last k))

/-- A total function `f : (Fin k → HFSet M) → HFSet M` is $\Sigma$-definable in $\mathbb{HF}(M)$
with parameters `A` if its graph `{(xs, y) | f xs = y}` is $\Sigma$-definable. -/
@[expose] def IsHFSigmaTotalFun (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set (HFSet M)) {k : ℕ} (f : (Fin k → HFSet M) → HFSet M) : Prop :=
  IsHFSigmaFun L A (PFun.lift f)

/-- Definitional equation unfolding `IsHFSigmaTotalFun`. -/
theorem isHFSigmaTotalFun_def {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (A : Set (HFSet M)) {k : ℕ} (f : (Fin k → HFSet M) → HFSet M) :
    IsHFSigmaTotalFun L A f = IsHFSigmaFun L A (PFun.lift f) := rfl

/-- Equivalent graph-formula characterization of `IsHFSigmaTotalFun`. -/
@[grind =] theorem isHFSigmaTotalFun_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set (HFSet M)} {k : ℕ} {f : (Fin k → HFSet M) → HFSet M} :
    IsHFSigmaTotalFun L A f ↔ ∃ φ : (hf L).BoundedFormula A (k + 1), IsHFSigma φ ∧
      ∀ (xs : Fin k → HFSet M) (y : HFSet M),
        f xs = y ↔ φ.Realize (fun a ↦ (a : HFSet M)) (Fin.snoc xs y) := by
  rw [isHFSigmaTotalFun_def, isHFSigmaFun_iff]
  refine exists_congr fun φ ↦ and_congr Iff.rfl <| forall_congr' fun xs ↦ forall_congr' fun y ↦ ?_
  have hm : y ∈ PFun.lift f xs ↔ f xs = y := by
    change y ∈ Part.some (f xs) ↔ f xs = y
    rw [Part.mem_some_iff, eq_comm]
  rw [hm]

end DefinabilityDefs

/-! ### 1. Basic Closure and Atomic Predicates -/

section BasicClosure

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Every $\Delta_0$-definable predicate is $\Sigma$-definable. -/
theorem IsHFDelta0Pred.isHFSigmaPred {A : Set (HFSet M)} {k : ℕ}
    {P : (Fin k → HFSet M) → Prop} (h : IsHFDelta0Pred L A P) : IsHFSigmaPred L A P := by
  obtain ⟨φ, hφ, hreal⟩ := h
  exact ⟨φ, hφ.isHFSigma, hreal⟩

/-- Parameter monotonicity for `IsHFDelta0Pred`. -/
theorem IsHFDelta0Pred.mono {A B : Set (HFSet M)} (hAB : A ⊆ B) {k : ℕ}
    {P : (Fin k → HFSet M) → Prop} (hP : IsHFDelta0Pred L A P) : IsHFDelta0Pred L B P := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨φ.subst (fun a : A ↦ Term.var ⟨a.1, hAB a.2⟩), hφ.subst _, fun xs ↦ ?_⟩
  rw [hreal xs, BoundedFormula.realize_subst]
  rfl

/-- Parameter monotonicity for `IsHFSigmaPred`. -/
theorem IsHFSigmaPred.mono {A B : Set (HFSet M)} (hAB : A ⊆ B) {k : ℕ}
    {P : (Fin k → HFSet M) → Prop} (hP : IsHFSigmaPred L A P) : IsHFSigmaPred L B P := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨φ.subst (fun a : A ↦ Term.var ⟨a.1, hAB a.2⟩), hφ.subst _, fun xs ↦ ?_⟩
  rw [hreal xs, BoundedFormula.realize_subst]
  rfl

/-- Parameter monotonicity for `IsHFSigmaFun`. -/
theorem IsHFSigmaFun.mono {A B : Set (HFSet M)} (hAB : A ⊆ B) {k : ℕ}
    {f : (Fin k → HFSet M) →. HFSet M} (hf : IsHFSigmaFun L A f) : IsHFSigmaFun L B f :=
  IsHFSigmaPred.mono hAB hf

/-- Parameter monotonicity for `IsHFSigmaTotalFun`. -/
theorem IsHFSigmaTotalFun.mono {A B : Set (HFSet M)} (hAB : A ⊆ B) {k : ℕ}
    {f : (Fin k → HFSet M) → HFSet M} (hf : IsHFSigmaTotalFun L A f) :
    IsHFSigmaTotalFun L B f :=
  IsHFSigmaFun.mono hAB hf

/-- Extensional congruence for `IsHFDelta0Pred`. -/
theorem IsHFDelta0Pred.congr {A : Set (HFSet M)} {k : ℕ}
    {P Q : (Fin k → HFSet M) → Prop} (hP : IsHFDelta0Pred L A P)
    (hPQ : ∀ xs, P xs ↔ Q xs) : IsHFDelta0Pred L A Q := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  exact ⟨φ, hφ, fun xs ↦ (hPQ xs).symm.trans (hreal xs)⟩

/-- Extensional congruence for `IsHFSigmaPred`. -/
theorem IsHFSigmaPred.congr {A : Set (HFSet M)} {k : ℕ}
    {P Q : (Fin k → HFSet M) → Prop} (hP : IsHFSigmaPred L A P)
    (hPQ : ∀ xs, P xs ↔ Q xs) : IsHFSigmaPred L A Q := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  exact ⟨φ, hφ, fun xs ↦ (hPQ xs).symm.trans (hreal xs)⟩

/-- Extensional congruence for `IsHFSigmaFun`. -/
theorem IsHFSigmaFun.congr {A : Set (HFSet M)} {k : ℕ}
    {f g : (Fin k → HFSet M) →. HFSet M} (hf : IsHFSigmaFun L A f)
    (hfg : ∀ xs, f xs = g xs) : IsHFSigmaFun L A g :=
  IsHFSigmaPred.congr hf fun xs ↦ by rw [hfg]

/-- Extensional congruence for `IsHFSigmaTotalFun`. -/
theorem IsHFSigmaTotalFun.congr {A : Set (HFSet M)} {k : ℕ}
    {f g : (Fin k → HFSet M) → HFSet M} (hf : IsHFSigmaTotalFun L A f)
    (hfg : ∀ xs, f xs = g xs) : IsHFSigmaTotalFun L A g :=
  IsHFSigmaFun.congr hf fun xs ↦ by simp [PFun.lift, hfg]

/-- A $\Delta_0$-definable predicate is closed under negation. -/
theorem IsHFDelta0Pred.not {A : Set (HFSet M)} {k : ℕ}
    {P : (Fin k → HFSet M) → Prop} (hP : IsHFDelta0Pred L A P) :
    IsHFDelta0Pred L A (fun xs ↦ ¬ P xs) := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨φ.not, hφ.not, fun xs ↦ ?_⟩
  simp [hreal xs]

/-- The constant false predicate is $\Delta_0$-definable. -/
@[simp] theorem isHFDelta0Pred_false (A : Set (HFSet M)) (k : ℕ) :
    IsHFDelta0Pred L A (fun _ : Fin k → HFSet M ↦ False) :=
  ⟨⊥, isHFDelta0_bot, fun _ ↦ by simp⟩

/-- The constant true predicate is $\Delta_0$-definable. -/
@[simp] theorem isHFDelta0Pred_true (A : Set (HFSet M)) (k : ℕ) :
    IsHFDelta0Pred L A (fun _ : Fin k → HFSet M ↦ True) :=
  ⟨⊤, isHFDelta0_top, fun _ ↦ by simp⟩

/-- The constant false predicate is $\Sigma$-definable. -/
@[simp] theorem isHFSigmaPred_false (A : Set (HFSet M)) (k : ℕ) :
    IsHFSigmaPred L A (fun _ : Fin k → HFSet M ↦ False) :=
  (isHFDelta0Pred_false A k).isHFSigmaPred

/-- The constant true predicate is $\Sigma$-definable. -/
@[simp] theorem isHFSigmaPred_true (A : Set (HFSet M)) (k : ℕ) :
    IsHFSigmaPred L A (fun _ : Fin k → HFSet M ↦ True) :=
  (isHFDelta0Pred_true A k).isHFSigmaPred

/-- Every `(hf L).Term (A ⊕ Fin k)` realizes a total $\Sigma$-definable function (with $\Delta_0$
graph). -/
theorem isHFSigmaTotalFun_term (A : Set (HFSet M)) {k : ℕ} (t : (hf L).Term (A ⊕ Fin k)) :
    IsHFSigmaTotalFun L A (fun xs : Fin k → HFSet M ↦
      t.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)) := by
  rw [isHFSigmaTotalFun_iff]
  refine ⟨Term.bdEqual (t.relabel (Sum.map id Fin.castSucc)) &(Fin.last k),
    (IsAtomic.isHFDelta0 (BoundedFormula.IsAtomic.equal _ _)).isHFSigma, fun xs y ↦ ?_⟩
  rw [realize_bdEqual, Term.realize_relabel, sumElim_snoc_comp_castSucc]
  have hv : (&(Fin.last k) : (hf L).Term (A ⊕ Fin (k + 1))).realize
      (Sum.elim (fun a : A ↦ (a : HFSet M)) (Fin.snoc xs y)) = y := by
    simp
  rw [hv]
where
  sumElim_snoc_comp_castSucc (v : A → HFSet M) (xs : Fin k → HFSet M) (y : HFSet M) :
      Sum.elim v (Fin.snoc xs y) ∘ Sum.map id Fin.castSucc = Sum.elim v xs :=
    funext fun | .inl _ => rfl | .inr i => @Fin.snoc_castSucc k (fun _ ↦ HFSet M) y xs i

/-- Every projection `xs ↦ xs i` is $\Sigma$-definable. -/
theorem isHFSigmaTotalFun_proj (A : Set (HFSet M)) {k : ℕ} (i : Fin k) :
    IsHFSigmaTotalFun L A (fun xs : Fin k → HFSet M ↦ xs i) :=
  isHFSigmaTotalFun_term A &(i)

/-- Every constant function `xs ↦ c` with `c ∈ A` is $\Sigma$-definable with parameters `A`. -/
theorem isHFSigmaTotalFun_const {A : Set (HFSet M)} {c : HFSet M} (hc : c ∈ A) (k : ℕ) :
    IsHFSigmaTotalFun L A (fun _ : Fin k → HFSet M ↦ c) :=
  isHFSigmaTotalFun_term A (Term.var (.inl ⟨c, hc⟩))

/-- The empty-set constant `xs ↦ ∅` is $\Sigma$-definable with `∅` parameters. -/
theorem isHFSigmaTotalFun_empty (A : Set (HFSet M)) (k : ℕ) :
    IsHFSigmaTotalFun L A (fun _ : Fin k → HFSet M ↦ (∅ : HFSet M)) := by
  simpa using isHFSigmaTotalFun_term A (emptyTerm L (A ⊕ Fin k))

/-- Equality of two terms is $\Delta_0$-definable. -/
theorem isHFDelta0Pred_term_eq (A : Set (HFSet M)) {k : ℕ} (t₁ t₂ : (hf L).Term (A ⊕ Fin k)) :
    IsHFDelta0Pred L A (fun xs : Fin k → HFSet M ↦
      t₁.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs) =
        t₂.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)) := by
  refine ⟨Term.bdEqual t₁ t₂, IsAtomic.isHFDelta0 (BoundedFormula.IsAtomic.equal t₁ t₂),
    fun xs ↦ ?_⟩
  simp

/-- Inequality of two terms is $\Delta_0$-definable. -/
theorem isHFDelta0Pred_term_ne (A : Set (HFSet M)) {k : ℕ} (t₁ t₂ : (hf L).Term (A ⊕ Fin k)) :
    IsHFDelta0Pred L A (fun xs : Fin k → HFSet M ↦
      t₁.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs) ≠
        t₂.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)) :=
  (isHFDelta0Pred_term_eq A t₁ t₂).not

/-- Membership `t₁ ∈ t₂` of two terms is $\Delta_0$-definable. -/
theorem isHFDelta0Pred_term_mem (A : Set (HFSet M)) {k : ℕ} (t₁ t₂ : (hf L).Term (A ⊕ Fin k)) :
    IsHFDelta0Pred L A (fun xs : Fin k → HFSet M ↦
      t₁.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs) ∈
        t₂.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)) := by
  refine ⟨BoundedFormula.rel (memSymb L) ![t₁, t₂],
    IsAtomic.isHFDelta0 (BoundedFormula.IsAtomic.rel _ _), fun xs ↦ ?_⟩
  have h1 : (fun i : Fin 2 ↦ (![t₁, t₂] i).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)) =
      ![t₁.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs),
        t₂.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)] := by
    funext i; fin_cases i <;> rfl
  change _ ↔ Structure.RelMap (L := hf L) (memSymb L) _
  rw [h1, relMap_memSymb]

/-- Non-membership `t₁ ∉ t₂` of two terms is $\Delta_0$-definable. -/
theorem isHFDelta0Pred_term_notMem (A : Set (HFSet M)) {k : ℕ} (t₁ t₂ : (hf L).Term (A ⊕ Fin k)) :
    IsHFDelta0Pred L A (fun xs : Fin k → HFSet M ↦
      t₁.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs) ∉
        t₂.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)) :=
  (isHFDelta0Pred_term_mem A t₁ t₂).not

/-- The urelement predicate `isAtom (t.realize ...)` is $\Delta_0$-definable. -/
theorem isHFDelta0Pred_term_isAtom (A : Set (HFSet M)) {k : ℕ} (t : (hf L).Term (A ⊕ Fin k)) :
    IsHFDelta0Pred L A (fun xs : Fin k → HFSet M ↦
      (t.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)).isAtom) := by
  refine ⟨BoundedFormula.rel (urelSymb L) ![t],
    IsAtomic.isHFDelta0 (BoundedFormula.IsAtomic.rel _ _), fun xs ↦ ?_⟩
  have h1 : (fun i : Fin 1 ↦ (![t] i).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)) =
      ![t.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)] := by
    funext i; fin_cases i; rfl
  change _ ↔ Structure.RelMap (L := hf L) (urelSymb L) _
  rw [h1, relMap_urelSymb]

/-- The set predicate `isSet (t.realize ...)` is $\Delta_0$-definable. -/
theorem isHFDelta0Pred_term_isSet (A : Set (HFSet M)) {k : ℕ} (t : (hf L).Term (A ⊕ Fin k)) :
    IsHFDelta0Pred L A (fun xs : Fin k → HFSet M ↦
      (t.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)).isSet) :=
  ((isHFDelta0Pred_term_isAtom A t).not).congr fun _ ↦ not_isAtom_iff_isSet

/-- Every lifted base relation `R` from `L` is $\Delta_0$-definable on urelements in `HFSet M`. -/
theorem isHFDelta0Pred_liftRel (A : Set (HFSet M)) {k n : ℕ} (R : L.Relations n)
    (ts : Fin n → (hf L).Term (A ⊕ Fin k)) :
    IsHFDelta0Pred L A (fun xs : Fin k → HFSet M ↦
      ∃ as : Fin n → M,
        (∀ i : Fin n, atom (as i) = (ts i).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs)) ∧
          Structure.RelMap R as) :=
  ⟨BoundedFormula.rel (liftRel R) ts, IsAtomic.isHFDelta0 (BoundedFormula.IsAtomic.rel _ _),
    fun _ ↦ Iff.rfl⟩

/-- Every lifted base function `f` from `L` is $\Sigma$-definable on `HFSet M`. -/
theorem isHFSigmaTotalFun_liftFunc (A : Set (HFSet M)) {n : ℕ} (f : L.Functions n) :
    IsHFSigmaTotalFun L A (fun xs : Fin n → HFSet M ↦
      Structure.funMap (L := hf L) (liftFunc f) xs) := by
  simpa [Term.realize] using isHFSigmaTotalFun_term A
    (Term.func (liftFunc f) fun i : Fin n ↦ &(i))

end BasicClosure

/-! ### 2. Logical and Functional Closure Laws -/

section ClosureLaws

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- $\Delta_0$-definable predicates are closed under conjunction. -/
theorem IsHFDelta0Pred.and {A : Set (HFSet M)} {k : ℕ}
    {P Q : (Fin k → HFSet M) → Prop} (hP : IsHFDelta0Pred L A P) (hQ : IsHFDelta0Pred L A Q) :
    IsHFDelta0Pred L A (fun xs ↦ P xs ∧ Q xs) := by
  obtain ⟨φ, hφ, hP'⟩ := hP
  obtain ⟨ψ, hψ, hQ'⟩ := hQ
  refine ⟨φ ⊓ ψ, hφ.inf hψ, fun xs ↦ ?_⟩
  simp [hP' xs, hQ' xs]

/-- $\Delta_0$-definable predicates are closed under disjunction. -/
theorem IsHFDelta0Pred.or {A : Set (HFSet M)} {k : ℕ}
    {P Q : (Fin k → HFSet M) → Prop} (hP : IsHFDelta0Pred L A P) (hQ : IsHFDelta0Pred L A Q) :
    IsHFDelta0Pred L A (fun xs ↦ P xs ∨ Q xs) := by
  obtain ⟨φ, hφ, hP'⟩ := hP
  obtain ⟨ψ, hψ, hQ'⟩ := hQ
  refine ⟨φ ⊔ ψ, hφ.sup hψ, fun xs ↦ ?_⟩
  simp [hP' xs, hQ' xs]

/-- $\Sigma$-definable predicates are closed under conjunction. -/
theorem IsHFSigmaPred.and {A : Set (HFSet M)} {k : ℕ}
    {P Q : (Fin k → HFSet M) → Prop} (hP : IsHFSigmaPred L A P) (hQ : IsHFSigmaPred L A Q) :
    IsHFSigmaPred L A (fun xs ↦ P xs ∧ Q xs) := by
  obtain ⟨φ, hφ, hP'⟩ := hP
  obtain ⟨ψ, hψ, hQ'⟩ := hQ
  refine ⟨φ ⊓ ψ, hφ.inf hψ, fun xs ↦ ?_⟩
  simp [hP' xs, hQ' xs]

/-- $\Sigma$-definable predicates are closed under disjunction. -/
theorem IsHFSigmaPred.or {A : Set (HFSet M)} {k : ℕ}
    {P Q : (Fin k → HFSet M) → Prop} (hP : IsHFSigmaPred L A P) (hQ : IsHFSigmaPred L A Q) :
    IsHFSigmaPred L A (fun xs ↦ P xs ∨ Q xs) := by
  obtain ⟨φ, hφ, hP'⟩ := hP
  obtain ⟨ψ, hψ, hQ'⟩ := hQ
  refine ⟨φ ⊔ ψ, hφ.sup hψ, fun xs ↦ ?_⟩
  simp [hP' xs, hQ' xs]

/-- $\Sigma$-definable predicates are closed under finite conjunctions. -/
theorem IsHFSigmaPred.fin_and {A : Set (HFSet M)} {k m : ℕ}
    {P : Fin m → (Fin k → HFSet M) → Prop} (hP : ∀ i, IsHFSigmaPred L A (P i)) :
    IsHFSigmaPred L A (fun xs ↦ ∀ i : Fin m, P i xs) := by
  choose φ hφ hreal using hP
  refine ⟨BoundedFormula.iInf φ, IsHFSigma.iInf hφ, fun xs ↦ ?_⟩
  simp [hreal]

/-- $\Sigma$-definable predicates are closed under finite disjunctions. -/
theorem IsHFSigmaPred.fin_or {A : Set (HFSet M)} {k m : ℕ}
    {P : Fin m → (Fin k → HFSet M) → Prop} (hP : ∀ i, IsHFSigmaPred L A (P i)) :
    IsHFSigmaPred L A (fun xs ↦ ∃ i : Fin m, P i xs) := by
  choose φ hφ hreal using hP
  refine ⟨BoundedFormula.iSup φ, IsHFSigma.iSup hφ, fun xs ↦ ?_⟩
  simp [hreal]

/-- $\Sigma$-definable predicates are closed under unbounded existential quantification. -/
theorem IsHFSigmaPred.ex {A : Set (HFSet M)} {k : ℕ}
    {P : (Fin (k + 1) → HFSet M) → Prop} (hP : IsHFSigmaPred L A P) :
    IsHFSigmaPred L A (fun xs : Fin k → HFSet M ↦ ∃ x : HFSet M, P (Fin.snoc xs x)) := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨φ.ex, hφ.ex, fun xs ↦ ?_⟩
  simp [hreal]

/-- $\Delta_0$-definable predicates are closed under bounded universal quantification `∀ x ∈ t`. -/
theorem IsHFDelta0Pred.bdAllMem_term {A : Set (HFSet M)} {k : ℕ}
    (t : (hf L).Term (A ⊕ Fin k)) {P : (Fin (k + 1) → HFSet M) → Prop}
    (hP : IsHFDelta0Pred L A P) :
    IsHFDelta0Pred L A (fun xs : Fin k → HFSet M ↦
      ∀ x ∈ t.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs), P (Fin.snoc xs x)) := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨hfAllMem t φ, hφ.bdAllMem t, fun xs ↦ ?_⟩
  simp [hreal]

/-- $\Delta_0$-definable predicates are closed under bounded existential quantification
`∃ x ∈ t`. -/
theorem IsHFDelta0Pred.bdExMem_term {A : Set (HFSet M)} {k : ℕ}
    (t : (hf L).Term (A ⊕ Fin k)) {P : (Fin (k + 1) → HFSet M) → Prop}
    (hP : IsHFDelta0Pred L A P) :
    IsHFDelta0Pred L A (fun xs : Fin k → HFSet M ↦
      ∃ x ∈ t.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs), P (Fin.snoc xs x)) := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨hfExMem t φ, hφ.bdExMem t, fun xs ↦ ?_⟩
  simp [hreal]

/-- $\Sigma$-definable predicates are closed under bounded universal quantification `∀ x ∈ t`. -/
theorem IsHFSigmaPred.bdAllMem_term {A : Set (HFSet M)} {k : ℕ}
    (t : (hf L).Term (A ⊕ Fin k)) {P : (Fin (k + 1) → HFSet M) → Prop}
    (hP : IsHFSigmaPred L A P) :
    IsHFSigmaPred L A (fun xs : Fin k → HFSet M ↦
      ∀ x ∈ t.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs), P (Fin.snoc xs x)) := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨hfAllMem t φ, hφ.bdAllMem t, fun xs ↦ ?_⟩
  simp [hreal]

/-- $\Sigma$-definable predicates are closed under bounded existential quantification `∃ x ∈ t`. -/
theorem IsHFSigmaPred.bdExMem_term {A : Set (HFSet M)} {k : ℕ}
    (t : (hf L).Term (A ⊕ Fin k)) {P : (Fin (k + 1) → HFSet M) → Prop}
    (hP : IsHFSigmaPred L A P) :
    IsHFSigmaPred L A (fun xs : Fin k → HFSet M ↦
      ∃ x ∈ t.realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs), P (Fin.snoc xs x)) := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨hfExMem t φ, hφ.bdExMem t, fun xs ↦ ?_⟩
  simp [hreal]

/-- Preimage of a $\Sigma$-definable predicate along a tuple of `(hf L)`-terms. -/
theorem IsHFSigmaPred.preimage_terms {A : Set (HFSet M)} {k m : ℕ}
    {P : (Fin m → HFSet M) → Prop} (hP : IsHFSigmaPred L A P)
    (ts : Fin m → (hf L).Term (A ⊕ Fin k)) :
    IsHFSigmaPred L A (fun xs : Fin k → HFSet M ↦
      P (fun j ↦ (ts j).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs))) := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨φ.substBound ts, hφ.substBound ts, fun xs ↦ ?_⟩
  exact (hreal _).trans (realize_substBound φ ts (fun a ↦ (a : HFSet M)) xs).symm

/-- Preimage of a $\Delta_0$-definable predicate along a tuple of `(hf L)`-terms. -/
theorem IsHFDelta0Pred.preimage_terms {A : Set (HFSet M)} {k m : ℕ}
    {P : (Fin m → HFSet M) → Prop} (hP : IsHFDelta0Pred L A P)
    (ts : Fin m → (hf L).Term (A ⊕ Fin k)) :
    IsHFDelta0Pred L A (fun xs : Fin k → HFSet M ↦
      P (fun j ↦ (ts j).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) xs))) := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨φ.substBound ts, hφ.substBound ts, fun xs ↦ ?_⟩
  exact (hreal _).trans (realize_substBound φ ts (fun a ↦ (a : HFSet M)) xs).symm

private lemma append_cast_snoc_left {k r : ℕ} (xs : Fin k → HFSet M) (ys : Fin r → HFSet M)
    (y : HFSet M) (i : Fin (k + (r + 1))) :
    @Fin.snoc (k + r) (fun _ ↦ HFSet M) (Fin.append xs ys) y (Fin.cast (add_assoc k r 1).symm i) =
      Fin.append xs (Fin.snoc ys y) i := by
  obtain ⟨i, hi⟩ := i
  simp only [Fin.cast_mk]
  by_cases h1 : i < k
  · have hkr : i < k + r := by omega
    simp [Fin.append, Fin.addCases, h1, Fin.snoc, hkr]
  · by_cases h2 : i < k + r
    · have hr : i - k < r := by omega
      simp [Fin.append, Fin.addCases, h1, h2, Fin.snoc, hr]
    · have hlast : i = k + r := by omega
      subst hlast
      simp [Fin.append, Fin.addCases, Fin.snoc]

private lemma append_cast_snoc_right {k r : ℕ} (xs : Fin k → HFSet M)
    (ys : Fin (r + 1) → HFSet M) (i : Fin (k + (r + 1))) :
    @Fin.snoc (k + r) (fun _ ↦ HFSet M) (Fin.append xs (Fin.init ys)) (ys (Fin.last r))
        (Fin.cast (add_assoc k r 1).symm i) = Fin.append xs ys i := by
  obtain ⟨i, hi⟩ := i
  simp only [Fin.cast_mk]
  by_cases h1 : i < k
  · have hkr : i < k + r := by omega
    simp [Fin.append, Fin.addCases, h1, Fin.snoc, hkr]
  · by_cases h2 : i < k + r
    · simp [Fin.append, Fin.addCases, h1, h2, Fin.snoc, Fin.init]
    · have hlast : i = k + r := by omega
      subst hlast
      have heqLast : (Fin.last r : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := rfl
      simp [Fin.append, Fin.addCases, Fin.snoc, heqLast]

/-- Existential quantification over a finite block of variables preserves $\Sigma$-definability. -/
private theorem isHFSigmaPred_exists_append {A : Set (HFSet M)} {k : ℕ} :
    ∀ r : ℕ, ∀ Q : (Fin (k + r) → HFSet M) → Prop,
      IsHFSigmaPred L A Q →
      IsHFSigmaPred L A (fun xs : Fin k → HFSet M ↦
        ∃ ys : Fin r → HFSet M, Q (Fin.append xs ys))
  | 0, Q, hQ =>
    hQ.congr fun xs ↦ by
      have heq : ∀ ys : Fin 0 → HFSet M, Fin.append xs ys = xs := fun ys ↦ by
        funext i; exact Fin.append_left xs ys i
      exact ⟨fun h ↦ ⟨Fin.elim0, by simpa [heq] using h⟩,
        fun ⟨ys, hys⟩ ↦ by simpa [heq] using hys⟩
  | r + 1, Q, hQ => by
    let Q' : (Fin (k + r + 1) → HFSet M) → Prop :=
      fun zs ↦ Q (fun i ↦ zs (Fin.cast (add_assoc k r 1).symm i))
    have hQ' : IsHFSigmaPred L A Q' :=
      (hQ.preimage_terms (fun i ↦ &(Fin.cast (add_assoc k r 1).symm i))).congr fun zs ↦ by
        simp [Q']
    refine (isHFSigmaPred_exists_append r _ hQ'.ex).congr fun xs ↦ ?_
    constructor
    · rintro ⟨ys, y, hy⟩
      refine ⟨Fin.snoc ys y, ?_⟩
      have heq : (fun i ↦ @Fin.snoc (k + r) (fun _ ↦ HFSet M) (Fin.append xs ys) y
          (Fin.cast (add_assoc k r 1).symm i)) = Fin.append xs (Fin.snoc ys y) :=
        funext (append_cast_snoc_left xs ys y)
      dsimp only [Q'] at hy
      rwa [heq] at hy
    · rintro ⟨ys, hys⟩
      refine ⟨Fin.init ys, ys (Fin.last r), ?_⟩
      have heq : (fun i ↦ @Fin.snoc (k + r) (fun _ ↦ HFSet M) (Fin.append xs (Fin.init ys))
          (ys (Fin.last r)) (Fin.cast (add_assoc k r 1).symm i)) = Fin.append xs ys :=
        funext (append_cast_snoc_right xs ys)
      dsimp only [Q']
      rwa [heq]

/-- Preimage of a $\Sigma$-definable predicate along a finite tuple of $\Sigma$-definable partial
functions: `{xs | ∃ ys, (∀ j, ys j ∈ gs j xs) ∧ P ys}` is $\Sigma$-definable. -/
theorem IsHFSigmaPred.preimage_partFuns {A : Set (HFSet M)} {k m : ℕ}
    {P : (Fin m → HFSet M) → Prop} (hP : IsHFSigmaPred L A P)
    {gs : Fin m → (Fin k → HFSet M) →. HFSet M} (hgs : ∀ j, IsHFSigmaFun L A (gs j)) :
    IsHFSigmaPred L A (fun xs : Fin k → HFSet M ↦
      ∃ ys : Fin m → HFSet M, (∀ j : Fin m, ys j ∈ gs j xs) ∧ P ys) := by
  have hAux : IsHFSigmaPred L A (fun zs : Fin (k + m) → HFSet M ↦
      (∀ j : Fin m, zs (Fin.natAdd k j) ∈ gs j (fun i ↦ zs (Fin.castAdd m i))) ∧
        P (fun j ↦ zs (Fin.natAdd k j))) := by
    refine IsHFSigmaPred.and (IsHFSigmaPred.fin_and fun j ↦ ?_) ?_
    · let ts : Fin (k + 1) → (hf L).Term (A ⊕ Fin (k + m)) :=
        Fin.snoc (fun i : Fin k ↦ &(Fin.castAdd m i)) &(Fin.natAdd k j)
      refine ((hgs j).preimage_terms ts).congr fun zs ↦ ?_
      have hsub : (fun i : Fin k ↦
          (ts i.castSucc).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) zs)) =
          (fun i ↦ zs (Fin.castAdd m i)) := by
        funext i; simp [ts, Fin.snoc_castSucc]
      have hlast : (ts (Fin.last k)).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) zs) =
          zs (Fin.natAdd k j) := by simp [ts]
      exact iff_of_eq (by dsimp only; rw [hlast, hsub])
    · exact (hP.preimage_terms (fun j : Fin m ↦ &(Fin.natAdd k j))).congr fun zs ↦ by simp
  refine (isHFSigmaPred_exists_append m _ hAux).congr fun xs ↦ exists_congr fun ys ↦ ?_
  have hL : (fun i : Fin k ↦ Fin.append xs ys (Fin.castAdd m i)) = xs := by funext i; simp
  have hR : ∀ j : Fin m, Fin.append xs ys (Fin.natAdd k j) = ys j := fun j ↦ by simp
  simp only [hL, hR]

/-- Preimage of a $\Sigma$-definable predicate along a single $\Sigma$-definable partial
function. -/
theorem IsHFSigmaPred.preimage_of_isHFSigmaFun {A : Set (HFSet M)} {k : ℕ}
    {P : HFSet M → Prop} (hP : IsHFSigmaPred L A (fun xs : Fin 1 → HFSet M ↦ P (xs 0)))
    {g : (Fin k → HFSet M) →. HFSet M} (hg : IsHFSigmaFun L A g) :
    IsHFSigmaPred L A (fun xs : Fin k → HFSet M ↦ ∃ y ∈ g xs, P y) := by
  refine (IsHFSigmaPred.preimage_partFuns hP (fun _ : Fin 1 ↦ hg)).congr fun xs ↦ ?_
  exact ⟨fun ⟨ys, hm, hp⟩ ↦ ⟨ys 0, hm 0, hp⟩, fun ⟨y, hy, hp⟩ ↦ ⟨fun _ ↦ y, fun _ ↦ hy, hp⟩⟩

/-- Preimage of a $\Sigma$-definable predicate along a tuple of $\Sigma$-definable total
functions. -/
theorem IsHFSigmaPred.preimage_totalFuns {A : Set (HFSet M)} {k m : ℕ}
    {P : (Fin m → HFSet M) → Prop} (hP : IsHFSigmaPred L A P)
    {gs : Fin m → (Fin k → HFSet M) → HFSet M} (hgs : ∀ j, IsHFSigmaTotalFun L A (gs j)) :
    IsHFSigmaPred L A (fun xs : Fin k → HFSet M ↦ P (fun j ↦ gs j xs)) := by
  refine (IsHFSigmaPred.preimage_partFuns hP (gs := fun j ↦ PFun.lift (gs j)) hgs).congr
    fun xs ↦ ?_
  constructor
  · rintro ⟨ys, hys, hPys⟩
    have heq : ys = fun j ↦ gs j xs := funext fun j ↦ Part.mem_some_iff.mp (hys j)
    rwa [← heq]
  · intro h; exact ⟨fun j ↦ gs j xs, fun j ↦ Part.mem_some _, h⟩

/-- Bounded universal quantification over a $\Sigma$-definable bounding function preserves
$\Sigma$-definability. -/
theorem IsHFSigmaPred.bdAllMem {A : Set (HFSet M)} {k : ℕ}
    {b : (Fin k → HFSet M) → HFSet M} (hb : IsHFSigmaTotalFun L A b)
    {P : (Fin (k + 1) → HFSet M) → Prop} (hP : IsHFSigmaPred L A P) :
    IsHFSigmaPred L A (fun xs : Fin k → HFSet M ↦ ∀ x ∈ b xs, P (Fin.snoc xs x)) := by
  have hbPred : IsHFSigmaPred L A (fun ws : Fin (k + 1) → HFSet M ↦
      ws (Fin.last k) = b (fun i ↦ ws i.castSucc)) :=
    IsHFSigmaPred.congr hb fun ws ↦ Part.mem_some_iff
  have hAll : IsHFSigmaPred L A (fun ws : Fin (k + 1) → HFSet M ↦
      ∀ x ∈ ws (Fin.last k), P (Fin.snoc (fun i ↦ ws i.castSucc) x)) := by
    have hP' : IsHFSigmaPred L A (fun zs : Fin (k + 2) → HFSet M ↦
        P (Fin.snoc (fun i : Fin k ↦ zs i.castSucc.castSucc) (zs (Fin.last (k + 1))))) := by
      let ts : Fin (k + 1) → (hf L).Term (A ⊕ Fin (k + 2)) :=
        Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc)) &(Fin.last (k + 1))
      refine (hP.preimage_terms ts).congr fun zs ↦ ?_
      have hsub : (fun j : Fin (k + 1) ↦
          (ts j).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) zs)) =
          Fin.snoc (fun i : Fin k ↦ zs i.castSucc.castSucc) (zs (Fin.last (k + 1))) := by
        funext j
        refine Fin.lastCases (by simp [ts]) (fun i ↦ by simp [ts, Fin.snoc_castSucc]) j
      rw [hsub]
    refine (hP'.bdAllMem_term &(Fin.last k)).congr fun ws ↦ ?_
    refine forall_congr' fun x ↦ imp_congr (by simp) ?_
    have hsub : (fun i : Fin k ↦ (@Fin.snoc (k + 1) (fun _ ↦ HFSet M) ws x) i.castSucc.castSucc) =
        (fun i : Fin k ↦ ws i.castSucc) := by
      funext i
      exact @Fin.snoc_castSucc (k + 1) (fun _ ↦ HFSet M) x ws i.castSucc
    have hlast : (@Fin.snoc (k + 1) (fun _ ↦ HFSet M) ws x) (Fin.last (k + 1)) = x := by simp
    exact iff_of_eq (congrArg P (by rw [hsub, hlast]))
  refine (hbPred.and hAll).ex.congr fun xs ↦ ?_
  constructor
  · rintro ⟨w, hwEq, hw⟩
    have hwEq' : w = b xs := by simpa using hwEq
    subst hwEq'
    intro x hx
    have hx' : x ∈ @Fin.snoc k (fun _ ↦ HFSet M) xs (b xs) (Fin.last k) := by simpa using hx
    simpa using hw x hx'
  · intro h
    refine ⟨b xs, by simp, fun x hx ↦ ?_⟩
    have hx' : x ∈ b xs := by simpa using hx
    simpa using h x hx'

/-- Bounded existential quantification over a $\Sigma$-definable bounding function preserves
$\Sigma$-definability. -/
theorem IsHFSigmaPred.bdExMem {A : Set (HFSet M)} {k : ℕ}
    {b : (Fin k → HFSet M) → HFSet M} (hb : IsHFSigmaTotalFun L A b)
    {P : (Fin (k + 1) → HFSet M) → Prop} (hP : IsHFSigmaPred L A P) :
    IsHFSigmaPred L A (fun xs : Fin k → HFSet M ↦ ∃ x ∈ b xs, P (Fin.snoc xs x)) := by
  have hmem : IsHFSigmaPred L A (fun ws : Fin (k + 1) → HFSet M ↦
      ws (Fin.last k) ∈ b (fun i ↦ ws i.castSucc)) := by
    have hb_lift : IsHFSigmaTotalFun L A (fun ws : Fin (k + 1) → HFSet M ↦
        b (fun i : Fin k ↦ ws i.castSucc)) := by
      let ts : Fin (k + 1) → (hf L).Term (A ⊕ Fin (k + 2)) :=
        Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc)) &(Fin.last (k + 1))
      refine (IsHFSigmaPred.preimage_terms hb ts).congr fun zs ↦ ?_
      have hsub : (fun i : Fin k ↦
          (ts i.castSucc).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) zs)) =
          (fun i : Fin k ↦ zs i.castSucc.castSucc) := by
        funext i; simp [ts, Fin.snoc_castSucc]
      have hlast : (ts (Fin.last k)).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) zs) =
          zs (Fin.last (k + 1)) := by simp [ts]
      exact iff_of_eq (by dsimp only [PFun.lift]; rw [hlast, hsub])
    have hm : IsHFSigmaPred L A (fun p : Fin 2 → HFSet M ↦ p 0 ∈ p 1) :=
      (isHFDelta0Pred_term_mem A &(0) &(1)).isHFSigmaPred
    exact (hm.preimage_totalFuns (gs := ![fun ws ↦ ws (Fin.last k),
      fun ws ↦ b (fun i ↦ ws i.castSucc)]) (fun j ↦ by
        fin_cases j
        · exact isHFSigmaTotalFun_proj A (Fin.last k)
        · exact hb_lift)).congr fun ws ↦ by simp
  exact (hmem.and hP).ex.congr fun xs ↦ exists_congr fun x ↦ by simp

/-- Composition of a $\Sigma$-definable partial function with a tuple of $\Sigma$-definable
partial functions (`Part.bind`-style Kleene composition) is $\Sigma$-definable. -/
theorem IsHFSigmaFun.comp {A : Set (HFSet M)} {k m : ℕ}
    {f : (Fin m → HFSet M) →. HFSet M} (hf : IsHFSigmaFun L A f)
    {gs : Fin m → (Fin k → HFSet M) →. HFSet M} (hgs : ∀ j, IsHFSigmaFun L A (gs j)) :
    IsHFSigmaFun L A (fun xs ↦ ⟨∀ j, (gs j xs).Dom,
      fun hdom ↦ f (fun j ↦ (gs j xs).get (hdom j))⟩ >>= id) := by
  have hAux : IsHFSigmaPred L A (fun zs : Fin (k + 1 + m) → HFSet M ↦
      (∀ j : Fin m, zs (Fin.natAdd (k + 1) j) ∈
        gs j (fun i ↦ zs (Fin.castAdd m i.castSucc))) ∧
        zs (Fin.castAdd m (Fin.last k)) ∈ f (fun j ↦ zs (Fin.natAdd (k + 1) j))) := by
    refine IsHFSigmaPred.and (IsHFSigmaPred.fin_and fun j ↦ ?_) ?_
    · let ts : Fin (k + 1) → (Language.hf L).Term (A ⊕ Fin (k + 1 + m)) :=
        Fin.snoc (fun i : Fin k ↦ &(Fin.castAdd m i.castSucc)) &(Fin.natAdd (k + 1) j)
      refine ((hgs j).preimage_terms ts).congr fun zs ↦ ?_
      have hsub : (fun i : Fin k ↦
          (ts i.castSucc).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) zs)) =
          (fun i ↦ zs (Fin.castAdd m i.castSucc)) := by
        funext i; simp [ts, Fin.snoc_castSucc]
      have hlast : (ts (Fin.last k)).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) zs) =
          zs (Fin.natAdd (k + 1) j) := by simp [ts]
      exact iff_of_eq (by dsimp only; rw [hlast, hsub])
    · let ts : Fin (m + 1) → (Language.hf L).Term (A ⊕ Fin (k + 1 + m)) :=
        Fin.snoc (fun j : Fin m ↦ &(Fin.natAdd (k + 1) j)) &(Fin.castAdd m (Fin.last k))
      refine (hf.preimage_terms ts).congr fun zs ↦ ?_
      have hsub : (fun j : Fin m ↦
          (ts j.castSucc).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) zs)) =
          (fun j ↦ zs (Fin.natAdd (k + 1) j)) := by
        funext j; simp [ts, Fin.snoc_castSucc]
      have hlast : (ts (Fin.last m)).realize (Sum.elim (fun a : A ↦ (a : HFSet M)) zs) =
          zs (Fin.castAdd m (Fin.last k)) := by simp [ts]
      exact iff_of_eq (by dsimp only; rw [hlast, hsub])
  have hEx : IsHFSigmaPred L A (fun ws : Fin (k + 1) → HFSet M ↦
      ∃ ys : Fin m → HFSet M, (∀ j : Fin m, ys j ∈ gs j (fun i ↦ ws i.castSucc)) ∧
        ws (Fin.last k) ∈ f ys) := by
    refine (isHFSigmaPred_exists_append m _ hAux).congr fun ws ↦ exists_congr fun ys ↦ ?_
    have hL : (fun i : Fin k ↦ Fin.append ws ys (Fin.castAdd m i.castSucc)) =
        fun i ↦ ws i.castSucc := by funext i; simp
    have hLast : Fin.append ws ys (Fin.castAdd m (Fin.last k)) = ws (Fin.last k) := by simp
    have hR : ∀ j : Fin m, Fin.append ws ys (Fin.natAdd (k + 1) j) = ys j := fun j ↦ by simp
    simp only [hL, hLast, hR]
  refine IsHFSigmaPred.congr hEx fun ws ↦ ?_
  constructor
  · rintro ⟨ys, hys, hmem⟩
    have hdom : ∀ j, (gs j (fun i ↦ ws i.castSucc)).Dom := fun j ↦ Part.dom_iff_mem.mpr ⟨_, hys j⟩
    have hyeq : ys = fun j ↦ (gs j (fun i ↦ ws i.castSucc)).get (hdom j) :=
      funext fun j ↦ Part.mem_unique (hys j) (Part.get_mem (hdom j))
    rw [hyeq] at hmem
    change ws (Fin.last k) ∈ Part.bind ⟨∀ j, (gs j _).Dom, _⟩ id
    exact Part.mem_bind_iff.mpr ⟨_, ⟨hdom, rfl⟩, hmem⟩
  · intro hmem
    change ws (Fin.last k) ∈ Part.bind ⟨∀ j, (gs j _).Dom, _⟩ id at hmem
    rw [Part.mem_bind_iff] at hmem
    obtain ⟨p, ⟨hdom, rfl⟩, hpmem⟩ := hmem
    exact ⟨fun j ↦ (gs j (fun i ↦ ws i.castSucc)).get (hdom j),
      fun j ↦ Part.get_mem (hdom j), hpmem⟩

/-- Composition of a $\Sigma$-definable total function with a tuple of $\Sigma$-definable
total functions is $\Sigma$-definable. -/
theorem IsHFSigmaTotalFun.comp {A : Set (HFSet M)} {k m : ℕ}
    {f : (Fin m → HFSet M) → HFSet M} (hf : IsHFSigmaTotalFun L A f)
    {gs : Fin m → (Fin k → HFSet M) → HFSet M} (hgs : ∀ j, IsHFSigmaTotalFun L A (gs j)) :
    IsHFSigmaTotalFun L A (fun xs ↦ f (fun j ↦ gs j xs)) := by
  refine IsHFSigmaFun.congr (IsHFSigmaFun.comp hf hgs) fun xs ↦ ?_
  ext y
  simp [PFun.lift]

/-- Binary conditional branching for $\Sigma$-definable partial functions with a
$\Delta_0$-definable guard. -/
theorem IsHFSigmaFun.ite {A : Set (HFSet M)} {k : ℕ}
    {P : (Fin k → HFSet M) → Prop} [DecidablePred P] (hP : IsHFDelta0Pred L A P)
    {f g : (Fin k → HFSet M) →. HFSet M} (hf : IsHFSigmaFun L A f) (hg : IsHFSigmaFun L A g) :
    IsHFSigmaFun L A (fun xs ↦ if P xs then f xs else g xs) := by
  have hP_lift : IsHFSigmaPred L A (fun ws : Fin (k + 1) → HFSet M ↦
      P (fun i ↦ ws i.castSucc)) :=
    (hP.preimage_terms (fun i : Fin k ↦ &(i.castSucc))).isHFSigmaPred
  have hNP_lift : IsHFSigmaPred L A (fun ws : Fin (k + 1) → HFSet M ↦
      ¬ P (fun i ↦ ws i.castSucc)) :=
    (hP.not.preimage_terms (fun i : Fin k ↦ &(i.castSucc))).isHFSigmaPred
  refine IsHFSigmaPred.congr ((hP_lift.and hf).or (hNP_lift.and hg)) fun ws ↦ ?_
  by_cases h : P (fun i ↦ ws i.castSucc) <;> simp [h]

/-- Binary conditional branching for total $\Sigma$-definable functions with a
$\Delta_0$-definable guard. -/
theorem IsHFSigmaTotalFun.ite {A : Set (HFSet M)} {k : ℕ}
    {P : (Fin k → HFSet M) → Prop} [DecidablePred P] (hP : IsHFDelta0Pred L A P)
    {f g : (Fin k → HFSet M) → HFSet M}
    (hf : IsHFSigmaTotalFun L A f) (hg : IsHFSigmaTotalFun L A g) :
    IsHFSigmaTotalFun L A (fun xs ↦ if P xs then f xs else g xs) := by
  refine IsHFSigmaFun.congr (IsHFSigmaFun.ite hP hf hg) fun xs ↦ ?_
  by_cases h : P xs <;> simp [PFun.lift, h]

/-- Graph-to-function extraction: a partial function `f` is $\Sigma$-definable if its graph
is $\Sigma$-definable. -/
theorem IsHFSigmaFun.of_isHFSigmaPred_graph {A : Set (HFSet M)} {k : ℕ}
    {f : (Fin k → HFSet M) →. HFSet M}
    (h : IsHFSigmaPred L A (fun ws : Fin (k + 1) → HFSet M ↦
      ws (Fin.last k) ∈ f (fun i ↦ ws i.castSucc))) :
    IsHFSigmaFun L A f := h

/-- Partial function induced by a single-valued graph relation `G`. -/
@[expose] noncomputable def partOfFunctionalGraph {k : ℕ}
    (G : (Fin k → HFSet M) → HFSet M → Prop)
    (huniq : ∀ xs y₁ y₂, G xs y₁ → G xs y₂ → y₁ = y₂) :
    (Fin k → HFSet M) →. HFSet M :=
  fun xs ↦ ⟨∃ y, G xs y, fun h ↦ by
    let _ := huniq
    classical exact Classical.choose h⟩

/-- Membership characterization for `partOfFunctionalGraph`. -/
theorem mem_partOfFunctionalGraph_iff {k : ℕ} (G : (Fin k → HFSet M) → HFSet M → Prop)
    (huniq : ∀ xs y₁ y₂, G xs y₁ → G xs y₂ → y₁ = y₂) (xs : Fin k → HFSet M) (y : HFSet M) :
    y ∈ partOfFunctionalGraph G huniq xs ↔ G xs y := by
  constructor
  · rintro ⟨hdom, rfl⟩
    classical exact Classical.choose_spec hdom
  · intro hy
    refine ⟨⟨y, hy⟩, ?_⟩
    classical exact huniq xs _ y (Classical.choose_spec ⟨y, hy⟩) hy

/-- Every single-valued $\Sigma$-definable graph relation defines a $\Sigma$-definable partial
function. -/
theorem isHFSigmaFun_partOfFunctionalGraph {A : Set (HFSet M)} {k : ℕ}
    {G : (Fin k → HFSet M) → HFSet M → Prop}
    (huniq : ∀ xs y₁ y₂, G xs y₁ → G xs y₂ → y₁ = y₂)
    (hG : IsHFSigmaPred L A (fun ws : Fin (k + 1) → HFSet M ↦
      G (fun i ↦ ws i.castSucc) (ws (Fin.last k)))) :
    IsHFSigmaFun L A (partOfFunctionalGraph G huniq) :=
  IsHFSigmaPred.congr hG fun _ ↦ (mem_partOfFunctionalGraph_iff G huniq _ _).symm

end ClosureLaws

/-! ### 3. $\Sigma$-Definability of Set-Theoretic Constructors on `HFSet M` -/

section SetConstructors

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Membership `x ∈ s` as a binary $\Delta_0$-definable predicate on `HFSet M`. -/
theorem isHFDelta0Pred_mem (A : Set (HFSet M)) :
    IsHFDelta0Pred L A (fun xs : Fin 2 → HFSet M ↦ xs 0 ∈ xs 1) :=
  isHFDelta0Pred_term_mem A &(0) &(1)

/-- Equality `x = y` as a binary $\Delta_0$-definable predicate on `HFSet M`. -/
theorem isHFDelta0Pred_eq (A : Set (HFSet M)) :
    IsHFDelta0Pred L A (fun xs : Fin 2 → HFSet M ↦ xs 0 = xs 1) :=
  isHFDelta0Pred_term_eq A &(0) &(1)

/-- Urelement predicate `x.isAtom` as a unary $\Delta_0$-definable predicate on `HFSet M`. -/
theorem isHFDelta0Pred_isAtom (A : Set (HFSet M)) :
    IsHFDelta0Pred L A (fun xs : Fin 1 → HFSet M ↦ (xs 0).isAtom) :=
  isHFDelta0Pred_term_isAtom A &(0)

/-- Set predicate `x.isSet` as a unary $\Delta_0$-definable predicate on `HFSet M`. -/
theorem isHFDelta0Pred_isSet (A : Set (HFSet M)) :
    IsHFDelta0Pred L A (fun xs : Fin 1 → HFSet M ↦ (xs 0).isSet) :=
  isHFDelta0Pred_term_isSet A &(0)

/-- Subset relation `s.isSet ∧ t.isSet ∧ ∀ x ∈ s, x ∈ t` as a binary $\Delta_0$-definable
predicate on `HFSet M`. -/
theorem isHFDelta0Pred_subset (A : Set (HFSet M)) :
    IsHFDelta0Pred L A (fun xs : Fin 2 → HFSet M ↦
      (xs 0).isSet ∧ (xs 1).isSet ∧ ∀ x ∈ xs 0, x ∈ xs 1) := by
  refine (isHFDelta0Pred_isSet A).preimage_terms ![&(0)] |>.and ?_
  refine (isHFDelta0Pred_isSet A).preimage_terms ![&(1)] |>.and ?_
  refine (isHFDelta0Pred_mem A).preimage_terms ![&(2), &(1)] |>.bdAllMem_term &(0) |>.congr
    fun xs ↦ forall_congr' fun x ↦ imp_congr (by simp) (by simp [Fin.snoc])

/-- `insert x s` is a $\Sigma$-definable total binary function on `HFSet M`. -/
theorem isHFSigmaFun_insert (A : Set (HFSet M)) :
    IsHFSigmaTotalFun L A (fun xs : Fin 2 → HFSet M ↦ Insert.insert (xs 0) (xs 1)) := by
  rw [isHFSigmaTotalFun_iff]
  have hGraph : IsHFDelta0Pred L A (fun ws : Fin 3 → HFSet M ↦
      (ws 2).isSet ∧ ws 0 ∈ ws 2 ∧
        (∀ z ∈ ws 2, z = ws 0 ∨ ((ws 1).isSet ∧ z ∈ ws 1)) ∧
        ((ws 1).isSet → ∀ z ∈ ws 1, z ∈ ws 2)) := by
    have h0 : IsHFDelta0Pred L A (fun ws : Fin 3 → HFSet M ↦ (ws 2).isSet) :=
      (isHFDelta0Pred_isSet A).preimage_terms ![&(2)]
    have h1 : IsHFDelta0Pred L A (fun ws : Fin 3 → HFSet M ↦ ws 0 ∈ ws 2) :=
      (isHFDelta0Pred_mem A).preimage_terms ![&(0), &(2)]
    have h2Body : IsHFDelta0Pred L A (fun zs : Fin 4 → HFSet M ↦
        zs 3 = zs 0 ∨ ((zs 1).isSet ∧ zs 3 ∈ zs 1)) :=
      ((isHFDelta0Pred_eq A).preimage_terms ![&(3), &(0)]).or
        (((isHFDelta0Pred_isSet A).preimage_terms ![&(1)]).and
          ((isHFDelta0Pred_mem A).preimage_terms ![&(3), &(1)]))
    have h2 : IsHFDelta0Pred L A (fun ws : Fin 3 → HFSet M ↦
        ∀ z ∈ ws 2, z = ws 0 ∨ ((ws 1).isSet ∧ z ∈ ws 1)) :=
      (h2Body.bdAllMem_term &(2)).congr fun ws ↦ forall_congr' fun z ↦
        imp_congr (by simp) (by simp [Fin.snoc])
    have h3Body : IsHFDelta0Pred L A (fun ws : Fin 3 → HFSet M ↦ ∀ z ∈ ws 1, z ∈ ws 2) :=
      (((isHFDelta0Pred_mem A).preimage_terms ![&(3), &(2)]).bdAllMem_term &(1)).congr fun ws ↦
        forall_congr' fun z ↦ imp_congr (by simp) (by
          have hlast : (@Fin.snoc 3 (fun _ ↦ HFSet M) ws z) 3 = z := rfl
          have h2' : (@Fin.snoc 3 (fun _ ↦ HFSet M) ws z) 2 = ws 2 := rfl
          simp [hlast, h2'])
    have h3 : IsHFDelta0Pred L A (fun ws : Fin 3 → HFSet M ↦
        (ws 1).isSet → ∀ z ∈ ws 1, z ∈ ws 2) :=
      (((isHFDelta0Pred_isSet A).preimage_terms ![&(1)]).not.or h3Body).congr fun ws ↦ by tauto
    exact h0.and (h1.and (h2.and h3))
  obtain ⟨φ, hφ, hreal⟩ := hGraph
  refine ⟨φ, hφ.isHFSigma, fun xs y ↦ ?_⟩
  rw [← hreal (Fin.snoc xs y)]
  have h0 : (@Fin.snoc 2 (fun _ ↦ HFSet M) xs y) 0 = xs 0 := rfl
  have h1 : (@Fin.snoc 2 (fun _ ↦ HFSet M) xs y) 1 = xs 1 := rfl
  have h2 : (@Fin.snoc 2 (fun _ ↦ HFSet M) xs y) 2 = y := rfl
  dsimp only; rw [h0, h1, h2]
  constructor
  · rintro rfl
    exact ⟨isSet_insert _ _, (mem_insert_iff _ _ _).mpr (Or.inl rfl),
      fun z hz ↦ (mem_insert_iff z (xs 0) (xs 1)).mp hz,
      fun hs z hz ↦ (mem_insert_iff z (xs 0) (xs 1)).mpr (Or.inr ⟨hs, hz⟩)⟩
  · rintro ⟨hySet, hy0, hFwd, hBwd⟩
    apply HFSet.ext (isSet_insert _ _) hySet
    intro z; rw [mem_insert_iff]
    exact ⟨fun | .inl hz => hz ▸ hy0 | .inr ⟨hs, hz⟩ => hBwd hs z hz, hFwd z⟩

/-- Singleton `{x}` is a $\Sigma$-definable total unary function on `HFSet M`. -/
theorem isHFSigmaFun_singleton (A : Set (HFSet M)) :
    IsHFSigmaTotalFun L A (fun xs : Fin 1 → HFSet M ↦ ({xs 0} : HFSet M)) := by
  refine IsHFSigmaTotalFun.congr ((isHFSigmaFun_insert A).comp
    (gs := ![fun xs ↦ xs 0, fun _ ↦ (∅ : HFSet M)]) ?_) fun xs ↦ rfl
  intro j; fin_cases j
  · exact isHFSigmaTotalFun_proj A 0
  · exact isHFSigmaTotalFun_empty A 1

/-- Unordered pair `upair x y = {x, y}` is a $\Sigma$-definable total binary function on
`HFSet M`. -/
theorem isHFSigmaFun_upair (A : Set (HFSet M)) :
    IsHFSigmaTotalFun L A (fun xs : Fin 2 → HFSet M ↦ upair (xs 0) (xs 1)) := by
  have hs1 : IsHFSigmaTotalFun L A (fun xs : Fin 2 → HFSet M ↦ ({xs 1} : HFSet M)) :=
    (isHFSigmaFun_singleton A).comp (gs := ![fun xs ↦ xs 1]) fun j ↦ by
      fin_cases j; exact isHFSigmaTotalFun_proj A 1
  refine IsHFSigmaTotalFun.congr ((isHFSigmaFun_insert A).comp
    (gs := ![fun xs ↦ xs 0, fun xs ↦ ({xs 1} : HFSet M)]) ?_) fun xs ↦ rfl
  intro j; fin_cases j
  · exact isHFSigmaTotalFun_proj A 0
  · exact hs1

/-- Kuratowski ordered pair `pair x y = {{x}, {x, y}}` is a $\Sigma$-definable total binary
function on `HFSet M`. -/
theorem isHFSigmaFun_pair (A : Set (HFSet M)) :
    IsHFSigmaTotalFun L A (fun xs : Fin 2 → HFSet M ↦ pair (xs 0) (xs 1)) := by
  have hs0 : IsHFSigmaTotalFun L A (fun xs : Fin 2 → HFSet M ↦ ({xs 0} : HFSet M)) :=
    (isHFSigmaFun_singleton A).comp (gs := ![fun xs ↦ xs 0]) fun j ↦ by
      fin_cases j; exact isHFSigmaTotalFun_proj A 0
  refine IsHFSigmaTotalFun.congr ((isHFSigmaFun_upair A).comp
    (gs := ![fun xs ↦ ({xs 0} : HFSet M), fun xs ↦ upair (xs 0) (xs 1)]) ?_) fun xs ↦ rfl
  intro j; fin_cases j
  · exact hs0
  · exact isHFSigmaFun_upair A

private theorem mem_pair_iff_local {M : Type w} (z x y : HFSet M) :
    z ∈ pair x y ↔ z = ({x} : HFSet M) ∨ z = upair x y :=
  mem_upair_iff z ({x}) (upair x y)

/-- Tuple pairing predicate `z = pair x y` is $\Delta_0$-definable. -/
theorem isHFDelta0Pred_eq_pair (A : Set (HFSet M)) :
    IsHFDelta0Pred L A (fun xs : Fin 3 → HFSet M ↦ xs 2 = pair (xs 0) (xs 1)) := by
  have hGraph : IsHFDelta0Pred L A (fun xs : Fin 3 → HFSet M ↦
      (xs 2).isSet ∧
      (∃ u ∈ xs 2, u.isSet ∧ xs 0 ∈ u ∧ ∀ w ∈ u, w = xs 0) ∧
      (∃ v ∈ xs 2, v.isSet ∧ xs 0 ∈ v ∧ xs 1 ∈ v ∧ ∀ w ∈ v, w = xs 0 ∨ w = xs 1) ∧
      (∀ z ∈ xs 2, (z.isSet ∧ xs 0 ∈ z ∧ ∀ w ∈ z, w = xs 0) ∨
        (z.isSet ∧ xs 0 ∈ z ∧ xs 1 ∈ z ∧ ∀ w ∈ z, w = xs 0 ∨ w = xs 1))) := by
    have hSet2 : IsHFDelta0Pred L A (fun xs : Fin 3 → HFSet M ↦ (xs 2).isSet) :=
      (isHFDelta0Pred_isSet A).preimage_terms ![&(2)]
    have isSing0 : IsHFDelta0Pred L A (fun zs : Fin 4 → HFSet M ↦
        (zs 3).isSet ∧ zs 0 ∈ zs 3 ∧ ∀ w ∈ zs 3, w = zs 0) :=
      ((isHFDelta0Pred_isSet A).preimage_terms ![&(3)]).and
        (((isHFDelta0Pred_mem A).preimage_terms ![&(0), &(3)]).and
          ((((isHFDelta0Pred_eq A).preimage_terms ![&(4), &(0)]).bdAllMem_term &(3)).congr
            fun zs ↦ forall_congr' fun w ↦ imp_congr (by simp) (by simp [Fin.snoc])))
    have isUpair01 : IsHFDelta0Pred L A (fun zs : Fin 4 → HFSet M ↦
        (zs 3).isSet ∧ zs 0 ∈ zs 3 ∧ zs 1 ∈ zs 3 ∧ ∀ w ∈ zs 3, w = zs 0 ∨ w = zs 1) := by
      refine ((isHFDelta0Pred_isSet A).preimage_terms ![&(3)]).and ?_
      refine ((isHFDelta0Pred_mem A).preimage_terms ![&(0), &(3)]).and ?_
      refine ((isHFDelta0Pred_mem A).preimage_terms ![&(1), &(3)]).and ?_
      have hBody : IsHFDelta0Pred L A (fun ws : Fin 5 → HFSet M ↦ ws 4 = ws 0 ∨ ws 4 = ws 1) :=
        ((isHFDelta0Pred_eq A).preimage_terms ![&(4), &(0)]).or
          ((isHFDelta0Pred_eq A).preimage_terms ![&(4), &(1)])
      exact (hBody.bdAllMem_term &(3)).congr fun zs ↦
        forall_congr' fun w ↦ imp_congr (by simp) (by simp [Fin.snoc])
    have hU : IsHFDelta0Pred L A (fun xs : Fin 3 → HFSet M ↦
        ∃ u ∈ xs 2, u.isSet ∧ xs 0 ∈ u ∧ ∀ w ∈ u, w = xs 0) :=
      (isSing0.bdExMem_term &(2)).congr fun xs ↦ exists_congr fun u ↦ by simp [Fin.snoc]
    have hV : IsHFDelta0Pred L A (fun xs : Fin 3 → HFSet M ↦
        ∃ v ∈ xs 2, v.isSet ∧ xs 0 ∈ v ∧ xs 1 ∈ v ∧ ∀ w ∈ v, w = xs 0 ∨ w = xs 1) :=
      (isUpair01.bdExMem_term &(2)).congr fun xs ↦ exists_congr fun v ↦ by simp [Fin.snoc]
    have hAll : IsHFDelta0Pred L A (fun xs : Fin 3 → HFSet M ↦
        ∀ z ∈ xs 2, (z.isSet ∧ xs 0 ∈ z ∧ ∀ w ∈ z, w = xs 0) ∨
          (z.isSet ∧ xs 0 ∈ z ∧ xs 1 ∈ z ∧ ∀ w ∈ z, w = xs 0 ∨ w = xs 1)) :=
      ((isSing0.or isUpair01).bdAllMem_term &(2)).congr fun xs ↦
        forall_congr' fun z ↦ imp_congr (by simp) (by simp [Fin.snoc])
    exact hSet2.and (hU.and (hV.and hAll))
  refine hGraph.congr fun xs ↦ ?_
  constructor
  · rintro ⟨hzSet, ⟨u, hu, huSet, hu0, huAll⟩, ⟨v, hv, hvSet, hv0, hv1, hvAll⟩, hAll⟩
    have hueq : u = ({xs 0} : HFSet M) :=
      HFSet.ext huSet (isSet_singleton _) fun w ↦ by
        simp only [mem_singleton_iff]; exact ⟨huAll w, fun h ↦ h ▸ hu0⟩
    have hveq : v = upair (xs 0) (xs 1) :=
      HFSet.ext hvSet (isSet_upair _ _) fun w ↦ by
        simp only [mem_upair_iff]
        exact ⟨hvAll w, fun | .inl h => h ▸ hv0 | .inr h => h ▸ hv1⟩
    apply HFSet.ext hzSet (isSet_pair _ _)
    intro z; rw [mem_pair_iff_local]
    constructor
    · intro hz
      rcases hAll z hz with ⟨hzs, hz0, hzAll⟩ | ⟨hzs, hz0, hz1, hzAll⟩
      · left; exact HFSet.ext hzs (isSet_singleton _) fun w ↦ by
          simp only [mem_singleton_iff]; exact ⟨hzAll w, fun h ↦ h ▸ hz0⟩
      · right; exact HFSet.ext hzs (isSet_upair _ _) fun w ↦ by
          simp only [mem_upair_iff]
          exact ⟨hzAll w, fun | .inl h => h ▸ hz0 | .inr h => h ▸ hz1⟩
    · rintro (rfl | rfl)
      · exact hueq ▸ hu
      · exact hveq ▸ hv
  · rintro heq; rw [heq]
    refine ⟨isSet_pair _ _,
      ⟨{xs 0}, (mem_pair_iff_local _ _ _).mpr (Or.inl rfl), isSet_singleton _, by simp, by simp⟩,
      ⟨upair (xs 0) (xs 1), (mem_pair_iff_local _ _ _).mpr (Or.inr rfl), isSet_upair _ _,
        by simp, by simp, by simp⟩,
      fun z hz ↦ ?_⟩
    rw [mem_pair_iff_local] at hz
    rcases hz with rfl | rfl
    · left; exact ⟨isSet_singleton _, by simp, by simp⟩
    · right; exact ⟨isSet_upair _ _, by simp, by simp, by simp⟩

/-- First projection of a Kuratowski pair (totalized to `∅` on non-pairs). -/
@[expose] noncomputable def hfFst {M : Type w} (z : HFSet M) : HFSet M :=
  let _ := Classical.propDecidable
  if h : ∃ x y : HFSet M, z = pair x y then Classical.choose h else ∅

/-- Second projection of a Kuratowski pair (totalized to `∅` on non-pairs). -/
@[expose] noncomputable def hfSnd {M : Type w} (z : HFSet M) : HFSet M :=
  let _ := Classical.propDecidable
  if h : ∃ x y : HFSet M, z = pair x y then Classical.choose (Classical.choose_spec h) else ∅

@[simp] theorem hfFst_pair {M : Type w} (x y : HFSet M) : hfFst (pair x y) = x := by
  classical
  have h : ∃ a b : HFSet M, pair x y = pair a b := ⟨x, y, rfl⟩
  change (if h' : ∃ a b : HFSet M, pair x y = pair a b then Classical.choose h' else ∅) = x
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨b, hb⟩ := Classical.choose_spec h
  exact (pair_inj.mp hb).1.symm

@[simp] theorem hfSnd_pair {M : Type w} (x y : HFSet M) : hfSnd (pair x y) = y := by
  classical
  have h : ∃ a b : HFSet M, pair x y = pair a b := ⟨x, y, rfl⟩
  change (if h' : ∃ a b : HFSet M, pair x y = pair a b then
    Classical.choose (Classical.choose_spec h') else ∅) = y
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hb := Classical.choose_spec (Classical.choose_spec h)
  exact (pair_inj.mp hb).2.symm

private theorem isHFDelta0Pred_isPair (A : Set (HFSet M)) :
    IsHFDelta0Pred L A (fun ws : Fin 2 → HFSet M ↦
      ∃ u ∈ ws 0, ∃ x ∈ u, ∃ v ∈ ws 0, ∃ y' ∈ v, ws 0 = pair x y') := by
  have hBody : IsHFDelta0Pred L A (fun zs : Fin 6 → HFSet M ↦ zs 0 = pair (zs 3) (zs 5)) :=
    (isHFDelta0Pred_eq_pair A).preimage_terms ![&(3), &(5), &(0)]
  have h3 : IsHFDelta0Pred L A (fun zs : Fin 5 → HFSet M ↦
      ∃ y' ∈ zs 4, zs 0 = pair (zs 3) y') :=
    (hBody.bdExMem_term &(4)).congr fun zs ↦ exists_congr fun y' ↦ by
      have h5 : (@Fin.snoc 5 (fun _ ↦ HFSet M) zs y') 5 = y' := rfl
      have h3' : (@Fin.snoc 5 (fun _ ↦ HFSet M) zs y') 3 = zs 3 := rfl
      have h0 : (@Fin.snoc 5 (fun _ ↦ HFSet M) zs y') 0 = zs 0 := rfl
      simp [h5, h3', h0]
  have h2 : IsHFDelta0Pred L A (fun zs : Fin 4 → HFSet M ↦
      ∃ v ∈ zs 0, ∃ y' ∈ v, zs 0 = pair (zs 3) y') :=
    (h3.bdExMem_term &(0)).congr fun zs ↦ exists_congr fun v ↦ by
      have h4 : (@Fin.snoc 4 (fun _ ↦ HFSet M) zs v) 4 = v := rfl
      have h3' : (@Fin.snoc 4 (fun _ ↦ HFSet M) zs v) 3 = zs 3 := rfl
      have h0 : (@Fin.snoc 4 (fun _ ↦ HFSet M) zs v) 0 = zs 0 := rfl
      simp [h4, h3', h0]
  have h1 : IsHFDelta0Pred L A (fun zs : Fin 3 → HFSet M ↦
      ∃ x ∈ zs 2, ∃ v ∈ zs 0, ∃ y' ∈ v, zs 0 = pair x y') :=
    (h2.bdExMem_term &(2)).congr fun zs ↦ exists_congr fun x ↦ by simp [Fin.snoc]
  exact (h1.bdExMem_term &(0)).congr fun ws ↦ exists_congr fun u ↦ by simp [Fin.snoc]

/-- `hfFst` is a $\Sigma$-definable total unary function on `HFSet M`. -/
theorem isHFSigmaFun_hfFst (A : Set (HFSet M)) :
    IsHFSigmaTotalFun L A (fun xs : Fin 1 → HFSet M ↦ hfFst (xs 0)) := by
  rw [isHFSigmaTotalFun_iff]
  have hExistsPair := isHFDelta0Pred_isPair (L := L) A
  have hMatchFst : IsHFDelta0Pred L A (fun ws : Fin 2 → HFSet M ↦
      ∃ u ∈ ws 0, u.isSet ∧ ws 1 ∈ u ∧ ∀ w ∈ u, w = ws 1) := by
    have hBody : IsHFDelta0Pred L A (fun zs : Fin 3 → HFSet M ↦
        (zs 2).isSet ∧ zs 1 ∈ zs 2 ∧ ∀ w ∈ zs 2, w = zs 1) := by
      refine ((isHFDelta0Pred_isSet A).preimage_terms ![&(2)]).and ?_
      refine ((isHFDelta0Pred_mem A).preimage_terms ![&(1), &(2)]).and ?_
      exact (((isHFDelta0Pred_eq A).preimage_terms ![&(3), &(1)]).bdAllMem_term &(2)).congr
        fun zs ↦ forall_congr' fun w ↦ imp_congr (by simp) (by simp [Fin.snoc])
    exact (hBody.bdExMem_term &(0)).congr fun ws ↦ exists_congr fun u ↦ by simp [Fin.snoc]
  have hGraph : IsHFDelta0Pred L A (fun ws : Fin 2 → HFSet M ↦
      (∃ u ∈ ws 0, ∃ x ∈ u, ∃ v ∈ ws 0, ∃ y' ∈ v, ws 0 = pair x y') ∧
        (∃ u ∈ ws 0, u.isSet ∧ ws 1 ∈ u ∧ ∀ w ∈ u, w = ws 1) ∨
      ¬ (∃ u ∈ ws 0, ∃ x ∈ u, ∃ v ∈ ws 0, ∃ y' ∈ v, ws 0 = pair x y') ∧ ws 1 = ∅) :=
    (hExistsPair.and hMatchFst).or
      (hExistsPair.not.and ((isHFDelta0Pred_eq A).preimage_terms ![&(1), emptyTerm L _]))
  obtain ⟨φ, hφ, hreal⟩ := hGraph
  refine ⟨φ, hφ.isHFSigma, fun xs y ↦ ?_⟩
  rw [← hreal (Fin.snoc xs y)]
  have h0 : (@Fin.snoc 1 (fun _ ↦ HFSet M) xs y) 0 = xs 0 := rfl
  have h1 : (@Fin.snoc 1 (fun _ ↦ HFSet M) xs y) 1 = y := rfl
  dsimp only; rw [h0, h1]
  have hpair_iff : (∃ x y' : HFSet M, xs 0 = pair x y') ↔
      ∃ u ∈ xs 0, ∃ x ∈ u, ∃ v ∈ xs 0, ∃ y' ∈ v, xs 0 = pair x y' :=
    ⟨fun ⟨x, y', h⟩ ↦ h ▸ ⟨{x}, (mem_pair_iff_local _ _ _).mpr (Or.inl rfl), x, by simp,
      upair x y', (mem_pair_iff_local _ _ _).mpr (Or.inr rfl), y', by simp, rfl⟩,
      fun ⟨_, _, x, _, _, _, y', _, h⟩ ↦ ⟨x, y', h⟩⟩
  classical
  by_cases hp : ∃ x y' : HFSet M, xs 0 = pair x y'
  · have hp' := hpair_iff.mp hp
    obtain ⟨a, b, hab⟩ := hp
    rw [hab, hfFst_pair]
    constructor
    · rintro rfl; left; exact ⟨hab ▸ hp', {a}, (mem_pair_iff_local _ _ _).mpr (Or.inl rfl),
        isSet_singleton _, by simp, by simp⟩
    · rintro (⟨_, u, hu, huSet, huMem, huAll⟩ | ⟨hnot, _⟩)
      · have hueq : u = ({y} : HFSet M) :=
          HFSet.ext huSet (isSet_singleton _) fun w ↦ by
            simp only [mem_singleton_iff]; exact ⟨huAll w, fun h ↦ h ▸ huMem⟩
        rw [mem_pair_iff_local] at hu
        rcases hu with hu1 | hu2
        · have hy_mem : y ∈ ({a} : HFSet M) :=
            (hu1.symm.trans hueq) ▸ (mem_singleton_iff y y).mpr rfl
          exact ((mem_singleton_iff y a).mp hy_mem).symm
        · have ha_mem : a ∈ ({y} : HFSet M) :=
            (hu2.symm.trans hueq) ▸ (mem_upair_iff a a b).mpr (Or.inl rfl)
          exact (mem_singleton_iff a y).mp ha_mem
      · exact (hnot (hab ▸ hp')).elim
  · have hp' : ¬ ∃ u ∈ xs 0, ∃ x ∈ u, ∃ v ∈ xs 0, ∃ y' ∈ v, xs 0 = pair x y' :=
      fun h ↦ hp (hpair_iff.mpr h)
    have hfst : hfFst (xs 0) = ∅ := by simp [hfFst, hp]
    rw [hfst]
    exact ⟨fun | rfl => Or.inr ⟨hp', rfl⟩,
      fun | .inl ⟨h, _⟩ => (hp' h).elim | .inr ⟨_, rfl⟩ => rfl⟩

/-- `hfSnd` is a $\Sigma$-definable total unary function on `HFSet M`. -/
theorem isHFSigmaFun_hfSnd (A : Set (HFSet M)) :
    IsHFSigmaTotalFun L A (fun xs : Fin 1 → HFSet M ↦ hfSnd (xs 0)) := by
  rw [isHFSigmaTotalFun_iff]
  have hExistsPair := isHFDelta0Pred_isPair (L := L) A
  have hMatchSnd : IsHFDelta0Pred L A (fun ws : Fin 2 → HFSet M ↦
      ∃ u ∈ ws 0, ∃ x ∈ u, ws 0 = pair x (ws 1)) := by
    have hBody : IsHFDelta0Pred L A (fun zs : Fin 4 → HFSet M ↦ zs 0 = pair (zs 3) (zs 1)) :=
      (isHFDelta0Pred_eq_pair A).preimage_terms ![&(3), &(1), &(0)]
    have h1 : IsHFDelta0Pred L A (fun zs : Fin 3 → HFSet M ↦
        ∃ x ∈ zs 2, zs 0 = pair x (zs 1)) :=
      (hBody.bdExMem_term &(2)).congr fun zs ↦ exists_congr fun x ↦ by simp [Fin.snoc]
    exact (h1.bdExMem_term &(0)).congr fun ws ↦ exists_congr fun u ↦ by simp [Fin.snoc]
  have hGraph : IsHFDelta0Pred L A (fun ws : Fin 2 → HFSet M ↦
      (∃ u ∈ ws 0, ∃ x ∈ u, ∃ v ∈ ws 0, ∃ y' ∈ v, ws 0 = pair x y') ∧
        (∃ u ∈ ws 0, ∃ x ∈ u, ws 0 = pair x (ws 1)) ∨
      ¬ (∃ u ∈ ws 0, ∃ x ∈ u, ∃ v ∈ ws 0, ∃ y' ∈ v, ws 0 = pair x y') ∧ ws 1 = ∅) :=
    (hExistsPair.and hMatchSnd).or
      (hExistsPair.not.and ((isHFDelta0Pred_eq A).preimage_terms ![&(1), emptyTerm L _]))
  obtain ⟨φ, hφ, hreal⟩ := hGraph
  refine ⟨φ, hφ.isHFSigma, fun xs y ↦ ?_⟩
  rw [← hreal (Fin.snoc xs y)]
  have h0 : (@Fin.snoc 1 (fun _ ↦ HFSet M) xs y) 0 = xs 0 := rfl
  have h1 : (@Fin.snoc 1 (fun _ ↦ HFSet M) xs y) 1 = y := rfl
  dsimp only; rw [h0, h1]
  have hpair_iff : (∃ x y' : HFSet M, xs 0 = pair x y') ↔
      ∃ u ∈ xs 0, ∃ x ∈ u, ∃ v ∈ xs 0, ∃ y' ∈ v, xs 0 = pair x y' :=
    ⟨fun ⟨x, y', h⟩ ↦ h ▸ ⟨{x}, (mem_pair_iff_local _ _ _).mpr (Or.inl rfl), x, by simp,
      upair x y', (mem_pair_iff_local _ _ _).mpr (Or.inr rfl), y', by simp, rfl⟩,
      fun ⟨_, _, x, _, _, _, y', _, h⟩ ↦ ⟨x, y', h⟩⟩
  classical
  by_cases hp : ∃ x y' : HFSet M, xs 0 = pair x y'
  · have hp' := hpair_iff.mp hp
    obtain ⟨a, b, hab⟩ := hp
    rw [hab, hfSnd_pair]
    constructor
    · rintro rfl; left
      exact ⟨hab ▸ hp', {a}, (mem_pair_iff_local _ _ _).mpr (Or.inl rfl), a, by simp, rfl⟩
    · rintro (⟨_, _, _, x, _, h⟩ | ⟨hnot, _⟩)
      · exact (pair_inj.mp h).2
      · exact (hnot (hab ▸ hp')).elim
  · have hp' : ¬ ∃ u ∈ xs 0, ∃ x ∈ u, ∃ v ∈ xs 0, ∃ y' ∈ v, xs 0 = pair x y' :=
      fun h ↦ hp (hpair_iff.mpr h)
    have hsnd : hfSnd (xs 0) = ∅ := by simp [hfSnd, hp]
    rw [hsnd]
    exact ⟨fun | rfl => Or.inr ⟨hp', rfl⟩,
      fun | .inl ⟨h, _⟩ => (hp' h).elim | .inr ⟨_, rfl⟩ => rfl⟩

/-- The set of von Neumann ordinals `isNat` is $\Delta_0$-definable in `HFSet M`. -/
theorem isHFDelta0Pred_isNat (A : Set (HFSet M)) :
    IsHFDelta0Pred L A (fun xs : Fin 1 → HFSet M ↦ (xs 0).isNat) := by
  have hOrd : ∀ s : HFSet M,
      (s.isSet ∧ (∀ y ∈ s, y.isSet ∧ ∀ z ∈ y, z ∈ s) ∧
        (∀ y ∈ s, ∀ z ∈ s, y = z ∨ y ∈ z ∨ z ∈ y) ∧
        (∀ y ∈ s, ∀ z ∈ y, ∀ w ∈ z, w ∈ y) ∧
        (∀ y ∈ s, ∀ u ∈ y, ∀ v ∈ y, u = v ∨ u ∈ v ∨ v ∈ u) ∧
        (∀ y ∈ s, ∀ z ∈ y, z.isSet)) ↔ s.isNat := by
    intro s; constructor
    · rintro ⟨hsSet, hsTrans, hsTot, hsEltTrans, hsEltTot, hsEltSet⟩
      induction s using HFSet.mem_induction with
      | h s ih =>
        by_cases hne : ∃ y, y ∈ s
        · let F := s.memFinset
          have hFne : F.Nonempty := let ⟨y, hy⟩ := hne; ⟨y, mem_memFinset.mpr hy⟩
          have hMax : ∃ m ∈ s, ∀ y ∈ s, y = m ∨ y ∈ m := by
            classical
            have hwf : ∀ t : Finset (HFSet M), t.Nonempty → t ⊆ s.memFinset →
                ∃ m ∈ t, ∀ y ∈ t, y = m ∨ y ∈ m := by
              intro t ht hts
              induction hn : t.card generalizing t with
              | zero =>
                rw [Finset.card_eq_zero] at hn; subst hn
                exact (Finset.not_nonempty_empty ht).elim
              | succ k ihk =>
                obtain ⟨u, hut⟩ := ht
                by_cases hk0 : k = 0
                · subst hk0
                  obtain ⟨w, htw⟩ := Finset.card_eq_one.mp hn
                  exact ⟨w, by simp [htw], fun y hy ↦ Or.inl (by simpa [htw] using hy)⟩
                · have her : (t.erase u).Nonempty := by
                    rw [Finset.nonempty_iff_ne_empty]; intro he
                    have : (t.erase u).card = 0 := by rw [he]; rfl
                    rw [Finset.card_erase_of_mem hut, hn] at this; omega
                  have hcard' : (t.erase u).card = k := by
                    rw [Finset.card_erase_of_mem hut, hn]; simp
                  obtain ⟨m, hm, hmAll⟩ := ihk (t.erase u) her
                    ((Finset.erase_subset u t).trans hts) hcard'
                  have hm_t : m ∈ t := Finset.erase_subset u t hm
                  have hu_s : u ∈ s := mem_memFinset.mp (hts hut)
                  have hm_s : m ∈ s := mem_memFinset.mp (hts hm_t)
                  rcases hsTot u hu_s m hm_s with rfl | hum | hmu
                  · refine ⟨u, hut, fun y hy ↦ ?_⟩
                    by_cases hyu : y = u; · exact Or.inl hyu
                    · exact hmAll y (Finset.mem_erase.mpr ⟨hyu, hy⟩)
                  · refine ⟨m, hm_t, fun y hy ↦ ?_⟩
                    by_cases hyu : y = u; · exact Or.inr (hyu ▸ hum)
                    · exact hmAll y (Finset.mem_erase.mpr ⟨hyu, hy⟩)
                  · refine ⟨u, hut, fun y hy ↦ ?_⟩
                    by_cases hyu : y = u; · exact Or.inl hyu
                    · rcases hmAll y (Finset.mem_erase.mpr ⟨hyu, hy⟩) with rfl | hym
                      · exact Or.inr hmu
                      · right
                        have hy_s : y ∈ s := mem_memFinset.mp (hts hy)
                        rcases hsTot y hy_s u hu_s with hyu' | hyu' | huy'
                        · exact (hyu hyu').elim
                        · exact hyu'
                        · exact (mem_asymm hmu (hsEltTrans m hm_s y hym u huy')).elim
            obtain ⟨m, hmF, hmAll⟩ := hwf F hFne (Finset.Subset.refl _)
            exact ⟨m, mem_memFinset.mp hmF, fun y hy ↦ hmAll y (mem_memFinset.mpr hy)⟩
          obtain ⟨m, hm, hmMax⟩ := hMax
          obtain ⟨n, hmn⟩ : m.isNat :=
            ih m hm (hsTrans m hm).1
              (fun y hy ↦ ⟨hsEltSet m hm y hy, fun z hz ↦ hsEltTrans m hm y hy z hz⟩)
              (hsEltTot m hm)
              (fun y hy ↦ hsEltTrans y ((hsTrans m hm).2 y hy))
              (fun y hy ↦ hsEltTot y ((hsTrans m hm).2 y hy))
              (fun y hy ↦ hsEltSet y ((hsTrans m hm).2 y hy))
          rw [← hmn] at hm
          refine ⟨n + 1, HFSet.ext (isSet_nat (n + 1)) hsSet fun y ↦ ?_⟩
          rw [nat_succ, mem_insert_of_isSet (isSet_nat n)]
          constructor
          · rintro (rfl | hy)
            · exact hm
            · exact (hsTrans (nat n) hm).2 y hy
          · intro hy
            rcases hmMax y hy with rfl | hyn
            · exact Or.inl hmn.symm
            · exact Or.inr (hmn ▸ hyn)
        · refine ⟨0, HFSet.ext isSet_empty hsSet fun y ↦ ?_⟩
          have : ∀ y, ¬ y ∈ (∅ : HFSet M) := fun _ ↦ notMem_empty _
          exact ⟨fun hy ↦ (this y hy).elim, fun hy ↦ (hne ⟨y, hy⟩).elim⟩
    · rintro ⟨n, rfl⟩
      refine ⟨isSet_nat n, fun y hy ↦ ?_, fun y hy z hz ↦ ?_,
        fun y hy z hz w hw ↦ ?_, fun y hy u hu v hv ↦ ?_, fun y hy z hz ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_nat_iff.mp hy
        exact ⟨isSet_nat i, fun z hz ↦ let ⟨j, hj, h⟩ := mem_nat_iff.mp hz;
          h ▸ nat_mem_nat_iff.mpr (hj.trans hi)⟩
      · obtain ⟨i, _, rfl⟩ := mem_nat_iff.mp hy; obtain ⟨j, _, rfl⟩ := mem_nat_iff.mp hz
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact Or.inr (Or.inl (nat_mem_nat_iff.mpr hij))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (nat_mem_nat_iff.mpr hij))
      · obtain ⟨i, _, rfl⟩ := mem_nat_iff.mp hy; obtain ⟨j, hj, rfl⟩ := mem_nat_iff.mp hz
        obtain ⟨k, hk, rfl⟩ := mem_nat_iff.mp hw; exact nat_mem_nat_iff.mpr (hk.trans hj)
      · obtain ⟨_, _, rfl⟩ := mem_nat_iff.mp hy; obtain ⟨a, _, rfl⟩ := mem_nat_iff.mp hu
        obtain ⟨b, _, rfl⟩ := mem_nat_iff.mp hv
        rcases lt_trichotomy a b with hab | rfl | hab
        · exact Or.inr (Or.inl (nat_mem_nat_iff.mpr hab))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (nat_mem_nat_iff.mpr hab))
      · obtain ⟨_, _, rfl⟩ := mem_nat_iff.mp hy; obtain ⟨j, _, rfl⟩ := mem_nat_iff.mp hz
        exact isSet_nat j
  have h1 : IsHFDelta0Pred L A (fun xs : Fin 1 → HFSet M ↦ (xs 0).isSet) := isHFDelta0Pred_isSet A
  have h2 : IsHFDelta0Pred L A (fun xs : Fin 1 → HFSet M ↦
      ∀ y ∈ xs 0, y.isSet ∧ ∀ z ∈ y, z ∈ xs 0) := by
    have hBody : IsHFDelta0Pred L A (fun zs : Fin 2 → HFSet M ↦
        (zs 1).isSet ∧ ∀ z ∈ zs 1, z ∈ zs 0) :=
      ((isHFDelta0Pred_isSet A).preimage_terms ![&(1)]).and
        ((((isHFDelta0Pred_mem A).preimage_terms ![&(2), &(0)]).bdAllMem_term &(1)).congr
          fun zs ↦ forall_congr' fun z ↦ imp_congr (by simp) (by simp [Fin.snoc]))
    exact (hBody.bdAllMem_term &(0)).congr fun xs ↦ forall_congr' fun y ↦
      imp_congr (by simp) (by simp [Fin.snoc])
  have h3 : IsHFDelta0Pred L A (fun xs : Fin 1 → HFSet M ↦
      ∀ y ∈ xs 0, ∀ z ∈ xs 0, y = z ∨ y ∈ z ∨ z ∈ y) := by
    have hInner : IsHFDelta0Pred L A (fun zs : Fin 3 → HFSet M ↦
        zs 1 = zs 2 ∨ zs 1 ∈ zs 2 ∨ zs 2 ∈ zs 1) :=
      ((isHFDelta0Pred_eq A).preimage_terms ![&(1), &(2)]).or
        (((isHFDelta0Pred_mem A).preimage_terms ![&(1), &(2)]).or
          ((isHFDelta0Pred_mem A).preimage_terms ![&(2), &(1)]))
    have hMid : IsHFDelta0Pred L A (fun zs : Fin 2 → HFSet M ↦
        ∀ z ∈ zs 0, zs 1 = z ∨ zs 1 ∈ z ∨ z ∈ zs 1) :=
      (hInner.bdAllMem_term &(0)).congr fun zs ↦ forall_congr' fun z ↦
        imp_congr (by simp) (by simp [Fin.snoc])
    exact (hMid.bdAllMem_term &(0)).congr fun xs ↦ forall_congr' fun y ↦
      imp_congr (by simp) (by simp [Fin.snoc])
  have h4 : IsHFDelta0Pred L A (fun xs : Fin 1 → HFSet M ↦
      ∀ y ∈ xs 0, ∀ z ∈ y, ∀ w ∈ z, w ∈ y) := by
    have hW : IsHFDelta0Pred L A (fun zs : Fin 3 → HFSet M ↦ ∀ w ∈ zs 2, w ∈ zs 1) :=
      (((isHFDelta0Pred_mem A).preimage_terms ![&(3), &(1)]).bdAllMem_term &(2)).congr
        fun zs ↦ forall_congr' fun w ↦ imp_congr (by simp) (by simp [Fin.snoc])
    have hZ : IsHFDelta0Pred L A (fun zs : Fin 2 → HFSet M ↦ ∀ z ∈ zs 1, ∀ w ∈ z, w ∈ zs 1) :=
      (hW.bdAllMem_term &(1)).congr fun zs ↦ forall_congr' fun z ↦
        imp_congr (by simp) (by simp [Fin.snoc])
    exact (hZ.bdAllMem_term &(0)).congr fun xs ↦ forall_congr' fun y ↦
      imp_congr (by simp) (by simp [Fin.snoc])
  have h5 : IsHFDelta0Pred L A (fun xs : Fin 1 → HFSet M ↦
      ∀ y ∈ xs 0, ∀ u ∈ y, ∀ v ∈ y, u = v ∨ u ∈ v ∨ v ∈ u) :=
    ((h3.preimage_terms ![&(1)]).bdAllMem_term &(0)).congr fun xs ↦
      forall_congr' fun y ↦ imp_congr (by simp) (by simp [Fin.snoc])
  have h6 : IsHFDelta0Pred L A (fun xs : Fin 1 → HFSet M ↦ ∀ y ∈ xs 0, ∀ z ∈ y, z.isSet) := by
    have hZ : IsHFDelta0Pred L A (fun zs : Fin 2 → HFSet M ↦ ∀ z ∈ zs 1, z.isSet) :=
      (((isHFDelta0Pred_isSet A).preimage_terms ![&(2)]).bdAllMem_term &(1)).congr
        fun zs ↦ forall_congr' fun z ↦ imp_congr (by simp) (by simp [Fin.snoc])
    exact (hZ.bdAllMem_term &(0)).congr fun xs ↦ forall_congr' fun y ↦
      imp_congr (by simp) (by simp [Fin.snoc])
  exact (h1.and (h2.and (h3.and (h4.and (h5.and h6))))).congr fun xs ↦ hOrd (xs 0)

/-- The set of von Neumann ordinals `isNat` is $\Sigma$-definable in `HFSet M`. -/
theorem isHFSigmaPred_isNat (A : Set (HFSet M)) :
    IsHFSigmaPred L A (fun xs : Fin 1 → HFSet M ↦ (xs 0).isNat) :=
  (isHFDelta0Pred_isNat A).isHFSigmaPred

end SetConstructors

/-! ### 4. $\Delta_0$ vs $\Sigma$ Separation Witness -/

section SeparationWitness

private inductive WitnessCarrier : Type
  | a0 | a1 | a2
  deriving DecidableEq

private instance witnessLE : LE WitnessCarrier where
  le x y := x = .a0 ∧ y = .a1

private instance witnessOrderStruct : _root_.FirstOrder.Language.order.Structure WitnessCarrier :=
  orderStructure WitnessCarrier

private def WitnessMatch (x y : HFSet WitnessCarrier) : Prop :=
  (x = ∅ ∧ y = ∅) ∨ (x = atom .a1 ∧ y = atom .a2) ∨ (x = atom .a2 ∧ y = atom .a1)

private lemma witness_term_match {k : ℕ}
    (t : (hf _root_.FirstOrder.Language.order).Term ((∅ : Set (HFSet WitnessCarrier)) ⊕ Fin k))
    (xs₁ xs₂ : Fin k → HFSet WitnessCarrier)
    (hmatch : ∀ i, WitnessMatch (xs₁ i) (xs₂ i)) :
    WitnessMatch
      (t.realize (Sum.elim (fun a : (∅ : Set (HFSet WitnessCarrier)) ↦ (a : HFSet WitnessCarrier))
        xs₁))
      (t.realize (Sum.elim (fun a : (∅ : Set (HFSet WitnessCarrier)) ↦ (a : HFSet WitnessCarrier))
        xs₂)) := by
  induction t with
  | var x =>
    rcases x with ⟨_, ha⟩ | i
    · exact ha.elim
    · exact hmatch i
  | func f _ _ =>
    cases f with
    | base g => exact g.elim
    | empty => left; exact ⟨rfl, rfl⟩

private lemma witness_isHFDelta0_atom_invariant :
    ∀ {k : ℕ}
      (φ : (hf _root_.FirstOrder.Language.order).BoundedFormula
        (∅ : Set (HFSet WitnessCarrier)) k),
      IsHFDelta0 φ →
      ∀ (xs₁ xs₂ : Fin k → HFSet WitnessCarrier),
        (∀ i, WitnessMatch (xs₁ i) (xs₂ i)) →
        (φ.Realize (fun a ↦ (a : HFSet WitnessCarrier)) xs₁ ↔
          φ.Realize (fun a ↦ (a : HFSet WitnessCarrier)) xs₂) := by
  intro k φ hφ
  induction hφ with
  | falsum => intro _ _ _; rfl
  | of_isAtomic ha =>
    intro xs₁ xs₂ hmatch
    cases ha with
    | equal t₁ t₂ =>
      simp only [realize_bdEqual]
      rcases witness_term_match t₁ xs₁ xs₂ hmatch with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases witness_term_match t₂ xs₁ xs₂ hmatch with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
        simp [h1a, h1b, h2a, h2b]
    | rel R ts =>
      cases R with
      | urelement =>
        have hrel : ∀ (v : (∅ : Set (HFSet WitnessCarrier)) → HFSet WitnessCarrier)
            (xs : Fin _ → HFSet WitnessCarrier),
            (Relations.boundedFormula HFRel.urelement ts).Realize v xs ↔
              ((ts 0).realize (Sum.elim v xs)).isAtom := by
          intro v xs
          have h1 : (fun i : Fin 1 ↦ (ts i).realize (Sum.elim v xs)) =
              ![(ts 0).realize (Sum.elim v xs)] := by
            funext i; fin_cases i; rfl
          change Structure.RelMap (L := hf _root_.FirstOrder.Language.order)
            (urelSymb _root_.FirstOrder.Language.order) _ ↔ _
          rw [h1, relMap_urelSymb]
        rw [hrel, hrel]
        rcases witness_term_match (ts 0) xs₁ xs₂ hmatch with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          simp [ha, hb]
      | mem =>
        change (ts 0).realize _ ∈ (ts 1).realize _ ↔ (ts 0).realize _ ∈ (ts 1).realize _
        rcases witness_term_match (ts 1) xs₁ xs₂ hmatch with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          simp [ha, hb]
      | base S =>
        cases S
        have hfalse₁ : ¬ (BoundedFormula.rel (liftRel orderRel.le) ts).Realize
            (fun a : (∅ : Set (HFSet WitnessCarrier)) ↦ (a : HFSet WitnessCarrier)) xs₁ := by
          rintro ⟨as, has, ha0, _⟩
          rcases witness_term_match (ts 0) xs₁ xs₂ hmatch with ⟨h0a, _⟩ | ⟨h0a, _⟩ | ⟨h0a, _⟩
          · exact atom_ne_empty _ ((has 0).trans h0a)
          · have : as 0 = .a1 := atom_inj.mp ((has 0).trans h0a)
            rw [ha0] at this; cases this
          · have : as 0 = .a2 := atom_inj.mp ((has 0).trans h0a)
            rw [ha0] at this; cases this
        have hfalse₂ : ¬ (BoundedFormula.rel (liftRel orderRel.le) ts).Realize
            (fun a : (∅ : Set (HFSet WitnessCarrier)) ↦ (a : HFSet WitnessCarrier)) xs₂ := by
          rintro ⟨as, has, ha0, _⟩
          rcases witness_term_match (ts 0) xs₁ xs₂ hmatch with ⟨_, h0b⟩ | ⟨_, h0b⟩ | ⟨_, h0b⟩
          · exact atom_ne_empty _ ((has 0).trans h0b)
          · have : as 0 = .a2 := atom_inj.mp ((has 0).trans h0b)
            rw [ha0] at this; cases this
          · have : as 0 = .a1 := atom_inj.mp ((has 0).trans h0b)
            rw [ha0] at this; cases this
        exact iff_of_false hfalse₁ hfalse₂
  | imp _ _ ih₁ ih₂ =>
    intro xs₁ xs₂ hmatch
    exact imp_congr (ih₁ xs₁ xs₂ hmatch) (ih₂ xs₁ xs₂ hmatch)
  | bdAllMem t _ _ =>
    intro xs₁ xs₂ hmatch
    simp only [realize_hfAllMem]
    rcases witness_term_match t xs₁ xs₂ hmatch with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp [ha, hb]
  | bdExMem t _ _ =>
    intro xs₁ xs₂ hmatch
    simp only [realize_hfExMem]
    rcases witness_term_match t xs₁ xs₂ hmatch with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp [ha, hb]

/-- Strict separation of $\Delta_0$-definable and $\Sigma$-definable predicates on `HFSet M`:
there exist a first-order language `L`, structure `M`, and unary predicate
`P : (Fin 1 → HFSet M) → Prop` such that `P` is $\Sigma$-definable over `∅` (`IsHFSigmaPred L ∅ P`)
yet not $\Delta_0$-definable over `∅` (`¬ IsHFDelta0Pred L ∅ P`). -/
theorem exists_isHFSigmaPred_not_isHFDelta0Pred :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (P : (Fin 1 → HFSet M) → Prop),
      IsHFSigmaPred L ∅ P ∧ ¬ IsHFDelta0Pred L ∅ P := by
  let P : (Fin 1 → HFSet WitnessCarrier) → Prop := fun xs ↦
    ∃ y : HFSet WitnessCarrier, ∃ as : Fin 2 → WitnessCarrier,
      (∀ i, atom (as i) = ![y, xs 0] i) ∧
        Structure.RelMap (L := _root_.FirstOrder.Language.order) orderRel.le as
  refine ⟨_root_.FirstOrder.Language.order, WitnessCarrier, witnessOrderStruct, P, ?_, ?_⟩
  · have hBody : IsHFDelta0Pred _root_.FirstOrder.Language.order ∅
        (fun ws : Fin 2 → HFSet WitnessCarrier ↦
          ∃ as : Fin 2 → WitnessCarrier, (∀ i, atom (as i) = ![ws 1, ws 0] i) ∧
            Structure.RelMap (L := _root_.FirstOrder.Language.order) orderRel.le as) :=
      isHFDelta0Pred_liftRel ∅ orderRel.le ![&(1), &(0)] |>.congr fun ws ↦ by
        refine exists_congr fun as ↦ and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
        fin_cases i <;> rfl
    refine hBody.isHFSigmaPred.ex.congr fun xs ↦ exists_congr fun y ↦ exists_congr fun as ↦
      and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
    have h0 : (@Fin.snoc 1 (fun _ ↦ HFSet WitnessCarrier) xs y) 0 = xs 0 := rfl
    have h1 : (@Fin.snoc 1 (fun _ ↦ HFSet WitnessCarrier) xs y) 1 = y := rfl
    fin_cases i <;> simp [h0, h1]
  · rintro ⟨φ, hφ, hreal⟩
    have hInv := witness_isHFDelta0_atom_invariant φ hφ ![atom .a1] ![atom .a2]
      (fun i ↦ by fin_cases i; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hP1 : P ![atom .a1] :=
      ⟨atom .a0, ![.a0, .a1], fun i ↦ by fin_cases i <;> rfl, ⟨rfl, rfl⟩⟩
    have hP2 : ¬ P ![atom .a2] := by
      rintro ⟨y, as, has, -, ha1⟩
      have h2 : atom (as 1) = atom WitnessCarrier.a2 := by simpa using has 1
      have : as 1 = .a2 := atom_inj.mp h2
      rw [ha1] at this; cases this
    exact hP2 ((hreal ![atom .a2]).mpr (hInv.mp ((hreal ![atom .a1]).mp hP1)))

end SeparationWitness

end Language

end PaperLib.FirstOrder
