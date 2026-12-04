module

public import PaperLib.ModelTheory.Fraisse.WellStructured

import Mathlib.Order.Prod.Lex.Basic

/-!
# Lexicographic Products of Relational First-Order Structures

This module develops the relational lexicographic product `(A × B, lexProd L₁ L₂)` of first-order
structures `(A, L₁)` and `(B, L₂)`, its finite iterates `(IterLexCarrier A k, iterLexLang L k)`,
the fiberwise characterization of `lexProd L₁ L₂`-embeddings and labeled finite subsets, and the
transfer of quantifier-free definable linear/well-orders and well-structuredness across
lexicographic products.

## Main declarations

- `PaperLib.FirstOrder.Language.LexProdRel`, `PaperLib.FirstOrder.Language.lexProd`,
  `PaperLib.FirstOrder.Language.instIsRelationalLexProd`,
  `PaperLib.FirstOrder.Language.instFiniteRelationsLexProd`,
  `PaperLib.FirstOrder.Language.instStructureLexProd`,
  `PaperLib.FirstOrder.Language.iterLexLang`, `PaperLib.FirstOrder.Language.IterLexCarrier`:
  lexicographic product language, structure, and iterates.
- `PaperLib.FirstOrder.Language.Embedding.lexProd`,
  `PaperLib.FirstOrder.Language.Embedding.exists_eq_lexProd`,
  `PaperLib.FirstOrder.Language.Embedding.eq_refl_fin_order`: fiberwise characterization of
  self-embeddings of `A × B`, together with rigidity of `(Fin d, ≤)`.
- `PaperLib.FirstOrder.Language.exists_isQF_realize_lexProd_fst`,
  `PaperLib.FirstOrder.Language.IsQFDefinableRel.lexProd_fst`,
  `PaperLib.FirstOrder.Language.exists_isQF_realize_lexProd_snd`,
  `PaperLib.FirstOrder.Language.HasQFDefinableLinearOrder.lexProd`,
  `PaperLib.FirstOrder.Language.HasQFDefinableWellOrder.lexProd`: quantifier-free formula lifting
  and definable linear/well-orders on `A × B` and `IterLexCarrier A k`.
- `PaperLib.FirstOrder.Language.NonemptyAgeLabeling`,
  `PaperLib.FirstOrder.Language.NonemptyAgeDom`,
  `PaperLib.FirstOrder.Language.ageLabelingLexProdEquivNonempty`,
  `PaperLib.FirstOrder.Language.ageLabelingLexProdToNested`,
  `PaperLib.FirstOrder.Language.ageDom_lexProd_iff`,
  `PaperLib.FirstOrder.Language.ageDomLexProdRelIsoNonempty`,
  `PaperLib.FirstOrder.Language.ageDomLexProdRelEmbedding`,
  `PaperLib.FirstOrder.Language.IsWellStructured.lexProd`,
  `PaperLib.FirstOrder.Language.IsOmegaWellStructured.lexProd`: nested fiber equivalence and
  closure of well-structuredness under lexicographic products.
-/

public section

universe u₁ v₁ u₂ v₂ v

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure

/-! ### 1. Lexicographic Product Language, Structure, and Iterated Products -/

/-- Relation symbols of the lexicographic product language `lexProd L₁ L₂`, consisting of lifted
first-coordinate relations `fst r`, constant-first-coordinate fiber relations `snd r`, and binary
first-coordinate equality `fstEq`. -/
inductive LexProdRel (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) : ℕ → Type (max v₁ v₂)
  /-- An `n`-ary relation symbol of `L₁` evaluated on first coordinates. -/
  | fst {n : ℕ} (r : L₁.Relations n) : LexProdRel L₁ L₂ n
  /-- An `n`-ary relation symbol of `L₂` evaluated on constant-first-coordinate fibers. -/
  | snd {n : ℕ} (r : L₂.Relations n) : LexProdRel L₁ L₂ n
  /-- Binary equality `(xs 0).1 = (xs 1).1` of first coordinates. -/
  | fstEq : LexProdRel L₁ L₂ 2

/-- The relational lexicographic product language of `L₁` and `L₂`, having no function symbols and
relation symbols `LexProdRel L₁ L₂`. -/
@[expose] def lexProd (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) :
    Language.{0, max v₁ v₂} where
  Functions := fun _ ↦ Empty
  Relations := LexProdRel L₁ L₂

/-- The lexicographic product language `lexProd L₁ L₂` is relational. -/
instance instIsRelationalLexProd (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) :
    (lexProd L₁ L₂).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- If `L₁` and `L₂` have finitely many relation symbols, then so does `lexProd L₁ L₂`. -/
instance instFiniteRelationsLexProd (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    [Finite (Σ n, L₁.Relations n)] [Finite (Σ n, L₂.Relations n)] :
    Finite (Σ n, (lexProd L₁ L₂).Relations n) := by
  refine Finite.of_surjective
    (fun x : ((Σ n, L₁.Relations n) ⊕ (Σ n, L₂.Relations n)) ⊕ Unit ↦ match x with
      | Sum.inl (Sum.inl ⟨n, r⟩) => ⟨n, LexProdRel.fst r⟩
      | Sum.inl (Sum.inr ⟨n, r⟩) => ⟨n, LexProdRel.snd r⟩
      | Sum.inr () => ⟨2, LexProdRel.fstEq⟩) ?_
  rintro ⟨n, r | r | _⟩
  · exact ⟨Sum.inl (Sum.inl ⟨n, r⟩), rfl⟩
  · exact ⟨Sum.inl (Sum.inr ⟨n, r⟩), rfl⟩
  · exact ⟨Sum.inr (), rfl⟩

section StructureAPI

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {A B : Type*}
  [L₁.Structure A] [L₂.Structure B]

/-- Lexicographic product structure on `A × B` over `lexProd L₁ L₂` induced by an `L₁`-structure on
`A` and an `L₂`-structure on `B`. -/
instance instStructureLexProd : (lexProd L₁ L₂).Structure (A × B) where
  funMap f _ := isEmptyElim f
  RelMap
    | LexProdRel.fst r, xs => Structure.RelMap r (fun i ↦ (xs i).1)
    | LexProdRel.snd r, xs =>
        (∀ i j, (xs i).1 = (xs j).1) ∧ Structure.RelMap r (fun i ↦ (xs i).2)
    | LexProdRel.fstEq, xs => (xs 0).1 = (xs 1).1

/-- Interpretation of a lifted first-coordinate relation symbol `LexProdRel.fst r`. -/
@[simp] theorem relMap_lexProd_fst {n : ℕ} (r : L₁.Relations n) (xs : Fin n → A × B) :
    Structure.RelMap (L := lexProd L₁ L₂) (M := A × B) (LexProdRel.fst r) xs ↔
      Structure.RelMap r (fun i ↦ (xs i).1) := by rfl

/-- Interpretation of a fiberwise second-coordinate relation symbol `LexProdRel.snd r`. -/
@[simp] theorem relMap_lexProd_snd {n : ℕ} (r : L₂.Relations n) (xs : Fin n → A × B) :
    Structure.RelMap (L := lexProd L₁ L₂) (M := A × B) (LexProdRel.snd r) xs ↔
      (∀ i j, (xs i).1 = (xs j).1) ∧ Structure.RelMap r (fun i ↦ (xs i).2) := by rfl

/-- Interpretation of binary first-coordinate equality `LexProdRel.fstEq`. -/
@[simp] theorem relMap_lexProd_fstEq (xs : Fin 2 → A × B) :
    Structure.RelMap (L := lexProd L₁ L₂) (M := A × B)
      (LexProdRel.fstEq : (lexProd L₁ L₂).Relations 2) xs ↔ (xs 0).1 = (xs 1).1 := by rfl

end StructureAPI

/-- `(k + 1)`-fold iterated lexicographic product language `iterLexLang L k`, equal to `L` at
`k = 0` and `lexProd (iterLexLang L k) L` at `k + 1`. -/
@[expose] def iterLexLang (L : Language.{0, v}) : ℕ → Language.{0, v}
  | 0 => L
  | k + 1 => lexProd (iterLexLang L k) L

/-- Base-step unfolding of `iterLexLang` at `0`. -/
@[simp] theorem iterLexLang_zero (L : Language.{0, v}) : iterLexLang L 0 = L := by rfl

/-- Successor-step unfolding of `iterLexLang` at `k + 1`. -/
@[simp] theorem iterLexLang_succ (L : Language.{0, v}) (k : ℕ) :
    iterLexLang L (k + 1) = lexProd (iterLexLang L k) L := by rfl

/-- `(k + 1)`-fold left-associated Cartesian power `IterLexCarrier A k`, equal to `A` at `k = 0`
and `IterLexCarrier A k × A` at `k + 1`. -/
@[expose] def IterLexCarrier (A : Type*) : ℕ → Type _
  | 0 => A
  | k + 1 => IterLexCarrier A k × A

/-- Base-step unfolding of `IterLexCarrier` at `0`. -/
theorem iterLexCarrier_zero (A : Type*) : IterLexCarrier A 0 = A := by rfl

/-- Successor-step unfolding of `IterLexCarrier` at `k + 1`. -/
theorem iterLexCarrier_succ (A : Type*) (k : ℕ) :
    IterLexCarrier A (k + 1) = (IterLexCarrier A k × A) := by rfl

/-- Every iterate `iterLexLang L k` of a relational language `L` is relational. -/
instance instIsRelationalIterLexLang {L : Language.{0, v}} [L.IsRelational] :
    ∀ k : ℕ, (iterLexLang L k).IsRelational
  | 0 => inferInstanceAs L.IsRelational
  | _ + 1 => instIsRelationalLexProd _ _

/-- Every iterate `iterLexLang L k` of a language `L` with finitely many relation symbols has
finitely many relation symbols. -/
instance instFiniteRelationsIterLexLang {L : Language.{0, v}} [Finite (Σ n, L.Relations n)] :
    ∀ k : ℕ, Finite (Σ n, (iterLexLang L k).Relations n)
  | 0 => inferInstanceAs (Finite (Σ n, L.Relations n))
  | k + 1 =>
      let _ := instFiniteRelationsIterLexLang (L := L) k
      instFiniteRelationsLexProd (iterLexLang L k) L

/-- Iterated lexicographic product structure on `IterLexCarrier A k` over `iterLexLang L k`. -/
instance instStructureIterLexCarrier {L : Language.{0, v}} {A : Type*} [L.Structure A] :
    ∀ k : ℕ, (iterLexLang L k).Structure (IterLexCarrier A k)
  | 0 => inferInstanceAs (L.Structure A)
  | k + 1 =>
      let _ : (iterLexLang L k).Structure (IterLexCarrier A k) := instStructureIterLexCarrier k
      instStructureLexProd

/-! ### 2. Characterization of Embeddings on Lexicographic Products -/

section Embeddings

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {A B : Type*}
  [L₁.Structure A] [L₂.Structure B]

/-- Fiberwise lexicographic product embedding `A × B ↪[lexProd L₁ L₂] A × B` assembled from a base
embedding `ι : A ↪[L₁] A` and a family of fiber embeddings `ι' : A → (B ↪[L₂] B)`, sending
`(a, b) ↦ (ι a, ι' a b)`. -/
def Embedding.lexProd (ι : A ↪[L₁] A) (ι' : A → B ↪[L₂] B) :
    A × B ↪[lexProd L₁ L₂] A × B where
  toFun p := (ι p.1, ι' p.1 p.2)
  inj' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; injection h with ha hb
    cases ι.injective ha; cases (ι' a₁).injective hb; rfl
  map_fun' f := isEmptyElim f
  map_rel' := by
    intro n R xs
    cases R with
    | fst r => exact ι.map_rel' r (fun i ↦ (xs i).1)
    | snd r =>
      simp only [Function.comp_apply, relMap_lexProd_snd, ι.injective.eq_iff]
      refine and_congr_right fun hconst ↦ ?_
      cases n with
      | zero => rw [Subsingleton.elim (fun i : Fin 0 ↦ ι' (xs i).1 (xs i).2) (fun i ↦ (xs i).2)]
      | succ m =>
        have hfun : (fun i : Fin (m + 1) ↦ ι' (xs i).1 (xs i).2) =
            (ι' (xs 0).1) ∘ fun i ↦ (xs i).2 := funext fun i ↦ by simp [hconst i 0]
        rw [hfun]; exact (ι' (xs 0).1).map_rel' r (fun i ↦ (xs i).2)
    | fstEq => simp [ι.injective.eq_iff]

/-- Pointwise evaluation of `Embedding.lexProd`. -/
@[simp] theorem Embedding.lexProd_apply (ι : A ↪[L₁] A) (ι' : A → B ↪[L₂] B) (p : A × B) :
    Embedding.lexProd ι ι' p = (ι p.1, ι' p.1 p.2) := by rfl

/-- Every self-embedding `κ : A × B ↪[lexProd L₁ L₂] A × B` over relational languages `L₁` and `L₂`
has the fiberwise form `Embedding.lexProd ι ι'` for some `ι : A ↪[L₁] A` and
`ι' : A → (B ↪[L₂] B)`. -/
theorem Embedding.exists_eq_lexProd [L₁.IsRelational] [L₂.IsRelational]
    (κ : A × B ↪[PaperLib.FirstOrder.Language.lexProd L₁ L₂] A × B) :
    ∃ (ι : A ↪[L₁] A) (ι' : A → B ↪[L₂] B), κ = Embedding.lexProd ι ι' := by
  by_cases hB : Nonempty B
  · obtain ⟨b₀⟩ := hB
    have hfst : ∀ (a : A) (b₁ b₂ : B), (κ (a, b₁)).1 = (κ (a, b₂)).1 := fun a b₁ b₂ ↦ by
      have h := κ.map_rel
        (LexProdRel.fstEq : (PaperLib.FirstOrder.Language.lexProd L₁ L₂).Relations 2)
        ![(a, b₁), (a, b₂)]
      simp only [Function.comp_apply, relMap_lexProd_fstEq, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      exact h.mpr trivial
    let ι : A ↪[L₁] A :=
      { toFun := fun a ↦ (κ (a, b₀)).1
        inj' := fun a₁ a₂ heq ↦ by
          have h := κ.map_rel
            (LexProdRel.fstEq : (PaperLib.FirstOrder.Language.lexProd L₁ L₂).Relations 2)
            ![(a₁, b₀), (a₂, b₀)]
          simp only [Function.comp_apply, relMap_lexProd_fstEq, Matrix.cons_val_zero,
            Matrix.cons_val_one] at h
          exact h.mp heq
        map_fun' := fun f ↦ isEmptyElim f
        map_rel' := fun r xs ↦ by
          simpa [Function.comp_def] using κ.map_rel (LexProdRel.fst r) (fun i ↦ (xs i, b₀)) }
    let ι' : A → B ↪[L₂] B := fun a ↦
      { toFun := fun b ↦ (κ (a, b)).2
        inj' := fun b₁ b₂ heq ↦
          (Prod.mk.inj (κ.injective (Prod.ext (hfst a b₁ b₂) heq))).2
        map_fun' := fun f ↦ isEmptyElim f
        map_rel' := fun r bs ↦ by
          have h := κ.map_rel (LexProdRel.snd r) (fun i ↦ (a, bs i))
          have hc : ∀ i j, (κ (a, bs i)).1 = (κ (a, bs j)).1 := fun i j ↦ hfst a (bs i) (bs j)
          simp only [Function.comp_def, relMap_lexProd_snd] at h
          exact (and_iff_right hc).symm.trans (h.trans (and_iff_right fun _ _ ↦ trivial)) }
    exact ⟨ι, ι', DFunLike.ext _ _ fun ⟨a, b⟩ ↦ Prod.ext (hfst a b b₀) rfl⟩
  · have : IsEmpty B := not_nonempty_iff.mp hB
    exact ⟨_root_.FirstOrder.Language.Embedding.refl L₁ A,
      fun _ ↦ _root_.FirstOrder.Language.Embedding.refl L₂ B,
      DFunLike.ext _ _ fun ⟨_, b⟩ ↦ isEmptyElim b⟩

end Embeddings

/-- For any `d : ℕ`, the unique `Language.order`-embedding `Fin d ↪[Language.order] Fin d` is the
identity embedding `Embedding.refl Language.order (Fin d)`. -/
theorem Embedding.eq_refl_fin_order (d : ℕ) [Language.order.Structure (Fin d)]
    [Language.order.OrderedStructure (Fin d)] (ι : Fin d ↪[Language.order] Fin d) :
    ι = _root_.FirstOrder.Language.Embedding.refl Language.order (Fin d) := by
  let e : Fin d ≃o Fin d :=
    RelIso.ofSurjective (OrderEmbedding.ofStrictMono ι (HomClass.strictMono ι))
      (Finite.surjective_of_injective ι.injective)
  ext i
  exact Fin.coe_orderIso_apply e i

/-! ### 3. Quantifier-Free Formula Lifting and Definable Orders -/

/-- Definitional characterization of `HasQFDefinableLinearOrder`. -/
theorem hasQFDefinableLinearOrder_iff {L : Language.{u₁, v₁}} {A : Type*} [L.Structure A] :
    HasQFDefinableLinearOrder L A ↔
      ∃ inst : LinearOrder A,
        IsQFDefinableRel L (fun xs : Fin 2 → A ↦ @LE.le A inst.toLE (xs 0) (xs 1)) := by rfl

/-- Definitional characterization of `HasQFDefinableWellOrder`. -/
theorem hasQFDefinableWellOrder_iff {L : Language.{u₁, v₁}} {A : Type*} [L.Structure A] :
    HasQFDefinableWellOrder L A ↔
      ∃ inst : LinearOrder A, @WellFoundedLT A inst.toLT ∧
        IsQFDefinableRel L (fun xs : Fin 2 → A ↦ @LE.le A inst.toLE (xs 0) (xs 1)) := by rfl

private theorem eq_var_of_isRelational {L : Language.{u₁, v₁}} [L.IsRelational] {m : ℕ}
    (t : L.Term (Fin m ⊕ Fin 0)) : ∃ i : Fin m, t = Term.var (Sum.inl i) := by
  cases t with
  | var v =>
    cases v with
    | inl i => exact ⟨i, rfl⟩
    | inr j => exact Fin.elim0 j
  | func f _ => exact isEmptyElim f

section QFLifting

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {A B : Type*}
  [L₁.Structure A] [L₂.Structure B]

/-- Every quantifier-free formula `φ` over a relational language `L₁` lifts to a quantifier-free
formula `ψ` over `lexProd L₁ L₂` agreeing with `φ` on first coordinates. -/
theorem exists_isQF_realize_lexProd_fst [L₁.IsRelational] {m : ℕ}
    {φ : L₁.Formula (Fin m)} (hQF : φ.IsQF) :
    ∃ ψ : (lexProd L₁ L₂).Formula (Fin m), ψ.IsQF ∧
      ∀ xs : Fin m → A × B, ψ.Realize xs ↔ φ.Realize (fun i ↦ (xs i).1) := by
  induction hQF with
  | falsum => exact ⟨⊥, BoundedFormula.isQF_bot, fun _ ↦ Iff.rfl⟩
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      rcases eq_var_of_isRelational t₁ with ⟨i₁, rfl⟩
      rcases eq_var_of_isRelational t₂ with ⟨i₂, rfl⟩
      let R : (lexProd L₁ L₂).Relations 2 := LexProdRel.fstEq
      refine ⟨R.boundedFormula ![Term.var (Sum.inl i₁), Term.var (Sum.inl i₂)],
        BoundedFormula.IsQF.of_isAtomic (R.isAtomic _), fun xs ↦ ?_⟩
      simp only [Formula.Realize, BoundedFormula.realize_rel]
      simp [R]
    | rel r ts =>
      choose idx hidx using fun k ↦ eq_var_of_isRelational (ts k)
      let R : (lexProd L₁ L₂).Relations _ := LexProdRel.fst r
      refine ⟨R.boundedFormula (fun k ↦ Term.var (Sum.inl (idx k))),
        BoundedFormula.IsQF.of_isAtomic (R.isAtomic _), fun xs ↦ ?_⟩
      have hts : (fun k ↦ (ts k).realize (Sum.elim (fun i ↦ (xs i).1) default)) =
          fun k ↦ (xs (idx k)).1 := funext fun k ↦ by rw [hidx k]; rfl
      simp only [Formula.Realize, BoundedFormula.realize_rel]
      simp [R, hts]
  | imp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ψ₁, hψ₁, h₁⟩
    rcases ih₂ with ⟨ψ₂, hψ₂, h₂⟩
    exact ⟨ψ₁.imp ψ₂, hψ₁.imp hψ₂, fun xs ↦ imp_congr (h₁ xs) (h₂ xs)⟩

/-- Every quantifier-free `∅`-definable `m`-ary relation `R` on a relational `L₁`-structure `A`
lifts to a quantifier-free `∅`-definable `m`-ary relation on `(A × B, lexProd L₁ L₂)` depending on
first coordinates. -/
theorem IsQFDefinableRel.lexProd_fst [L₁.IsRelational] {m : ℕ} {R : (Fin m → A) → Prop}
    (hR : IsQFDefinableRel L₁ R) :
    IsQFDefinableRel (lexProd L₁ L₂) (fun xs : Fin m → A × B ↦ R (fun i ↦ (xs i).1)) := by
  rw [isQFDefinableRel_iff] at hR ⊢
  rcases hR with ⟨φ, hQF, hφ⟩
  obtain ⟨ψ, hψQF, hψ⟩ :=
    exists_isQF_realize_lexProd_fst (L₁ := L₁) (L₂ := L₂) (A := A) (B := B) hQF
  exact ⟨ψ, hψQF, fun xs ↦ (hφ (fun i ↦ (xs i).1)).trans (hψ xs).symm⟩

/-- Every quantifier-free formula `φ` over a relational language `L₂` lifts to a quantifier-free
formula `ψ` over `lexProd L₁ L₂` agreeing with `φ` on second coordinates whenever all first
coordinates are equal. -/
theorem exists_isQF_realize_lexProd_snd [L₂.IsRelational] {m : ℕ} {φ : L₂.Formula (Fin m)}
    (hQF : φ.IsQF) :
    ∃ ψ : (lexProd L₁ L₂).Formula (Fin m), ψ.IsQF ∧
      ∀ xs : Fin m → A × B, (∀ i j, (xs i).1 = (xs j).1) →
        (ψ.Realize xs ↔ φ.Realize (fun i ↦ (xs i).2)) := by
  induction hQF with
  | falsum => exact ⟨⊥, BoundedFormula.isQF_bot, fun _ _ ↦ Iff.rfl⟩
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      rcases eq_var_of_isRelational t₁ with ⟨i₁, rfl⟩
      rcases eq_var_of_isRelational t₂ with ⟨i₂, rfl⟩
      refine ⟨Term.bdEqual (Term.var (Sum.inl i₁)) (Term.var (Sum.inl i₂)),
        BoundedFormula.IsQF.of_isAtomic (.equal _ _), fun xs hconst ↦ ?_⟩
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl,
        Prod.ext_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hconst i₁ i₂, h⟩⟩
    | rel r ts =>
      choose idx hidx using fun k ↦ eq_var_of_isRelational (ts k)
      let R : (lexProd L₁ L₂).Relations _ := LexProdRel.snd r
      refine ⟨R.boundedFormula (fun k ↦ Term.var (Sum.inl (idx k))),
        BoundedFormula.IsQF.of_isAtomic (R.isAtomic _), fun xs hconst ↦ ?_⟩
      have hts : (fun k ↦ (ts k).realize (Sum.elim (fun i ↦ (xs i).2) default)) =
          fun k ↦ (xs (idx k)).2 := funext fun k ↦ by rw [hidx k]; rfl
      simp only [Formula.Realize, BoundedFormula.realize_rel]
      simp only [Term.realize_var, Sum.elim_inl, R, relMap_lexProd_snd, hts]
      exact and_iff_right fun i j ↦ hconst (idx i) (idx j)
  | imp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ψ₁, hψ₁, h₁⟩
    rcases ih₂ with ⟨ψ₂, hψ₂, h₂⟩
    exact ⟨ψ₁.imp ψ₂, hψ₁.imp hψ₂, fun xs hc ↦ imp_congr (h₁ xs hc) (h₂ xs hc)⟩

private theorem isQFDefinableRel_lexProd_le [L₁.IsRelational] [L₂.IsRelational]
    (instA : LinearOrder A) (instB : LinearOrder B)
    (hdefA : IsQFDefinableRel L₁ (fun xs : Fin 2 → A ↦ @LE.le A instA.toLE (xs 0) (xs 1)))
    (hdefB : IsQFDefinableRel L₂ (fun xs : Fin 2 → B ↦ @LE.le B instB.toLE (xs 0) (xs 1))) :
    let instAB : LinearOrder (A × B) :=
      @LinearOrder.lift' (A × B) (A ×ₗ B) (@Prod.Lex.instLinearOrder A B instA instB)
        toLex toLex.injective
    IsQFDefinableRel (lexProd L₁ L₂)
      (fun xs : Fin 2 → A × B ↦ @LE.le (A × B) instAB.toLE (xs 0) (xs 1)) := by
  let _ : LinearOrder A := instA
  let _ : LinearOrder B := instB
  intro instAB
  have hgeA : IsQFDefinableRel L₁ (fun xs : Fin 2 → A ↦ xs 1 ≤ xs 0) := by
    rw [isQFDefinableRel_iff] at hdefA ⊢
    rcases hdefA with ⟨φA, hQFA, hφA⟩
    refine ⟨Formula.relabel ![1, 0] φA, ?_, fun xs ↦ ?_⟩
    · simpa [Formula.relabel] using hQFA.relabel (Sum.inl ∘ ![1, 0])
    · rw [Formula.realize_relabel, ← hφA (xs ∘ ![1, 0])]; rfl
  obtain ⟨ψ₁, hψ₁QF, hψ₁⟩ := isQFDefinableRel_iff.mp (hgeA.lexProd_fst (L₂ := L₂) (B := B))
  rcases isQFDefinableRel_iff.mp hdefB with ⟨φB, hQFB, hφB⟩
  obtain ⟨ψ₂, hψ₂QF, hψ₂⟩ := exists_isQF_realize_lexProd_snd (L₁ := L₁) (A := A) (B := B) hQFB
  let R : (lexProd L₁ L₂).Relations 2 := LexProdRel.fstEq
  let eq₁ : (lexProd L₁ L₂).Formula (Fin 2) :=
    R.boundedFormula ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]
  have heq₁QF : eq₁.IsQF := BoundedFormula.IsQF.of_isAtomic (R.isAtomic _)
  rw [isQFDefinableRel_iff]
  refine ⟨ψ₁.not ⊔ (eq₁ ⊓ ψ₂), hψ₁QF.not.sup (heq₁QF.inf hψ₂QF), fun xs ↦ ?_⟩
  have hreal : (ψ₁.not ⊔ (eq₁ ⊓ ψ₂)).Realize xs ↔
      ¬ ψ₁.Realize xs ∨ eq₁.Realize xs ∧ ψ₂.Realize xs := by simp [Formula.Realize]
  have heq₁ : eq₁.Realize xs ↔ (xs 0).1 = (xs 1).1 := by
    simp only [Formula.Realize, eq₁, BoundedFormula.realize_rel]; simp [R]
  rw [hreal, ← hψ₁ xs, heq₁]
  change toLex (xs 0) ≤ toLex (xs 1) ↔
    ¬ ((xs 1).1 ≤ (xs 0).1) ∨ (xs 0).1 = (xs 1).1 ∧ ψ₂.Realize xs
  rw [Prod.Lex.toLex_le_toLex, lt_iff_not_ge]
  refine or_congr_right (and_congr_right fun heq ↦ (hφB (fun i ↦ (xs i).2)).trans ?_)
  refine (hψ₂ xs fun i j ↦ ?_).symm
  have h0 : ∀ k : Fin 2, (xs k).1 = (xs 0).1 := fun k ↦
    match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => heq.symm
  exact (h0 i).trans (h0 j).symm

/-- If relational structures `(A, L₁)` and `(B, L₂)` admit quantifier-free `∅`-definable linear
orders, then so does `(A × B, lexProd L₁ L₂)`. -/
theorem HasQFDefinableLinearOrder.lexProd [L₁.IsRelational] [L₂.IsRelational]
    (hA : HasQFDefinableLinearOrder L₁ A) (hB : HasQFDefinableLinearOrder L₂ B) :
    HasQFDefinableLinearOrder (lexProd L₁ L₂) (A × B) := by
  rcases hA with ⟨instA, hdefA⟩
  rcases hB with ⟨instB, hdefB⟩
  let _ : LinearOrder A := instA
  let _ : LinearOrder B := instB
  exact ⟨LinearOrder.lift' (toLex : A × B → A ×ₗ B) toLex.injective,
    isQFDefinableRel_lexProd_le instA instB hdefA hdefB⟩

/-- If relational structures `(A, L₁)` and `(B, L₂)` admit quantifier-free `∅`-definable
well-orders, then so does `(A × B, lexProd L₁ L₂)`. -/
theorem HasQFDefinableWellOrder.lexProd [L₁.IsRelational] [L₂.IsRelational]
    (hA : HasQFDefinableWellOrder L₁ A) (hB : HasQFDefinableWellOrder L₂ B) :
    HasQFDefinableWellOrder (lexProd L₁ L₂) (A × B) := by
  rcases hA with ⟨instA, hwfA, hdefA⟩
  rcases hB with ⟨instB, hwfB, hdefB⟩
  let _ : LinearOrder A := instA
  let _ : LinearOrder B := instB
  have _ : WellFoundedLT A := hwfA
  have _ : WellFoundedLT B := hwfB
  let instAB : LinearOrder (A × B) := LinearOrder.lift' (toLex : A × B → A ×ₗ B) toLex.injective
  have hwfAB : @WellFoundedLT (A × B) instAB.toLT :=
    @StrictMono.wellFoundedLT (A × B) (A ×ₗ B) instAB.toPreorder
      (Prod.Lex.instPreorder A B) (toLex : A × B → A ×ₗ B) inferInstance fun _ _ h ↦ h
  exact ⟨instAB, hwfAB, isQFDefinableRel_lexProd_le instA instB hdefA hdefB⟩

end QFLifting

/-- If a relational structure `(A, L)` admits a quantifier-free `∅`-definable linear order, then so
does every iterated lexicographic product `(IterLexCarrier A k, iterLexLang L k)`. -/
theorem HasQFDefinableLinearOrder.iterLex {L : Language.{0, v}} [L.IsRelational] {A : Type*}
    [L.Structure A] (hA : HasQFDefinableLinearOrder L A) :
    ∀ k : ℕ, HasQFDefinableLinearOrder (iterLexLang L k) (IterLexCarrier A k)
  | 0 => hA
  | k + 1 => (hA.iterLex k).lexProd hA

/-- If a relational structure `(A, L)` admits a quantifier-free `∅`-definable well-order, then so
does every iterated lexicographic product `(IterLexCarrier A k, iterLexLang L k)`. -/
theorem HasQFDefinableWellOrder.iterLex {L : Language.{0, v}} [L.IsRelational] {A : Type*}
    [L.Structure A] (hA : HasQFDefinableWellOrder L A) :
    ∀ k : ℕ, HasQFDefinableWellOrder (iterLexLang L k) (IterLexCarrier A k)
  | 0 => hA
  | k + 1 => (hA.iterLex k).lexProd hA

/-! ### 4. Labeled Ages of Lexicographic Products and Well-Structuredness -/

/-- Extensionality principle for `AgeLabeling A Y`. -/
theorem AgeLabeling.ext {A Y : Type*} {ℓ₁ ℓ₂ : AgeLabeling A Y} (hdom : ℓ₁.dom = ℓ₂.dom)
    (hlabel : ∀ (a : A) (h₁ : a ∈ ℓ₁.dom) (h₂ : a ∈ ℓ₂.dom),
      ℓ₁.label ⟨a, h₁⟩ = ℓ₂.label ⟨a, h₂⟩) : ℓ₁ = ℓ₂ := by
  cases ℓ₁; cases ℓ₂; subst hdom; congr; funext ⟨a, ha⟩; exact hlabel a ha ha

/-- An age labeling `ℓ : AgeLabeling B Y` whose underlying finite domain `ℓ.dom` is nonempty. -/
@[expose] def NonemptyAgeLabeling (B Y : Type*) : Type _ := {ℓ : AgeLabeling B Y // ℓ.dom.Nonempty}

/-- Embedding domination relation on `NonemptyAgeLabeling B Y` induced by `AgeDom L r`. -/
def NonemptyAgeDom (L : Language.{u₁, v₁}) {B Y : Type*} [L.Structure B] (r : Y → Y → Prop)
    (ℓ₁ ℓ₂ : NonemptyAgeLabeling B Y) : Prop := AgeDom L r ℓ₁.1 ℓ₂.1

/-- Unapplied propositional unfolding of `NonemptyAgeDom`. -/
theorem nonemptyAgeDom_def (L : Language.{u₁, v₁}) {B Y : Type*} [L.Structure B]
    (r : Y → Y → Prop) (ℓ₁ ℓ₂ : NonemptyAgeLabeling B Y) :
    NonemptyAgeDom L r ℓ₁ ℓ₂ = AgeDom L r ℓ₁.1 ℓ₂.1 := by rfl

/-- Definitional characterization of `NonemptyAgeDom`. -/
@[simp] theorem nonemptyAgeDom_iff {L : Language.{u₁, v₁}} {B Y : Type*} [L.Structure B]
    {r : Y → Y → Prop} {ℓ₁ ℓ₂ : NonemptyAgeLabeling B Y} :
    NonemptyAgeDom L r ℓ₁ ℓ₂ ↔ AgeDom L r ℓ₁.1 ℓ₂.1 := by rfl

private noncomputable def ageBaseDom {A B : Type*} (D : Finset (A × B)) : Finset A :=
  let _ := Classical.decEq A; D.image Prod.fst

private theorem mem_ageBaseDom {A B : Type*} {D : Finset (A × B)} {a : A} :
    a ∈ ageBaseDom D ↔ ∃ b : B, (a, b) ∈ D := by
  dsimp [ageBaseDom]; let _ := Classical.decEq A
  exact ⟨fun ha ↦ by rcases Finset.mem_image.mp ha with ⟨⟨_, b⟩, hp, rfl⟩; exact ⟨b, hp⟩,
    fun ⟨b, hab⟩ ↦ Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩⟩

private noncomputable def ageFiberDom {A B : Type*} (D : Finset (A × B)) (a : A) : Finset B :=
  let _ := Classical.decEq A; let _ := Classical.decEq B; (D.filter fun p ↦ p.1 = a).image Prod.snd

private theorem mem_ageFiberDom {A B : Type*} {D : Finset (A × B)} {a : A} {b : B} :
    b ∈ ageFiberDom D a ↔ (a, b) ∈ D := by
  dsimp [ageFiberDom]; let _ := Classical.decEq A; let _ := Classical.decEq B
  refine ⟨fun hb ↦ ?_, fun h ↦ Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩⟩
  rcases Finset.mem_image.mp hb with ⟨⟨_, _⟩, hp, rfl⟩
  rcases Finset.mem_filter.mp hp with ⟨hpD, rfl⟩; exact hpD

private noncomputable def ageFiber {A B Y : Type*} (ℓ : AgeLabeling (A × B) Y) (a : A) :
    AgeLabeling B Y := ⟨ageFiberDom ℓ.dom a, fun b ↦ ℓ.label ⟨(a, b.1), mem_ageFiberDom.mp b.2⟩⟩

private noncomputable def ageUncurryDom {A B Y : Type*}
    (N : AgeLabeling A (NonemptyAgeLabeling B Y)) : Finset (A × B) :=
  let _ := Classical.decEq (A × B)
  N.dom.attach.biUnion fun a ↦ ((N.label a).1.dom).image fun b ↦ (a.1, b)

private theorem mem_ageUncurryDom {A B Y : Type*}
    {N : AgeLabeling A (NonemptyAgeLabeling B Y)} {p : A × B} :
    p ∈ ageUncurryDom N ↔ ∃ ha : p.1 ∈ N.dom, p.2 ∈ (N.label ⟨p.1, ha⟩).1.dom := by
  dsimp [ageUncurryDom]; let _ := Classical.decEq (A × B)
  refine ⟨fun hp ↦ ?_, fun ⟨ha, hb⟩ ↦ Finset.mem_biUnion.mpr
    ⟨⟨p.1, ha⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨p.2, hb, Prod.eta p⟩⟩⟩
  rcases Finset.mem_biUnion.mp hp with ⟨⟨a, ha⟩, _, hb⟩
  rcases Finset.mem_image.mp hb with ⟨b, hbdom, heq⟩; cases heq; exact ⟨ha, hbdom⟩

/-- Canonical fiber decomposition equivalence between age labelings of `A × B` by `Y` and age
labelings of `A` by nonempty age labelings `NonemptyAgeLabeling B Y`. -/
noncomputable def ageLabelingLexProdEquivNonempty (A B Y : Type*) :
    AgeLabeling (A × B) Y ≃ AgeLabeling A (NonemptyAgeLabeling B Y) where
  toFun ℓ :=
    { dom := ageBaseDom ℓ.dom
      label := fun a ↦ ⟨ageFiber ℓ a.1,
        let ⟨b, hab⟩ := mem_ageBaseDom.mp a.2; ⟨b, mem_ageFiberDom.mpr hab⟩⟩ }
  invFun N :=
    { dom := ageUncurryDom N
      label := fun p ↦ let h := mem_ageUncurryDom.mp p.2
        (N.label ⟨p.1.1, h.choose⟩).1.label ⟨p.1.2, h.choose_spec⟩ }
  left_inv ℓ := AgeLabeling.ext (Finset.ext fun ⟨a, b⟩ ↦ by
      simp only [mem_ageUncurryDom, mem_ageBaseDom, ageFiber, mem_ageFiberDom]
      exact ⟨fun ⟨_, hb⟩ ↦ hb, fun hab ↦ ⟨⟨b, hab⟩, hab⟩⟩) fun _ _ _ ↦ rfl
  right_inv N := AgeLabeling.ext (Finset.ext fun a ↦ by
      simp only [mem_ageBaseDom, mem_ageUncurryDom]
      exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ let ⟨b, hb⟩ := (N.label ⟨a, ha⟩).2; ⟨b, ha, hb⟩⟩)
    fun a _ h₂ ↦ Subtype.ext (AgeLabeling.ext (Finset.ext fun b ↦ by
      simp only [ageFiber, mem_ageFiberDom, mem_ageUncurryDom]
      exact ⟨fun ⟨_, hb⟩ ↦ hb, fun hb ↦ ⟨h₂, hb⟩⟩) fun _ _ _ ↦ rfl)

private def forgetNonempty {A B Y : Type*} (N : AgeLabeling A (NonemptyAgeLabeling B Y)) :
    AgeLabeling A (AgeLabeling B Y) := ⟨N.dom, fun a ↦ (N.label a).1⟩

private theorem forgetNonempty_injective {A B Y : Type*} :
    Function.Injective (forgetNonempty (A := A) (B := B) (Y := Y)) := by
  rintro ⟨d₁, l₁⟩ ⟨d₂, l₂⟩ h
  have hd : d₁ = d₂ := congrArg AgeLabeling.dom h; subst hd
  injection h with _ hl; congr; funext a; exact Subtype.ext (congrFun hl a)

/-- Fiber decomposition map sending an age labeling `ℓ : AgeLabeling (A × B) Y` to the nested age
labeling `AgeLabeling A (AgeLabeling B Y)` supported on the nonempty fibers of `ℓ`. -/
noncomputable def ageLabelingLexProdToNested {A B Y : Type*} (ℓ : AgeLabeling (A × B) Y) :
    AgeLabeling A (AgeLabeling B Y) :=
  forgetNonempty (ageLabelingLexProdEquivNonempty A B Y ℓ)

/-- Membership in the outer domain of `ageLabelingLexProdToNested ℓ`. -/
@[simp] theorem mem_ageLabelingLexProdToNested_dom {A B Y : Type*}
    {ℓ : AgeLabeling (A × B) Y} {a : A} :
    a ∈ (ageLabelingLexProdToNested ℓ).dom ↔ ∃ b : B, (a, b) ∈ ℓ.dom := by exact mem_ageBaseDom

/-- Membership in the fiber domain at `a` of `ageLabelingLexProdToNested ℓ`. -/
@[simp] theorem mem_ageLabelingLexProdToNested_label_dom {A B Y : Type*}
    {ℓ : AgeLabeling (A × B) Y} (a : (ageLabelingLexProdToNested ℓ).dom) {b : B} :
    b ∈ ((ageLabelingLexProdToNested ℓ).label a).dom ↔ (a.1, b) ∈ ℓ.dom := by exact mem_ageFiberDom

/-- The fiber decomposition map `ageLabelingLexProdToNested` is injective. -/
theorem ageLabelingLexProdToNested_injective (A B Y : Type*) :
    Function.Injective (ageLabelingLexProdToNested (A := A) (B := B) (Y := Y)) :=
  forgetNonempty_injective.comp (ageLabelingLexProdEquivNonempty A B Y).injective

section AgeDomLexProd

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} [L₁.IsRelational] [L₂.IsRelational]
  {A B Y : Type*} [L₁.Structure A] [L₂.Structure B]

private theorem ageDom_lexProd_iff_nonempty {r : Y → Y → Prop}
    {ℓ₁ ℓ₂ : AgeLabeling (A × B) Y} :
    AgeDom (lexProd L₁ L₂) r ℓ₁ ℓ₂ ↔
      AgeDom L₁ (NonemptyAgeDom L₂ r)
        (ageLabelingLexProdEquivNonempty A B Y ℓ₁)
        (ageLabelingLexProdEquivNonempty A B Y ℓ₂) := by
  classical
  let e := ageLabelingLexProdEquivNonempty A B Y
  rw [ageDom_iff, ageDom_iff]
  constructor
  · rintro ⟨κ, hκ, hrel⟩
    obtain ⟨ι, ι', rfl⟩ := Embedding.exists_eq_lexProd κ
    have hι : ∀ a ∈ (e ℓ₁).dom, ι a ∈ (e ℓ₂).dom := fun a ha ↦ by
      rcases mem_ageBaseDom.mp ha with ⟨b, hab⟩
      exact mem_ageBaseDom.mpr ⟨ι' a b, hκ (a, b) hab⟩
    refine ⟨ι, hι, fun a ↦ ?_⟩
    rw [nonemptyAgeDom_iff, ageDom_iff]
    refine ⟨ι' a.1, fun b hb ↦ mem_ageFiberDom.mpr (hκ (a.1, b) (mem_ageFiberDom.mp hb)),
      fun b ↦ hrel ⟨(a.1, b.1), mem_ageFiberDom.mp b.2⟩⟩
  · rintro ⟨ι, hι, hfib⟩
    have hfib' : ∀ a : (e ℓ₁).dom,
        ∃ (θ : B ↪[L₂] B) (hθ : ∀ b ∈ ((e ℓ₁).label a).1.dom,
          θ b ∈ ((e ℓ₂).label ⟨ι a.1, hι a.1 a.2⟩).1.dom),
          ∀ b : ((e ℓ₁).label a).1.dom,
            r (((e ℓ₁).label a).1.label b)
              (((e ℓ₂).label ⟨ι a.1, hι a.1 a.2⟩).1.label ⟨θ b.1, hθ b.1 b.2⟩) :=
      fun a ↦ ageDom_iff.mp (nonemptyAgeDom_iff.mp (hfib a))
    let ι' : A → B ↪[L₂] B := fun a ↦
      if ha : a ∈ (e ℓ₁).dom then (hfib' ⟨a, ha⟩).choose
      else _root_.FirstOrder.Language.Embedding.refl L₂ B
    have hκ : ∀ p ∈ ℓ₁.dom, Embedding.lexProd ι ι' p ∈ ℓ₂.dom := by
      rintro ⟨a, b⟩ hab
      have ha : a ∈ (e ℓ₁).dom := mem_ageBaseDom.mpr ⟨b, hab⟩
      have hθ := (hfib' ⟨a, ha⟩).choose_spec.1 b (mem_ageFiberDom.mpr hab)
      simpa [ι', ha] using mem_ageFiberDom.mp hθ
    refine ⟨Embedding.lexProd ι ι', hκ, ?_⟩
    rintro ⟨⟨a, b⟩, hab⟩
    have ha : a ∈ (e ℓ₁).dom := mem_ageBaseDom.mpr ⟨b, hab⟩
    have hb : b ∈ ((e ℓ₁).label ⟨a, ha⟩).1.dom := mem_ageFiberDom.mpr hab
    have hr := (hfib' ⟨a, ha⟩).choose_spec.2 ⟨b, hb⟩
    have hsub : (⟨(ι a, (hfib' ⟨a, ha⟩).choose b),
        mem_ageFiberDom.mp ((hfib' ⟨a, ha⟩).choose_spec.1 b hb)⟩ : ℓ₂.dom) =
        ⟨Embedding.lexProd ι ι' (a, b), hκ (a, b) hab⟩ :=
      Subtype.ext (Prod.ext rfl (by simp [ι', ha]))
    change r (ℓ₁.label ⟨(a, b), hab⟩) (ℓ₂.label ⟨(ι a, (hfib' ⟨a, ha⟩).choose b), _⟩) at hr
    rwa [hsub] at hr

/-- Characterization of `AgeDom` on `lexProd L₁ L₂` via nested fiber domination
`AgeDom L₁ (AgeDom L₂ r)` along `ageLabelingLexProdToNested`. -/
theorem ageDom_lexProd_iff {r : Y → Y → Prop} {ℓ₁ ℓ₂ : AgeLabeling (A × B) Y} :
    AgeDom (lexProd L₁ L₂) r ℓ₁ ℓ₂ ↔
      AgeDom L₁ (AgeDom L₂ r)
        (ageLabelingLexProdToNested ℓ₁) (ageLabelingLexProdToNested ℓ₂) := by
  rw [ageDom_lexProd_iff_nonempty, ageDom_iff, ageDom_iff]; rfl

end AgeDomLexProd

section AgeDomLexProdBundled

variable (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) [L₁.IsRelational] [L₂.IsRelational]
  (A B : Type*) {Y : Type*} [L₁.Structure A] [L₂.Structure B]

/-- Relational isomorphism between `AgeDom (lexProd L₁ L₂) r` on `A × B` and nested domination
`AgeDom L₁ (NonemptyAgeDom L₂ r)` on nonempty fiber labelings. -/
noncomputable def ageDomLexProdRelIsoNonempty (r : Y → Y → Prop) :
    AgeDom (lexProd L₁ L₂) r (A := A × B) ≃r
      AgeDom L₁ (NonemptyAgeDom L₂ r (B := B)) (A := A) where
  toEquiv := ageLabelingLexProdEquivNonempty A B Y
  map_rel_iff' := ageDom_lexProd_iff_nonempty.symm

/-- Pointwise evaluation of `ageDomLexProdRelIsoNonempty`. -/
@[simp] theorem ageDomLexProdRelIsoNonempty_apply (r : Y → Y → Prop) (ℓ : AgeLabeling (A × B) Y) :
    ageDomLexProdRelIsoNonempty L₁ L₂ A B r ℓ = ageLabelingLexProdEquivNonempty A B Y ℓ := by rfl

/-- Relational embedding of `AgeDom (lexProd L₁ L₂) r` on `A × B` into nested domination
`AgeDom L₁ (AgeDom L₂ r)` via `ageLabelingLexProdToNested`. -/
noncomputable def ageDomLexProdRelEmbedding (r : Y → Y → Prop) :
    AgeDom (lexProd L₁ L₂) r (A := A × B) ↪r AgeDom L₁ (AgeDom L₂ r (A := B)) (A := A) where
  toFun := ageLabelingLexProdToNested
  inj' := ageLabelingLexProdToNested_injective A B Y
  map_rel_iff' := ageDom_lexProd_iff.symm

/-- Pointwise evaluation of `ageDomLexProdRelEmbedding`. -/
@[simp] theorem ageDomLexProdRelEmbedding_apply (r : Y → Y → Prop) (ℓ : AgeLabeling (A × B) Y) :
    ageDomLexProdRelEmbedding L₁ L₂ A B r ℓ = ageLabelingLexProdToNested ℓ := by rfl

end AgeDomLexProdBundled

section WellStructuredLexProd

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} [L₁.IsRelational] [L₂.IsRelational]
  {A B : Type*} [L₁.Structure A] [L₂.Structure B]

/-- If relational structures `(A, L₁)` and `(B, L₂)` are well-structured, then so is their
lexicographic product `(A × B, lexProd L₁ L₂)`. -/
theorem IsWellStructured.lexProd (hA : IsWellStructured L₁ A) (hB : IsWellStructured L₂ B) :
    IsWellStructured (lexProd L₁ L₂) (A × B) := by
  rw [isWellStructured_iff]
  intro Y r hr
  exact (ageDomLexProdRelEmbedding L₁ L₂ A B r).wellQuasiOrdered
    (hA.wellQuasiOrdered (hB.wellQuasiOrdered hr))

/-- If `(A, L₁)` is a well-structured relational structure and `(B, L₂)` is an
$\omega$-well-structured relational structure, then `(A × B, lexProd L₁ L₂)` is
$\omega$-well-structured. -/
theorem IsOmegaWellStructured.lexProd (hA : IsWellStructured L₁ A)
    (hB : IsOmegaWellStructured L₂ B) :
    IsOmegaWellStructured (lexProd L₁ L₂) (A × B) := by
  rw [isOmegaWellStructured_iff] at hB ⊢
  exact (ageDomLexProdRelEmbedding L₁ L₂ A B (· ≤ ·)).wellQuasiOrdered (hA.wellQuasiOrdered hB)

end WellStructuredLexProd

/-- Every iterated lexicographic product `(IterLexCarrier A k, iterLexLang L k)` of a
well-structured relational structure `(A, L)` is well-structured. -/
theorem IsWellStructured.iterLex {L : Language.{0, v}} [L.IsRelational] {A : Type*}
    [L.Structure A] (hA : IsWellStructured L A) :
    ∀ k : ℕ, IsWellStructured (iterLexLang L k) (IterLexCarrier A k)
  | 0 => hA
  | k + 1 => (hA.iterLex k).lexProd hA

/-- Every iterated lexicographic product `(IterLexCarrier A k, iterLexLang L k)` of a
well-structured relational structure `(A, L)` is $\omega$-well-structured. -/
theorem IsOmegaWellStructured.iterLex {L : Language.{0, v}} [L.IsRelational] {A : Type*}
    [L.Structure A] (hA : IsWellStructured L A) (k : ℕ) :
    IsOmegaWellStructured (iterLexLang L k) (IterLexCarrier A k) :=
  (hA.iterLex k).isOmegaWellStructured

end PaperLib.FirstOrder.Language
