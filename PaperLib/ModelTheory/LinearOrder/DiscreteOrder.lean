module

public import PaperLib.ModelTheory.LinearOrder.AtomicDNF
public import PaperLib.ModelTheory.LinearOrder.EffectiveQE

import PaperLib.ModelTheory.LinearOrder.DenseOrder

/-!
# Failure of Quantifier Elimination and Model Completeness for Discrete Linear Orders

This module proves order-embedding invariance of quantifier-free formulas in `Language.order` and
establishes that the discrete integer order `ℤ` fails quantifier elimination, quantifier-free
`∅`-definability of strict betweenness, and model completeness in both the strict-order signature
`Language.strictOrder` (`{<}`) and the weak-order signature `Language.order` (`{≤}`).

## Main declarations

- `FirstOrder.Language.order.Term.toVar`,
  `FirstOrder.Language.order.realize_term_orderEmbedding`,
  `FirstOrder.Language.BoundedFormula.IsQF.realize_order_iff_of_orderEmbedding`: variable
  extraction and order-embedding invariance of quantifier-free formulas in `Language.order`.
- `FirstOrder.Language.existsBetweenFormula`,
  `FirstOrder.Language.realize_existsBetweenFormula`, `Int.existsBetweenSet`,
  `Int.definable_existsBetweenSet_strictOrder`, `Int.definable_existsBetweenSet_order`: existential
  strict-betweenness formula and `∅`-definability of `{(z₀, z₁) ∈ ℤ² | ∃ y ∈ ℤ, z₀ < y < z₁}`.
- `Int.mulTwoOrderEmbedding`, `Int.mulTwoStrictOrderEmbedding`, `Int.mulTwoOrderLangEmbedding`,
  `Int.mulTwoEmptyConstStrictOrderEmbedding`, `Int.mulTwoEmptyConstOrderEmbedding`: doubling order
  and first-order embeddings `n ↦ 2 * n` on `ℤ`.
- `Int.not_isQFDefinable_existsBetweenSet_strictOrder`,
  `Int.not_isQFDefinable_existsBetweenSet_order`,
  `Int.not_hasQuantifierElimination_strictOrder`, `Int.not_hasQuantifierElimination_order`,
  `Int.not_hasQuantifierElimination_completeTheory_strictOrder`,
  `Int.not_hasQuantifierElimination_completeTheory_order`,
  `FirstOrder.Language.not_hasQuantifierElimination_strictLinearOrderTheory`,
  `FirstOrder.Language.not_hasQuantifierElimination_linearOrderTheory`: failure of quantifier-free
  definability and quantifier elimination on `ℤ` and linear-order theories.
- `Int.not_exists_elementaryEmbedding_mulTwo_strictOrder`,
  `Int.not_exists_elementaryEmbedding_mulTwo_order`,
  `Int.not_isModelComplete_completeTheory_strictOrder`,
  `Int.not_isModelComplete_completeTheory_order`,
  `FirstOrder.Language.not_isModelComplete_strictLinearOrderTheory`,
  `FirstOrder.Language.not_isModelComplete_linearOrderTheory`: non-elementarity of `n ↦ 2 * n` and
  failure of model completeness in `{<}` and `{≤}`.
-/

public section

universe u v w

section DiscreteOrderFailure

open FirstOrder FirstOrder.Language BoundedFormula

/-- Extracts the underlying variable from a term in `Language.order`. -/
@[expose] def FirstOrder.Language.order.Term.toVar {β : Type w} : Language.order.Term β → β
  | .var v => v
  | .func f _ => Empty.elim f

/-- Extracting the variable of `Term.var v` in `Language.order` yields `v`. -/
@[simp, grind =]
theorem FirstOrder.Language.order.Term.toVar_var {β : Type w} (v : β) :
    Language.order.Term.toVar (Term.var v : Language.order.Term β) = v := rfl

/-- Every term in `Language.order` is `Term.var (toVar t)`. -/
@[simp]
theorem FirstOrder.Language.order.Term.var_toVar {β : Type w} (t : Language.order.Term β) :
    Term.var (Language.order.Term.toVar t) = t := by
  cases t with
  | var _ => rfl
  | func f _ => exact Empty.elim f

/-- Canonical `Language.order`-embedding induced by any injective map `e : M → N` between `LE`
structures that preserves and reflects `≤`. -/
@[expose] def FirstOrder.Language.order.embeddingOfOrderMap {M N : Type*} [LE M] [LE N]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [Language.Structure Language.order N] [OrderedStructure Language.order N]
    (e : M → N) (hinj : Function.Injective e) (hle : ∀ {a b : M}, e a ≤ e b ↔ a ≤ b) :
    M ↪[Language.order] N where
  toFun := e
  inj' := hinj
  map_fun' {_} f _ := isEmptyElim f
  map_rel' {k} R x := match k, R with
    | 2, .le => by
      have hN := relMap_leSymb (L := Language.order) (M := N) (e ∘ x)
      have hM := relMap_leSymb (L := Language.order) (M := M) x
      exact hN.trans (hle.trans hM.symm)

/-- Any order embedding `e : M ↪o N` commutes with term realization in `Language.order`. -/
theorem FirstOrder.Language.order.realize_term_orderEmbedding {M N : Type*} [LE M] [LE N]
    [Language.Structure Language.order M] [Language.Structure Language.order N]
    (e : M ↪o N) {β : Type*} (t : Language.order.Term β) (env : β → M) :
    t.realize (e ∘ env) = e (t.realize env) := by
  rw [← Language.order.Term.var_toVar t]; rfl

/-- Any injective map `e : M → N` preserving and reflecting `≤` between ordered structures
preserves and reflects realization of all quantifier-free bounded formulas in `Language.order`. -/
theorem FirstOrder.Language.BoundedFormula.IsQF.realize_order_iff_of_le_iff_le
    {M N : Type*} [LE M] [LE N]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [Language.Structure Language.order N] [OrderedStructure Language.order N]
    {e : M → N} (hinj : Function.Injective e) (hle : ∀ {a b : M}, e a ≤ e b ↔ a ≤ b)
    {α : Type*} {n : ℕ} {ψ : Language.order.BoundedFormula α n} (hψ : ψ.IsQF)
    (v : α → M) (xs : Fin n → M) :
    ψ.Realize (e ∘ v) (e ∘ xs) ↔ ψ.Realize v xs :=
  hψ.realize_embedding (Language.order.embeddingOfOrderMap e hinj hle)

/-- Any injective order embedding `e : M ↪o N` between ordered structures preserves and reflects
realization of all quantifier-free bounded formulas in `Language.order`. -/
theorem FirstOrder.Language.BoundedFormula.IsQF.realize_order_iff_of_orderEmbedding
    {M N : Type*} [LE M] [LE N]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [Language.Structure Language.order N] [OrderedStructure Language.order N]
    (e : M ↪o N) {α : Type*} {n : ℕ} {ψ : Language.order.BoundedFormula α n} (hψ : ψ.IsQF)
    (v : α → M) (xs : Fin n → M) :
    ψ.Realize (e ∘ v) (e ∘ xs) ↔ ψ.Realize v xs :=
  hψ.realize_order_iff_of_le_iff_le e.injective e.map_rel_iff v xs

/-- The existential strict-betweenness bounded formula $\exists x\, (&0 < x \wedge x < &1)$ over two
bound variables in any strict-ordered language `L`. -/
@[expose] def FirstOrder.Language.existsBetweenFormula (L : Language.{u, v}) [IsStrictOrdered L] :
    L.BoundedFormula Empty 2 :=
  ∃' (((&0 : L.Term (Empty ⊕ Fin 2)).liftSucc.bdLt Term.lastVar) ⊓
    (Term.lastVar.bdLt (&1 : L.Term (Empty ⊕ Fin 2)).liftSucc))

/-- Definitional unfolding of `existsBetweenFormula`. -/
lemma FirstOrder.Language.existsBetweenFormula_def (L : Language.{u, v}) [IsStrictOrdered L] :
    existsBetweenFormula L =
      ∃' (((&0 : L.Term (Empty ⊕ Fin 2)).liftSucc.bdLt Term.lastVar) ⊓
        (Term.lastVar.bdLt (&1 : L.Term (Empty ⊕ Fin 2)).liftSucc)) :=
  rfl

/-- Realizing `existsBetweenFormula L` at `xs : Fin 2 → M` holds iff some `x : M` satisfies
`xs 0 < x ∧ x < xs 1`. -/
@[grind =]
theorem FirstOrder.Language.realize_existsBetweenFormula {L : Language.{u, v}} [IsStrictOrdered L]
    {M : Type w} [LT M] [L.Structure M] [L.StrictOrderedStructure M]
    (v : Empty → M) (xs : Fin 2 → M) :
    (existsBetweenFormula L).Realize v xs ↔ ∃ x : M, xs 0 < x ∧ x < xs 1 := by
  simp only [existsBetweenFormula, realize_ex, realize_inf, Term.realize_bdLt,
    Term.realize_liftSucc, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Function.comp_apply]

/-- The doubling strict order embedding `n ↦ 2 * n` on `ℤ`. -/
@[expose] def Int.mulTwoOrderEmbedding : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono (fun n : ℤ ↦ 2 * n) fun _ _ h ↦ by dsimp; omega

/-- Definitional unfolding of `Int.mulTwoOrderEmbedding`. -/
lemma Int.mulTwoOrderEmbedding_def :
    Int.mulTwoOrderEmbedding =
      OrderEmbedding.ofStrictMono (fun n : ℤ ↦ 2 * n) (fun _ _ h ↦ by dsimp; omega) :=
  rfl

/-- Applying `Int.mulTwoOrderEmbedding` to `n : ℤ` gives `2 * n`. -/
@[simp, grind =]
theorem Int.mulTwoOrderEmbedding_apply (n : ℤ) : Int.mulTwoOrderEmbedding n = 2 * n := rfl

/-- The doubling map `n ↦ 2 * n` as a `Language.strictOrder`-embedding `(ℤ, <) ↪ (ℤ, <)`. -/
@[expose] def Int.mulTwoStrictOrderEmbedding :
    @Language.Embedding Language.strictOrder ℤ ℤ
      (strictOrderStructure ℤ) (strictOrderStructure ℤ) := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ
  exact strictOrder.embeddingOfOrderEmbedding Int.mulTwoOrderEmbedding

/-- Applying `Int.mulTwoStrictOrderEmbedding` to `n : ℤ` gives `2 * n`. -/
@[simp, grind =]
theorem Int.mulTwoStrictOrderEmbedding_apply (n : ℤ) :
    Int.mulTwoStrictOrderEmbedding n = 2 * n := rfl

/-- The doubling map `n ↦ 2 * n` as a `Language.order`-embedding `(ℤ, ≤) ↪ (ℤ, ≤)`. -/
def Int.mulTwoOrderLangEmbedding :
    @Language.Embedding Language.order ℤ ℤ (orderStructure ℤ) (orderStructure ℤ) := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  exact Language.order.embeddingOfOrderEmbedding Int.mulTwoOrderEmbedding

/-- Applying `Int.mulTwoOrderLangEmbedding` to `n : ℤ` gives `2 * n`. -/
@[simp, grind =]
theorem Int.mulTwoOrderLangEmbedding_apply (n : ℤ) :
    Int.mulTwoOrderLangEmbedding n = 2 * n := by rfl

section EmptyConstStrictOrder

attribute [local instance] strictOrderStructure

/-- The doubling map `n ↦ 2 * n` as a `Language.strictOrder[[(∅ : Set ℤ)]]`-embedding on `ℤ`. -/
@[expose] def Int.mulTwoEmptyConstStrictOrderEmbedding :
    ℤ ↪[Language.strictOrder[[(∅ : Set ℤ)]]] ℤ where
  toFun n := 2 * n
  inj' _ _ h := by dsimp at h; omega
  map_fun' {k} f _ := match k, f with
    | 0, Sum.inl f => Empty.elim f
    | 0, Sum.inr c => c.2.elim
    | _ + 1, Sum.inl f => Empty.elim f
    | _ + 1, Sum.inr f => PEmpty.elim f
  map_rel' {k} r x := match k, r with
    | 2, Sum.inl .lt => by
      change 2 * x 0 < 2 * x 1 ↔ x 0 < x 1
      omega
    | _, Sum.inr r => isEmptyElim r

/-- Applying `Int.mulTwoEmptyConstStrictOrderEmbedding` to `n : ℤ` gives `2 * n`. -/
@[simp, grind =]
theorem Int.mulTwoEmptyConstStrictOrderEmbedding_apply (n : ℤ) :
    Int.mulTwoEmptyConstStrictOrderEmbedding n = 2 * n := rfl

end EmptyConstStrictOrder

section EmptyConstOrder

attribute [local instance] orderStructure

/-- The doubling map `n ↦ 2 * n` as a `Language.order[[(∅ : Set ℤ)]]`-embedding on `ℤ`. -/
@[expose] def Int.mulTwoEmptyConstOrderEmbedding : ℤ ↪[Language.order[[(∅ : Set ℤ)]]] ℤ where
  toFun n := 2 * n
  inj' _ _ h := by dsimp at h; omega
  map_fun' {k} f _ := match k, f with
    | 0, Sum.inl f => Empty.elim f
    | 0, Sum.inr c => c.2.elim
    | _ + 1, Sum.inl f => Empty.elim f
    | _ + 1, Sum.inr f => PEmpty.elim f
  map_rel' {k} r x := match k, r with
    | 2, Sum.inl .le => by
      change 2 * x 0 ≤ 2 * x 1 ↔ x 0 ≤ x 1
      omega
    | _, Sum.inr r => isEmptyElim r

/-- Applying `Int.mulTwoEmptyConstOrderEmbedding` to `n : ℤ` gives `2 * n`. -/
@[simp, grind =]
theorem Int.mulTwoEmptyConstOrderEmbedding_apply (n : ℤ) :
    Int.mulTwoEmptyConstOrderEmbedding n = 2 * n := rfl

end EmptyConstOrder

/-- The strict-betweenness locus `{(z₀, z₁) ∈ ℤ² | ∃ y ∈ ℤ, z₀ < y < z₁}`. -/
@[expose] def Int.existsBetweenSet : Set (Fin 2 → ℤ) :=
  {x : Fin 2 → ℤ | ∃ y : ℤ, x 0 < y ∧ y < x 1}

/-- Definitional unfolding of `Int.existsBetweenSet`. -/
lemma Int.existsBetweenSet_def :
    Int.existsBetweenSet = {x : Fin 2 → ℤ | ∃ y : ℤ, x 0 < y ∧ y < x 1} := rfl

/-- Membership in `Int.existsBetweenSet` holds iff some integer lies strictly between `x 0` and
`x 1`. -/
@[grind =]
theorem Int.mem_existsBetweenSet {x : Fin 2 → ℤ} :
    x ∈ Int.existsBetweenSet ↔ ∃ y : ℤ, x 0 < y ∧ y < x 1 := Iff.rfl

/-- `Int.existsBetweenSet` is `∅`-definable in `(ℤ, <)` over `Language.strictOrder`. -/
theorem Int.definable_existsBetweenSet_strictOrder :
    @Set.Definable ℤ ∅ Language.strictOrder (strictOrderStructure ℤ) (Fin 2)
      Int.existsBetweenSet := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ
  refine Set.empty_definable_iff.mpr
    ⟨∃' (((Term.var (Sum.inl 0) : Language.strictOrder.Term (Fin 2 ⊕ Fin 1)).bdLt
          (Term.var (Sum.inr 0))) ⊓
        ((Term.var (Sum.inr 0) : Language.strictOrder.Term (Fin 2 ⊕ Fin 1)).bdLt
          (Term.var (Sum.inl 1)))), ?_⟩
  ext x
  simp only [Int.mem_existsBetweenSet, Set.mem_ofPred_eq, Formula.Realize, realize_ex, realize_inf,
    Term.realize_bdLt, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  exact exists_congr fun y ↦ by rw [Fin.snoc_zero]

/-- `Int.existsBetweenSet` is `∅`-definable in `(ℤ, ≤)` over `Language.order`. -/
theorem Int.definable_existsBetweenSet_order :
    @Set.Definable ℤ ∅ Language.order (orderStructure ℤ) (Fin 2) Int.existsBetweenSet := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  refine Set.empty_definable_iff.mpr
    ⟨∃' (((Term.var (Sum.inl 0) : Language.order.Term (Fin 2 ⊕ Fin 1)).lt
          (Term.var (Sum.inr 0))) ⊓
        ((Term.var (Sum.inr 0) : Language.order.Term (Fin 2 ⊕ Fin 1)).lt
          (Term.var (Sum.inl 1)))), ?_⟩
  ext x
  simp only [Int.mem_existsBetweenSet, Set.mem_ofPred_eq, Formula.Realize, realize_ex, realize_inf,
    Term.realize_lt, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  exact exists_congr fun y ↦ by rw [Fin.snoc_zero]

/-- `Int.existsBetweenSet` is not quantifier-free definable over `∅` in `(ℤ, <)`. -/
theorem Int.not_isQFDefinable_existsBetweenSet_strictOrder :
    ¬ @Set.IsQFDefinable ℤ ∅ Language.strictOrder (strictOrderStructure ℤ) (Fin 2)
        Int.existsBetweenSet := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ
  intro hs
  have hcomp :
      (Int.mulTwoEmptyConstStrictOrderEmbedding : ℤ → ℤ) ∘ (![0, 1] : Fin 2 → ℤ) = ![0, 2] := by
    ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
  have hmem := hs.mem_comp_embedding_iff Int.mulTwoEmptyConstStrictOrderEmbedding
    (![0, 1] : Fin 2 → ℤ)
  rw [hcomp] at hmem
  obtain ⟨y, hy0, hy1⟩ := hmem.mp ⟨1, by decide, by decide⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy0 hy1
  omega

/-- `Int.existsBetweenSet` is not quantifier-free definable over `∅` in `(ℤ, ≤)`. -/
theorem Int.not_isQFDefinable_existsBetweenSet_order :
    ¬ @Set.IsQFDefinable ℤ ∅ Language.order (orderStructure ℤ) (Fin 2) Int.existsBetweenSet := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  intro hs
  have hcomp :
      (Int.mulTwoEmptyConstOrderEmbedding : ℤ → ℤ) ∘ (![0, 1] : Fin 2 → ℤ) = ![0, 2] := by
    ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
  have hmem := hs.mem_comp_embedding_iff Int.mulTwoEmptyConstOrderEmbedding (![0, 1] : Fin 2 → ℤ)
  rw [hcomp] at hmem
  obtain ⟨y, hy0, hy1⟩ := hmem.mp ⟨1, by decide, by decide⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy0 hy1
  omega

/-- `(ℤ, <)` does not admit structure-level quantifier elimination in `Language.strictOrder`. -/
theorem Int.not_hasQuantifierElimination_strictOrder :
    ¬ @Structure.HasQuantifierElimination Language.strictOrder ℤ (strictOrderStructure ℤ) := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ
  intro hQE
  exact Int.not_isQFDefinable_existsBetweenSet_strictOrder
    ((Set.empty_definable_iff_isQFDefinable hQE).mp Int.definable_existsBetweenSet_strictOrder)

/-- `(ℤ, ≤)` does not admit structure-level quantifier elimination in `Language.order`. -/
theorem Int.not_hasQuantifierElimination_order :
    ¬ @Structure.HasQuantifierElimination Language.order ℤ (orderStructure ℤ) := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  intro hQE
  exact Int.not_isQFDefinable_existsBetweenSet_order
    ((Set.empty_definable_iff_isQFDefinable hQE).mp Int.definable_existsBetweenSet_order)

/-- The complete theory of `(ℤ, <)` in `Language.strictOrder` does not admit quantifier
elimination. -/
theorem Int.not_hasQuantifierElimination_completeTheory_strictOrder :
    ¬ (@Language.completeTheory Language.strictOrder ℤ
        (strictOrderStructure ℤ)).HasQuantifierElimination := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ
  exact mt (Structure.hasQuantifierElimination_iff_completeTheory Language.strictOrder ℤ).mpr
    Int.not_hasQuantifierElimination_strictOrder

/-- The complete theory of `(ℤ, ≤)` in `Language.order` does not admit quantifier elimination. -/
theorem Int.not_hasQuantifierElimination_completeTheory_order :
    ¬ (@Language.completeTheory Language.order ℤ (orderStructure ℤ)).HasQuantifierElimination := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  exact mt (Structure.hasQuantifierElimination_iff_completeTheory Language.order ℤ).mpr
    Int.not_hasQuantifierElimination_order

/-- `strictLinearOrderTheory Language.strictOrder` does not admit quantifier elimination. -/
theorem FirstOrder.Language.not_hasQuantifierElimination_strictLinearOrderTheory :
    ¬ (strictLinearOrderTheory Language.strictOrder).HasQuantifierElimination := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ
  exact fun hQE ↦ Int.not_hasQuantifierElimination_strictOrder (hQE.structure_of_model ℤ)

/-- `Language.order.linearOrderTheory` does not admit quantifier elimination. -/
theorem FirstOrder.Language.not_hasQuantifierElimination_linearOrderTheory :
    ¬ Language.order.linearOrderTheory.HasQuantifierElimination := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  exact fun hQE ↦ Int.not_hasQuantifierElimination_order (hQE.structure_of_model ℤ)

/-- The doubling embedding `n ↦ 2 * n` on `(ℤ, <)` does not lift to an elementary
`Language.strictOrder`-embedding. -/
theorem Int.not_exists_elementaryEmbedding_mulTwo_strictOrder :
    ¬ ∃ g : @ElementaryEmbedding Language.strictOrder ℤ ℤ
        (strictOrderStructure ℤ) (strictOrderStructure ℤ),
        (g : ℤ → ℤ) = Int.mulTwoStrictOrderEmbedding := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ
  rintro ⟨g, hg⟩
  let φ : Language.strictOrder.Formula (Fin 2) :=
    ∃' (((Term.var (Sum.inl 0) : Language.strictOrder.Term (Fin 2 ⊕ Fin 1)).bdLt
          (Term.var (Sum.inr 0))) ⊓
        ((Term.var (Sum.inr 0) : Language.strictOrder.Term (Fin 2 ⊕ Fin 1)).bdLt
          (Term.var (Sum.inl 1))))
  have hmap := g.map_formula φ (![0, 1] : Fin 2 → ℤ)
  have hcomp : (g : ℤ → ℤ) ∘ (![0, 1] : Fin 2 → ℤ) = ![0, 2] := by
    rw [hg]
    ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
  rw [hcomp] at hmap
  have h02 : φ.Realize (![0, 2] : Fin 2 → ℤ) := by
    simp only [φ, Formula.Realize, realize_ex, realize_inf, Term.realize_bdLt, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨1, by decide, by decide⟩
  have h01 := hmap.mp h02
  simp only [φ, Formula.Realize, realize_ex, realize_inf, Term.realize_bdLt, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  obtain ⟨y, hy0, hy1⟩ := h01
  omega

/-- The doubling embedding `n ↦ 2 * n` on `(ℤ, ≤)` does not lift to an elementary
`Language.order`-embedding. -/
theorem Int.not_exists_elementaryEmbedding_mulTwo_order :
    ¬ ∃ g : @ElementaryEmbedding Language.order ℤ ℤ (orderStructure ℤ) (orderStructure ℤ),
        (g : ℤ → ℤ) = Int.mulTwoOrderLangEmbedding := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  rintro ⟨g, hg⟩
  let φ : Language.order.Formula (Fin 2) :=
    ∃' (((Term.var (Sum.inl 0) : Language.order.Term (Fin 2 ⊕ Fin 1)).lt
          (Term.var (Sum.inr 0))) ⊓
        ((Term.var (Sum.inr 0) : Language.order.Term (Fin 2 ⊕ Fin 1)).lt
          (Term.var (Sum.inl 1))))
  have hmap := g.map_formula φ (![0, 1] : Fin 2 → ℤ)
  have hcomp : (g : ℤ → ℤ) ∘ (![0, 1] : Fin 2 → ℤ) = ![0, 2] := by
    rw [hg]
    ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
  rw [hcomp] at hmap
  have h02 : φ.Realize (![0, 2] : Fin 2 → ℤ) := by
    simp only [φ, Formula.Realize, realize_ex, realize_inf, Term.realize_lt, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨1, by decide, by decide⟩
  have h01 := hmap.mp h02
  simp only [φ, Formula.Realize, realize_ex, realize_inf, Term.realize_lt, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  obtain ⟨y, hy0, hy1⟩ := h01
  omega

/-- The complete theory of `(ℤ, <)` in `Language.strictOrder` is not model-complete. -/
theorem Int.not_isModelComplete_completeTheory_strictOrder :
    ¬ (@Language.completeTheory Language.strictOrder ℤ
        (strictOrderStructure ℤ)).IsModelComplete := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ
  intro hMC
  let M : (Language.strictOrder.completeTheory ℤ).ModelType.{0, 0, 0} :=
    Theory.ModelType.of (Language.strictOrder.completeTheory ℤ) ℤ
  obtain ⟨g, hg⟩ := hMC M M Int.mulTwoStrictOrderEmbedding
  exact Int.not_exists_elementaryEmbedding_mulTwo_strictOrder ⟨g, hg⟩

/-- The complete theory of `(ℤ, ≤)` in `Language.order` is not model-complete. -/
theorem Int.not_isModelComplete_completeTheory_order :
    ¬ (@Language.completeTheory Language.order ℤ (orderStructure ℤ)).IsModelComplete := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  intro hMC
  let M : (Language.order.completeTheory ℤ).ModelType.{0, 0, 0} :=
    Theory.ModelType.of (Language.order.completeTheory ℤ) ℤ
  obtain ⟨g, hg⟩ := hMC M M Int.mulTwoOrderLangEmbedding
  exact Int.not_exists_elementaryEmbedding_mulTwo_order ⟨g, hg⟩

/-- `strictLinearOrderTheory Language.strictOrder` is not model-complete. -/
theorem FirstOrder.Language.not_isModelComplete_strictLinearOrderTheory :
    ¬ (strictLinearOrderTheory Language.strictOrder).IsModelComplete := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ
  intro hMC
  let M : (strictLinearOrderTheory Language.strictOrder).ModelType.{0, 0, 0} :=
    Theory.ModelType.of (strictLinearOrderTheory Language.strictOrder) ℤ
  obtain ⟨g, hg⟩ := hMC M M Int.mulTwoStrictOrderEmbedding
  exact Int.not_exists_elementaryEmbedding_mulTwo_strictOrder ⟨g, hg⟩

/-- `Language.order.linearOrderTheory` is not model-complete. -/
theorem FirstOrder.Language.not_isModelComplete_linearOrderTheory :
    ¬ Language.order.linearOrderTheory.IsModelComplete := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  intro hMC
  let M : Language.order.linearOrderTheory.ModelType.{0, 0, 0} :=
    Theory.ModelType.of Language.order.linearOrderTheory ℤ
  obtain ⟨g, hg⟩ := hMC M M Int.mulTwoOrderLangEmbedding
  exact Int.not_exists_elementaryEmbedding_mulTwo_order ⟨g, hg⟩

end DiscreteOrderFailure
