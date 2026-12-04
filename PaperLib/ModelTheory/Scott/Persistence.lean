module

public import PaperLib.ModelTheory.Scott.Hierarchy

/-!
# Induced Relational Subset Structures and $\Sigma^{\mathrm{inf}}_2$ Persistence

This module equips arbitrary subsets of a relational $\mathcal{L}$-structure with induced
relational $\mathcal{L}$-structures and canonical $\mathcal{L}$-embeddings, and proves the
finite-substructure persistence theorem for $\Sigma^{\mathrm{inf}}_2$ truth and
$\Pi^{\mathrm{inf}}_2$ refutation across arbitrary branching carriers.

## Main declarations

- `FirstOrder.Language.relationalSetStructure`, `FirstOrder.Language.relMap_relationalSetStructure`:
  induced relational $\mathcal{L}$-structure on an arbitrary subset $S \subseteq M$.
- `FirstOrder.Language.relationalSetEmbedding`, `FirstOrder.Language.relationalSetInclusion`,
  `FirstOrder.Language.relationalSetInclusion_refl`,
  `FirstOrder.Language.relationalSetInclusion_trans`,
  `FirstOrder.Language.relationalSetEmbedding_comp_relationalSetInclusion`: canonical subset and
  inclusion $\mathcal{L}$-embeddings and their functorial composition laws.
- `FirstOrder.Language.exists_finite_subset_forall_realize_of_isInfSigma_two`,
  `FirstOrder.Language.exists_finite_subset_forall_not_realize_of_isInfPi_two`,
  `FirstOrder.Language.exists_finite_structure_realize_of_isInfSigma_two`,
  `FirstOrder.Language.exists_nontrivial_finite_structure_realize_of_isInfSigma_two`:
  finite-substructure persistence for $\Sigma^{\mathrm{inf}}_2$ formulas and sentences and
  $\Pi^{\mathrm{inf}}_2$ refutations, together with a nontrivial infinite witness.
-/

@[expose] public section

universe u v o uι w

namespace FirstOrder.Language

section Persistence

variable {L : Language.{u, v}} [L.IsRelational] {M : Type w} [L.Structure M]

/-- Induced `L`-structure on an arbitrary subset `S ⊆ M` of a relational `L`-structure `M`,
interpreting relations by restriction along the subtype coercion `S → M`. -/
@[instance_reducible]
def relationalSetStructure (S : Set M) : L.Structure S where
  funMap f := isEmptyElim f
  RelMap R xs := Structure.RelMap (L := L) R (fun i ↦ (xs i : M))

attribute [local instance] relationalSetStructure

/-- A relation holds in `relationalSetStructure S` if and only if it holds on the coerced tuple in
`M`. -/
@[simp, grind =]
theorem relMap_relationalSetStructure (S : Set M) {k : ℕ} (R : L.Relations k) (xs : Fin k → S) :
    Structure.RelMap (L := L) R xs ↔ Structure.RelMap (L := L) R (fun i ↦ (xs i : M)) :=
  Iff.rfl

/-- Canonical `L`-embedding of a subset `S ⊆ M` equipped with `relationalSetStructure S` into
`M`. -/
def relationalSetEmbedding (S : Set M) : S ↪[L] M where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} _ _ := Iff.rfl

/-- Pointwise evaluation of `relationalSetEmbedding S` as subtype coercion. -/
@[simp, grind =]
theorem relationalSetEmbedding_apply (S : Set M) (x : S) :
    relationalSetEmbedding (L := L) S x = (x : M) :=
  rfl

/-- Underlying function of `relationalSetEmbedding S`. -/
@[simp, grind =]
theorem coe_relationalSetEmbedding (S : Set M) :
    ⇑(relationalSetEmbedding (L := L) S) = (Subtype.val : S → M) :=
  rfl

/-- Canonical `L`-embedding between induced relational subset structures associated to an inclusion
`S ⊆ T`. -/
def relationalSetInclusion {S T : Set M} (h : S ⊆ T) : S ↪[L] T where
  toFun := Set.inclusion h
  inj' := Set.inclusion_injective h
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} _ _ := Iff.rfl

/-- Pointwise evaluation of `relationalSetInclusion h` as `Set.inclusion h`. -/
@[simp, grind =]
theorem relationalSetInclusion_apply {S T : Set M} (h : S ⊆ T) (x : S) :
    relationalSetInclusion (L := L) h x = Set.inclusion h x :=
  rfl

/-- Underlying function of `relationalSetInclusion h`. -/
@[simp, grind =]
theorem coe_relationalSetInclusion {S T : Set M} (h : S ⊆ T) :
    ⇑(relationalSetInclusion (L := L) h) = Set.inclusion h :=
  rfl

/-- The induced-structure inclusion along `Set.Subset.refl S` is the identity `L`-embedding. -/
@[simp, grind =]
theorem relationalSetInclusion_refl (S : Set M) :
    relationalSetInclusion (L := L) (Set.Subset.refl S) = Embedding.refl L S := by
  ext x
  rfl

/-- Composition of induced-structure inclusion `L`-embeddings agrees with subset transitivity. -/
@[simp, grind =]
theorem relationalSetInclusion_trans {R S T : Set M} (hRS : R ⊆ S) (hST : S ⊆ T) :
    (relationalSetInclusion (L := L) hST).comp (relationalSetInclusion (L := L) hRS) =
      relationalSetInclusion (L := L) (hRS.trans hST) := by
  ext x
  rfl

/-- Composing `relationalSetEmbedding T` with `relationalSetInclusion h` yields
`relationalSetEmbedding S`. -/
@[simp, grind =]
theorem relationalSetEmbedding_comp_relationalSetInclusion {S T : Set M} (h : S ⊆ T) :
    (relationalSetEmbedding (L := L) T).comp (relationalSetInclusion (L := L) h) =
      relationalSetEmbedding (L := L) S := by
  ext x
  rfl

private theorem eq_one_of_lt_two_of_one_le {δ : Ordinal.{o}} (h₂ : δ < 2) (h₁ : 1 ≤ δ) :
    δ = 1 := by
  have hsucc : (2 : Ordinal.{o}) = Order.succ 1 := by
    rw [Order.succ_eq_add_one, one_add_one_eq_two]
  exact le_antisymm (Order.le_of_lt_succ (hsucc ▸ h₂)) h₁

private theorem persistence_aux {ι : Type uι} :
    ∀ {n : ℕ} (φ : L.BoundedFormulaInf ι Empty n) (xs : Fin n → M),
      (φ.IsInfSigma (2 : Ordinal.{o}) → φ.Realize Empty.elim xs →
        ∃ F : Set M, F.Finite ∧ ∃ hxs : Set.range xs ⊆ F,
          ∀ (S : Set M) (hFS : F ⊆ S),
            φ.Realize (M := S) Empty.elim (fun i ↦ ⟨xs i, hFS (hxs (Set.mem_range_self i))⟩)) ∧
      (φ.IsInfPi (2 : Ordinal.{o}) → ¬φ.Realize Empty.elim xs →
        ∃ F : Set M, F.Finite ∧ ∃ hxs : Set.range xs ⊆ F,
          ∀ (S : Set M) (hFS : F ⊆ S),
            ¬φ.Realize (M := S) Empty.elim (fun i ↦ ⟨xs i, hFS (hxs (Set.mem_range_self i))⟩)) := by
  intro n φ
  induction φ with
  | falsum =>
    intro xs
    refine ⟨fun _ h ↦ h.elim, fun _ _ ↦ ⟨Set.range xs, Set.finite_range xs, subset_rfl, ?_⟩⟩
    intro S _
    simp
  | equal t₁ t₂ =>
    intro xs
    obtain ⟨i₁, rfl⟩ := Term.exists_eq_var_inr_of_isRelational t₁
    obtain ⟨i₂, rfl⟩ := Term.exists_eq_var_inr_of_isRelational t₂
    refine ⟨fun _ h ↦ ⟨Set.range xs, Set.finite_range xs, subset_rfl, fun S _ ↦ ?_⟩,
      fun _ h ↦ ⟨Set.range xs, Set.finite_range xs, subset_rfl, fun S _ ↦ ?_⟩⟩
    · simp only [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr] at h ⊢
      exact Subtype.ext h
    · simp only [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr,
        Subtype.ext_iff] at h ⊢
      exact h
  | rel R ts =>
    intro xs
    have hts : ∀ j, ∃ i, ts j = .var (.inr i) := fun j ↦
      Term.exists_eq_var_inr_of_isRelational (ts j)
    choose idx hidx using hts
    have hfun : ts = fun j ↦ .var (.inr (idx j)) := funext hidx
    subst hfun
    refine ⟨fun _ h ↦ ⟨Set.range xs, Set.finite_range xs, subset_rfl, fun S _ ↦ ?_⟩,
      fun _ h ↦ ⟨Set.range xs, Set.finite_range xs, subset_rfl, fun S _ ↦ ?_⟩⟩
    · simpa [BoundedFormulaInf.realize_rel] using h
    · simpa [BoundedFormulaInf.realize_rel] using h
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    constructor
    · intro hσ hreal
      rcases hσ with ⟨h₁, h₂⟩
      by_cases hφ₁ : φ₁.Realize Empty.elim xs
      · obtain ⟨F, hF, hxs, hS⟩ := (ih₂ xs).1 h₂ (hreal hφ₁)
        exact ⟨F, hF, hxs, fun S hFS _ ↦ hS S hFS⟩
      · obtain ⟨F, hF, hxs, hS⟩ := (ih₁ xs).2 h₁ hφ₁
        exact ⟨F, hF, hxs, fun S hFS hS₁ ↦ (hS S hFS hS₁).elim⟩
    · intro hπ hreal
      rcases hπ with ⟨h₁, h₂⟩
      rw [BoundedFormulaInf.realize_imp, not_imp] at hreal
      obtain ⟨F₁, hF₁, hxs₁, hS₁⟩ := (ih₁ xs).1 h₁ hreal.1
      obtain ⟨F₂, hF₂, hxs₂, hS₂⟩ := (ih₂ xs).2 h₂ hreal.2
      refine ⟨F₁ ∪ F₂, hF₁.union hF₂, hxs₁.trans Set.subset_union_left, fun S hFS ↦ ?_⟩
      rw [BoundedFormulaInf.realize_imp, not_imp]
      exact ⟨hS₁ S (Set.subset_union_left.trans hFS), hS₂ S (Set.subset_union_right.trans hFS)⟩
  | @all m ψ ih =>
    intro xs
    constructor
    · rintro ⟨δ, hδ₂, h₁δ, hψ⟩ hreal
      have hδ : δ = 1 := eq_one_of_lt_two_of_one_le hδ₂ h₁δ
      subst hδ
      have huniv : ψ.all.IsUniversal :=
        BoundedFormulaInf.infHierarchySigned_one_imp_universalSigned (s := true)
          ⟨le_rfl, hψ⟩
      refine ⟨Set.range xs, Set.finite_range xs, subset_rfl, fun S hFS ↦ ?_⟩
      apply huniv.realize_of_embedding (relationalSetEmbedding (L := L) S)
      simpa only [Subsingleton.elim (relationalSetEmbedding (L := L) S ∘ Empty.elim) Empty.elim,
        Function.comp_def, relationalSetEmbedding_apply] using hreal
    · rintro ⟨-, hψ⟩ hreal
      rw [BoundedFormulaInf.realize_all, not_forall] at hreal
      obtain ⟨y₀, hy₀⟩ := hreal
      let z : Fin (m + 1) → M := Fin.snoc xs y₀
      obtain ⟨F, hF, hsnoc, hS⟩ := (ih z).2 hψ hy₀
      have hxsF : Set.range xs ⊆ F := by
        rintro _ ⟨i, rfl⟩
        exact hsnoc ⟨i.castSucc, by simp [z]⟩
      have hy₀F : y₀ ∈ F := hsnoc ⟨Fin.last m, by simp [z]⟩
      refine ⟨F, hF, hxsF, fun S hFS hall ↦ ?_⟩
      rw [BoundedFormulaInf.realize_all] at hall
      let xsS : Fin m → S := fun i ↦ ⟨xs i, hFS (hxsF (Set.mem_range_self i))⟩
      let y₀S : S := ⟨y₀, hFS hy₀F⟩
      have hsub := hall y₀S
      have heq : Fin.snoc (α := fun _ ↦ S) xsS y₀S =
          fun i ↦ ⟨z i, hFS (hsnoc (Set.mem_range_self i))⟩ := by
        funext j
        induction j using Fin.lastCases with
        | last => simp [y₀S, z]
        | cast i => simp [xsS, z]
      rw [heq] at hsub
      exact hS S hFS hsub
  | iSup φs ih =>
    intro xs
    constructor
    · rintro ⟨-, hφs⟩ hreal
      rw [BoundedFormulaInf.realize_iSup] at hreal
      obtain ⟨i₀, hi₀⟩ := hreal
      obtain ⟨F, hF, hxs, hS⟩ := (ih i₀ xs).1 (hφs i₀) hi₀
      refine ⟨F, hF, hxs, fun S hFS ↦ ?_⟩
      rw [BoundedFormulaInf.realize_iSup]
      exact ⟨i₀, hS S hFS⟩
    · rintro ⟨δ, hδ₂, h₁δ, hφs⟩ hreal
      have hδ : δ = 1 := eq_one_of_lt_two_of_one_le hδ₂ h₁δ
      subst hδ
      have hexist : (BoundedFormulaInf.iSup φs).IsExistential :=
        BoundedFormulaInf.infHierarchySigned_one_imp_universalSigned (s := false)
          ⟨le_rfl, hφs⟩
      refine ⟨Set.range xs, Set.finite_range xs, subset_rfl, fun S hFS hSreal ↦ hreal ?_⟩
      simpa only [Subsingleton.elim (relationalSetEmbedding (L := L) S ∘ Empty.elim) Empty.elim,
        Function.comp_def, relationalSetEmbedding_apply] using
        hexist.realize_embedding (relationalSetEmbedding (L := L) S) hSreal
  | iInf φs ih =>
    intro xs
    constructor
    · rintro ⟨δ, hδ₂, h₁δ, hφs⟩ hreal
      have hδ : δ = 1 := eq_one_of_lt_two_of_one_le hδ₂ h₁δ
      subst hδ
      have huniv : (BoundedFormulaInf.iInf φs).IsUniversal :=
        BoundedFormulaInf.infHierarchySigned_one_imp_universalSigned (s := true)
          ⟨le_rfl, hφs⟩
      refine ⟨Set.range xs, Set.finite_range xs, subset_rfl, fun S hFS ↦ ?_⟩
      apply huniv.realize_of_embedding (relationalSetEmbedding (L := L) S)
      simpa only [Subsingleton.elim (relationalSetEmbedding (L := L) S ∘ Empty.elim) Empty.elim,
        Function.comp_def, relationalSetEmbedding_apply] using hreal
    · rintro ⟨-, hφs⟩ hreal
      rw [BoundedFormulaInf.realize_iInf, not_forall] at hreal
      obtain ⟨i₀, hi₀⟩ := hreal
      obtain ⟨F, hF, hxs, hS⟩ := (ih i₀ xs).2 (hφs i₀) hi₀
      refine ⟨F, hF, hxs, fun S hFS hall ↦ ?_⟩
      rw [BoundedFormulaInf.realize_iInf] at hall
      exact hS S hFS (hall i₀)

/-- **Finite-substructure persistence for $\Sigma^{\mathrm{inf}}_2$ formulas**: over any relational
language `L`, if a bounded $\Sigma^{\mathrm{inf}}_2$ formula `φ` with no free variables holds at a
tuple `xs : Fin n → M`, then there exists a finite subset `F ⊆ M` containing `Set.range xs` such
that `φ` holds at `xs` in the induced relational structure on every intermediate subset `S` with
`F ⊆ S ⊆ M`. -/
theorem exists_finite_subset_forall_realize_of_isInfSigma_two {ι : Type uι} {n : ℕ}
    {φ : L.BoundedFormulaInf ι Empty n} (hφ : φ.IsInfSigma (2 : Ordinal.{o}))
    {xs : Fin n → M} (hreal : φ.Realize Empty.elim xs) :
    ∃ F : Set M, F.Finite ∧ ∃ hxs : Set.range xs ⊆ F,
      ∀ (S : Set M) (hFS : F ⊆ S),
        φ.Realize (M := S) Empty.elim (fun i ↦ ⟨xs i, hFS (hxs (Set.mem_range_self i))⟩) :=
  (persistence_aux φ xs).1 hφ hreal

/-- **Finite-substructure persistence for $\Pi^{\mathrm{inf}}_2$ refutations**: over any relational
language `L`, if a bounded $\Pi^{\mathrm{inf}}_2$ formula `φ` with no free variables fails at a
tuple `xs : Fin n → M`, then there exists a finite subset `F ⊆ M` containing `Set.range xs` such
that `φ` fails at `xs` in the induced relational structure on every intermediate subset `S` with
`F ⊆ S ⊆ M`. -/
theorem exists_finite_subset_forall_not_realize_of_isInfPi_two {ι : Type uι} {n : ℕ}
    {φ : L.BoundedFormulaInf ι Empty n} (hφ : φ.IsInfPi (2 : Ordinal.{o}))
    {xs : Fin n → M} (hreal : ¬φ.Realize Empty.elim xs) :
    ∃ F : Set M, F.Finite ∧ ∃ hxs : Set.range xs ⊆ F,
      ∀ (S : Set M) (hFS : F ⊆ S),
        ¬φ.Realize (M := S) Empty.elim (fun i ↦ ⟨xs i, hFS (hxs (Set.mem_range_self i))⟩) :=
  (persistence_aux φ xs).2 hφ hreal

/-- Every $\Sigma^{\mathrm{inf}}_2$ sentence satisfied by a relational `L`-structure `M` is
satisfied by a finite `L`-structure in the same universe embedding into `M`. -/
theorem exists_finite_structure_realize_of_isInfSigma_two {ι : Type uι}
    {σ : L.SentenceInf ι} (hσ : σ.IsInfSigma (2 : Ordinal.{o}))
    (hreal : σ.Realize M) :
    ∃ (N : Type w) (_ : L.Structure N), Finite N ∧ Nonempty (N ↪[L] M) ∧ σ.Realize N := by
  rw [SentenceInf.realize_def, FormulaInf.realize_def] at hreal
  obtain ⟨F, hF, ⟨hxs, hS⟩⟩ :=
    exists_finite_subset_forall_realize_of_isInfSigma_two hσ hreal
  let _ := hF.to_subtype
  refine ⟨F, relationalSetStructure (L := L) F, inferInstance, ⟨relationalSetEmbedding F⟩, ?_⟩
  rw [SentenceInf.realize_def, FormulaInf.realize_def]
  have hS0 := hS F subset_rfl
  rwa [Unique.eq_default
    (fun i : Fin 0 ↦ (⟨(default : Fin 0 → M) i, hxs (Set.mem_range_self i)⟩ : F))] at hS0

/-- Nontrivial active witness for `exists_finite_structure_realize_of_isInfSigma_two`: the infinite
nontrivial carrier `ℕ` in `Language.empty` satisfies the $\Sigma^{\mathrm{inf}}_2$ sentence
$\exists v\,(v = v)$, which persists to a finite structure embedding into `ℕ`. -/
theorem exists_nontrivial_finite_structure_realize_of_isInfSigma_two :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (M : Type) (_ : L.Structure M)
      (_ : Nontrivial M) (_ : Infinite M) (σ : L.SentenceInf ℕ),
      σ.IsInfSigma (2 : Ordinal.{0}) ∧ σ.Realize M ∧
        ∃ (N : Type) (_ : L.Structure N), Finite N ∧ Nonempty (N ↪[L] M) ∧ σ.Realize N := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let σ : Language.empty.SentenceInf ℕ :=
    (BoundedFormulaInf.equal (&0) (&0) : Language.empty.BoundedFormulaInf ℕ Empty 1).ex
  have hσ : σ.IsInfSigma (2 : Ordinal.{0}) := by
    rw [BoundedFormulaInf.isInfSigma_def, BoundedFormulaInf.infHierarchySigned_ex_false]
    exact ⟨one_le_two, trivial⟩
  have hreal : σ.Realize ℕ := by
    rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_ex]
    exact ⟨0, by simp [BoundedFormulaInf.realize_equal]⟩
  exact ⟨Language.empty, inferInstance, ℕ, inferInstance, inferInstance, inferInstance, σ, hσ,
    hreal, exists_finite_structure_realize_of_isInfSigma_two hσ hreal⟩

end Persistence

end FirstOrder.Language
