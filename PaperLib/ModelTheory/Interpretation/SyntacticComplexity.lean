module

public import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation

/-!
# Interpretation Complexity and Prenex Hierarchy Transfer

This module formalizes the semantic prenex complexity of one-dimensional syntactic interpretations
(`FirstOrder.Language.SyntacticInterpretation.HasComplexity`), closure of semantic $\Sigma_n$ and
$\Pi_n$ fragments under variable relabeling (`relabelVars_mem_sigmaFragment`,
`relabelVars_mem_piFragment`), complexity bounds for recursive existential and universal term-graph,
tuple, and quantifier-free formula translations (`termFormulaEx_mem_sigmaFragment`,
`termFormulaAll_mem_piFragment`, `tupleFormulaEx_mem_sigmaFragment`,
`tupleFormulaAll_mem_piFragment`, `translateFormula_mem_sigmaFragment_and_piFragment`), and the
prenex $\Sigma_n$/$\Pi_n$ complexity transfer theorem (`exists_isSigma_and_isPi_add`,
`Interprets.isDeltaToDeltaInterpretation_isSigma`).

## Main declarations

- `FirstOrder.Language.SyntacticInterpretation.HasComplexity`,
  `FirstOrder.Language.SyntacticInterpretation.HasComplexity.mono`,
  `FirstOrder.Language.SyntacticInterpretation.IsQF.hasComplexity_zero`: semantic prenex complexity
  of defining formulas of a syntactic interpretation in an $L$-structure $M$.
- `FirstOrder.Language.SyntacticInterpretation.relabelVars_mem_sigmaFragment`,
  `FirstOrder.Language.SyntacticInterpretation.relabelVars_mem_piFragment`,
  `FirstOrder.Language.SyntacticInterpretation.termFormulaEx_mem_sigmaFragment`,
  `FirstOrder.Language.SyntacticInterpretation.termFormulaAll_mem_piFragment`,
  `FirstOrder.Language.SyntacticInterpretation.tupleFormulaEx_mem_sigmaFragment`,
  `FirstOrder.Language.SyntacticInterpretation.tupleFormulaAll_mem_piFragment`,
  `FirstOrder.Language.SyntacticInterpretation.translateFormula_mem_sigmaFragment_and_piFragment`:
  $\Sigma_{m+1}$ and $\Pi_{m+1}$ complexity bounds for recursive term, tuple, and quantifier-free
  formula translations.
- `FirstOrder.Language.SyntacticInterpretation.exists_isSigma_and_isPi_add`,
  `FirstOrder.Language.SyntacticInterpretation.exists_isSigma_add_of_isSigma`,
  `FirstOrder.Language.SyntacticInterpretation.exists_isPi_add_of_isPi`,
  `FirstOrder.Language.SyntacticInterpretation.Interprets.isDeltaToDeltaInterpretation_isSigma`:
  simultaneous $\Sigma_n \mapsto \Sigma_{n+m+1}$ and $\Pi_n \mapsto \Pi_{n+m+1}$ hierarchy transfer
  and induced $\Sigma_{n+m+1}$-to-$\Sigma_n$ coordinate interpretations.
-/

@[expose] public section

section ComplexityAndTransfer

/- Explicit universes `u`, `v`, `u'`, `v'`, `w`, and `w'` allow `L`, `L'`, `M`, and `N` to vary
in independent universe levels. -/
universe u v u' v' w w'

namespace FirstOrder.Language.SyntacticInterpretation

open BoundedFormula

variable {L : Language.{u, v}} {L' : Language.{u', v'}}
variable {M : Type w} {N : Type w'}
variable {α β γ : Type*} {k m n : ℕ}

/-- Predicate `HasComplexity I M m` asserting that all defining formulas of `I` belong to both
`sigmaFragment M _ 0 m` and `piFragment M _ 0 m`. -/
def HasComplexity (I : L.SyntacticInterpretation L') (M : Type w) [L.Structure M]
    (m : ℕ) : Prop :=
  (I.domFormula ∈ sigmaFragment M (Fin 1) 0 m ∧ I.domFormula ∈ piFragment M (Fin 1) 0 m) ∧
  (I.eqFormula ∈ sigmaFragment M (Fin 2) 0 m ∧ I.eqFormula ∈ piFragment M (Fin 2) 0 m) ∧
  (∀ {r : ℕ} (f : L'.Functions r),
    I.funFormula f ∈ sigmaFragment M (Fin r ⊕ Fin 1) 0 m ∧
      I.funFormula f ∈ piFragment M (Fin r ⊕ Fin 1) 0 m) ∧
  (∀ {r : ℕ} (R : L'.Relations r),
    I.relFormula R ∈ sigmaFragment M (Fin r) 0 m ∧ I.relFormula R ∈ piFragment M (Fin r) 0 m)

section HasComplexityDefs

variable [L.Structure M]

/-- Unfolds `I.HasComplexity M m` into `sigmaFragment` and `piFragment` membership of each
defining formula of `I`. -/
@[grind =]
lemma hasComplexity_iff (I : L.SyntacticInterpretation L') :
    I.HasComplexity M m ↔
      (I.domFormula ∈ sigmaFragment M (Fin 1) 0 m ∧ I.domFormula ∈ piFragment M (Fin 1) 0 m) ∧
      (I.eqFormula ∈ sigmaFragment M (Fin 2) 0 m ∧ I.eqFormula ∈ piFragment M (Fin 2) 0 m) ∧
      (∀ {r : ℕ} (f : L'.Functions r),
        I.funFormula f ∈ sigmaFragment M (Fin r ⊕ Fin 1) 0 m ∧
          I.funFormula f ∈ piFragment M (Fin r ⊕ Fin 1) 0 m) ∧
      (∀ {r : ℕ} (R : L'.Relations r),
        I.relFormula R ∈ sigmaFragment M (Fin r) 0 m ∧
          I.relFormula R ∈ piFragment M (Fin r) 0 m) := Iff.rfl

/-- Under `I.HasComplexity M m`, `I.domFormula` belongs to both `sigmaFragment` and `piFragment` at
level `m`. -/
lemma HasComplexity.dom_mem {I : L.SyntacticInterpretation L'} (h : I.HasComplexity M m) :
    I.domFormula ∈ sigmaFragment M (Fin 1) 0 m ∧ I.domFormula ∈ piFragment M (Fin 1) 0 m := h.1

/-- Under `I.HasComplexity M m`, `I.eqFormula` belongs to both `sigmaFragment` and `piFragment` at
level `m`. -/
lemma HasComplexity.eq_mem {I : L.SyntacticInterpretation L'} (h : I.HasComplexity M m) :
    I.eqFormula ∈ sigmaFragment M (Fin 2) 0 m ∧ I.eqFormula ∈ piFragment M (Fin 2) 0 m := h.2.1

/-- Under `I.HasComplexity M m`, every `I.funFormula f` belongs to both `sigmaFragment` and
`piFragment` at level `m`. -/
lemma HasComplexity.fun_mem {I : L.SyntacticInterpretation L'} (h : I.HasComplexity M m)
    {r : ℕ} (f : L'.Functions r) :
    I.funFormula f ∈ sigmaFragment M (Fin r ⊕ Fin 1) 0 m ∧
      I.funFormula f ∈ piFragment M (Fin r ⊕ Fin 1) 0 m := h.2.2.1 f

/-- Under `I.HasComplexity M m`, every `I.relFormula R` belongs to both `sigmaFragment` and
`piFragment` at level `m`. -/
lemma HasComplexity.rel_mem {I : L.SyntacticInterpretation L'} (h : I.HasComplexity M m)
    {r : ℕ} (R : L'.Relations r) :
    I.relFormula R ∈ sigmaFragment M (Fin r) 0 m ∧
      I.relFormula R ∈ piFragment M (Fin r) 0 m := h.2.2.2 R

/-- Monotonicity of semantic interpretation complexity in the hierarchy level: if
`I.HasComplexity M m` and `m ≤ n`, then `I.HasComplexity M n`. -/
lemma HasComplexity.mono {I : L.SyntacticInterpretation L'} (hI : I.HasComplexity M m)
    (hmn : m ≤ n) : I.HasComplexity M n :=
  ⟨⟨sigmaFragment_mono L M _ 0 hmn hI.dom_mem.1, piFragment_mono L M _ 0 hmn hI.dom_mem.2⟩,
   ⟨sigmaFragment_mono L M _ 0 hmn hI.eq_mem.1, piFragment_mono L M _ 0 hmn hI.eq_mem.2⟩,
   fun f ↦ ⟨sigmaFragment_mono L M _ 0 hmn (hI.fun_mem f).1,
     piFragment_mono L M _ 0 hmn (hI.fun_mem f).2⟩,
   fun R ↦ ⟨sigmaFragment_mono L M _ 0 hmn (hI.rel_mem R).1,
     piFragment_mono L M _ 0 hmn (hI.rel_mem R).2⟩⟩

end HasComplexityDefs

/-- Every quantifier-free syntactic interpretation (`SyntacticInterpretation.IsQF`) has semantic
complexity $0$ (`SyntacticInterpretation.HasComplexity M 0`) in any $L$-structure $M$. -/
lemma IsQF.hasComplexity_zero {I : L.SyntacticInterpretation L'} (hI : I.IsQF)
    (M : Type w) [L.Structure M] : I.HasComplexity M 0 :=
  ⟨⟨(hI.dom_isQF.isSigma 0).mem_sigmaFragment, (hI.dom_isQF.isPi 0).mem_piFragment⟩,
   ⟨(hI.eq_isQF.isSigma 0).mem_sigmaFragment, (hI.eq_isQF.isPi 0).mem_piFragment⟩,
   fun f ↦ ⟨((hI.fun_isQF f).isSigma 0).mem_sigmaFragment,
     ((hI.fun_isQF f).isPi 0).mem_piFragment⟩,
   fun R ↦ ⟨((hI.rel_isQF R).isSigma 0).mem_sigmaFragment,
     ((hI.rel_isQF R).isPi 0).mem_piFragment⟩⟩

section TermAndFormulaBounds

variable [L.Structure M]

/-- Variable relabeling via `BoundedFormula.relabelVars` preserves membership in the semantic
prenex fragment `BoundedFormula.sigmaFragment`. -/
lemma relabelVars_mem_sigmaFragment {δ : Type*} {g : δ → α ⊕ Fin k} {φ : L.BoundedFormula δ 0}
    (h : φ ∈ sigmaFragment M δ 0 n) : relabelVars g φ ∈ sigmaFragment M α k n := by
  rw [mem_sigmaFragment_iff] at h ⊢
  obtain ⟨ψ, hψ, heq⟩ := h
  refine ⟨relabelVars g ψ, hψ.relabelVars, fun v xs ↦ ?_⟩
  rw [realize_relabelVars, realize_relabelVars]
  exact heq _ _

/-- Variable relabeling via `BoundedFormula.relabelVars` preserves membership in the semantic
prenex fragment `BoundedFormula.piFragment`. -/
lemma relabelVars_mem_piFragment {δ : Type*} {g : δ → α ⊕ Fin k} {φ : L.BoundedFormula δ 0}
    (h : φ ∈ piFragment M δ 0 n) : relabelVars g φ ∈ piFragment M α k n := by
  rw [mem_piFragment_iff] at h ⊢
  obtain ⟨ψ, hψ, heq⟩ := h
  refine ⟨relabelVars g ψ, hψ.relabelVars, fun v xs ↦ ?_⟩
  rw [realize_relabelVars, realize_relabelVars]
  exact heq _ _

private lemma listInf_dom_mem_sigmaFragment {δ : Type*} (I : L.SyntacticInterpretation L')
    (hI : I.HasComplexity M m) {r : ℕ} (g : γ → δ ⊕ Fin r)
    {fs : Fin r → L.BoundedFormula (γ ⊕ Fin 1) 0}
    (hfs : ∀ i, fs i ∈ sigmaFragment M (γ ⊕ Fin 1) 0 (m + 1)) :
    listInf (List.ofFn fun i : Fin r ↦
      relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
        relabelVars (Sum.elim g (fun _ ↦ Sum.inr i)) (fs i)) ∈
      sigmaFragment M δ r (m + 1) := by
  have hFrag := isFragment_sigmaFragment L M δ r (m + 1)
  refine listInf_mem_of_isFragment hFrag fun φ hφ ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hφ
  exact hFrag.inf_mem
    (sigmaFragment_mono L M _ r (Nat.le_succ m) (relabelVars_mem_sigmaFragment hI.dom_mem.1))
    (relabelVars_mem_sigmaFragment (hfs i))

/-- If `I.HasComplexity M m`, then `I.termFormulaEx t` belongs to
`sigmaFragment M (γ ⊕ Fin 1) 0 (m + 1)`. -/
theorem termFormulaEx_mem_sigmaFragment (I : L.SyntacticInterpretation L')
    (hI : I.HasComplexity M m) (t : L'.Term γ) :
    I.termFormulaEx t ∈ sigmaFragment M (γ ⊕ Fin 1) 0 (m + 1) := by
  induction t with
  | var x =>
    rw [termFormulaEx_var]
    exact sigmaFragment_mono L M _ 0 (Nat.le_succ m) (relabelVars_mem_sigmaFragment hI.eq_mem.1)
  | @func r f ts ih =>
    rw [termFormulaEx_func]
    have hFrag := isFragment_sigmaFragment L M (γ ⊕ Fin 1) r (m + 1)
    exact exs_mem_sigmaFragment_succ (hFrag.inf_mem
      (listInf_dom_mem_sigmaFragment I hI (fun x ↦ Sum.inl (Sum.inl x)) ih)
      (sigmaFragment_mono L M _ r (Nat.le_succ m) (relabelVars_mem_sigmaFragment (hI.fun_mem f).1)))

/-- If `I.HasComplexity M m`, then `I.termFormulaAll t` belongs to
`piFragment M (γ ⊕ Fin 1) 0 (m + 1)`. -/
theorem termFormulaAll_mem_piFragment (I : L.SyntacticInterpretation L')
    (hI : I.HasComplexity M m) (t : L'.Term γ) :
    I.termFormulaAll t ∈ piFragment M (γ ⊕ Fin 1) 0 (m + 1) := by
  cases t with
  | var x =>
    rw [termFormulaAll_var]
    exact piFragment_mono L M _ 0 (Nat.le_succ m) (relabelVars_mem_piFragment hI.eq_mem.2)
  | @func r f ts =>
    rw [termFormulaAll_func]
    exact alls_mem_piFragment_succ (imp_mem_piFragment
      (listInf_dom_mem_sigmaFragment I hI (fun x ↦ Sum.inl (Sum.inl x)) fun i ↦
        I.termFormulaEx_mem_sigmaFragment hI (ts i))
      (piFragment_mono L M _ r (Nat.le_succ m) (relabelVars_mem_piFragment (hI.fun_mem f).2)))

/-- If `I.HasComplexity M m` and `θ ∈ BoundedFormula.sigmaFragment M (Fin r) 0 m`, then
`I.tupleFormulaEx ts θ` belongs to `BoundedFormula.sigmaFragment M γ 0 (m + 1)`. -/
lemma tupleFormulaEx_mem_sigmaFragment (I : L.SyntacticInterpretation L')
    (hI : I.HasComplexity M m) {r : ℕ} (ts : Fin r → L'.Term γ)
    {θ : L.BoundedFormula (Fin r) 0} (hθ : θ ∈ sigmaFragment M (Fin r) 0 m) :
    I.tupleFormulaEx ts θ ∈ sigmaFragment M γ 0 (m + 1) := by
  rw [tupleFormulaEx_def]
  exact exs_mem_sigmaFragment_succ ((isFragment_sigmaFragment L M γ r (m + 1)).inf_mem
    (listInf_dom_mem_sigmaFragment I hI Sum.inl fun i ↦
      I.termFormulaEx_mem_sigmaFragment hI (ts i))
    (sigmaFragment_mono L M _ r (Nat.le_succ m) (relabelVars_mem_sigmaFragment hθ)))

/-- If `I.HasComplexity M m` and `θ ∈ BoundedFormula.piFragment M (Fin r) 0 m`, then
`I.tupleFormulaAll ts θ` belongs to `BoundedFormula.piFragment M γ 0 (m + 1)`. -/
lemma tupleFormulaAll_mem_piFragment (I : L.SyntacticInterpretation L')
    (hI : I.HasComplexity M m) {r : ℕ} (ts : Fin r → L'.Term γ)
    {θ : L.BoundedFormula (Fin r) 0} (hθ : θ ∈ piFragment M (Fin r) 0 m) :
    I.tupleFormulaAll ts θ ∈ piFragment M γ 0 (m + 1) := by
  rw [tupleFormulaAll_def]
  exact alls_mem_piFragment_succ (imp_mem_piFragment
    (listInf_dom_mem_sigmaFragment I hI Sum.inl fun i ↦
      I.termFormulaEx_mem_sigmaFragment hI (ts i))
    (piFragment_mono L M _ r (Nat.le_succ m) (relabelVars_mem_piFragment hθ)))

/-- For any quantifier-free formula `φ : L'.BoundedFormula α k` and `I.HasComplexity M m`,
`I.translateFormula false φ` belongs to `BoundedFormula.sigmaFragment M α k (m + 1)` and
`I.translateFormula true φ` belongs to `BoundedFormula.piFragment M α k (m + 1)`. -/
lemma translateFormula_mem_sigmaFragment_and_piFragment
    (I : L.SyntacticInterpretation L') (hI : I.HasComplexity M m)
    {k : ℕ} {φ : L'.BoundedFormula α k} (hφ : φ.IsQF) :
    I.translateFormula false φ ∈ sigmaFragment M α k (m + 1) ∧
      I.translateFormula true φ ∈ piFragment M α k (m + 1) := by
  induction hφ with
  | falsum =>
    rw [translateFormula_falsum, translateFormula_falsum]
    exact ⟨(BoundedFormula.isQF_bot.isSigma (m + 1)).mem_sigmaFragment,
      (BoundedFormula.isQF_bot.isPi (m + 1)).mem_piFragment⟩
  | of_isAtomic hatom =>
    rcases hatom with ⟨t₁, t₂⟩ | ⟨R, ts⟩
    · rw [Term.bdEqual, translateFormula_equal_false, translateFormula_equal_true]
      exact ⟨relabelVars_mem_sigmaFragment (I.tupleFormulaEx_mem_sigmaFragment hI _ hI.eq_mem.1),
        relabelVars_mem_piFragment (I.tupleFormulaAll_mem_piFragment hI _ hI.eq_mem.2)⟩
    · rw [Relations.boundedFormula, translateFormula_rel_false, translateFormula_rel_true]
      exact ⟨relabelVars_mem_sigmaFragment
          (I.tupleFormulaEx_mem_sigmaFragment hI ts (hI.rel_mem R).1),
        relabelVars_mem_piFragment (I.tupleFormulaAll_mem_piFragment hI ts (hI.rel_mem R).2)⟩
  | imp _ _ ih₁ ih₂ =>
    rw [translateFormula_imp, translateFormula_imp, Bool.not_false, Bool.not_true]
    exact ⟨imp_mem_sigmaFragment ih₁.2 ih₂.1, imp_mem_piFragment ih₁.1 ih₂.2⟩

end TermAndFormulaBounds

section HierarchyShift

variable [L.Structure M] [L'.Structure N]

/-- Simultaneous hierarchy shift theorem for syntactic interpretations: if `I.HasComplexity M m`
and `I.Interprets M N π`, then every `IsSigma n` formula of $L'$ is equivalent on `I.domSet M` to
an `IsSigma (n + m + 1)` formula of $L$, and every `IsPi n` formula of $L'$ is equivalent on
`I.domSet M` to an `IsPi (n + m + 1)` formula of $L$. -/
theorem exists_isSigma_and_isPi_add (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (hComp : I.HasComplexity M m) (n : ℕ) :
    (∀ {k : ℕ} {φ : L'.BoundedFormula α k}, IsSigma n φ →
      ∃ ψ : L.BoundedFormula α k, IsSigma (n + m + 1) ψ ∧
        ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
          (ψ.Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs))) ∧
    (∀ {k : ℕ} {φ : L'.BoundedFormula α k}, IsPi n φ →
      ∃ ψ : L.BoundedFormula α k, IsPi (n + m + 1) ψ ∧
        ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
          (ψ.Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs))) := by
  induction n with
  | zero =>
    rw [Nat.zero_add]; refine ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩
    · rw [isSigma_zero_iff] at hφ
      have hmem := (I.translateFormula_mem_sigmaFragment_and_piFragment hComp hφ).1
      rw [mem_sigmaFragment_iff] at hmem
      obtain ⟨ψ, hψ, heq⟩ := hmem
      exact ⟨ψ, hψ, fun {v} hv {xs} hxs ↦
        (heq _ _).symm.trans (I.realize_translateFormula_iff hI _ false hv hxs)⟩
    · rw [isPi_zero_iff] at hφ
      have hmem := (I.translateFormula_mem_sigmaFragment_and_piFragment hComp hφ).2
      rw [mem_piFragment_iff] at hmem
      obtain ⟨ψ, hψ, heq⟩ := hmem
      exact ⟨ψ, hψ, fun {v} hv {xs} hxs ↦
        (heq _ _).symm.trans (I.realize_translateFormula_iff hI _ true hv hxs)⟩
  | succ n ih =>
    have hadd : n + 1 + m = n + m + 1 := Nat.succ_add n m
    refine ⟨fun {k φ} hφ ↦ ?_, fun {k φ} hφ ↦ ?_⟩
    · rw [isSigma_succ_def] at hφ
      induction hφ with
      | @base k φ hφ =>
        obtain ⟨ψ, hψ, hψ_iff⟩ := ih.2 hφ; rw [hadd]; exact ⟨ψ, hψ.isSigma_succ, hψ_iff⟩
      | @ex k θ _ ihEx =>
        obtain ⟨ψ, hψ, hψ_iff⟩ := ihEx
        have hdom : relabelVars (fun _ ↦ Sum.inr (Fin.last k)) I.domFormula ∈
            sigmaFragment M α (k + 1) (n + m + 1 + 1) :=
          sigmaFragment_mono L M α (k + 1) (by omega)
            (relabelVars_mem_sigmaFragment hComp.dom_mem.1)
        have hFrag := isFragment_sigmaFragment L M α (k + 1) (n + m + 1 + 1)
        rw [hadd] at hψ ⊢
        have hmem := ex_mem_sigmaFragment_succ (hFrag.inf_mem hdom hψ.mem_sigmaFragment)
        rw [mem_sigmaFragment_iff] at hmem
        obtain ⟨η, hη, heq⟩ := hmem
        refine ⟨η, hη, fun {v} hv {xs} hxs ↦ (heq v xs).symm.trans ?_⟩
        simp only [realize_ex, realize_inf, I.realize_domFormula_snoc_iff v xs]
        refine ⟨fun ⟨a, ha, hψa⟩ ↦
            ⟨π a, by rwa [← Fin.comp_snoc, ← hψ_iff hv (snoc_mem_domSet hxs ha)]⟩,
          fun ⟨y, hy⟩ ↦ by
            obtain ⟨a, ha, rfl⟩ := hI.surjOn_dom y
            exact ⟨a, ha, (hψ_iff hv (snoc_mem_domSet hxs ha)).mpr (by rwa [Fin.comp_snoc])⟩⟩
    · rw [isPi_succ_def] at hφ
      induction hφ with
      | @base k φ hφ =>
        obtain ⟨ψ, hψ, hψ_iff⟩ := ih.1 hφ; rw [hadd]; exact ⟨ψ, hψ.isPi_succ, hψ_iff⟩
      | @all k θ _ ihAll =>
        obtain ⟨ψ, hψ, hψ_iff⟩ := ihAll
        have hdom : relabelVars (fun _ ↦ Sum.inr (Fin.last k)) I.domFormula ∈
            sigmaFragment M α (k + 1) (n + m + 1 + 1) :=
          sigmaFragment_mono L M α (k + 1) (by omega)
            (relabelVars_mem_sigmaFragment hComp.dom_mem.1)
        have hFrag := isFragment_piFragment L M α (k + 1) (n + m + 1 + 1)
        rw [hadd] at hψ ⊢
        have hmem := all_mem_piFragment_succ (hFrag.sup_mem
          (not_mem_piFragment_of_mem_sigmaFragment hdom) hψ.mem_piFragment)
        rw [mem_piFragment_iff] at hmem
        obtain ⟨η, hη, heq⟩ := hmem
        refine ⟨η, hη, fun {v} hv {xs} hxs ↦ (heq v xs).symm.trans ?_⟩
        simp only [realize_all, realize_sup, realize_not, I.realize_domFormula_snoc_iff v xs,
          ← imp_iff_not_or]
        refine ⟨fun hall y ↦ ?_, fun hall a ha ↦ ?_⟩
        · obtain ⟨a, ha, rfl⟩ := hI.surjOn_dom y
          rw [← Fin.comp_snoc, ← hψ_iff hv (snoc_mem_domSet hxs ha)]; exact hall a ha
        · rw [hψ_iff hv (snoc_mem_domSet hxs ha), Fin.comp_snoc]; exact hall (π a)

/-- If `I.HasComplexity M m` and `I.Interprets M N π`, then every `IsSigma n` formula of $L'$ is
equivalent on `I.domSet M` to an `IsSigma (n + m + 1)` formula of $L$. -/
theorem exists_isSigma_add_of_isSigma (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (hComp : I.HasComplexity M m) {k : ℕ}
    {φ : L'.BoundedFormula α k} (hφ : IsSigma n φ) :
    ∃ ψ : L.BoundedFormula α k, IsSigma (n + m + 1) ψ ∧
      ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
        (ψ.Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs)) :=
  (I.exists_isSigma_and_isPi_add hI hComp n).1 hφ

/-- If `I.HasComplexity M m` and `I.Interprets M N π`, then every `IsPi n` formula of $L'$ is
equivalent on `I.domSet M` to an `IsPi (n + m + 1)` formula of $L$. -/
theorem exists_isPi_add_of_isPi (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (hComp : I.HasComplexity M m) {k : ℕ}
    {φ : L'.BoundedFormula α k} (hφ : IsPi n φ) :
    ∃ ψ : L.BoundedFormula α k, IsPi (n + m + 1) ψ ∧
      ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
        (ψ.Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs)) :=
  (I.exists_isSigma_and_isPi_add hI hComp n).2 hφ

/-- Whenever `hI : I.Interprets M N π` and `I.HasComplexity M m`, the associated coordinate
interpretation `I.toCoordinateInterpretation M π` is a
`CoordinateInterpretation.IsDeltaToDeltaInterpretation` from `IsSigma (n + m + 1)` formulas in $L$
to `IsSigma n` formulas in $L'$. -/
theorem Interprets.isDeltaToDeltaInterpretation_isSigma {I : L.SyntacticInterpretation L'}
    {π : M → N} (hI : I.Interprets M N π) (hComp : I.HasComplexity M m) (n : ℕ) :
    (I.toCoordinateInterpretation M π).IsDeltaToDeltaInterpretation
      {φ : L.Formula ((α × Fin 1) ⊕ (β × Fin 1)) | IsSigma (n + m + 1) φ}
      {φ : L'.Formula (α ⊕ β) | IsSigma n φ} := by
  refine CoordinateInterpretation.IsDeltaToDeltaInterpretation.of_coordLift
    (I.toCoordinateInterpretation M π) hI.isSurjectiveOnDomain (fun φ hφ ↦ ?_)
  obtain ⟨ψ, hψ, hψ_iff⟩ := I.exists_isSigma_add_of_isSigma hI hComp hφ
  let g : α ⊕ β → (α × Fin 1) ⊕ (β × Fin 1) := Sum.map (fun x ↦ (x, 0)) (fun y ↦ (y, 0))
  refine ⟨relabelVars (Sum.inl ∘ g) ψ, hψ.relabelVars, fun a b ha hb ↦ ?_⟩
  have ha' : ∀ x, a x 0 ∈ I.domSet M := fun x ↦ by
    simpa [toCoordinateInterpretation_domain] using ha x
  have hb' : ∀ y, b y 0 ∈ I.domSet M := fun y ↦ by
    simpa [toCoordinateInterpretation_domain] using hb y
  have hv : ∀ u : α ⊕ β, Sum.elim (fun x ↦ a x 0) (fun y ↦ b y 0) u ∈ I.domSet M :=
    Sum.rec ha' hb'
  have hxs : ∀ i : Fin 0, (default : Fin 0 → M) i ∈ I.domSet M := fun i ↦ Fin.elim0 i
  rw [Formula.Realize, realize_relabelVars]
  have hcomp1 : Sum.elim (Sum.elim (Function.uncurry a) (Function.uncurry b))
      (default : Fin 0 → M) ∘ (Sum.inl ∘ g) = Sum.elim (fun x ↦ a x 0) (fun y ↦ b y 0) := by
    ext u; rcases u with x | y <;> rfl
  have hcomp2 : π ∘ Sum.elim (fun x ↦ a x 0) (fun y ↦ b y 0) =
      Sum.elim (fun x ↦ (I.toCoordinateInterpretation M π).interpFun (a x))
        (fun y ↦ (I.toCoordinateInterpretation M π).interpFun (b y)) := by
    ext (_ | _) <;> simp [toCoordinateInterpretation_interpFun]
  rw [hcomp1, hψ_iff hv hxs, hcomp2, Subsingleton.elim (π ∘ (default : Fin 0 → M)) default]
  rfl

end HierarchyShift

end FirstOrder.Language.SyntacticInterpretation

end ComplexityAndTransfer

section ComplexityWitnesses

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

namespace FirstOrder.Language.SyntacticInterpretation

/-- Positive non-vacuity witness for `SyntacticInterpretation.HasComplexity` at level `0` on a
non-injective ring quotient interpretation. -/
theorem exists_nontrivial_hasComplexity :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.ring.Structure M) (_ : Language.ring.Structure N)
      (I : Language.ring.SyntacticInterpretation Language.ring) (π : M → N)
      (_ : ¬ Function.Injective π) (_ : I.Interprets M N π), I.HasComplexity M 0 := by
  obtain ⟨M, N, hM, hN, sM, sN, I, π, hπ, hvalid, hqf⟩ := exists_nontrivial_isQF
  exact ⟨M, N, hM, hN, sM, sN, I, π, hπ, hvalid, hqf.hasComplexity_zero M⟩

/-- Negative non-tautology witness for `SyntacticInterpretation.HasComplexity` at level `0` on a
nontrivial structure. -/
theorem exists_nontrivial_not_hasComplexity :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (I : L.SyntacticInterpretation Language.empty), ¬ I.HasComplexity M 0 := by
  obtain ⟨L, M, hM, instM, φ, hφ⟩ := exists_nontrivial_not_mem_sigmaFragment
  exact ⟨L, M, hM, instM, ⟨φ, ⊤, Empty.elim, Empty.elim⟩, fun h ↦ hφ h.dom_mem.1⟩

end FirstOrder.Language.SyntacticInterpretation

end ComplexityWitnesses
