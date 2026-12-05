module

public import PaperLib.ModelTheory.Interpretation.SyntacticComplexity

/-!
# Relational Complexity, Relation Erasure, and Sharp Prenex Transfer

This module formalizes relational complexity of one-dimensional syntactic interpretations
(`FirstOrder.Language.SyntacticInterpretation.HasRelComplexity`), relation-erased syntactic
interpretations (`FirstOrder.Language.SyntacticInterpretation.withBotRel`), $\Sigma_1$/$\Pi_1$
complexity bounds for existential and universal term-graph formulas via relation erasure, and sharp
prenex $\Sigma_{n+1}$/$\Pi_{n+1}$ complexity transfer without extra quantifier-alternation loss
(`FirstOrder.Language.SyntacticInterpretation.exists_isSigma_and_isPi_of_hasRelComplexity_succ`,
`FirstOrder.Language.SyntacticInterpretation.Interprets.isDeltaToDelta_isSigma_of_hasRelComplexity`,
`FirstOrder.Language.SyntacticInterpretation.Interprets.isDeltaToDelta_isSigma_of_isQF`).

## Main declarations

- `FirstOrder.Language.SyntacticInterpretation.withBotRel`,
  `FirstOrder.Language.SyntacticInterpretation.withBotRel_termFormulaEx`,
  `FirstOrder.Language.SyntacticInterpretation.withBotRel_termFormulaAll`: relation-erased syntactic
  interpretations preserving existential and universal term-graph formulas.
- `FirstOrder.Language.SyntacticInterpretation.HasRelComplexity`,
  `FirstOrder.Language.SyntacticInterpretation.IsQF.hasRelComplexity`,
  `FirstOrder.Language.SyntacticInterpretation.HasRelComplexity.hasComplexity`,
  `FirstOrder.Language.SyntacticInterpretation.HasRelComplexity.mono`,
  `FirstOrder.Language.SyntacticInterpretation.HasRelComplexity.isQF_withBotRel`,
`FirstOrder.Language.SyntacticInterpretation.HasRelComplexity.termFormulaEx_mem_sigmaFragment_one`,
`FirstOrder.Language.SyntacticInterpretation.HasRelComplexity.termFormulaAll_mem_piFragment_one`:
  relational complexity in an $L$-structure $M$ and $\Sigma_1$/$\Pi_1$ term-graph bounds.
- `FirstOrder.Language.SyntacticInterpretation.tupleFormulaEx_mem_of_hasRelComplexity_succ`,
  `FirstOrder.Language.SyntacticInterpretation.tupleFormulaAll_mem_of_hasRelComplexity_succ`,
  `FirstOrder.Language.SyntacticInterpretation.translateFormula_mem_of_hasRelComplexity_succ`,
  `FirstOrder.Language.SyntacticInterpretation.exists_isSigma_and_isPi_of_hasRelComplexity_succ`,
`FirstOrder.Language.SyntacticInterpretation.Interprets.isDeltaToDelta_isSigma_of_hasRelComplexity`,
  `FirstOrder.Language.SyntacticInterpretation.Interprets.isDeltaToDelta_isSigma_of_isQF`: sharp
  $\Sigma_{n+1}$/$\Pi_{n+1}$ prenex hierarchy transfer and induced $\Delta$-to-$\Delta'$ coordinate
  interpretations.
-/

@[expose] public section

section RelationalComplexityAndSharpTransfer

/- Explicit universes `u`, `v`, `u'`, `v'`, `w`, and `w'` allow the languages `L` and `L'` and
the structure carriers `M` and `N` to vary in independent universe levels. -/
universe u v u' v' w w'

namespace FirstOrder.Language.SyntacticInterpretation

open BoundedFormula

variable {L : Language.{u, v}} {L' : Language.{u', v'}}
variable {α β γ : Type*} {k m n : ℕ}

/-- The relation-erased syntactic interpretation associated to `I : L.SyntacticInterpretation L'`,
obtained by replacing every relation formula `I.relFormula R` with `⊥` while keeping the domain,
equality, and function-graph formulas unchanged. -/
def withBotRel (I : L.SyntacticInterpretation L') : L.SyntacticInterpretation L' where
  domFormula := I.domFormula
  eqFormula := I.eqFormula
  funFormula := I.funFormula
  relFormula _ := ⊥

/-- Definitional unfolding of `I.withBotRel`. -/
lemma withBotRel_def (I : L.SyntacticInterpretation L') :
    I.withBotRel =
      { domFormula := I.domFormula
        eqFormula := I.eqFormula
        funFormula := I.funFormula
        relFormula := fun _ ↦ ⊥ } := rfl

/-- The domain formula of `I.withBotRel` coincides with `I.domFormula`. -/
@[simp, grind =] lemma withBotRel_domFormula (I : L.SyntacticInterpretation L') :
    I.withBotRel.domFormula = I.domFormula := rfl

/-- The equality formula of `I.withBotRel` coincides with `I.eqFormula`. -/
@[simp, grind =] lemma withBotRel_eqFormula (I : L.SyntacticInterpretation L') :
    I.withBotRel.eqFormula = I.eqFormula := rfl

/-- Each function-graph formula of `I.withBotRel` coincides with `I.funFormula f`. -/
@[simp, grind =] lemma withBotRel_funFormula (I : L.SyntacticInterpretation L')
    {r : ℕ} (f : L'.Functions r) : I.withBotRel.funFormula f = I.funFormula f := rfl

/-- Each relation formula of `I.withBotRel` is `⊥`. -/
@[simp, grind =] lemma withBotRel_relFormula (I : L.SyntacticInterpretation L')
    {r : ℕ} (R : L'.Relations r) : I.withBotRel.relFormula R = ⊥ := rfl

/-- For every $L'$-term `t`, the existential term-graph formula of `I.withBotRel` coincides
syntactically with that of `I`. -/
@[simp, grind =]
theorem withBotRel_termFormulaEx (I : L.SyntacticInterpretation L') (t : L'.Term γ) :
    I.withBotRel.termFormulaEx t = I.termFormulaEx t := by
  induction t with
  | var _ => rw [termFormulaEx_var, termFormulaEx_var, withBotRel_eqFormula]
  | func f ts ih =>
    rw [termFormulaEx_func, termFormulaEx_func]
    simp only [ih, withBotRel_domFormula, withBotRel_funFormula]

/-- For every $L'$-term `t`, the universal term-graph formula of `I.withBotRel` coincides
syntactically with that of `I`. -/
@[simp, grind =]
theorem withBotRel_termFormulaAll (I : L.SyntacticInterpretation L') (t : L'.Term γ) :
    I.withBotRel.termFormulaAll t = I.termFormulaAll t := by
  cases t with
  | var _ => rw [termFormulaAll_var, termFormulaAll_var, withBotRel_eqFormula]
  | func f ts =>
    rw [termFormulaAll_func, termFormulaAll_func]
    simp only [withBotRel_termFormulaEx, withBotRel_domFormula, withBotRel_funFormula]

/-- The interpreted domain of `I.withBotRel` in `M` coincides with `I.domSet M`. -/
@[simp, grind =] lemma withBotRel_domSet (I : L.SyntacticInterpretation L')
    (M : Type w) [L.Structure M] : I.withBotRel.domSet M = I.domSet M := by ext; simp

/-- Relational complexity predicate `HasRelComplexity I M m` asserting that the domain formula,
the equality formula, and all function-graph formulas of `I` are quantifier-free (`IsQF`), while
every relation formula `I.relFormula R` belongs to both `sigmaFragment M (Fin r) 0 m` and
`piFragment M (Fin r) 0 m`. -/
def HasRelComplexity (I : L.SyntacticInterpretation L') (M : Type w) [L.Structure M]
    (m : ℕ) : Prop :=
  I.domFormula.IsQF ∧ I.eqFormula.IsQF ∧
    (∀ {r : ℕ} (f : L'.Functions r), (I.funFormula f).IsQF) ∧
    (∀ {r : ℕ} (R : L'.Relations r),
      I.relFormula R ∈ sigmaFragment M (Fin r) 0 m ∧
        I.relFormula R ∈ piFragment M (Fin r) 0 m)

/-- Every quantifier-free syntactic interpretation `I.IsQF` has relational complexity `m` in $M$
for every $m \in \mathbb{N}$. -/
theorem IsQF.hasRelComplexity {I : L.SyntacticInterpretation L'} (hI : I.IsQF)
    (M : Type w) [L.Structure M] (m : ℕ) : I.HasRelComplexity M m :=
  ⟨hI.dom_isQF, hI.eq_isQF, hI.fun_isQF,
   fun R ↦ ⟨((hI.rel_isQF R).isSigma m).mem_sigmaFragment,
     ((hI.rel_isQF R).isPi m).mem_piFragment⟩⟩

section HasRelComplexityBounds

variable {M : Type w} [L.Structure M]

/-- Unfolds `I.HasRelComplexity M m` into quantifier-freeness of domain, equality, and function
formulas together with `sigmaFragment`/`piFragment` membership of relation formulas. -/
@[grind =] lemma hasRelComplexity_iff (I : L.SyntacticInterpretation L') :
    I.HasRelComplexity M m ↔
      I.domFormula.IsQF ∧ I.eqFormula.IsQF ∧
      (∀ {r : ℕ} (f : L'.Functions r), (I.funFormula f).IsQF) ∧
      (∀ {r : ℕ} (R : L'.Relations r),
        I.relFormula R ∈ sigmaFragment M (Fin r) 0 m ∧
          I.relFormula R ∈ piFragment M (Fin r) 0 m) := Iff.rfl

/-- Under `I.HasRelComplexity M m`, the domain formula `I.domFormula` is quantifier-free. -/
lemma HasRelComplexity.dom_isQF {I : L.SyntacticInterpretation L'} (h : I.HasRelComplexity M m) :
    I.domFormula.IsQF := h.1

/-- Under `I.HasRelComplexity M m`, the equality formula `I.eqFormula` is quantifier-free. -/
lemma HasRelComplexity.eq_isQF {I : L.SyntacticInterpretation L'} (h : I.HasRelComplexity M m) :
    I.eqFormula.IsQF := h.2.1

/-- Under `I.HasRelComplexity M m`, every function-graph formula `I.funFormula f` is
quantifier-free. -/
lemma HasRelComplexity.fun_isQF {I : L.SyntacticInterpretation L'} (h : I.HasRelComplexity M m)
    {r : ℕ} (f : L'.Functions r) : (I.funFormula f).IsQF := h.2.2.1 f

/-- Under `I.HasRelComplexity M m`, every relation formula `I.relFormula R` lies in both
`sigmaFragment M (Fin r) 0 m` and `piFragment M (Fin r) 0 m`. -/
lemma HasRelComplexity.rel_mem {I : L.SyntacticInterpretation L'} (h : I.HasRelComplexity M m)
    {r : ℕ} (R : L'.Relations r) :
    I.relFormula R ∈ sigmaFragment M (Fin r) 0 m ∧
      I.relFormula R ∈ piFragment M (Fin r) 0 m := h.2.2.2 R

/-- Any syntactic interpretation of relational complexity `m` in $M$ also has uniform complexity
`m` in $M$ (`I.HasComplexity M m`). -/
theorem HasRelComplexity.hasComplexity {I : L.SyntacticInterpretation L'}
    (hI : I.HasRelComplexity M m) : I.HasComplexity M m :=
  ⟨⟨(hI.dom_isQF.isSigma m).mem_sigmaFragment, (hI.dom_isQF.isPi m).mem_piFragment⟩,
   ⟨(hI.eq_isQF.isSigma m).mem_sigmaFragment, (hI.eq_isQF.isPi m).mem_piFragment⟩,
   fun f ↦ ⟨((hI.fun_isQF f).isSigma m).mem_sigmaFragment,
     ((hI.fun_isQF f).isPi m).mem_piFragment⟩,
   hI.rel_mem⟩

/-- Monotonicity of `HasRelComplexity` in the complexity level `m ≤ n`. -/
theorem HasRelComplexity.mono {I : L.SyntacticInterpretation L'}
    (hI : I.HasRelComplexity M m) (hmn : m ≤ n) : I.HasRelComplexity M n :=
  ⟨hI.dom_isQF, hI.eq_isQF, hI.fun_isQF,
   fun R ↦ ⟨sigmaFragment_mono L M (Fin _) 0 hmn (hI.rel_mem R).1,
     piFragment_mono L M (Fin _) 0 hmn (hI.rel_mem R).2⟩⟩

/-- If `I.HasRelComplexity M m`, then its relation-erased interpretation `I.withBotRel` is
quantifier-free (`IsQF`). -/
theorem HasRelComplexity.isQF_withBotRel {I : L.SyntacticInterpretation L'}
    (hI : I.HasRelComplexity M m) : I.withBotRel.IsQF := by
  rw [isQF_iff]
  exact ⟨hI.dom_isQF, hI.eq_isQF, hI.fun_isQF,
    fun _ ↦ by rw [withBotRel_relFormula]; exact BoundedFormula.isQF_bot⟩

/-- Under `I.HasRelComplexity M m`, the existential term-graph formula `I.termFormulaEx t` belongs
to `sigmaFragment M (γ ⊕ Fin 1) 0 1` for every $L'$-term `t`. -/
theorem HasRelComplexity.termFormulaEx_mem_sigmaFragment_one {I : L.SyntacticInterpretation L'}
    (hI : I.HasRelComplexity M m) (t : L'.Term γ) :
    I.termFormulaEx t ∈ sigmaFragment M (γ ⊕ Fin 1) 0 1 := by
  rw [← I.withBotRel_termFormulaEx t]
  exact I.withBotRel.termFormulaEx_mem_sigmaFragment (hI.isQF_withBotRel.hasComplexity_zero M) t

/-- Under `I.HasRelComplexity M m`, the universal term-graph formula `I.termFormulaAll t` belongs
to `piFragment M (γ ⊕ Fin 1) 0 1` for every $L'$-term `t`. -/
theorem HasRelComplexity.termFormulaAll_mem_piFragment_one {I : L.SyntacticInterpretation L'}
    (hI : I.HasRelComplexity M m) (t : L'.Term γ) :
    I.termFormulaAll t ∈ piFragment M (γ ⊕ Fin 1) 0 1 := by
  rw [← I.withBotRel_termFormulaAll t]
  exact I.withBotRel.termFormulaAll_mem_piFragment (hI.isQF_withBotRel.hasComplexity_zero M) t

/-- For any quantifier-free syntactic interpretation `I.IsQF`, the existential term-graph formula
`I.termFormulaEx t` belongs to `sigmaFragment M (γ ⊕ Fin 1) 0 1`. -/
theorem IsQF.termFormulaEx_mem_sigmaFragment_one {I : L.SyntacticInterpretation L'}
    (hI : I.IsQF) (t : L'.Term γ) :
    I.termFormulaEx t ∈ sigmaFragment M (γ ⊕ Fin 1) 0 1 :=
  (hI.hasRelComplexity M 0).termFormulaEx_mem_sigmaFragment_one t

/-- For any quantifier-free syntactic interpretation `I.IsQF`, the universal term-graph formula
`I.termFormulaAll t` belongs to `piFragment M (γ ⊕ Fin 1) 0 1`. -/
theorem IsQF.termFormulaAll_mem_piFragment_one {I : L.SyntacticInterpretation L'}
    (hI : I.IsQF) (t : L'.Term γ) :
    I.termFormulaAll t ∈ piFragment M (γ ⊕ Fin 1) 0 1 :=
  (hI.hasRelComplexity M 0).termFormulaAll_mem_piFragment_one t

/-- Under `I.HasRelComplexity M (m + 1)`, if `θ ∈ sigmaFragment M (Fin r) 0 (m + 1)`, then
`I.tupleFormulaEx ts θ ∈ sigmaFragment M γ 0 (m + 1)` without increasing the quantifier-alternation
depth beyond `m + 1`. -/
theorem tupleFormulaEx_mem_of_hasRelComplexity_succ (I : L.SyntacticInterpretation L')
    (hI : I.HasRelComplexity M (m + 1)) {r : ℕ} (ts : Fin r → L'.Term γ)
    {θ : L.BoundedFormula (Fin r) 0} (hθ : θ ∈ sigmaFragment M (Fin r) 0 (m + 1)) :
    I.tupleFormulaEx ts θ ∈ sigmaFragment M γ 0 (m + 1) := by
  rw [tupleFormulaEx_def]
  have hFrag := isFragment_sigmaFragment L M γ r (m + 1)
  refine exs_mem_sigmaFragment_succ (hFrag.inf_mem (listInf_mem_of_isFragment hFrag ?_)
    (relabelVars_mem_sigmaFragment hθ))
  intro _ hφ; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hφ
  exact hFrag.inf_mem (hI.dom_isQF.relabelVars.isSigma (m + 1)).mem_sigmaFragment
    (sigmaFragment_mono L M γ r (Nat.succ_le_succ (Nat.zero_le m))
      (relabelVars_mem_sigmaFragment (hI.termFormulaEx_mem_sigmaFragment_one (ts i))))

/-- Under `I.HasRelComplexity M (m + 1)`, if `θ ∈ piFragment M (Fin r) 0 (m + 1)`, then
`I.tupleFormulaAll ts θ ∈ piFragment M γ 0 (m + 1)` without increasing the quantifier-alternation
depth beyond `m + 1`. -/
theorem tupleFormulaAll_mem_of_hasRelComplexity_succ (I : L.SyntacticInterpretation L')
    (hI : I.HasRelComplexity M (m + 1)) {r : ℕ} (ts : Fin r → L'.Term γ)
    {θ : L.BoundedFormula (Fin r) 0} (hθ : θ ∈ piFragment M (Fin r) 0 (m + 1)) :
    I.tupleFormulaAll ts θ ∈ piFragment M γ 0 (m + 1) := by
  rw [tupleFormulaAll_def]
  have hSigma := isFragment_sigmaFragment L M γ r (m + 1)
  refine alls_mem_piFragment_succ (imp_mem_piFragment
    (listInf_mem_of_isFragment hSigma ?_) (relabelVars_mem_piFragment hθ))
  intro _ hφ; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hφ
  exact hSigma.inf_mem (hI.dom_isQF.relabelVars.isSigma (m + 1)).mem_sigmaFragment
    (sigmaFragment_mono L M γ r (Nat.succ_le_succ (Nat.zero_le m))
      (relabelVars_mem_sigmaFragment (hI.termFormulaEx_mem_sigmaFragment_one (ts i))))

/-- Under `I.HasRelComplexity M (m + 1)`, every quantifier-free bounded $L'$-formula `φ`
translates into `sigmaFragment M α k (m + 1)` at polarity `false` and into
`piFragment M α k (m + 1)` at polarity `true`. -/
theorem translateFormula_mem_of_hasRelComplexity_succ
    (I : L.SyntacticInterpretation L') (hI : I.HasRelComplexity M (m + 1))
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
      exact ⟨relabelVars_mem_sigmaFragment (I.tupleFormulaEx_mem_of_hasRelComplexity_succ hI _
          (hI.eq_isQF.isSigma (m + 1)).mem_sigmaFragment),
        relabelVars_mem_piFragment (I.tupleFormulaAll_mem_of_hasRelComplexity_succ hI _
          (hI.eq_isQF.isPi (m + 1)).mem_piFragment)⟩
    · rw [Relations.boundedFormula, translateFormula_rel_false, translateFormula_rel_true]
      exact ⟨relabelVars_mem_sigmaFragment
          (I.tupleFormulaEx_mem_of_hasRelComplexity_succ hI ts (hI.rel_mem R).1),
        relabelVars_mem_piFragment
          (I.tupleFormulaAll_mem_of_hasRelComplexity_succ hI ts (hI.rel_mem R).2)⟩
  | imp _ _ ih₁ ih₂ =>
    rw [translateFormula_imp, translateFormula_imp, Bool.not_false, Bool.not_true]
    exact ⟨imp_mem_sigmaFragment ih₁.2 ih₂.1, imp_mem_piFragment ih₁.1 ih₂.2⟩

end HasRelComplexityBounds

section SharpHierarchyTransfer

variable {M : Type w} [L.Structure M] {N : Type w'} [L'.Structure N]

/-- Existential quantifier step for $\Sigma_{q+1}$ complexity transfer when `I.domFormula` is
quantifier-free. -/
lemma exists_isSigma_ex_of_dom_isQF (I : L.SyntacticInterpretation L') {π : M → N}
    (hdom_qf : I.domFormula.IsQF) (hI : I.Interprets M N π) {q k : ℕ}
    {θ : L'.BoundedFormula α (k + 1)} {ψ : L.BoundedFormula α (k + 1)} (hψ : IsSigma (q + 1) ψ)
    (hψ_iff : ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) →
      ∀ {xs : Fin (k + 1) → M}, (∀ i, xs i ∈ I.domSet M) →
        (ψ.Realize v xs ↔ θ.Realize (π ∘ v) (π ∘ xs))) :
    ∃ η : L.BoundedFormula α k, IsSigma (q + 1) η ∧
      ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
        (η.Realize v xs ↔ θ.ex.Realize (π ∘ v) (π ∘ xs)) := by
  have hdom : relabelVars (fun _ ↦ Sum.inr (Fin.last k)) I.domFormula ∈
      sigmaFragment M α (k + 1) (q + 1) :=
    (hdom_qf.relabelVars.isSigma (q + 1)).mem_sigmaFragment
  have hFrag := isFragment_sigmaFragment L M α (k + 1) (q + 1)
  have hmem := ex_mem_sigmaFragment_succ (hFrag.inf_mem hdom hψ.mem_sigmaFragment)
  rw [mem_sigmaFragment_iff] at hmem; obtain ⟨η, hη, heq⟩ := hmem
  refine ⟨η, hη, fun {v} hv {xs} hxs ↦ (heq v xs).symm.trans ?_⟩
  simp only [realize_ex, realize_inf, I.realize_domFormula_snoc_iff v xs]
  refine ⟨fun ⟨a, ha, hψa⟩ ↦
      ⟨π a, by rwa [← Fin.comp_snoc, ← hψ_iff hv (snoc_mem_domSet hxs ha)]⟩,
    fun ⟨y, hy⟩ ↦ by
      obtain ⟨a, ha, rfl⟩ := hI.surjOn_dom y
      exact ⟨a, ha, (hψ_iff hv (snoc_mem_domSet hxs ha)).mpr (by rwa [Fin.comp_snoc])⟩⟩

/-- Universal quantifier step for $\Pi_{q+1}$ complexity transfer when `I.domFormula` is
quantifier-free. -/
lemma exists_isPi_all_of_dom_isQF (I : L.SyntacticInterpretation L') {π : M → N}
    (hdom_qf : I.domFormula.IsQF) (hI : I.Interprets M N π) {q k : ℕ}
    {θ : L'.BoundedFormula α (k + 1)} {ψ : L.BoundedFormula α (k + 1)} (hψ : IsPi (q + 1) ψ)
    (hψ_iff : ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) →
      ∀ {xs : Fin (k + 1) → M}, (∀ i, xs i ∈ I.domSet M) →
        (ψ.Realize v xs ↔ θ.Realize (π ∘ v) (π ∘ xs))) :
    ∃ η : L.BoundedFormula α k, IsPi (q + 1) η ∧
      ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
        (η.Realize v xs ↔ θ.all.Realize (π ∘ v) (π ∘ xs)) := by
  have hdom : ∼(relabelVars (fun _ ↦ Sum.inr (Fin.last k)) I.domFormula) ∈
      piFragment M α (k + 1) (q + 1) :=
    (hdom_qf.relabelVars.not.isPi (q + 1)).mem_piFragment
  have hFrag := isFragment_piFragment L M α (k + 1) (q + 1)
  have hmem := all_mem_piFragment_succ (hFrag.sup_mem hdom hψ.mem_piFragment)
  rw [mem_piFragment_iff] at hmem; obtain ⟨η, hη, heq⟩ := hmem
  refine ⟨η, hη, fun {v} hv {xs} hxs ↦ (heq v xs).symm.trans ?_⟩
  simp only [realize_all, realize_sup, realize_not, I.realize_domFormula_snoc_iff v xs,
    ← imp_iff_not_or]
  refine ⟨fun hall y ↦ ?_, fun hall a ha ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hI.surjOn_dom y
    rw [← Fin.comp_snoc, ← hψ_iff hv (snoc_mem_domSet hxs ha)]; exact hall a ha
  · rw [hψ_iff hv (snoc_mem_domSet hxs ha), Fin.comp_snoc]; exact hall (π a)

/-- Sharp simultaneous $\Sigma_{n+1}$ / $\Pi_{n+1}$ complexity transfer under relational
complexity: if `I.HasRelComplexity M (m + 1)` and `I.Interprets M N π`, then for every
$n \in \mathbb{N}$ every `IsSigma (n + 1)` formula of $L'$ is equivalent on `I.domSet M` to an
`IsSigma (n + m + 1)` formula of $L$, and every `IsPi (n + 1)` formula of $L'$ is equivalent on
`I.domSet M` to an `IsPi (n + m + 1)` formula of $L$. -/
theorem exists_isSigma_and_isPi_of_hasRelComplexity_succ
    (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (hRel : I.HasRelComplexity M (m + 1)) (n : ℕ) :
    (∀ {k : ℕ} {φ : L'.BoundedFormula α k}, IsSigma (n + 1) φ →
      ∃ ψ : L.BoundedFormula α k, IsSigma (n + m + 1) ψ ∧
        ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
          (ψ.Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs))) ∧
    (∀ {k : ℕ} {φ : L'.BoundedFormula α k}, IsPi (n + 1) φ →
      ∃ ψ : L.BoundedFormula α k, IsPi (n + m + 1) ψ ∧
        ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
          (ψ.Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs))) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add]; refine ⟨fun {k φ} hφ ↦ ?_, fun {k φ} hφ ↦ ?_⟩
    · rw [isSigma_succ_def] at hφ
      induction hφ with
      | @base k φ hφ =>
        rw [isPi_zero_iff] at hφ
        have hmem := (I.translateFormula_mem_of_hasRelComplexity_succ hRel hφ).1
        rw [mem_sigmaFragment_iff] at hmem; obtain ⟨ψ, hψ, heq⟩ := hmem
        exact ⟨ψ, hψ, fun {v} hv {xs} hxs ↦
          (heq _ _).symm.trans (I.realize_translateFormula_iff hI _ false hv hxs)⟩
      | @ex k θ _ ihEx =>
        obtain ⟨ψ, hψ, hψ_iff⟩ := ihEx
        exact I.exists_isSigma_ex_of_dom_isQF hRel.dom_isQF hI hψ hψ_iff
    · rw [isPi_succ_def] at hφ
      induction hφ with
      | @base k φ hφ =>
        rw [isSigma_zero_iff] at hφ
        have hmem := (I.translateFormula_mem_of_hasRelComplexity_succ hRel hφ).2
        rw [mem_piFragment_iff] at hmem; obtain ⟨ψ, hψ, heq⟩ := hmem
        exact ⟨ψ, hψ, fun {v} hv {xs} hxs ↦
          (heq _ _).symm.trans (I.realize_translateFormula_iff hI _ true hv hxs)⟩
      | @all k θ _ ihAll =>
        obtain ⟨ψ, hψ, hψ_iff⟩ := ihAll
        exact I.exists_isPi_all_of_dom_isQF hRel.dom_isQF hI hψ hψ_iff
  | succ n ih =>
    have hadd : n + 1 + m = n + m + 1 := Nat.succ_add n m
    refine ⟨fun {k φ} hφ ↦ ?_, fun {k φ} hφ ↦ ?_⟩
    · rw [isSigma_succ_def] at hφ
      induction hφ with
      | @base k φ hφ =>
        obtain ⟨ψ, hψ, hψ_iff⟩ := ih.2 hφ; rw [hadd]; exact ⟨ψ, hψ.isSigma_succ, hψ_iff⟩
      | @ex k θ _ ihEx =>
        obtain ⟨ψ, hψ, hψ_iff⟩ := ihEx; rw [hadd] at hψ ⊢
        exact I.exists_isSigma_ex_of_dom_isQF hRel.dom_isQF hI hψ hψ_iff
    · rw [isPi_succ_def] at hφ
      induction hφ with
      | @base k φ hφ =>
        obtain ⟨ψ, hψ, hψ_iff⟩ := ih.1 hφ; rw [hadd]; exact ⟨ψ, hψ.isPi_succ, hψ_iff⟩
      | @all k θ _ ihAll =>
        obtain ⟨ψ, hψ, hψ_iff⟩ := ihAll; rw [hadd] at hψ ⊢
        exact I.exists_isPi_all_of_dom_isQF hRel.dom_isQF hI hψ hψ_iff

/-- When `I.HasRelComplexity M (m + 1)` and `I.Interprets M N π`, every `IsSigma (n + 1)` formula
of $L'$ is equivalent on `I.domSet M` to an `IsSigma (n + m + 1)` formula of $L$. -/
theorem exists_isSigma_of_hasRelComplexity_succ (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (hRel : I.HasRelComplexity M (m + 1)) {n k : ℕ}
    {φ : L'.BoundedFormula α k} (hφ : IsSigma (n + 1) φ) :
    ∃ ψ : L.BoundedFormula α k, IsSigma (n + m + 1) ψ ∧
      ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
        (ψ.Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs)) :=
  (I.exists_isSigma_and_isPi_of_hasRelComplexity_succ hI hRel n).1 hφ

/-- When `I.HasRelComplexity M (m + 1)` and `I.Interprets M N π`, every `IsPi (n + 1)` formula of
$L'$ is equivalent on `I.domSet M` to an `IsPi (n + m + 1)` formula of $L$. -/
theorem exists_isPi_of_hasRelComplexity_succ (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (hRel : I.HasRelComplexity M (m + 1)) {n k : ℕ}
    {φ : L'.BoundedFormula α k} (hφ : IsPi (n + 1) φ) :
    ∃ ψ : L.BoundedFormula α k, IsPi (n + m + 1) ψ ∧
      ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
        (ψ.Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs)) :=
  (I.exists_isSigma_and_isPi_of_hasRelComplexity_succ hI hRel n).2 hφ

/-- When `I.IsQF` and `I.Interprets M N π`, every `IsSigma (n + 1)` formula of $L'$ is equivalent
on `I.domSet M` to an `IsSigma (n + 1)` formula of $L$ with zero quantifier-alternation loss. -/
theorem exists_isSigma_of_isSigma (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (hQF : I.IsQF) {n k : ℕ}
    {φ : L'.BoundedFormula α k} (hφ : IsSigma (n + 1) φ) :
    ∃ ψ : L.BoundedFormula α k, IsSigma (n + 1) ψ ∧
      ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
        (ψ.Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs)) :=
  Nat.add_zero n ▸ I.exists_isSigma_of_hasRelComplexity_succ hI (hQF.hasRelComplexity M 1) hφ

/-- When `I.IsQF` and `I.Interprets M N π`, every `IsPi (n + 1)` formula of $L'$ is equivalent on
`I.domSet M` to an `IsPi (n + 1)` formula of $L$ with zero quantifier-alternation loss. -/
theorem exists_isPi_of_isPi (I : L.SyntacticInterpretation L') {π : M → N}
    (hI : I.Interprets M N π) (hQF : I.IsQF) {n k : ℕ}
    {φ : L'.BoundedFormula α k} (hφ : IsPi (n + 1) φ) :
    ∃ ψ : L.BoundedFormula α k, IsPi (n + 1) ψ ∧
      ∀ {v : α → M}, (∀ x, v x ∈ I.domSet M) → ∀ {xs : Fin k → M}, (∀ i, xs i ∈ I.domSet M) →
        (ψ.Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs)) :=
  Nat.add_zero n ▸ I.exists_isPi_of_hasRelComplexity_succ hI (hQF.hasRelComplexity M 1) hφ

/-- Whenever `hI : I.Interprets M N π` and `I.HasRelComplexity M (m + 1)`, the associated
coordinate interpretation `I.toCoordinateInterpretation M π` is a sharp
`CoordinateInterpretation.IsDeltaToDeltaInterpretation` from `IsSigma (n + m + 1)` formulas in $L$
to `IsSigma (n + 1)` formulas in $L'$ for every $n \in \mathbb{N}$. -/
theorem Interprets.isDeltaToDelta_isSigma_of_hasRelComplexity
    {I : L.SyntacticInterpretation L'} {π : M → N}
    (hI : I.Interprets M N π) (hRel : I.HasRelComplexity M (m + 1)) (n : ℕ) :
    (I.toCoordinateInterpretation M π).IsDeltaToDeltaInterpretation
      {φ : L.Formula ((α × Fin 1) ⊕ (β × Fin 1)) | IsSigma (n + m + 1) φ}
      {φ : L'.Formula (α ⊕ β) | IsSigma (n + 1) φ} := by
  refine CoordinateInterpretation.IsDeltaToDeltaInterpretation.of_coordLift
    (I.toCoordinateInterpretation M π) hI.isSurjectiveOnDomain (fun φ hφ ↦ ?_)
  obtain ⟨ψ, hψ, hψ_iff⟩ := I.exists_isSigma_of_hasRelComplexity_succ hI hRel hφ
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
  rw [hcomp1, hψ_iff hv hxs, hcomp2, Subsingleton.elim (π ∘ (default : Fin 0 → M)) default]; rfl

/-- Whenever `hI : I.Interprets M N π` and `hQF : I.IsQF`, the associated coordinate interpretation
`I.toCoordinateInterpretation M π` is a zero-loss
`CoordinateInterpretation.IsDeltaToDeltaInterpretation` from `IsSigma (n + 1)` formulas in $L$ to
`IsSigma (n + 1)` formulas in $L'$ for every $n \in \mathbb{N}$. -/
theorem Interprets.isDeltaToDelta_isSigma_of_isQF
    {I : L.SyntacticInterpretation L'} {π : M → N}
    (hI : I.Interprets M N π) (hQF : I.IsQF) (n : ℕ) :
    (I.toCoordinateInterpretation M π).IsDeltaToDeltaInterpretation
      {φ : L.Formula ((α × Fin 1) ⊕ (β × Fin 1)) | IsSigma (n + 1) φ}
      {φ : L'.Formula (α ⊕ β) | IsSigma (n + 1) φ} :=
  Nat.add_zero n ▸ hI.isDeltaToDelta_isSigma_of_hasRelComplexity (hQF.hasRelComplexity M 1) n

end SharpHierarchyTransfer

end FirstOrder.Language.SyntacticInterpretation

end RelationalComplexityAndSharpTransfer

section RelationalComplexityWitnesses

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

namespace FirstOrder.Language.SyntacticInterpretation

/-- Positive non-vacuity witness for `HasRelComplexity` via a non-injective ring quotient
interpretation between nontrivial rings. -/
theorem exists_nontrivial_hasRelComplexity (m : ℕ) :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.ring.Structure M) (_ : Language.ring.Structure N)
      (I : Language.ring.SyntacticInterpretation Language.ring)
      (π : M → N) (_ : ¬ Function.Injective π) (_ : I.Interprets M N π),
      I.HasRelComplexity M m := by
  obtain ⟨M, N, hM, hN, instM, instN, I, π, hπ, hI, hQF⟩ := exists_nontrivial_isQF
  exact ⟨M, N, hM, hN, instM, instN, I, π, hπ, hI, hQF.hasRelComplexity M m⟩

/-- Negative non-tautology witness for `HasRelComplexity` on the nontrivial ring carrier `ℤ`. -/
theorem exists_nontrivial_not_hasRelComplexity (m : ℕ) :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.ring.Structure M)
      (I : Language.ring.SyntacticInterpretation Language.ring),
      ¬ I.HasRelComplexity M m := by
  let _ : _root_.FirstOrder.Ring.CompatibleRing ℤ :=
    _root_.FirstOrder.Ring.compatibleRingOfRing ℤ
  exact ⟨ℤ, inferInstance, inferInstance,
    ⟨BoundedFormula.all ⊤, ⊤, fun _ ↦ ⊤, fun R ↦ R.elim⟩,
    fun h ↦ BoundedFormula.not_all_isQF ⊤ h.dom_isQF⟩

end FirstOrder.Language.SyntacticInterpretation

end RelationalComplexityWitnesses
