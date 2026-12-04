module

public import PaperLib.ModelTheory.Infinitary.ConsistencyProperty
public import TauCeti.ModelTheory.ModelExistence.ModelExistence

/-!
# Derived Rules, Greatest-Element Semantic Duality, and Term-Model Reconstruction

This module establishes the derived connective and quantifier decomposition rules for consistency
properties (`FirstOrder.Language.ConsistencyProperty`) and Henkin-complete theories
(`FirstOrder.Language.ConsistencyProperty.HenkinComplete`), characterizes membership in the
greatest consistency property `⊤` over countable languages, and constructs over arbitrary languages
the canonical `L[[ℕ]]`-isomorphism between any Henkin-named structure and the quotient term model
of its full `L_{ω₁ω}` theory:

- **Derived connective and quantifier rules**: decomposition laws for `⊤`, `⊓`, `⊔`,
  `BoundedFormulaInf.iff`, `BoundedFormulaInf.ex`, and `not_not` in arbitrary consistency
  properties, subset-closed consistency properties, and `HenkinComplete` theories.
- **Semantic duality of `⊤`**: over a language `L` with countably many function and relation
  symbols, a countable theory `s : L[[ℕ]].Theoryω` belongs to `⊤` if and only if it belongs to
  some consistency property, if and only if it has a countable nonempty Henkin-named `L[[ℕ]]`-model
  in `Type w`, if and only if it has a Henkin-named `L[[ℕ]]`-model in `Type w` (`mem_top_tfae`).
- **Canonical `TermModel` reconstruction over arbitrary languages**: for any `L[[ℕ]]`-structure `M`
  (with no countability hypotheses on `L`) whose elements are all named by Henkin constants,
  `henkinTheory M` is `HenkinComplete` (`henkinComplete_henkinTheory`) and admits a unique
  `L[[ℕ]]`-isomorphism `(henkinComplete_henkinTheory hM).TermModel ≃[L[[ℕ]]] M`
  (`termModelEquivOfSurjective`, `eq_termModelEquivOfSurjective`).
- **Separation witnesses on `ℤ`**: concrete `[Nontrivial]` countable theories `{¬(c_0 = c_1)} ∈ ⊤`
  (`model_intHenkinEnum_not_equal_con_zero_one`, `not_equal_con_zero_one_mem_top`) and
  `{¬(c = c)} ∉ ⊤` (`not_equal_con_self_notMem_top`), together with subset-closed and
  non-subset-closed consistency properties (`exists_nontrivial_countable_mem_top_and_notMem_top`).

## Main definitions

- `PaperLib.FirstOrder.Language.ConsistencyProperty.henkinTheory`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.termModelEquivOfSurjective`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.intHenkinEnum`

## Main results

- `PaperLib.FirstOrder.Language.ConsistencyProperty.IsSubsetClosed.iff_cases`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.IsSubsetClosed.not_iff`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.IsSubsetClosed.ex`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.HenkinComplete.not_not`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.HenkinComplete.iff_cases`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.HenkinComplete.ex`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.mem_top_of_model`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.mem_top_iff_exists_countable_henkin_model`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.mem_top_iff_exists_henkin_model`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.mem_top_tfae`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.henkinComplete_henkinTheory`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.eq_termModelEquivOfSurjective`
- `PaperLib.FirstOrder.Language.ConsistencyProperty.intHenkinEnum_surjective`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.model_intHenkinEnum_not_equal_con_zero_one`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.not_equal_con_zero_one_mem_top`,
  `PaperLib.FirstOrder.Language.ConsistencyProperty.not_equal_con_self_notMem_top`, and
  `exists_nontrivial_countable_mem_top_and_notMem_top` in
  `PaperLib.FirstOrder.Language.ConsistencyProperty`

## References

- H. J. Keisler, *Model Theory for Infinitary Logic*, North-Holland, 1971,
  `doi:10.1016/s0049-237x(08)x7034-x`.
- M. Makkai, *On the model theory of denumerably long formulas with finite strings of quantifiers*,
  J. Symbolic Logic 34 (1969), 437–459, `doi:10.2307/2270908`.
- L. Henkin, *The completeness of the first-order functional calculus*, J. Symbolic Logic 14
  (1949), 159–166, `doi:10.2307/2267044`.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993, `doi:10.1017/cbo9780511551574`.

## Tags

infinitary logic, consistency property, Henkin completeness, term model
-/

public section

universe u v w

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language
open BoundedFormulaInf
open _root_.FirstOrder.Language.ConsistencyProperty (ofModel HenkinComplete)

namespace ConsistencyProperty

open scoped ConsistencyProperty

/-! ### Derived Connective and Quantifier Rules -/

section DerivedRules

variable {L : Language.{u, v}}

/-- No member of a consistency property contains `⊤.not`. -/
theorem top_not_notMem (C : ConsistencyProperty L) {s : L[[ℕ]].Theoryω} (hs : s ∈ C) :
    (⊤ : L[[ℕ]].Sentenceω).not ∉ s := by
  intro h; rw [top_def, ← bot_def] at h
  exact C.no_falsum _ (C.not_not (mem_sets.2 hs) h) (Set.mem_insert _ _)

/-- Left conjunct extraction for `φ ⊓ ψ` in a consistency property. -/
theorem inf_left (C : ConsistencyProperty L) {s : L[[ℕ]].Theoryω} (hs : s ∈ C)
    {φ ψ : L[[ℕ]].Sentenceω} (h : φ ⊓ ψ ∈ s) : insert φ s ∈ C :=
  mem_sets.1 (C.not_imp s (mem_sets.2 hs) φ ψ.not (by rwa [← inf_def])).1

/-- Right conjunct extraction for `φ ⊓ ψ` in an arbitrary consistency property. -/
theorem inf_right_not_not (C : ConsistencyProperty L) {s : L[[ℕ]].Theoryω} (hs : s ∈ C)
    {φ ψ : L[[ℕ]].Sentenceω} (h : φ ⊓ ψ ∈ s) : insert ψ (insert ψ.not.not s) ∈ C :=
  mem_sets.1 (C.not_not ((C.not_imp s (mem_sets.2 hs) φ ψ.not (by rwa [← inf_def])).2)
    (Set.mem_insert _ _))

/-- Right conjunct extraction for `φ ⊓ ψ` in a subset-closed consistency property. -/
theorem IsSubsetClosed.inf_right {C : ConsistencyProperty L} (hC : IsSubsetClosed C)
    {s : L[[ℕ]].Theoryω} (hs : s ∈ C) {φ ψ : L[[ℕ]].Sentenceω} (h : φ ⊓ ψ ∈ s) :
    insert ψ s ∈ C :=
  hC.mono (Set.insert_subset_insert (Set.subset_insert _ _)) (inf_right_not_not C hs h)

/-- Negated binary conjunction decomposition in an arbitrary consistency property. -/
theorem not_inf_imp (C : ConsistencyProperty L) {s : L[[ℕ]].Theoryω} (hs : s ∈ C)
    {φ ψ : L[[ℕ]].Sentenceω} (h : (φ ⊓ ψ).not ∈ s) :
    insert φ.not (insert (φ.imp ψ.not) s) ∈ C ∨
      insert ψ.not (insert (φ.imp ψ.not) s) ∈ C :=
  (C.imp _ (C.not_not (mem_sets.2 hs) (by rwa [← inf_def])) φ ψ.not (Set.mem_insert _ _)).imp
    mem_sets.1 mem_sets.1

/-- Negated binary conjunction decomposition in a subset-closed consistency property. -/
theorem IsSubsetClosed.not_inf {C : ConsistencyProperty L} (hC : IsSubsetClosed C)
    {s : L[[ℕ]].Theoryω} (hs : s ∈ C) {φ ψ : L[[ℕ]].Sentenceω} (h : (φ ⊓ ψ).not ∈ s) :
    insert φ.not s ∈ C ∨ insert ψ.not s ∈ C :=
  (not_inf_imp C hs h).imp
    (hC.mono (Set.insert_subset_insert (Set.subset_insert _ _)))
    (hC.mono (Set.insert_subset_insert (Set.subset_insert _ _)))

/-- Binary disjunction decomposition in an arbitrary consistency property. -/
theorem sup_not_not (C : ConsistencyProperty L) {s : L[[ℕ]].Theoryω} (hs : s ∈ C)
    {φ ψ : L[[ℕ]].Sentenceω} (h : φ ⊔ ψ ∈ s) :
    insert φ (insert φ.not.not s) ∈ C ∨ insert ψ s ∈ C :=
  (C.imp s (mem_sets.2 hs) φ.not ψ (by rwa [← sup_def])).imp
    (fun h' ↦ mem_sets.1 (C.not_not h' (Set.mem_insert _ _))) mem_sets.1

/-- Binary disjunction decomposition in a subset-closed consistency property. -/
theorem IsSubsetClosed.sup_mem {C : ConsistencyProperty L} (hC : IsSubsetClosed C)
    {s : L[[ℕ]].Theoryω} (hs : s ∈ C) {φ ψ : L[[ℕ]].Sentenceω} (h : φ ⊔ ψ ∈ s) :
    insert φ s ∈ C ∨ insert ψ s ∈ C :=
  (sup_not_not C hs h).imp (hC.mono (Set.insert_subset_insert (Set.subset_insert _ _))) id

/-- Negated binary disjunction decomposition in an arbitrary consistency property. -/
theorem not_sup (C : ConsistencyProperty L) {s : L[[ℕ]].Theoryω} (hs : s ∈ C)
    {φ ψ : L[[ℕ]].Sentenceω} (h : (φ ⊔ ψ).not ∈ s) :
    insert φ.not s ∈ C ∧ insert ψ.not s ∈ C :=
  (C.not_imp s (mem_sets.2 hs) φ.not ψ (by rwa [← sup_def])).imp mem_sets.1 mem_sets.1

/-- Forward implication extraction for `φ.iff ψ` in a consistency property. -/
theorem iff_imp_left (C : ConsistencyProperty L) {s : L[[ℕ]].Theoryω} (hs : s ∈ C)
    {φ ψ : L[[ℕ]].Sentenceω} (h : φ.iff ψ ∈ s) : insert (φ.imp ψ) s ∈ C :=
  inf_left C hs (by rwa [← BoundedFormulaInf.iff_def])

/-- Biconditional case splitting in a subset-closed consistency property. -/
theorem IsSubsetClosed.iff_cases {C : ConsistencyProperty L} (hC : IsSubsetClosed C)
    {s : L[[ℕ]].Theoryω} (hs : s ∈ C) {φ ψ : L[[ℕ]].Sentenceω} (h : φ.iff ψ ∈ s) :
    insert φ (insert ψ s) ∈ C ∨ insert φ.not (insert ψ.not s) ∈ C := by
  have h₁ : insert (φ.imp ψ) s ∈ C := iff_imp_left C hs h
  have h₂ : insert (ψ.imp φ) (insert (φ.imp ψ) s) ∈ C :=
    hC.inf_right h₁ (Set.mem_insert_of_mem _ (by rwa [← BoundedFormulaInf.iff_def]))
  rcases C.imp _ (mem_sets.2 h₂) φ ψ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) with hu | hu
  · rcases C.imp _ hu ψ φ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) with hv | hv
    · exact Or.inr
        (hC.mono (by intro χ hχ; simp only [Set.mem_insert_iff] at hχ ⊢; tauto) (mem_sets.1 hv))
    · exact False.elim (C.no_contradiction _ hv φ (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · rcases C.imp _ hu ψ φ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) with hv | hv
    · exact False.elim (C.no_contradiction _ hv ψ
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
    · exact Or.inl
        (hC.mono (by intro χ hχ; simp only [Set.mem_insert_iff] at hχ ⊢; tauto) (mem_sets.1 hv))

/-- Negated biconditional case splitting in a subset-closed consistency property. -/
theorem IsSubsetClosed.not_iff {C : ConsistencyProperty L} (hC : IsSubsetClosed C)
    {s : L[[ℕ]].Theoryω} (hs : s ∈ C) {φ ψ : L[[ℕ]].Sentenceω} (h : (φ.iff ψ).not ∈ s) :
    insert φ (insert ψ.not s) ∈ C ∨ insert φ.not (insert ψ s) ∈ C := by
  rcases hC.not_inf hs (by rwa [← BoundedFormulaInf.iff_def]) with h₁ | h₂
  · have hu := (C.not_imp _ (mem_sets.2 h₁) φ ψ (Set.mem_insert _ _)).1
    have hv := (C.not_imp _ hu φ ψ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).2
    exact Or.inl
      (hC.mono (by intro χ hχ; simp only [Set.mem_insert_iff] at hχ ⊢; tauto) (mem_sets.1 hv))
  · have hu := (C.not_imp _ (mem_sets.2 h₂) ψ φ (Set.mem_insert _ _)).1
    have hv := (C.not_imp _ hu ψ φ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).2
    exact Or.inr
      (hC.mono (by intro χ hχ; simp only [Set.mem_insert_iff] at hχ ⊢; tauto) (mem_sets.1 hv))

/-- Existential witness extraction for `φ.ex` in an arbitrary consistency property. -/
theorem ex_not_not (C : ConsistencyProperty L) {s : L[[ℕ]].Theoryω} (hs : s ∈ C)
    {φ : L[[ℕ]].BoundedFormulaω Empty 1} (h : φ.ex ∈ s) :
    ∃ c : ℕ, insert (φ.inst (L.con c).term) (insert (φ.inst (L.con c).term).not.not s) ∈ C := by
  obtain ⟨c, hc⟩ := C.not_all s (mem_sets.2 hs) φ.not h
  have hc' : insert (φ.inst (L.con c).term).not.not s ∈ C.sets := by
    simpa only [inst_def, substBounds_not] using hc
  exact ⟨c, mem_sets.1 (C.not_not hc' (Set.mem_insert _ _))⟩

/-- Existential witness extraction for `φ.ex` in a subset-closed consistency property. -/
theorem IsSubsetClosed.ex {C : ConsistencyProperty L} (hC : IsSubsetClosed C)
    {s : L[[ℕ]].Theoryω} (hs : s ∈ C) {φ : L[[ℕ]].BoundedFormulaω Empty 1} (h : φ.ex ∈ s) :
    ∃ c : ℕ, insert (φ.inst (L.con c).term) s ∈ C :=
  let ⟨c, hc⟩ := ex_not_not C hs h
  ⟨c, hC.mono (Set.insert_subset_insert (Set.subset_insert _ _)) hc⟩

/-- Negated existential instantiation at every Henkin constant in a consistency property. -/
theorem not_ex_all (C : ConsistencyProperty L) {s : L[[ℕ]].Theoryω} (hs : s ∈ C)
    {φ : L[[ℕ]].BoundedFormulaω Empty 1} (h : φ.ex.not ∈ s) (c : ℕ) :
    insert (φ.inst (L.con c).term).not (insert φ.not.all s) ∈ C := by
  simpa only [inst_def, substBounds_not, mem_sets] using
    C.all _ (C.not_not (mem_sets.2 hs) h) φ.not (Set.mem_insert _ _) c

/-- Negated existential instantiation at every Henkin constant in a subset-closed consistency
property. -/
theorem IsSubsetClosed.not_ex {C : ConsistencyProperty L} (hC : IsSubsetClosed C)
    {s : L[[ℕ]].Theoryω} (hs : s ∈ C) {φ : L[[ℕ]].BoundedFormulaω Empty 1}
    (h : φ.ex.not ∈ s) (c : ℕ) :
    insert (φ.inst (L.con c).term).not s ∈ C :=
  hC.mono (Set.insert_subset_insert (Set.subset_insert _ _)) (not_ex_all C hs h c)

namespace HenkinComplete

variable {S : L[[ℕ]].Theoryω} (hS : HenkinComplete S)
include hS

/-- Double negation elimination in a Henkin-complete theory. -/
theorem not_not {φ : L[[ℕ]].Sentenceω} (h : φ.not.not ∈ S) : φ ∈ S :=
  (hS.not_imp φ ⊥ (by rwa [bot_def])).1

/-- A Henkin-complete theory omitting `⊥` does not contain `⊤.not`. -/
theorem top_not_notMem (hbot : (⊥ : L[[ℕ]].Sentenceω) ∉ S) : (⊤ : L[[ℕ]].Sentenceω).not ∉ S := by
  intro h; rw [top_def, ← bot_def] at h; exact hbot (not_not hS h)

/-- Binary conjunction decomposition in a Henkin-complete theory. -/
theorem inf {φ ψ : L[[ℕ]].Sentenceω} (h : φ ⊓ ψ ∈ S) : φ ∈ S ∧ ψ ∈ S :=
  let ⟨h₁, h₂⟩ := hS.not_imp φ ψ.not (by rwa [← inf_def]); ⟨h₁, not_not hS h₂⟩

/-- Negated binary conjunction decomposition in a Henkin-complete theory. -/
theorem not_inf {φ ψ : L[[ℕ]].Sentenceω} (h : (φ ⊓ ψ).not ∈ S) : φ.not ∈ S ∨ ψ.not ∈ S :=
  hS.imp φ ψ.not (not_not hS (by rwa [← inf_def]))

/-- Binary disjunction decomposition in a Henkin-complete theory. -/
theorem sup {φ ψ : L[[ℕ]].Sentenceω} (h : φ ⊔ ψ ∈ S) : φ ∈ S ∨ ψ ∈ S :=
  (hS.imp φ.not ψ (by rwa [← sup_def])).imp (not_not hS) id

/-- Negated binary disjunction decomposition in a Henkin-complete theory. -/
theorem not_sup {φ ψ : L[[ℕ]].Sentenceω} (h : (φ ⊔ ψ).not ∈ S) : φ.not ∈ S ∧ ψ.not ∈ S :=
  hS.not_imp φ.not ψ (by rwa [← sup_def])

/-- Extraction of both implications from a biconditional in a Henkin-complete theory. -/
theorem iff_imp {φ ψ : L[[ℕ]].Sentenceω} (h : φ.iff ψ ∈ S) : φ.imp ψ ∈ S ∧ ψ.imp φ ∈ S :=
  inf hS (by rwa [← BoundedFormulaInf.iff_def])

/-- Biconditional truth-value matching in a contradiction-free Henkin-complete theory. -/
theorem iff_cases (hcon : ∀ θ ∈ S, θ.not ∉ S) {φ ψ : L[[ℕ]].Sentenceω} (h : φ.iff ψ ∈ S) :
    (φ ∈ S ∧ ψ ∈ S) ∨ (φ.not ∈ S ∧ ψ.not ∈ S) := by
  obtain ⟨h₁, h₂⟩ := iff_imp hS h
  rcases hS.imp φ ψ h₁ with hnφ | hψ
  · exact (hS.imp ψ φ h₂).elim (fun hnψ ↦ Or.inr ⟨hnφ, hnψ⟩) fun hφ ↦ (hcon φ hφ hnφ).elim
  · exact (hS.imp ψ φ h₂).elim (fun hnψ ↦ (hcon ψ hψ hnψ).elim) fun hφ ↦ Or.inl ⟨hφ, hψ⟩

/-- Negated biconditional decomposition in a Henkin-complete theory. -/
theorem not_iff {φ ψ : L[[ℕ]].Sentenceω} (h : (φ.iff ψ).not ∈ S) :
    (φ ∈ S ∧ ψ.not ∈ S) ∨ (φ.not ∈ S ∧ ψ ∈ S) :=
  (not_inf hS (by rwa [← BoundedFormulaInf.iff_def])).imp (hS.not_imp φ ψ) fun h₂ ↦
    let ⟨hψ, hnφ⟩ := hS.not_imp ψ φ h₂; ⟨hnφ, hψ⟩

/-- Existential witness extraction in a Henkin-complete theory. -/
theorem ex {φ : L[[ℕ]].BoundedFormulaω Empty 1} (h : φ.ex ∈ S) :
    ∃ c : ℕ, φ.inst (L.con c).term ∈ S := by
  obtain ⟨c, hc⟩ := hS.not_all φ.not h
  exact ⟨c, not_not hS (by simpa only [inst_def, substBounds_not] using hc)⟩

/-- Negated existential instantiation at every Henkin constant in a Henkin-complete theory. -/
theorem not_ex {φ : L[[ℕ]].BoundedFormulaω Empty 1} (h : φ.ex.not ∈ S) (c : ℕ) :
    (φ.inst (L.con c).term).not ∈ S := by
  simpa only [inst_def, substBounds_not] using hS.all φ.not (not_not hS h) c

end HenkinComplete

end DerivedRules

/-! ### Semantic Duality of the Greatest Consistency Property `⊤` -/

section TopDuality

variable {L : Language.{u, v}}

/-- Every theory satisfied by an `L[[ℕ]]`-structure whose elements are all named by Henkin
constants belongs to `⊤` (over any language `L`, without countability assumptions). -/
theorem mem_top_of_model {M : Type w} [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M))
    {s : L[[ℕ]].Theoryω} (hs : s.Model M) : s ∈ (⊤ : ConsistencyProperty L) :=
  mem_top_iff.2 ⟨ofModel M hM, mem_ofModel.2 hs⟩

section CountableLanguage

variable [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]

/-- Over a countable language, a countable theory `s : L[[ℕ]].Theoryω` belongs to `⊤` if and only
if it admits a countable nonempty `L[[ℕ]]`-model in `Type w` named surjectively by Henkin
constants. -/
theorem mem_top_iff_exists_countable_henkin_model {s : L[[ℕ]].Theoryω} (hs : s.Countable) :
    s ∈ (⊤ : ConsistencyProperty L) ↔
      ∃ (M : Type w) (_ : L[[ℕ]].Structure M),
        Countable M ∧ Nonempty M ∧ s.Model M ∧ Function.Surjective (fun c : ℕ ↦ (L.con c : M)) :=
  ⟨fun htop ↦ let ⟨C, hsC⟩ := mem_top_iff.1 htop; C.model_existence.{u, v, w} (mem_sets.2 hsC) hs,
    fun ⟨_, _, _, _, hM, hsurj⟩ ↦ mem_top_of_model hsurj hM⟩

/-- Over a countable language, a countable theory `s : L[[ℕ]].Theoryω` belongs to `⊤` if and only
if it admits an `L[[ℕ]]`-model in `Type w` named surjectively by Henkin constants (which is
automatically countable and nonempty). -/
theorem mem_top_iff_exists_henkin_model {s : L[[ℕ]].Theoryω} (hs : s.Countable) :
    s ∈ (⊤ : ConsistencyProperty L) ↔
      ∃ (M : Type w) (_ : L[[ℕ]].Structure M),
        s.Model M ∧ Function.Surjective (fun c : ℕ ↦ (L.con c : M)) :=
  ⟨fun htop ↦
    let ⟨M, inst, _, _, hM, hsurj⟩ :=
      (mem_top_iff_exists_countable_henkin_model.{u, v, w} hs).1 htop
    ⟨M, inst, hM, hsurj⟩,
    fun ⟨_, _, hM, hsurj⟩ ↦ mem_top_of_model hsurj hM⟩

/-- **Semantic duality of the greatest consistency property `⊤`.** Over a language `L` with
countably many function and relation symbols, for any countable `s : L[[ℕ]].Theoryω` and any target
universe `Type w`, membership in `⊤`, membership in some consistency property, existence of a
countable nonempty Henkin-named `L[[ℕ]]`-model in `Type w`, and existence of a Henkin-named
`L[[ℕ]]`-model in `Type w` are equivalent. -/
theorem mem_top_tfae {s : L[[ℕ]].Theoryω} (hs : s.Countable) :
    [s ∈ (⊤ : ConsistencyProperty L),
      ∃ C : ConsistencyProperty L, s ∈ C,
      ∃ (M : Type w) (_ : L[[ℕ]].Structure M),
        Countable M ∧ Nonempty M ∧ s.Model M ∧ Function.Surjective (fun c : ℕ ↦ (L.con c : M)),
      ∃ (M : Type w) (_ : L[[ℕ]].Structure M),
        s.Model M ∧ Function.Surjective (fun c : ℕ ↦ (L.con c : M))].TFAE := by
  tfae_have 1 → 2 := mem_top_iff.1
  tfae_have 2 → 3 := fun ⟨C, hsC⟩ ↦ C.model_existence.{u, v, w} (mem_sets.2 hsC) hs
  tfae_have 3 → 4 := fun ⟨M, inst, _, _, hM, hsurj⟩ ↦ ⟨M, inst, hM, hsurj⟩
  tfae_have 4 → 1 := fun ⟨_, _, hM, hsurj⟩ ↦ mem_top_of_model hsurj hM
  tfae_finish

end CountableLanguage

end TopDuality

/-! ### Semantic `HenkinComplete` Theory and Canonical `TermModel` Reconstruction -/

section TermModelReconstruction

variable {L : Language.{u, v}}

/-- The full `L_{ω₁ω}` theory `{φ | SentenceInf.Realize φ M}` of an `L[[ℕ]]`-structure `M`. -/
@[expose] def henkinTheory (M : Type w) [L[[ℕ]].Structure M] : L[[ℕ]].Theoryω :=
  {φ | SentenceInf.Realize φ M}

/-- Set-level equation for `henkinTheory`. -/
theorem henkinTheory_def (M : Type w) [L[[ℕ]].Structure M] :
    henkinTheory (L := L) M = {φ | SentenceInf.Realize φ M} := rfl

/-- A sentence belongs to `henkinTheory M` iff it is realized in `M`. -/
@[simp, grind =]
theorem mem_henkinTheory_iff {M : Type w} [L[[ℕ]].Structure M] {φ : L[[ℕ]].Sentenceω} :
    φ ∈ henkinTheory (L := L) M ↔ SentenceInf.Realize φ M := Iff.rfl

/-- Every `L[[ℕ]]`-structure `M` models `henkinTheory M`. -/
theorem model_henkinTheory (M : Type w) [L[[ℕ]].Structure M] :
    (henkinTheory (L := L) M).Model M := Theoryω.model_iff.2 fun _ h ↦ h

/-- The false sentence `⊥` never belongs to `henkinTheory M`. -/
theorem bot_notMem_henkinTheory (M : Type w) [L[[ℕ]].Structure M] :
    (⊥ : L[[ℕ]].Sentenceω) ∉ henkinTheory (L := L) M :=
  (model_henkinTheory (L := L) M).bot_notMem

/-- `henkinTheory M` never contains both a sentence and its negation. -/
theorem not_notMem_henkinTheory {M : Type w} [L[[ℕ]].Structure M] {φ : L[[ℕ]].Sentenceω}
    (hφ : φ ∈ henkinTheory (L := L) M) : φ.not ∉ henkinTheory (L := L) M :=
  (model_henkinTheory (L := L) M).not_notMem hφ

/-- Over an *arbitrary* language `L` (with no countability hypotheses), if every element of an
`L[[ℕ]]`-structure `M` is named by a Henkin constant, then `henkinTheory M` is `HenkinComplete`. -/
theorem henkinComplete_henkinTheory {M : Type w} [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M)) :
    HenkinComplete (henkinTheory (L := L) M) where
  imp φ ψ h := by
    simpa only [mem_henkinTheory_iff, SentenceInf.realize_not] using
      (model_henkinTheory (L := L) M).realize_of_imp_mem h
  not_imp φ ψ h := (model_henkinTheory (L := L) M).realize_of_not_imp_mem h
  iInf φs h k := SentenceInf.realize_iInf.1 h k
  not_iInf φs h := (model_henkinTheory (L := L) M).realize_of_not_iInf_mem h
  iSup φs h := SentenceInf.realize_iSup.1 h
  not_iSup φs h k := (model_henkinTheory (L := L) M).realize_of_not_iSup_mem h k
  all φ h c := SentenceInf.realize_inst_of_realize_all h _
  not_all φ h := by
    have hnot := SentenceInf.realize_not.1 h
    simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_all] at hnot
    push Not at hnot; obtain ⟨m, hm⟩ := hnot; obtain ⟨c, rfl⟩ := hM m
    refine ⟨c, SentenceInf.realize_not.2 ?_⟩
    simp only [SentenceInf.realize_def, realize_inst, Term.realize_constants]
    simpa only [Fin.snoc_zero] using hm
  eq_refl u := SentenceInf.realize_equal_self u
  eq_subst _ _ _ _ hu hφ := SentenceInf.realize_inst_of_realize_equal hu hφ
  eq_name u := by
    obtain ⟨c, hc⟩ := hM (u.realize (Sum.elim Empty.elim default))
    simp only [mem_henkinTheory_iff, SentenceInf.realize_def, FormulaInf.realize_def,
      realize_equal, Term.realize_constants]
    exact ⟨c, hc⟩

/-- Two Henkin constants denote the same element in `(henkinComplete_henkinTheory hM).TermModel`
if and only if they denote the same element in `M`. -/
theorem con_eq_con_henkinTheory_iff {M : Type w} [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M)) {c d : ℕ} :
    (L.con c : (henkinComplete_henkinTheory hM).TermModel) = L.con d ↔
      (L.con c : M) = L.con d := by
  rw [(henkinComplete_henkinTheory hM).con_eq_con_iff, mem_henkinTheory_iff]
  simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_equal,
    Term.realize_constants]

private theorem termModel_choose_con_eq {M : Type w} [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M)) (c : ℕ) :
    (L.con ((henkinComplete_henkinTheory hM).con_surjective (L.con c)).choose : M) = L.con c :=
  (con_eq_con_henkinTheory_iff hM).1
    ((henkinComplete_henkinTheory hM).con_surjective (L.con c)).choose_spec

private theorem model_choose_con_eq {M : Type w} [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M)) (c : ℕ) :
    (L.con (hM (L.con c : M)).choose : (henkinComplete_henkinTheory hM).TermModel) = L.con c :=
  (con_eq_con_henkinTheory_iff hM).2 (hM (L.con c : M)).choose_spec

private theorem termModel_tuple_con {M : Type w} [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M)) {n : ℕ}
    (xs : Fin n → (henkinComplete_henkinTheory hM).TermModel) :
    ∃ cs : Fin n → ℕ,
      xs = (fun i ↦ (L.con (cs i) : (henkinComplete_henkinTheory hM).TermModel)) ∧
      ((fun x ↦ (L.con ((henkinComplete_henkinTheory hM).con_surjective x).choose : M)) ∘ xs) =
        fun i ↦ (L.con (cs i) : M) := by
  choose cs hcs using fun i ↦ (henkinComplete_henkinTheory hM).con_surjective (xs i)
  have hxs : xs = fun i ↦ (L.con (cs i) : (henkinComplete_henkinTheory hM).TermModel) :=
    funext fun i ↦ (hcs i).symm
  exact ⟨cs, hxs, hxs ▸ funext fun i ↦ termModel_choose_con_eq hM (cs i)⟩

/-- **Canonical `TermModel` reconstruction.** Over any language `L` (without countability
hypotheses), every `L[[ℕ]]`-structure `M` whose elements are all named by Henkin constants is
canonically `L[[ℕ]]`-isomorphic to the term model of `henkinTheory M`. -/
@[expose] noncomputable def termModelEquivOfSurjective {M : Type w} [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M)) :
    (henkinComplete_henkinTheory hM).TermModel ≃[L[[ℕ]]] M where
  toFun x := (L.con ((henkinComplete_henkinTheory hM).con_surjective x).choose : M)
  invFun y := (L.con (hM y).choose : (henkinComplete_henkinTheory hM).TermModel)
  left_inv x := by
    obtain ⟨c, hc⟩ := (henkinComplete_henkinTheory hM).con_surjective x
    exact hc ▸ (congrArg
      (fun y : M ↦ (L.con (hM y).choose : (henkinComplete_henkinTheory hM).TermModel))
      (termModel_choose_con_eq hM c)).trans (model_choose_con_eq hM c)
  right_inv y := by
    obtain ⟨c, hc⟩ := hM y
    exact hc ▸ (congrArg
      (fun x : (henkinComplete_henkinTheory hM).TermModel ↦
        (L.con ((henkinComplete_henkinTheory hM).con_surjective x).choose : M))
      (model_choose_con_eq hM c)).trans (termModel_choose_con_eq hM c)
  map_fun' f xs := by
    let hH := henkinComplete_henkinTheory hM
    obtain ⟨cs, rfl, hcomp⟩ := termModel_tuple_con hM xs
    let t : L[[ℕ]].Term (Empty ⊕ Fin 0) := Term.func f fun i ↦ (L.con (cs i)).term
    obtain ⟨d, hd⟩ := hH.eq_name t
    have hTM : Structure.funMap f (fun i ↦ (L.con (cs i) : hH.TermModel)) = L.con d := by
      simpa only [t, Term.realize_func, Term.realize_constants] using
        hH.realize_eq_con_of_mem hd (Sum.elim Empty.elim default)
    have hMval : (L.con d : M) = Structure.funMap f (fun i ↦ (L.con (cs i) : M)) := by
      rw [mem_henkinTheory_iff] at hd
      simpa only [t, SentenceInf.realize_def, FormulaInf.realize_def, realize_equal,
        Term.realize_func, Term.realize_constants] using hd
    rw [hTM, termModel_choose_con_eq hM d, hcomp, hMval]
  map_rel' R xs := by
    obtain ⟨cs, rfl, hcomp⟩ := termModel_tuple_con hM xs
    let φ : L[[ℕ]].Sentenceω := BoundedFormulaInf.rel R fun i ↦ (L.con (cs i)).term
    have hat := (henkinComplete_henkinTheory hM).realize_iff_mem_of_isAtomic (φ := φ) (.rel R _)
    rw [mem_henkinTheory_iff] at hat
    simp only [φ, SentenceInf.realize_def, FormulaInf.realize_def, realize_rel,
      Term.realize_constants] at hat
    rw [hcomp]; exact hat.symm

/-- `termModelEquivOfSurjective hM` maps each Henkin constant in `TermModel` to its interpretation
in `M` (`simp` already reduces the left-hand side via `Equiv.map_constants`). -/
theorem termModelEquivOfSurjective_apply_con {M : Type w} [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M)) (c : ℕ) :
    termModelEquivOfSurjective hM (L.con c) = (L.con c : M) :=
  (termModelEquivOfSurjective hM).map_constants (L.con c)

/-- `(termModelEquivOfSurjective hM).symm` maps each Henkin constant in `M` to its interpretation
in `TermModel` (`simp` already reduces the left-hand side via `Equiv.map_constants`). -/
theorem termModelEquivOfSurjective_symm_apply_con {M : Type w} [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M)) (c : ℕ) :
    (termModelEquivOfSurjective hM).symm (L.con c) =
      (L.con c : (henkinComplete_henkinTheory hM).TermModel) :=
  (termModelEquivOfSurjective hM).symm.map_constants (L.con c)

/-- **Uniqueness of canonical `TermModel` reconstruction**: `termModelEquivOfSurjective hM` is the
unique `L[[ℕ]]`-isomorphism `(henkinComplete_henkinTheory hM).TermModel ≃[L[[ℕ]]] M`. -/
theorem eq_termModelEquivOfSurjective {M : Type w} [L[[ℕ]].Structure M]
    (hM : Function.Surjective fun c : ℕ ↦ (L.con c : M))
    (g : (henkinComplete_henkinTheory hM).TermModel ≃[L[[ℕ]]] M) :
    g = termModelEquivOfSurjective hM := by
  ext x
  obtain ⟨c, rfl⟩ := (henkinComplete_henkinTheory hM).con_surjective x
  exact (g.map_constants (L.con c)).trans (termModelEquivOfSurjective_apply_con hM c).symm

end TermModelReconstruction

/-! ### Non-Vacuity and Separation Witnesses on `ℤ` -/

section Witnesses

attribute [local instance] Language.emptyStructure

/-- Explicit surjection `ℕ → ℤ` enumerating integers as `0, -1, 1, -2, 2, ...`. -/
@[expose] def intHenkinEnum (n : ℕ) : ℤ :=
  if n % 2 = 0 then ↑(n / 2) else -↑(n / 2 + 1)

/-- Definitional unfolding of `intHenkinEnum`. -/
theorem intHenkinEnum_def (n : ℕ) :
    intHenkinEnum n = if n % 2 = 0 then ↑(n / 2) else -↑(n / 2 + 1) := rfl

/-- `intHenkinEnum` maps `0` to `0 : ℤ`. -/
@[simp] theorem intHenkinEnum_zero : intHenkinEnum 0 = 0 := rfl

/-- `intHenkinEnum` maps `1` to `-1 : ℤ`. -/
@[simp] theorem intHenkinEnum_one : intHenkinEnum 1 = -1 := rfl

/-- `intHenkinEnum : ℕ → ℤ` is surjective. -/
theorem intHenkinEnum_surjective : Function.Surjective intHenkinEnum := by
  rintro (k | k)
  · refine ⟨2 * k, ?_⟩
    have hmod : 2 * k % 2 = 0 := by omega
    have hdiv : 2 * k / 2 = k := by omega
    simp only [intHenkinEnum, hmod, ↓reduceIte, hdiv, Int.ofNat_eq_natCast]
  · refine ⟨2 * k + 1, ?_⟩
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [intHenkinEnum, hmod, Nat.one_ne_zero, ↓reduceIte, hdiv]; omega

/-- Over `Language.empty`, `ℤ` expanded by `intHenkinEnum` models `{¬(c_0 = c_1)}`. -/
theorem model_intHenkinEnum_not_equal_con_zero_one :
    let := constantsOn.structure intHenkinEnum
    ({(equal (Language.empty.con 0).term (Language.empty.con 1).term).not} :
      Language.empty[[ℕ]].Theoryω).Model ℤ := by
  let := constantsOn.structure intHenkinEnum
  rw [Theoryω.model_singleton_iff, SentenceInf.realize_not, SentenceInf.realize_def,
    FormulaInf.realize_def, realize_equal]
  simp only [Term.realize_constants, coe_con_constantsOn_structure,
    intHenkinEnum_zero, intHenkinEnum_one]
  decide

/-- Over `Language.empty`, `{¬(c_0 = c_1)}` belongs to
`(⊤ : ConsistencyProperty Language.empty)`. -/
theorem not_equal_con_zero_one_mem_top :
    {(equal (Language.empty.con 0).term (Language.empty.con 1).term :
      Language.empty[[ℕ]].Sentenceω).not} ∈ (⊤ : ConsistencyProperty Language.empty) :=
  let := constantsOn.structure intHenkinEnum
  mem_top_of_model (L := Language.empty) (M := ℤ) intHenkinEnum_surjective
    model_intHenkinEnum_not_equal_con_zero_one

/-- Over *every* language `L`, `{¬(c = c)}` lies outside `(⊤ : ConsistencyProperty L)`. -/
theorem not_equal_con_self_notMem_top (L : Language.{u, v}) (c : ℕ) :
    {(equal (L.con c).term (L.con c).term : L[[ℕ]].Sentenceω).not} ∉
      (⊤ : ConsistencyProperty L) := by
  rw [mem_top_iff]; rintro ⟨C, hC⟩
  have hrefl := C.eq_refl _ (mem_sets.2 hC) (L.con c).term
  exact C.no_contradiction _ hrefl (equal (L.con c).term (L.con c).term)
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Concrete `[Nontrivial]` separation witnesses on `ℤ` expanded by `intHenkinEnum` over
`Language.empty`: a nonempty countable theory `{¬(c_0 = c_1)}` in `⊤`, a nonempty countable theory
`{¬(c_0 = c_0)}` outside `⊤`, a subset-closed consistency property, and a non-subset-closed
consistency property. -/
theorem exists_nontrivial_countable_mem_top_and_notMem_top :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.empty.Structure M) (e : ℕ → M)
      (sPos sNeg : Language.empty[[ℕ]].Theoryω)
      (CClosed CNotClosed : ConsistencyProperty Language.empty),
      Function.Surjective e ∧
        sPos.Nonempty ∧ sPos.Countable ∧
        (let := constantsOn.structure e; sPos.Model M) ∧
        sPos ∈ (⊤ : ConsistencyProperty Language.empty) ∧
        sNeg.Nonempty ∧ sNeg.Countable ∧
        sNeg ∉ (⊤ : ConsistencyProperty Language.empty) ∧
        (∃ t, t ∈ CClosed) ∧ IsSubsetClosed CClosed ∧
        (∃ t, t ∈ CNotClosed) ∧ ¬IsSubsetClosed CNotClosed := by
  let Sℤ : Language.empty[[ℕ]].Structure ℤ :=
    let := constantsOn.structure intHenkinEnum; inferInstance
  have hsurj : (let := constantsOn.structure intHenkinEnum;
      Function.Surjective fun c : ℕ ↦ (Language.empty.con c : ℤ)) := intHenkinEnum_surjective
  let Cℤ : ConsistencyProperty Language.empty :=
    let := constantsOn.structure intHenkinEnum; ofModel ℤ hsurj
  let eq₀ : Language.empty[[ℕ]].Sentenceω :=
    equal (Language.empty.con 0).term (Language.empty.con 0).term
  let δ : Language.empty[[ℕ]].Sentenceω := BoundedFormulaInf.iSup fun _ ↦ eq₀
  have hD : ∀ φ ∈ ({δ} : Language.empty[[ℕ]].Theoryω),
      ∃ φs : ℕ → Language.empty[[ℕ]].Sentenceω, φ = BoundedFormulaInf.iSup φs ∧
        ∀ t ∈ Cℤ, ∃ k, insert (φs k) t ∈ Cℤ := fun φ hφ ↦ by
    rw [Set.mem_singleton_iff] at hφ; subst hφ
    exact ⟨fun _ ↦ eq₀, rfl, fun t ht ↦
      ⟨0, mem_sets.1 (Cℤ.eq_refl t (mem_sets.2 ht) (Language.empty.con 0).term)⟩⟩
  have hempCℤ : (∅ : Language.empty[[ℕ]].Theoryω) ∈ Cℤ := by
    let := Sℤ; exact mem_ofModel.2 Theoryω.model_empty
  exact ⟨ℤ, inferInstance, inferInstance, intHenkinEnum,
    {(equal (Language.empty.con 0).term (Language.empty.con 1).term).not},
    {(equal (Language.empty.con 0).term (Language.empty.con 0).term).not},
    Cℤ, adjoinDisjunctions Cℤ {δ} hD,
    intHenkinEnum_surjective, Set.singleton_nonempty _, Set.countable_singleton _,
    model_intHenkinEnum_not_equal_con_zero_one, not_equal_con_zero_one_mem_top,
    Set.singleton_nonempty _, Set.countable_singleton _,
    not_equal_con_self_notMem_top Language.empty 0,
    ⟨∅, hempCℤ⟩, (let := Sℤ; isSubsetClosed_ofModel ℤ hsurj),
    ⟨∅ ∪ {δ}, union_mem_adjoinDisjunctions hempCℤ⟩,
    not_isSubsetClosed_adjoinDisjunctions hempCℤ (Set.singleton_nonempty δ)⟩

end Witnesses

end ConsistencyProperty

end PaperLib.FirstOrder.Language
