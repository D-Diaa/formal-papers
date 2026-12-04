module

public import PaperLib.Algebra.Universal.Amalgamation.Defs
public import PaperLib.Algebra.Universal.Amalgamation.Ultraproduct
public import PaperLib.Logic.AlgebraicLogic.Algebraizable

import PaperLib.Algebra.Universal.CongruenceExtension
import Mathlib.Data.Fintype.Card

/-!
# Czelakowski's Maehara Interpolation Equivalence for Algebraizable Logics

General algebraic logic characterization of Maehara interpolation for Blok–Pigozzi algebraizable
consequence relations over equational varieties, proved in Lean with standard Lean axioms across
arbitrary first-order signature and carrier universes.

## Main definitions

- `PaperLib.MatrixLogic.HasNonemptySetMIP`: set-conclusion Maehara interpolation under nonempty
  variable overlap.
- `PaperLib.MatrixLogic.instIsAlgebraicImpSemilatticeLang`,
  `PaperLib.MatrixLogic.instNonemptyImpSemilatticeConstants`: algebraic and constant-nonemptiness
  instances for `impSemilatticeLang`.

## Main results

- `PaperLib.MatrixLogic.HasSetMIP.hasNonemptySetMIP`,
  `PaperLib.MatrixLogic.HasMIP.hasNonemptySetMIP`,
  `PaperLib.MatrixLogic.HasNonemptySetMIP.exists_finset`,
  `PaperLib.MatrixLogic.HasNonemptySetMIP.hasMIP_of_hasConjProp`,
  `PaperLib.MatrixLogic.hasNonemptySetMIP_iff_hasMIP`,
  `PaperLib.MatrixLogic.IsAlgebraizableWith.hasNonemptySetMIP_iff_hasMIP`: finitary interpolant
  extraction and equivalence with single-formula `HasMIP` in the presence of conjunction and a
  unary theorem schema.
- `PaperLib.MatrixLogic.IsAlgebraizableWith.hasNonemptySetMIP_of_hasTransferableInjectionsProperty`,
  `PaperLib.MatrixLogic.IsAlgebraizableWith.hasSetMIP_of_hasTransferableInjectionsProperty`,
  `PaperLib.MatrixLogic.IsAlgebraizableWith.hasMIP_of_hasTransferableInjectionsProperty`,
  `PaperLib.MatrixLogic.IsAlgebraizableWith.hasDIP_of_hasTransferableInjectionsProperty`:
  constructive proof that `HasTransferableInjectionsProperty` on `Variety.algClass V` implies
  `HasNonemptySetMIP` (and unrestricted `HasSetMIP` when `Nonempty L.Constants`, as well as
  `HasMIP` and `HasDIP` when `R` admits conjunction).
- `PaperLib.MatrixLogic.IsAlgebraizableWith.hasTransferableInjectionsProperty_of_hasNonemptySetMIP`,
  `PaperLib.MatrixLogic.IsAlgebraizableWith.hasTransferableInjectionsProperty_of_hasMIP`: converse
  proof over algebraic languages and infinite variable sets `[Infinite P]` via three-sorted
  amalgamated diagrams over `B ⊕ A ⊕ C`.
- `PaperLib.MatrixLogic.IsAlgebraizableWith.hasNonemptySetMIP_iff_hasTransferableInjectionsProperty`
  and `PaperLib.MatrixLogic.IsAlgebraizableWith.hasSetMIP_iff_hasTransferableInjectionsProperty`,
  `PaperLib.MatrixLogic.IsAlgebraizableWith.hasMIP_iff_hasTransferableInjectionsProperty`,
  `PaperLib.MatrixLogic.IsAlgebraizableWith.hasMIP_iff_cep_and_ap`: Czelakowski's Equivalence
  Theorem and its combination with Bacsich's equivalence (`TIP ↔ CEP ∧ AP`), together with
  universe-`0` convenience specializations.
- `PaperLib.MatrixLogic.hasClassCEP_impSemilattice`,
  `PaperLib.MatrixLogic.hasMIP_impSemilattice_iff_tip`,
  `PaperLib.MatrixLogic.hasSetMIP_impSemilattice_iff_tip`,
  `PaperLib.MatrixLogic.hasMIP_impSemilattice_iff_ap`: Nemitz's Congruence Extension Property and
  concrete Czelakowski–Bacsich interpolation characterizations for `impSemilatticeVariety`.

## References

- J. Czelakowski, *Sentential logics and the Maehara interpolation property*, Studia Logica **44**
  (1985), 265–283, `doi:10.1007/bf00394446`.
- W. J. Blok and D. Pigozzi, *Algebraizable Logics*, Memoirs of the American Mathematical Society
  **77** (1989), no. 396, `doi:10.1090/memo/0396`.
- P. D. Bacsich, *Amalgamation properties and interpolation theorems for equational theories*,
  Algebra Universalis **5** (1975), `doi:10.1007/bf02485230`.
- J. Czelakowski and D. Pigozzi, *Amalgamation and interpolation in abstract algebraic logic*,
  2003.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language
open MatrixLogic
open CategoryTheory (Bundled)

namespace PaperLib.MatrixLogic

/-! ### Nonempty-Overlap Set-Conclusion Maehara Interpolation (`HasNonemptySetMIP`) -/

section NonemptySetMIP

variable {L : Language.{u, v}} {P : Type*}

/-- **Nonempty-Overlap Set-Conclusion Maehara Interpolation Property** (`HasNonemptySetMIP`) for a
$\textsc{Set-Fmla}$ relation `R`: whenever $\mathrm{Var}(\Phi \cup \{\alpha\}) \cap
\mathrm{Var}(\Gamma) \neq \varnothing$ and $\Phi \cup \Gamma \vdash_R \alpha$, there exists a set
$\Delta_0$ of interpolant formulas in $\mathrm{Var}(\Phi \cup \{\alpha\}) \cap \mathrm{Var}(\Gamma)$
such that $\Gamma \vdash_R \delta$ for every $\delta \in \Delta_0$ and $\Phi \cup \Delta_0 \vdash_R
\alpha$. -/
@[expose] def HasNonemptySetMIP (R : SetFmlaRelation L P) : Prop :=
  ∀ (Φ Γ : Set (L.Term P)) (α : L.Term P),
    (Term.setVars (insert α Φ) ∩ Term.setVars Γ).Nonempty →
    R (Φ ∪ Γ) α →
    ∃ Δ₀ : Set (L.Term P),
      Term.setVars Δ₀ ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
        (∀ δ ∈ Δ₀, R Γ δ) ∧ R (Φ ∪ Δ₀) α

/-- Definitional equality for `PaperLib.MatrixLogic.HasNonemptySetMIP`. -/
theorem hasNonemptySetMIP_def (R : SetFmlaRelation L P) :
    HasNonemptySetMIP R = ∀ (Φ Γ : Set (L.Term P)) (α : L.Term P),
      (Term.setVars (insert α Φ) ∩ Term.setVars Γ).Nonempty →
      R (Φ ∪ Γ) α →
      ∃ Δ₀ : Set (L.Term P),
        Term.setVars Δ₀ ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
          (∀ δ ∈ Δ₀, R Γ δ) ∧ R (Φ ∪ Δ₀) α := rfl

/-- Unfolding equivalence for `PaperLib.MatrixLogic.HasNonemptySetMIP`. -/
@[grind =]
theorem hasNonemptySetMIP_iff {R : SetFmlaRelation L P} :
    HasNonemptySetMIP R ↔ ∀ (Φ Γ : Set (L.Term P)) (α : L.Term P),
      (Term.setVars (insert α Φ) ∩ Term.setVars Γ).Nonempty →
      R (Φ ∪ Γ) α →
      ∃ Δ₀ : Set (L.Term P),
        Term.setVars Δ₀ ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
          (∀ δ ∈ Δ₀, R Γ δ) ∧ R (Φ ∪ Δ₀) α := Iff.rfl

/-- Unrestricted `HasSetMIP` implies `HasNonemptySetMIP`. -/
theorem HasSetMIP.hasNonemptySetMIP {R : SetFmlaRelation L P} (h : HasSetMIP R) :
    HasNonemptySetMIP R :=
  fun Φ Γ α _ hR ↦ hasSetMIP_iff.mp h Φ Γ α hR

/-- Single-formula Maehara interpolation `HasMIP` implies `HasNonemptySetMIP` via singleton
interpolant sets. -/
theorem HasMIP.hasNonemptySetMIP {R : SetFmlaRelation L P} (h : HasMIP R) :
    HasNonemptySetMIP R := by
  rw [hasNonemptySetMIP_iff]
  intro Φ Γ α hne hR
  obtain ⟨δ, hvars, hΓ, hα⟩ := hasMIP_iff.mp h Φ Γ α hne hR
  refine ⟨{δ}, ?_, fun ψ hψ ↦ Set.mem_singleton_iff.mp hψ ▸ hΓ, ?_⟩
  · rwa [Term.setVars_singleton]
  · rwa [Set.union_singleton]

/-- Finitary refinement of `HasNonemptySetMIP`: in any finitary Tarskian logic `IsSetFmlaLogic R`,
the interpolant set in `HasNonemptySetMIP` may be chosen as a `Finset (L.Term P)`. -/
theorem HasNonemptySetMIP.exists_finset {R : SetFmlaRelation L P} [IsSetFmlaLogic R]
    (h : HasNonemptySetMIP R) {Φ Γ : Set (L.Term P)} {α : L.Term P}
    (hne : (Term.setVars (insert α Φ) ∩ Term.setVars Γ).Nonempty) (hR : R (Φ ∪ Γ) α) :
    ∃ Δ₀ : Finset (L.Term P),
      Term.setVars (↑Δ₀ : Set (L.Term P)) ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
        (∀ δ ∈ Δ₀, R Γ δ) ∧ R (Φ ∪ ↑Δ₀) α := by
  classical
  obtain ⟨Δ₁, hvars, hΓ, hα⟩ := hasNonemptySetMIP_iff.mp h Φ Γ α hne hR
  obtain ⟨Θ₀, hΘ₀, hΘ₀α⟩ := IsSetFmlaLogic.finitary hα
  let Δ₀ : Finset (L.Term P) := Θ₀.filter (· ∈ Δ₁)
  have hsubΔ : (↑Δ₀ : Set (L.Term P)) ⊆ Δ₁ :=
    fun _ hδ ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hδ)).2
  refine ⟨Δ₀, (Term.setVars_mono hsubΔ).trans hvars, fun δ hδ ↦ hΓ δ (hsubΔ hδ), ?_⟩
  refine IsSetFmlaLogic.mono hΘ₀α fun θ hθ ↦ ?_
  by_cases hθΔ : θ ∈ Δ₁
  · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hθ, hθΔ⟩))
  · exact (hΘ₀ hθ).elim Or.inl fun hθΔ' ↦ absurd hθΔ' hθΔ

private theorem foldl_conj_aux {conj : L.Term (Fin 2)} {R : SetFmlaRelation L P}
    [IsSetFmlaLogic R] (hc : HasConjProp conj R) {Γ : Set (L.Term P)}
    (a : L.Term P) (l : List (L.Term P)) :
    ((l.foldl conj.applyBin a).vars ⊆ a.vars ∪ ⋃ ψ ∈ l, ψ.vars) ∧
      ((∀ ψ ∈ a :: l, R Γ ψ) → R Γ (l.foldl conj.applyBin a)) ∧
      (∀ ψ ∈ a :: l, R {l.foldl conj.applyBin a} ψ) := by
  induction l generalizing a with
  | nil =>
    refine ⟨?_, fun h ↦ h a List.mem_cons_self, fun ψ hψ ↦ ?_⟩
    · simp only [List.foldl_nil, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.union_empty, Set.Subset.rfl]
    · rcases List.mem_singleton.mp hψ with rfl
      exact IsSetFmlaLogic.refl (Set.mem_singleton ψ)
  | cons b tl ih =>
    obtain ⟨hvars_ih, hΓ_ih, helim_ih⟩ := ih (conj.applyBin a b)
    refine ⟨hvars_ih.trans fun x hx ↦ ?_, fun hall ↦ hΓ_ih fun ψ hψ ↦ ?_, fun ψ hψ ↦ ?_⟩
    · simp only [Set.mem_union, List.mem_cons, Set.mem_iUnion, exists_prop] at hx ⊢
      rcases hx with hxab | ⟨ψ, hψ, hxψ⟩
      · exact (Term.vars_applyBin_subset conj a b hxab).elim Or.inl
          fun hxb ↦ Or.inr ⟨b, Or.inl rfl, hxb⟩
      · exact Or.inr ⟨ψ, Or.inr hψ, hxψ⟩
    · rcases List.mem_cons.mp hψ with rfl | hψtl
      · exact hc.conj_of_both (hall a List.mem_cons_self)
          (hall b (List.mem_cons_of_mem a List.mem_cons_self))
      · exact hall ψ (List.mem_cons_of_mem a (List.mem_cons_of_mem b hψtl))
    · have hab : R {tl.foldl conj.applyBin (conj.applyBin a b)} (conj.applyBin a b) :=
        helim_ih (conj.applyBin a b) List.mem_cons_self
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact hc.left_of_conj hab
      · rcases List.mem_cons.mp hψ' with rfl | hψtl
        · exact hc.right_of_conj hab
        · exact helim_ih ψ (List.mem_cons_of_mem _ hψtl)

/-- Under a conjunction schema `conj` and a unary theorem schema `τ`, `HasNonemptySetMIP R` upgrades
to single-formula Maehara interpolation `HasMIP R`. -/
theorem HasNonemptySetMIP.hasMIP_of_hasConjProp {R : SetFmlaRelation L P} [IsSetFmlaLogic R]
    (hset : HasNonemptySetMIP R) {conj : L.Term (Fin 2)} (hconj : HasConjProp conj R)
    (hthm : ∃ τ : L.Term Unit, ∀ p : P, R ∅ (τ.applyUnary (Term.var p))) :
    HasMIP R := by
  rw [hasMIP_iff]
  intro Φ Γ α hne hR
  obtain ⟨Δ₀, hvars, hΓ, hα⟩ := hset.exists_finset hne hR
  rcases hL : Δ₀.toList with _ | ⟨hd, tl⟩
  · have hempty : (↑Δ₀ : Set (L.Term P)) = ∅ := by
      ext ψ
      simp only [Finset.mem_coe, ← Finset.mem_toList, hL, List.not_mem_nil,
        Set.mem_empty_iff_false]
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨τ, hτ⟩ := hthm
    let δ := τ.applyUnary (Term.var p₀)
    refine ⟨δ, ?_, IsSetFmlaLogic.mono (hτ p₀) (Set.empty_subset Γ), ?_⟩
    · refine (Term.vars_applyUnary_subset τ (Term.var p₀)).trans ?_
      rw [Term.vars_var, Set.singleton_subset_iff]
      exact hp₀
    · rw [hempty, Set.union_empty] at hα
      exact IsSetFmlaLogic.mono hα (Set.subset_insert δ Φ)
  · obtain ⟨hv_fold, hΓ_fold, helim_fold⟩ := foldl_conj_aux (Γ := Γ) hconj hd tl
    let δ := tl.foldl conj.applyBin hd
    have hmem_iff : ∀ ψ : L.Term P, ψ ∈ hd :: tl ↔ ψ ∈ Δ₀ := fun ψ ↦ by
      rw [← hL, Finset.mem_toList]
    refine ⟨δ, ?_, hΓ_fold fun ψ hψ ↦ hΓ ψ ((hmem_iff ψ).mp hψ), ?_⟩
    · refine (hv_fold.trans ?_).trans hvars
      intro p hp
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop] at hp
      rw [Term.mem_setVars_iff]
      rcases hp with hphd | ⟨ψ, hψtl, hpψ⟩
      · exact ⟨hd, Finset.mem_coe.mpr ((hmem_iff hd).mp List.mem_cons_self), hphd⟩
      · exact ⟨ψ, Finset.mem_coe.mpr ((hmem_iff ψ).mp (List.mem_cons_of_mem hd hψtl)), hpψ⟩
    · refine IsSetFmlaLogic.trans hα fun χ hχ ↦ ?_
      rcases hχ with hχΦ | hχΔ
      · exact IsSetFmlaLogic.refl (Set.mem_insert_of_mem δ hχΦ)
      · exact IsSetFmlaLogic.mono
          (helim_fold χ ((hmem_iff χ).mpr (Finset.mem_coe.mp hχΔ)))
          (Set.singleton_subset_iff.mpr (Set.mem_insert δ Φ))

/-- In any finitary Tarskian logic `R` admitting a conjunction schema `conj` and a unary theorem
schema, `HasNonemptySetMIP R` is equivalent to `HasMIP R`. -/
theorem hasNonemptySetMIP_iff_hasMIP {R : SetFmlaRelation L P} [IsSetFmlaLogic R]
    {conj : L.Term (Fin 2)} (hconj : HasConjProp conj R)
    (hthm : ∃ τ : L.Term Unit, ∀ p : P, R ∅ (τ.applyUnary (Term.var p))) :
    HasNonemptySetMIP R ↔ HasMIP R :=
  ⟨fun h ↦ h.hasMIP_of_hasConjProp hconj hthm, HasMIP.hasNonemptySetMIP⟩

end NonemptySetMIP

/-- For any Blok–Pigozzi algebraizable consequence relation `R` admitting a conjunction schema
`conj`, `HasNonemptySetMIP R` is equivalent to `HasMIP R`. -/
theorem IsAlgebraizableWith.hasNonemptySetMIP_iff_hasMIP {L : Language.{u, v}} {V : L.Variety}
    {Δ : Finset (L.Term (Fin 2))} {E : Finset (L.Term Unit × L.Term Unit)}
    {P : Type (max u w)} {R : SetFmlaRelation L P}
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R)
    {conj : L.Term (Fin 2)} (hConj : HasConjProp conj R) :
    HasNonemptySetMIP R ↔ HasMIP R := by
  let _ : IsSetFmlaLogic R := hAlg.isSetFmlaLogic
  exact MatrixLogic.hasNonemptySetMIP_iff_hasMIP hConj hAlg.exists_unary_theorem

/-! ### Term Relabelling and Quotient Embedding Helpers -/

section TermAndQuotientHelpers

variable {L : Language.{u, v}}

private def relabelHom {α β : Type*} (f : α → β) : L.Term α →[L] L.Term β where
  toFun t := t.relabel f
  map_fun' _ _ := rfl
  map_rel' _ _ h := False.elim h

@[simp]
private theorem relabelHom_apply {α β : Type*} (f : α → β) (t : L.Term α) :
    relabelHom (L := L) f t = t.relabel f := rfl

private theorem relabel_comp_apply {α β γ : Type*} (f : α → β) (g : β → γ) (t : L.Term α) :
    (t.relabel f).relabel g = t.relabel (g ∘ f) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp only [Term.relabel, ih]

private theorem relabel_applyBin {α β : Type*} (C : L.Term (Fin 2)) (φ ψ : L.Term α)
    (f : α → β) :
    (C.applyBin φ ψ).relabel f = C.applyBin (φ.relabel f) (ψ.relabel f) := by
  rw [Term.relabel_eq_subst, Term.subst_applyBin, ← Term.relabel_eq_subst,
    ← Term.relabel_eq_subst]

private theorem exists_relabel_of_vars_subset_range {α β : Type*} {f : α → β} {t : L.Term β}
    (ht : (t.vars : Set β) ⊆ Set.range f) :
    ∃ s : L.Term α, s.relabel f = t := by
  induction t with
  | var y =>
    obtain ⟨x, hx⟩ := ht (by simp only [Term.vars_var, Set.mem_singleton_iff] :
      y ∈ (Term.var y : L.Term β).vars)
    exact ⟨Term.var x, by simp only [Term.relabel, hx]⟩
  | func op ts ih =>
    choose ss hss using fun i ↦ ih i fun y hy ↦
      ht (by simp only [Term.vars_func, Set.mem_iUnion]; exact ⟨i, hy⟩)
    exact ⟨Term.func op ss, by simp only [Term.relabel, hss]⟩

private theorem image_relabel_preimage_eq {α β : Type*} {f : α → β} {Γ : Set (L.Term β)}
    (hΓ : Term.setVars Γ ⊆ Set.range f) :
    (fun s : L.Term α ↦ s.relabel f) '' {s : L.Term α | s.relabel f ∈ Γ} = Γ := by
  refine Set.Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact hs) fun t ht ↦ ?_
  obtain ⟨s, hs⟩ := exists_relabel_of_vars_subset_range ((Term.vars_subset_setVars ht).trans hΓ)
  exact ⟨s, by simpa only [Set.mem_ofPred_eq, hs] using ht, hs⟩

private theorem not_relMap_termQuotient {α : Type*} (c : L.Congruence (L.Term α))
    {n : ℕ} (r : L.Relations n) (q : Fin n → c.Quotient) :
    ¬ Structure.RelMap r q := by
  induction q using Congruence.induction_on_fin with | h a
  rw [c.relMap_toQuotient]
  rintro ⟨_, _, hrb⟩
  exact hrb

/-- Any injective homomorphism between congruence quotients of term structures is an `L`-embedding
(even without `[L.IsAlgebraic]`, because relation interpretations on term quotients are empty). -/
private def termQuotientEmbeddingOfInjective {α β : Type*}
    {c₁ : L.Congruence (L.Term α)} {c₂ : L.Congruence (L.Term β)}
    (f : c₁.Quotient →[L] c₂.Quotient) (hf : Function.Injective f) :
    c₁.Quotient ↪[L] c₂.Quotient where
  toFun := f
  inj' := hf
  map_fun' := f.map_fun'
  map_rel' r q := iff_of_false (not_relMap_termQuotient c₂ r _) (not_relMap_termQuotient c₁ r q)

@[simp]
private theorem termQuotientEmbeddingOfInjective_toHom {α β : Type*}
    {c₁ : L.Congruence (L.Term α)} {c₂ : L.Congruence (L.Term β)}
    (f : c₁.Quotient →[L] c₂.Quotient) (hf : Function.Injective f) :
    (termQuotientEmbeddingOfInjective f hf).toHom = f := rfl

end TermAndQuotientHelpers

/-! ### Direction 1: Transferable Injections Implies Maehara Interpolation (`TIP → MIP`) -/

section TIPToMIP

variable {L : Language.{u, v}} {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
  {E : Finset (L.Term Unit × L.Term Unit)} {P : Type (max u w)} {R : SetFmlaRelation L P}

/-- Core constructive interpolation step from
`HasTransferableInjectionsProperty (Variety.algClass V)`: whenever
`L.Term ↥(Term.setVars (insert α Φ) ∩ Term.setVars Γ)` is nonempty (in particular whenever the
shared variable set is nonempty, or whenever `Nonempty L.Constants` holds) and `R (Φ ∪ Γ) α`,
there exists an interpolant set `Δ₀` in the shared variables. -/
private theorem exists_setInterpolant_of_tip_aux
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R)
    (hTIP : HasTransferableInjectionsProperty
      (PaperLib.FirstOrder.Language.Variety.algClass V :
        Set (Bundled.{max u w} L.Structure)))
    {Φ Γ : Set (L.Term P)} {α : L.Term P}
    (ht₀ : Nonempty (L.Term ↥(Term.setVars (insert α Φ) ∩ Term.setVars Γ)))
    (hR : R (Φ ∪ Γ) α) :
    ∃ Δ₀ : Set (L.Term P),
      Term.setVars Δ₀ ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
        (∀ δ ∈ Δ₀, R Γ δ) ∧ R (Φ ∪ Δ₀) α := by
  let _ : IsSetFmlaLogic R := hAlg.isSetFmlaLogic
  let P₁ : Set P := Term.setVars (insert α Φ)
  let P₂ : Set P := Term.setVars Γ
  let S : Set P := P₁ ∩ P₂
  obtain ⟨t₀⟩ := ht₀
  let incl₁ : ↥S → ↥P₁ := fun x ↦ ⟨x.1, x.2.1⟩
  let incl₂ : ↥S → ↥P₂ := fun x ↦ ⟨x.1, x.2.2⟩
  have hcomp₁ : (Subtype.val : ↥P₁ → P) ∘ incl₁ = (Subtype.val : ↥S → P) := rfl
  have hcomp₂ : (Subtype.val : ↥P₂ → P) ∘ incl₂ = (Subtype.val : ↥S → P) := rfl
  have hα_sub : (α.vars : Set P) ⊆ P₁ :=
    Term.vars_subset_setVars (Set.mem_insert α Φ)
  obtain ⟨α₁, hα₁⟩ := Term.exists_term_of_vars_subset hα_sub
  let Φ₁ : Set (L.Term ↥P₁) := {φ₁ : L.Term ↥P₁ | φ₁.relabel Subtype.val ∈ Φ}
  let Γ₂ : Set (L.Term ↥P₂) := {γ₂ : L.Term ↥P₂ | γ₂.relabel Subtype.val ∈ Γ}
  have hΦ₁_img : (fun ψ : L.Term ↥P₁ ↦ ψ.relabel Subtype.val) '' Φ₁ = Φ := by
    refine image_relabel_preimage_eq ?_
    rw [Subtype.range_coe]
    exact Term.setVars_mono (Set.subset_insert α Φ)
  have hΓ₂_img : (fun ψ : L.Term ↥P₂ ↦ ψ.relabel Subtype.val) '' Γ₂ = Γ := by
    refine image_relabel_preimage_eq ?_
    rw [Subtype.range_coe]
  let Δ_S : Set (L.Term ↥S) := {δ : L.Term ↥S | R Γ (δ.relabel Subtype.val)}
  let cA : L.Congruence (L.Term ↥S) := presentationCong V E Δ_S ∅
  let cC : L.Congruence (L.Term ↥P₂) := presentationCong V E Γ₂ ∅
  have hneA : Nonempty cA.Quotient := ⟨cA.quotMk t₀⟩
  have hneC : Nonempty cC.Quotient := ⟨cC.quotMk (t₀.relabel incl₂)⟩
  have hmodA : V.Models cA.Quotient := models_presentationQuotient V E Δ_S ∅
  have hmodC : V.Models cC.Quotient := models_presentationQuotient V E Γ₂ ∅
  let gC : L.Term ↥S →[L] cC.Quotient := cC.quotMk.comp (relabelHom incl₂)
  have hΔS_entails : ∀ ψ : L.Term ↥S,
      VarietyEntails.{u, v, max u w} V E Δ_S ψ ↔ ψ ∈ Δ_S := by
    intro ψ
    refine ⟨fun hVE ↦ ?_, VarietyEntails.refl⟩
    have hrel :=
      (varietyEntails_relabel_injective_iff (g := (Subtype.val : ↥S → P))
        Subtype.val_injective).mpr hVE
    have hR_img : R ((fun δ : L.Term ↥S ↦ δ.relabel Subtype.val) '' Δ_S)
        (ψ.relabel Subtype.val) :=
      (hAlg.iff_varietyEntails _ _).mpr hrel
    change R Γ (ψ.relabel Subtype.val)
    exact @IsSetFmlaLogic.trans _ _ R hAlg.isSetFmlaLogic _ _ _ hR_img
      (by rintro _ ⟨δ, hδ : R Γ (δ.relabel Subtype.val), rfl⟩; exact hδ)
  have hker : cA = Congruence.ker gC := by
    ext t₁ t₂
    rw [← cA.quotMk_eq_iff, Congruence.ker_rel]
    change cA.quotMk t₁ = cA.quotMk t₂ ↔
      cC.quotMk (t₁.relabel incl₂) = cC.quotMk (t₂.relabel incl₂)
    rw [hAlg.eq_iff_satisfiesDefEqs cA.Quotient hmodA,
      hAlg.eq_iff_satisfiesDefEqs cC.Quotient hmodC]
    refine forall₂_congr fun ξ _ ↦ ?_
    have htupA : ![cA.quotMk t₁, cA.quotMk t₂] = cA.quotMk ∘ ![t₁, t₂] := by
      ext i; fin_cases i <;> rfl
    have htupC : ![cC.quotMk (t₁.relabel incl₂), cC.quotMk (t₂.relabel incl₂)] =
        cC.quotMk ∘ ![t₁.relabel incl₂, t₂.relabel incl₂] := by
      ext i; fin_cases i <;> rfl
    rw [htupA, cA.realize_term_quotMk, Term.realize_term_eq_subst, ← Term.applyBin_def,
      ← varietyEntails_iff_satisfiesDefEqs_presentationQuotient, hΔS_entails,
      htupC, cC.realize_term_quotMk, Term.realize_term_eq_subst, ← Term.applyBin_def,
      ← relabel_applyBin, ← varietyEntails_iff_satisfiesDefEqs_presentationQuotient,
      ← varietyEntails_relabel_injective_iff (g := (Subtype.val : ↥P₂ → P)) Subtype.val_injective,
      hΓ₂_img, relabel_comp_apply, hcomp₂, ← hAlg.iff_varietyEntails]
    rfl
  let φC_hom : cA.Quotient →[L] cC.Quotient := cA.lift gC hker.le
  have hφC_inj : Function.Injective φC_hom :=
    (Congruence.injective_lift_iff hker.le).mpr hker
  let φC : cA.Quotient ↪[L] cC.Quotient := termQuotientEmbeddingOfInjective φC_hom hφC_inj
  let cB : L.Congruence (L.Term ↥P₁) :=
    presentationCong V E (Φ₁ ∪ (fun δ : L.Term ↥S ↦ δ.relabel incl₁) '' Δ_S) ∅
  have hneB : Nonempty cB.Quotient := ⟨cB.quotMk (t₀.relabel incl₁)⟩
  have hmodB : V.Models cB.Quotient :=
    models_presentationQuotient V E (Φ₁ ∪ (fun δ : L.Term ↥S ↦ δ.relabel incl₁) '' Δ_S) ∅
  let gB : L.Term ↥S →[L] cB.Quotient := cB.quotMk.comp (relabelHom incl₁)
  have hleB : cA ≤ Congruence.ker gB := by
    rw [presentationCong_le_ker_iff hmodB Δ_S ∅ gB]
    refine ⟨fun δ hδ ↦ ?_, fun _ hp ↦ False.elim hp⟩
    exact satisfiesDefEqs_quotMk_of_mem_presentationCong (Or.inr ⟨δ, hδ, rfl⟩)
  let φB : cA.Quotient →[L] cB.Quotient := cA.lift gB hleB
  have hmemA :
      Bundled.of (c := L.Structure) cA.Quotient ∈
        PaperLib.FirstOrder.Language.Variety.algClass V :=
    PaperLib.FirstOrder.Language.Variety.mem_algClass_iff_models.mpr ⟨hmodA, hneA⟩
  have hmemB :
      Bundled.of (c := L.Structure) cB.Quotient ∈
        PaperLib.FirstOrder.Language.Variety.algClass V :=
    PaperLib.FirstOrder.Language.Variety.mem_algClass_iff_models.mpr ⟨hmodB, hneB⟩
  have hmemC :
      Bundled.of (c := L.Structure) cC.Quotient ∈
        PaperLib.FirstOrder.Language.Variety.algClass V :=
    PaperLib.FirstOrder.Language.Variety.mem_algClass_iff_models.mpr ⟨hmodC, hneC⟩
  obtain ⟨D, hD_mem, ψB, ψC, hcomm⟩ :=
    hasTransferableInjectionsProperty_iff.mp hTIP hmemA hmemB hmemC φB φC
  obtain ⟨hD_mod, hD_ne⟩ :=
    PaperLib.FirstOrder.Language.Variety.mem_algClass_iff_models.mp hD_mem
  classical
  have _ : Nonempty D := hD_ne
  obtain ⟨d₀⟩ := hD_ne
  let v : P → D := fun p ↦
    if hp₁ : p ∈ P₁ then ψB (cB.quotMk (Term.var ⟨p, hp₁⟩))
    else if hp₂ : p ∈ P₂ then ψC (cC.quotMk (Term.var ⟨p, hp₂⟩))
    else d₀
  have hv₁ : v ∘ (Subtype.val : ↥P₁ → P) = ψB.toHom ∘ cB.quotMk ∘ Term.var := by
    ext ⟨p, hp₁⟩
    dsimp only [Function.comp_apply, v]
    split_ifs
    rfl
  have hv₂ : v ∘ (Subtype.val : ↥P₂ → P) = ψC ∘ cC.quotMk ∘ Term.var := by
    ext ⟨p, hp₂⟩
    dsimp only [Function.comp_apply, v]
    split_ifs with hp₁
    · let z : ↥S := ⟨p, hp₁, hp₂⟩
      have hcomm_z := DFunLike.congr_fun hcomm (cA.quotMk (Term.var z))
      exact hcomm_z
    · rfl
  have hreal₁ : ∀ ψ₁ : L.Term ↥P₁,
      (ψ₁.relabel Subtype.val).realize v = ψB (cB.quotMk ψ₁) := fun ψ₁ ↦ by
    rw [Term.realize_relabel, hv₁]
    change ψ₁.realize (ψB.toHom ∘ (cB.quotMk ∘ Term.var)) = ψB.toHom (cB.quotMk ψ₁)
    rw [HomClass.realize_term ψB.toHom, cB.realize_term_quotMk, Term.realize_var_id]
  have hreal₂ : ∀ ψ₂ : L.Term ↥P₂,
      (ψ₂.relabel Subtype.val).realize v = ψC (cC.quotMk ψ₂) := fun ψ₂ ↦ by
    rw [Term.realize_relabel, hv₂]
    change ψ₂.realize (ψC ∘ (cC.quotMk ∘ Term.var)) = ψC (cC.quotMk ψ₂)
    rw [HomClass.realize_term ψC, cC.realize_term_quotMk, Term.realize_var_id]
  have hv_sat : ∀ χ ∈ Φ ∪ Γ, SatisfiesDefEqs E (χ.realize v) := by
    rintro χ (hχΦ | hχΓ)
    · rw [← hΦ₁_img] at hχΦ
      rcases hχΦ with ⟨φ₁, hφ₁, rfl⟩
      rw [hreal₁]
      exact SatisfiesDefEqs.map ψB.toHom
        (satisfiesDefEqs_quotMk_of_mem_presentationCong (Or.inl hφ₁))
    · rw [← hΓ₂_img] at hχΓ
      rcases hχΓ with ⟨γ₂, hγ₂, rfl⟩
      rw [hreal₂]
      exact SatisfiesDefEqs.map ψC (satisfiesDefEqs_quotMk_of_mem_presentationCong hγ₂)
  have hα_satD : SatisfiesDefEqs E (α.realize v) :=
    varietyEntails_iff.mp ((hAlg.iff_varietyEntails (Φ ∪ Γ) α).mp hR) D hD_mod v hv_sat
  rw [← hα₁, hreal₁, satisfiesDefEqs_embedding_iff] at hα_satD
  have hVE₁ : VarietyEntails.{u, v, max u w} V E
      (Φ₁ ∪ (fun δ : L.Term ↥S ↦ δ.relabel incl₁) '' Δ_S) α₁ :=
    (varietyEntails_iff_satisfiesDefEqs_presentationQuotient V E _ α₁).mpr hα_satD
  have hVE_P :=
    (varietyEntails_relabel_injective_iff (g := (Subtype.val : ↥P₁ → P))
      Subtype.val_injective).mpr hVE₁
  let Δ₀ : Set (L.Term P) := (fun δ : L.Term ↥S ↦ δ.relabel Subtype.val) '' Δ_S
  have himg_union :
      (fun ψ : L.Term ↥P₁ ↦ ψ.relabel Subtype.val) ''
        (Φ₁ ∪ (fun δ : L.Term ↥S ↦ δ.relabel incl₁) '' Δ_S) = Φ ∪ Δ₀ := by
    rw [Set.image_union, hΦ₁_img, Set.image_image]
    simp only [relabel_comp_apply, hcomp₁]
    rfl
  rw [himg_union, hα₁] at hVE_P
  refine ⟨Δ₀, ?_, ?_, (hAlg.iff_varietyEntails (Φ ∪ Δ₀) α).mpr hVE_P⟩
  · intro p hp
    rcases Term.mem_setVars_iff.mp hp with ⟨_, ⟨δ, _, rfl⟩, hpδ⟩
    exact Term.vars_relabel_subtype_subset δ hpδ
  · rintro _ ⟨δ, hδ, rfl⟩
    exact hδ

/-- **Czelakowski's Interpolation Theorem (`TIP → HasNonemptySetMIP`)**: for any Blok–Pigozzi
algebraizable logic `R` over an equational variety `V`, if `Variety.algClass V` satisfies the
Transferable Injections Property (`HasTransferableInjectionsProperty`), then `R` satisfies
`HasNonemptySetMIP` (over any signature `L`, with or without constants). -/
theorem IsAlgebraizableWith.hasNonemptySetMIP_of_hasTransferableInjectionsProperty
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R)
    (hTIP : HasTransferableInjectionsProperty
      (PaperLib.FirstOrder.Language.Variety.algClass V :
        Set (Bundled.{max u w} L.Structure))) :
    HasNonemptySetMIP R := by
  rw [hasNonemptySetMIP_iff]
  intro Φ Γ α ⟨p₀, hp₀⟩ hR
  exact exists_setInterpolant_of_tip_aux hAlg hTIP ⟨Term.var ⟨p₀, hp₀⟩⟩ hR

/-- Over a signature with at least one constant symbol `[Nonempty L.Constants]`, if
`Variety.algClass V` satisfies `HasTransferableInjectionsProperty`, then any Blok–Pigozzi
algebraizable logic `R` over `V` satisfies unrestricted `HasSetMIP` (even when shared variable
sets are empty). -/
theorem IsAlgebraizableWith.hasSetMIP_of_hasTransferableInjectionsProperty [Nonempty L.Constants]
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R)
    (hTIP : HasTransferableInjectionsProperty
      (PaperLib.FirstOrder.Language.Variety.algClass V :
        Set (Bundled.{max u w} L.Structure))) :
    HasSetMIP R := by
  rw [hasSetMIP_iff]
  intro Φ Γ α hR
  exact exists_setInterpolant_of_tip_aux hAlg hTIP
    ⟨(Classical.arbitrary L.Constants :
      L.Term ↥(Term.setVars (insert α Φ) ∩ Term.setVars Γ))⟩ hR

/-- **Czelakowski's Interpolation Theorem (`TIP → MIP`)**: if `R` is Blok–Pigozzi algebraizable
over `V`, admits a conjunction schema `conj`, and `Variety.algClass V` satisfies
`HasTransferableInjectionsProperty`, then `R` satisfies Maehara interpolation `HasMIP`. -/
theorem IsAlgebraizableWith.hasMIP_of_hasTransferableInjectionsProperty
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R)
    {conj : L.Term (Fin 2)} (hConj : HasConjProp conj R)
    (hTIP : HasTransferableInjectionsProperty
      (PaperLib.FirstOrder.Language.Variety.algClass V :
        Set (Bundled.{max u w} L.Structure))) :
    HasMIP R :=
  (IsAlgebraizableWith.hasNonemptySetMIP_iff_hasMIP hAlg hConj).mp
    (IsAlgebraizableWith.hasNonemptySetMIP_of_hasTransferableInjectionsProperty hAlg hTIP)

/-- Under the hypotheses of `IsAlgebraizableWith.hasMIP_of_hasTransferableInjectionsProperty`, `R`
also satisfies the Deductive Interpolation Property `HasDIP`. -/
theorem IsAlgebraizableWith.hasDIP_of_hasTransferableInjectionsProperty
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R)
    {conj : L.Term (Fin 2)} (hConj : HasConjProp conj R)
    (hTIP : HasTransferableInjectionsProperty
      (PaperLib.FirstOrder.Language.Variety.algClass V :
        Set (Bundled.{max u w} L.Structure))) :
    HasDIP R :=
  (IsAlgebraizableWith.hasMIP_of_hasTransferableInjectionsProperty hAlg hConj hTIP).hasDIP

end TIPToMIP

/-! ### Direction 2: Maehara Interpolation Implies Transferable Injections (`MIP → TIP`) -/

section MIPToTIP

variable {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
  {E : Finset (L.Term Unit × L.Term Unit)} {P : Type (max u w)} [Infinite P]
  {R : SetFmlaRelation L P}

/-- **Czelakowski's Converse Theorem (`HasNonemptySetMIP → TIP`)**: over an algebraic signature `L`
and an infinite variable set `P : Type (max u w)`, if `R` is Blok–Pigozzi algebraizable over `V`
and satisfies `HasNonemptySetMIP`, then `Variety.algClass V` satisfies
`HasTransferableInjectionsProperty`. -/
theorem IsAlgebraizableWith.hasTransferableInjectionsProperty_of_hasNonemptySetMIP
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R)
    (hMIP : HasNonemptySetMIP R) :
    HasTransferableInjectionsProperty
      (PaperLib.FirstOrder.Language.Variety.algClass V :
        Set (Bundled.{max u w} L.Structure)) := by
  rw [hasTransferableInjectionsProperty_iff]
  intro A B C hA hB hC φB φC
  obtain ⟨_, ⟨a₀⟩⟩ :=
    PaperLib.FirstOrder.Language.Variety.mem_algClass_iff_models.mp hA
  obtain ⟨hB_mod, hB_ne⟩ :=
    PaperLib.FirstOrder.Language.Variety.mem_algClass_iff_models.mp hB
  obtain ⟨hC_mod, hC_ne⟩ :=
    PaperLib.FirstOrder.Language.Variety.mem_algClass_iff_models.mp hC
  let Z : Type (max u w) := B ⊕ A ⊕ C
  let inB : B → Z := Sum.inl
  let inA : A → Z := Sum.inr ∘ Sum.inl
  let inC : C → Z := Sum.inr ∘ Sum.inr
  let valB : Z → B := Sum.elim id (Sum.elim φB (fun _ ↦ φB a₀))
  let valC : Z → C := Sum.elim (fun _ ↦ φC a₀) (Sum.elim φC id)
  let Diag_left : Set (L.Term Z × L.Term Z) :=
    {p | ∃ t : L.Term B, p = (t.relabel inB, Term.var (inB (t.realize id)))} ∪
      {p | ∃ a : A, p = (Term.var (inA a), Term.var (inB (φB a)))}
  let Diag_right : Set (L.Term Z × L.Term Z) :=
    {p | ∃ t : L.Term C, p = (t.relabel inC, Term.var (inC (t.realize id)))} ∪
      {p | ∃ a : A, p = (Term.var (inA a), Term.var (inC (φC a)))}
  have hDiag_valB : ∀ p ∈ Diag_left, p.1.realize valB = p.2.realize valB := by
    rintro _ (⟨t, rfl⟩ | ⟨a, rfl⟩)
    · rw [Term.realize_relabel]
      rfl
    · rfl
  have hDiag_valC : ∀ p ∈ Diag_right, p.1.realize valC = p.2.realize valC := by
    rintro _ (⟨t, rfl⟩ | ⟨a, rfl⟩)
    · rw [Term.realize_relabel]
      rfl
    · rfl
  let θ : L.Congruence (L.Term Z) := presentationCong V E ∅ (Diag_left ∪ Diag_right)
  have hD_mod : V.Models θ.Quotient :=
    models_presentationQuotient V E ∅ (Diag_left ∪ Diag_right)
  have hD_ne : Nonempty θ.Quotient := ⟨θ.quotMk (Term.var (inA a₀))⟩
  let D : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) θ.Quotient
  have hD_mem : D ∈ PaperLib.FirstOrder.Language.Variety.algClass V :=
    PaperLib.FirstOrder.Language.Variety.mem_algClass_iff_models.mpr ⟨hD_mod, hD_ne⟩
  let ψB_hom : B →[L] θ.Quotient :=
    { toFun := fun b ↦ θ.quotMk (Term.var (inB b))
      map_fun' := fun f x ↦ by
        let t : L.Term B := Term.func f fun i ↦ Term.var (x i)
        have hmem : (t.relabel inB, Term.var (inB (t.realize id))) ∈ Diag_left ∪ Diag_right :=
          Or.inl (Or.inl ⟨t, rfl⟩)
        have heq := quotMk_eq_of_mem_presentationCong (V := V) (E := E) (Γ := ∅) hmem
        exact heq.symm.trans (θ.funMap_quotMk f fun i ↦ Term.var (inB (x i))).symm
      map_rel' := fun {_} r ↦ isEmptyElim r }
  let ψC : C →[L] θ.Quotient :=
    { toFun := fun c ↦ θ.quotMk (Term.var (inC c))
      map_fun' := fun f x ↦ by
        let t : L.Term C := Term.func f fun i ↦ Term.var (x i)
        have hmem : (t.relabel inC, Term.var (inC (t.realize id))) ∈ Diag_left ∪ Diag_right :=
          Or.inr (Or.inl ⟨t, rfl⟩)
        have heq := quotMk_eq_of_mem_presentationCong (V := V) (E := E) (Γ := ∅) hmem
        exact heq.symm.trans (θ.funMap_quotMk f fun i ↦ Term.var (inC (x i))).symm
      map_rel' := fun {_} r ↦ isEmptyElim r }
  have hcomm_hom : ψB_hom.comp φB = ψC.comp φC.toHom := by
    ext a
    have hL : θ.quotMk (Term.var (inA a)) = θ.quotMk (Term.var (inB (φB a))) :=
      quotMk_eq_of_mem_presentationCong (V := V) (E := E) (Γ := ∅) (S := Diag_left ∪ Diag_right)
        (p := (Term.var (inA a), Term.var (inB (φB a)))) (Or.inl (Or.inr ⟨a, rfl⟩))
    have hR : θ.quotMk (Term.var (inA a)) = θ.quotMk (Term.var (inC (φC a))) :=
      quotMk_eq_of_mem_presentationCong (V := V) (E := E) (Γ := ∅) (S := Diag_left ∪ Diag_right)
        (p := (Term.var (inA a), Term.var (inC (φC a)))) (Or.inr (Or.inr ⟨a, rfl⟩))
    exact hL.symm.trans hR
  have hψB_inj : Function.Injective ψB_hom := by
    intro b₁ b₂ hqb
    by_contra hne
    have hex_ξ₁ : ∃ ξ₁ ∈ Δ, (1 : Fin 2) ∈ ξ₁.vars := by
      have hnot : ¬ ∀ ξ ∈ Δ, SatisfiesDefEqs E (ξ.realize ![b₁, b₂]) :=
        fun hall ↦ hne ((hAlg.eq_iff_satisfiesDefEqs B hB_mod b₁ b₂).mpr hall)
      classical
      by_contra hno
      apply hnot
      intro ξ hξ
      have h1_not : (1 : Fin 2) ∉ ξ.vars := fun h1 ↦ hno ⟨ξ, hξ, h1⟩
      have heq_real : ξ.realize ![b₁, b₂] = ξ.realize ![b₁, b₁] := by
        refine Term.realize_congr_vars fun i hi ↦ ?_
        fin_cases i
        · rfl
        · exact absurd hi h1_not
      rw [heq_real]
      exact (hAlg.eq_iff_satisfiesDefEqs B hB_mod b₁ b₁).mp rfl ξ hξ
    obtain ⟨ξ₁, hξ₁, h1_ξ₁⟩ := hex_ξ₁
    let β₀ : L.Term Z := ξ₁.applyBin (Term.var (inA a₀)) (Term.var (inA a₀))
    have hinA_β₀ : inA a₀ ∈ β₀.vars := by
      dsimp only [β₀]
      simp only [Term.applyBin_def, Term.vars_subst, Set.mem_iUnion, exists_prop]
      exact ⟨1, h1_ξ₁, by simp⟩
    have hβ₀_vars : (β₀.vars : Set Z) ⊆ {inA a₀} := by
      refine (Term.vars_applyBin_subset ξ₁ _ _).trans ?_
      simp only [Term.vars_var, Set.union_self, Set.Subset.rfl]
    have hβ₀_sat : ∀ {M : Type (max u w)} [L.Structure M] [Nonempty M], V.Models M →
        ∀ u : Z → M, SatisfiesDefEqs E (β₀.realize u) := by
      intro M _ _ hM u
      rw [Term.realize_applyBin]
      exact (hAlg.eq_iff_satisfiesDefEqs M hM _ _).mp rfl ξ₁ hξ₁
    let Φ_left : Set (L.Term Z) :=
      {ψ | ∃ p ∈ Diag_left, ∃ ζ ∈ Δ, ψ = ζ.applyBin p.1 p.2}
    let Γ_right : Set (L.Term Z) :=
      {ψ | ∃ p ∈ Diag_right, ∃ ζ ∈ Δ, ψ = ζ.applyBin p.1 p.2}
    let Z_left : Set Z := Set.range inB ∪ Set.range inA
    let Z_right : Set Z := Set.range inA ∪ Set.range inC
    have hZ_inter : Z_left ∩ Z_right ⊆ Set.range inA := by
      rintro z ⟨(⟨b, rfl⟩ | ⟨a, rfl⟩), (⟨a', ha'⟩ | ⟨c, hc⟩)⟩
      · exact False.elim (Sum.inl_ne_inr ha'.symm)
      · exact False.elim (Sum.inl_ne_inr hc.symm)
      · exact ⟨a, rfl⟩
      · exact False.elim (Sum.inl_ne_inr (Sum.inr_injective hc).symm)
    have hΦ_vars : Term.setVars Φ_left ⊆ Z_left := by
      intro z hz
      rcases Term.mem_setVars_iff.mp hz with ⟨_, ⟨p, hp, ζ, _, rfl⟩, hzψ⟩
      rcases hp with ⟨t, rfl⟩ | ⟨a, rfl⟩
      · rcases Term.vars_applyBin_subset ζ _ _ hzψ with h₁ | h₂
        · rw [Term.vars_relabel] at h₁
          rcases h₁ with ⟨b, _, rfl⟩
          exact Or.inl ⟨b, rfl⟩
        · rw [Term.vars_var, Set.mem_singleton_iff] at h₂
          exact Or.inl ⟨t.realize id, h₂.symm⟩
      · rcases Term.vars_applyBin_subset ζ _ _ hzψ with h₁ | h₂
        · rw [Term.vars_var, Set.mem_singleton_iff] at h₁
          exact Or.inr ⟨a, h₁.symm⟩
        · rw [Term.vars_var, Set.mem_singleton_iff] at h₂
          exact Or.inl ⟨φB a, h₂.symm⟩
    have hΓ_vars : Term.setVars Γ_right ⊆ Z_right := by
      intro z hz
      rcases Term.mem_setVars_iff.mp hz with ⟨_, ⟨p, hp, ζ, _, rfl⟩, hzψ⟩
      rcases hp with ⟨t, rfl⟩ | ⟨a, rfl⟩
      · rcases Term.vars_applyBin_subset ζ _ _ hzψ with h₁ | h₂
        · rw [Term.vars_relabel] at h₁
          rcases h₁ with ⟨c, _, rfl⟩
          exact Or.inr ⟨c, rfl⟩
        · rw [Term.vars_var, Set.mem_singleton_iff] at h₂
          exact Or.inr ⟨t.realize id, h₂.symm⟩
      · rcases Term.vars_applyBin_subset ζ _ _ hzψ with h₁ | h₂
        · rw [Term.vars_var, Set.mem_singleton_iff] at h₁
          exact Or.inl ⟨a, h₁.symm⟩
        · rw [Term.vars_var, Set.mem_singleton_iff] at h₂
          exact Or.inr ⟨φC a, h₂.symm⟩
    let c_fmla : L.Congruence (L.Term Z) := presentationCong V E (Φ_left ∪ Γ_right) ∅
    have hc_mod : V.Models c_fmla.Quotient := models_presentationQuotient V E (Φ_left ∪ Γ_right) ∅
    have hc_ne : Nonempty c_fmla.Quotient := ⟨c_fmla.quotMk (Term.var (inA a₀))⟩
    have hθ_le : θ ≤ c_fmla := by
      rw [← c_fmla.ker_quotMk, presentationCong_le_ker_iff hc_mod ∅ (Diag_left ∪ Diag_right)]
      refine ⟨fun _ hp ↦ False.elim hp, fun p hp ↦ ?_⟩
      rw [hAlg.eq_iff_satisfiesDefEqs c_fmla.Quotient hc_mod]
      intro ζ hζ
      have htup : ![c_fmla.quotMk p.1, c_fmla.quotMk p.2] = c_fmla.quotMk ∘ ![p.1, p.2] := by
        ext i; fin_cases i <;> rfl
      rw [htup, c_fmla.realize_term_quotMk, Term.realize_term_eq_subst, ← Term.applyBin_def]
      refine satisfiesDefEqs_quotMk_of_mem_presentationCong ?_
      rcases hp with hpL | hpR
      · exact Or.inl ⟨p, hpL, ζ, hζ, rfl⟩
      · exact Or.inr ⟨p, hpR, ζ, hζ, rfl⟩
    have hc_b₁b₂ : c_fmla.quotMk (Term.var (inB b₁)) = c_fmla.quotMk (Term.var (inB b₂)) :=
      c_fmla.quotMk_eq_iff.mpr (hθ_le (θ.quotMk_eq_iff.mp hqb))
    have hall_ξ : ∀ ξ ∈ Δ, SatisfiesDefEqs E (ξ.realize ![b₁, b₂]) := by
      intro ξ hξ
      let α_Z : L.Term Z := ξ.applyBin (Term.var (inB b₁)) (Term.var (inB b₂))
      have hα_satQ : SatisfiesDefEqs E (c_fmla.quotMk α_Z) := by
        have hsat := (hAlg.eq_iff_satisfiesDefEqs c_fmla.Quotient hc_mod _ _).mp hc_b₁b₂ ξ hξ
        have htup : ![c_fmla.quotMk (Term.var (inB b₁)), c_fmla.quotMk (Term.var (inB b₂))] =
            c_fmla.quotMk ∘ ![Term.var (inB b₁), Term.var (inB b₂)] := by
          ext i; fin_cases i <;> rfl
        rwa [htup, c_fmla.realize_term_quotMk, Term.realize_term_eq_subst,
          ← Term.applyBin_def] at hsat
      have hVE_inf : VarietyEntails.{u, v, max u w} V E (Φ_left ∪ Γ_right) α_Z :=
        (varietyEntails_iff_satisfiesDefEqs_presentationQuotient V E _ α_Z).mpr hα_satQ
      obtain ⟨Θ₀, hΘ₀_sub, hVE_fin⟩ := IsSetFmlaLogic.finitary hVE_inf
      classical
      let Φ₀ : Set (L.Term Z) := insert β₀ {ψ ∈ (↑Θ₀ : Set (L.Term Z)) | ψ ∈ Φ_left}
      let Γ₀ : Set (L.Term Z) := insert β₀ {ψ ∈ (↑Θ₀ : Set (L.Term Z)) | ψ ∈ Γ_right}
      have hΦ₀_fin : Φ₀.Finite := (Θ₀.finite_toSet.sep _).insert β₀
      have hΓ₀_fin : Γ₀.Finite := (Θ₀.finite_toSet.sep _).insert β₀
      have hVE₀ : VarietyEntails.{u, v, max u w} V E (Φ₀ ∪ Γ₀) α_Z := by
        refine VarietyEntails.mono hVE_fin fun ψ hψ ↦ ?_
        rcases hΘ₀_sub hψ with hL | hR
        · exact Or.inl (Set.mem_insert_of_mem β₀ ⟨hψ, hL⟩)
        · exact Or.inr (Set.mem_insert_of_mem β₀ ⟨hψ, hR⟩)
      have hα_vars : (α_Z.vars : Set Z) ⊆ Z_left := by
        refine (Term.vars_applyBin_subset ξ _ _).trans ?_
        rintro z (hz₁ | hz₂)
        · rw [Term.vars_var, Set.mem_singleton_iff] at hz₁
          exact Or.inl ⟨b₁, hz₁.symm⟩
        · rw [Term.vars_var, Set.mem_singleton_iff] at hz₂
          exact Or.inl ⟨b₂, hz₂.symm⟩
      have hΦ₀_vars : Term.setVars (insert α_Z Φ₀) ⊆ Z_left := by
        rw [Term.setVars_insert, Term.setVars_insert]
        refine Set.union_subset hα_vars (Set.union_subset ?_ ?_)
        · exact hβ₀_vars.trans (Set.singleton_subset_iff.mpr (Or.inr ⟨a₀, rfl⟩))
        · exact (Term.setVars_mono fun ψ h ↦ (h : ψ ∈ ↑Θ₀ ∧ ψ ∈ Φ_left).2).trans hΦ_vars
      have hΓ₀_vars : Term.setVars Γ₀ ⊆ Z_right := by
        rw [Term.setVars_insert]
        refine Set.union_subset ?_ ?_
        · exact hβ₀_vars.trans (Set.singleton_subset_iff.mpr (Or.inl ⟨a₀, rfl⟩))
        · exact (Term.setVars_mono fun ψ h ↦ (h : ψ ∈ ↑Θ₀ ∧ ψ ∈ Γ_right).2).trans hΓ_vars
      let U : Set Z := Term.setVars (insert α_Z Φ₀) ∪ Term.setVars Γ₀
      have hU_fin : U.Finite :=
        (Term.finite_setVars_of_finite (hΦ₀_fin.insert α_Z)).union
          (Term.finite_setVars_of_finite hΓ₀_fin)
      have hinA_U : inA a₀ ∈ U :=
        Or.inr (Term.mem_setVars_iff.mpr ⟨β₀, Set.mem_insert β₀ _, hinA_β₀⟩)
      let _ : Finite ↥U := hU_fin.to_subtype
      let _ : Fintype ↥U := Fintype.ofFinite ↥U
      let emb : ↥U ↪ P :=
        (Fintype.equivFin ↥U).toEmbedding.trans
          (Fin.valEmbedding.trans (Infinite.natEmbedding P))
      obtain ⟨α_U, hα_U⟩ := Term.exists_term_of_vars_subset (S := U)
        ((Term.vars_subset_setVars (Set.mem_insert α_Z Φ₀)).trans Set.subset_union_left)
      let β_U : L.Term ↥U :=
        ξ₁.applyBin (Term.var ⟨inA a₀, hinA_U⟩) (Term.var ⟨inA a₀, hinA_U⟩)
      have hβ_U : β_U.relabel Subtype.val = β₀ := by
        rw [relabel_applyBin]
        rfl
      let Φ_U : Set (L.Term ↥U) := {ψ : L.Term ↥U | ψ.relabel Subtype.val ∈ Φ₀}
      let Γ_U : Set (L.Term ↥U) := {ψ : L.Term ↥U | ψ.relabel Subtype.val ∈ Γ₀}
      have hΦ_U_img : (fun ψ : L.Term ↥U ↦ ψ.relabel Subtype.val) '' Φ_U = Φ₀ := by
        refine image_relabel_preimage_eq ?_
        rw [Subtype.range_coe]
        exact (Term.setVars_mono (Set.subset_insert α_Z Φ₀)).trans Set.subset_union_left
      have hΓ_U_img : (fun ψ : L.Term ↥U ↦ ψ.relabel Subtype.val) '' Γ_U = Γ₀ := by
        refine image_relabel_preimage_eq ?_
        rw [Subtype.range_coe]
        exact Set.subset_union_right
      have hVE_U : VarietyEntails.{u, v, max u w} V E (Φ_U ∪ Γ_U) α_U := by
        rw [← varietyEntails_relabel_injective_iff (g := (Subtype.val : ↥U → Z))
          Subtype.val_injective, Set.image_union, hΦ_U_img, hΓ_U_img, hα_U]
        exact hVE₀
      let Φ_P : Set (L.Term P) := (fun ψ : L.Term ↥U ↦ ψ.relabel emb) '' Φ_U
      let Γ_P : Set (L.Term P) := (fun ψ : L.Term ↥U ↦ ψ.relabel emb) '' Γ_U
      let α_P : L.Term P := α_U.relabel emb
      have hR_P : R (Φ_P ∪ Γ_P) α_P := by
        rw [hAlg.iff_varietyEntails, ← Set.image_union,
          varietyEntails_relabel_injective_iff emb.injective]
        exact hVE_U
      have hp₀_βU : (⟨inA a₀, hinA_U⟩ : ↥U) ∈ β_U.vars := by
        dsimp only [β_U]
        simp only [Term.applyBin_def, Term.vars_subst, Set.mem_iUnion, exists_prop]
        exact ⟨1, h1_ξ₁, by simp⟩
      have hβP_vars : emb ⟨inA a₀, hinA_U⟩ ∈ (β_U.relabel emb).vars := by
        rw [Term.vars_relabel]
        exact ⟨⟨inA a₀, hinA_U⟩, hp₀_βU, rfl⟩
      have hβU_Φ : β_U ∈ Φ_U := by
        change β_U.relabel Subtype.val ∈ Φ₀
        rw [hβ_U]
        exact Set.mem_insert β₀ _
      have hβU_Γ : β_U ∈ Γ_U := by
        change β_U.relabel Subtype.val ∈ Γ₀
        rw [hβ_U]
        exact Set.mem_insert β₀ _
      have hne_P : (Term.setVars (insert α_P Φ_P) ∩ Term.setVars Γ_P).Nonempty :=
        ⟨emb ⟨inA a₀, hinA_U⟩,
          Term.mem_setVars_iff.mpr ⟨β_U.relabel emb,
            Set.mem_insert_of_mem α_P ⟨β_U, hβU_Φ, rfl⟩, hβP_vars⟩,
          Term.mem_setVars_iff.mpr ⟨β_U.relabel emb, ⟨β_U, hβU_Γ, rfl⟩, hβP_vars⟩⟩
      obtain ⟨Δ_P, hΔP_vars, hΔP_Γ, hΔP_α⟩ :=
        hasNonemptySetMIP_iff.mp hMIP Φ_P Γ_P α_P hne_P hR_P
      let A_U : Set A := {a : A | inA a ∈ U}
      let liftAU : ↥A_U → ↥U := fun a ↦ ⟨inA a.1, a.2⟩
      let jA : ↥A_U → P := emb ∘ liftAU
      have hΔP_range : Term.setVars Δ_P ⊆ Set.range jA := by
        intro p hp
        obtain ⟨hpL, hpR⟩ := hΔP_vars hp
        have himgL : Term.setVars (insert α_P Φ_P) =
            emb '' Term.setVars (insert α_U Φ_U) := by
          rw [← Set.image_insert_eq, Term.setVars_image_relabel]
        have himgR : Term.setVars Γ_P = emb '' Term.setVars Γ_U :=
          Term.setVars_image_relabel Γ_U emb
        rw [himgL] at hpL
        rw [himgR] at hpR
        rcases hpL with ⟨u₁, hu₁, rfl⟩
        rcases hpR with ⟨u₂, hu₂, heq_emb⟩
        obtain rfl : u₁ = u₂ := emb.injective heq_emb.symm
        have hu_left : u₁.1 ∈ Z_left := by
          refine hΦ₀_vars ?_
          rw [← hΦ_U_img, ← hα_U, ← Set.image_insert_eq, Term.setVars_image_relabel]
          exact ⟨u₁, hu₁, rfl⟩
        have hu_right : u₁.1 ∈ Z_right := by
          refine hΓ₀_vars ?_
          rw [← hΓ_U_img, Term.setVars_image_relabel]
          exact ⟨u₁, hu₂, rfl⟩
        obtain ⟨a, ha_eq⟩ := hZ_inter ⟨hu_left, hu_right⟩
        have haU : a ∈ A_U := by
          change inA a ∈ U
          rw [ha_eq]
          exact u₁.2
        refine ⟨⟨a, haU⟩, ?_⟩
        change emb ⟨inA a, haU⟩ = emb u₁
        exact congrArg emb (Subtype.ext ha_eq)
      let Δ_AU : Set (L.Term ↥A_U) := {η : L.Term ↥A_U | η.relabel jA ∈ Δ_P}
      have hΔ_AU_img : (fun η : L.Term ↥A_U ↦ η.relabel jA) '' Δ_AU = Δ_P :=
        image_relabel_preimage_eq hΔP_range
      have hΓU_satC : ∀ ψ_U ∈ Γ_U, SatisfiesDefEqs E (ψ_U.realize (valC ∘ Subtype.val)) := by
        intro ψ_U hψ_U
        rw [← Term.realize_relabel]
        rcases (hψ_U : ψ_U.relabel Subtype.val ∈ Γ₀) with hβ | ⟨_, p, hp, ζ, hζ, hEq⟩
        · rw [hβ]
          exact hβ₀_sat hC_mod valC
        · rw [hEq, Term.realize_applyBin, hDiag_valC p hp]
          exact (hAlg.eq_iff_satisfiesDefEqs C hC_mod _ _).mp rfl ζ hζ
      have hΔ_AU_satA : ∀ η ∈ Δ_AU, SatisfiesDefEqs E (η.realize Subtype.val) := by
        intro η hη
        have hVE_η : VarietyEntails.{u, v, max u w} V E Γ_P (η.relabel jA) :=
          (hAlg.iff_varietyEntails Γ_P _).mp (hΔP_Γ _ hη)
        have hjA_relabel : η.relabel jA = (η.relabel liftAU).relabel emb :=
          (relabel_comp_apply liftAU emb η).symm
        rw [hjA_relabel, varietyEntails_relabel_injective_iff emb.injective] at hVE_η
        have hsatC := varietyEntails_iff.mp hVE_η C hC_mod (valC ∘ Subtype.val) hΓU_satC
        rw [Term.realize_relabel] at hsatC
        have hcompC : (valC ∘ Subtype.val) ∘ liftAU = φC.toHom ∘ Subtype.val := rfl
        rw [hcompC, HomClass.realize_term φC.toHom] at hsatC
        exact (satisfiesDefEqs_embedding_iff φC _).mp hsatC
      have hΦU_satB : ∀ ψ_U ∈ Φ_U, SatisfiesDefEqs E (ψ_U.realize (valB ∘ Subtype.val)) := by
        intro ψ_U hψ_U
        rw [← Term.realize_relabel]
        rcases (hψ_U : ψ_U.relabel Subtype.val ∈ Φ₀) with hβ | ⟨_, p, hp, ζ, hζ, hEq⟩
        · rw [hβ]
          exact hβ₀_sat hB_mod valB
        · rw [hEq, Term.realize_applyBin, hDiag_valB p hp]
          exact (hAlg.eq_iff_satisfiesDefEqs B hB_mod _ _).mp rfl ζ hζ
      have hVE_αP : VarietyEntails.{u, v, max u w} V E (Φ_P ∪ Δ_P) α_P :=
        (hAlg.iff_varietyEntails (Φ_P ∪ Δ_P) α_P).mp hΔP_α
      have hΔP_emb : Δ_P = (fun ψ : L.Term ↥U ↦ ψ.relabel emb) ''
          ((fun η : L.Term ↥A_U ↦ η.relabel liftAU) '' Δ_AU) := by
        rw [Set.image_image, ← hΔ_AU_img]
        refine Set.image_congr' fun η ↦ ?_
        exact (relabel_comp_apply liftAU emb η).symm
      rw [hΔP_emb, ← Set.image_union,
        varietyEntails_relabel_injective_iff emb.injective] at hVE_αP
      have hsat_αB := varietyEntails_iff.mp hVE_αP B hB_mod (valB ∘ Subtype.val) (by
        rintro ψ_U (hL | ⟨η, hη, rfl⟩)
        · exact hΦU_satB ψ_U hL
        · rw [Term.realize_relabel]
          have hcompB : (valB ∘ Subtype.val) ∘ liftAU = φB ∘ Subtype.val := rfl
          rw [hcompB, HomClass.realize_term φB]
          exact SatisfiesDefEqs.map φB (hΔ_AU_satA η hη))
      rw [← Term.realize_relabel, hα_U, Term.realize_applyBin] at hsat_αB
      exact hsat_αB
    exact hne ((hAlg.eq_iff_satisfiesDefEqs B hB_mod b₁ b₂).mpr hall_ξ)
  exact ⟨D, hD_mem, Embedding.ofInjective hψB_inj, ψC, hcomm_hom⟩

/-- **Czelakowski's Converse Theorem (`MIP → TIP`)**: over an algebraic signature `L` and an
infinite variable set `P : Type (max u w)`, if `R` is Blok–Pigozzi algebraizable over `V` and
satisfies Maehara interpolation `HasMIP`, then `Variety.algClass V` satisfies
`HasTransferableInjectionsProperty`. -/
theorem IsAlgebraizableWith.hasTransferableInjectionsProperty_of_hasMIP
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R)
    (hMIP : HasMIP R) :
    HasTransferableInjectionsProperty
      (PaperLib.FirstOrder.Language.Variety.algClass V :
        Set (Bundled.{max u w} L.Structure)) :=
  IsAlgebraizableWith.hasTransferableInjectionsProperty_of_hasNonemptySetMIP hAlg
    (HasMIP.hasNonemptySetMIP hMIP)

end MIPToTIP

/-! ### Combined Czelakowski Equivalence, Bacsich Bridge, and Universe-`0` Specializations -/

section CombinedEquivalence

variable {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
  {E : Finset (L.Term Unit × L.Term Unit)} {P : Type (max u w)} [Infinite P]
  {R : SetFmlaRelation L P}

/-- **Czelakowski's Set-Conclusion Maehara Interpolation Equivalence (Nonempty Overlap)**: over an
algebraic signature `L` and an infinite variable set `P : Type (max u w)`, a Blok–Pigozzi
algebraizable logic `R` over `V` satisfies `HasNonemptySetMIP` if and only if `Variety.algClass V`
satisfies `HasTransferableInjectionsProperty` (with no conjunction requirement). -/
theorem IsAlgebraizableWith.hasNonemptySetMIP_iff_hasTransferableInjectionsProperty
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R) :
    HasNonemptySetMIP R ↔
      HasTransferableInjectionsProperty
        (PaperLib.FirstOrder.Language.Variety.algClass V :
          Set (Bundled.{max u w} L.Structure)) :=
  ⟨IsAlgebraizableWith.hasTransferableInjectionsProperty_of_hasNonemptySetMIP hAlg,
    IsAlgebraizableWith.hasNonemptySetMIP_of_hasTransferableInjectionsProperty hAlg⟩

/-- **Czelakowski's Unrestricted Set-Conclusion Maehara Interpolation Equivalence**: over an
algebraic signature `L` with `[Nonempty L.Constants]` and `[Infinite P]`, a Blok–Pigozzi
algebraizable logic `R` over `V` satisfies `HasSetMIP` if and only if `Variety.algClass V`
satisfies `HasTransferableInjectionsProperty`. -/
theorem IsAlgebraizableWith.hasSetMIP_iff_hasTransferableInjectionsProperty [Nonempty L.Constants]
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R) :
    HasSetMIP R ↔
      HasTransferableInjectionsProperty
        (PaperLib.FirstOrder.Language.Variety.algClass V :
          Set (Bundled.{max u w} L.Structure)) :=
  ⟨fun h ↦
      IsAlgebraizableWith.hasTransferableInjectionsProperty_of_hasNonemptySetMIP hAlg
        (HasSetMIP.hasNonemptySetMIP h),
    IsAlgebraizableWith.hasSetMIP_of_hasTransferableInjectionsProperty hAlg⟩

/-- **Czelakowski's Maehara Interpolation Equivalence Theorem**: over an algebraic signature `L`
and an infinite variable set `P : Type (max u w)`, a Blok–Pigozzi algebraizable consequence
relation `R` admitting a conjunction schema `conj` satisfies Maehara interpolation `HasMIP` if and
only if its equivalent variety `Variety.algClass V` satisfies
`HasTransferableInjectionsProperty`. -/
theorem IsAlgebraizableWith.hasMIP_iff_hasTransferableInjectionsProperty
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R)
    {conj : L.Term (Fin 2)} (hConj : HasConjProp conj R) :
    HasMIP R ↔
      HasTransferableInjectionsProperty
        (PaperLib.FirstOrder.Language.Variety.algClass V :
          Set (Bundled.{max u w} L.Structure)) :=
  ⟨IsAlgebraizableWith.hasTransferableInjectionsProperty_of_hasMIP hAlg,
    IsAlgebraizableWith.hasMIP_of_hasTransferableInjectionsProperty hAlg hConj⟩

/-- **Czelakowski–Bacsich Equivalence Theorem**: over an algebraic signature `L` and `[Infinite P]`,
a Blok–Pigozzi algebraizable consequence relation `R` admitting a conjunction schema `conj`
satisfies `HasMIP` if and only if `Variety.algClass V` satisfies both `HasClassCEP` and
`HasAmalgamationProperty`. -/
theorem IsAlgebraizableWith.hasMIP_iff_cep_and_ap
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R)
    {conj : L.Term (Fin 2)} (hConj : HasConjProp conj R) :
    HasMIP R ↔
      HasClassCEP
          (PaperLib.FirstOrder.Language.Variety.algClass V :
            Set (Bundled.{max u w} L.Structure)) ∧
        HasAmalgamationProperty
          (PaperLib.FirstOrder.Language.Variety.algClass V :
            Set (Bundled.{max u w} L.Structure)) :=
  (IsAlgebraizableWith.hasMIP_iff_hasTransferableInjectionsProperty hAlg hConj).trans
    (PaperLib.FirstOrder.Language.Variety.hasTransferableInjectionsProperty_algClass_iff_cep_and_ap
      V)

end CombinedEquivalence

section UniverseZeroSpecializations

variable {L : Language.{0, v}} {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
  {E : Finset (L.Term Unit × L.Term Unit)} {P : Type w} {R : SetFmlaRelation L P}

/-- Universe-`0` signature specialization of `TIP → MIP` for `L : Language.{0, v}` and arbitrary
variable type `P : Type w`. -/
theorem IsAlgebraizableWith.hasMIP_of_hasTransferableInjectionsProperty₀
    (hAlg : IsAlgebraizableWith.{0, v, w} V Δ E R)
    {conj : L.Term (Fin 2)} (hConj : HasConjProp conj R)
    (hTIP : HasTransferableInjectionsProperty
      (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure))) :
    HasMIP R :=
  IsAlgebraizableWith.hasMIP_of_hasTransferableInjectionsProperty.{0, v, w} hAlg hConj hTIP

/-- Universe-`0` signature specialization of `MIP → TIP` for `L : Language.{0, v}` and infinite
`P : Type w`. -/
theorem IsAlgebraizableWith.hasTransferableInjectionsProperty_of_hasMIP₀ [L.IsAlgebraic]
    [Infinite P] (hAlg : IsAlgebraizableWith.{0, v, w} V Δ E R) (hMIP : HasMIP R) :
    HasTransferableInjectionsProperty
      (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)) :=
  IsAlgebraizableWith.hasTransferableInjectionsProperty_of_hasMIP.{0, v, w} hAlg hMIP

/-- Universe-`0` signature specialization of Czelakowski's Maehara Interpolation Equivalence for
`L : Language.{0, v}` and infinite `P : Type w`. -/
theorem IsAlgebraizableWith.hasMIP_iff_hasTransferableInjectionsProperty₀ [L.IsAlgebraic]
    [Infinite P] (hAlg : IsAlgebraizableWith.{0, v, w} V Δ E R)
    {conj : L.Term (Fin 2)} (hConj : HasConjProp conj R) :
    HasMIP R ↔
      HasTransferableInjectionsProperty
        (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)) :=
  IsAlgebraizableWith.hasMIP_iff_hasTransferableInjectionsProperty.{0, v, w} hAlg hConj

/-- Universe-`0` signature specialization of the Czelakowski–Bacsich equivalence (`MIP ↔ CEP ∧ AP`)
for `L : Language.{0, v}` and infinite `P : Type w`. -/
theorem IsAlgebraizableWith.hasMIP_iff_cep_and_ap₀ [L.IsAlgebraic] [Infinite P]
    (hAlg : IsAlgebraizableWith.{0, v, w} V Δ E R)
    {conj : L.Term (Fin 2)} (hConj : HasConjProp conj R) :
    HasMIP R ↔
      HasClassCEP
          (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)) ∧
        HasAmalgamationProperty
          (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)) :=
  IsAlgebraizableWith.hasMIP_iff_cep_and_ap.{0, v, w} hAlg hConj

end UniverseZeroSpecializations

/-! ### Benchmark Application: Implicative Meet-Semilattices (`impSemilatticeVariety`) -/

section ImpSemilatticeBenchmark

/-- The signature `impSemilatticeLang` of implicative meet-semilattices is algebraic (has no
relation symbols). -/
instance instIsAlgebraicImpSemilatticeLang : impSemilatticeLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The signature `impSemilatticeLang` has a constant symbol (`top`). -/
instance instNonemptyImpSemilatticeConstants : Nonempty impSemilatticeLang.Constants :=
  ⟨ImpSemilatticeConst.top⟩

private abbrev islTop {M : Type*} [impSemilatticeLang.Structure M] : M :=
  Structure.funMap (L := impSemilatticeLang) (n := 0) .top finZeroElim

private abbrev islMeet {M : Type*} [impSemilatticeLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := impSemilatticeLang) (n := 2) .meet ![x, y]

private abbrev islImp {M : Type*} [impSemilatticeLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := impSemilatticeLang) (n := 2) .imp ![x, y]

private theorem isl_ax {M : Type w} [impSemilatticeLang.Structure M]
    (hM : impSemilatticeVariety.Models M) (ax : ImpSemilatticeAxiom) :
    SatisfiesEquation M ax.toFinEquation.2.1 ax.toFinEquation.2.2 :=
  hM ax.toFinEquation ⟨ax, rfl⟩

private theorem isl_realize_top {α M : Type*} [impSemilatticeLang.Structure M] (v : α → M) :
    (islTopTerm : impSemilatticeLang.Term α).realize v = islTop := by
  change (Term.func (L := impSemilatticeLang) (l := 0)
    ImpSemilatticeConst.top finZeroElim).realize v = _
  rw [Term.realize_func]
  exact congrArg _ (Subsingleton.elim _ _)

private theorem isl_realize_meet {α M : Type*} [impSemilatticeLang.Structure M]
    (s t : impSemilatticeLang.Term α) (v : α → M) :
    (islMeetTerm s t).realize v = islMeet (s.realize v) (t.realize v) := by
  change (Term.func ImpSemilatticeBinOp.meet ![s, t]).realize v = _
  rw [Term.realize_func]
  refine congrArg _ (funext fun i ↦ ?_)
  fin_cases i <;> rfl

private theorem isl_realize_imp {α M : Type*} [impSemilatticeLang.Structure M]
    (s t : impSemilatticeLang.Term α) (v : α → M) :
    (islImpTerm s t).realize v = islImp (s.realize v) (t.realize v) := by
  change (Term.func ImpSemilatticeBinOp.imp ![s, t]).realize v = _
  rw [Term.realize_func]
  refine congrArg _ (funext fun i ↦ ?_)
  fin_cases i <;> rfl

private theorem isl_laws {M : Type w} [impSemilatticeLang.Structure M]
    (hM : impSemilatticeVariety.Models M) :
    (∀ x y z : M, islMeet (islMeet x y) z = islMeet x (islMeet y z)) ∧
    (∀ x y : M, islMeet x y = islMeet y x) ∧
    (∀ x : M, islImp x x = islTop) ∧
    (∀ x y : M, islMeet x (islImp x y) = islMeet x y) ∧
    (∀ x y : M, islMeet y (islImp x y) = y) ∧
    (∀ x y z : M, islImp x (islMeet y z) = islMeet (islImp x y) (islImp x z)) := by
  refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · have h := satisfiesEquation_iff.mp (isl_ax hM .meetAssoc) ![x, y, z]
    change (islMeetTerm (islMeetTerm (Term.var 0) (Term.var 1)) (Term.var 2)).realize ![x, y, z] =
      (islMeetTerm (Term.var 0) (islMeetTerm (Term.var 1) (Term.var 2))).realize ![x, y, z] at h
    simpa only [isl_realize_meet, Term.realize_var, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons] using h
  · have h := satisfiesEquation_iff.mp (isl_ax hM .meetComm) ![x, y]
    change (islMeetTerm (Term.var 0) (Term.var 1)).realize ![x, y] =
      (islMeetTerm (Term.var 1) (Term.var 0)).realize ![x, y] at h
    simpa only [isl_realize_meet, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      using h
  · have h := satisfiesEquation_iff.mp (isl_ax hM .impRefl) ![x]
    change (islImpTerm (Term.var 0) (Term.var 0)).realize ![x] = islTopTerm.realize ![x] at h
    simpa only [isl_realize_imp, isl_realize_top, Term.realize_var, Matrix.cons_val_zero] using h
  · have h := satisfiesEquation_iff.mp (isl_ax hM .meetImpEq) ![x, y]
    change (islMeetTerm (Term.var 0) (islImpTerm (Term.var 0) (Term.var 1))).realize ![x, y] =
      (islMeetTerm (Term.var 0) (Term.var 1)).realize ![x, y] at h
    simpa only [isl_realize_meet, isl_realize_imp, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h
  · have h := satisfiesEquation_iff.mp (isl_ax hM .meetImpAbsorb) ![x, y]
    change (islMeetTerm (Term.var 1) (islImpTerm (Term.var 0) (Term.var 1))).realize ![x, y] =
      (Term.var 1 : impSemilatticeLang.Term (Fin 2)).realize ![x, y] at h
    simpa only [isl_realize_meet, isl_realize_imp, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h
  · have h := satisfiesEquation_iff.mp (isl_ax hM .impMeetDistrib) ![x, y, z]
    change (islImpTerm (Term.var 0) (islMeetTerm (Term.var 1) (Term.var 2))).realize ![x, y, z] =
      (islMeetTerm (islImpTerm (Term.var 0) (Term.var 1))
        (islImpTerm (Term.var 0) (Term.var 2))).realize ![x, y, z] at h
    simpa only [isl_realize_imp, isl_realize_meet, Term.realize_var, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons] using h

/-- **Nemitz's Congruence Extension Theorem for Implicative Meet-Semilattices**: the variety
`Variety.algClass impSemilatticeVariety` satisfies `HasClassCEP` in every carrier universe `w`
(via relative filter-meet congruences `e a ∧ b₁ = e a ∧ b₂` for `θ a ⊤`). -/
theorem hasClassCEP_impSemilattice :
    HasClassCEP
      (PaperLib.FirstOrder.Language.Variety.algClass impSemilatticeVariety :
        Set (Bundled.{w} impSemilatticeLang.Structure)) := by
  rw [hasClassCEP_iff]
  intro A B hA hB e θ
  obtain ⟨assocA, commA, reflA, mpA, absA, _⟩ :=
    isl_laws (PaperLib.FirstOrder.Language.Variety.mem_algClass_iff_models.mp hA).1
  obtain ⟨assocB, commB, reflB, mpB, absB, distB⟩ :=
    isl_laws (PaperLib.FirstOrder.Language.Variety.mem_algClass_iff_models.mp hB).1
  have he_meet : ∀ x y : A, e (islMeet x y) = islMeet (e x) (e y) := fun x y ↦ by
    refine (e.map_fun' (n := 2) ImpSemilatticeBinOp.meet ![x, y]).trans ?_
    refine congrArg
      (Structure.funMap (L := impSemilatticeLang) (n := 2) ImpSemilatticeBinOp.meet) ?_
    ext i
    fin_cases i <;> rfl
  have topA_meet : ∀ x : A, islMeet x islTop = x := fun x ↦ reflA x ▸ absA x x
  have topB_meet : ∀ x : B, islMeet x islTop = x := fun x ↦ reflB x ▸ absB x x
  have θ_meet_top : ∀ {a₁ a₂ : A}, θ a₁ islTop → θ a₂ islTop → θ (islMeet a₁ a₂) islTop := by
    intro a₁ a₂ h₁ h₂
    have hm : θ (islMeet a₁ a₂) (islMeet islTop islTop) :=
      θ.fun_equiv (n := 2) .meet fun i ↦ by fin_cases i <;> assumption
    rwa [topA_meet islTop] at hm
  have meet_swap4 : ∀ c d x y : B,
      islMeet (islMeet c d) (islMeet x y) = islMeet (islMeet c x) (islMeet d y) := fun c d x y ↦ by
    rw [assocB c d (islMeet x y), ← assocB d x y, commB d x, assocB x d y,
      ← assocB c x (islMeet d y)]
  have residB : ∀ w x z : B,
      islMeet (islMeet w x) z = islMeet w x → islMeet w (islImp x z) = w := by
    intro w x z hwxz
    have h1 : islImp x (islMeet (islMeet w x) z) = islImp x w := by
      rw [hwxz, distB, reflB, topB_meet]
    rw [distB, distB, reflB, topB_meet] at h1
    calc
      islMeet w (islImp x z) = islMeet (islMeet w (islImp x w)) (islImp x z) := by rw [absB x w]
      _ = islMeet w (islMeet (islImp x w) (islImp x z)) := assocB _ _ _
      _ = islMeet w (islImp x w) := by rw [h1]
      _ = w := absB x w
  have imp_congr_meet : ∀ c x₁ y₁ x₂ y₂ : B,
      islMeet c x₁ = islMeet c y₁ → islMeet c x₂ = islMeet c y₂ →
      islMeet c (islImp x₁ x₂) = islMeet c (islImp y₁ y₂) := by
    intro c x₁ y₁ x₂ y₂ h₁ h₂
    have hle : ∀ u v z₁ z₂ : B, islMeet c u = islMeet c v → islMeet c z₁ = islMeet c z₂ →
        islMeet (islMeet c (islImp u z₁)) (islImp v z₂) = islMeet c (islImp u z₁) := by
      intro u v z₁ z₂ huv hz
      apply residB
      calc
        islMeet (islMeet (islMeet c (islImp u z₁)) v) z₂
            = islMeet (islImp u z₁) (islMeet (islMeet c v) z₂) := by
              rw [commB c (islImp u z₁), assocB, assocB, ← assocB c v z₂]
        _ = islMeet (islImp u z₁) (islMeet u (islMeet c z₁)) := by
              rw [← huv, commB c u, assocB, ← hz]
        _ = islMeet c (islMeet (islMeet u (islImp u z₁)) z₁) := by
              rw [← assocB u c z₁, commB u c, assocB c u z₁, ← assocB (islImp u z₁) c _,
                commB (islImp u z₁) c, assocB, ← assocB (islImp u z₁) u z₁,
                commB (islImp u z₁) u]
        _ = islMeet c (islMeet u (islImp u z₁)) := by
              rw [mpB u z₁, assocB u z₁ z₁, ← mpB z₁ z₁, reflB z₁, topB_meet, ← mpB u z₁]
        _ = islMeet (islMeet c (islImp u z₁)) v := by
              rw [← assocB c u _, huv, assocB c v _, commB v (islImp u z₁), ← assocB]
    have hLR := hle x₁ y₁ x₂ y₂ h₁ h₂
    have hRL := hle y₁ x₁ y₂ x₂ h₁.symm h₂.symm
    calc
      islMeet c (islImp x₁ x₂) = islMeet (islMeet c (islImp x₁ x₂)) (islImp y₁ y₂) := hLR.symm
      _ = islMeet (islMeet c (islImp y₁ y₂)) (islImp x₁ x₂) := by
            rw [assocB, commB (islImp x₁ x₂) (islImp y₁ y₂), ← assocB]
      _ = islMeet c (islImp y₁ y₂) := hRL
  have fin2_eq : ∀ z : Fin 2 → B, z = ![z 0, z 1] := fun z ↦ funext fun i ↦ by fin_cases i <;> rfl
  let Φ : impSemilatticeLang.Congruence B :=
    { toSetoid :=
        { r := fun b₁ b₂ ↦ ∃ a : A, θ a islTop ∧ islMeet (e a) b₁ = islMeet (e a) b₂
          iseqv :=
            { refl := fun _ ↦ ⟨islTop, θ.refl islTop, rfl⟩
              symm := fun ⟨a, ha, hab⟩ ↦ ⟨a, ha, hab.symm⟩
              trans := fun {b₁ b₂ b₃} ⟨a₁, h₁, hab₁⟩ ⟨a₂, h₂, hab₂⟩ ↦
                ⟨islMeet a₁ a₂, θ_meet_top h₁ h₂, by
                  calc
                    islMeet (e (islMeet a₁ a₂)) b₁
                        = islMeet (e a₂) (islMeet (e a₁) b₁) := by
                          rw [he_meet, commB (e a₁) (e a₂), assocB]
                    _ = islMeet (e a₁) (islMeet (e a₂) b₂) := by
                          rw [hab₁, ← assocB, commB (e a₂) (e a₁), assocB]
                    _ = islMeet (e (islMeet a₁ a₂)) b₃ := by
                          rw [hab₂, ← assocB, ← he_meet]⟩ } }
      fun_equiv' := fun {n} f {x y} hxy ↦ by
        match n, f with
        | 0, .top =>
          exact ⟨islTop, θ.refl islTop, by rw [Subsingleton.elim x y]⟩
        | 2, .meet =>
          obtain ⟨a₀, ha₀, h₀⟩ := hxy 0
          obtain ⟨a₁, ha₁, h₁⟩ := hxy 1
          refine ⟨islMeet a₀ a₁, θ_meet_top ha₀ ha₁, ?_⟩
          rw [fin2_eq x, fin2_eq y]
          change islMeet (e (islMeet a₀ a₁)) (islMeet (x 0) (x 1)) =
            islMeet (e (islMeet a₀ a₁)) (islMeet (y 0) (y 1))
          rw [he_meet, meet_swap4, h₀, h₁, ← meet_swap4]
        | 2, .imp =>
          obtain ⟨a₀, ha₀, h₀⟩ := hxy 0
          obtain ⟨a₁, ha₁, h₁⟩ := hxy 1
          let a := islMeet a₀ a₁
          have hc₀ : islMeet (e a) (x 0) = islMeet (e a) (y 0) := by
            dsimp only [a]
            rw [he_meet, commB (e a₀) (e a₁), assocB, h₀, ← assocB, commB (e a₁) (e a₀)]
          have hc₁ : islMeet (e a) (x 1) = islMeet (e a) (y 1) := by
            dsimp only [a]
            rw [he_meet, assocB, h₁, ← assocB]
          refine ⟨a, θ_meet_top ha₀ ha₁, ?_⟩
          rw [fin2_eq x, fin2_eq y]
          exact imp_congr_meet (e a) (x 0) (y 0) (x 1) (y 1) hc₀ hc₁ }
  refine ⟨Φ, Congruence.ext fun u v ↦ ?_⟩
  change (∃ a : A, θ a islTop ∧ islMeet (e a) (e u) = islMeet (e a) (e v)) ↔ θ u v
  constructor
  · rintro ⟨a, ha, heq⟩
    have hauv : islMeet a u = islMeet a v :=
      e.injective ((he_meet a u).trans (heq.trans (he_meet a v).symm))
    have hθ_top_meet : ∀ w : A, θ (islMeet a w) w := fun w ↦ by
      have hm : θ (islMeet a w) (islMeet islTop w) :=
        θ.fun_equiv (n := 2) .meet fun i ↦ by fin_cases i; exacts [ha, θ.refl w]
      rwa [commA islTop w, topA_meet w] at hm
    exact θ.trans (θ.symm (hθ_top_meet u)) (hauv ▸ hθ_top_meet v)
  · intro huv
    let a : A := islMeet (islImp u v) (islImp v u)
    have h_imp_top : ∀ {x y : A}, θ x y → θ (islImp x y) islTop := fun {x y} hxy ↦ by
      rw [← reflA x]
      exact θ.fun_equiv (n := 2) .imp fun i ↦ by fin_cases i; exacts [θ.refl x, θ.symm hxy]
    refine ⟨a, θ_meet_top (h_imp_top huv) (h_imp_top (θ.symm huv)), ?_⟩
    rw [← he_meet, ← he_meet]
    refine congrArg e ?_
    have h_meet_uv : ∀ x y : A,
        islMeet (islMeet (islImp x y) (islImp y x)) x = islMeet x y := fun x y ↦ by
      rw [commA (islImp x y) (islImp y x), assocA, commA (islImp x y) x, mpA x y, ← assocA,
        commA (islImp y x) x, absA y x]
    calc
      islMeet a u = islMeet u v := h_meet_uv u v
      _ = islMeet v u := commA u v
      _ = islMeet (islMeet (islImp v u) (islImp u v)) v := (h_meet_uv v u).symm
      _ = islMeet a v := by dsimp only [a]; rw [commA (islImp v u) (islImp u v)]

/-- Concrete instantiation of Czelakowski's Maehara Interpolation Equivalence on
`impSemilatticeEntails P` for any infinite variable type `P : Type w`. -/
theorem hasMIP_impSemilattice_iff_tip (P : Type w) [Infinite P] :
    HasMIP (impSemilatticeEntails P) ↔
      HasTransferableInjectionsProperty
        (PaperLib.FirstOrder.Language.Variety.algClass impSemilatticeVariety :
          Set (Bundled.{w} impSemilatticeLang.Structure)) :=
  IsAlgebraizableWith.hasMIP_iff_hasTransferableInjectionsProperty₀
    (isAlgebraizableWith_impSemilattice P) (hasConjProp_impSemilattice P)

/-- Concrete instantiation of Czelakowski's Unrestricted Set-Conclusion Maehara Interpolation
Equivalence on `impSemilatticeEntails P` for any infinite variable type `P : Type w`. -/
theorem hasSetMIP_impSemilattice_iff_tip (P : Type w) [Infinite P] :
    HasSetMIP (impSemilatticeEntails P) ↔
      HasTransferableInjectionsProperty
        (PaperLib.FirstOrder.Language.Variety.algClass impSemilatticeVariety :
          Set (Bundled.{w} impSemilatticeLang.Structure)) :=
  IsAlgebraizableWith.hasSetMIP_iff_hasTransferableInjectionsProperty.{0, 0, w}
    (isAlgebraizableWith_impSemilattice P)

/-- Combining Czelakowski's Equivalence, Bacsich's Equivalence, and Nemitz's Congruence Extension
Theorem reduces `HasMIP (impSemilatticeEntails P)` directly to `HasAmalgamationProperty` on
`Variety.algClass impSemilatticeVariety`. -/
theorem hasMIP_impSemilattice_iff_ap (P : Type w) [Infinite P] :
    HasMIP (impSemilatticeEntails P) ↔
      HasAmalgamationProperty
        (PaperLib.FirstOrder.Language.Variety.algClass impSemilatticeVariety :
          Set (Bundled.{w} impSemilatticeLang.Structure)) := by
  rw [IsAlgebraizableWith.hasMIP_iff_cep_and_ap₀ (isAlgebraizableWith_impSemilattice P)
      (hasConjProp_impSemilattice P),
    and_iff_right hasClassCEP_impSemilattice]

end ImpSemilatticeBenchmark

end PaperLib.MatrixLogic
