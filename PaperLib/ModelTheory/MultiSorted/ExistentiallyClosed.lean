module

public import PaperLib.ModelTheory.MultiSorted.ModelCompleteness

import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation
import PaperLib.ModelTheory.MultiSorted.SandwichStep

/-!
# Existentially Closed Multi-Sorted Structures and Uniqueness of Model Companions

This module formalizes existentially closed models (`MSTheory.IsExistentiallyClosed`) and model
companions (`MSTheory.IsModelCompanion`) for multi-sorted first-order theories over an arbitrary
sort type `S : Type w` (allowing empty sort carriers unconditionally), establishes the equivalence
between quantifier-free tuple existential reflection and general existential formula reflection
(`MSTheory.isExistentiallyClosed_iff_exists_qf`), lifts existential bounded-formula reflection to
arbitrary carrier universes (`MSTheory.IsExistentiallyClosed.realize_of_isExistential`), proves
that models of model-complete theories are existentially closed
(`MSTheory.IsModelComplete.isExistentiallyClosed`), and proves uniqueness of the model companion up
to semantic equivalence (`MSTheory.IsModelCompanion.semanticallyEquivalent`).

## Main declarations

- `FirstOrder.MSLanguage.MSTheory.IsExistentiallyClosed`,
  `FirstOrder.MSLanguage.MSTheory.isExistentiallyClosed_iff_exists_qf`,
  `FirstOrder.MSLanguage.MSTheory.IsExistentiallyClosed.realize_of_isExistential`: existentially
  closed models of a multi-sorted theory, equivalence with quantifier-free tuple realization
  reflection, and universe-polymorphic existential bounded-formula reflection.
- `FirstOrder.MSLanguage.MSTheory.IsModelComplete.isExistentiallyClosed`,
  `FirstOrder.MSLanguage.MSTheory.SemanticallyEquivalent.isExistentiallyClosed_iff`,
  `FirstOrder.MSLanguage.Equiv.isExistentiallyClosed_iff`: existential closedness of models of
  model-complete theories and invariance under semantic equivalence and `L`-isomorphism.
- `FirstOrder.MSLanguage.MSTheory.IsModelCompanion`,
  `FirstOrder.MSLanguage.MSTheory.IsModelCompanion.isModelComplete`,
  `FirstOrder.MSLanguage.MSTheory.IsModelComplete.isModelCompanion_self`,
  `FirstOrder.MSLanguage.MSTheory.IsModelCompanion.congr`: model companions of multi-sorted
  theories and congruence under semantic equivalence.
- `FirstOrder.MSLanguage.models_of_mutual_embed_of_isModelComplete`,
  `FirstOrder.MSLanguage.MSTheory.IsModelCompanion.semanticallyEquivalent`: intertwined
  back-and-forth `ℕ`-chain transfer and uniqueness of the model companion up to semantic
  equivalence.
-/

@[expose] public section


section ExistentiallyClosed

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ w₂ z₁

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

private def liftQFClauseEx {α : S → Type z₁} {Γ' : List S} (s₀ : S)
    (p : Σ Θ : List S, { φ : L.MSBoundedFormula α (Θ ++ (s₀ :: Γ')) // φ.IsQF }) :
    Σ Θ : List S, { φ : L.MSBoundedFormula α (Θ ++ Γ') // φ.IsQF } :=
  let g : ∀ ⦃r⦄, α r ⊕ BVar (p.1 ++ (s₀ :: Γ')) r → α r ⊕ BVar ((p.1 ++ [s₀]) ++ Γ') r :=
    fun ⦃r⦄ x ↦ x.elim Sum.inl fun u ↦
      match BVar.splitAppend (Δ₁ := p.1) (Δ₂ := s₀ :: Γ') u with
      | Sum.inl u₁ => Sum.inr (BVar.inlAppend (BVar.inlAppend u₁))
      | Sum.inr w =>
        match r, w with
        | _, .zero => Sum.inr (BVar.inlAppend (BVar.inrAppend p.1 .zero))
        | _, .succ z => Sum.inr (BVar.inrAppend (p.1 ++ [s₀]) z)
  ⟨p.1 ++ [s₀], ⟨p.2.1.mapVars g, p.2.2.mapVars g⟩⟩

private lemma realize_liftQFClauseEx_iff {M : S → Type*} [L.MSStructure M]
    {α : S → Type z₁} {Γ' : List S} (s₀ : S)
    (p : Σ Θ : List S, { φ : L.MSBoundedFormula α (Θ ++ (s₀ :: Γ')) // φ.IsQF })
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ' s → M s) :
    ((liftQFClauseEx s₀ p).2.1.exs (liftQFClauseEx s₀ p).1).Realize v xs ↔
      ∃ a : M s₀, (p.2.1.exs p.1).Realize v (BVar.cons a xs) := by
  rcases p with ⟨Θ, ⟨φ, hq⟩⟩
  dsimp only [liftQFClauseEx]
  rw [MSBoundedFormula.realize_exs]
  refine ⟨fun ⟨ys', hφ_map⟩ ↦ ?_, fun ⟨a, hex_ys⟩ ↦ ?_⟩
  · rw [MSBoundedFormula.realize_mapVars] at hφ_map
    let ys : ∀ s, BVar Θ s → M s := fun s u ↦ ys' s (BVar.inlAppend u)
    let a : M s₀ := ys' s₀ (BVar.inrAppend Θ .zero)
    refine ⟨a, (MSBoundedFormula.realize_exs _ _ _ _).mpr
      ⟨ys, Eq.mp (congrArg₂ φ.Realize rfl ?_) hφ_map⟩⟩
    funext r u
    rcases BVar.splitAppend_cases u with ⟨u₁, rfl, hu⟩ | ⟨u₂, rfl, hu⟩
    · simp [hu, ys]
    · cases u₂ with
      | zero => simp [hu, a]
      | succ z => simp [hu]
  · rw [MSBoundedFormula.realize_exs] at hex_ys
    obtain ⟨ys, hφ_real⟩ := hex_ys
    let aVal : ∀ s, BVar [s₀] s → M s := fun _ u ↦ match u with | .zero => a
    refine ⟨BVar.appendVals ys aVal, ?_⟩
    rw [MSBoundedFormula.realize_mapVars]
    refine Eq.mp (congrArg₂ φ.Realize rfl ?_) hφ_real
    funext r u
    rcases BVar.splitAppend_cases u with ⟨u₁, rfl, hu⟩ | ⟨u₂, rfl, hu⟩
    · simp [hu]
    · cases u₂ with
      | zero => simp [hu, aVal]
      | succ z => simp [hu]

private def pairQFClauseInf {α : S → Type z₁} {Γ' : List S}
    (pq : (Σ Θ : List S, { φ : L.MSBoundedFormula α (Θ ++ Γ') // φ.IsQF }) ×
          (Σ Θ : List S, { φ : L.MSBoundedFormula α (Θ ++ Γ') // φ.IsQF })) :
    Σ Θ : List S, { φ : L.MSBoundedFormula α (Θ ++ Γ') // φ.IsQF } :=
  let Θ₁ := pq.1.1
  let Θ₂ := pq.2.1
  let g₁ : ∀ ⦃s⦄, α s ⊕ BVar (Θ₁ ++ Γ') s → α s ⊕ BVar ((Θ₁ ++ Θ₂) ++ Γ') s :=
    fun ⦃_⦄ x ↦ x.elim Sum.inl fun u ↦ (BVar.splitAppend u).elim
      (fun u₁ ↦ Sum.inr (BVar.inlAppend (BVar.inlAppend u₁)))
      (fun w ↦ Sum.inr (BVar.inrAppend (Θ₁ ++ Θ₂) w))
  let g₂ : ∀ ⦃s⦄, α s ⊕ BVar (Θ₂ ++ Γ') s → α s ⊕ BVar ((Θ₁ ++ Θ₂) ++ Γ') s :=
    fun ⦃_⦄ x ↦ x.elim Sum.inl fun u ↦ (BVar.splitAppend u).elim
      (fun u₂ ↦ Sum.inr (BVar.inlAppend (BVar.inrAppend Θ₁ u₂)))
      (fun w ↦ Sum.inr (BVar.inrAppend (Θ₁ ++ Θ₂) w))
  ⟨Θ₁ ++ Θ₂, ⟨(pq.1.2.1.mapVars g₁) ⊓ (pq.2.2.1.mapVars g₂), by
    simp only [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_inf, Bool.and_eq_true]
    exact ⟨pq.1.2.2.mapVars g₁, pq.2.2.2.mapVars g₂⟩⟩⟩

private lemma realize_pairQFClauseInf_iff {M : S → Type*} [L.MSStructure M]
    {α : S → Type z₁} {Γ' : List S}
    (p₁ p₂ : Σ Θ : List S, { φ : L.MSBoundedFormula α (Θ ++ Γ') // φ.IsQF })
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ' s → M s) :
    ((pairQFClauseInf (p₁, p₂)).2.1.exs (pairQFClauseInf (p₁, p₂)).1).Realize v xs ↔
      (p₁.2.1.exs p₁.1).Realize v xs ∧ (p₂.2.1.exs p₂.1).Realize v xs := by
  rcases p₁ with ⟨Θ₁, ⟨φ₁, hq₁⟩⟩
  rcases p₂ with ⟨Θ₂, ⟨φ₂, hq₂⟩⟩
  dsimp only [pairQFClauseInf]
  rw [MSBoundedFormula.realize_exs, MSBoundedFormula.realize_exs, MSBoundedFormula.realize_exs]
  refine ⟨fun ⟨ys, hr⟩ ↦ ?_, fun ⟨⟨ys₁, hr₁⟩, ⟨ys₂, hr₂⟩⟩ ↦ ?_⟩
  · rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_mapVars,
      MSBoundedFormula.realize_mapVars] at hr
    let ys₁ : ∀ s, BVar Θ₁ s → M s := fun s u ↦ ys s (BVar.inlAppend u)
    let ys₂ : ∀ s, BVar Θ₂ s → M s := fun s u ↦ ys s (BVar.inrAppend Θ₁ u)
    refine ⟨⟨ys₁, Eq.mp (congrArg₂ φ₁.Realize rfl ?_) hr.1⟩,
      ⟨ys₂, Eq.mp (congrArg₂ φ₂.Realize rfl ?_) hr.2⟩⟩
    · funext r u
      rcases BVar.splitAppend_cases u with ⟨u₁, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;> simp [hu, ys₁]
    · funext r u
      rcases BVar.splitAppend_cases u with ⟨u₂, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;> simp [hu, ys₂]
  · refine ⟨BVar.appendVals ys₁ ys₂, ?_⟩
    rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_mapVars,
      MSBoundedFormula.realize_mapVars]
    refine ⟨Eq.mp (congrArg₂ φ₁.Realize rfl ?_) hr₁, Eq.mp (congrArg₂ φ₂.Realize rfl ?_) hr₂⟩
    · funext r u
      rcases BVar.splitAppend_cases u with ⟨u₁, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;> simp [hu]
    · funext r u
      rcases BVar.splitAppend_cases u with ⟨u₂, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;> simp [hu]

/-- Every existential bounded formula is logically equivalent (modulo `∅`, hence across all
structures and empty sorts) to a finite disjunction of quantifier-free tuple existential
formulas. -/
private lemma exists_qf_clauses_of_isExistential {α : S → Type z₁} {Γ : List S}
    {ψ : L.MSBoundedFormula α Γ} (hψ : ψ.IsExistential) :
    ∃ l : List (Σ Θ : List S, { φ : L.MSBoundedFormula α (Θ ++ Γ) // φ.IsQF }),
      (∅ : L.MSTheory) ⊨ᵇ (ψ ⇔ MSBoundedFormula.listSup (l.map fun p ↦ p.2.1.exs p.1)) := by
  induction hψ with
  | @of_isQF Γ' χ hq =>
    refine ⟨[⟨[], ⟨χ, hq⟩⟩], fun M instM _ v xs ↦ ?_⟩
    let _ := instM
    rw [MSBoundedFormula.realize_iff, MSBoundedFormula.realize_listSup]
    simp only [List.map, List.mem_singleton, exists_eq_left]; rfl
  | bot =>
    refine ⟨[], fun M instM _ _ _ ↦ ?_⟩
    let _ := instM
    rw [MSBoundedFormula.realize_iff, MSBoundedFormula.realize_listSup]; simp
  | top =>
    refine ⟨[⟨[], ⟨⊤, MSBoundedFormula.isQFBool_top⟩⟩], fun M instM _ _ _ ↦ ?_⟩
    let _ := instM
    rw [MSBoundedFormula.realize_iff, MSBoundedFormula.realize_listSup]
    simp only [List.map, List.mem_singleton, exists_eq_left]; rfl
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨l₁, heq₁⟩ := ih₁; obtain ⟨l₂, heq₂⟩ := ih₂
    refine ⟨l₁ ++ l₂, fun M instM hM v xs ↦ ?_⟩
    let _ := instM
    rw [MSBoundedFormula.realize_iff, MSBoundedFormula.realize_sup,
      MSBoundedFormula.realize_iff.mp (heq₁ M hM v xs),
      MSBoundedFormula.realize_iff.mp (heq₂ M hM v xs),
      MSBoundedFormula.realize_listSup, MSBoundedFormula.realize_listSup,
      MSBoundedFormula.realize_listSup, List.map_append]
    simp only [List.mem_append]
    exact ⟨fun h ↦ h.elim (fun ⟨f, hf, hr⟩ ↦ ⟨f, Or.inl hf, hr⟩)
      (fun ⟨f, hf, hr⟩ ↦ ⟨f, Or.inr hf, hr⟩),
      fun ⟨f, hf, hr⟩ ↦ hf.elim (fun h1 ↦ Or.inl ⟨f, h1, hr⟩) (fun h2 ↦ Or.inr ⟨f, h2, hr⟩)⟩
  | @ex Γ' s₀ θ _ ih =>
    obtain ⟨l, heq⟩ := ih
    refine ⟨l.map (liftQFClauseEx s₀), fun M instM hM v xs ↦ ?_⟩
    let _ := instM
    rw [MSBoundedFormula.realize_iff, MSBoundedFormula.realize_ex,
      MSBoundedFormula.realize_listSup]
    simp only [List.mem_map, exists_exists_and_eq_and, realize_liftQFClauseEx_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨p, hp_mem, a, hr⟩ ↦ ?_⟩
    · have ha' := (MSBoundedFormula.realize_iff.mp (heq M hM v (BVar.cons a xs))).mp ha
      rw [MSBoundedFormula.realize_listSup] at ha'
      simp only [List.mem_map, exists_exists_and_eq_and] at ha'
      obtain ⟨p, hp_mem, hr⟩ := ha'
      exact ⟨p, hp_mem, a, hr⟩
    · refine ⟨a, (MSBoundedFormula.realize_iff.mp (heq M hM v (BVar.cons a xs))).mpr ?_⟩
      rw [MSBoundedFormula.realize_listSup]
      simp only [List.mem_map, exists_exists_and_eq_and]
      exact ⟨p, hp_mem, hr⟩
  | @inf Γ' _ _ _ _ ih₁ ih₂ =>
    obtain ⟨l₁, heq₁⟩ := ih₁; obtain ⟨l₂, heq₂⟩ := ih₂
    refine ⟨(l₁.product l₂).map pairQFClauseInf, fun M instM hM v xs ↦ ?_⟩
    let _ := instM
    rw [MSBoundedFormula.realize_iff, MSBoundedFormula.realize_inf,
      MSBoundedFormula.realize_iff.mp (heq₁ M hM v xs),
      MSBoundedFormula.realize_iff.mp (heq₂ M hM v xs),
      MSBoundedFormula.realize_listSup, MSBoundedFormula.realize_listSup,
      MSBoundedFormula.realize_listSup]
    simp only [List.mem_map, exists_exists_and_eq_and]
    refine ⟨fun ⟨⟨p₁, hp₁, hr₁⟩, ⟨p₂, hp₂, hr₂⟩⟩ ↦
        ⟨(p₁, p₂), List.mem_product.mpr ⟨hp₁, hp₂⟩,
          (realize_pairQFClauseInf_iff p₁ p₂ v xs).mpr ⟨hr₁, hr₂⟩⟩,
      fun ⟨⟨p₁, p₂⟩, hprod, hr⟩ ↦ ?_⟩
    rcases List.mem_product.mp hprod with ⟨hp₁, hp₂⟩
    rcases (realize_pairQFClauseInf_iff p₁ p₂ v xs).mp hr with ⟨hr₁, hr₂⟩
    exact ⟨⟨p₁, hp₁, hr₁⟩, ⟨p₂, hp₂, hr₂⟩⟩

/-- A multi-sorted `L`-structure `M : S → Type w₁` is *existentially closed* in the class of models
of `T : L.MSTheory` (`T.IsExistentiallyClosed M`) if `M ⊨ T` and every `L`-embedding `f : M ↪[L] N`
into a model `N : S → Type (max u v w w₁)` of `T` reflects existential formulas with parameters in
`M` (hence across models `N` in every universe by Downward Löwenheim-Skolem). -/
def MSTheory.IsExistentiallyClosed (T : L.MSTheory) (M : S → Type w₁) [L.MSStructure M] : Prop :=
  M ⊨ T ∧
    ∀ (N : S → Type (max u v w w₁)) [L.MSStructure N],
      N ⊨ T → ∀ (f : M ↪[L] N) {Δ : List S} (ψ : L.MSFormula (BVar Δ)),
        ψ.IsExistential → ∀ v : (∀ s, BVar Δ s → M s),
          ψ.Realize (fun s u ↦ f s (v s u)) → ψ.Realize v

/-- Definitional unfolding of `MSTheory.IsExistentiallyClosed`. -/
lemma MSTheory.isExistentiallyClosed_def (T : L.MSTheory)
    (M : S → Type w₁) [L.MSStructure M] :
    T.IsExistentiallyClosed M =
      (M ⊨ T ∧
        ∀ (N : S → Type (max u v w w₁)) [L.MSStructure N],
          N ⊨ T → ∀ (f : M ↪[L] N) {Δ : List S} (ψ : L.MSFormula (BVar Δ)),
            ψ.IsExistential → ∀ v : (∀ s, BVar Δ s → M s),
              ψ.Realize (fun s u ↦ f s (v s u)) → ψ.Realize v) := rfl

/-- Characterization of `MSTheory.IsExistentiallyClosed` via existential formula reflection. -/
@[grind =] lemma MSTheory.isExistentiallyClosed_iff {T : L.MSTheory}
    {M : S → Type w₁} [L.MSStructure M] :
    T.IsExistentiallyClosed M ↔
      M ⊨ T ∧
        ∀ (N : S → Type (max u v w w₁)) [L.MSStructure N],
          N ⊨ T → ∀ (f : M ↪[L] N) {Δ : List S} (ψ : L.MSFormula (BVar Δ)),
            ψ.IsExistential → ∀ v : (∀ s, BVar Δ s → M s),
              ψ.Realize (fun s u ↦ f s (v s u)) → ψ.Realize v := Iff.rfl

/-- Every existentially closed structure for `T` is a model of `T`. -/
theorem MSTheory.IsExistentiallyClosed.models {T : L.MSTheory}
    {M : S → Type w₁} [L.MSStructure M] (hEC : T.IsExistentiallyClosed M) : M ⊨ T :=
  hEC.1

/-- Existential formula reflection for an existentially closed model `M : S → Type w₁` along any
`L`-embedding into a model `N : S → Type (max u v w w₁)` of `T`. -/
theorem MSTheory.IsExistentiallyClosed.realize_formula_of_isExistential {T : L.MSTheory}
    {M : S → Type w₁} [L.MSStructure M] (hEC : T.IsExistentiallyClosed M)
    (N : S → Type (max u v w w₁)) [L.MSStructure N] (hN : N ⊨ T) (f : M ↪[L] N)
    {Δ : List S} (ψ : L.MSFormula (BVar Δ)) (hψ : ψ.IsExistential)
    (v : ∀ s, BVar Δ s → M s) (hreal : ψ.Realize (fun s u ↦ f s (v s u))) :
    ψ.Realize v :=
  hEC.2 N hN f ψ hψ v hreal

/-- Equivalence between `MSTheory.IsExistentiallyClosed` (reflection of all `IsExistential`
formulas) and reflection of tuple realizations of quantifier-free bounded formulas. -/
theorem MSTheory.isExistentiallyClosed_iff_exists_qf {T : L.MSTheory}
    {M : S → Type w₁} [L.MSStructure M] :
    T.IsExistentiallyClosed M ↔
      M ⊨ T ∧
        ∀ (N : S → Type (max u v w w₁)) [L.MSStructure N],
          N ⊨ T → ∀ (f : M ↪[L] N) {Δ Γ : List S} (φ : L.MSBoundedFormula (BVar Δ) Γ),
            φ.IsQF → ∀ v : (∀ s, BVar Δ s → M s),
              (∃ ys : (∀ s, BVar Γ s → N s),
                φ.Realize (fun s u ↦ f s (v s u)) (fun ⦃s⦄ u ↦ ys s u)) →
              ∃ ys : (∀ s, BVar Γ s → M s), φ.Realize v (fun ⦃s⦄ u ↦ ys s u) := by
  refine and_congr_right fun _ ↦ ⟨fun hrefl N _ hN f Δ Γ φ hq v ⟨ysN, hN_φ⟩ ↦ ?_,
    fun hqf N _ hN f Δ ψ hψ v hN_ψ ↦ ?_⟩
  · let g : ∀ ⦃s⦄, BVar Δ s ⊕ BVar Γ s → BVar Δ s ⊕ BVar (Γ ++ []) s :=
      fun ⦃_⦄ x ↦ x.map id BVar.inlAppend
    let φ' : L.MSBoundedFormula (BVar Δ) (Γ ++ []) := φ.mapVars g
    have hex_E : (φ'.exs Γ).IsExistential :=
      MSBoundedFormula.IsExistential.exs Γ (.of_isQF (hq.mapVars g))
    have hN_ex : MSFormula.Realize (M := N) (φ'.exs Γ) (fun s u ↦ f s (v s u)) := by
      rw [MSFormula.realize_iff, MSBoundedFormula.realize_exs]
      refine ⟨ysN, ?_⟩
      dsimp only [φ', g]; rw [MSBoundedFormula.realize_mapVars]
      exact Eq.mp (congrArg₂ φ.Realize rfl (funext fun _ ↦ funext fun _ ↦ by simp)) hN_φ
    have hM_ex := hrefl N hN f (φ'.exs Γ) hex_E v hN_ex
    rw [MSFormula.realize_iff, MSBoundedFormula.realize_exs] at hM_ex
    obtain ⟨ysM, hM_φ'⟩ := hM_ex
    dsimp only [φ', g] at hM_φ'; rw [MSBoundedFormula.realize_mapVars] at hM_φ'
    exact ⟨ysM, Eq.mp (congrArg₂ φ.Realize rfl (funext fun _ ↦ funext fun _ ↦ by simp)) hM_φ'⟩
  · obtain ⟨l, hl⟩ := exists_qf_clauses_of_isExistential hψ
    have hN_eq := MSBoundedFormula.realize_iff.mp
      (MSTheory.ModelsBoundedFormula.realize hl N (fun _ h ↦ False.elim h)
        (fun s u ↦ f s (v s u)) BVar.elimNil)
    have hM_eq := MSBoundedFormula.realize_iff.mp
      (MSTheory.ModelsBoundedFormula.realize hl M (fun _ h ↦ False.elim h) v BVar.elimNil)
    rw [MSFormula.realize_iff, hN_eq, MSBoundedFormula.realize_listSup] at hN_ψ
    simp only [List.mem_map, exists_exists_and_eq_and] at hN_ψ
    obtain ⟨⟨Θ, ⟨φ, hq⟩⟩, hp_mem, hN_exs⟩ := hN_ψ
    rw [MSBoundedFormula.realize_exs] at hN_exs
    obtain ⟨ysN, hN_φ⟩ := hN_exs
    let g_un : ∀ ⦃s⦄, BVar Δ s ⊕ BVar (Θ ++ []) s → BVar Δ s ⊕ BVar Θ s :=
      fun ⦃_⦄ x ↦ x.elim Sum.inl fun u ↦
        match BVar.splitAppend (Δ₁ := Θ) (Δ₂ := []) u with
        | Sum.inl u₁ => Sum.inr u₁
        | Sum.inr w => nomatch w
    let φ₀ : L.MSBoundedFormula (BVar Δ) Θ := φ.mapVars g_un
    have hN_φ₀ : φ₀.Realize (fun s u ↦ f s (v s u)) (fun ⦃s⦄ u ↦ ysN s u) := by
      dsimp only [φ₀, g_un]; rw [MSBoundedFormula.realize_mapVars]
      refine Eq.mp (congrArg₂ φ.Realize rfl ?_) hN_φ
      funext r u
      rcases BVar.splitAppend_cases (Δ₁ := Θ) (Δ₂ := []) u with ⟨u₁, rfl, hu⟩ | ⟨w, _, _⟩
      · simp [hu]
      · cases w
    obtain ⟨ysM, hM_φ₀⟩ := hqf N hN f φ₀ (hq.mapVars g_un) v ⟨ysN, hN_φ₀⟩
    rw [MSFormula.realize_iff, hM_eq, MSBoundedFormula.realize_listSup]
    simp only [List.mem_map, exists_exists_and_eq_and]
    refine ⟨⟨Θ, ⟨φ, hq⟩⟩, hp_mem, ?_⟩
    rw [MSBoundedFormula.realize_exs]
    refine ⟨ysM, ?_⟩
    dsimp only [φ₀, g_un] at hM_φ₀; rw [MSBoundedFormula.realize_mapVars] at hM_φ₀
    refine Eq.mp (congrArg₂ φ.Realize rfl ?_) hM_φ₀
    funext r u
    rcases BVar.splitAppend_cases (Δ₁ := Θ) (Δ₂ := []) u with ⟨u₁, rfl, hu⟩ | ⟨w, _, _⟩
    · simp [hu]
    · cases w

/-- Universe-polymorphic existential bounded-formula reflection for an existentially closed model
`M : S → Type w₁` along any `L`-embedding `f : M ↪[L] N` into a model `N : S → Type w₂` of `T`. -/
theorem MSTheory.IsExistentiallyClosed.realize_of_isExistential {T : L.MSTheory}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (hEC : T.IsExistentiallyClosed M) (hN : N ⊨ T) (f : M ↪[L] N)
    {α : S → Type z₁} {Γ : List S} {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsExistential)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
    (hreal : φ.Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u))) :
    φ.Realize v xs := by
  let ψ_sh : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s) := φ.mapVars fun ⦃_⦄ x ↦ Sum.inl x
  obtain ⟨Δ, g, ψ₀, hψ₀_E, hψ_eq⟩ := (hφ.mapVars (fun ⦃_⦄ x ↦ Sum.inl x)).exists_bvar_relabelFree
  let YN : ∀ s, Set (N s) := fun s ↦ Set.range (f s)
  have : ∀ s, Small.{max u v w w₁} (M s) := fun _ ↦ Small.mk' _root_.Equiv.ulift.{max u v w}.symm
  have : ∀ s, Small.{max u v w w₁} ↥(YN s) := fun s ↦ by dsimp [YN]; infer_instance
  obtain ⟨EN, hYEN, hSmN⟩ :=
    exists_elementarySubstructure_le_small.{u, v, w, w₂, w₁} (L := L) N YN
  let eN : ∀ s, EN.Carrier s ≃ Shrink.{max u v w w₁} (EN.Carrier s) :=
    fun s ↦ @equivShrink.{max u v w w₁} (EN.Carrier s) (hSmN s)
  let N₀ : S → Type (max u v w w₁) := fun s ↦ Shrink.{max u v w w₁} (EN.Carrier s)
  let instN₀ : L.MSStructure N₀ := Equiv.inducedStructure (L := L) eN
  let _ := instN₀
  let gN : N₀ ↪ₑ[L] N := EN.subtype.comp (Equiv.ofEquiv eN).symm.toElementaryEmbedding
  have hN₀ : N₀ ⊨ T := fun ξ hξ ↦ (gN.map_sentence ξ).mpr (hN ξ hξ)
  let fSub : M ↪[L] EN.Carrier :=
    ⟨fun s ↦ ⟨fun x ↦ ⟨f s x, hYEN s ⟨x, rfl⟩⟩, fun _ _ h ↦ f.injective s (Subtype.ext_iff.mp h)⟩,
     fun fn ys ↦ Subtype.ext (f.map_fun fn ys), fun R ys ↦ f.map_rel R ys⟩
  let f₀ : M ↪[L] N₀ := (Equiv.ofEquiv eN).toEmbedding.comp fSub
  let wM : ∀ s, BVar Δ s → M s := fun s u ↦ Sum.elim (v s) (@xs s) (@g s u)
  have hψ_N : MSFormula.Realize (M := N) ψ₀ (fun s u ↦ f s (wM s u)) := by
    have h1 : MSBoundedFormula.Realize ψ_sh
        (fun s ↦ Sum.elim (fun a ↦ f s (v s a)) (fun u ↦ f s (xs u))) BVar.elimNil := by
      dsimp [ψ_sh]; rw [MSBoundedFormula.realize_mapVars]; exact hreal
    dsimp only [ψ_sh] at h1
    rw [hψ_eq, MSBoundedFormula.realize_relabelFree] at h1
    refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀) ?_ rfl) h1
    funext s u; dsimp only [wM]; cases @g s u <;> rfl
  have hfg : (fun s u ↦ gN s (f₀ s (wM s u))) = fun s u ↦ f s (wM s u) :=
    funext fun s ↦ funext fun u ↦ congrArg Subtype.val ((eN s).symm_apply_apply ⟨f s (wM s u), _⟩)
  rw [← hfg, gN.map_formula ψ₀ (fun s u ↦ f₀ s (wM s u))] at hψ_N
  have hψ_M : MSFormula.Realize (M := M) ψ₀ wM := hEC.2 N₀ hN₀ f₀ ψ₀ hψ₀_E wM hψ_N
  have h2 : MSBoundedFormula.Realize ψ_sh (fun s ↦ Sum.elim (v s) (@xs s)) BVar.elimNil := by
    dsimp only [ψ_sh]; rw [hψ_eq, MSBoundedFormula.realize_relabelFree]; exact hψ_M
  dsimp [ψ_sh] at h2; rwa [MSBoundedFormula.realize_mapVars] at h2

/-- Every model of a model-complete multi-sorted theory `T` is existentially closed in `Mod(T)`. -/
theorem MSTheory.IsModelComplete.isExistentiallyClosed {T : L.MSTheory}
    (hMC : T.IsModelComplete) {M : S → Type w₁} [L.MSStructure M] (hM : M ⊨ T) :
    T.IsExistentiallyClosed M :=
  ⟨hM, fun _ _ hN f _ ψ _ v h ↦ ((hMC.toElementaryEmbedding hM hN f).map_formula ψ v).mp h⟩

/-- Invariance of `MSTheory.IsExistentiallyClosed` under semantic equivalence of theories. -/
theorem MSTheory.SemanticallyEquivalent.isExistentiallyClosed_iff {T₁ T₂ : L.MSTheory}
    (heq : T₁.SemanticallyEquivalent T₂) {M : S → Type w₁} [L.MSStructure M] :
    T₁.IsExistentiallyClosed M ↔ T₂.IsExistentiallyClosed M :=
  ⟨fun ⟨hM, hr⟩ ↦ ⟨(heq.models_iff M).mp hM, fun N _ hN ↦ hr N ((heq.models_iff N).mpr hN)⟩,
   fun ⟨hM, hr⟩ ↦ ⟨(heq.models_iff M).mpr hM, fun N _ hN ↦ hr N ((heq.models_iff N).mp hN)⟩⟩

/-- Isomorphism invariance of `MSTheory.IsExistentiallyClosed`. -/
theorem Equiv.isExistentiallyClosed_iff {T : L.MSTheory}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N) :
    T.IsExistentiallyClosed M ↔ T.IsExistentiallyClosed N := by
  refine ⟨fun hEC ↦ ⟨fun φ hφ ↦ (e.realize_sentence φ).mp (hEC.1 φ hφ),
      fun K _ hK f _ ψ hψ v hreal ↦ ?_⟩,
    fun hEC ↦ ⟨fun φ hφ ↦ (e.realize_sentence φ).mpr (hEC.1 φ hφ),
      fun K _ hK f _ ψ hψ v hreal ↦ ?_⟩⟩
  · have hM := hEC.realize_of_isExistential hK (f.comp e.toEmbedding) hψ
      (fun s u ↦ e.symm s (v s u)) BVar.elimNil
    have heq_f : (fun s u ↦ (f.comp e.toEmbedding) s (e.symm s (v s u))) =
        fun s u ↦ f s (v s u) := by funext s u; simp
    rw [heq_f, BVar.eq_elimNil (fun ⦃s⦄ u ↦ (f.comp e.toEmbedding) s (BVar.elimNil u))] at hM
    have hM' := hM hreal
    have he := e.realize_boundedFormula ψ (fun s u ↦ e.symm s (v s u)) BVar.elimNil
    have heq_v : (fun s u ↦ e s (e.symm s (v s u))) = v := by funext s u; simp
    rw [heq_v, BVar.eq_elimNil (fun ⦃s⦄ u ↦ e s (BVar.elimNil u))] at he
    exact he.mpr hM'
  · have hN := hEC.realize_of_isExistential hK (f.comp e.symm.toEmbedding) hψ
      (fun s u ↦ e s (v s u)) BVar.elimNil
    have heq_f : (fun s u ↦ (f.comp e.symm.toEmbedding) s (e s (v s u))) =
        fun s u ↦ f s (v s u) := by funext s u; simp
    rw [heq_f, BVar.eq_elimNil (fun ⦃s⦄ u ↦ (f.comp e.symm.toEmbedding) s (BVar.elimNil u))] at hN
    have hN' := hN hreal
    have he := e.realize_boundedFormula ψ v BVar.elimNil
    rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ e s (BVar.elimNil u))] at he
    exact he.mp hN'

/-- A multi-sorted theory `Tstar : L.MSTheory` is a *model companion* of `T : L.MSTheory`
(`T.IsModelCompanion Tstar`) if `Tstar` is model-complete and `T` and `Tstar` are mutually
model-embeddable across models in `Type (max u v w)`. -/
def MSTheory.IsModelCompanion (T Tstar : L.MSTheory) : Prop :=
  Tstar.IsModelComplete ∧
    (∀ (M : S → Type (max u v w)) [L.MSStructure M], M ⊨ T →
      ∃ (N : S → Type (max u v w)) (instN : L.MSStructure N),
        @MSTheory.Models S L N instN Tstar ∧ Nonempty (@Embedding S L M N _ instN)) ∧
    (∀ (N : S → Type (max u v w)) [L.MSStructure N], N ⊨ Tstar →
      ∃ (M : S → Type (max u v w)) (instM : L.MSStructure M),
        @MSTheory.Models S L M instM T ∧ Nonempty (@Embedding S L N M _ instM))

/-- Definitional unfolding of `MSTheory.IsModelCompanion`. -/
lemma MSTheory.isModelCompanion_def (T Tstar : L.MSTheory) :
    T.IsModelCompanion Tstar =
      (Tstar.IsModelComplete ∧
        (∀ (M : S → Type (max u v w)) [L.MSStructure M], M ⊨ T →
          ∃ (N : S → Type (max u v w)) (instN : L.MSStructure N),
            @MSTheory.Models S L N instN Tstar ∧ Nonempty (@Embedding S L M N _ instN)) ∧
        (∀ (N : S → Type (max u v w)) [L.MSStructure N], N ⊨ Tstar →
          ∃ (M : S → Type (max u v w)) (instM : L.MSStructure M),
            @MSTheory.Models S L M instM T ∧ Nonempty (@Embedding S L N M _ instM))) := rfl

/-- Characterization of `MSTheory.IsModelCompanion` via model completeness and mutual
embeddability of models. -/
@[grind =] lemma MSTheory.isModelCompanion_iff {T Tstar : L.MSTheory} :
    T.IsModelCompanion Tstar ↔
      Tstar.IsModelComplete ∧
        (∀ (M : S → Type (max u v w)) [L.MSStructure M], M ⊨ T →
          ∃ (N : S → Type (max u v w)) (instN : L.MSStructure N),
            @MSTheory.Models S L N instN Tstar ∧ Nonempty (@Embedding S L M N _ instN)) ∧
        (∀ (N : S → Type (max u v w)) [L.MSStructure N], N ⊨ Tstar →
          ∃ (M : S → Type (max u v w)) (instM : L.MSStructure M),
            @MSTheory.Models S L M instM T ∧ Nonempty (@Embedding S L N M _ instM)) := Iff.rfl

/-- Every model companion is model-complete. -/
theorem MSTheory.IsModelCompanion.isModelComplete {T Tstar : L.MSTheory}
    (h : T.IsModelCompanion Tstar) : Tstar.IsModelComplete := h.1

/-- Every model `M` of `T` in `Type (max u v w)` embeds into a model of its model companion
`Tstar` in `Type (max u v w)`. -/
theorem MSTheory.IsModelCompanion.exists_embedding_of_models_left {T Tstar : L.MSTheory}
    (h : T.IsModelCompanion Tstar) (M : S → Type (max u v w)) [L.MSStructure M] (hM : M ⊨ T) :
    ∃ (N : S → Type (max u v w)) (instN : L.MSStructure N),
      @MSTheory.Models S L N instN Tstar ∧ Nonempty (@Embedding S L M N _ instN) :=
  h.2.1 M hM

/-- Every model `N` of a model companion `Tstar` of `T` in `Type (max u v w)` embeds into a model
of `T` in `Type (max u v w)`. -/
theorem MSTheory.IsModelCompanion.exists_embedding_of_models_right {T Tstar : L.MSTheory}
    (h : T.IsModelCompanion Tstar) (N : S → Type (max u v w)) [L.MSStructure N]
    (hN : N ⊨ Tstar) :
    ∃ (M : S → Type (max u v w)) (instM : L.MSStructure M),
      @MSTheory.Models S L M instM T ∧ Nonempty (@Embedding S L N M _ instM) :=
  h.2.2 N hN

/-- Every model-complete theory is its own model companion. -/
theorem MSTheory.IsModelComplete.isModelCompanion_self {T : L.MSTheory}
    (hMC : T.IsModelComplete) : T.IsModelCompanion T :=
  ⟨hMC, fun M instM hM ↦ ⟨M, instM, hM, ⟨Embedding.refl L M⟩⟩,
    fun N instN hN ↦ ⟨N, instN, hN, ⟨Embedding.refl L N⟩⟩⟩

/-- Preservation of `MSTheory.IsModelCompanion` under semantic equivalence of both theories. -/
theorem MSTheory.IsModelCompanion.congr {T₁ T₂ Tstar₁ Tstar₂ : L.MSTheory}
    (hT : T₁.SemanticallyEquivalent T₂) (hTstar : Tstar₁.SemanticallyEquivalent Tstar₂) :
    T₁.IsModelCompanion Tstar₁ ↔ T₂.IsModelCompanion Tstar₂ := by
  have hMC_iff : Tstar₁.IsModelComplete ↔ Tstar₂.IsModelComplete :=
    ⟨fun h M N _ _ hM hN ↦ h M N ((hTstar.models_iff M).mpr hM) ((hTstar.models_iff N).mpr hN),
     fun h M N _ _ hM hN ↦ h M N ((hTstar.models_iff M).mp hM) ((hTstar.models_iff N).mp hN)⟩
  refine ⟨fun ⟨hMC, h₁, h₂⟩ ↦ ⟨hMC_iff.mp hMC, fun M _ hM ↦ ?_, fun N _ hN ↦ ?_⟩,
    fun ⟨hMC, h₁, h₂⟩ ↦ ⟨hMC_iff.mpr hMC, fun M _ hM ↦ ?_, fun N _ hN ↦ ?_⟩⟩
  · obtain ⟨N, instN, hN, hf⟩ := h₁ M ((hT.models_iff M).mpr hM)
    exact ⟨N, instN, (@hTstar N instN).mp hN, hf⟩
  · obtain ⟨M, instM, hM, hf⟩ := h₂ N ((hTstar.models_iff N).mpr hN)
    exact ⟨M, instM, (@hT M instM).mp hM, hf⟩
  · obtain ⟨N, instN, hN, hf⟩ := h₁ M ((hT.models_iff M).mp hM)
    exact ⟨N, instN, (@hTstar N instN).mpr hN, hf⟩
  · obtain ⟨M, instM, hM, hf⟩ := h₂ N ((hTstar.models_iff N).mp hN)
    exact ⟨M, instM, (@hT M instM).mpr hM, hf⟩

/-- Shared back-and-forth `ℕ`-chain helper: if `U₁` is model-complete, every model of `U₁` embeds
into a model of `U₂`, every model of `U₂` embeds into a model of `U₁`, and `W` is closed under
directed colimits of models of `U₂`, then every model `M₀` of `U₁` in `Type (max u v w)` models
`W`. -/
theorem models_of_mutual_embed_of_isModelComplete {U₁ U₂ W : L.MSTheory}
    (hMC₁ : U₁.IsModelComplete)
    (hexAB : ∀ (A : S → Type (max u v w)) (instA : L.MSStructure A),
      @MSTheory.Models S L A instA U₁ →
      ∃ (B : S → Type (max u v w)) (instB : L.MSStructure B),
        @MSTheory.Models S L B instB U₂ ∧ Nonempty (@Embedding S L A B instA instB))
    (hexBA : ∀ (B : S → Type (max u v w)) (instB : L.MSStructure B),
      @MSTheory.Models S L B instB U₂ →
      ∃ (A : S → Type (max u v w)) (instA : L.MSStructure A),
        @MSTheory.Models S L A instA U₁ ∧ Nonempty (@Embedding S L B A instB instA))
    (hW_colim : ∀ (B : ℕ → S → Type (max u v w)) (instB : ∀ n, L.MSStructure (B n))
      (fB : ∀ n, @Embedding S L (B n) (B (n + 1)) (instB n) (instB (n + 1))),
      (∀ n, @MSTheory.Models S L (B n) (instB n) U₂) →
      @MSTheory.Models S L
        (@MSDirectLimit S L ℕ _ _ B instB (@natChainEmbedding S L B instB fB)
          (@isMSDirectedSystem_natChainEmbedding S L B instB fB))
        inferInstance W)
    (M₀ : S → Type (max u v w)) [inst₀ : L.MSStructure M₀] (hM₀ : M₀ ⊨ U₁) :
    M₀ ⊨ W := by
  classical
  choose B_of instB_of hB_of he_of using
    fun p : (Σ (A : S → Type (max u v w)) (instA : L.MSStructure A),
        PLift (@MSTheory.Models S L A instA U₁)) ↦ hexAB p.1 p.2.1 p.2.2.down
  choose A'_of instA'_of hA'_of hg_of using
    fun p : (Σ (A : S → Type (max u v w)) (instA : L.MSStructure A),
        PLift (@MSTheory.Models S L A instA U₁)) ↦ hexBA (B_of p) (instB_of p) (hB_of p)
  let seqA : ℕ → Σ (A : S → Type (max u v w)) (instA : L.MSStructure A),
      PLift (@MSTheory.Models S L A instA U₁) :=
    Nat.rec ⟨M₀, inst₀, ⟨hM₀⟩⟩ fun _ p ↦ ⟨A'_of p, instA'_of p, ⟨hA'_of p⟩⟩
  let A : ℕ → S → Type (max u v w) := fun n ↦ (seqA n).1
  let instA : ∀ n, L.MSStructure (A n) := fun n ↦ (seqA n).2.1
  let B : ℕ → S → Type (max u v w) := fun n ↦ B_of (seqA n)
  let instB : ∀ n, L.MSStructure (B n) := fun n ↦ instB_of (seqA n)
  let e : ∀ n, @Embedding S L (A n) (B n) (instA n) (instB n) :=
    fun n ↦ Classical.choice (he_of (seqA n))
  let g : ∀ n, @Embedding S L (B n) (A (n + 1)) (instB n) (instA (n + 1)) :=
    fun n ↦ Classical.choice (hg_of (seqA n))
  let fA : ∀ n, @Embedding S L (A n) (A (n + 1)) (instA n) (instA (n + 1)) :=
    fun n ↦ @Embedding.comp S L _ _ _ (instA n) (instB n) (instA (n + 1)) (g n) (e n)
  let fB : ∀ n, @Embedding S L (B n) (B (n + 1)) (instB n) (instB (n + 1)) :=
    fun n ↦ @Embedding.comp S L _ _ _ (instB n) (instA (n + 1)) (instB (n + 1)) (e (n + 1)) (g n)
  let _ : ∀ n, L.MSStructure (A n) := instA
  let _ : ∀ n, L.MSStructure (B n) := instB
  have hfA := @isMSDirectedSystem_natChainEmbedding S L A instA fA
  have hA_mod : ∀ n, A n ⊨ U₁ := fun n ↦ (seqA n).2.2.down
  have hB_mod : ∀ n, B n ⊨ U₂ := fun n ↦ hB_of (seqA n)
  have helemA : ∀ i j (hij : i ≤ j) {Δ : List S} (φ : L.MSFormula (BVar Δ))
      (v : ∀ s, BVar Δ s → A i s),
      @MSFormula.Realize S L (A j) (instA j) _ φ
        (fun s u ↦ @natChainEmbedding S L A instA fA i j hij s (v s u)) ↔
        @MSFormula.Realize S L (A i) (instA i) _ φ v :=
    fun i j hij _ φ v ↦ @hMC₁ (A i) (A j) (instA i) (instA j) (hA_mod i) (hA_mod j)
      (@natChainEmbedding S L A instA fA i j hij) _ φ v
  let elemA₀ : @ElementaryEmbedding S L (A 0)
      (@MSDirectLimit S L ℕ _ _ A instA (@natChainEmbedding S L A instA fA) hfA)
      (instA 0) inferInstance :=
    @MSDirectLimit.ofElementary S L ℕ _ _ A instA (@natChainEmbedding S L A instA fA)
      hfA inferInstance helemA 0
  have hlimB_W := hW_colim B instB fB hB_mod
  let isoAB :=
    @MSDirectLimit.intertwinedNatChainEquiv S L A B instA instB fA fB e g
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact fun φ hφ ↦ (elemA₀.map_sentence φ).mpr ((isoAB.realize_sentence φ).mpr (hlimB_W φ hφ))

/-- **Uniqueness of the Multi-Sorted Model Companion**: any two model companions `T₁, T₂` of the
same multi-sorted theory `T` are semantically equivalent (`T₁.SemanticallyEquivalent T₂`). -/
theorem MSTheory.IsModelCompanion.semanticallyEquivalent {T T₁ T₂ : L.MSTheory}
    (h₁ : T.IsModelCompanion T₁) (h₂ : T.IsModelCompanion T₂) :
    T₁.SemanticallyEquivalent T₂ := by
  have hsub : ∀ {U₁ U₂ : L.MSTheory}, T.IsModelCompanion U₁ → T.IsModelCompanion U₂ →
      ∀ (M₀ : S → Type (max u v w)) [L.MSStructure M₀], M₀ ⊨ U₁ → M₀ ⊨ U₂ := by
    intro U₁ U₂ hU₁ hU₂ M₀ inst₀ hM₀
    refine models_of_mutual_embed_of_isModelComplete hU₁.1
      (fun A instA hA ↦ by
        let _ := instA
        obtain ⟨K, instK, hKT, ⟨fAK⟩⟩ := hU₁.2.2 A hA; let _ := instK
        obtain ⟨B, instB, hBU₂, ⟨fKB⟩⟩ := hU₂.2.1 K hKT; let _ := instB
        exact ⟨B, instB, hBU₂, ⟨fKB.comp fAK⟩⟩)
      (fun B instB hB ↦ by
        let _ := instB
        obtain ⟨K, instK, hKT, ⟨fBK⟩⟩ := hU₂.2.2 B hB; let _ := instK
        obtain ⟨A, instA, hAU₁, ⟨fKA⟩⟩ := hU₁.2.1 K hKT; let _ := instA
        exact ⟨A, instA, hAU₁, ⟨fKA.comp fBK⟩⟩)
      (fun B instB fB hB_mod ↦ by
        let _ := instB
        exact hU₂.1.isInductive.models_msDirectLimit B (natChainEmbedding fB)
          (isMSDirectedSystem_natChainEmbedding fB) hB_mod)
      M₀ hM₀
  exact fun M _ ↦ ⟨hsub h₁ h₂ M, hsub h₂ h₁ M⟩

end FirstOrder.MSLanguage

end ExistentiallyClosed
