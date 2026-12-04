module

public import PaperLib.ModelTheory.Infinitary.BooleanValued.Semantics

/-!
# Gentzen Sequent Calculus for Infinitary Logic $\mathrm{L}_{\infty\infty}$ and Boolean Soundness

This module formalizes the infinitary Gentzen sequent calculus $\Gamma \vdash \Delta$ for
$\mathrm{L}_{\infty\infty}$ over arbitrary relational signatures,
proves unconditional Boolean-valued soundness (`SequentDerivable.sound_bvm`), and establishes
derived proof-theoretic rules needed for the Boolean Completeness Theorem:

- **Gentzen sequent calculus (`SequentDerivable`)**: Axiom, Cut, Substitution, Weakening, Left/Right
  Negation, Left/Right Conjunction, Left/Right Disjunction, Left/Right Universal and Existential
  Quantification, Equality Reflexivity, Symmetry, and Infinitary Substitution.
- **Unconditional Boolean-valued soundness (`sound_bvm`, `sound_sentence`, `sound_sh`)**:
  every derivable sequent holds in every Boolean-valued model over every complete Boolean algebra.
- **Derived rules**: generalized monotonicity (`mono`), contradiction on the left
  (`contradiction_left`), same-context cut (`cut_same`), moving negation inside on the left
  (`neg_left_of_moveNegInside_left`), single-conjunct elimination (`conjL_of_mem`), equality
  symmetry/reflexivity/substitution on the left (`eqSymm_left`, `eqRefl_left`, `eqSubst_left_one`),
  functoriality along signature morphisms (`mapHom`), constant-to-variable abstraction
  (`abstractExtraConsts`), and fresh-constant quantifier elimination/introduction
  (`exL_of_fresh_consts`, `allR_of_fresh_consts`).

## Main declarations

- `InfinitaryLogic.SequentDerivable`
- `InfinitaryLogic.SequentDerivable.sound_bvm`, `InfinitaryLogic.SequentDerivable.sound_sentence`,
  `InfinitaryLogic.SequentDerivable.sound_sh`
- `InfinitaryLogic.SequentDerivable.mono`, `InfinitaryLogic.SequentDerivable.ax_of_mem`,
  `InfinitaryLogic.SequentDerivable.contradiction_left`,
  `InfinitaryLogic.SequentDerivable.cut_same`,
  `InfinitaryLogic.SequentDerivable.neg_left_of_moveNegInside_left`,
  `InfinitaryLogic.SequentDerivable.conjL_of_mem`, `InfinitaryLogic.SequentDerivable.eqSymm_left`,
  `InfinitaryLogic.SequentDerivable.eqRefl_left`,
  `InfinitaryLogic.SequentDerivable.eqSubst_left_one`, `InfinitaryLogic.SequentDerivable.mapHom`,
  `InfinitaryLogic.SequentDerivable.abstractExtraConsts`,
  `InfinitaryLogic.SequentDerivable.exL_of_fresh_consts`,
  `InfinitaryLogic.SequentDerivable.allR_of_fresh_consts`
-/

@[expose] public section

universe u v w

namespace InfinitaryLogic

variable {L : RelSignature.{u}}

/-! ### Gentzen sequent calculus for $\mathrm{L}_{\infty\infty}$ -/

/-- The infinitary Gentzen sequent calculus `Γ ⊢ Δ` for $\mathrm{L}_{\infty\infty}$ formulas
with free variables in `V : Type u`. -/
inductive SequentDerivable :
    ∀ {V : Type u}, Set (InfFormula L V) → Set (InfFormula L V) → Prop
  /-- Axiom rule: `Γ, φ ⊢ φ, Δ`. -/
  | ax {V : Type u} (Γ Δ : Set (InfFormula L V)) (φ : InfFormula L V) :
      SequentDerivable (insert φ Γ) (insert φ Δ)
  /-- Cut rule: from `Γ, φ ⊢ Δ` and `Γ' ⊢ φ, Δ'`, derive `Γ ∪ Γ' ⊢ Δ ∪ Δ'`. -/
  | cut {V : Type u} {Γ Γ' Δ Δ' : Set (InfFormula L V)} {φ : InfFormula L V} :
      SequentDerivable (insert φ Γ) Δ →
      SequentDerivable Γ' (insert φ Δ') →
      SequentDerivable (Γ ∪ Γ') (Δ ∪ Δ')
  /-- Substitution rule: from `Γ ⊢ Δ`, derive `σ(Γ) ⊢ σ(Δ)`. -/
  | subst {V W : Type u} {Γ Δ : Set (InfFormula L V)} (σ : V → InfTerm L W) :
      SequentDerivable Γ Δ →
      SequentDerivable ((InfFormula.subst σ) '' Γ) ((InfFormula.subst σ) '' Δ)
  /-- Weakening rule: from `Γ ⊢ Δ`, derive `Γ ∪ Γ' ⊢ Δ ∪ Δ'`. -/
  | weaken {V : Type u} {Γ Γ' Δ Δ' : Set (InfFormula L V)} :
      SequentDerivable Γ Δ → SequentDerivable (Γ ∪ Γ') (Δ ∪ Δ')
  /-- Left negation: from `Γ ⊢ φ, Δ`, derive `Γ, ¬φ ⊢ Δ`. -/
  | negL {V : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L V} :
      SequentDerivable Γ (insert φ Δ) → SequentDerivable (insert φ.neg Γ) Δ
  /-- Right negation: from `Γ, φ ⊢ Δ`, derive `Γ ⊢ ¬φ, Δ`. -/
  | negR {V : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L V} :
      SequentDerivable (insert φ Γ) Δ → SequentDerivable Γ (insert φ.neg Δ)
  /-- Left conjunction: from `Γ ∪ range φs ⊢ Δ`, derive `Γ, ⋀ φs ⊢ Δ`. -/
  | conjL {V I : Type u} {Γ Δ : Set (InfFormula L V)} {φs : I → InfFormula L V} :
      SequentDerivable (Γ ∪ Set.range φs) Δ → SequentDerivable (insert (.conj I φs) Γ) Δ
  /-- Right conjunction: from `Γ ⊢ φs i, Δ` for all `i : I`, derive `Γ ⊢ ⋀ φs, Δ`. -/
  | conjR {V I : Type u} {Γ Δ : Set (InfFormula L V)} {φs : I → InfFormula L V} :
      (∀ i : I, SequentDerivable Γ (insert (φs i) Δ)) →
      SequentDerivable Γ (insert (.conj I φs) Δ)
  /-- Left disjunction: from `Γ, φs i ⊢ Δ` for all `i`, derive `Γ, ⋁ φs ⊢ Δ`. -/
  | disjL {V I : Type u} {Γ Δ : Set (InfFormula L V)} {φs : I → InfFormula L V} :
      (∀ i : I, SequentDerivable (insert (φs i) Γ) Δ) →
      SequentDerivable (insert (.disj I φs) Γ) Δ
  /-- Right disjunction: from `Γ ⊢ Δ ∪ range φs`, derive `Γ ⊢ ⋁ φs, Δ`. -/
  | disjR {V I : Type u} {Γ Δ : Set (InfFormula L V)} {φs : I → InfFormula L V} :
      SequentDerivable Γ (Δ ∪ Set.range φs) → SequentDerivable Γ (insert (.disj I φs) Δ)
  /-- Left universal quantification: from `Γ, φ[ts] ⊢ Δ`, derive `Γ, ∀ B φ ⊢ Δ`. -/
  | allL {V B : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L (V ⊕ B)}
      (ts : B → InfTerm L V) :
      SequentDerivable (insert (φ.inst ts) Γ) Δ → SequentDerivable (insert (.all B φ) Γ) Δ
  /-- Right universal quantification (eigenvariable condition via `V ⊕ B`). -/
  | allR {V B : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L (V ⊕ B)} :
      SequentDerivable ((InfFormula.mapVar Sum.inl) '' Γ)
        (insert φ ((InfFormula.mapVar Sum.inl) '' Δ)) →
      SequentDerivable Γ (insert (.all B φ) Δ)
  /-- Left existential quantification (eigenvariable condition via `V ⊕ B`). -/
  | exL {V B : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L (V ⊕ B)} :
      SequentDerivable (insert φ ((InfFormula.mapVar Sum.inl) '' Γ))
        ((InfFormula.mapVar Sum.inl) '' Δ) →
      SequentDerivable (insert (.ex B φ) Γ) Δ
  /-- Right existential quantification: from `Γ ⊢ φ[ts], Δ`, derive `Γ ⊢ ∃ B φ, Δ`. -/
  | exR {V B : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L (V ⊕ B)}
      (ts : B → InfTerm L V) :
      SequentDerivable Γ (insert (φ.inst ts) Δ) → SequentDerivable Γ (insert (.ex B φ) Δ)
  /-- Equality reflexivity: `∅ ⊢ {t = t}`. -/
  | eqRefl {V : Type u} (t : InfTerm L V) :
      SequentDerivable (∅ : Set (InfFormula L V)) {.equal t t}
  /-- Equality 1 (symmetry): `{t₁ = t₂} ⊢ {t₂ = t₁}`. -/
  | eqSymm {V : Type u} (t₁ t₂ : InfTerm L V) :
      SequentDerivable {.equal t₁ t₂} {.equal t₂ t₁}
  /-- Equality 2 (infinitary substitution of equals). -/
  | eqSubst {V B : Type u} (us ts : B → InfTerm L V) (φ : InfFormula L (V ⊕ B)) :
      SequentDerivable (insert (φ.inst ts) (Set.range fun b ↦ .equal (us b) (ts b)))
        {φ.inst us}

namespace SequentDerivable

/-! ### Unconditional Boolean-valued soundness -/

/-- **Boolean-valued Soundness of the Infinitary Gentzen Calculus**: every derivable sequent
`Γ ⊢ Δ` holds in every Boolean-valued model `ℳ` over every complete Boolean algebra `B` under
every variable assignment `ρ : V → M`. -/
theorem sound_bvm {V : Type u} {Γ Δ : Set (InfFormula L V)} (h : SequentDerivable Γ Δ)
    (B : Type v) [CompleteBooleanAlgebra B] (M : Type w) (ℳ : BVStructure L B M) (ρ : V → M) :
    (⨅ φ ∈ Γ, ℳ.eval φ ρ) ≤ ⨆ ψ ∈ Δ, ℳ.eval ψ ρ := by
  induction h with
  | ax Γ Δ φ =>
    exact (iInf₂_le φ (Set.mem_insert φ Γ)).trans
      (le_iSup₂ (f := fun ψ _ ↦ ℳ.eval ψ ρ) φ (Set.mem_insert φ Δ))
  | cut h₁ h₂ ih₁ ih₂ =>
    rename_i V Γ Γ' Δ Δ' φ
    have h1 := ih₁ ρ
    have h2 := ih₂ ρ
    simp only [iInf_insert, iSup_insert] at h1 h2
    simp only [iInf_union, iSup_union]
    set g := ⨅ ψ ∈ Γ, ℳ.eval ψ ρ
    set g' := ⨅ ψ ∈ Γ', ℳ.eval ψ ρ
    set d := ⨆ ψ ∈ Δ, ℳ.eval ψ ρ
    set d' := ⨆ ψ ∈ Δ', ℳ.eval ψ ρ
    set x := ℳ.eval φ ρ
    have h1' : g ⊓ g' ⊓ x ≤ d ⊔ d' := by
      calc g ⊓ g' ⊓ x = (x ⊓ g) ⊓ g' := by ac_rfl
        _ ≤ d ⊓ g' := inf_le_inf_right g' h1
        _ ≤ d := inf_le_left
        _ ≤ d ⊔ d' := le_sup_left
    have h2' : g ⊓ g' ⊓ xᶜ ≤ d ⊔ d' := by
      have hxc : g' ⊓ xᶜ ≤ d' := by
        calc g' ⊓ xᶜ ≤ (x ⊔ d') ⊓ xᶜ := inf_le_inf_right xᶜ h2
          _ = (x ⊓ xᶜ) ⊔ (d' ⊓ xᶜ) := inf_sup_right _ _ _
          _ = d' ⊓ xᶜ := by rw [inf_compl_eq_bot, bot_sup_eq]
          _ ≤ d' := inf_le_left
      calc g ⊓ g' ⊓ xᶜ = g ⊓ (g' ⊓ xᶜ) := by ac_rfl
        _ ≤ g' ⊓ xᶜ := inf_le_right
        _ ≤ d' := hxc
        _ ≤ d ⊔ d' := le_sup_right
    calc g ⊓ g' = (g ⊓ g') ⊓ (x ⊔ xᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (g ⊓ g' ⊓ x) ⊔ (g ⊓ g' ⊓ xᶜ) := inf_sup_left _ _ _
      _ ≤ d ⊔ d' := sup_le h1' h2'
  | @subst V₁ W₁ Γ₁ Δ₁ σ _ ih =>
    have hsub := ih (fun v ↦ ℳ.evalTerm ρ (σ v))
    have hL : (⨅ φ ∈ InfFormula.subst σ '' Γ₁, ℳ.eval φ ρ) =
        ⨅ ψ ∈ Γ₁, ℳ.eval ψ (fun v ↦ ℳ.evalTerm ρ (σ v)) := by
      rw [iInf_image]
      exact iInf_congr fun ψ ↦ iInf_congr fun _ ↦ ℳ.eval_subst σ ψ ρ
    have hR : (⨆ φ ∈ InfFormula.subst σ '' Δ₁, ℳ.eval φ ρ) =
        ⨆ ψ ∈ Δ₁, ℳ.eval ψ (fun v ↦ ℳ.evalTerm ρ (σ v)) := by
      rw [iSup_image]
      exact iSup_congr fun ψ ↦ iSup_congr fun _ ↦ ℳ.eval_subst σ ψ ρ
    rw [hL, hR]
    exact hsub
  | weaken _ ih =>
    simp only [iInf_union, iSup_union]
    exact inf_le_left.trans ((ih ρ).trans le_sup_left)
  | negL _ ih =>
    have h := ih ρ
    simp only [iInf_insert, iSup_insert, BVStructure.eval_neg] at h ⊢
    calc (ℳ.eval _ ρ)ᶜ ⊓ (⨅ ψ ∈ _, ℳ.eval ψ ρ)
        ≤ (ℳ.eval _ ρ)ᶜ ⊓ (ℳ.eval _ ρ ⊔ ⨆ ψ ∈ _, ℳ.eval ψ ρ) := inf_le_inf_left _ h
      _ = ((ℳ.eval _ ρ)ᶜ ⊓ ℳ.eval _ ρ) ⊔ ((ℳ.eval _ ρ)ᶜ ⊓ ⨆ ψ ∈ _, ℳ.eval ψ ρ) :=
          inf_sup_left _ _ _
      _ = (ℳ.eval _ ρ)ᶜ ⊓ ⨆ ψ ∈ _, ℳ.eval ψ ρ := by rw [compl_inf_eq_bot, bot_sup_eq]
      _ ≤ ⨆ ψ ∈ _, ℳ.eval ψ ρ := inf_le_right
  | @negR V₁ Γ₁ Δ₁ φ₁ _ ih =>
    have h := ih ρ
    simp only [iInf_insert, iSup_insert, BVStructure.eval_neg] at h ⊢
    set g := ⨅ ψ ∈ Γ₁, ℳ.eval ψ ρ
    set d := ⨆ ψ ∈ Δ₁, ℳ.eval ψ ρ
    set x := ℳ.eval φ₁ ρ
    calc g = (g ⊓ x) ⊔ (g ⊓ xᶜ) := by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      _ ≤ d ⊔ xᶜ := sup_le_sup (by rw [inf_comm]; exact h) inf_le_right
      _ = xᶜ ⊔ d := sup_comm _ _
  | conjL _ ih =>
    have h := ih ρ
    simp only [iInf_insert, iInf_union, BVStructure.eval_conj, iInf_range] at h ⊢
    rw [inf_comm]; exact h
  | @conjR V₁ I₁ Γ₁ Δ₁ φs₁ _ ih =>
    simp only [iSup_insert, BVStructure.eval_conj]
    set g := ⨅ ψ ∈ Γ₁, ℳ.eval ψ ρ
    set d := ⨆ ψ ∈ Δ₁, ℳ.eval ψ ρ
    have hle : ∀ i : I₁, g ⊓ dᶜ ≤ ℳ.eval (φs₁ i) ρ := by
      intro i
      have hi := ih i ρ
      simp only [iSup_insert] at hi
      calc g ⊓ dᶜ ≤ (ℳ.eval (φs₁ i) ρ ⊔ d) ⊓ dᶜ := inf_le_inf_right dᶜ hi
        _ = (ℳ.eval (φs₁ i) ρ ⊓ dᶜ) ⊔ (d ⊓ dᶜ) := inf_sup_right _ _ _
        _ = ℳ.eval (φs₁ i) ρ ⊓ dᶜ := by rw [inf_compl_eq_bot, sup_bot_eq]
        _ ≤ ℳ.eval (φs₁ i) ρ := inf_le_left
    calc g = (g ⊓ dᶜ) ⊔ (g ⊓ d) := by rw [← inf_sup_left, compl_sup_eq_top, inf_top_eq]
      _ ≤ (⨅ i, ℳ.eval (φs₁ i) ρ) ⊔ d := sup_le_sup (le_iInf hle) inf_le_right
  | disjL _ ih =>
    simp only [iInf_insert, BVStructure.eval_disj, iSup_inf_eq]
    refine iSup_le fun i ↦ ?_
    have hi := ih i ρ
    simp only [iInf_insert] at hi
    exact hi
  | disjR _ ih =>
    have h := ih ρ
    simp only [iSup_insert, iSup_union, BVStructure.eval_disj, iSup_range] at h ⊢
    rw [sup_comm]; exact h
  | allL ts _ ih =>
    have h := ih ρ
    simp only [iInf_insert, BVStructure.eval_all] at h ⊢
    rw [ℳ.eval_inst] at h
    exact (inf_le_inf_right _ (iInf_le _ (fun b ↦ ℳ.evalTerm ρ (ts b)))).trans h
  | @allR V₁ B₁ Γ₁ Δ₁ φ₁ _ ih =>
    simp only [iSup_insert, BVStructure.eval_all]
    set g := ⨅ ψ ∈ Γ₁, ℳ.eval ψ ρ
    set d := ⨆ ψ ∈ Δ₁, ℳ.eval ψ ρ
    have hle : ∀ f : B₁ → M, g ⊓ dᶜ ≤ ℳ.eval φ₁ (Sum.elim ρ f) := by
      intro f
      have hf := ih (Sum.elim ρ f)
      simp only [iInf_image, iSup_insert, iSup_image] at hf
      have hL : (⨅ ψ ∈ Γ₁, ℳ.eval (ψ.mapVar Sum.inl) (Sum.elim ρ f)) = g :=
        iInf_congr fun ψ ↦ iInf_congr fun _ ↦ by rw [ℳ.eval_mapVar]; rfl
      have hR : (⨆ ψ ∈ Δ₁, ℳ.eval (ψ.mapVar Sum.inl) (Sum.elim ρ f)) = d :=
        iSup_congr fun ψ ↦ iSup_congr fun _ ↦ by rw [ℳ.eval_mapVar]; rfl
      rw [hL, hR] at hf
      calc g ⊓ dᶜ ≤ (ℳ.eval φ₁ (Sum.elim ρ f) ⊔ d) ⊓ dᶜ := inf_le_inf_right dᶜ hf
        _ = (ℳ.eval φ₁ (Sum.elim ρ f) ⊓ dᶜ) ⊔ (d ⊓ dᶜ) := inf_sup_right _ _ _
        _ = ℳ.eval φ₁ (Sum.elim ρ f) ⊓ dᶜ := by rw [inf_compl_eq_bot, sup_bot_eq]
        _ ≤ ℳ.eval φ₁ (Sum.elim ρ f) := inf_le_left
    calc g = (g ⊓ dᶜ) ⊔ (g ⊓ d) := by rw [← inf_sup_left, compl_sup_eq_top, inf_top_eq]
      _ ≤ (⨅ f, ℳ.eval φ₁ (Sum.elim ρ f)) ⊔ d := sup_le_sup (le_iInf hle) inf_le_right
  | @exL V₁ B₁ Γ₁ Δ₁ φ₁ _ ih =>
    simp only [iInf_insert, BVStructure.eval_ex, iSup_inf_eq]
    refine iSup_le fun f ↦ ?_
    have hf := ih (Sum.elim ρ f)
    simp only [iInf_insert, iInf_image, iSup_image] at hf
    have hL : (⨅ ψ ∈ Γ₁, ℳ.eval (ψ.mapVar Sum.inl) (Sum.elim ρ f)) = ⨅ ψ ∈ Γ₁, ℳ.eval ψ ρ :=
      iInf_congr fun ψ ↦ iInf_congr fun _ ↦ by rw [ℳ.eval_mapVar]; rfl
    have hR : (⨆ ψ ∈ Δ₁, ℳ.eval (ψ.mapVar Sum.inl) (Sum.elim ρ f)) = ⨆ ψ ∈ Δ₁, ℳ.eval ψ ρ :=
      iSup_congr fun ψ ↦ iSup_congr fun _ ↦ by rw [ℳ.eval_mapVar]; rfl
    rwa [hL, hR] at hf
  | @exR V₁ B₁ Γ₁ Δ₁ φ₁ ts _ ih =>
    have h := ih ρ
    simp only [iSup_insert, BVStructure.eval_ex] at h ⊢
    rw [ℳ.eval_inst] at h
    exact h.trans (sup_le_sup_right
      (le_iSup (fun f : B₁ → M ↦ ℳ.eval φ₁ (Sum.elim ρ f)) (fun b ↦ ℳ.evalTerm ρ (ts b))) _)
  | eqRefl _ => simp [ℳ.eqVal_refl]
  | eqSymm _ _ => simp [ℳ.eqVal_symm]
  | eqSubst us ts φ =>
    simp only [iInf_insert, iInf_range, iSup_singleton, BVStructure.eval_equal, ℳ.eval_inst]
    have hcongr : (⨅ b, ℳ.eqVal (ℳ.evalTerm ρ (us b)) (ℳ.evalTerm ρ (ts b))) ≤
        ⨅ x, ℳ.eqVal (Sum.elim ρ (fun b ↦ ℳ.evalTerm ρ (ts b)) x)
          (Sum.elim ρ (fun b ↦ ℳ.evalTerm ρ (us b)) x) := by
      refine le_iInf fun x ↦ ?_
      cases x with
      | inl _ => simp [ℳ.eqVal_refl]
      | inr b => simp only [Sum.elim_inr]; rw [ℳ.eqVal_symm]; exact iInf_le _ b
    rw [inf_comm]
    exact (inf_le_inf_right _ hcongr).trans (ℳ.eval_eq_congr_le φ _ _)

/-- Sentence-level soundness over all Boolean-valued models (`ModelsBVM`). -/
theorem sound_sentence {Γ Δ : Set (InfSentence L)} (h : SequentDerivable Γ Δ) :
    ModelsBVM Γ Δ :=
  fun B _ M ℳ ↦ h.sound_bvm B M ℳ PEmpty.elim

/-- Sentence-level soundness over mixing Boolean-valued models (`ModelsSh`). -/
theorem sound_sh {Γ Δ : Set (InfSentence L)} (h : SequentDerivable Γ Δ) :
    ModelsSh Γ Δ :=
  h.sound_sentence.modelsSh

/-! ### Derived Gentzen rules for consistency property constructions -/

/-- Monotonicity (generalized weakening) in both antecedent and succedent. -/
theorem mono {V : Type u} {Γ Γ' Δ Δ' : Set (InfFormula L V)}
    (h : SequentDerivable Γ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    SequentDerivable Γ' Δ' := by
  have h1 : Γ ∪ Γ' = Γ' := Set.union_eq_right.mpr hΓ
  have h2 : Δ ∪ Δ' = Δ' := Set.union_eq_right.mpr hΔ
  rw [← h1, ← h2]
  exact h.weaken

/-- Generalized axiom rule when `Γ` and `Δ` share a formula `φ`. -/
theorem ax_of_mem {V : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L V}
    (hL : φ ∈ Γ) (hR : φ ∈ Δ) : SequentDerivable Γ Δ :=
  (SequentDerivable.ax Γ Δ φ).mono (Set.insert_subset hL Set.Subset.rfl)
    (Set.insert_subset hR Set.Subset.rfl)

/-- Contradiction on the left derives any succedent: `φ, ¬φ ∈ Γ → Γ ⊢ Δ`. -/
theorem contradiction_left {V : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L V}
    (h₁ : φ ∈ Γ) (h₂ : φ.neg ∈ Γ) : SequentDerivable Γ Δ :=
  (ax_of_mem h₁ (Set.mem_insert φ Δ)).negL.mono (Set.insert_subset h₂ Set.Subset.rfl)
    Set.Subset.rfl

/-- Cut on the same context: if `insert φ Γ ⊢ Δ` and `Γ ⊢ insert φ Δ`, then `Γ ⊢ Δ`. -/
theorem cut_same {V : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L V}
    (h₁ : SequentDerivable (insert φ Γ) Δ) (h₂ : SequentDerivable Γ (insert φ Δ)) :
    SequentDerivable Γ Δ := by
  simpa only [Set.union_self] using SequentDerivable.cut h₁ h₂

/-- If `φ ∈ Δ` and `insert φ.neg Γ ⊢ Δ`, then `Γ ⊢ Δ`. -/
theorem of_negL_mem_right {V : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L V}
    (hφ : φ ∈ Δ) (h : SequentDerivable (insert φ.neg Γ) Δ) : SequentDerivable Γ Δ :=
  cut_same h ((ax_of_mem (Set.mem_insert φ Γ) hφ).negR)

/-- Double negation on the left: `insert φ Γ ⊢ Δ → insert φ.neg.neg Γ ⊢ Δ`. -/
theorem neg_neg_left {V : Type u} {Γ Δ : Set (InfFormula L V)} {φ : InfFormula L V}
    (h : SequentDerivable (insert φ Γ) Δ) : SequentDerivable (insert φ.neg.neg Γ) Δ :=
  h.negR.negL

/-- `insert φ.moveNegInside Γ ⊢ Δ` implies `insert φ.neg Γ ⊢ Δ`. -/
theorem neg_left_of_moveNegInside_left {V : Type u} {Γ Δ : Set (InfFormula L V)}
    {φ : InfFormula L V} (h : SequentDerivable (insert φ.moveNegInside Γ) Δ) :
    SequentDerivable (insert φ.neg Γ) Δ := by
  cases φ with
  | equal t₁ t₂ => exact h
  | rel R ts => exact h
  | neg ψ => exact neg_neg_left h
  | conj I φs =>
    have hneg_conj : SequentDerivable (insert (InfFormula.conj I φs).neg Γ)
        (insert (InfFormula.disj I fun i ↦ (φs i).neg) Δ) := by
      have h0 : SequentDerivable Γ
          (insert (InfFormula.conj I φs) (insert (InfFormula.disj I fun i ↦ (φs i).neg) Δ)) := by
        refine SequentDerivable.conjR fun i ↦ ?_
        have hlem : SequentDerivable (∅ : Set (InfFormula L V))
            (insert (φs i) {(φs i).neg}) := by
          have hax := (SequentDerivable.ax (∅ : Set (InfFormula L V)) ∅ (φs i)).negR
          exact hax.mono Set.Subset.rfl fun x hx ↦ by
            rcases Set.mem_insert_iff.mp hx with rfl | hx
            · exact Or.inr (Set.mem_singleton _)
            · rcases Set.mem_insert_iff.mp hx with rfl | hx
              · exact Or.inl rfl
              · exact hx.elim
        have hlem' : SequentDerivable Γ ((insert (φs i) Δ) ∪ Set.range fun j ↦ (φs j).neg) :=
          hlem.mono (Set.empty_subset Γ)
            (Set.insert_subset (Or.inl (Set.mem_insert _ _))
              (Set.singleton_subset_iff.mpr (Or.inr ⟨i, rfl⟩)))
        exact hlem'.disjR.mono Set.Subset.rfl fun x hx ↦ by
          rcases Set.mem_insert_iff.mp hx with rfl | hx
          · exact Or.inr (Set.mem_insert _ _)
          · rcases Set.mem_insert_iff.mp hx with rfl | hx
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hx)
      exact h0.negL
    exact cut_same (h.mono (Set.insert_subset_insert (Set.subset_insert _ _)) Set.Subset.rfl)
      hneg_conj
  | disj I φs =>
    have hstep : SequentDerivable (insert (InfFormula.disj I φs).neg Γ)
        (insert (InfFormula.conj I fun i ↦ (φs i).neg) Δ) := by
      refine SequentDerivable.conjR fun i ↦ ?_
      have hi : SequentDerivable (insert (φs i) Γ) (insert (InfFormula.disj I φs) Δ) :=
        (ax_of_mem (Γ := insert (φs i) Γ) (Δ := Δ ∪ Set.range φs)
          (Set.mem_insert _ _) (Or.inr ⟨i, rfl⟩)).disjR
      have hi'' : SequentDerivable (insert (φs i) (insert (InfFormula.disj I φs).neg Γ)) Δ :=
        hi.negL.mono (fun x hx ↦ by
          rcases Set.mem_insert_iff.mp hx with rfl | hx
          · exact Or.inr (Or.inl rfl)
          · rcases Set.mem_insert_iff.mp hx with rfl | hx
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hx)) Set.Subset.rfl
      exact hi''.negR
    exact cut_same (h.mono (Set.insert_subset_insert (Set.subset_insert _ _)) Set.Subset.rfl) hstep
  | all B ψ =>
    have hstep : SequentDerivable (insert (InfFormula.all B ψ).neg Γ)
        (insert (InfFormula.ex B ψ.neg) Δ) := by
      have hall : SequentDerivable Γ
          (insert (InfFormula.all B ψ) (insert (InfFormula.ex B ψ.neg) Δ)) := by
        refine SequentDerivable.allR ?_
        have hlem : SequentDerivable (∅ : Set (InfFormula L (V ⊕ B))) (insert ψ {ψ.neg}) := by
          have hax := (SequentDerivable.ax (∅ : Set (InfFormula L (V ⊕ B))) ∅ ψ).negR
          exact hax.mono Set.Subset.rfl fun x hx ↦ by
            rcases Set.mem_insert_iff.mp hx with rfl | hx
            · exact Or.inr (Set.mem_singleton _)
            · rcases Set.mem_insert_iff.mp hx with rfl | hx
              · exact Or.inl rfl
              · exact hx.elim
        have hinst : (ψ.neg.mapVar (Sum.map Sum.inl id)).inst (fun b ↦ .var (Sum.inr b)) =
            ψ.neg := by
          rw [InfFormula.inst_def, InfFormula.mapVar_def, InfFormula.subst_comp]
          convert InfFormula.subst_id ψ.neg using 1
          congr 1; funext x; cases x <;> rfl
        have hex : SequentDerivable ((InfFormula.mapVar Sum.inl) '' Γ)
            (insert ((ψ.neg.mapVar (Sum.map Sum.inl id)).inst (fun b ↦ .var (Sum.inr b)))
              (insert ψ ((InfFormula.mapVar Sum.inl) '' Δ))) := by
          rw [hinst]
          exact hlem.mono (Set.empty_subset _) fun x hx ↦ by
            rcases Set.mem_insert_iff.mp hx with rfl | hx
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Set.mem_singleton_iff.mp hx)
        have hex' := SequentDerivable.exR (fun b ↦ .var (Sum.inr b)) hex
        have hmapex : InfFormula.ex B (ψ.neg.mapVar (Sum.map (Sum.inl : V → V ⊕ B) id)) =
            (InfFormula.ex B ψ.neg).mapVar (Sum.inl : V → V ⊕ B) := by
          rw [InfFormula.mapVar_def, InfFormula.mapVar_def, InfFormula.subst_ex]
          congr 1; congr 1; funext x; cases x <;> rfl
        rw [hmapex] at hex'
        exact hex'.mono Set.Subset.rfl fun x hx ↦ by
          rcases Set.mem_insert_iff.mp hx with rfl | hx
          · exact Or.inr (Set.mem_image_of_mem _ (Set.mem_insert _ _))
          · rcases Set.mem_insert_iff.mp hx with rfl | hx
            · exact Or.inl rfl
            · obtain ⟨y, hy, rfl⟩ := hx
              exact Or.inr (Set.mem_image_of_mem _ (Or.inr hy))
      exact hall.negL
    exact cut_same (h.mono (Set.insert_subset_insert (Set.subset_insert _ _)) Set.Subset.rfl) hstep
  | ex B ψ =>
    have hstep : SequentDerivable (insert (InfFormula.ex B ψ).neg Γ)
        (insert (InfFormula.all B ψ.neg) Δ) := by
      refine SequentDerivable.allR ?_
      have hex : SequentDerivable (insert ψ ((InfFormula.mapVar Sum.inl) '' Γ))
          (insert ((InfFormula.ex B ψ).mapVar Sum.inl) ((InfFormula.mapVar Sum.inl) '' Δ)) := by
        have hmapex : (InfFormula.ex B ψ).mapVar (Sum.inl : V → V ⊕ B) =
            InfFormula.ex B (ψ.mapVar (Sum.map (Sum.inl : V → V ⊕ B) id)) := by
          rw [InfFormula.mapVar_def, InfFormula.mapVar_def, InfFormula.subst_ex]
          congr 1; congr 1; funext x; cases x <;> rfl
        rw [hmapex]
        refine SequentDerivable.exR (fun b ↦ .var (Sum.inr b)) ?_
        have hinst : (ψ.mapVar (Sum.map Sum.inl id)).inst (fun b ↦ .var (Sum.inr b)) = ψ := by
          rw [InfFormula.inst_def, InfFormula.mapVar_def, InfFormula.subst_comp]
          convert InfFormula.subst_id ψ using 1
          congr 1; funext x; cases x <;> rfl
        rw [hinst]
        exact ax_of_mem (Set.mem_insert _ _) (Set.mem_insert _ _)
      have hswap : SequentDerivable
          (insert ψ ((InfFormula.mapVar Sum.inl) '' (insert (InfFormula.ex B ψ).neg Γ)))
          ((InfFormula.mapVar Sum.inl) '' Δ) :=
        hex.negL.mono (fun x hx ↦ by
          rcases Set.mem_insert_iff.mp hx with rfl | hx
          · exact Or.inr (Set.mem_image_of_mem _ (Set.mem_insert _ _))
          · rcases Set.mem_insert_iff.mp hx with rfl | hx
            · exact Or.inl rfl
            · obtain ⟨y, hy, rfl⟩ := hx
              exact Or.inr (Set.mem_image_of_mem _ (Or.inr hy))) Set.Subset.rfl
      exact hswap.negR
    exact cut_same (h.mono (Set.insert_subset_insert (Set.subset_insert _ _)) Set.Subset.rfl) hstep

/-- Left conjunction elimination for a single conjunct. -/
theorem conjL_of_mem {V I : Type u} {Γ Δ : Set (InfFormula L V)} {φs : I → InfFormula L V}
    (i : I) (h : SequentDerivable (insert (φs i) Γ) Δ) :
    SequentDerivable (insert (.conj I φs) Γ) Δ :=
  (h.mono (Set.insert_subset (Or.inr ⟨i, rfl⟩) Set.subset_union_left) Set.Subset.rfl).conjL

/-- Symmetry of equality on the left. -/
theorem eqSymm_left {V : Type u} {Γ Δ : Set (InfFormula L V)} {t₁ t₂ : InfTerm L V}
    (h : SequentDerivable (insert (.equal t₂ t₁) Γ) Δ) :
    SequentDerivable (insert (.equal t₁ t₂) Γ) Δ :=
  cut_same (h.mono (Set.insert_subset_insert (Set.subset_insert _ _)) Set.Subset.rfl)
    ((SequentDerivable.eqSymm t₁ t₂).mono
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

/-- Equality reflexivity on the left. -/
theorem eqRefl_left {V : Type u} {Γ Δ : Set (InfFormula L V)} {t : InfTerm L V}
    (h : SequentDerivable (insert (.equal t t) Γ) Δ) :
    SequentDerivable Γ Δ :=
  cut_same h ((SequentDerivable.eqRefl t).mono (Set.empty_subset Γ)
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

/-- Single-variable equality substitution on the left. -/
theorem eqSubst_left_one {V : Type u} {Γ Δ : Set (InfFormula L V)} {u t : InfTerm L V}
    {φ : InfFormula L (V ⊕ PUnit.{u + 1})}
    (heq : (.equal u t : InfFormula L V) ∈ Γ)
    (hφ : φ.inst (fun _ ↦ t) ∈ Γ)
    (h : SequentDerivable (insert (φ.inst (fun _ ↦ u)) Γ) Δ) :
    SequentDerivable Γ Δ := by
  have hs := SequentDerivable.eqSubst (fun _ : PUnit.{u + 1} ↦ u) (fun _ ↦ t) φ
  have hsub : insert (φ.inst fun _ ↦ t) (Set.range fun _ : PUnit.{u + 1} ↦ .equal u t) ⊆ Γ := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨_, rfl⟩
    · exact hφ
    · exact heq
  exact cut_same h (hs.mono hsub (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

private theorem mapHom_image_mapVar_inl {L' : RelSignature.{u}} (f : L.Hom L')
    {V₁ B₁ : Type u} (S : Set (InfFormula L V₁)) :
    InfFormula.mapHom f '' (InfFormula.mapVar (Sum.inl : V₁ → V₁ ⊕ B₁) '' S) =
      InfFormula.mapVar (Sum.inl : V₁ → V₁ ⊕ B₁) '' (InfFormula.mapHom f '' S) := by
  ext x
  simp only [Set.mem_image, exists_exists_and_eq_and, InfFormula.mapVar_def,
    InfFormula.mapHom_subst, Function.comp_def, InfTerm.mapHom_var]

/-- Functoriality of sequent derivability along signature morphisms `h : L → L'`. -/
theorem mapHom {L' : RelSignature.{u}} (f : L.Hom L') {V : Type u} {Γ Δ : Set (InfFormula L V)}
    (h : SequentDerivable Γ Δ) :
    SequentDerivable ((InfFormula.mapHom f) '' Γ) ((InfFormula.mapHom f) '' Δ) := by
  induction h with
  | ax _ _ _ =>
    rw [Set.image_insert_eq, Set.image_insert_eq]
    exact SequentDerivable.ax _ _ _
  | cut _ _ ih₁ ih₂ =>
    rw [Set.image_insert_eq] at ih₁
    rw [Set.image_insert_eq] at ih₂
    rw [Set.image_union, Set.image_union]
    exact SequentDerivable.cut ih₁ ih₂
  | subst σ _ ih =>
    have h1 : ∀ S : Set (InfFormula L _),
        InfFormula.mapHom f '' (InfFormula.subst σ '' S) =
          InfFormula.subst (fun v ↦ (σ v).mapHom f) '' (InfFormula.mapHom f '' S) := by
      intro S; ext x
      simp only [Set.mem_image, exists_exists_and_eq_and, InfFormula.mapHom_subst]
    rw [h1, h1]
    exact SequentDerivable.subst _ ih
  | weaken _ ih =>
    rw [Set.image_union, Set.image_union]
    exact ih.weaken
  | negL _ ih => rw [Set.image_insert_eq] at ih ⊢; exact ih.negL
  | negR _ ih => rw [Set.image_insert_eq] at ih ⊢; exact ih.negR
  | conjL _ ih =>
    rw [Set.image_union, ← Set.range_comp] at ih
    rw [Set.image_insert_eq, InfFormula.mapHom_conj]
    exact ih.conjL
  | conjR _ ih =>
    rw [Set.image_insert_eq, InfFormula.mapHom_conj]
    exact SequentDerivable.conjR fun i ↦ by simpa [Set.image_insert_eq] using ih i
  | disjL _ ih =>
    rw [Set.image_insert_eq, InfFormula.mapHom_disj]
    exact SequentDerivable.disjL fun i ↦ by simpa [Set.image_insert_eq] using ih i
  | disjR _ ih =>
    rw [Set.image_union, ← Set.range_comp] at ih
    rw [Set.image_insert_eq, InfFormula.mapHom_disj]
    exact ih.disjR
  | allL _ _ ih =>
    rw [Set.image_insert_eq, InfFormula.mapHom_inst] at ih
    rw [Set.image_insert_eq, InfFormula.mapHom_all]
    exact ih.allL _
  | allR _ ih =>
    rw [Set.image_insert_eq, mapHom_image_mapVar_inl, mapHom_image_mapVar_inl] at ih
    rw [Set.image_insert_eq, InfFormula.mapHom_all]
    exact ih.allR
  | exL _ ih =>
    rw [Set.image_insert_eq, mapHom_image_mapVar_inl, mapHom_image_mapVar_inl] at ih
    rw [Set.image_insert_eq, InfFormula.mapHom_ex]
    exact ih.exL
  | exR _ _ ih =>
    rw [Set.image_insert_eq, InfFormula.mapHom_inst] at ih
    rw [Set.image_insert_eq, InfFormula.mapHom_ex]
    exact ih.exR _
  | eqRefl _ =>
    simp only [Set.image_empty, Set.image_singleton, InfFormula.mapHom_equal]
    exact SequentDerivable.eqRefl _
  | eqSymm _ _ =>
    simp only [Set.image_singleton, InfFormula.mapHom_equal]
    exact SequentDerivable.eqSymm _ _
  | eqSubst _ _ _ =>
    rw [Set.image_insert_eq, Set.image_singleton, InfFormula.mapHom_inst, InfFormula.mapHom_inst,
      ← Set.range_comp]
    exact SequentDerivable.eqSubst _ _ _

private theorem abstractExtraConsts_term_subst {C U₁ U₂ : Type u}
    (τ : U₁ → InfTerm (L.withConstants C) U₂) (t : InfTerm (L.withConstants C) U₁) :
    (t.subst τ).abstractExtraConsts =
      t.abstractExtraConsts.subst
        (Sum.elim (fun v ↦ (τ v).abstractExtraConsts) (fun c ↦ .var (Sum.inr c))) := by
  cases t with
  | var _ => rfl
  | const x => cases x <;> rfl

private theorem abstractExtraConsts_subst {C : Type u} {U₁ U₂ : Type u}
    (τ : U₁ → InfTerm (L.withConstants C) U₂) (φ : InfFormula (L.withConstants C) U₁) :
    (φ.subst τ).abstractExtraConsts =
      φ.abstractExtraConsts.subst
        (Sum.elim (fun v ↦ (τ v).abstractExtraConsts) (fun c ↦ .var (Sum.inr c))) := by
  induction φ generalizing U₂ with
  | equal t₁ t₂ =>
    simp only [InfFormula.subst_equal, InfFormula.abstractExtraConsts_equal,
      abstractExtraConsts_term_subst]
  | rel R ts =>
    simp only [InfFormula.subst_rel, InfFormula.abstractExtraConsts_rel]
    congr 1; funext a; exact abstractExtraConsts_term_subst τ (ts a)
  | neg _ ih => simp [ih]
  | conj _ _ ih => simp [ih]
  | disj _ _ ih => simp [ih]
  | all B ψ ih =>
    simp only [InfFormula.subst_all, InfFormula.abstractExtraConsts_all,
      InfFormula.mapVar_def, InfFormula.subst_comp, ih]
    congr 1; congr 1; funext x
    rcases x with (v | b) | c
    · change InfTerm.subst (InfTerm.var ∘ InfFormula.reindexAbstract)
        ((τ v).mapVar Sum.inl).abstractExtraConsts =
        ((τ v).abstractExtraConsts).mapVar Sum.inl
      cases τ v with
      | var _ => rfl
      | const y => cases y <;> rfl
    · rfl
    · rfl
  | ex B ψ ih =>
    simp only [InfFormula.subst_ex, InfFormula.abstractExtraConsts_ex,
      InfFormula.mapVar_def, InfFormula.subst_comp, ih]
    congr 1; congr 1; funext x
    rcases x with (v | b) | c
    · change InfTerm.subst (InfTerm.var ∘ InfFormula.reindexAbstract)
        ((τ v).mapVar Sum.inl).abstractExtraConsts =
        ((τ v).abstractExtraConsts).mapVar Sum.inl
      cases τ v with
      | var _ => rfl
      | const y => cases y <;> rfl
    · rfl
    · rfl

private theorem abstractExtraConsts_inst {C V₁ B₁ : Type u}
    (φ : InfFormula (L.withConstants C) (V₁ ⊕ B₁)) (ts : B₁ → InfTerm (L.withConstants C) V₁) :
    (φ.inst ts).abstractExtraConsts =
      (φ.abstractExtraConsts.mapVar InfFormula.reindexAbstract).inst
        (fun b ↦ (ts b).abstractExtraConsts) := by
  rw [InfFormula.inst_def, abstractExtraConsts_subst, InfFormula.inst_def,
    InfFormula.mapVar_def, InfFormula.subst_comp]
  congr 1; funext x
  rcases x with (v | b) | c <;> rfl

private theorem abstractExtraConsts_mapVar {C U₁ U₂ : Type u} (f : U₁ → U₂)
    (φ : InfFormula (L.withConstants C) U₁) :
    (φ.mapVar f).abstractExtraConsts = φ.abstractExtraConsts.mapVar (Sum.map f id) := by
  rw [InfFormula.mapVar_def, abstractExtraConsts_subst, InfFormula.mapVar_def]
  congr 1; funext x
  cases x <;> rfl

private theorem subst_reindex_abstractExtraConsts_mapVar_inl {C V₁ B₁ : Type u}
    (S : Set (InfFormula (L.withConstants C) V₁)) :
    InfFormula.subst (InfTerm.var ∘ (InfFormula.reindexAbstract (C := C) (V := V₁) (B := B₁))) ''
      (InfFormula.abstractExtraConsts '' (InfFormula.mapVar Sum.inl '' S)) =
      InfFormula.mapVar Sum.inl '' (InfFormula.abstractExtraConsts '' S) := by
  ext x
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun ψ ↦ and_congr_right fun _ ↦ ?_
  rw [abstractExtraConsts_mapVar, ← InfFormula.mapVar_def, InfFormula.mapVar_comp]
  have hcomp : (InfFormula.reindexAbstract (C := C) (V := V₁) (B := B₁)) ∘ Sum.map Sum.inl id =
      (Sum.inl : V₁ ⊕ C → (V₁ ⊕ C) ⊕ B₁) := by
    funext y; cases y <;> rfl
  rw [hcomp]

/-- **Constant-to-variable abstraction on sequent derivations**: if a sequent `Γ ⊢ Δ` over
`L.withConstants C` is derivable, then abstracting all constants of `C` into free variables
`V ⊕ C` produces a derivable sequent over `L`. -/
theorem abstractExtraConsts {C : Type u} {V : Type u}
    {Γ Δ : Set (InfFormula (L.withConstants C) V)} (h : SequentDerivable Γ Δ) :
    SequentDerivable (InfFormula.abstractExtraConsts '' Γ)
      (InfFormula.abstractExtraConsts '' Δ) := by
  induction h with
  | ax _ _ _ =>
    rw [Set.image_insert_eq, Set.image_insert_eq]
    exact SequentDerivable.ax _ _ _
  | cut _ _ ih₁ ih₂ =>
    rw [Set.image_insert_eq] at ih₁
    rw [Set.image_insert_eq] at ih₂
    rw [Set.image_union, Set.image_union]
    exact SequentDerivable.cut ih₁ ih₂
  | @subst V₁ W₁ Γ₁ Δ₁ σ _ ih =>
    let σ' : V₁ ⊕ C → InfTerm L (W₁ ⊕ C) :=
      Sum.elim (fun v ↦ (σ v).abstractExtraConsts) (fun c ↦ .var (Sum.inr c))
    have h1 : ∀ S : Set (InfFormula (L.withConstants C) V₁),
        InfFormula.abstractExtraConsts '' (InfFormula.subst σ '' S) =
          InfFormula.subst σ' '' (InfFormula.abstractExtraConsts '' S) := by
      intro S; ext x
      simp only [Set.mem_image, exists_exists_and_eq_and, abstractExtraConsts_subst, σ']
    rw [h1, h1]
    exact SequentDerivable.subst σ' ih
  | weaken _ ih =>
    rw [Set.image_union, Set.image_union]
    exact ih.weaken
  | negL _ ih => rw [Set.image_insert_eq] at ih ⊢; exact ih.negL
  | negR _ ih => rw [Set.image_insert_eq] at ih ⊢; exact ih.negR
  | conjL _ ih =>
    rw [Set.image_union, ← Set.range_comp] at ih
    rw [Set.image_insert_eq]; exact ih.conjL
  | conjR _ ih =>
    rw [Set.image_insert_eq]
    exact SequentDerivable.conjR fun i ↦ by simpa [Set.image_insert_eq] using ih i
  | disjL _ ih =>
    rw [Set.image_insert_eq]
    exact SequentDerivable.disjL fun i ↦ by simpa [Set.image_insert_eq] using ih i
  | disjR _ ih =>
    rw [Set.image_union, ← Set.range_comp] at ih
    rw [Set.image_insert_eq]; exact ih.disjR
  | allL _ _ ih =>
    rw [Set.image_insert_eq, abstractExtraConsts_inst] at ih
    rw [Set.image_insert_eq]; exact ih.allL _
  | @allR V₁ B₁ _ _ _ _ ih =>
    rw [Set.image_insert_eq] at ih ⊢
    have hre := ih.subst (InfTerm.var ∘ (InfFormula.reindexAbstract (C := C) (V := V₁) (B := B₁)))
    rw [Set.image_insert_eq, subst_reindex_abstractExtraConsts_mapVar_inl,
      subst_reindex_abstractExtraConsts_mapVar_inl] at hre
    exact hre.allR
  | @exL V₁ B₁ _ _ _ _ ih =>
    rw [Set.image_insert_eq] at ih ⊢
    have hre := ih.subst (InfTerm.var ∘ (InfFormula.reindexAbstract (C := C) (V := V₁) (B := B₁)))
    rw [Set.image_insert_eq, subst_reindex_abstractExtraConsts_mapVar_inl,
      subst_reindex_abstractExtraConsts_mapVar_inl] at hre
    exact hre.exL
  | exR _ _ ih =>
    rw [Set.image_insert_eq, abstractExtraConsts_inst] at ih
    rw [Set.image_insert_eq]; exact ih.exR _
  | eqRefl _ =>
    simp only [Set.image_empty, Set.image_singleton, InfFormula.abstractExtraConsts_equal]
    exact SequentDerivable.eqRefl _
  | eqSymm _ _ =>
    simp only [Set.image_singleton, InfFormula.abstractExtraConsts_equal]
    exact SequentDerivable.eqSymm _ _
  | eqSubst _ _ _ =>
    rw [Set.image_insert_eq, Set.image_singleton, abstractExtraConsts_inst,
      abstractExtraConsts_inst, ← Set.range_comp]
    exact SequentDerivable.eqSubst _ _ _

private theorem subst_mapHom_abstractExtraConsts_eq {C V W : Type u}
    (f : V → W) (ρ : C → InfTerm (L.withConstants C) W)
    (ψ : InfFormula (L.withConstants C) V)
    (hρ : ∀ c ∈ ψ.extraConstsIn, ρ c = .const (Sum.inr c)) :
    (ψ.abstractExtraConsts.mapHom (RelSignature.Hom.withConstantsInl L C)).subst
      (Sum.elim (InfTerm.var ∘ f) ρ) = ψ.mapVar f := by
  induction ψ generalizing W with
  | equal t₁ t₂ =>
    have ht : ∀ t : InfTerm (L.withConstants C) _,
        (∀ c, Sum.inr c ∈ t.constsIn → ρ c = .const (Sum.inr c)) →
        (t.abstractExtraConsts.mapHom (RelSignature.Hom.withConstantsInl L C)).subst
          (Sum.elim (InfTerm.var ∘ f) ρ) = t.mapVar f := by
      intro t ht
      cases t with
      | var _ => rfl
      | const x =>
        cases x with
        | inl _ => rfl
        | inr c => exact ht c (Set.mem_singleton _)
    simp only [InfFormula.abstractExtraConsts_equal, InfFormula.mapHom_equal,
      InfFormula.subst_equal, InfFormula.mapVar_def]
    congr 1
    · exact ht t₁ (fun c hc ↦ hρ c (Or.inl hc))
    · exact ht t₂ (fun c hc ↦ hρ c (Or.inr hc))
  | rel R ts =>
    let R₀ : L.Rel := R
    have ht : ∀ a : L.arity R₀,
        ((ts a).abstractExtraConsts.mapHom (RelSignature.Hom.withConstantsInl L C)).subst
          (Sum.elim (InfTerm.var ∘ f) ρ) = (ts a).mapVar f := by
      intro a
      cases hts : ts a with
      | var _ => rfl
      | const x =>
        cases x with
        | inl _ => rfl
        | inr c =>
          have hmem : c ∈ (InfFormula.rel R ts).extraConstsIn :=
            Set.mem_iUnion.mpr ⟨a, by rw [hts]; exact Set.mem_singleton _⟩
          exact hρ c hmem
    change (InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C)
      (InfFormula.rel R₀ fun a ↦ (ts a).abstractExtraConsts)).subst
      (Sum.elim (InfTerm.var ∘ f) ρ) = (InfFormula.rel R ts).mapVar f
    rw [InfFormula.mapHom_rel, InfFormula.subst_rel, InfFormula.mapVar_def, InfFormula.subst_rel]
    congr 1; funext a
    exact ht a
  | neg _ ih =>
    simp only [InfFormula.abstractExtraConsts_neg, InfFormula.mapHom_neg, InfFormula.subst_neg,
      InfFormula.mapVar_def]
    exact congrArg InfFormula.neg (ih f ρ hρ)
  | conj _ _ ih =>
    simp only [InfFormula.abstractExtraConsts_conj, InfFormula.mapHom_conj, InfFormula.subst_conj,
      InfFormula.mapVar_def]
    congr 1; funext i
    exact ih i f ρ (fun c hc ↦ hρ c (Set.mem_iUnion.mpr ⟨i, hc⟩))
  | disj _ _ ih =>
    simp only [InfFormula.abstractExtraConsts_disj, InfFormula.mapHom_disj, InfFormula.subst_disj,
      InfFormula.mapVar_def]
    congr 1; funext i
    exact ih i f ρ (fun c hc ↦ hρ c (Set.mem_iUnion.mpr ⟨i, hc⟩))
  | all B' χ ih =>
    have hspec := ih (Sum.map f id) (fun c ↦ (ρ c).mapVar Sum.inl)
      (fun c hc ↦ by rw [hρ c hc]; rfl)
    rw [InfFormula.mapVar_def, InfFormula.subst_all]
    simp only [InfFormula.abstractExtraConsts_all, InfFormula.mapHom_all, InfFormula.subst_all]
    congr 1
    have hL : ((χ.abstractExtraConsts.mapVar InfFormula.reindexAbstract).mapHom
        (RelSignature.Hom.withConstantsInl L C)).subst
        (InfFormula.liftSubst (Sum.elim (InfTerm.var ∘ f) ρ)) =
        (χ.abstractExtraConsts.mapHom (RelSignature.Hom.withConstantsInl L C)).subst
          (Sum.elim (InfTerm.var ∘ Sum.map f id) (fun c ↦ (ρ c).mapVar Sum.inl)) := by
      rw [InfFormula.mapVar_def, InfFormula.mapHom_subst, InfFormula.subst_comp]
      congr 1; funext x
      rcases x with (v | b') | c <;> rfl
    have hR : InfFormula.liftSubst (L := L.withConstants C) (B := B') (InfTerm.var ∘ f) =
        InfTerm.var ∘ Sum.map f id := by
      funext x; cases x <;> rfl
    rw [hL, hR, hspec, InfFormula.mapVar_def]
  | ex B' χ ih =>
    have hspec := ih (Sum.map f id) (fun c ↦ (ρ c).mapVar Sum.inl)
      (fun c hc ↦ by rw [hρ c hc]; rfl)
    rw [InfFormula.mapVar_def, InfFormula.subst_ex]
    simp only [InfFormula.abstractExtraConsts_ex, InfFormula.mapHom_ex, InfFormula.subst_ex]
    congr 1
    have hL : ((χ.abstractExtraConsts.mapVar InfFormula.reindexAbstract).mapHom
        (RelSignature.Hom.withConstantsInl L C)).subst
        (InfFormula.liftSubst (Sum.elim (InfTerm.var ∘ f) ρ)) =
        (χ.abstractExtraConsts.mapHom (RelSignature.Hom.withConstantsInl L C)).subst
          (Sum.elim (InfTerm.var ∘ Sum.map f id) (fun c ↦ (ρ c).mapVar Sum.inl)) := by
      rw [InfFormula.mapVar_def, InfFormula.mapHom_subst, InfFormula.subst_comp]
      congr 1; funext x
      rcases x with (v | b') | c <;> rfl
    have hR : InfFormula.liftSubst (L := L.withConstants C) (B := B') (InfTerm.var ∘ f) =
        InfTerm.var ∘ Sum.map f id := by
      funext x; cases x <;> rfl
    rw [hL, hR, hspec, InfFormula.mapVar_def]

private theorem fresh_consts_inst_recover {C B : Type u}
    (φ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ B))
    {cs : B → C} (hinj : Function.Injective cs)
    (hφ : ∀ b : B, cs b ∉ φ.extraConstsIn) :
    let ρ : C → InfTerm (L.withConstants C) (PEmpty.{u + 1} ⊕ B) :=
      fun c ↦ by
        classical
        exact if hc : ∃ b : B, cs b = c then .var (Sum.inr hc.choose) else .const (Sum.inr c)
    ((φ.inst (fun b ↦ .const (Sum.inr (cs b)))).abstractExtraConsts.mapHom
      (RelSignature.Hom.withConstantsInl L C)).subst (Sum.elim (InfTerm.var ∘ Sum.inl) ρ) = φ := by
  classical
  intro ρ
  rw [abstractExtraConsts_inst, InfFormula.inst_def, InfFormula.mapHom_subst,
    InfFormula.subst_comp, InfFormula.mapVar_def, InfFormula.mapHom_subst, InfFormula.subst_comp]
  have hstep : (φ.abstractExtraConsts.mapHom (RelSignature.Hom.withConstantsInl L C)).subst
      (Sum.elim (InfTerm.var ∘ id) ρ) = φ.mapVar id := by
    refine subst_mapHom_abstractExtraConsts_eq id ρ φ fun c hc ↦ ?_
    have hnc : ¬ ∃ b : B, cs b = c := fun ⟨b, hb⟩ ↦ hφ b (hb.symm ▸ hc)
    simp [ρ, hnc]
  rw [InfFormula.mapVar_id] at hstep
  convert hstep using 2
  funext x
  rcases x with (v | b) | c
  · exact v.elim
  · simp only [Function.comp_def, InfFormula.reindexAbstract_inl_inr, InfTerm.mapHom_var,
      InfTerm.subst_var, Sum.elim_inr, InfTerm.abstractExtraConsts_const_inr, ρ]
    have hex : ∃ b' : B, cs b' = cs b := ⟨b, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg (fun b' ↦ InfTerm.var (Sum.inr b')) (hinj hex.choose_spec)
  · rfl

private theorem fresh_consts_image_recover {C B : Type u}
    (S : Set (InfSentence (L.withConstants C)))
    {cs : B → C} (hS : ∀ ψ ∈ S, ∀ b : B, cs b ∉ ψ.extraConstsIn) :
    let ρ : C → InfTerm (L.withConstants C) (PEmpty.{u + 1} ⊕ B) :=
      fun c ↦ by
        classical
        exact if hc : ∃ b : B, cs b = c then .var (Sum.inr hc.choose) else .const (Sum.inr c)
    InfFormula.subst (Sum.elim (InfTerm.var ∘ Sum.inl) ρ) ''
      (InfFormula.mapHom (RelSignature.Hom.withConstantsInl L C) ''
        (InfFormula.abstractExtraConsts '' S)) = InfFormula.mapVar Sum.inl '' S := by
  classical
  intro ρ
  ext x
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun ψ ↦ and_congr_right fun hψ ↦ ?_
  have hrec : (ψ.abstractExtraConsts.mapHom (RelSignature.Hom.withConstantsInl L C)).subst
      (Sum.elim (InfTerm.var ∘ Sum.inl) ρ) = ψ.mapVar Sum.inl := by
    refine subst_mapHom_abstractExtraConsts_eq Sum.inl ρ ψ fun c hc ↦ ?_
    have hnc : ¬ ∃ b : B, cs b = c := fun ⟨b, hb⟩ ↦ hS ψ hψ b (hb.symm ▸ hc)
    simp [ρ, hnc]
  rw [hrec]

/-- **Fresh-constant existential elimination (`exL` on an injective tuple of fresh constants)**:
if `insert (φ.inst (fun b ↦ .const (Sum.inr (cs b)))) Γ ⊢ Δ` where `cs : B → C` is injective and
no `cs b` occurs in `Γ`, `Δ`, or `φ`, then `insert (.ex B φ) Γ ⊢ Δ`. -/
theorem exL_of_fresh_consts {C B : Type u} {Γ Δ : Set (InfSentence (L.withConstants C))}
    {φ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ B)}
    {cs : B → C} (hinj : Function.Injective cs)
    (hΓ : ∀ ψ ∈ Γ, ∀ b : B, cs b ∉ ψ.extraConstsIn)
    (hΔ : ∀ ψ ∈ Δ, ∀ b : B, cs b ∉ ψ.extraConstsIn)
    (hφ : ∀ b : B, cs b ∉ φ.extraConstsIn)
    (h : SequentDerivable (insert (φ.inst (fun b ↦ .const (Sum.inr (cs b)))) Γ) Δ) :
    SequentDerivable (insert (.ex B φ) Γ) Δ := by
  let ρ : C → InfTerm (L.withConstants C) (PEmpty.{u + 1} ⊕ B) :=
    fun c ↦ by
      classical
      exact if hc : ∃ b : B, cs b = c then .var (Sum.inr hc.choose) else .const (Sum.inr c)
  have hsub := ((h.abstractExtraConsts).mapHom (RelSignature.Hom.withConstantsInl L C)).subst
    (Sum.elim (InfTerm.var ∘ (Sum.inl : PEmpty.{u + 1} → PEmpty.{u + 1} ⊕ B)) ρ)
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq,
    fresh_consts_inst_recover φ hinj hφ, fresh_consts_image_recover Γ hΓ,
    fresh_consts_image_recover Δ hΔ] at hsub
  exact hsub.exL

/-- **Fresh-constant universal generalization (`allR` on an injective tuple of fresh constants)**:
if `Γ ⊢ insert (φ.inst (fun b ↦ .const (Sum.inr (cs b)))) Δ` where `cs : B → C` is injective and
no `cs b` occurs in `Γ`, `Δ`, or `φ`, then `Γ ⊢ insert (.all B φ) Δ`. -/
theorem allR_of_fresh_consts {C B : Type u} {Γ Δ : Set (InfSentence (L.withConstants C))}
    {φ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ B)}
    {cs : B → C} (hinj : Function.Injective cs)
    (hΓ : ∀ ψ ∈ Γ, ∀ b : B, cs b ∉ ψ.extraConstsIn)
    (hΔ : ∀ ψ ∈ Δ, ∀ b : B, cs b ∉ ψ.extraConstsIn)
    (hφ : ∀ b : B, cs b ∉ φ.extraConstsIn)
    (h : SequentDerivable Γ (insert (φ.inst (fun b ↦ .const (Sum.inr (cs b)))) Δ)) :
    SequentDerivable Γ (insert (.all B φ) Δ) := by
  let ρ : C → InfTerm (L.withConstants C) (PEmpty.{u + 1} ⊕ B) :=
    fun c ↦ by
      classical
      exact if hc : ∃ b : B, cs b = c then .var (Sum.inr hc.choose) else .const (Sum.inr c)
  have hsub := ((h.abstractExtraConsts).mapHom (RelSignature.Hom.withConstantsInl L C)).subst
    (Sum.elim (InfTerm.var ∘ (Sum.inl : PEmpty.{u + 1} → PEmpty.{u + 1} ⊕ B)) ρ)
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq,
    fresh_consts_inst_recover φ hinj hφ, fresh_consts_image_recover Γ hΓ,
    fresh_consts_image_recover Δ hΔ] at hsub
  exact hsub.allR

end SequentDerivable

end InfinitaryLogic
