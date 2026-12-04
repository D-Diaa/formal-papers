module

public import PaperLib.Logic.ManyValued.ThreeValued.Formula

/-!
# Intersective Mixed Consequence Relations and Constant-Free Propositional Craig Interpolation

This module extends `PaperLib.Logic.ManyValued.ThreeValued` and
`PaperLib.Logic.ManyValued.ThreeValued.Formula` with parameterized $(x, y)$-consequence,
single-formula classical and three-valued consequence characterizations, bridges between
`schemeEntails` and `EntailsXY`, classicality of strict-tolerant consequence, subclassicality,
tolerant-strict emptiness, and Constant-Free Propositional Craig Interpolation under standard Lean
axioms:

1. **General $(x, y)$-consequence (`PaperLib.ThreeValuedLogic.ThreeValuedScheme.EntailsXY`)**:
   - Multiple-conclusion satisfaction
     `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation.SatisfiesXY` and single-formula
     satisfaction `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation.SatisfiesXYSingle`
     parameterized by premise and conclusion designated sets $x, y \subseteq \mathcal{K}_3$,
     together with universal semantic entailment
     `PaperLib.ThreeValuedLogic.ThreeValuedScheme.EntailsXY`,
     `PaperLib.ThreeValuedLogic.ThreeValuedScheme.EntailsXYSingle`, and structural weakening
     (`PaperLib.ThreeValuedLogic.ThreeValuedScheme.EntailsXY.mono`).
2. **Classical propositional consequence and Constant-Free Craig Interpolation**:
   - Single-formula classical entailment
     `PaperLib.ThreeValuedLogic.PropositionalFormula.ClassicalEntailsSingle`, singleton reduction
     (`PaperLib.ThreeValuedLogic.PropositionalFormula.classicalEntails_singleton_iff`),
     satisfiability (`PaperLib.ThreeValuedLogic.PropositionalFormula.IsSatisfiable`), and
     falsifiability (`PaperLib.ThreeValuedLogic.PropositionalFormula.IsFalsifiable`).
   - Variable-sharing necessity
     (`PropositionalFormula.shared_atom_of_isSatisfiable_of_isFalsifiable`) and typeclass-free
     Constant-Free Propositional Craig Interpolation
     (`PaperLib.ThreeValuedLogic.PropositionalFormula.craig_interpolation`): whenever `φ`
     classically entails `ψ` and `(φ.atoms ∩ ψ.atoms).Nonempty`, there exists
     `χ : PropositionalFormula V` with `χ.atoms ⊆ φ.atoms ∩ ψ.atoms` interpolated between `φ` and
     `ψ`.
3. **Intersective mixed consequence bridges, classicality, subclassicality, and emptiness**:
   - Exact cardinality `PaperLib.ThreeValuedLogic.ThreeValuedConsequence.card_eq_five`,
     single-formula consequence `PaperLib.ThreeValuedLogic.schemeEntailsSingle`, exact bridges to
     `EntailsXY` (`schemeEntails_eq_entailsXY_ss`, `_tt`, `_st`, `_ts`), union weakening
     (`PaperLib.ThreeValuedLogic.schemeEntails_union`), single-formula truth-value
     characterizations, and the truth-order characterization of `.ssInterTt`
     (`PaperLib.ThreeValuedLogic.schemeEntailsSingle_ssInterTt_iff_le`).
   - Classicality of strict-tolerant consequence
     (`PaperLib.ThreeValuedLogic.schemeEntails_st_iff_classicalEntails`,
     `PaperLib.ThreeValuedLogic.schemeEntailsSingle_st_iff_classicalEntailsSingle`), satisfiability
     and falsifiability bridges across all Boolean normal monotonic schemes
     (`PaperLib.ThreeValuedLogic.ThreeValuedScheme.exists_eval_eq_top_iff_isSatisfiable`,
     `PaperLib.ThreeValuedLogic.ThreeValuedScheme.exists_eval_eq_bot_iff_isFalsifiable`),
     cross-scheme subclassicality of `.ss` and `.tt` relative to `.st`, and unconditional emptiness
     of tolerant-strict consequence `.ts` (`PaperLib.ThreeValuedLogic.not_schemeEntails_ts`,
     `PaperLib.ThreeValuedLogic.not_schemeEntailsSingle_ts`).

## Main definitions

- `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation.SatisfiesXY`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation.SatisfiesXYSingle`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.EntailsXY`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.EntailsXYSingle`:
  general $(x, y)$-satisfaction and entailment over `PropositionalFormula`.
- `PaperLib.ThreeValuedLogic.PropositionalFormula.ClassicalEntailsSingle`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.IsSatisfiable`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.IsFalsifiable`:
  single-formula classical consequence, satisfiability, and falsifiability.
- `PaperLib.ThreeValuedLogic.schemeEntailsSingle`:
  single-formula intersective mixed consequence over `ThreeValuedConsequence`.

## Main results

- `PaperLib.ThreeValuedLogic.PropositionalFormula.shared_atom_of_isSatisfiable_of_isFalsifiable`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.craig_interpolation`:
  variable sharing and Constant-Free Propositional Craig Interpolation.
- `PaperLib.ThreeValuedLogic.ThreeValuedConsequence.card_eq_five`,
  `PaperLib.ThreeValuedLogic.schemeEntails_eq_entailsXY_ss`,
  `PaperLib.ThreeValuedLogic.schemeEntails_eq_entailsXY_tt`,
  `PaperLib.ThreeValuedLogic.schemeEntails_eq_entailsXY_st`,
  `PaperLib.ThreeValuedLogic.schemeEntails_eq_entailsXY_ts`,
  `PaperLib.ThreeValuedLogic.schemeEntails_union`,
  `PaperLib.ThreeValuedLogic.schemeEntailsSingle_ssInterTt_iff_le`:
  cardinality of `ThreeValuedConsequence`, bridges to `EntailsXY`, union weakening, and truth-order
  characterization of $\mathrm{ss} \cap \mathrm{tt}$.
- `PaperLib.ThreeValuedLogic.schemeEntails_st_iff_classicalEntails`,
  `PaperLib.ThreeValuedLogic.schemeEntailsSingle_st_iff_classicalEntailsSingle`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.exists_eval_eq_top_iff_isSatisfiable`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.exists_eval_eq_bot_iff_isFalsifiable`,
  `PaperLib.ThreeValuedLogic.schemeEntails_st_of_schemeEntails_ss`,
  `PaperLib.ThreeValuedLogic.schemeEntails_st_of_schemeEntails_tt`,
  `PaperLib.ThreeValuedLogic.not_schemeEntails_ts`,
  `PaperLib.ThreeValuedLogic.not_schemeEntailsSingle_ts`:
  classicality of strict-tolerant consequence, cross-scheme subclassicality of `.ss` and `.tt`, and
  emptiness of `.ts` under standard Lean axioms.

## References

- B. Da Ré, D. Szmuc, E. Chemla, and P. Égré, *On three-valued presentations of classical logic*,
  The Review of Symbolic Logic **17** (2024), no. 3, 682–704, `DOI: 10.1017/s1755020323000114`.
- P. Cobreros, P. Égré, D. Ripley, and R. van Rooij, *Tolerant, Classical, Strict*, Journal of
  Philosophical Logic **41** (2012), no. 2, 347–385, `DOI: 10.1007/s10992-010-9165-z`.
- W. Craig, *Three uses of the Herbrand–Gentzen theorem in relating model theory and proof
  theory*, Journal of Symbolic Logic (1957), `DOI: 10.2307/2963594`.
- S. C. Kleene, *Introduction to Metamathematics*, North-Holland, 1952.
-/

public section

namespace PaperLib.ThreeValuedLogic

open PaperLib.KleeneThreeChain

/-! ### Parameterized $(x, y)$-consequence -/

namespace ThreeValuedScheme

namespace Valuation

variable {X : ThreeValuedScheme} {V : Type*}

/-- A three-valued valuation `v` $(x, y)$-satisfies the multiple-conclusion sequent `Γ ⊳ Δ` when
having `v γ ∈ x` for every premise `γ ∈ Γ` implies `v δ ∈ y` for some conclusion `δ ∈ Δ`. -/
@[expose] def SatisfiesXY (v : X.Valuation V) (x y : Set KleeneThreeChain)
    (Γ Δ : Set (PropositionalFormula V)) : Prop :=
  (∀ γ ∈ Γ, v γ ∈ x) → ∃ δ ∈ Δ, v δ ∈ y

/-- Logical characterization of `ThreeValuedScheme.Valuation.SatisfiesXY`. -/
@[grind =]
theorem satisfiesXY_iff (v : X.Valuation V) (x y : Set KleeneThreeChain)
    (Γ Δ : Set (PropositionalFormula V)) :
    v.SatisfiesXY x y Γ Δ ↔ ((∀ γ ∈ Γ, v γ ∈ x) → ∃ δ ∈ Δ, v δ ∈ y) :=
  Iff.rfl

/-- Single-formula $(x, y)$-satisfaction `v φ ∈ x → v ψ ∈ y`. -/
@[expose] def SatisfiesXYSingle (v : X.Valuation V) (x y : Set KleeneThreeChain)
    (φ ψ : PropositionalFormula V) : Prop :=
  v φ ∈ x → v ψ ∈ y

/-- Logical characterization of `ThreeValuedScheme.Valuation.SatisfiesXYSingle`. -/
@[grind =]
theorem satisfiesXYSingle_iff (v : X.Valuation V) (x y : Set KleeneThreeChain)
    (φ ψ : PropositionalFormula V) :
    v.SatisfiesXYSingle x y φ ψ ↔ (v φ ∈ x → v ψ ∈ y) :=
  Iff.rfl

/-- Singleton-set `SatisfiesXY` reduces to `SatisfiesXYSingle`. -/
@[simp, grind =]
theorem satisfiesXY_singleton_iff (v : X.Valuation V) (x y : Set KleeneThreeChain)
    (φ ψ : PropositionalFormula V) :
    v.SatisfiesXY x y {φ} {ψ} ↔ v.SatisfiesXYSingle x y φ ψ := by
  simp [SatisfiesXY, SatisfiesXYSingle]

end Valuation

section EntailsXY

variable {V : Type*}

/-- Parameterized multiple-conclusion $(x, y)$-consequence under a three-valued scheme `X`: every
`X`-valuation $(x, y)$-satisfies `Γ ⊳ Δ`. -/
@[expose] def EntailsXY (X : ThreeValuedScheme) (x y : Set KleeneThreeChain)
    (Γ Δ : Set (PropositionalFormula V)) : Prop :=
  ∀ v : X.Valuation V, v.SatisfiesXY x y Γ Δ

/-- Logical characterization of `ThreeValuedScheme.EntailsXY`. -/
@[grind =]
theorem entailsXY_iff (X : ThreeValuedScheme) (x y : Set KleeneThreeChain)
    (Γ Δ : Set (PropositionalFormula V)) :
    X.EntailsXY x y Γ Δ ↔ ∀ v : X.Valuation V, (∀ γ ∈ Γ, v γ ∈ x) → ∃ δ ∈ Δ, v δ ∈ y :=
  Iff.rfl

/-- Parameterized single-formula $(x, y)$-consequence under a three-valued scheme `X`. -/
@[expose] def EntailsXYSingle (X : ThreeValuedScheme) (x y : Set KleeneThreeChain)
    (φ ψ : PropositionalFormula V) : Prop :=
  ∀ v : X.Valuation V, v.SatisfiesXYSingle x y φ ψ

/-- Logical characterization of `ThreeValuedScheme.EntailsXYSingle`. -/
@[grind =]
theorem entailsXYSingle_iff (X : ThreeValuedScheme) (x y : Set KleeneThreeChain)
    (φ ψ : PropositionalFormula V) :
    X.EntailsXYSingle x y φ ψ ↔ ∀ v : X.Valuation V, v φ ∈ x → v ψ ∈ y :=
  Iff.rfl

/-- Singleton-set `EntailsXY` coincides with `EntailsXYSingle`. -/
@[simp, grind =]
theorem entailsXY_singleton_iff (X : ThreeValuedScheme) (x y : Set KleeneThreeChain)
    (φ ψ : PropositionalFormula V) :
    X.EntailsXY x y {φ} {ψ} ↔ X.EntailsXYSingle x y φ ψ := by
  simp [EntailsXY, EntailsXYSingle]

/-- Structural weakening for multiple-conclusion $(x, y)$-consequence. -/
theorem EntailsXY.mono {X : ThreeValuedScheme} {x y : Set KleeneThreeChain}
    {Γ Γ' Δ Δ' : Set (PropositionalFormula V)} (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (hent : X.EntailsXY x y Γ Δ) : X.EntailsXY x y Γ' Δ' := by
  intro v hΓ'
  obtain ⟨δ, hδ, hvδ⟩ := hent v fun γ hγ ↦ hΓ' γ (hΓ hγ)
  exact ⟨δ, hΔ hδ, hvδ⟩

end EntailsXY

end ThreeValuedScheme

/-! ### Classical propositional consequence and Constant-Free Craig Interpolation -/

namespace PropositionalFormula

section ClassicalConsequence

variable {V : Type*}

/-- Classical single-formula propositional entailment `φ ⊨_CL ψ`. -/
@[expose] def ClassicalEntailsSingle (φ ψ : PropositionalFormula V) : Prop :=
  ∀ b : V → Bool, φ.evalBool b = true → ψ.evalBool b = true

/-- Logical characterization of `PropositionalFormula.ClassicalEntailsSingle`. -/
@[grind =]
theorem classicalEntailsSingle_iff (φ ψ : PropositionalFormula V) :
    ClassicalEntailsSingle φ ψ ↔ ∀ b : V → Bool, φ.evalBool b = true → ψ.evalBool b = true :=
  Iff.rfl

/-- Singleton-set `classicalEntails` coincides with `ClassicalEntailsSingle`. -/
@[simp, grind =]
theorem classicalEntails_singleton_iff (φ ψ : PropositionalFormula V) :
    classicalEntails {φ} {ψ} ↔ ClassicalEntailsSingle φ ψ := by
  simp [classicalEntails_iff, ClassicalEntailsSingle]

/-- Classical satisfiability of a constant-free propositional formula `φ`. -/
@[expose] def IsSatisfiable (φ : PropositionalFormula V) : Prop :=
  ∃ b : V → Bool, φ.evalBool b = true

/-- Logical characterization of `PropositionalFormula.IsSatisfiable`. -/
@[grind =]
theorem isSatisfiable_iff (φ : PropositionalFormula V) :
    φ.IsSatisfiable ↔ ∃ b : V → Bool, φ.evalBool b = true :=
  Iff.rfl

/-- Classical falsifiability (non-tautology) of a constant-free propositional formula `ψ`. -/
@[expose] def IsFalsifiable (ψ : PropositionalFormula V) : Prop :=
  ∃ b : V → Bool, ψ.evalBool b = false

/-- Logical characterization of `PropositionalFormula.IsFalsifiable`. -/
@[grind =]
theorem isFalsifiable_iff (ψ : PropositionalFormula V) :
    ψ.IsFalsifiable ↔ ∃ b : V → Bool, ψ.evalBool b = false :=
  Iff.rfl

/-- Variable-sharing lemma: if `φ` is classically satisfiable, `ψ` is classically falsifiable, and
`φ` classically entails `ψ`, then `φ` and `ψ` share at least one propositional atom. -/
theorem shared_atom_of_isSatisfiable_of_isFalsifiable {φ ψ : PropositionalFormula V}
    (hsat : φ.IsSatisfiable) (hfals : ψ.IsFalsifiable) (hent : ClassicalEntailsSingle φ ψ) :
    (φ.atoms ∩ ψ.atoms).Nonempty := by
  classical
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  obtain ⟨b₁, hb₁⟩ := hsat
  obtain ⟨b₂, hb₂⟩ := hfals
  let b : V → Bool := fun p ↦ if p ∈ φ.atoms then b₁ p else b₂ p
  have hφ : φ.evalBool b = true := by
    rw [evalBool_congr (b' := b₁) (fun p hp ↦ by simp only [b, hp, ↓reduceIte])]
    exact hb₁
  have hψ_false : ψ.evalBool b = false := by
    rw [evalBool_congr (b' := b₂) (fun p hp ↦ by
      have hpφ : p ∉ φ.atoms := fun hpφ ↦ by
        have hmem : p ∈ (∅ : Set V) := hdisj ▸ ⟨hpφ, hp⟩
        exact hmem.elim
      simp only [b, hpφ, ↓reduceIte])]
    exact hb₂
  have hψ_true : ψ.evalBool b = true := hent b hφ
  rw [hψ_false] at hψ_true
  exact Bool.false_ne_true hψ_true

/-- **Constant-Free Propositional Craig Interpolation**: for any variable type `V` and formulas
`φ ψ : PropositionalFormula V` sharing at least one atom such that `φ` classically entails `ψ`,
there exists an interpolant `χ : PropositionalFormula V` with `χ.atoms ⊆ φ.atoms ∩ ψ.atoms` such
that `φ` classically entails `χ` and `χ` classically entails `ψ`. -/
theorem craig_interpolation {φ ψ : PropositionalFormula V}
    (hshared : (φ.atoms ∩ ψ.atoms).Nonempty)
    (hent : ClassicalEntailsSingle φ ψ) :
    ∃ χ : PropositionalFormula V,
      χ.atoms ⊆ φ.atoms ∩ ψ.atoms ∧
      ClassicalEntailsSingle φ χ ∧
      ClassicalEntailsSingle χ ψ := by
  classical
  by_cases hsat : φ.IsSatisfiable
  · obtain ⟨b₀, hb₀⟩ := hsat
    let hfin : (φ.atoms ∩ ψ.atoms).Finite := φ.atoms_finite.inter_of_left ψ.atoms
    let A : Finset V := hfin.toFinset
    have hA_mem : ∀ {p : V}, p ∈ A ↔ p ∈ φ.atoms ∩ ψ.atoms := fun {p} ↦ hfin.mem_toFinset
    have hA_nonempty : A.Nonempty := by
      obtain ⟨p, hp⟩ := hshared
      exact ⟨p, hA_mem.mpr hp⟩
    let enumA : List A := Finset.univ.toList
    have henumA_ne : enumA ≠ [] := by
      obtain ⟨p, hp⟩ := hA_nonempty
      exact List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_univ ⟨p, hp⟩))
    let lit (σ : A → Bool) (a : A) : PropositionalFormula V :=
      if σ a then .atom a.1 else .neg (.atom a.1)
    have hlit_atoms : ∀ (σ : A → Bool) (a : A), (lit σ a).atoms ⊆ φ.atoms ∩ ψ.atoms := by
      intro σ a q hq
      dsimp only [lit] at hq
      split_ifs at hq <;> simp only [atoms_atom, atoms_neg, Set.mem_singleton_iff] at hq
      · exact hq ▸ hA_mem.mp a.2
      · exact hq ▸ hA_mem.mp a.2
    have hlit_eval : ∀ (σ : A → Bool) (a : A) (b : V → Bool),
        (lit σ a).evalBool b = true ↔ b a.1 = σ a := by
      intro σ a b
      dsimp only [lit]
      cases hσ : σ a <;> cases hb : b a.1 <;> simp [hb]
    let minterm (σ : A → Bool) : PropositionalFormula V :=
      conjList (enumA.map (lit σ)) (mt List.map_eq_nil_iff.mp henumA_ne)
    have hminterm_atoms : ∀ σ : A → Bool, (minterm σ).atoms ⊆ φ.atoms ∩ ψ.atoms := by
      intro σ
      rw [atoms_conjList_subset_iff]
      rintro θ hθ
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hθ
      exact hlit_atoms σ a
    have hminterm_eval : ∀ (σ : A → Bool) (b : V → Bool),
        (minterm σ).evalBool b = true ↔ ∀ a : A, b a.1 = σ a := by
      intro σ b
      simp only [minterm, evalBool_conjList_eq_true_iff, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
      exact ⟨fun h a ↦ (hlit_eval σ a b).mp (h a (Finset.mem_toList.mpr (Finset.mem_univ a))),
        fun h a _ ↦ (hlit_eval σ a b).mpr (h a)⟩
    let M : Finset (A → Bool) :=
      Finset.univ.filter fun σ ↦ ∃ b : V → Bool, φ.evalBool b = true ∧ ∀ a : A, b a.1 = σ a
    have hσ₀_mem : (fun a : A ↦ b₀ a.1) ∈ M :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₀, hb₀, fun _ ↦ rfl⟩
    have hM_ne : M.toList ≠ [] :=
      List.ne_nil_of_mem (Finset.mem_toList.mpr hσ₀_mem)
    let χ : PropositionalFormula V :=
      disjList (M.toList.map minterm) (mt List.map_eq_nil_iff.mp hM_ne)
    refine ⟨χ, ?_, ?_, ?_⟩
    · rw [atoms_disjList_subset_iff]
      rintro θ hθ
      obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hθ
      exact hminterm_atoms σ
    · intro b hb
      simp only [χ, evalBool_disjList_eq_true_iff, List.mem_map]
      refine ⟨minterm (fun a ↦ b a.1), ⟨fun a ↦ b a.1, ?_, rfl⟩,
        (hminterm_eval (fun a ↦ b a.1) b).mpr fun _ ↦ rfl⟩
      exact Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, fun _ ↦ rfl⟩)
    · intro b₂ hχ
      simp only [χ, evalBool_disjList_eq_true_iff, List.mem_map] at hχ
      obtain ⟨-, ⟨σ, hσ_list, rfl⟩, hb₂_σ⟩ := hχ
      have hσ_M : σ ∈ M := Finset.mem_toList.mp hσ_list
      obtain ⟨-, b₁, hb₁, hb₁_σ⟩ := Finset.mem_filter.mp hσ_M
      have hb₂_eq : ∀ a : A, b₂ a.1 = σ a := (hminterm_eval σ b₂).mp hb₂_σ
      let b : V → Bool := fun p ↦ if p ∈ φ.atoms then b₁ p else b₂ p
      have hφ_b : φ.evalBool b = true := by
        rw [evalBool_congr (b' := b₁) (fun p hp ↦ by simp only [b, hp, ↓reduceIte])]
        exact hb₁
      have hψ_b : ψ.evalBool b = true := hent b hφ_b
      rw [← evalBool_congr (b := b) (b' := b₂)]
      · exact hψ_b
      · intro p hpψ
        dsimp only [b]
        split_ifs with hpφ
        · have hpA : p ∈ A := hA_mem.mpr ⟨hpφ, hpψ⟩
          exact (hb₁_σ ⟨p, hpA⟩).trans (hb₂_eq ⟨p, hpA⟩).symm
        · rfl
  · obtain ⟨p, hp⟩ := hshared
    refine ⟨.conj (.atom p) (.neg (.atom p)), ?_, ?_, ?_⟩
    · simp only [atoms_conj, atoms_atom, atoms_neg, Set.union_self, Set.singleton_subset_iff]
      exact hp
    · intro b hb
      exact absurd ⟨b, hb⟩ hsat
    · intro b hb
      simp only [evalBool_conj, evalBool_atom, evalBool_neg, Bool.and_not_self] at hb
      exact absurd hb Bool.false_ne_true

end ClassicalConsequence

end PropositionalFormula

/-! ### Intersective mixed consequence bridges and characterizations -/

namespace ThreeValuedConsequence

/-- There are exactly $5$ intersective mixed consequence standards in `ThreeValuedConsequence`. -/
theorem card_eq_five : Fintype.card ThreeValuedConsequence = 5 :=
  rfl

end ThreeValuedConsequence

section MixedConsequence

variable {V : Type*}

/-- Single-formula consequence `φ ⊨_kind^X ψ` defined as `schemeEntails kind X {φ} {ψ}`. -/
@[expose] def schemeEntailsSingle (kind : ThreeValuedConsequence) (X : ThreeValuedScheme)
    (φ ψ : PropositionalFormula V) : Prop :=
  schemeEntails kind X {φ} {ψ}

/-- Multiple-conclusion `.ss`-consequence coincides with `(strictSet, strictSet)`-entailment. -/
theorem schemeEntails_eq_entailsXY_ss (X : ThreeValuedScheme)
    (Γ Δ : Set (PropositionalFormula V)) :
    schemeEntails .ss X Γ Δ = X.EntailsXY strictSet strictSet Γ Δ := by
  apply propext
  simp only [schemeEntails_ss_iff, ThreeValuedScheme.entailsXY_iff, mem_strictSet_iff,
    ThreeValuedScheme.Valuation.eval_eq_evalScheme]
  exact ⟨fun h v ↦ h v.assign, fun h w ↦ h ⟨w⟩⟩

/-- Multiple-conclusion `.tt`-consequence coincides with `(tolerantSet, tolerantSet)`-entailment. -/
theorem schemeEntails_eq_entailsXY_tt (X : ThreeValuedScheme)
    (Γ Δ : Set (PropositionalFormula V)) :
    schemeEntails .tt X Γ Δ = X.EntailsXY tolerantSet tolerantSet Γ Δ := by
  apply propext
  simp only [schemeEntails_tt_iff, ThreeValuedScheme.entailsXY_iff,
    mem_tolerantSet_iff_isDesignated, ThreeValuedScheme.Valuation.eval_eq_evalScheme]
  exact ⟨fun h v ↦ h v.assign, fun h w ↦ h ⟨w⟩⟩

/-- Multiple-conclusion `.st`-consequence coincides with `(strictSet, tolerantSet)`-entailment. -/
theorem schemeEntails_eq_entailsXY_st (X : ThreeValuedScheme)
    (Γ Δ : Set (PropositionalFormula V)) :
    schemeEntails .st X Γ Δ = X.EntailsXY strictSet tolerantSet Γ Δ := by
  apply propext
  simp only [schemeEntails_st_iff, ThreeValuedScheme.entailsXY_iff, mem_strictSet_iff,
    mem_tolerantSet_iff_isDesignated, ThreeValuedScheme.Valuation.eval_eq_evalScheme]
  exact ⟨fun h v ↦ h v.assign, fun h w ↦ h ⟨w⟩⟩

/-- Multiple-conclusion `.ts`-consequence coincides with `(tolerantSet, strictSet)`-entailment. -/
theorem schemeEntails_eq_entailsXY_ts (X : ThreeValuedScheme)
    (Γ Δ : Set (PropositionalFormula V)) :
    schemeEntails .ts X Γ Δ = X.EntailsXY tolerantSet strictSet Γ Δ := by
  apply propext
  simp only [schemeEntails_ts_iff, ThreeValuedScheme.entailsXY_iff, mem_strictSet_iff,
    mem_tolerantSet_iff_isDesignated, ThreeValuedScheme.Valuation.eval_eq_evalScheme]
  exact ⟨fun h v ↦ h v.assign, fun h w ↦ h ⟨w⟩⟩

/-- Union weakening: `schemeEntails kind X Γ Δ` extends to
`schemeEntails kind X (Γ ∪ Γ') (Δ ∪ Δ')`. -/
theorem schemeEntails_union {kind : ThreeValuedConsequence} {X : ThreeValuedScheme}
    {Γ Γ' Δ Δ' : Set (PropositionalFormula V)} (hent : schemeEntails kind X Γ Δ) :
    schemeEntails kind X (Γ ∪ Γ') (Δ ∪ Δ') :=
  schemeEntails_mono hent Set.subset_union_left Set.subset_union_left

/-- Explicit truth-value characterization of single-formula `.ss`-consequence. -/
@[grind =]
theorem schemeEntailsSingle_ss_iff (X : ThreeValuedScheme) (φ ψ : PropositionalFormula V) :
    schemeEntailsSingle .ss X φ ψ ↔ ∀ v : X.Valuation V, v φ = .top → v ψ = .top := by
  rw [schemeEntailsSingle, schemeEntails_eq_entailsXY_ss, ThreeValuedScheme.entailsXY_singleton_iff,
    ThreeValuedScheme.entailsXYSingle_iff]
  simp only [mem_strictSet_iff]

/-- Explicit truth-value characterization of single-formula `.tt`-consequence. -/
@[grind =]
theorem schemeEntailsSingle_tt_iff (X : ThreeValuedScheme) (φ ψ : PropositionalFormula V) :
    schemeEntailsSingle .tt X φ ψ ↔ ∀ v : X.Valuation V, v φ ≠ .bot → v ψ ≠ .bot := by
  rw [schemeEntailsSingle, schemeEntails_eq_entailsXY_tt, ThreeValuedScheme.entailsXY_singleton_iff,
    ThreeValuedScheme.entailsXYSingle_iff]
  simp only [mem_tolerantSet_iff]

/-- Explicit truth-value characterization of single-formula `.st`-consequence. -/
@[grind =]
theorem schemeEntailsSingle_st_iff (X : ThreeValuedScheme) (φ ψ : PropositionalFormula V) :
    schemeEntailsSingle .st X φ ψ ↔ ∀ v : X.Valuation V, v φ = .top → v ψ ≠ .bot := by
  rw [schemeEntailsSingle, schemeEntails_eq_entailsXY_st, ThreeValuedScheme.entailsXY_singleton_iff,
    ThreeValuedScheme.entailsXYSingle_iff]
  simp only [mem_strictSet_iff, mem_tolerantSet_iff]

/-- Explicit truth-value characterization of single-formula `.ts`-consequence. -/
@[grind =]
theorem schemeEntailsSingle_ts_iff (X : ThreeValuedScheme) (φ ψ : PropositionalFormula V) :
    schemeEntailsSingle .ts X φ ψ ↔ ∀ v : X.Valuation V, v φ ≠ .bot → v ψ = .top := by
  rw [schemeEntailsSingle, schemeEntails_eq_entailsXY_ts, ThreeValuedScheme.entailsXY_singleton_iff,
    ThreeValuedScheme.entailsXYSingle_iff]
  simp only [mem_strictSet_iff, mem_tolerantSet_iff]

/-- Explicit conjunction characterization of single-formula `.ssInterTt`-consequence. -/
@[grind =]
theorem schemeEntailsSingle_ssInterTt_iff (X : ThreeValuedScheme) (φ ψ : PropositionalFormula V) :
    schemeEntailsSingle .ssInterTt X φ ψ ↔
      schemeEntailsSingle .ss X φ ψ ∧ schemeEntailsSingle .tt X φ ψ :=
  schemeEntails_ssInterTt_iff_and X {φ} {ψ}

/-- Truth-order characterization of single-formula `.ssInterTt`-consequence: `φ` entails `ψ` under
`ThreeValuedConsequence.ssInterTt` if and only if `v φ ≤ v ψ` in `KleeneThreeChain` for every
`X`-valuation `v`. -/
theorem schemeEntailsSingle_ssInterTt_iff_le (X : ThreeValuedScheme)
    (φ ψ : PropositionalFormula V) :
    schemeEntailsSingle .ssInterTt X φ ψ ↔ ∀ v : X.Valuation V, v φ ≤ v ψ := by
  simp_rw [schemeEntailsSingle_ssInterTt_iff, schemeEntailsSingle_ss_iff,
    schemeEntailsSingle_tt_iff, le_iff_strictSet_and_tolerantSet, mem_strictSet_iff,
    mem_tolerantSet_iff, forall_and]

/-! ### Classicality of `st`, satisfiability/falsifiability bridges, subclassicality, and `ts`
emptiness -/

/-- Under any Boolean normal scheme `X`, strict-tolerant consequence `schemeEntails .st X Γ Δ`
implies classical consequence `PropositionalFormula.classicalEntails Γ Δ`. -/
theorem ThreeValuedScheme.IsBooleanNormal.classicalEntails_of_schemeEntails_st
    {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) {Γ Δ : Set (PropositionalFormula V)}
    (hst : schemeEntails .st X Γ Δ) :
    PropositionalFormula.classicalEntails Γ Δ := by
  intro b hΓ
  rw [schemeEntails_eq_entailsXY_st, ThreeValuedScheme.entailsXY_iff] at hst
  obtain ⟨δ, hδ, hvδ⟩ := hst (ThreeValuedScheme.Valuation.ofBool X b) fun γ hγ ↦ by
    rw [mem_strictSet_iff, hbn.eval_ofBool, hΓ γ hγ, fromBool_true]
  refine ⟨δ, hδ, ?_⟩
  rw [mem_tolerantSet_iff, hbn.eval_ofBool, ne_eq, fromBool_eq_bot_iff, Bool.not_eq_false] at hvδ
  exact hvδ

/-- Under any Boolean normal scheme `X`, strict-strict consequence `schemeEntails .ss X Γ Δ`
implies classical consequence `PropositionalFormula.classicalEntails Γ Δ`. -/
theorem ThreeValuedScheme.IsBooleanNormal.classicalEntails_of_schemeEntails_ss
    {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) {Γ Δ : Set (PropositionalFormula V)}
    (hss : schemeEntails .ss X Γ Δ) :
    PropositionalFormula.classicalEntails Γ Δ := by
  intro b hΓ
  rw [schemeEntails_eq_entailsXY_ss, ThreeValuedScheme.entailsXY_iff] at hss
  obtain ⟨δ, hδ, hvδ⟩ := hss (ThreeValuedScheme.Valuation.ofBool X b) fun γ hγ ↦ by
    rw [mem_strictSet_iff, hbn.eval_ofBool, hΓ γ hγ, fromBool_true]
  refine ⟨δ, hδ, ?_⟩
  rwa [mem_strictSet_iff, hbn.eval_ofBool, fromBool_eq_top_iff] at hvδ

/-- Under any Boolean normal scheme `X`, tolerant-tolerant consequence `schemeEntails .tt X Γ Δ`
implies classical consequence `PropositionalFormula.classicalEntails Γ Δ`. -/
theorem ThreeValuedScheme.IsBooleanNormal.classicalEntails_of_schemeEntails_tt
    {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) {Γ Δ : Set (PropositionalFormula V)}
    (htt : schemeEntails .tt X Γ Δ) :
    PropositionalFormula.classicalEntails Γ Δ := by
  intro b hΓ
  rw [schemeEntails_eq_entailsXY_tt, ThreeValuedScheme.entailsXY_iff] at htt
  obtain ⟨δ, hδ, hvδ⟩ := htt (ThreeValuedScheme.Valuation.ofBool X b) fun γ hγ ↦ by
    rw [mem_tolerantSet_iff, hbn.eval_ofBool, hΓ γ hγ, fromBool_true]
    decide
  refine ⟨δ, hδ, ?_⟩
  rw [mem_tolerantSet_iff, hbn.eval_ofBool, ne_eq, fromBool_eq_bot_iff, Bool.not_eq_false] at hvδ
  exact hvδ

private lemma eval_classicalSharpening {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (v : X.Valuation V) (φ : PropositionalFormula V) :
    v.classicalSharpening φ = fromBool (φ.evalBool v.toBool) := by
  have h : v.classicalSharpening = ThreeValuedScheme.Valuation.ofBool X v.toBool := by
    ext p
    simp
  rw [h, hbn.eval_ofBool]

/-- **Classicality of Strict-Tolerant Consequence**: for any Boolean normal, informationally
monotonic three-valued scheme `X`, multiple-conclusion strict-tolerant consequence
`schemeEntails .st X Γ Δ` coincides with classical propositional consequence
`PropositionalFormula.classicalEntails Γ Δ`. -/
theorem schemeEntails_st_iff_classicalEntails {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) (Γ Δ : Set (PropositionalFormula V)) :
    schemeEntails .st X Γ Δ ↔ PropositionalFormula.classicalEntails Γ Δ := by
  refine ⟨hbn.classicalEntails_of_schemeEntails_st, fun hcl ↦ ?_⟩
  rw [schemeEntails_eq_entailsXY_st, ThreeValuedScheme.entailsXY_iff]
  intro v hΓ
  have hΓ_cl : ∀ γ ∈ Γ, γ.evalBool v.toBool = true := by
    intro γ hγ
    have hγ_top : v γ = .top := (mem_strictSet_iff (v γ)).mp (hΓ γ hγ)
    have hsharp : v.classicalSharpening γ = .top := by
      rw [hmono.eval_eq_of_ne_mid_of_isPartialSharpening
        (by rw [hγ_top]; decide) (v.isPartialSharpening_classicalSharpening γ.atoms)]
      exact hγ_top
    rwa [eval_classicalSharpening hbn v γ, fromBool_eq_top_iff] at hsharp
  obtain ⟨δ, hδ, hδ_true⟩ := hcl v.toBool hΓ_cl
  refine ⟨δ, hδ, (mem_tolerantSet_iff (v δ)).mpr fun hbot ↦ ?_⟩
  have hsharp_bot : v.classicalSharpening δ = .bot := by
    rw [hmono.eval_eq_of_ne_mid_of_isPartialSharpening
      (by rw [hbot]; decide) (v.isPartialSharpening_classicalSharpening δ.atoms)]
    exact hbot
  rw [eval_classicalSharpening hbn v δ, hδ_true, fromBool_true] at hsharp_bot
  exact absurd hsharp_bot (by decide)

/-- Single-formula classicality of strict-tolerant consequence: for any Boolean normal,
informationally monotonic scheme `X`, `schemeEntailsSingle .st X φ ψ` coincides with
`PropositionalFormula.ClassicalEntailsSingle φ ψ`. -/
theorem schemeEntailsSingle_st_iff_classicalEntailsSingle {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) (φ ψ : PropositionalFormula V) :
    schemeEntailsSingle .st X φ ψ ↔ PropositionalFormula.ClassicalEntailsSingle φ ψ := by
  rw [schemeEntailsSingle, schemeEntails_st_iff_classicalEntails hbn hmono,
    PropositionalFormula.classicalEntails_singleton_iff]

/-- Satisfiability bridge: for any Boolean normal, informationally monotonic scheme `X`, `φ` attains
the strict truth value `.top` under some `X`-valuation if and only if `φ` is classically
satisfiable. -/
theorem ThreeValuedScheme.exists_eval_eq_top_iff_isSatisfiable {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) (φ : PropositionalFormula V) :
    (∃ v : X.Valuation V, v φ = .top) ↔ φ.IsSatisfiable := by
  rw [PropositionalFormula.isSatisfiable_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v.toBool, ?_⟩
    have hsharp : v.classicalSharpening φ = .top := by
      rw [hmono.eval_eq_of_ne_mid_of_isPartialSharpening
        (by rw [hv]; decide) (v.isPartialSharpening_classicalSharpening φ.atoms)]
      exact hv
    rwa [eval_classicalSharpening hbn v φ, fromBool_eq_top_iff] at hsharp
  · rintro ⟨b, hb⟩
    exact ⟨ThreeValuedScheme.Valuation.ofBool X b, by rw [hbn.eval_ofBool, hb, fromBool_true]⟩

/-- Falsifiability bridge: for any Boolean normal, informationally monotonic scheme `X`, `ψ` attains
the truth value `.bot` under some `X`-valuation if and only if `ψ` is classically falsifiable. -/
theorem ThreeValuedScheme.exists_eval_eq_bot_iff_isFalsifiable {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) (ψ : PropositionalFormula V) :
    (∃ v : X.Valuation V, v ψ = .bot) ↔ ψ.IsFalsifiable := by
  rw [PropositionalFormula.isFalsifiable_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v.toBool, ?_⟩
    have hsharp : v.classicalSharpening ψ = .bot := by
      rw [hmono.eval_eq_of_ne_mid_of_isPartialSharpening
        (by rw [hv]; decide) (v.isPartialSharpening_classicalSharpening ψ.atoms)]
      exact hv
    rwa [eval_classicalSharpening hbn v ψ, fromBool_eq_bot_iff] at hsharp
  · rintro ⟨b, hb⟩
    exact ⟨ThreeValuedScheme.Valuation.ofBool X b, by rw [hbn.eval_ofBool, hb, fromBool_false]⟩

/-- Cross-scheme subclassicality of `.ss` relative to `.st`: if `X` is Boolean normal and `X'` is
Boolean normal and monotonic, then `schemeEntails .ss X Γ Δ` implies `schemeEntails .st X' Γ Δ`. -/
theorem schemeEntails_st_of_schemeEntails_ss {X X' : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hbn' : X'.IsBooleanNormal) (hmono' : X'.IsMonotonic)
    {Γ Δ : Set (PropositionalFormula V)} (hss : schemeEntails .ss X Γ Δ) :
    schemeEntails .st X' Γ Δ :=
  (schemeEntails_st_iff_classicalEntails hbn' hmono' Γ Δ).mpr
    (hbn.classicalEntails_of_schemeEntails_ss hss)

/-- Cross-scheme subclassicality of `.tt` relative to `.st`: if `X` is Boolean normal and `X'` is
Boolean normal and monotonic, then `schemeEntails .tt X Γ Δ` implies `schemeEntails .st X' Γ Δ`. -/
theorem schemeEntails_st_of_schemeEntails_tt {X X' : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hbn' : X'.IsBooleanNormal) (hmono' : X'.IsMonotonic)
    {Γ Δ : Set (PropositionalFormula V)} (htt : schemeEntails .tt X Γ Δ) :
    schemeEntails .st X' Γ Δ :=
  (schemeEntails_st_iff_classicalEntails hbn' hmono' Γ Δ).mpr
    (hbn.classicalEntails_of_schemeEntails_tt htt)

/-- Single-formula cross-scheme subclassicality of `.ss` relative to `.st`. -/
theorem schemeEntailsSingle_st_of_schemeEntailsSingle_ss {X X' : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hbn' : X'.IsBooleanNormal) (hmono' : X'.IsMonotonic)
    {φ ψ : PropositionalFormula V} (hss : schemeEntailsSingle .ss X φ ψ) :
    schemeEntailsSingle .st X' φ ψ :=
  schemeEntails_st_of_schemeEntails_ss hbn hbn' hmono' hss

/-- Single-formula cross-scheme subclassicality of `.tt` relative to `.st`. -/
theorem schemeEntailsSingle_st_of_schemeEntailsSingle_tt {X X' : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hbn' : X'.IsBooleanNormal) (hmono' : X'.IsMonotonic)
    {φ ψ : PropositionalFormula V} (htt : schemeEntailsSingle .tt X φ ψ) :
    schemeEntailsSingle .st X' φ ψ :=
  schemeEntails_st_of_schemeEntails_tt hbn hbn' hmono' htt

/-- **Tolerant-Strict Emptiness**: for any Boolean normal, informationally monotonic scheme `X` and
arbitrary formula sets `Γ Δ : Set (PropositionalFormula V)`, tolerant-strict consequence
`schemeEntails .ts X Γ Δ` never holds. -/
theorem not_schemeEntails_ts {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) (Γ Δ : Set (PropositionalFormula V)) :
    ¬schemeEntails .ts X Γ Δ := by
  rw [schemeEntails_eq_entailsXY_ts, ThreeValuedScheme.entailsXY_iff]
  intro hts
  obtain ⟨δ, -, hδ_top⟩ := hts (ThreeValuedScheme.Valuation.constMid X V) fun γ _ ↦ by
    rw [mem_tolerantSet_iff, ThreeValuedScheme.eval_constMid hbn hmono γ]
    decide
  rw [mem_strictSet_iff, ThreeValuedScheme.eval_constMid hbn hmono δ] at hδ_top
  exact absurd hδ_top (by decide)

/-- Single-formula tolerant-strict emptiness: for any Boolean normal, informationally monotonic
scheme `X` and formulas `φ ψ : PropositionalFormula V`, `¬schemeEntailsSingle .ts X φ ψ`. -/
theorem not_schemeEntailsSingle_ts {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) (φ ψ : PropositionalFormula V) :
    ¬schemeEntailsSingle .ts X φ ψ :=
  not_schemeEntails_ts hbn hmono {φ} {ψ}

end MixedConsequence

end PaperLib.ThreeValuedLogic
