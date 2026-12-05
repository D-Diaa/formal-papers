module

public import PaperLib.Logic.ManyValued.BelnapDunn.Syntax
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Data.Set.Finite.Lemmas

/-!
# Belnap–Dunn Normal Forms, Canonical Finite Model, and Universal Characterization

This module develops negation normal forms ($\mathsf{NNF}$), conjunctive/disjunctive normal forms
($\mathsf{DNF}$, $\mathsf{CNF}$), irredundant disjunctive normal forms ($\mathsf{iDNF}$), $X$-full
disjunctive normal forms ($\mathsf{fDNF}_X$, $\mathsf{fDNF}^*_X$), and the finite canonical
Belnap–Dunn model over `Finset (Lit V)`:

1. **Derived Lattice Rules and Model Soundness**: derived monotonicity and commutativity rules for
   `BDDeriv` and `BDStarDeriv`, together with pointwise positive-support soundness
   (`BDDeriv.sound_posSupport`, `BDStarDeriv.sound_posSupport`).
2. **Negation Normal Form (`IsNNF`, `nnfPos`, `nnfNeg`)**: for both `BDFormula` and `BDStarFormula`,
   with mutual derivability proofs `nnfPos φ ⊣⊢ φ` and `nnfNeg φ ⊣⊢ ¬φ`.
3. **Finite Conjunctions and Disjunctions** (`listBigAnd`, `listBigOr`, `finsetBigAnd`,
   `finsetBigOr`, `clause`): over nonempty `List` / `Finset` for $\mathsf{BD}$ and arbitrary
   `List` / `Finset` (with $\top, \bot$) for $\mathsf{BD}^*$.
4. **Normal Form Predicates (`IsDNF`, `IsCNF`, `IsIDNF`)** and $X$-full DNFs (`fullDNF`,
   `fullDNFStar`), proving every formula is equivalent to its $X$-full DNF and every `BDFormula` is
   equivalent to an `IsIDNF` formula, together with the canonical clause lemmas on
   `canonicalBDModel` (`posSupport_canonicalBDModel_iff_bddDeriv`,
   `posSupport_canonicalBDModel_iff_bdStarDeriv`).

## Main declarations

- `BDDeriv.sound_posSupport`, `BDStarDeriv.sound_posSupport`.
- `BDFormula.IsNNF`, `BDFormula.nnfPos`, `BDFormula.nnfNeg`, `BDFormula.bdEquiv_nnfPos`,
  `BDFormula.bdEquiv_neg_nnfNeg`, `BDStarFormula.IsNNF`, `BDStarFormula.nnfPos`,
  `BDStarFormula.nnfNeg`, `BDStarFormula.bdStarEquiv_nnfPos`,
  `BDStarFormula.bdStarEquiv_neg_nnfNeg`.
- `BDFormula.listBigAnd`, `BDFormula.listBigOr`, `BDFormula.finsetBigAnd`, `BDFormula.finsetBigOr`,
  `BDFormula.clause`, `BDStarFormula.listBigAnd`, `BDStarFormula.listBigOr`,
  `BDStarFormula.finsetBigAnd`, `BDStarFormula.finsetBigOr`, `BDStarFormula.clause`.
- `BDFormula.IsLit`, `BDFormula.IsConjClause`, `BDFormula.IsDisjClause`, `BDFormula.IsDNF`,
  `BDFormula.IsCNF`, `BDFormula.IsIrredundantClause`, `BDFormula.IsIDNF`, `BDStarFormula.IsDNF`,
  `BDStarFormula.IsCNF`.
- `BelnapDunn.canonicalBDModel`, `BDFormula.posSupport_canonicalBDModel_iff_bddDeriv`,
  `BDFormula.fullDNF`, `BDFormula.bdEquiv_fullDNF`, `BDFormula.exists_isIDNF_bdEquiv`,
  `BDStarFormula.posSupport_canonicalBDModel_iff_bdStarDeriv`, `BDStarFormula.fullDNFStar`,
  `BDStarFormula.bdStarEquiv_fullDNFStar`.
-/

@[expose] public section

namespace BelnapDunn

/-! ### Derived Congruence Rules and Positive-Support Soundness -/

namespace BDDeriv
section RulesAndSoundness
variable {V : Type*} {Γ : Set (BDFormula V)}

theorem or_comm {φ ψ : BDFormula V} (h : BDDeriv Γ (φ.or ψ)) : BDDeriv Γ (ψ.or φ) :=
  orElim' h (orIntroRight (.hyp (Set.mem_insert _ _))) (orIntroLeft (.hyp (Set.mem_insert _ _)))

theorem and_comm {φ ψ : BDFormula V} (h : BDDeriv Γ (φ.and ψ)) : BDDeriv Γ (ψ.and φ) :=
  andIntro (andElimRight h) (andElimLeft h)

theorem and_mono {φ₁ φ₂ ψ₁ ψ₂ : BDFormula V} (h₁ : BDDeriv {φ₁} φ₂) (h₂ : BDDeriv {ψ₁} ψ₂) :
    BDDeriv {φ₁.and ψ₁} (φ₂.and ψ₂) :=
  andIntro (cut1 (andElimLeft (.hyp (Set.mem_singleton _)))
      (h₁.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
    (cut1 (andElimRight (.hyp (Set.mem_singleton _)))
      (h₂.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))

theorem or_mono {φ₁ φ₂ ψ₁ ψ₂ : BDFormula V} (h₁ : BDDeriv {φ₁} φ₂) (h₂ : BDDeriv {ψ₁} ψ₂) :
    BDDeriv {φ₁.or ψ₁} (φ₂.or ψ₂) :=
  orElim' (.hyp (Set.mem_singleton _))
    (orIntroLeft (h₁.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
    (orIntroRight (h₂.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))

/-- Positive-support soundness of `BDDeriv` on any `BDModel V W`. -/
theorem sound_posSupport {W : Type*} (M : BDModel V W) (w : W) {φ : BDFormula V}
    (h : BDDeriv Γ φ) (hΓ : ∀ γ ∈ Γ, BDFormula.posSupport M w γ) :
    BDFormula.posSupport M w φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | cut _ _ ihΔ ihφ => exact ihφ fun ψ hψ ↦ ihΔ ψ hψ hΓ
  | orElim _ _ ihφ ihψ =>
      exact (hΓ _ (Set.mem_insert _ _)).elim
        (fun h1 ↦ ihφ fun γ hγ ↦ (Set.mem_insert_iff.mp hγ).elim (· ▸ h1)
          (fun hm ↦ hΓ γ (Set.mem_insert_of_mem _ hm)))
        (fun h2 ↦ ihψ fun γ hγ ↦ (Set.mem_insert_iff.mp hγ).elim (· ▸ h2)
          (fun hm ↦ hΓ γ (Set.mem_insert_of_mem _ hm)))
  | ax_andLeft => exact (hΓ _ (Set.mem_singleton _)).1
  | ax_andRight => exact (hΓ _ (Set.mem_singleton _)).2
  | ax_orLeft => exact Or.inl (hΓ _ (Set.mem_singleton _))
  | ax_orRight => exact Or.inr (hΓ _ (Set.mem_singleton _))
  | ax_dniOr | ax_dneOr | ax_deMorganAndLeft | ax_deMorganAndRight
  | ax_deMorganOrLeft | ax_deMorganOrRight => simpa using hΓ _ (Set.mem_singleton _)
  | ax_andIntro =>
      exact ⟨hΓ _ (Set.mem_insert _ _), hΓ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  | ax_orIdem => exact (hΓ _ (Set.mem_singleton _)).elim id id
  | ax_orAssoc =>
      rcases hΓ _ (Set.mem_singleton _) with h1 | h2 | h3
      exacts [Or.inl (Or.inl h1), Or.inl (Or.inr h2), Or.inr h3]
  | ax_andOrDistrib =>
      rcases hΓ _ (Set.mem_singleton _) with ⟨h1, h2 | h3⟩
      exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h3⟩]
  | ax_orAndDistrib =>
      rcases hΓ _ (Set.mem_singleton _) with ⟨h1, h2⟩ | ⟨h1, h3⟩
      exacts [⟨h1, Or.inl h2⟩, ⟨h1, Or.inr h3⟩]

end RulesAndSoundness
end BDDeriv

namespace BDEquiv
section Basic
variable {V : Type*}

theorem refl (φ : BDFormula V) : BDEquiv φ φ :=
  (bdEquiv_iff φ φ).mpr ⟨.hyp (Set.mem_singleton _), .hyp (Set.mem_singleton _)⟩

theorem symm {φ ψ : BDFormula V} (h : BDEquiv φ ψ) : BDEquiv ψ φ :=
  (bdEquiv_iff ψ φ).mpr ⟨((bdEquiv_iff φ ψ).mp h).2, ((bdEquiv_iff φ ψ).mp h).1⟩

theorem trans {φ ψ χ : BDFormula V} (h₁ : BDEquiv φ ψ) (h₂ : BDEquiv ψ χ) : BDEquiv φ χ := by
  have hp₁ := (bdEquiv_iff φ ψ).mp h₁; have hp₂ := (bdEquiv_iff ψ χ).mp h₂
  exact (bdEquiv_iff φ χ).mpr ⟨.cut (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ hp₁.1) hp₂.1,
    .cut (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ hp₂.2) hp₁.2⟩

theorem and_congr {φ₁ φ₂ ψ₁ ψ₂ : BDFormula V} (h₁ : BDEquiv φ₁ φ₂) (h₂ : BDEquiv ψ₁ ψ₂) :
    BDEquiv (φ₁.and ψ₁) (φ₂.and ψ₂) := by
  have hp₁ := (bdEquiv_iff φ₁ φ₂).mp h₁; have hp₂ := (bdEquiv_iff ψ₁ ψ₂).mp h₂
  exact (bdEquiv_iff _ _).mpr ⟨BDDeriv.and_mono hp₁.1 hp₂.1, BDDeriv.and_mono hp₁.2 hp₂.2⟩

theorem or_congr {φ₁ φ₂ ψ₁ ψ₂ : BDFormula V} (h₁ : BDEquiv φ₁ φ₂) (h₂ : BDEquiv ψ₁ ψ₂) :
    BDEquiv (φ₁.or ψ₁) (φ₂.or ψ₂) := by
  have hp₁ := (bdEquiv_iff φ₁ φ₂).mp h₁; have hp₂ := (bdEquiv_iff ψ₁ ψ₂).mp h₂
  exact (bdEquiv_iff _ _).mpr ⟨BDDeriv.or_mono hp₁.1 hp₂.1, BDDeriv.or_mono hp₁.2 hp₂.2⟩

end Basic
end BDEquiv

namespace BDStarDeriv
section RulesAndSoundness
variable {V : Type*} {Γ : Set (BDStarFormula V)}

theorem and_mono {φ₁ φ₂ ψ₁ ψ₂ : BDStarFormula V} (h₁ : BDStarDeriv {φ₁} φ₂)
    (h₂ : BDStarDeriv {ψ₁} ψ₂) : BDStarDeriv {φ₁.and ψ₁} (φ₂.and ψ₂) :=
  andIntro (cut1 (andElimLeft (.hyp (Set.mem_singleton _)))
      (h₁.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
    (cut1 (andElimRight (.hyp (Set.mem_singleton _)))
      (h₂.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))

theorem or_mono {φ₁ φ₂ ψ₁ ψ₂ : BDStarFormula V} (h₁ : BDStarDeriv {φ₁} φ₂)
    (h₂ : BDStarDeriv {ψ₁} ψ₂) : BDStarDeriv {φ₁.or ψ₁} (φ₂.or ψ₂) :=
  orElim' (.hyp (Set.mem_singleton _))
    (orIntroLeft (h₁.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
    (orIntroRight (h₂.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))

/-- Positive-support soundness of `BDStarDeriv` on any `BDModel V W`. -/
theorem sound_posSupport {W : Type*} (M : BDModel V W) (w : W) {φ : BDStarFormula V}
    (h : BDStarDeriv Γ φ) (hΓ : ∀ γ ∈ Γ, BDStarFormula.posSupport M w γ) :
    BDStarFormula.posSupport M w φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | cut _ _ ihΔ ihφ => exact ihφ fun ψ hψ ↦ ihΔ ψ hψ hΓ
  | orElim _ _ ihφ ihψ =>
      exact (hΓ _ (Set.mem_insert _ _)).elim
        (fun h1 ↦ ihφ fun γ hγ ↦ (Set.mem_insert_iff.mp hγ).elim (· ▸ h1)
          (fun hm ↦ hΓ γ (Set.mem_insert_of_mem _ hm)))
        (fun h2 ↦ ihψ fun γ hγ ↦ (Set.mem_insert_iff.mp hγ).elim (· ▸ h2)
          (fun hm ↦ hΓ γ (Set.mem_insert_of_mem _ hm)))
  | ax_andLeft => exact (hΓ _ (Set.mem_singleton _)).1
  | ax_andRight => exact (hΓ _ (Set.mem_singleton _)).2
  | ax_orLeft => exact Or.inl (hΓ _ (Set.mem_singleton _))
  | ax_orRight => exact Or.inr (hΓ _ (Set.mem_singleton _))
  | ax_dniOr | ax_dneOr | ax_deMorganAndLeft | ax_deMorganAndRight
  | ax_deMorganOrLeft | ax_deMorganOrRight => simpa using hΓ _ (Set.mem_singleton _)
  | ax_andIntro =>
      exact ⟨hΓ _ (Set.mem_insert _ _), hΓ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  | ax_orIdem => exact (hΓ _ (Set.mem_singleton _)).elim id id
  | ax_orAssoc =>
      rcases hΓ _ (Set.mem_singleton _) with h1 | h2 | h3
      exacts [Or.inl (Or.inl h1), Or.inl (Or.inr h2), Or.inr h3]
  | ax_andOrDistrib =>
      rcases hΓ _ (Set.mem_singleton _) with ⟨h1, h2 | h3⟩
      exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h3⟩]
  | ax_orAndDistrib =>
      rcases hΓ _ (Set.mem_singleton _) with ⟨h1, h2⟩ | ⟨h1, h3⟩
      exacts [⟨h1, Or.inl h2⟩, ⟨h1, Or.inr h3⟩]
  | ax_topIntro | ax_negBotIntro => simp
  | ax_negTopOrElim | ax_botOrElim =>
      exact (hΓ _ (Set.mem_singleton _)).elim (by simp) id

end RulesAndSoundness
end BDStarDeriv

namespace BDStarEquiv
section Basic
variable {V : Type*}

theorem refl (φ : BDStarFormula V) : BDStarEquiv φ φ :=
  (bdStarEquiv_iff φ φ).mpr ⟨.hyp (Set.mem_singleton _), .hyp (Set.mem_singleton _)⟩

theorem symm {φ ψ : BDStarFormula V} (h : BDStarEquiv φ ψ) : BDStarEquiv ψ φ :=
  (bdStarEquiv_iff ψ φ).mpr ⟨((bdStarEquiv_iff φ ψ).mp h).2, ((bdStarEquiv_iff φ ψ).mp h).1⟩

theorem trans {φ ψ χ : BDStarFormula V} (h₁ : BDStarEquiv φ ψ) (h₂ : BDStarEquiv ψ χ) :
    BDStarEquiv φ χ := by
  have hp₁ := (bdStarEquiv_iff φ ψ).mp h₁; have hp₂ := (bdStarEquiv_iff ψ χ).mp h₂
  exact (bdStarEquiv_iff φ χ).mpr ⟨.cut (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ hp₁.1) hp₂.1,
    .cut (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ hp₂.2) hp₁.2⟩

theorem and_congr {φ₁ φ₂ ψ₁ ψ₂ : BDStarFormula V} (h₁ : BDStarEquiv φ₁ φ₂)
    (h₂ : BDStarEquiv ψ₁ ψ₂) : BDStarEquiv (φ₁.and ψ₁) (φ₂.and ψ₂) := by
  have hp₁ := (bdStarEquiv_iff φ₁ φ₂).mp h₁; have hp₂ := (bdStarEquiv_iff ψ₁ ψ₂).mp h₂
  exact (bdStarEquiv_iff _ _).mpr
    ⟨BDStarDeriv.and_mono hp₁.1 hp₂.1, BDStarDeriv.and_mono hp₁.2 hp₂.2⟩

theorem or_congr {φ₁ φ₂ ψ₁ ψ₂ : BDStarFormula V} (h₁ : BDStarEquiv φ₁ φ₂)
    (h₂ : BDStarEquiv ψ₁ ψ₂) : BDStarEquiv (φ₁.or ψ₁) (φ₂.or ψ₂) := by
  have hp₁ := (bdStarEquiv_iff φ₁ φ₂).mp h₁; have hp₂ := (bdStarEquiv_iff ψ₁ ψ₂).mp h₂
  exact (bdStarEquiv_iff _ _).mpr
    ⟨BDStarDeriv.or_mono hp₁.1 hp₂.1, BDStarDeriv.or_mono hp₁.2 hp₂.2⟩

end Basic
end BDStarEquiv

/-! ### Negation Normal Forms (`IsNNF`, `nnfPos`, `nnfNeg`) -/

namespace BDFormula
section NNF
variable {V : Type*}

/-- Predicate characterizing `BDFormula V` formulas in negation normal form (`NNF`). -/
inductive IsNNF : BDFormula V → Prop
  | var (v : V) : IsNNF (.var v)
  | neg_var (v : V) : IsNNF (.neg (.var v))
  | and {φ ψ : BDFormula V} : IsNNF φ → IsNNF ψ → IsNNF (.and φ ψ)
  | or {φ ψ : BDFormula V} : IsNNF φ → IsNNF ψ → IsNNF (.or φ ψ)

mutual
  /-- Positive negation-normal-form translation of `φ`. -/
  def nnfPos : BDFormula V → BDFormula V
    | BDFormula.var v => BDFormula.var v | BDFormula.neg φ => nnfNeg φ
    | BDFormula.and φ ψ => (nnfPos φ).and (nnfPos ψ)
    | BDFormula.or φ ψ => (nnfPos φ).or (nnfPos ψ)

  /-- Negative negation-normal-form translation of `¬φ`. -/
  def nnfNeg : BDFormula V → BDFormula V
    | BDFormula.var v => (BDFormula.var v).neg | BDFormula.neg φ => nnfPos φ
    | BDFormula.and φ ψ => (nnfNeg φ).or (nnfNeg ψ)
    | BDFormula.or φ ψ => (nnfNeg φ).and (nnfNeg ψ)
end

@[simp, grind =] lemma nnfPos_var (v : V) : nnfPos (var v) = var v := rfl

@[simp, grind =] lemma nnfPos_neg (φ : BDFormula V) : nnfPos φ.neg = nnfNeg φ := rfl

@[simp, grind =] lemma nnfPos_and (φ ψ : BDFormula V) :
    nnfPos (φ.and ψ) = (nnfPos φ).and (nnfPos ψ) := rfl

@[simp, grind =] lemma nnfPos_or (φ ψ : BDFormula V) :
    nnfPos (φ.or ψ) = (nnfPos φ).or (nnfPos ψ) := rfl

@[simp, grind =] lemma nnfNeg_var (v : V) : nnfNeg (var v) = (var v).neg := rfl

@[simp, grind =] lemma nnfNeg_neg (φ : BDFormula V) : nnfNeg φ.neg = nnfPos φ := rfl

@[simp, grind =] lemma nnfNeg_and (φ ψ : BDFormula V) :
    nnfNeg (φ.and ψ) = (nnfNeg φ).or (nnfNeg ψ) := rfl

@[simp, grind =] lemma nnfNeg_or (φ ψ : BDFormula V) :
    nnfNeg (φ.or ψ) = (nnfNeg φ).and (nnfNeg ψ) := rfl

theorem isNNF_nnfPos_and_nnfNeg (φ : BDFormula V) : IsNNF (nnfPos φ) ∧ IsNNF (nnfNeg φ) := by
  induction φ with
  | var v => exact ⟨.var v, .neg_var v⟩
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ => exact ⟨.and ih₁.1 ih₂.1, .or ih₁.2 ih₂.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨.or ih₁.1 ih₂.1, .and ih₁.2 ih₂.2⟩

theorem isNNF_nnfPos (φ : BDFormula V) : IsNNF (nnfPos φ) := (isNNF_nnfPos_and_nnfNeg φ).1

theorem isNNF_nnfNeg (φ : BDFormula V) : IsNNF (nnfNeg φ) := (isNNF_nnfPos_and_nnfNeg φ).2

theorem lits_nnfPos_and_nnfNeg [DecidableEq V] (φ : BDFormula V) :
    (nnfPos φ).lits = φ.lits ∧ (nnfNeg φ).lits = φ.neg.lits := by
  induction φ with
  | var v => simp
  | neg ψ ih =>
      refine ⟨ih.2, ?_⟩
      rw [nnfNeg_neg, lits_neg_neg]
      exact ih.1
  | and _ _ ih₁ ih₂ => simp [ih₁.1, ih₂.1, ih₁.2, ih₂.2, Finset.image_union]
  | or _ _ ih₁ ih₂ => simp [ih₁.1, ih₂.1, ih₁.2, ih₂.2, Finset.image_union]

@[simp] lemma lits_nnfPos [DecidableEq V] (φ : BDFormula V) : (nnfPos φ).lits = φ.lits :=
  (lits_nnfPos_and_nnfNeg φ).1

@[simp] lemma lits_nnfNeg [DecidableEq V] (φ : BDFormula V) : (nnfNeg φ).lits = φ.neg.lits :=
  (lits_nnfPos_and_nnfNeg φ).2

/-- Mutual derivable equivalence: `nnfPos φ ⊣⊢_{BD} φ` and `nnfNeg φ ⊣⊢_{BD} ¬φ`. -/
theorem bdEquiv_nnfPos_and_nnfNeg (φ : BDFormula V) :
    BDEquiv φ (nnfPos φ) ∧ BDEquiv φ.neg (nnfNeg φ) := by
  induction φ with
  | var _ => exact ⟨BDEquiv.refl _, BDEquiv.refl _⟩
  | neg _ ih =>
      exact ⟨ih.2, BDEquiv.trans ((bdEquiv_iff _ _).mpr ⟨BDDeriv.dne (.hyp (Set.mem_singleton _)),
        BDDeriv.dni (.hyp (Set.mem_singleton _))⟩) ih.1⟩
  | and _ _ ih₁ ih₂ =>
      exact ⟨BDEquiv.and_congr ih₁.1 ih₂.1, BDEquiv.trans ((bdEquiv_iff _ _).mpr
        ⟨BDDeriv.deMorgan_and_mp (.hyp (Set.mem_singleton _)),
         BDDeriv.deMorgan_and_mpr (.hyp (Set.mem_singleton _))⟩) (BDEquiv.or_congr ih₁.2 ih₂.2)⟩
  | or _ _ ih₁ ih₂ =>
      exact ⟨BDEquiv.or_congr ih₁.1 ih₂.1, BDEquiv.trans ((bdEquiv_iff _ _).mpr
        ⟨BDDeriv.deMorgan_or_mp (.hyp (Set.mem_singleton _)),
         BDDeriv.deMorgan_or_mpr (.hyp (Set.mem_singleton _))⟩) (BDEquiv.and_congr ih₁.2 ih₂.2)⟩

theorem bdEquiv_nnfPos (φ : BDFormula V) : BDEquiv φ (nnfPos φ) := (bdEquiv_nnfPos_and_nnfNeg φ).1

theorem bdEquiv_neg_nnfNeg (φ : BDFormula V) : BDEquiv φ.neg (nnfNeg φ) :=
  (bdEquiv_nnfPos_and_nnfNeg φ).2

end NNF
end BDFormula

namespace BDStarFormula
section NNF
variable {V : Type*}

/-- Predicate characterizing `BDStarFormula V` formulas in negation normal form (`NNF`). -/
inductive IsNNF : BDStarFormula V → Prop
  | var (v : V) : IsNNF (.var v) | top : IsNNF .top | bot : IsNNF .bot
  | neg_var (v : V) : IsNNF (.neg (.var v))
  | and {φ ψ : BDStarFormula V} : IsNNF φ → IsNNF ψ → IsNNF (.and φ ψ)
  | or {φ ψ : BDStarFormula V} : IsNNF φ → IsNNF ψ → IsNNF (.or φ ψ)

mutual
  /-- Positive negation-normal-form translation of a `BDStarFormula`. -/
  def nnfPos : BDStarFormula V → BDStarFormula V
    | BDStarFormula.var v => BDStarFormula.var v | BDStarFormula.top => .top
    | BDStarFormula.bot => .bot | BDStarFormula.neg φ => nnfNeg φ
    | BDStarFormula.and φ ψ => (nnfPos φ).and (nnfPos ψ)
    | BDStarFormula.or φ ψ => (nnfPos φ).or (nnfPos ψ)

  /-- Negative negation-normal-form translation of `¬φ` for `BDStarFormula`. -/
  def nnfNeg : BDStarFormula V → BDStarFormula V
    | BDStarFormula.var v => (BDStarFormula.var v).neg | BDStarFormula.top => .bot
    | BDStarFormula.bot => .top | BDStarFormula.neg φ => nnfPos φ
    | BDStarFormula.and φ ψ => (nnfNeg φ).or (nnfNeg ψ)
    | BDStarFormula.or φ ψ => (nnfNeg φ).and (nnfNeg ψ)
end

@[simp, grind =] lemma nnfPos_var (v : V) : nnfPos (var v) = var v := rfl

@[simp, grind =] lemma nnfPos_top : (nnfPos (top : BDStarFormula V)) = top := rfl

@[simp, grind =] lemma nnfPos_bot : (nnfPos (bot : BDStarFormula V)) = bot := rfl

@[simp, grind =] lemma nnfPos_neg (φ : BDStarFormula V) : nnfPos φ.neg = nnfNeg φ := rfl

@[simp, grind =] lemma nnfPos_and (φ ψ : BDStarFormula V) :
    nnfPos (φ.and ψ) = (nnfPos φ).and (nnfPos ψ) := rfl

@[simp, grind =] lemma nnfPos_or (φ ψ : BDStarFormula V) :
    nnfPos (φ.or ψ) = (nnfPos φ).or (nnfPos ψ) := rfl

@[simp, grind =] lemma nnfNeg_var (v : V) : nnfNeg (var v) = (var v).neg := rfl

@[simp, grind =] lemma nnfNeg_top : (nnfNeg (top : BDStarFormula V)) = bot := rfl

@[simp, grind =] lemma nnfNeg_bot : (nnfNeg (bot : BDStarFormula V)) = top := rfl

@[simp, grind =] lemma nnfNeg_neg (φ : BDStarFormula V) : nnfNeg φ.neg = nnfPos φ := rfl

@[simp, grind =] lemma nnfNeg_and (φ ψ : BDStarFormula V) :
    nnfNeg (φ.and ψ) = (nnfNeg φ).or (nnfNeg ψ) := rfl

@[simp, grind =] lemma nnfNeg_or (φ ψ : BDStarFormula V) :
    nnfNeg (φ.or ψ) = (nnfNeg φ).and (nnfNeg ψ) := rfl

theorem isNNF_nnfPos_and_nnfNeg (φ : BDStarFormula V) : IsNNF (nnfPos φ) ∧ IsNNF (nnfNeg φ) := by
  induction φ with
  | var v => exact ⟨.var v, .neg_var v⟩
  | top => exact ⟨.top, .bot⟩
  | bot => exact ⟨.bot, .top⟩
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ => exact ⟨.and ih₁.1 ih₂.1, .or ih₁.2 ih₂.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨.or ih₁.1 ih₂.1, .and ih₁.2 ih₂.2⟩

theorem isNNF_nnfPos (φ : BDStarFormula V) : IsNNF (nnfPos φ) := (isNNF_nnfPos_and_nnfNeg φ).1

theorem isNNF_nnfNeg (φ : BDStarFormula V) : IsNNF (nnfNeg φ) := (isNNF_nnfPos_and_nnfNeg φ).2

theorem lits_nnfPos_and_nnfNeg [DecidableEq V] (φ : BDStarFormula V) :
    (nnfPos φ).lits = φ.lits ∧ (nnfNeg φ).lits = φ.neg.lits := by
  induction φ with
  | var _ | top | bot => simp
  | neg _ ih =>
      refine ⟨ih.2, ?_⟩
      rw [nnfNeg_neg, lits_neg_neg]
      exact ih.1
  | and _ _ ih₁ ih₂ =>
      simp only [nnfPos_and, lits_and, ih₁.1, ih₂.1, nnfNeg_and, lits_or, ih₁.2, ih₂.2,
        lits_neg_eq_image_flip, Finset.image_union, true_and]
  | or _ _ ih₁ ih₂ =>
      simp only [nnfPos_or, lits_or, ih₁.1, ih₂.1, nnfNeg_or, lits_and, ih₁.2, ih₂.2,
        lits_neg_eq_image_flip, Finset.image_union, true_and]

@[simp] lemma lits_nnfPos [DecidableEq V] (φ : BDStarFormula V) : (nnfPos φ).lits = φ.lits :=
  (lits_nnfPos_and_nnfNeg φ).1

@[simp] lemma lits_nnfNeg [DecidableEq V] (φ : BDStarFormula V) : (nnfNeg φ).lits = φ.neg.lits :=
  (lits_nnfPos_and_nnfNeg φ).2

/-- Mutual derivable equivalence in `BD*`: `nnfPos φ ⊣⊢_{BD*} φ` and `nnfNeg φ ⊣⊢_{BD*} ¬φ`. -/
theorem bdStarEquiv_nnfPos_and_nnfNeg (φ : BDStarFormula V) :
    BDStarEquiv φ (nnfPos φ) ∧ BDStarEquiv φ.neg (nnfNeg φ) := by
  induction φ with
  | var _ => exact ⟨BDStarEquiv.refl _, BDStarEquiv.refl _⟩
  | top => exact ⟨BDStarEquiv.refl _, (bdStarEquiv_iff _ _).mpr
      ⟨BDStarDeriv.negTopElim (.hyp (Set.mem_singleton _)),
       BDStarDeriv.botElim (.hyp (Set.mem_singleton _))⟩⟩
  | bot => exact ⟨BDStarEquiv.refl _, (bdStarEquiv_iff _ _).mpr
      ⟨BDStarDeriv.topIntro, BDStarDeriv.negBotIntro⟩⟩
  | neg _ ih => exact ⟨ih.2, BDStarEquiv.trans ((bdStarEquiv_iff _ _).mpr
      ⟨BDStarDeriv.dne (.hyp (Set.mem_singleton _)),
       BDStarDeriv.dni (.hyp (Set.mem_singleton _))⟩) ih.1⟩
  | and _ _ ih₁ ih₂ => exact ⟨BDStarEquiv.and_congr ih₁.1 ih₂.1, BDStarEquiv.trans
      ((bdStarEquiv_iff _ _).mpr ⟨BDStarDeriv.deMorgan_and_mp (.hyp (Set.mem_singleton _)),
       BDStarDeriv.deMorgan_and_mpr (.hyp (Set.mem_singleton _))⟩)
      (BDStarEquiv.or_congr ih₁.2 ih₂.2)⟩
  | or _ _ ih₁ ih₂ => exact ⟨BDStarEquiv.or_congr ih₁.1 ih₂.1, BDStarEquiv.trans
      ((bdStarEquiv_iff _ _).mpr ⟨BDStarDeriv.deMorgan_or_mp (.hyp (Set.mem_singleton _)),
       BDStarDeriv.deMorgan_or_mpr (.hyp (Set.mem_singleton _))⟩)
      (BDStarEquiv.and_congr ih₁.2 ih₂.2)⟩

theorem bdStarEquiv_nnfPos (φ : BDStarFormula V) : BDStarEquiv φ (nnfPos φ) :=
  (bdStarEquiv_nnfPos_and_nnfNeg φ).1

theorem bdStarEquiv_neg_nnfNeg (φ : BDStarFormula V) : BDStarEquiv φ.neg (nnfNeg φ) :=
  (bdStarEquiv_nnfPos_and_nnfNeg φ).2

end NNF
end BDStarFormula

/-! ### Finite Conjunctions and Disjunctions (`bigAnd`, `bigOr`, `clause`) -/

namespace BDFormula
section BigOps
variable {V : Type*}

/-- Nonempty list conjunction in `BDFormula V`. -/
def listBigAnd : (L : List (BDFormula V)) → L ≠ [] → BDFormula V
  | [x], _ => x
  | x :: y :: xs, _ => x.and (listBigAnd (y :: xs) (List.cons_ne_nil y xs))

/-- Nonempty list disjunction in `BDFormula V`. -/
def listBigOr : (L : List (BDFormula V)) → L ≠ [] → BDFormula V
  | [x], _ => x
  | x :: y :: xs, _ => x.or (listBigOr (y :: xs) (List.cons_ne_nil y xs))

@[simp, grind =] lemma listBigAnd_singleton (x : BDFormula V) (h : [x] ≠ []) :
    listBigAnd [x] h = x := rfl

@[simp, grind =] lemma listBigAnd_cons_cons (x y : BDFormula V) (xs : List (BDFormula V))
    (h : x :: y :: xs ≠ []) :
    listBigAnd (x :: y :: xs) h = x.and (listBigAnd (y :: xs) (List.cons_ne_nil y xs)) := rfl

@[simp, grind =] lemma listBigOr_singleton (x : BDFormula V) (h : [x] ≠ []) :
    listBigOr [x] h = x := rfl

@[simp, grind =] lemma listBigOr_cons_cons (x y : BDFormula V) (xs : List (BDFormula V))
    (h : x :: y :: xs ≠ []) :
    listBigOr (x :: y :: xs) h = x.or (listBigOr (y :: xs) (List.cons_ne_nil y xs)) := rfl

lemma posSupport_listBigAnd_iff {W : Type*} (M : BDModel V W) (w : W) (L : List (BDFormula V))
    (h : L ≠ []) : posSupport M w (listBigAnd L h) ↔ ∀ φ ∈ L, posSupport M w φ := by
  induction L with
  | nil => exact absurd rfl h
  | cons x xs ih => cases xs with | nil => simp | cons y ys => simp [ih (List.cons_ne_nil y ys)]

lemma posSupport_listBigOr_iff {W : Type*} (M : BDModel V W) (w : W) (L : List (BDFormula V))
    (h : L ≠ []) : posSupport M w (listBigOr L h) ↔ ∃ φ ∈ L, posSupport M w φ := by
  induction L with
  | nil => exact absurd rfl h
  | cons x xs ih => cases xs with | nil => simp | cons y ys => simp [ih (List.cons_ne_nil y ys)]

theorem bddDeriv_mem_of_listBigAnd {L : List (BDFormula V)} (h : L ≠ []) {φ : BDFormula V}
    (hmem : φ ∈ L) : BDDeriv {listBigAnd L h} φ := by
  induction L with
  | nil => exact absurd rfl h
  | cons x xs ih => cases xs with
    | nil => rw [List.mem_singleton.mp hmem]; exact .hyp (Set.mem_singleton _)
    | cons y ys =>
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact BDDeriv.andElimLeft (.hyp (Set.mem_singleton _))
        · exact .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
            BDDeriv.andElimRight (.hyp (Set.mem_singleton _))) (ih (List.cons_ne_nil y ys) ht)

theorem bddDeriv_listBigAnd {Γ : Set (BDFormula V)} {L : List (BDFormula V)} (h : L ≠ [])
    (hmem : ∀ φ ∈ L, BDDeriv Γ φ) : BDDeriv Γ (listBigAnd L h) := by
  induction L with
  | nil => exact absurd rfl h
  | cons x xs ih =>
      cases xs with
      | nil => exact hmem x (List.mem_singleton_self x)
      | cons y ys =>
          exact BDDeriv.andIntro (hmem x List.mem_cons_self)
            (ih (List.cons_ne_nil y ys) fun φ hφ ↦ hmem φ (List.mem_cons_of_mem _ hφ))

theorem bddDeriv_listBigOr_of_mem {L : List (BDFormula V)} (h : L ≠ []) {φ : BDFormula V}
    (hmem : φ ∈ L) : BDDeriv {φ} (listBigOr L h) := by
  induction L with
  | nil => exact absurd rfl h
  | cons x xs ih => cases xs with
    | nil => rw [List.mem_singleton.mp hmem]; exact .hyp (Set.mem_singleton _)
    | cons y ys =>
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact BDDeriv.orIntroLeft (.hyp (Set.mem_singleton _))
        · exact BDDeriv.orIntroRight (ih (List.cons_ne_nil y ys) ht)

theorem bddDeriv_listBigOr_elim {Γ : Set (BDFormula V)} {L : List (BDFormula V)} (h : L ≠ [])
    {δ : BDFormula V} (hmem : ∀ φ ∈ L, BDDeriv (insert φ Γ) δ) :
    BDDeriv (insert (listBigOr L h) Γ) δ := by
  induction L with
  | nil => exact absurd rfl h
  | cons x xs ih =>
      cases xs with
      | nil => exact hmem x (List.mem_singleton_self x)
      | cons y ys =>
          exact .orElim (hmem x List.mem_cons_self)
            (ih (List.cons_ne_nil y ys) fun φ hφ ↦ hmem φ (List.mem_cons_of_mem _ hφ))

theorem bddDeriv_listBigOr_elim' {Γ : Set (BDFormula V)} {L : List (BDFormula V)} (h : L ≠ [])
    {δ : BDFormula V} (hor : BDDeriv Γ (listBigOr L h))
    (hmem : ∀ φ ∈ L, BDDeriv (insert φ Γ) δ) : BDDeriv Γ δ :=
  BDDeriv.cut1 hor (bddDeriv_listBigOr_elim h hmem)

/-- Nonempty `Finset` conjunction mapped via `f`. -/
noncomputable def finsetBigAnd {α : Type*} (s : Finset α) (f : α → BDFormula V)
    (hs : s.Nonempty) : BDFormula V :=
  listBigAnd (s.toList.map f) (by
    obtain ⟨x, hx⟩ := hs
    exact List.ne_nil_of_mem (List.mem_map_of_mem (Finset.mem_toList.mpr hx)))

/-- Nonempty `Finset` disjunction mapped via `f`. -/
noncomputable def finsetBigOr {α : Type*} (s : Finset α) (f : α → BDFormula V)
    (hs : s.Nonempty) : BDFormula V :=
  listBigOr (s.toList.map f) (by
    obtain ⟨x, hx⟩ := hs
    exact List.ne_nil_of_mem (List.mem_map_of_mem (Finset.mem_toList.mpr hx)))

/-- Nonempty `Finset` conjunction of literals (a $\bigwedge$-clause). -/
noncomputable def clause (c : Finset (Lit V)) (hc : c.Nonempty) : BDFormula V :=
  finsetBigAnd c Lit.toBDFormula hc

lemma clause_def (c : Finset (Lit V)) (hc : c.Nonempty) :
    clause c hc = finsetBigAnd c Lit.toBDFormula hc := rfl

theorem bddDeriv_mem_of_finsetBigAnd {α : Type*} {s : Finset α} (f : α → BDFormula V)
    (hs : s.Nonempty) {a : α} (ha : a ∈ s) : BDDeriv {finsetBigAnd s f hs} (f a) :=
  bddDeriv_mem_of_listBigAnd _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)

theorem bddDeriv_finsetBigAnd {α : Type*} {Γ : Set (BDFormula V)} {s : Finset α}
    (f : α → BDFormula V) (hs : s.Nonempty) (hmem : ∀ a ∈ s, BDDeriv Γ (f a)) :
    BDDeriv Γ (finsetBigAnd s f hs) :=
  bddDeriv_listBigAnd _ fun φ hφ ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ; exact hmem a (Finset.mem_toList.mp ha)

theorem bddDeriv_finsetBigOr_of_mem {α : Type*} {s : Finset α} (f : α → BDFormula V)
    (hs : s.Nonempty) {a : α} (ha : a ∈ s) : BDDeriv {f a} (finsetBigOr s f hs) :=
  bddDeriv_listBigOr_of_mem _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)

theorem bddDeriv_finsetBigOr_elim' {α : Type*} {Γ : Set (BDFormula V)} {s : Finset α}
    (f : α → BDFormula V) (hs : s.Nonempty) {δ : BDFormula V}
    (hor : BDDeriv Γ (finsetBigOr s f hs)) (hmem : ∀ a ∈ s, BDDeriv (insert (f a) Γ) δ) :
    BDDeriv Γ δ :=
  bddDeriv_listBigOr_elim' _ hor fun φ hφ ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ; exact hmem a (Finset.mem_toList.mp ha)

lemma posSupport_finsetBigAnd_iff {α W : Type*} (M : BDModel V W) (w : W) (s : Finset α)
    (f : α → BDFormula V) (hs : s.Nonempty) :
    posSupport M w (finsetBigAnd s f hs) ↔ ∀ a ∈ s, posSupport M w (f a) := by
  rw [finsetBigAnd, posSupport_listBigAnd_iff]; simp [Finset.mem_toList]

lemma posSupport_finsetBigOr_iff {α W : Type*} (M : BDModel V W) (w : W) (s : Finset α)
    (f : α → BDFormula V) (hs : s.Nonempty) :
    posSupport M w (finsetBigOr s f hs) ↔ ∃ a ∈ s, posSupport M w (f a) := by
  rw [finsetBigOr, posSupport_listBigOr_iff]; simp [Finset.mem_toList]

end BigOps
end BDFormula

namespace BDStarFormula
section BigOps
variable {V : Type*}

/-- Arbitrary list conjunction in `BDStarFormula V` (empty list yields `⊤`). -/
def listBigAnd : List (BDStarFormula V) → BDStarFormula V
  | [] => .top | [x] => x | x :: y :: xs => x.and (listBigAnd (y :: xs))

/-- Arbitrary list disjunction in `BDStarFormula V` (empty list yields `⊥`). -/
def listBigOr : List (BDStarFormula V) → BDStarFormula V
  | [] => .bot | [x] => x | x :: y :: xs => x.or (listBigOr (y :: xs))

@[simp, grind =] lemma listBigAnd_nil : (listBigAnd ([] : List (BDStarFormula V))) = top := rfl

@[simp, grind =] lemma listBigAnd_singleton (x : BDStarFormula V) : listBigAnd [x] = x := rfl

@[simp, grind =] lemma listBigAnd_cons_cons (x y : BDStarFormula V) (xs : List (BDStarFormula V)) :
    listBigAnd (x :: y :: xs) = x.and (listBigAnd (y :: xs)) := rfl

@[simp, grind =] lemma listBigOr_nil : (listBigOr ([] : List (BDStarFormula V))) = bot := rfl

@[simp, grind =] lemma listBigOr_singleton (x : BDStarFormula V) : listBigOr [x] = x := rfl

@[simp, grind =] lemma listBigOr_cons_cons (x y : BDStarFormula V) (xs : List (BDStarFormula V)) :
    listBigOr (x :: y :: xs) = x.or (listBigOr (y :: xs)) := rfl

lemma posSupport_listBigAnd_iff {W : Type*} (M : BDModel V W) (w : W)
    (L : List (BDStarFormula V)) :
    posSupport M w (listBigAnd L) ↔ ∀ φ ∈ L, posSupport M w φ := by
  induction L with
  | nil => simp
  | cons x xs ih => cases xs with | nil => simp | cons y ys => simp [ih]

lemma posSupport_listBigOr_iff {W : Type*} (M : BDModel V W) (w : W)
    (L : List (BDStarFormula V)) :
    posSupport M w (listBigOr L) ↔ ∃ φ ∈ L, posSupport M w φ := by
  induction L with
  | nil => simp
  | cons x xs ih => cases xs with | nil => simp | cons y ys => simp [ih]

theorem bdStarDeriv_mem_of_listBigAnd {L : List (BDStarFormula V)} {φ : BDStarFormula V}
    (hmem : φ ∈ L) : BDStarDeriv {listBigAnd L} φ := by
  induction L with
  | nil => cases hmem
  | cons x xs ih => cases xs with
    | nil => rw [List.mem_singleton.mp hmem]; exact .hyp (Set.mem_singleton _)
    | cons _ _ =>
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact BDStarDeriv.andElimLeft (.hyp (Set.mem_singleton _))
        · exact .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
            BDStarDeriv.andElimRight (.hyp (Set.mem_singleton _))) (ih ht)

theorem bdStarDeriv_listBigAnd {Γ : Set (BDStarFormula V)} {L : List (BDStarFormula V)}
    (hmem : ∀ φ ∈ L, BDStarDeriv Γ φ) : BDStarDeriv Γ (listBigAnd L) := by
  induction L with
  | nil => exact BDStarDeriv.topIntro
  | cons x xs ih =>
      cases xs with
      | nil => exact hmem x (List.mem_singleton_self x)
      | cons _ _ =>
          exact BDStarDeriv.andIntro (hmem x List.mem_cons_self)
            (ih fun φ hφ ↦ hmem φ (List.mem_cons_of_mem _ hφ))

theorem bdStarDeriv_listBigOr_of_mem {L : List (BDStarFormula V)} {φ : BDStarFormula V}
    (hmem : φ ∈ L) : BDStarDeriv {φ} (listBigOr L) := by
  induction L with
  | nil => cases hmem
  | cons x xs ih => cases xs with
    | nil => rw [List.mem_singleton.mp hmem]; exact .hyp (Set.mem_singleton _)
    | cons _ _ =>
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact BDStarDeriv.orIntroLeft (.hyp (Set.mem_singleton _))
        · exact BDStarDeriv.orIntroRight (ih ht)

theorem bdStarDeriv_listBigOr_elim {Γ : Set (BDStarFormula V)} {L : List (BDStarFormula V)}
    {δ : BDStarFormula V} (hmem : ∀ φ ∈ L, BDStarDeriv (insert φ Γ) δ) :
    BDStarDeriv (insert (listBigOr L) Γ) δ := by
  induction L with
  | nil => exact BDStarDeriv.botElim (.hyp (Set.mem_insert _ _))
  | cons x xs ih =>
      cases xs with
      | nil => exact hmem x (List.mem_singleton_self x)
      | cons _ _ =>
          exact .orElim (hmem x List.mem_cons_self)
            (ih fun φ hφ ↦ hmem φ (List.mem_cons_of_mem _ hφ))

theorem bdStarDeriv_listBigOr_elim' {Γ : Set (BDStarFormula V)} {L : List (BDStarFormula V)}
    {δ : BDStarFormula V} (hor : BDStarDeriv Γ (listBigOr L))
    (hmem : ∀ φ ∈ L, BDStarDeriv (insert φ Γ) δ) : BDStarDeriv Γ δ :=
  BDStarDeriv.cut1 hor (bdStarDeriv_listBigOr_elim hmem)

/-- Arbitrary `Finset` conjunction mapped via `f`. -/
noncomputable def finsetBigAnd {α : Type*} (s : Finset α) (f : α → BDStarFormula V) :
    BDStarFormula V := listBigAnd (s.toList.map f)

/-- Arbitrary `Finset` disjunction mapped via `f`. -/
noncomputable def finsetBigOr {α : Type*} (s : Finset α) (f : α → BDStarFormula V) :
    BDStarFormula V := listBigOr (s.toList.map f)

/-- `Finset` conjunction of literals in `BDStarFormula V` (empty set gives `⊤`). -/
noncomputable def clause (c : Finset (Lit V)) : BDStarFormula V :=
  finsetBigAnd c Lit.toBDStarFormula

lemma clause_def (c : Finset (Lit V)) : clause c = finsetBigAnd c Lit.toBDStarFormula := rfl

theorem bdStarDeriv_mem_of_finsetBigAnd {α : Type*} {s : Finset α} (f : α → BDStarFormula V)
    {a : α} (ha : a ∈ s) : BDStarDeriv {finsetBigAnd s f} (f a) :=
  bdStarDeriv_mem_of_listBigAnd (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)

theorem bdStarDeriv_finsetBigAnd {α : Type*} {Γ : Set (BDStarFormula V)} {s : Finset α}
    (f : α → BDStarFormula V) (hmem : ∀ a ∈ s, BDStarDeriv Γ (f a)) :
    BDStarDeriv Γ (finsetBigAnd s f) :=
  bdStarDeriv_listBigAnd fun φ hφ ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ; exact hmem a (Finset.mem_toList.mp ha)

theorem bdStarDeriv_finsetBigOr_of_mem {α : Type*} {s : Finset α} (f : α → BDStarFormula V)
    {a : α} (ha : a ∈ s) : BDStarDeriv {f a} (finsetBigOr s f) :=
  bdStarDeriv_listBigOr_of_mem (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)

theorem bdStarDeriv_finsetBigOr_elim' {α : Type*} {Γ : Set (BDStarFormula V)} {s : Finset α}
    (f : α → BDStarFormula V) {δ : BDStarFormula V}
    (hor : BDStarDeriv Γ (finsetBigOr s f)) (hmem : ∀ a ∈ s, BDStarDeriv (insert (f a) Γ) δ) :
    BDStarDeriv Γ δ :=
  bdStarDeriv_listBigOr_elim' hor fun φ hφ ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ; exact hmem a (Finset.mem_toList.mp ha)

lemma posSupport_finsetBigAnd_iff {α W : Type*} (M : BDModel V W) (w : W) (s : Finset α)
    (f : α → BDStarFormula V) :
    posSupport M w (finsetBigAnd s f) ↔ ∀ a ∈ s, posSupport M w (f a) := by
  rw [finsetBigAnd, posSupport_listBigAnd_iff]; simp [Finset.mem_toList]

lemma posSupport_finsetBigOr_iff {α W : Type*} (M : BDModel V W) (w : W) (s : Finset α)
    (f : α → BDStarFormula V) :
    posSupport M w (finsetBigOr s f) ↔ ∃ a ∈ s, posSupport M w (f a) := by
  rw [finsetBigOr, posSupport_listBigOr_iff]; simp [Finset.mem_toList]

end BigOps
end BDStarFormula

/-! ### Normal Form Predicates (`IsDNF`, `IsCNF`, `IsIDNF`) -/

namespace BDFormula
section NormalFormPreds
variable {V : Type*}

/-- Literal formula predicate (`var v` or `neg (var v)`). -/
inductive IsLit : BDFormula V → Prop
  | var (v : V) : IsLit (.var v) | neg_var (v : V) : IsLit (.neg (.var v))

/-- Conjunctive clause: conjunction of literals. -/
inductive IsConjClause : BDFormula V → Prop
  | lit {φ : BDFormula V} : IsLit φ → IsConjClause φ
  | and {φ ψ : BDFormula V} : IsConjClause φ → IsConjClause ψ → IsConjClause (.and φ ψ)

/-- Disjunctive clause: disjunction of literals. -/
inductive IsDisjClause : BDFormula V → Prop
  | lit {φ : BDFormula V} : IsLit φ → IsDisjClause φ
  | or {φ ψ : BDFormula V} : IsDisjClause φ → IsDisjClause ψ → IsDisjClause (.or φ ψ)

/-- Disjunctive normal form (`DNF`): disjunction of conjunctive clauses. -/
inductive IsDNF : BDFormula V → Prop
  | clause {φ : BDFormula V} : IsConjClause φ → IsDNF φ
  | or {φ ψ : BDFormula V} : IsDNF φ → IsDNF ψ → IsDNF (.or φ ψ)

/-- Conjunctive normal form (`CNF`): conjunction of disjunctive clauses. -/
inductive IsCNF : BDFormula V → Prop
  | clause {φ : BDFormula V} : IsDisjClause φ → IsCNF φ
  | and {φ ψ : BDFormula V} : IsCNF φ → IsCNF ψ → IsCNF (.and φ ψ)

/-- Literal occurrences inside a conjunctive clause (preserving multiplicity). -/
def litList : BDFormula V → List (Lit V)
  | .var v => [.pos v] | .neg (.var v) => [.neg v]
  | .and φ ψ => φ.litList ++ ψ.litList | _ => []

@[simp, grind =] lemma litList_var (v : V) : (var v).litList = [.pos v] := rfl

@[simp, grind =] lemma litList_neg_var (v : V) : (var v).neg.litList = [.neg v] := rfl

@[simp, grind =] lemma litList_and (φ ψ : BDFormula V) :
    (φ.and ψ).litList = φ.litList ++ ψ.litList := rfl

lemma litList_lit (l : Lit V) : l.toBDFormula.litList = [l] := by
  cases l <;> simp [Lit.toBDFormula_pos, Lit.toBDFormula_neg]

/-- Decomposition of top-level disjuncts of a formula. -/
def conjClauses : BDFormula V → List (BDFormula V)
  | .or φ ψ => φ.conjClauses ++ ψ.conjClauses | φ => [φ]

@[simp, grind =] lemma conjClauses_or (φ ψ : BDFormula V) :
    (φ.or ψ).conjClauses = φ.conjClauses ++ ψ.conjClauses := rfl

@[simp, grind =] lemma conjClauses_var (v : V) : (var v).conjClauses = [var v] := rfl

@[simp, grind =] lemma conjClauses_neg (φ : BDFormula V) : φ.neg.conjClauses = [φ.neg] := rfl

@[simp, grind =] lemma conjClauses_and (φ ψ : BDFormula V) :
    (φ.and ψ).conjClauses = [φ.and ψ] := rfl

private lemma conjClauses_listBigAnd_lit (L : List (Lit V)) (hne : L.map Lit.toBDFormula ≠ []) :
    (listBigAnd (L.map Lit.toBDFormula) hne).conjClauses =
      [listBigAnd (L.map Lit.toBDFormula) hne] := by
  cases L with
  | nil => exact absurd rfl hne
  | cons x xs =>
      cases xs with
      | nil => cases x <;> simp [Lit.toBDFormula_pos, Lit.toBDFormula_neg]
      | cons _ _ => rfl

lemma conjClauses_clause (c : Finset (Lit V)) (hc : c.Nonempty) :
    (clause c hc).conjClauses = [clause c hc] := by
  rw [clause_def, finsetBigAnd]
  exact conjClauses_listBigAnd_lit c.toList _

/-- Irredundant conjunctive clause: each literal occurs at most once. -/
def IsIrredundantClause (c : BDFormula V) : Prop := IsConjClause c ∧ c.litList.Nodup

/-- Irredundant disjunctive normal form (`iDNF`): a disjunction of irredundant conjunctive clauses
such that no distinct clause's literals are contained in another's. -/
def IsIDNF (φ : BDFormula V) : Prop :=
  (∀ c ∈ φ.conjClauses, IsIrredundantClause c) ∧
    ∀ i j : Fin φ.conjClauses.length, i ≠ j →
      ¬ ((φ.conjClauses[i]).litList ⊆ (φ.conjClauses[j]).litList)

private lemma clause_litList_eq_toList (c : Finset (Lit V)) (hc : c.Nonempty) :
    IsIrredundantClause (clause c hc) ∧ (clause c hc).litList = c.toList := by
  rw [clause_def, finsetBigAnd]
  suffices ∀ (L : List (Lit V)) (hne : L.map Lit.toBDFormula ≠ []), L.Nodup →
      IsIrredundantClause (listBigAnd (L.map Lit.toBDFormula) hne) ∧
        (listBigAnd (L.map Lit.toBDFormula) hne).litList = L from
    this c.toList _ c.nodup_toList
  intro L hne hnd
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      cases xs with
      | nil =>
          refine ⟨⟨.lit (by cases x <;> [exact .var _; exact .neg_var _]), ?_⟩, ?_⟩ <;>
            simp [litList_lit]
      | cons y ys =>
          have ih' := ih (List.cons_ne_nil _ _) (List.Nodup.of_cons hnd)
          have hlit : (listBigAnd ((x :: y :: ys).map Lit.toBDFormula) hne).litList =
              x :: y :: ys := by
            change (x.toBDFormula.and (listBigAnd ((y :: ys).map Lit.toBDFormula) _)).litList = _
            rw [litList_and, litList_lit, ih'.2, List.singleton_append]
          refine ⟨⟨.and (.lit (by cases x <;> [exact .var _; exact .neg_var _])) ih'.1.1, ?_⟩,
            hlit⟩
          rw [hlit]
          exact hnd

lemma isIrredundantClause_clause (c : Finset (Lit V)) (hc : c.Nonempty) :
    IsIrredundantClause (clause c hc) := (clause_litList_eq_toList c hc).1

lemma mem_litList_clause_iff (c : Finset (Lit V)) (hc : c.Nonempty) (l : Lit V) :
    l ∈ (clause c hc).litList ↔ l ∈ c := by
  rw [(clause_litList_eq_toList c hc).2, Finset.mem_toList]

lemma isDNF_listBigOr {L : List (BDFormula V)} (hL : L ≠ [])
    (hmem : ∀ φ ∈ L, IsConjClause φ) : IsDNF (listBigOr L hL) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons x xs ih =>
      cases xs with
      | nil => exact .clause (hmem x (List.mem_singleton_self x))
      | cons y ys =>
          exact .or (.clause (hmem x List.mem_cons_self))
            (ih (List.cons_ne_nil y ys) fun φ hφ ↦ hmem φ (List.mem_cons_of_mem _ hφ))

end NormalFormPreds
end BDFormula

namespace BDStarFormula
section NormalFormPreds
variable {V : Type*}

/-- Literal or constant formula predicate for `BDStarFormula V`. -/
inductive IsLitOrConst : BDStarFormula V → Prop
  | var (v : V) : IsLitOrConst (.var v) | neg_var (v : V) : IsLitOrConst (.neg (.var v))
  | top : IsLitOrConst .top | bot : IsLitOrConst .bot

/-- Conjunctive clause in `BDStarFormula V`. -/
inductive IsConjClause : BDStarFormula V → Prop
  | atom {φ : BDStarFormula V} : IsLitOrConst φ → IsConjClause φ
  | and {φ ψ : BDStarFormula V} : IsConjClause φ → IsConjClause ψ → IsConjClause (.and φ ψ)

/-- Disjunctive clause in `BDStarFormula V`. -/
inductive IsDisjClause : BDStarFormula V → Prop
  | atom {φ : BDStarFormula V} : IsLitOrConst φ → IsDisjClause φ
  | or {φ ψ : BDStarFormula V} : IsDisjClause φ → IsDisjClause ψ → IsDisjClause (.or φ ψ)

/-- Disjunctive normal form (`DNF`) in `BDStarFormula V`. -/
inductive IsDNF : BDStarFormula V → Prop
  | clause {φ : BDStarFormula V} : IsConjClause φ → IsDNF φ
  | or {φ ψ : BDStarFormula V} : IsDNF φ → IsDNF ψ → IsDNF (.or φ ψ)

/-- Conjunctive normal form (`CNF`) in `BDStarFormula V`. -/
inductive IsCNF : BDStarFormula V → Prop
  | clause {φ : BDStarFormula V} : IsDisjClause φ → IsCNF φ
  | and {φ ψ : BDStarFormula V} : IsCNF φ → IsCNF ψ → IsCNF (.and φ ψ)

lemma isConjClause_clause (c : Finset (Lit V)) : IsConjClause (clause c) := by
  rw [clause_def, finsetBigAnd]
  suffices ∀ (L : List (Lit V)), IsConjClause (listBigAnd (L.map Lit.toBDStarFormula)) from
    this c.toList
  intro L
  induction L with
  | nil => exact .atom .top
  | cons x xs ih =>
      cases xs with
      | nil => exact .atom (by cases x <;> [exact .var _; exact .neg_var _])
      | cons _ _ => exact .and (.atom (by cases x <;> [exact .var _; exact .neg_var _])) ih

lemma isDNF_listBigOr {L : List (BDStarFormula V)} (hmem : ∀ φ ∈ L, IsConjClause φ) :
    IsDNF (listBigOr L) := by
  induction L with
  | nil => exact .clause (.atom .bot)
  | cons x xs ih =>
      cases xs with
      | nil => exact .clause (hmem x (List.mem_singleton_self x))
      | cons _ _ =>
          exact .or (.clause (hmem x List.mem_cons_self))
            (ih fun φ hφ ↦ hmem φ (List.mem_cons_of_mem _ hφ))

end NormalFormPreds
end BDStarFormula

/-! ### Canonical Finite Model, $X$-Full DNF, $\mathsf{iDNF}$, and Universal Characterization -/

/-- Canonical finite-world Belnap–Dunn model over `Finset (Lit V)`, where world `s` positively
supports `v` iff `Lit.pos v ∈ s` and negatively supports `v` iff `Lit.neg v ∈ s`. -/
def canonicalBDModel (V : Type*) : BDModel V (Finset (Lit V)) :=
  BDModel.mk (fun v ↦ Set.ofPred (Lit.pos v ∈ ·)) (fun v ↦ Set.ofPred (Lit.neg v ∈ ·))

@[simp, grind =] lemma posVal_canonicalBDModel (V : Type*) (v : V) :
    (canonicalBDModel V).posVal v = Set.ofPred (Lit.pos v ∈ ·) := rfl

@[simp, grind =] lemma negVal_canonicalBDModel (V : Type*) (v : V) :
    (canonicalBDModel V).negVal v = Set.ofPred (Lit.neg v ∈ ·) := rfl

namespace BDFormula
section CanonicalAndDNF
variable {V : Type*}

lemma posSupport_canonicalBDModel_clause_iff (s c : Finset (Lit V)) (hc : c.Nonempty) :
    posSupport (canonicalBDModel V) s (clause c hc) ↔ c ⊆ s := by
  rw [clause_def, posSupport_finsetBigAnd_iff]
  exact ⟨fun h l hl ↦ by cases l <;> simpa using h _ hl,
    fun hsub l hl ↦ by cases l <;> simpa using hsub hl⟩

/-- Fundamental clause lemma on `canonicalBDModel V`: `c ⊨^+ φ ↔ clause c hc ⊢_{BD} φ`. -/
theorem posSupport_canonicalBDModel_iff_bddDeriv (c : Finset (Lit V)) (hc : c.Nonempty)
    (φ : BDFormula V) :
    posSupport (canonicalBDModel V) c φ ↔ BDDeriv {clause c hc} φ := by
  constructor
  · intro hsat
    have hnnf := (bdEquiv_iff φ (nnfPos φ)).mp (bdEquiv_nnfPos φ)
    have hpos_nnf : posSupport (canonicalBDModel V) c (nnfPos φ) :=
      BDDeriv.sound_posSupport (canonicalBDModel V) c hnnf.1 fun γ hγ ↦
        Set.mem_singleton_iff.mp hγ ▸ hsat
    suffices ∀ ψ : BDFormula V, IsNNF ψ → posSupport (canonicalBDModel V) c ψ →
        BDDeriv {clause c hc} ψ from
      .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ this (nnfPos φ) (isNNF_nnfPos φ) hpos_nnf)
        hnnf.2
    intro ψ hnnf hpos
    induction hnnf with
    | var _ | neg_var _ =>
        exact bddDeriv_mem_of_finsetBigAnd Lit.toBDFormula hc (by simpa using hpos)
    | and _ _ ih₁ ih₂ => exact BDDeriv.andIntro (ih₁ hpos.1) (ih₂ hpos.2)
    | or _ _ ih₁ ih₂ => exact hpos.elim (BDDeriv.orIntroLeft ∘ ih₁) (BDDeriv.orIntroRight ∘ ih₂)
  · intro hder
    exact BDDeriv.sound_posSupport (canonicalBDModel V) c hder fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ, posSupport_canonicalBDModel_clause_iff]

/-- A finite literal set `X` is `¬`-closed if `l ∈ X → l.flip ∈ X`. -/
def IsNegClosed (X : Finset (Lit V)) : Prop := ∀ ⦃l⦄, l ∈ X → l.flip ∈ X

lemma isNegClosed_iff (X : Finset (Lit V)) : IsNegClosed X ↔ ∀ ⦃l⦄, l ∈ X → l.flip ∈ X := Iff.rfl

section FullDNF

/-- Nonempty subsets `c ⊆ X` whose conjunction entails `φ` in `BD`. -/
noncomputable def fullDNFClauses (X : Finset (Lit V)) (φ : BDFormula V) :
    Finset (Finset (Lit V)) := by
  classical
  exact X.powerset.filter (fun c ↦ ∃ hc : c.Nonempty, BDDeriv {clause c hc} φ)

lemma mem_fullDNFClauses_iff (X : Finset (Lit V)) (φ : BDFormula V) (c : Finset (Lit V)) :
    c ∈ fullDNFClauses X φ ↔ c ⊆ X ∧ ∃ hc : c.Nonempty, BDDeriv {clause c hc} φ := by
  classical
  simp [fullDNFClauses]

variable [DecidableEq V]

private lemma bddDeriv_clause_of_isNNF_subset {c : Finset (Lit V)} (hc : c.Nonempty)
    {ψ : BDFormula V} (hnnf : IsNNF ψ) (hsub : ψ.lits ⊆ c) : BDDeriv {clause c hc} ψ := by
  induction hnnf with
  | var v =>
      simpa [clause_def, Lit.toBDFormula_pos] using
        bddDeriv_mem_of_finsetBigAnd Lit.toBDFormula hc
          (hsub (Finset.mem_singleton_self (Lit.pos v)))
  | neg_var v =>
      simpa [clause_def, Lit.toBDFormula_neg] using
        bddDeriv_mem_of_finsetBigAnd Lit.toBDFormula hc
          (hsub (Finset.mem_singleton_self (Lit.neg v)))
  | and _ _ ih₁ ih₂ =>
      exact BDDeriv.andIntro (ih₁ (Finset.Subset.trans Finset.subset_union_left hsub))
        (ih₂ (Finset.Subset.trans Finset.subset_union_right hsub))
  | or _ _ ih₁ _ =>
      exact BDDeriv.orIntroLeft (ih₁ (Finset.Subset.trans Finset.subset_union_left hsub))

theorem fullDNFClauses_nonempty {X : Finset (Lit V)} {φ : BDFormula V} (hsub : φ.lits ⊆ X) :
    (fullDNFClauses X φ).Nonempty := by
  have hXne : X.Nonempty := φ.lits_nonempty.mono hsub
  refine ⟨X, (mem_fullDNFClauses_iff X φ X).mpr ⟨Finset.Subset.rfl, hXne, ?_⟩⟩
  have hnnf := (bdEquiv_iff φ (nnfPos φ)).mp (bdEquiv_nnfPos φ)
  exact .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
    bddDeriv_clause_of_isNNF_subset hXne (isNNF_nnfPos φ) (by simpa using hsub)) hnnf.2

/-- The $X$-full disjunctive normal form `fDNF_X(φ)` of `φ` for `X ⊇ φ.lits`. -/
noncomputable def fullDNF (X : Finset (Lit V)) (φ : BDFormula V) (hsub : φ.lits ⊆ X) :
    BDFormula V :=
  finsetBigOr (fullDNFClauses X φ).attach
    (fun c ↦ clause c.1 ((mem_fullDNFClauses_iff X φ c.1).mp c.2).2.1)
    (Finset.attach_nonempty_iff.mpr (fullDNFClauses_nonempty hsub))

theorem isDNF_fullDNF (X : Finset (Lit V)) (φ : BDFormula V) (hsub : φ.lits ⊆ X) :
    IsDNF (fullDNF X φ hsub) := by
  refine isDNF_listBigOr _ fun ψ hψ ↦ ?_
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hψ
  exact (isIrredundantClause_clause c.1 _).1

private theorem bddDeriv_fullDNF_of_isNNF {X : Finset (Lit V)} {ψ : BDFormula V} (hnnf : IsNNF ψ)
    (hsub : ψ.lits ⊆ X) : BDDeriv {ψ} (fullDNF X ψ hsub) := by
  induction hnnf with
  | var v =>
      let f := fun c : {x // x ∈ fullDNFClauses X (var v)} ↦
        clause c.1 ((mem_fullDNFClauses_iff X (var v) c.1).mp c.2).2.1
      have hmem : ({Lit.pos v} : Finset (Lit V)) ∈ fullDNFClauses X (var v) :=
        (mem_fullDNFClauses_iff _ _ _).mpr ⟨by simpa using hsub,
          ⟨.pos v, Finset.mem_singleton_self _⟩,
          bddDeriv_mem_of_finsetBigAnd Lit.toBDFormula _ (Finset.mem_singleton_self _)⟩
      refine BDDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
        bddDeriv_finsetBigAnd Lit.toBDFormula _ fun l hl ↦ ?_)
        (bddDeriv_finsetBigOr_of_mem f
          (Finset.attach_nonempty_iff.mpr (fullDNFClauses_nonempty hsub))
          (Finset.mem_attach _ ⟨{Lit.pos v}, hmem⟩))
      rw [Finset.mem_singleton.mp hl, Lit.toBDFormula_pos]
      exact .hyp (Set.mem_singleton _)
  | neg_var v =>
      let f := fun c : {x // x ∈ fullDNFClauses X (var v).neg} ↦
        clause c.1 ((mem_fullDNFClauses_iff X (var v).neg c.1).mp c.2).2.1
      have hmem : ({Lit.neg v} : Finset (Lit V)) ∈ fullDNFClauses X (var v).neg :=
        (mem_fullDNFClauses_iff _ _ _).mpr ⟨by simpa using hsub,
          ⟨.neg v, Finset.mem_singleton_self _⟩,
          bddDeriv_mem_of_finsetBigAnd Lit.toBDFormula _ (Finset.mem_singleton_self _)⟩
      refine BDDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
        bddDeriv_finsetBigAnd Lit.toBDFormula _ fun l hl ↦ ?_)
        (bddDeriv_finsetBigOr_of_mem f
          (Finset.attach_nonempty_iff.mpr (fullDNFClauses_nonempty hsub))
          (Finset.mem_attach _ ⟨{Lit.neg v}, hmem⟩))
      rw [Finset.mem_singleton.mp hl, Lit.toBDFormula_neg]
      exact .hyp (Set.mem_singleton _)
  | @or φ₁ φ₂ _ _ ih₁ ih₂ =>
      have hsub₁ : φ₁.lits ⊆ X := Finset.Subset.trans Finset.subset_union_left hsub
      have hsub₂ : φ₂.lits ⊆ X := Finset.Subset.trans Finset.subset_union_right hsub
      let f12 := fun c : {x // x ∈ fullDNFClauses X (φ₁.or φ₂)} ↦
        clause c.1 ((mem_fullDNFClauses_iff X (φ₁.or φ₂) c.1).mp c.2).2.1
      refine BDDeriv.orElim' (.hyp (Set.mem_singleton _)) ?_ ?_
      · refine BDDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
          (ih₁ hsub₁).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) ?_
        refine bddDeriv_finsetBigOr_elim' _ _ (.hyp (Set.mem_singleton _)) fun c _ ↦ ?_
        have hcm := ((mem_fullDNFClauses_iff X φ₁ c.1).mp c.2).2
        have hmem : c.1 ∈ fullDNFClauses X (φ₁.or φ₂) := (mem_fullDNFClauses_iff _ _ _).mpr
          ⟨((mem_fullDNFClauses_iff _ _ _).mp c.2).1, hcm.1, BDDeriv.orIntroLeft hcm.2⟩
        exact (bddDeriv_finsetBigOr_of_mem f12
          (Finset.attach_nonempty_iff.mpr (fullDNFClauses_nonempty hsub))
          (Finset.mem_attach _ ⟨c.1, hmem⟩)).mono
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      · refine BDDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
          (ih₂ hsub₂).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) ?_
        refine bddDeriv_finsetBigOr_elim' _ _ (.hyp (Set.mem_singleton _)) fun c _ ↦ ?_
        have hcm := ((mem_fullDNFClauses_iff X φ₂ c.1).mp c.2).2
        have hmem : c.1 ∈ fullDNFClauses X (φ₁.or φ₂) := (mem_fullDNFClauses_iff _ _ _).mpr
          ⟨((mem_fullDNFClauses_iff _ _ _).mp c.2).1, hcm.1, BDDeriv.orIntroRight hcm.2⟩
        exact (bddDeriv_finsetBigOr_of_mem f12
          (Finset.attach_nonempty_iff.mpr (fullDNFClauses_nonempty hsub))
          (Finset.mem_attach _ ⟨c.1, hmem⟩)).mono
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  | @and φ₁ φ₂ _ _ ih₁ ih₂ =>
      have hsub₁ : φ₁.lits ⊆ X := Finset.Subset.trans Finset.subset_union_left hsub
      have hsub₂ : φ₂.lits ⊆ X := Finset.Subset.trans Finset.subset_union_right hsub
      let f12 := fun c : {x // x ∈ fullDNFClauses X (φ₁.and φ₂)} ↦
        clause c.1 ((mem_fullDNFClauses_iff X (φ₁.and φ₂) c.1).mp c.2).2.1
      have hd₁ : BDDeriv {φ₁.and φ₂} (fullDNF X φ₁ hsub₁) :=
        BDDeriv.cut1 (BDDeriv.andElimLeft (.hyp (Set.mem_singleton _)))
          ((ih₁ hsub₁).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      have hd₂ : BDDeriv {φ₁.and φ₂} (fullDNF X φ₂ hsub₂) :=
        BDDeriv.cut1 (BDDeriv.andElimRight (.hyp (Set.mem_singleton _)))
          ((ih₂ hsub₂).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      refine bddDeriv_finsetBigOr_elim' _ _ hd₁ fun c₁ _ ↦ ?_
      refine bddDeriv_finsetBigOr_elim' _ _ (hd₂.mono (Set.subset_insert _ _)) fun c₂ _ ↦ ?_
      have hc₁ := (mem_fullDNFClauses_iff X φ₁ c₁.1).mp c₁.2
      have hc₂ := (mem_fullDNFClauses_iff X φ₂ c₂.1).mp c₂.2
      have hne12 : (c₁.1 ∪ c₂.1).Nonempty := hc₂.2.1.mono Finset.subset_union_right
      have hder12 : BDDeriv {clause (c₁.1 ∪ c₂.1) hne12} (φ₁.and φ₂) := BDDeriv.andIntro
        (.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ bddDeriv_finsetBigAnd Lit.toBDFormula _
          fun l hl ↦ bddDeriv_mem_of_finsetBigAnd Lit.toBDFormula hne12
            (Finset.mem_union_left _ hl)) hc₁.2.2)
        (.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ bddDeriv_finsetBigAnd Lit.toBDFormula _
          fun l hl ↦ bddDeriv_mem_of_finsetBigAnd Lit.toBDFormula hne12
            (Finset.mem_union_right _ hl)) hc₂.2.2)
      have hmem12 : c₁.1 ∪ c₂.1 ∈ fullDNFClauses X (φ₁.and φ₂) :=
        (mem_fullDNFClauses_iff _ _ _).mpr ⟨Finset.union_subset hc₁.1 hc₂.1, hne12, hder12⟩
      have hto12 : BDDeriv (insert (clause c₂.1 hc₂.2.1)
          (insert (clause c₁.1 hc₁.2.1) {φ₁.and φ₂})) (f12 ⟨c₁.1 ∪ c₂.1, hmem12⟩) :=
        bddDeriv_finsetBigAnd Lit.toBDFormula _ fun l hl ↦ by
          rcases Finset.mem_union.mp hl with hl₁ | hl₂
          · exact (bddDeriv_mem_of_finsetBigAnd Lit.toBDFormula hc₁.2.1 hl₁).mono
              (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          · exact (bddDeriv_mem_of_finsetBigAnd Lit.toBDFormula hc₂.2.1 hl₂).mono
              (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      exact BDDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hto12)
        (bddDeriv_finsetBigOr_of_mem f12
          (Finset.attach_nonempty_iff.mpr (fullDNFClauses_nonempty hsub))
          (Finset.mem_attach _ ⟨c₁.1 ∪ c₂.1, hmem12⟩))

/-- Every `φ : BDFormula V` is provably equivalent in `BD` to its $X$-full DNF `fullDNF X φ`. -/
theorem bdEquiv_fullDNF (X : Finset (Lit V)) (φ : BDFormula V) (hsub : φ.lits ⊆ X) :
    BDEquiv φ (fullDNF X φ hsub) := by
  let f := fun c : {x // x ∈ fullDNFClauses X φ} ↦
    clause c.1 ((mem_fullDNFClauses_iff X φ c.1).mp c.2).2.1
  refine (bdEquiv_iff _ _).mpr ⟨?_, ?_⟩
  · have hnnf := (bdEquiv_iff φ (nnfPos φ)).mp (bdEquiv_nnfPos φ)
    have hsub' : (nnfPos φ).lits ⊆ X := by simpa using hsub
    have h1 := BDDeriv.cut1 hnnf.1
      ((bddDeriv_fullDNF_of_isNNF (isNNF_nnfPos φ) hsub').mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    refine bddDeriv_finsetBigOr_elim' _ _ h1 fun c _ ↦ ?_
    have hc := (mem_fullDNFClauses_iff X (nnfPos φ) c.1).mp c.2
    have hmem : c.1 ∈ fullDNFClauses X φ := (mem_fullDNFClauses_iff X φ c.1).mpr
      ⟨hc.1, hc.2.1, .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hc.2.2) hnnf.2⟩
    exact (bddDeriv_finsetBigOr_of_mem f
      (Finset.attach_nonempty_iff.mpr (fullDNFClauses_nonempty hsub))
      (Finset.mem_attach _ ⟨c.1, hmem⟩)).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · refine bddDeriv_finsetBigOr_elim' _ _ (.hyp (Set.mem_singleton _)) fun c _ ↦ ?_
    exact ((mem_fullDNFClauses_iff X φ c.1).mp c.2).2.2.mono
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

end FullDNF

/-- Every `BDFormula V` is provably equivalent in `BD` to an irredundant DNF (`IsIDNF`). -/
theorem exists_isIDNF_bdEquiv (φ : BDFormula V) : ∃ ψ : BDFormula V, ψ.IsIDNF ∧ BDEquiv φ ψ := by
  classical
  let X : Finset (Lit V) := φ.lits
  let S : Finset (Finset (Lit V)) := fullDNFClauses X φ
  let Smin : Finset (Finset (Lit V)) := S.filter (fun c ↦ ∀ c' ∈ S, c' ⊆ c → c' = c)
  have hS_ne : S.Nonempty := fullDNFClauses_nonempty Finset.Subset.rfl
  have hmin_of : ∀ c ∈ S, ∃ c' ∈ Smin, c' ⊆ c := by
    intro c hc
    let Csub : Set (Finset (Lit V)) := (S.filter (fun d ↦ d ⊆ c) : Set (Finset (Lit V)))
    obtain ⟨m, hm, hcard⟩ := Set.exists_min_image Csub Finset.card (Finset.finite_toSet _)
      ⟨c, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hc, Finset.Subset.rfl⟩)⟩
    obtain ⟨hmS, hmc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
    refine ⟨m, Finset.mem_filter.mpr ⟨hmS, fun d hdS hdm ↦ ?_⟩, hmc⟩
    exact Finset.eq_of_subset_of_card_le hdm
      (hcard d (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hdS, Finset.Subset.trans hdm hmc⟩)))
  obtain ⟨c₀, hc₀⟩ := hS_ne
  obtain ⟨m₀, hm₀, _⟩ := hmin_of c₀ hc₀
  have hSmin_ne : Smin.Nonempty := ⟨m₀, hm₀⟩
  have hm_prop : ∀ c ∈ Smin, ∃ hc : c.Nonempty, BDDeriv {clause c hc} φ := fun c hc ↦
    ((mem_fullDNFClauses_iff X φ c).mp (Finset.mem_filter.mp hc).1).2
  let f : {c : Finset (Lit V) // c ∈ Smin} → BDFormula V := fun c ↦
    clause c.1 (hm_prop c.1 c.2).1
  let ψ : BDFormula V := finsetBigOr Smin.attach f (Finset.attach_nonempty_iff.mpr hSmin_ne)
  have hconj : ψ.conjClauses = Smin.attach.toList.map f := by
    change (listBigOr (Smin.attach.toList.map f) _).conjClauses = _
    have hcl : ∀ a ∈ Smin.attach.toList.map f, a.conjClauses = [a] := fun a ha ↦ by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha; exact conjClauses_clause c.1 _
    suffices ∀ (L : List (BDFormula V)) (hL : L ≠ []), (∀ a ∈ L, a.conjClauses = [a]) →
        (listBigOr L hL).conjClauses = L from this _ _ hcl
    intro L hL ha
    induction L with
    | nil => exact absurd rfl hL
    | cons x xs ih =>
        cases xs with
        | nil => exact ha x (List.mem_singleton_self x)
        | cons y ys =>
            rw [listBigOr_cons_cons, conjClauses_or, ha x List.mem_cons_self,
              ih (List.cons_ne_nil y ys) fun a hm ↦ ha a (List.mem_cons_of_mem _ hm),
              List.singleton_append]
  refine ⟨ψ, ⟨fun d hd ↦ ?_, fun i j hij hsub ↦ ?_⟩, ?_⟩
  · rw [hconj] at hd
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
    exact isIrredundantClause_clause c.1 _
  · have hnodup : (Smin.attach.toList.map f).Nodup := by
      refine List.Nodup.map (fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq ↦ Subtype.ext ?_) Smin.attach.nodup_toList
      ext l
      rw [← mem_litList_clause_iff c₁ (hm_prop c₁ hc₁).1 l,
        ← mem_litList_clause_iff c₂ (hm_prop c₂ hc₂).1 l]
      change l ∈ (f ⟨c₁, hc₁⟩).litList ↔ l ∈ (f ⟨c₂, hc₂⟩).litList
      rw [heq]
    let ai := ψ.conjClauses[i]
    let aj := ψ.conjClauses[j]
    have hci : ai ∈ Smin.attach.toList.map f := hconj ▸ List.getElem_mem ..
    have hcj : aj ∈ Smin.attach.toList.map f := hconj ▸ List.getElem_mem ..
    obtain ⟨ci, _, hci_eq⟩ := List.mem_map.mp hci
    obtain ⟨cj, _, hcj_eq⟩ := List.mem_map.mp hcj
    have hne_fg : ai ≠ aj := fun heq ↦
      hij ((List.nodup_iff_injective_getElem.mp (by simpa [hconj] using hnodup)) heq)
    have hne_c : ci.1 ≠ cj.1 := fun hce ↦ hne_fg (by rw [← hci_eq, ← hcj_eq, Subtype.ext hce])
    have hsub_c : ci.1 ⊆ cj.1 := fun l hl ↦ by
      rw [← mem_litList_clause_iff ci.1 (hm_prop ci.1 ci.2).1 l] at hl
      have hl1 : l ∈ (f ci).litList := hl
      rw [hci_eq] at hl1
      have hl' : l ∈ aj.litList := hsub hl1
      rw [← hcj_eq] at hl'
      exact (mem_litList_clause_iff cj.1 (hm_prop cj.1 cj.2).1 l).mp hl'
    exact hne_c ((Finset.mem_filter.mp cj.2).2 ci.1 (Finset.mem_filter.mp ci.2).1 hsub_c)
  · refine (bdEquiv_iff _ _).mpr ⟨?_, ?_⟩
    · have hfull := ((bdEquiv_iff _ _).mp (bdEquiv_fullDNF X φ Finset.Subset.rfl)).1
      refine bddDeriv_finsetBigOr_elim' _ _ hfull fun c _ ↦ ?_
      obtain ⟨m, hmSmin, hmc⟩ := hmin_of c.1 c.2
      have hm_der := bddDeriv_finsetBigOr_of_mem f (Finset.attach_nonempty_iff.mpr hSmin_ne)
        (Finset.mem_attach _ ⟨m, hmSmin⟩)
      have hcm : BDDeriv {clause c.1 ((mem_fullDNFClauses_iff X φ c.1).mp c.2).2.1}
          (clause m (hm_prop m hmSmin).1) :=
        bddDeriv_finsetBigAnd Lit.toBDFormula _ fun l hl ↦
          bddDeriv_mem_of_finsetBigAnd Lit.toBDFormula _ (hmc hl)
      exact (BDDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hcm) hm_der).mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    · refine bddDeriv_finsetBigOr_elim' f (Finset.attach_nonempty_iff.mpr hSmin_ne)
        (.hyp (Set.mem_singleton _)) fun c _ ↦ ?_
      exact (hm_prop c.1 c.2).2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

end CanonicalAndDNF
end BDFormula

namespace BDStarFormula
section CanonicalAndDNF
variable {V : Type*}

lemma posSupport_canonicalBDModel_clause_iff (s c : Finset (Lit V)) :
    posSupport (canonicalBDModel V) s (clause c) ↔ c ⊆ s := by
  rw [clause_def, posSupport_finsetBigAnd_iff]
  exact ⟨fun h l hl ↦ by cases l <;> simpa using h _ hl,
    fun hsub l hl ↦ by cases l <;> simpa using hsub hl⟩

/-- Fundamental clause lemma on `canonicalBDModel V` for `BDStarFormula`. -/
theorem posSupport_canonicalBDModel_iff_bdStarDeriv (c : Finset (Lit V)) (φ : BDStarFormula V) :
    posSupport (canonicalBDModel V) c φ ↔ BDStarDeriv {clause c} φ := by
  constructor
  · intro hsat
    have hnnf := (bdStarEquiv_iff φ (nnfPos φ)).mp (bdStarEquiv_nnfPos φ)
    have hpos_nnf : posSupport (canonicalBDModel V) c (nnfPos φ) :=
      BDStarDeriv.sound_posSupport (canonicalBDModel V) c hnnf.1 fun γ hγ ↦
        Set.mem_singleton_iff.mp hγ ▸ hsat
    suffices ∀ ψ : BDStarFormula V, IsNNF ψ → posSupport (canonicalBDModel V) c ψ →
        BDStarDeriv {clause c} ψ from
      .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ this (nnfPos φ) (isNNF_nnfPos φ) hpos_nnf)
        hnnf.2
    intro ψ hnnf hpos
    induction hnnf with
    | var _ | neg_var _ =>
        exact bdStarDeriv_mem_of_finsetBigAnd Lit.toBDStarFormula (by simpa using hpos)
    | top => exact BDStarDeriv.topIntro
    | bot => simp at hpos
    | and _ _ ih₁ ih₂ => exact BDStarDeriv.andIntro (ih₁ hpos.1) (ih₂ hpos.2)
    | or _ _ ih₁ ih₂ =>
        exact hpos.elim (BDStarDeriv.orIntroLeft ∘ ih₁) (BDStarDeriv.orIntroRight ∘ ih₂)
  · intro hder
    exact BDStarDeriv.sound_posSupport (canonicalBDModel V) c hder fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ, posSupport_canonicalBDModel_clause_iff]

section FullDNFStar

/-- Subsets `c ⊆ X` whose conjunction entails `φ` in `BD*`. -/
noncomputable def fullDNFStarClauses (X : Finset (Lit V)) (φ : BDStarFormula V) :
    Finset (Finset (Lit V)) := by
  classical
  exact X.powerset.filter (fun c ↦ BDStarDeriv {clause c} φ)

lemma mem_fullDNFStarClauses_iff (X : Finset (Lit V)) (φ : BDStarFormula V)
    (c : Finset (Lit V)) :
    c ∈ fullDNFStarClauses X φ ↔ c ⊆ X ∧ BDStarDeriv {clause c} φ := by
  classical
  simp [fullDNFStarClauses]

/-- The $X$-full disjunctive normal form `fDNF^*_X(φ)` of `φ : BDStarFormula V`. -/
noncomputable def fullDNFStar (X : Finset (Lit V)) (φ : BDStarFormula V) : BDStarFormula V :=
  finsetBigOr (fullDNFStarClauses X φ) clause

theorem isDNF_fullDNFStar (X : Finset (Lit V)) (φ : BDStarFormula V) :
    IsDNF (fullDNFStar X φ) := by
  refine isDNF_listBigOr fun ψ hψ ↦ ?_
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hψ
  exact isConjClause_clause c

private theorem bdStarDeriv_fullDNFStar_of_isNNF [DecidableEq V] {X : Finset (Lit V)}
    {ψ : BDStarFormula V} (hnnf : IsNNF ψ) (hsub : ψ.lits ⊆ X) :
    BDStarDeriv {ψ} (fullDNFStar X ψ) := by
  induction hnnf with
  | var v =>
      have hmem : ({Lit.pos v} : Finset (Lit V)) ∈ fullDNFStarClauses X (var v) :=
        (mem_fullDNFStarClauses_iff _ _ _).mpr ⟨by simpa using hsub,
          bdStarDeriv_mem_of_finsetBigAnd Lit.toBDStarFormula (Finset.mem_singleton_self _)⟩
      refine BDStarDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
        bdStarDeriv_finsetBigAnd Lit.toBDStarFormula fun l hl ↦ ?_)
        (bdStarDeriv_finsetBigOr_of_mem clause hmem)
      rw [Finset.mem_singleton.mp hl, Lit.toBDStarFormula_pos]
      exact .hyp (Set.mem_singleton _)
  | neg_var v =>
      have hmem : ({Lit.neg v} : Finset (Lit V)) ∈ fullDNFStarClauses X (var v).neg :=
        (mem_fullDNFStarClauses_iff _ _ _).mpr ⟨by simpa using hsub,
          bdStarDeriv_mem_of_finsetBigAnd Lit.toBDStarFormula (Finset.mem_singleton_self _)⟩
      refine BDStarDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
        bdStarDeriv_finsetBigAnd Lit.toBDStarFormula fun l hl ↦ ?_)
        (bdStarDeriv_finsetBigOr_of_mem clause hmem)
      rw [Finset.mem_singleton.mp hl, Lit.toBDStarFormula_neg]
      exact .hyp (Set.mem_singleton _)
  | top =>
      have hmem : (∅ : Finset (Lit V)) ∈ fullDNFStarClauses X top :=
        (mem_fullDNFStarClauses_iff X top ∅).mpr ⟨Finset.empty_subset _, BDStarDeriv.topIntro⟩
      exact BDStarDeriv.cut
        (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ bdStarDeriv_finsetBigAnd Lit.toBDStarFormula
          fun _ hl ↦ absurd hl (Finset.notMem_empty _))
        (bdStarDeriv_finsetBigOr_of_mem clause hmem)
  | bot => exact BDStarDeriv.botElim (.hyp (Set.mem_singleton _))
  | @or φ₁ φ₂ _ _ ih₁ ih₂ =>
      refine BDStarDeriv.orElim' (.hyp (Set.mem_singleton _)) ?_ ?_
      · refine BDStarDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
          (ih₁ (Finset.Subset.trans Finset.subset_union_left hsub)).mono
            (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) ?_
        refine bdStarDeriv_finsetBigOr_elim' clause (.hyp (Set.mem_singleton _)) fun c hc ↦ ?_
        have hcm := (mem_fullDNFStarClauses_iff X φ₁ c).mp hc
        exact (bdStarDeriv_finsetBigOr_of_mem clause
          ((mem_fullDNFStarClauses_iff _ _ _).mpr ⟨hcm.1, BDStarDeriv.orIntroLeft hcm.2⟩)).mono
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      · refine BDStarDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
          (ih₂ (Finset.Subset.trans Finset.subset_union_right hsub)).mono
            (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) ?_
        refine bdStarDeriv_finsetBigOr_elim' clause (.hyp (Set.mem_singleton _)) fun c hc ↦ ?_
        have hcm := (mem_fullDNFStarClauses_iff X φ₂ c).mp hc
        exact (bdStarDeriv_finsetBigOr_of_mem clause
          ((mem_fullDNFStarClauses_iff _ _ _).mpr ⟨hcm.1, BDStarDeriv.orIntroRight hcm.2⟩)).mono
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  | @and φ₁ φ₂ _ _ ih₁ ih₂ =>
      have hd₁ : BDStarDeriv {φ₁.and φ₂} (fullDNFStar X φ₁) :=
        BDStarDeriv.cut1 (BDStarDeriv.andElimLeft (.hyp (Set.mem_singleton _)))
          ((ih₁ (Finset.Subset.trans Finset.subset_union_left hsub)).mono
            (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      have hd₂ : BDStarDeriv {φ₁.and φ₂} (fullDNFStar X φ₂) :=
        BDStarDeriv.cut1 (BDStarDeriv.andElimRight (.hyp (Set.mem_singleton _)))
          ((ih₂ (Finset.Subset.trans Finset.subset_union_right hsub)).mono
            (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      refine bdStarDeriv_finsetBigOr_elim' clause hd₁ fun c₁ hc₁ ↦ ?_
      refine bdStarDeriv_finsetBigOr_elim' clause (hd₂.mono (Set.subset_insert _ _)) fun c₂ hc₂ ↦ ?_
      have hc₁' := (mem_fullDNFStarClauses_iff X φ₁ c₁).mp hc₁
      have hc₂' := (mem_fullDNFStarClauses_iff X φ₂ c₂).mp hc₂
      have hder12 : BDStarDeriv {clause (c₁ ∪ c₂)} (φ₁.and φ₂) := BDStarDeriv.andIntro
        (.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ bdStarDeriv_finsetBigAnd Lit.toBDStarFormula
          fun l hl ↦ bdStarDeriv_mem_of_finsetBigAnd Lit.toBDStarFormula
            (Finset.mem_union_left _ hl)) hc₁'.2)
        (.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ bdStarDeriv_finsetBigAnd Lit.toBDStarFormula
          fun l hl ↦ bdStarDeriv_mem_of_finsetBigAnd Lit.toBDStarFormula
            (Finset.mem_union_right _ hl)) hc₂'.2)
      have hmem12 : c₁ ∪ c₂ ∈ fullDNFStarClauses X (φ₁.and φ₂) :=
        (mem_fullDNFStarClauses_iff _ _ _).mpr ⟨Finset.union_subset hc₁'.1 hc₂'.1, hder12⟩
      have hto12 : BDStarDeriv (insert (clause c₂) (insert (clause c₁) {φ₁.and φ₂}))
          (clause (c₁ ∪ c₂)) :=
        bdStarDeriv_finsetBigAnd Lit.toBDStarFormula fun l hl ↦ by
          rcases Finset.mem_union.mp hl with hl₁ | hl₂
          · exact (bdStarDeriv_mem_of_finsetBigAnd Lit.toBDStarFormula hl₁).mono
              (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          · exact (bdStarDeriv_mem_of_finsetBigAnd Lit.toBDStarFormula hl₂).mono
              (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      exact BDStarDeriv.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hto12)
        (bdStarDeriv_finsetBigOr_of_mem clause hmem12)

/-- Every `φ : BDStarFormula V` is provably equivalent in `BD*` to `fullDNFStar X φ` when
`φ.lits ⊆ X`. -/
theorem bdStarEquiv_fullDNFStar [DecidableEq V] (X : Finset (Lit V)) (φ : BDStarFormula V)
    (hsub : φ.lits ⊆ X) : BDStarEquiv φ (fullDNFStar X φ) := by
  refine (bdStarEquiv_iff _ _).mpr ⟨?_, ?_⟩
  · have hnnf := (bdStarEquiv_iff φ (nnfPos φ)).mp (bdStarEquiv_nnfPos φ)
    have h1 := BDStarDeriv.cut1 hnnf.1
      ((bdStarDeriv_fullDNFStar_of_isNNF (isNNF_nnfPos φ) (by simpa using hsub)).mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    refine bdStarDeriv_finsetBigOr_elim' clause h1 fun c hc ↦ ?_
    have hc' := (mem_fullDNFStarClauses_iff X (nnfPos φ) c).mp hc
    have hmem : c ∈ fullDNFStarClauses X φ := (mem_fullDNFStarClauses_iff X φ c).mpr
      ⟨hc'.1, .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hc'.2) hnnf.2⟩
    exact (bdStarDeriv_finsetBigOr_of_mem clause hmem).mono
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · refine bdStarDeriv_finsetBigOr_elim' clause (.hyp (Set.mem_singleton _)) fun c hc ↦ ?_
    exact ((mem_fullDNFStarClauses_iff X φ c).mp hc).2.mono
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

end FullDNFStar

end CanonicalAndDNF
end BDStarFormula

end BelnapDunn
