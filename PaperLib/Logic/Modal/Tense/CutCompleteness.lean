module

public import PaperLib.Logic.Modal.Tense.Sequent
import Mathlib.Data.Fintype.EquivFin

/-!
# Cut Admissibility, Kripke Soundness, and Hilbert Equivalence for Bidirectional Tense Logic

Syntactic cut admissibility, Kripke frame soundness, and Hilbert calculus equivalence for the
cut-free labelled nested sequent calculus $\mathbf{LNS}_{\mathrm{Kt}}(\Pi)$:

- **Cut admissibility**: `TenseProvesAt.cut` and `TenseProves.cut`, eliminating cuts on `x : C` and
  `x : ¬C` by strong induction on formula size `C.size` and derivation heights.
- **Kripke soundness**: `TenseSequentValid`, `TenseProves.sound`, and
  `tenseSequentValid_singleton_iff`.
- **Hilbert calculus equivalence**: `KtPiProvable.toTenseProves` translating $\mathbf{Kt}_\Pi$
  derivations into cut-free labelled nested sequents.

## Main declarations

- `TenseProvesAt.cut`, `TenseProves.cut`: height-bounded and cut-free cut admissibility.
- `TenseSequentValid`, `tenseSequentValid_def`, `tenseSequentValid_iff`, `TenseProves.sound`,
  `tenseSequentValid_singleton_iff`: Kripke frame validity and soundness.
- `KtPiProvable.toTenseProves`: completeness from $\mathbf{Kt}_\Pi$ into cut-free sequents.
-/

public section

namespace PaperLib.TenseLogic

universe u w

/-! ### Cut admissibility -/

private def notBotPred {L : Type w} {V : Type u} (φ : LabelledTenseFormula L V) : Bool :=
  match φ.formula with
  | .bot => false
  | _ => true

private theorem filter_cons_subset {α : Type*} (a : α) (l : List α) (p : α → Bool) :
    (a :: l).filter p ⊆ a :: l.filter p := by
  intro x hx
  rcases List.mem_cons.mp (List.mem_filter.mp hx).1 with rfl | hxl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hxl, (List.mem_filter.mp hx).2⟩)

private theorem filter_bot_cons_subset {L : Type w} {V : Type u}
    (x : L) (Γ : List (LabelledTenseFormula L V)) :
    (⟨x, .bot⟩ :: Γ).filter notBotPred ⊆ Γ := by
  intro φ hφ
  obtain ⟨hmem, hp⟩ := List.mem_filter.mp hφ
  rcases List.mem_cons.mp hmem with rfl | hmemΓ
  · simp [notBotPred] at hp
  · exact hmemΓ

private theorem eraseBot {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (d : TenseDeriv «Π» R Γ) :
    TenseProves «Π» R (Γ.filter notBotPred) := by
  induction d with
  | id h₁ h₂ =>
    exact ⟨.id (List.mem_filter.mpr ⟨h₁, rfl⟩) (List.mem_filter.mpr ⟨h₂, rfl⟩)⟩
  | top h => exact ⟨.top (List.mem_filter.mpr ⟨h, rfl⟩)⟩
  | @or R Γ x A B h _ ih =>
    obtain ⟨d₁'⟩ := ih.weaken (List.Subset.refl _)
      (List.Subset.trans (filter_cons_subset _ _ _)
        (List.cons_subset_cons _ (filter_cons_subset _ _ _)))
    exact ⟨.or (List.mem_filter.mpr ⟨h, rfl⟩) d₁'⟩
  | @and R Γ x A B h _ _ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁.weaken (List.Subset.refl _) (filter_cons_subset _ _ _)
    obtain ⟨d₂'⟩ := ih₂.weaken (List.Subset.refl _) (filter_cons_subset _ _ _)
    exact ⟨.and (List.mem_filter.mpr ⟨h, rfl⟩) d₁' d₂'⟩
  | @fdia R Γ x A y h hp _ ih =>
    obtain ⟨d₁'⟩ := ih.weaken (List.Subset.refl _) (filter_cons_subset _ _ _)
    exact ⟨.fdia (List.mem_filter.mpr ⟨h, rfl⟩) hp d₁'⟩
  | @fbox R Γ x A y h hy _ ih =>
    obtain ⟨d₁'⟩ := ih.weaken (List.Subset.refl _) (filter_cons_subset _ _ _)
    have hy' : y ∉ seqLabels R (Γ.filter notBotPred) :=
      fun hmem ↦ hy (seqLabels_subset_of_subset (List.Subset.refl _)
        (fun _ hm ↦ (List.mem_filter.mp hm).1) hmem)
    exact ⟨.fbox (List.mem_filter.mpr ⟨h, rfl⟩) hy' d₁'⟩
  | @pdia R Γ x A y h hp _ ih =>
    obtain ⟨d₁'⟩ := ih.weaken (List.Subset.refl _) (filter_cons_subset _ _ _)
    exact ⟨.pdia (List.mem_filter.mpr ⟨h, rfl⟩) hp d₁'⟩
  | @pbox R Γ x A y h hy _ ih =>
    obtain ⟨d₁'⟩ := ih.weaken (List.Subset.refl _) (filter_cons_subset _ _ _)
    have hy' : y ∉ seqLabels R (Γ.filter notBotPred) :=
      fun hmem ↦ hy (seqLabels_subset_of_subset (List.Subset.refl _)
        (fun _ hm ↦ (List.mem_filter.mp hm).1) hmem)
    exact ⟨.pbox (List.mem_filter.mpr ⟨h, rfl⟩) hy' d₁'⟩

private theorem subset_swap₂ {α : Type*} (a b : α) (l : List α) : a :: b :: l ⊆ b :: a :: l := by
  intro x hx; simp only [List.mem_cons] at hx ⊢; tauto

private theorem subset_rot₃ {α : Type*} (a b c : α) (l : List α) :
    a :: b :: c :: l ⊆ c :: a :: b :: l := by
  intro x hx; simp only [List.mem_cons] at hx ⊢; tauto

private theorem TenseProvesAt.swap {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {a b : LabelledTenseFormula L V}
    (hd : TenseProvesAt «Π» h R (a :: b :: Γ)) : TenseProvesAt «Π» h R (b :: a :: Γ) :=
  hd.weaken (List.Subset.refl _) (subset_swap₂ _ _ _)

private theorem TenseProvesAt.rot₃ {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {a b c : LabelledTenseFormula L V}
    (hd : TenseProvesAt «Π» h R (a :: b :: c :: Γ)) :
    TenseProvesAt «Π» h R (c :: a :: b :: Γ) :=
  hd.weaken (List.Subset.refl _) (subset_rot₃ _ _ _ _)

private theorem TenseProvesAt.cons {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (a : LabelledTenseFormula L V)
    (hd : TenseProvesAt «Π» h R Γ) : TenseProvesAt «Π» h R (a :: Γ) :=
  hd.weaken (List.Subset.refl _) (List.subset_cons_self _ _)

private abbrev boxFormula {V : Type u} (isFwd : Bool) (A : TenseFormula V) : TenseFormula V :=
  if isFwd then .fbox A else .pbox A

private theorem cut_atom {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h₁ h₂ : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x : L} {v : V}
    (hd₁ : TenseProvesAt «Π» h₁ R (⟨x, .atom v⟩ :: Γ))
    (hd₂ : TenseProvesAt «Π» h₂ R (⟨x, .negAtom v⟩ :: Γ)) :
    TenseProves «Π» R Γ := by
  induction h₁ generalizing R Γ with
  | zero =>
    obtain ⟨d₁, hd₁⟩ := hd₁
    cases d₁ with
    | id hmem₁ hmem₂ =>
      rcases List.mem_cons.mp hmem₁ with hEq₁ | hΓ₁
      · cases hEq₁
        rcases List.mem_cons.mp hmem₂ with hEq₂ | hΓ₂; · cases hEq₂
        exact hd₂.toTenseProves.weaken (List.Subset.refl _)
          (by intro φ hφ; rcases List.mem_cons.mp hφ with rfl | hφ <;> assumption)
      · rcases List.mem_cons.mp hmem₂ with hEq₂ | hΓ₂; · cases hEq₂
        exact ⟨.id hΓ₁ hΓ₂⟩
    | top hmem =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases hEq
      exact ⟨.top hΓ⟩
    | _ => simp at hd₁
  | succ h₁ ih =>
    obtain ⟨d₁, hd₁⟩ := hd₁
    cases d₁ with
    | id hmem₁ hmem₂ =>
      rcases List.mem_cons.mp hmem₁ with hEq₁ | hΓ₁
      · cases hEq₁
        rcases List.mem_cons.mp hmem₂ with hEq₂ | hΓ₂; · cases hEq₂
        exact hd₂.toTenseProves.weaken (List.Subset.refl _)
          (by intro φ hφ; rcases List.mem_cons.mp hφ with rfl | hφ <;> assumption)
      · rcases List.mem_cons.mp hmem₂ with hEq₂ | hΓ₂; · cases hEq₂
        exact ⟨.id hΓ₁ hΓ₂⟩
    | top hmem =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases hEq
      exact ⟨.top hΓ⟩
    | @or _ _ u A B hmem d₁' =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases hEq
      obtain ⟨d'⟩ := ih (TenseProvesAt.rot₃ ⟨d₁', Nat.le_of_succ_le_succ hd₁⟩)
        (hd₂.cons ⟨u, .or A B⟩).invOr.rot₃
      exact ⟨.or hΓ d'⟩
    | @and _ _ u A B hmem d₁' d₁'' =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases hEq
      have hd₁' : d₁'.height ≤ h₁ := Nat.le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hd₁)
      have hd₁'' : d₁''.height ≤ h₁ := Nat.le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hd₁)
      obtain ⟨dA⟩ := ih (TenseProvesAt.swap ⟨d₁', hd₁'⟩) (hd₂.cons ⟨u, .and A B⟩).invAndLeft.swap
      obtain ⟨dB⟩ := ih (TenseProvesAt.swap ⟨d₁'', hd₁''⟩) (hd₂.cons ⟨u, .and A B⟩).invAndRight.swap
      exact ⟨.and hΓ dA dB⟩
    | @fdia _ _ u A y hmem hpath d₁' =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases hEq
      obtain ⟨d'⟩ := ih (TenseProvesAt.swap ⟨d₁', Nat.le_of_succ_le_succ hd₁⟩)
        (hd₂.cons ⟨y, A⟩).swap
      exact ⟨.fdia hΓ hpath d'⟩
    | @fbox _ _ u A y hmem hy d₁' =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases hEq
      have huy : u ≠ y := fun h ↦ hy (h ▸ label_mem_seqLabels (List.mem_cons_of_mem _ hΓ))
      have hy' : y ∉ seqLabels R (⟨u, .fbox A⟩ :: ⟨x, .negAtom v⟩ :: Γ) := by
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hy ⊢; tauto
      obtain ⟨d'⟩ := ih (TenseProvesAt.swap ⟨d₁', Nat.le_of_succ_le_succ hd₁⟩)
        ((hd₂.cons ⟨u, .fbox A⟩).invFBox hy').swap
      exact ⟨.fbox hΓ
        (fun h ↦ hy (by rw [seqLabels_cons_formula]; exact Finset.mem_insert_of_mem h)) d'⟩
    | @pdia _ _ u A y hmem hpath d₁' =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases hEq
      obtain ⟨d'⟩ := ih (TenseProvesAt.swap ⟨d₁', Nat.le_of_succ_le_succ hd₁⟩)
        (hd₂.cons ⟨y, A⟩).swap
      exact ⟨.pdia hΓ hpath d'⟩
    | @pbox _ _ u A y hmem hy d₁' =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases hEq
      have huy : u ≠ y := fun h ↦ hy (h ▸ label_mem_seqLabels (List.mem_cons_of_mem _ hΓ))
      have hy' : y ∉ seqLabels R (⟨u, .pbox A⟩ :: ⟨x, .negAtom v⟩ :: Γ) := by
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hy ⊢; tauto
      obtain ⟨d'⟩ := ih (TenseProvesAt.swap ⟨d₁', Nat.le_of_succ_le_succ hd₁⟩)
        ((hd₂.cons ⟨u, .pbox A⟩).invPBox hy').swap
      exact ⟨.pbox hΓ
        (fun h ↦ hy (by rw [seqLabels_cons_formula]; exact Finset.mem_insert_of_mem h)) d'⟩

private abbrev diaFormula {V : Type u} (isFwd : Bool) (A : TenseFormula V) : TenseFormula V :=
  if isFwd then .fdia A else .pdia A

private theorem cutBox_aux {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h₁ h₂ : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (isFwd : Bool) {x : L} (A : TenseFormula V)
    (ihA : ∀ {h₁' h₂' : ℕ} {R' : List (TenseRelAtom L)}
      {Γ' : List (LabelledTenseFormula L V)} {z' : L},
      TenseProvesAt «Π» h₁' R' (⟨z', A⟩ :: Γ') →
      TenseProvesAt «Π» h₂' R' (⟨z', A.neg⟩ :: Γ') →
      TenseProves «Π» R' Γ')
    (hd₁ : TenseProvesAt «Π» h₁ R (⟨x, boxFormula isFwd A⟩ :: Γ))
    (hd₂ : TenseProvesAt «Π» h₂ R (⟨x, diaFormula isFwd A.neg⟩ :: Γ)) :
    TenseProves «Π» R Γ := by
  induction h₂ generalizing R Γ with
  | zero =>
    obtain ⟨d₂, hd₂⟩ := hd₂
    cases d₂ with
    | id hmem₁ hmem₂ =>
      rcases List.mem_cons.mp hmem₁ with hEq₁ | hΓ₁; · cases isFwd <;> cases hEq₁
      rcases List.mem_cons.mp hmem₂ with hEq₂ | hΓ₂; · cases isFwd <;> cases hEq₂
      exact ⟨.id hΓ₁ hΓ₂⟩
    | top hmem =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases isFwd <;> cases hEq
      exact ⟨.top hΓ⟩
    | _ => simp at hd₂
  | succ h₂ ih₂ =>
    obtain ⟨d₂, hd₂⟩ := hd₂
    cases d₂ with
    | id hmem₁ hmem₂ =>
      rcases List.mem_cons.mp hmem₁ with hEq₁ | hΓ₁; · cases isFwd <;> cases hEq₁
      rcases List.mem_cons.mp hmem₂ with hEq₂ | hΓ₂; · cases isFwd <;> cases hEq₂
      exact ⟨.id hΓ₁ hΓ₂⟩
    | top hmem =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases isFwd <;> cases hEq
      exact ⟨.top hΓ⟩
    | @or _ _ u B C hmem d₂' =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases isFwd <;> cases hEq
      obtain ⟨d'⟩ := ih₂ (hd₁.cons ⟨u, .or B C⟩).invOr.rot₃
        (TenseProvesAt.rot₃ ⟨d₂', Nat.le_of_succ_le_succ hd₂⟩)
      exact ⟨.or hΓ d'⟩
    | @and _ _ u B C hmem d₂' d₂'' =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases isFwd <;> cases hEq
      have hd₂' : d₂'.height ≤ h₂ := Nat.le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hd₂)
      have hd₂'' : d₂''.height ≤ h₂ := Nat.le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hd₂)
      obtain ⟨dB⟩ := ih₂ (hd₁.cons ⟨u, .and B C⟩).invAndLeft.swap (TenseProvesAt.swap ⟨d₂', hd₂'⟩)
      obtain ⟨dC⟩ :=
        ih₂ (hd₁.cons ⟨u, .and B C⟩).invAndRight.swap (TenseProvesAt.swap ⟨d₂'', hd₂''⟩)
      exact ⟨.and hΓ dB dC⟩
    | @fdia _ _ u B y hmem hpath d₂' =>
      have hd₂' : d₂'.height ≤ h₂ := Nat.le_of_succ_le_succ hd₂
      rcases List.mem_cons.mp hmem with hEq | hΓ
      · cases isFwd
        · cases hEq
        · cases hEq
          obtain ⟨d_yneg⟩ := ih₂ (hd₁.cons ⟨y, A.neg⟩).swap (TenseProvesAt.swap ⟨d₂', hd₂'⟩)
          obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (seqLabels R (⟨x, .fbox A⟩ :: Γ))
          exact ihA ((hd₁.invFBox hz).elimRelAtom
            (fun h ↦ hz (by rw [seqLabels_cons_formula]; exact Finset.mem_insert_of_mem h))
            hpath) ⟨d_yneg, le_rfl⟩
      · obtain ⟨d'⟩ := ih₂ (hd₁.cons ⟨y, B⟩).swap (TenseProvesAt.swap ⟨d₂', hd₂'⟩)
        exact ⟨.fdia hΓ hpath d'⟩
    | @fbox _ _ u B y hmem hy d₂' =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases isFwd <;> cases hEq
      have huy : u ≠ y := fun h ↦ hy (h ▸ label_mem_seqLabels (List.mem_cons_of_mem _ hΓ))
      have hy' : y ∉ seqLabels R (⟨u, .fbox B⟩ :: ⟨x, boxFormula isFwd A⟩ :: Γ) := by
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hy ⊢; tauto
      obtain ⟨d'⟩ := ih₂ ((hd₁.cons ⟨u, .fbox B⟩).invFBox hy').swap
        (TenseProvesAt.swap ⟨d₂', Nat.le_of_succ_le_succ hd₂⟩)
      exact ⟨.fbox hΓ
        (fun h ↦ hy (by rw [seqLabels_cons_formula]; exact Finset.mem_insert_of_mem h)) d'⟩
    | @pdia _ _ u B y hmem hpath d₂' =>
      have hd₂' : d₂'.height ≤ h₂ := Nat.le_of_succ_le_succ hd₂
      rcases List.mem_cons.mp hmem with hEq | hΓ
      · cases isFwd
        · cases hEq
          obtain ⟨d_yneg⟩ := ih₂ (hd₁.cons ⟨y, A.neg⟩).swap (TenseProvesAt.swap ⟨d₂', hd₂'⟩)
          obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (seqLabels R (⟨x, .pbox A⟩ :: Γ))
          exact ihA ((hd₁.invPBox hz).elimRelAtomBwd
            (fun h ↦ hz (by rw [seqLabels_cons_formula]; exact Finset.mem_insert_of_mem h))
            hpath) ⟨d_yneg, le_rfl⟩
        · cases hEq
      · obtain ⟨d'⟩ := ih₂ (hd₁.cons ⟨y, B⟩).swap (TenseProvesAt.swap ⟨d₂', hd₂'⟩)
        exact ⟨.pdia hΓ hpath d'⟩
    | @pbox _ _ u B y hmem hy d₂' =>
      rcases List.mem_cons.mp hmem with hEq | hΓ; · cases isFwd <;> cases hEq
      have huy : u ≠ y := fun h ↦ hy (h ▸ label_mem_seqLabels (List.mem_cons_of_mem _ hΓ))
      have hy' : y ∉ seqLabels R (⟨u, .pbox B⟩ :: ⟨x, boxFormula isFwd A⟩ :: Γ) := by
        simp only [seqLabels_cons_formula, Finset.mem_insert] at hy ⊢; tauto
      obtain ⟨d'⟩ := ih₂ ((hd₁.cons ⟨u, .pbox B⟩).invPBox hy').swap
        (TenseProvesAt.swap ⟨d₂', Nat.le_of_succ_le_succ hd₂⟩)
      exact ⟨.pbox hΓ
        (fun h ↦ hy (by rw [seqLabels_cons_formula]; exact Finset.mem_insert_of_mem h)) d'⟩

/-- Height-bounded cut admissibility for $\mathbf{LNS}_{\mathrm{Kt}}(\Pi)$: from derivations of
`R ⊢ x : C, Γ` and `R ⊢ x : ¬C, Γ`, obtain a cut-free derivation of `R ⊢ Γ`. -/
theorem TenseProvesAt.cut {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {h₁ h₂ : ℕ} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x : L} {C : TenseFormula V}
    (hd₁ : TenseProvesAt «Π» h₁ R (⟨x, C⟩ :: Γ))
    (hd₂ : TenseProvesAt «Π» h₂ R (⟨x, C.neg⟩ :: Γ)) :
    TenseProves «Π» R Γ := by
  induction hC : C.size using Nat.strong_induction_on generalizing C h₁ h₂ R Γ x with
  | ind n ih =>
    cases C with
    | top =>
      obtain ⟨d₂, _⟩ := hd₂
      exact (eraseBot d₂).weaken (List.Subset.refl _) (filter_bot_cons_subset x Γ)
    | bot =>
      obtain ⟨d₁, _⟩ := hd₁
      exact (eraseBot d₁).weaken (List.Subset.refl _) (filter_bot_cons_subset x Γ)
    | atom v => exact cut_atom hd₁ hd₂
    | negAtom v => exact cut_atom hd₂ hd₁
    | or A B =>
      have hA : A.size < n := by subst hC; simp
      have hB : B.size < n := by subst hC; simp
      have h2A := hd₂.invAndLeft.weaken (List.Subset.refl _)
        (List.cons_subset_cons _ (List.subset_cons_self ⟨x, B⟩ Γ))
      obtain ⟨dB⟩ := ih A.size hA hd₁.invOr h2A rfl
      exact ih B.size hB ⟨dB, le_rfl⟩ hd₂.invAndRight rfl
    | and A B =>
      have hA : A.size < n := by subst hC; simp
      have hB : B.size < n := by subst hC; simp
      have h1A := hd₁.invAndLeft.weaken (List.Subset.refl _)
        (List.cons_subset_cons _ (List.subset_cons_self ⟨x, B.neg⟩ Γ))
      obtain ⟨dBneg⟩ := ih A.size hA h1A hd₂.invOr rfl
      exact ih B.size hB hd₁.invAndRight ⟨dBneg, le_rfl⟩ rfl
    | fbox A =>
      have hA : A.size < n := by subst hC; simp
      exact cutBox_aux true A (fun ha hb ↦ ih A.size hA ha hb rfl) hd₁ hd₂
    | fdia A =>
      have hA : A.neg.size < n := by subst hC; simp
      have hd₁' : TenseProvesAt «Π» h₁ R (⟨x, diaFormula true A.neg.neg⟩ :: Γ) := by
        simpa [diaFormula] using hd₁
      exact cutBox_aux true A.neg (fun ha hb ↦ ih A.neg.size hA ha hb rfl) hd₂ hd₁'
    | pbox A =>
      have hA : A.size < n := by subst hC; simp
      exact cutBox_aux false A (fun ha hb ↦ ih A.size hA ha hb rfl) hd₁ hd₂
    | pdia A =>
      have hA : A.neg.size < n := by subst hC; simp
      have hd₁' : TenseProvesAt «Π» h₁ R (⟨x, diaFormula false A.neg.neg⟩ :: Γ) := by
        simpa [diaFormula] using hd₁
      exact cutBox_aux false A.neg (fun ha hb ↦ ih A.neg.size hA ha hb rfl) hd₂ hd₁'

/-- Cut admissibility for $\mathbf{LNS}_{\mathrm{Kt}}(\Pi)$: if `R ⊢ x : C, Γ` and
`R ⊢ x : ¬C, Γ` are cut-free provable, then `R ⊢ Γ` is cut-free provable. -/
theorem TenseProves.cut {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} {x : L} {C : TenseFormula V}
    (hd₁ : TenseProves «Π» R (⟨x, C⟩ :: Γ))
    (hd₂ : TenseProves «Π» R (⟨x, C.neg⟩ :: Γ)) :
    TenseProves «Π» R Γ :=
  let ⟨d₁⟩ := hd₁
  let ⟨d₂⟩ := hd₂
  TenseProvesAt.cut ⟨d₁, le_rfl⟩ ⟨d₂, le_rfl⟩

/-! ### Kripke semantics soundness and Hilbert completeness -/

/-- Kripke frame validity of a labelled tense sequent `R ⊢ Γ` relative to path axioms `Π`:
in every Kripke frame `(W, r)` validating `Π`, every atomic valuation `val`, and every label
assignment `ρ : L → W` satisfying all relational atoms in `R`, at least one labelled formula in `Γ`
holds. -/
def TenseSequentValid {L : Type w} {V : Type u} («Π» : Set PathAxiom)
    (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) : Prop :=
  ∀ (W : Type (max w u)) (r : W → W → Prop) (val : V → W → Prop),
    (∀ F ∈ «Π», F.ValidOn r) → ∀ (ρ : L → W),
    (∀ a ∈ R, r (ρ a.src) (ρ a.dst)) →
    ∃ φ ∈ Γ, φ.formula.Satisfies r val (ρ φ.label)

/-- Definitional unfolding of `TenseSequentValid`. -/
lemma tenseSequentValid_def {L : Type w} {V : Type u} («Π» : Set PathAxiom)
    (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) :
    TenseSequentValid «Π» R Γ =
      (∀ (W : Type (max w u)) (r : W → W → Prop) (val : V → W → Prop),
        (∀ F ∈ «Π», F.ValidOn r) → ∀ (ρ : L → W),
        (∀ a ∈ R, r (ρ a.src) (ρ a.dst)) →
        ∃ φ ∈ Γ, φ.formula.Satisfies r val (ρ φ.label)) := by rfl

@[grind =] theorem tenseSequentValid_iff {L : Type w} {V : Type u} («Π» : Set PathAxiom)
    (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) :
    TenseSequentValid «Π» R Γ ↔
      ∀ (W : Type (max w u)) (r : W → W → Prop) (val : V → W → Prop),
        (∀ F ∈ «Π», F.ValidOn r) → ∀ (ρ : L → W),
        (∀ a ∈ R, r (ρ a.src) (ρ a.dst)) →
        ∃ φ ∈ Γ, φ.formula.Satisfies r val (ρ φ.label) := by rfl

/-- Kripke soundness of $\mathbf{LNS}_{\mathrm{Kt}}(\Pi)$: every cut-free provable labelled
sequent `R ⊢ Γ` is valid in all Kripke frames validating `Π`. -/
theorem TenseProves.sound {L : Type w} {V : Type u} [DecidableEq L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)}
    (hd : TenseProves «Π» R Γ) : TenseSequentValid «Π» R Γ := by
  obtain ⟨d⟩ := hd
  intro W r val hPi ρ hR
  induction d generalizing ρ with
  | @id R Γ x v h₁ h₂ =>
    by_cases hv : val v (ρ x)
    · exact ⟨⟨x, .atom v⟩, h₁, hv⟩
    · exact ⟨⟨x, .negAtom v⟩, h₂, hv⟩
  | @top R Γ x h => exact ⟨⟨x, .top⟩, h, trivial⟩
  | @or R Γ x A B h _ ih =>
    obtain ⟨φ, hφ, hsat⟩ := ih ρ hR
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact ⟨_, h, Or.inl hsat⟩
    · rcases List.mem_cons.mp hφ with rfl | hφ
      · exact ⟨_, h, Or.inr hsat⟩
      · exact ⟨φ, hφ, hsat⟩
  | @and R Γ x A B h _ _ ih₁ ih₂ =>
    obtain ⟨φ₁, hφ₁, hsat₁⟩ := ih₁ ρ hR
    obtain ⟨φ₂, hφ₂, hsat₂⟩ := ih₂ ρ hR
    rcases List.mem_cons.mp hφ₁ with rfl | hφ₁
    · rcases List.mem_cons.mp hφ₂ with rfl | hφ₂
      · exact ⟨_, h, ⟨hsat₁, hsat₂⟩⟩
      · exact ⟨φ₂, hφ₂, hsat₂⟩
    · exact ⟨φ₁, hφ₁, hsat₁⟩
  | @fdia R Γ x A y h hp _ ih =>
    obtain ⟨φ, hφ, hsat⟩ := ih ρ hR
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact ⟨_, h, ⟨ρ y, hp.rel hPi ρ hR, hsat⟩⟩
    · exact ⟨φ, hφ, hsat⟩
  | @fbox R Γ x A y h hy _ ih =>
    by_cases hA : ∀ w : W, r (ρ x) w → A.Satisfies r val w
    · exact ⟨_, h, hA⟩
    · push Not at hA
      obtain ⟨w, hrw, hnA⟩ := hA
      let ρ' : L → W := fun z ↦ if z = y then w else ρ z
      have hxy : x ≠ y := fun hEq ↦ hy (hEq ▸ label_mem_seqLabels h)
      have hR' : ∀ a ∈ (⟨x, y⟩ :: R), r (ρ' a.src) (ρ' a.dst) := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | haR
        · simp [ρ', hxy, hrw]
        · have hasrc : a.src ≠ y := fun hEq ↦ hy (hEq ▸ src_mem_seqLabels haR)
          have hadst : a.dst ≠ y := fun hEq ↦ hy (hEq ▸ dst_mem_seqLabels haR)
          simp [ρ', hasrc, hadst, hR a haR]
      obtain ⟨φ, hφ, hsat⟩ := ih ρ' hR'
      rcases List.mem_cons.mp hφ with rfl | hφ
      · simp only [ρ', ↓reduceIte] at hsat; exact False.elim (hnA hsat)
      · have hφy : φ.label ≠ y := fun hEq ↦ hy (hEq ▸ label_mem_seqLabels hφ)
        simp only [ρ', hφy, ↓reduceIte] at hsat; exact ⟨φ, hφ, hsat⟩
  | @pdia R Γ x A y h hp _ ih =>
    obtain ⟨φ, hφ, hsat⟩ := ih ρ hR
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact ⟨_, h, ⟨ρ y, hp.rel hPi ρ hR, hsat⟩⟩
    · exact ⟨φ, hφ, hsat⟩
  | @pbox R Γ x A y h hy _ ih =>
    by_cases hA : ∀ w : W, r w (ρ x) → A.Satisfies r val w
    · exact ⟨_, h, hA⟩
    · push Not at hA
      obtain ⟨w, hrw, hnA⟩ := hA
      let ρ' : L → W := fun z ↦ if z = y then w else ρ z
      have hxy : x ≠ y := fun hEq ↦ hy (hEq ▸ label_mem_seqLabels h)
      have hR' : ∀ a ∈ (⟨y, x⟩ :: R), r (ρ' a.src) (ρ' a.dst) := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | haR
        · simp [ρ', hxy, hrw]
        · have hasrc : a.src ≠ y := fun hEq ↦ hy (hEq ▸ src_mem_seqLabels haR)
          have hadst : a.dst ≠ y := fun hEq ↦ hy (hEq ▸ dst_mem_seqLabels haR)
          simp [ρ', hasrc, hadst, hR a haR]
      obtain ⟨φ, hφ, hsat⟩ := ih ρ' hR'
      rcases List.mem_cons.mp hφ with rfl | hφ
      · simp only [ρ', ↓reduceIte] at hsat; exact False.elim (hnA hsat)
      · have hφy : φ.label ≠ y := fun hEq ↦ hy (hEq ▸ label_mem_seqLabels hφ)
        simp only [ρ', hφy, ↓reduceIte] at hsat; exact ⟨φ, hφ, hsat⟩

/-- Equivalence between singleton sequent validity `TenseSequentValid Π [] [⟨x₀, φ⟩]` and
frame validity of `φ` over all Kripke frames validating `Π`. -/
theorem tenseSequentValid_singleton_iff {L : Type w} {V : Type u}
    («Π» : Set PathAxiom) (x₀ : L) (φ : TenseFormula V) :
    TenseSequentValid «Π» ([] : List (TenseRelAtom L)) [⟨x₀, φ⟩] ↔
      ∀ (W : Type (max w u)) (r : W → W → Prop),
        (∀ F ∈ «Π», F.ValidOn r) → φ.ValidOn r := by
  constructor
  · intro hval W r hPi val w
    obtain ⟨ψ, hψ, hsat⟩ := hval W r val hPi (fun _ ↦ w) (fun _ h ↦ nomatch h)
    rcases List.mem_singleton.mp hψ with rfl
    exact hsat
  · intro hval W r val hPi ρ _
    exact ⟨⟨x₀, φ⟩, List.mem_singleton.mpr rfl, hval W r hPi val (ρ x₀)⟩

private theorem tenseProves_prefixBox {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    («Π» : Set PathAxiom) (R : List (TenseRelAtom L))
    (Γ : List (LabelledTenseFormula L V)) (x : L) (s : List TenseModality)
    (ψ : TenseFormula V) (hmem : ⟨x, TenseModality.prefixBox s ψ⟩ ∈ Γ) :
    ∃ (y : L) (R' : List (TenseRelAtom L)),
      R ⊆ R' ∧ TenseWalk R' x y s ∧
        (TenseProves «Π» R' (⟨y, ψ⟩ :: Γ) → TenseProves «Π» R Γ) := by
  induction s generalizing R Γ x with
  | nil =>
    exact ⟨x, R, List.Subset.refl _, .nil x,
      fun h ↦ h.weaken (List.Subset.refl _) (List.cons_subset.mpr ⟨hmem, List.Subset.refl _⟩)⟩
  | cons m rest ih =>
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (seqLabels R Γ)
    cases m with
    | fwd =>
      obtain ⟨y, R', hR', hw, hP⟩ := ih (⟨x, z⟩ :: R) (⟨z, TenseModality.prefixBox rest ψ⟩ :: Γ) z
        List.mem_cons_self
      refine ⟨y, R', List.Subset.trans (List.subset_cons_self _ _) hR',
        .fwd (hR' List.mem_cons_self) hw, fun hd ↦ ?_⟩
      obtain ⟨d1⟩ := hP (hd.weaken (List.Subset.refl _)
        (List.cons_subset_cons _ (List.subset_cons_self _ _)))
      exact ⟨.fbox hmem hz d1⟩
    | bwd =>
      obtain ⟨y, R', hR', hw, hP⟩ := ih (⟨z, x⟩ :: R) (⟨z, TenseModality.prefixBox rest ψ⟩ :: Γ) z
        List.mem_cons_self
      refine ⟨y, R', List.Subset.trans (List.subset_cons_self _ _) hR',
        .bwd (hR' List.mem_cons_self) hw, fun hd ↦ ?_⟩
      obtain ⟨d1⟩ := hP (hd.weaken (List.Subset.refl _)
        (List.cons_subset_cons _ (List.subset_cons_self _ _)))
      exact ⟨.pbox hmem hz d1⟩

private lemma tenseProves_or {L : Type w} {V : Type u} [DecidableEq L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (x : L) (A B : TenseFormula V)
    (h : ⟨x, .or A B⟩ ∈ Γ) (hp : TenseProves «Π» R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ)) :
    TenseProves «Π» R Γ :=
  let ⟨d⟩ := hp; ⟨.or h d⟩

private lemma tenseProves_imp {L : Type w} {V : Type u} [DecidableEq L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (x : L) (A B : TenseFormula V)
    (h : ⟨x, A.imp B⟩ ∈ Γ) (hp : TenseProves «Π» R (⟨x, A.neg⟩ :: ⟨x, B⟩ :: Γ)) :
    TenseProves «Π» R Γ :=
  tenseProves_or x A.neg B h hp

private lemma tenseProves_and {L : Type w} {V : Type u} [DecidableEq L]
    {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)}
    {Γ : List (LabelledTenseFormula L V)} (x : L) (A B : TenseFormula V)
    (h : ⟨x, .and A B⟩ ∈ Γ)
    (hp₁ : TenseProves «Π» R (⟨x, A⟩ :: Γ)) (hp₂ : TenseProves «Π» R (⟨x, B⟩ :: Γ)) :
    TenseProves «Π» R Γ :=
  let ⟨d₁⟩ := hp₁; let ⟨d₂⟩ := hp₂; ⟨.and h d₁ d₂⟩

/-- Translation from Hilbert provability `KtPiProvable Π φ` to cut-free labelled sequent
provability `TenseProves Π [] [⟨x₀, φ⟩]` (using cut admissibility for modus ponens). -/
theorem KtPiProvable.toTenseProves {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {«Π» : Set PathAxiom} (x₀ : L) {φ : TenseFormula V}
    (h : KtPiProvable «Π» φ) :
    TenseProves «Π» ([] : List (TenseRelAtom L)) [⟨x₀, φ⟩] := by
  induction h generalizing x₀ with
  | ax_k φ ψ =>
    refine tenseProves_imp x₀ φ (ψ.imp φ) List.mem_cons_self
      (tenseProves_imp x₀ ψ φ (by simp) ?_)
    exact TenseProves.genId (x := x₀) φ (by simp) (by simp)
  | ax_s φ ψ χ =>
    refine tenseProves_imp x₀ (φ.imp (ψ.imp χ)) ((φ.imp ψ).imp (φ.imp χ)) List.mem_cons_self
      (tenseProves_imp x₀ (φ.imp ψ) (φ.imp χ) (by simp)
        (tenseProves_imp x₀ φ χ (by simp) ?_))
    refine tenseProves_and x₀ φ.neg.neg (ψ.imp χ).neg (by simp)
      (TenseProves.genId (x := x₀) φ.neg (by simp) List.mem_cons_self) ?_
    refine tenseProves_and x₀ ψ.neg.neg χ.neg List.mem_cons_self ?_
      (TenseProves.genId (x := x₀) χ (by simp) List.mem_cons_self)
    refine tenseProves_and x₀ φ.neg.neg ψ.neg (by simp)
      (TenseProves.genId (x := x₀) φ.neg (by simp) List.mem_cons_self)
      (TenseProves.genId (x := x₀) ψ.neg (by simp) (by simp))
  | ax_contra φ ψ =>
    refine tenseProves_imp x₀ (φ.neg.imp ψ.neg) (ψ.imp φ) List.mem_cons_self
      (tenseProves_imp x₀ ψ φ (by simp) ?_)
    refine tenseProves_and x₀ φ.neg.neg.neg ψ.neg.neg (by simp) ?_ ?_
    · exact TenseProves.genId (x := x₀) φ (by simp) (by simp)
    · exact TenseProves.genId (x := x₀) ψ.neg (by simp) List.mem_cons_self
  | ax_top => exact ⟨.top List.mem_cons_self⟩
  | ax_bot φ =>
    exact tenseProves_imp x₀ .bot φ List.mem_cons_self ⟨.top List.mem_cons_self⟩
  | ax_and_left φ ψ =>
    refine tenseProves_imp x₀ (φ.and ψ) φ List.mem_cons_self
      (tenseProves_or x₀ φ.neg ψ.neg List.mem_cons_self ?_)
    exact TenseProves.genId (x := x₀) φ (by simp) List.mem_cons_self
  | ax_and_right φ ψ =>
    refine tenseProves_imp x₀ (φ.and ψ) ψ List.mem_cons_self
      (tenseProves_or x₀ φ.neg ψ.neg List.mem_cons_self ?_)
    exact TenseProves.genId (x := x₀) ψ (by simp) (by simp)
  | ax_and_intro φ ψ =>
    refine tenseProves_imp x₀ φ (ψ.imp (φ.and ψ)) List.mem_cons_self
      (tenseProves_imp x₀ ψ (φ.and ψ) (by simp) ?_)
    refine tenseProves_and x₀ φ ψ (by simp) ?_ ?_
    · exact TenseProves.genId (x := x₀) φ List.mem_cons_self (by simp)
    · exact TenseProves.genId (x := x₀) ψ List.mem_cons_self (by simp)
  | ax_or_left φ ψ =>
    refine tenseProves_imp x₀ φ (φ.or ψ) List.mem_cons_self
      (tenseProves_or x₀ φ ψ (by simp) ?_)
    exact TenseProves.genId (x := x₀) φ List.mem_cons_self (by simp)
  | ax_or_right φ ψ =>
    refine tenseProves_imp x₀ ψ (φ.or ψ) List.mem_cons_self
      (tenseProves_or x₀ φ ψ (by simp) ?_)
    exact TenseProves.genId (x := x₀) ψ (by simp) (by simp)
  | ax_or_elim φ ψ χ =>
    refine tenseProves_imp x₀ (φ.imp χ) ((ψ.imp χ).imp ((φ.or ψ).imp χ)) List.mem_cons_self
      (tenseProves_imp x₀ (ψ.imp χ) ((φ.or ψ).imp χ) (by simp)
        (tenseProves_imp x₀ (φ.or ψ) χ (by simp) ?_))
    refine tenseProves_and x₀ φ.neg ψ.neg List.mem_cons_self ?_ ?_
    · refine tenseProves_and x₀ φ.neg.neg χ.neg (by simp) ?_
        (TenseProves.genId (x := x₀) χ (by simp) List.mem_cons_self)
      exact TenseProves.genId (x := x₀) φ.neg (by simp) List.mem_cons_self
    · refine tenseProves_and x₀ ψ.neg.neg χ.neg (by simp) ?_
        (TenseProves.genId (x := x₀) χ (by simp) List.mem_cons_self)
      exact TenseProves.genId (x := x₀) ψ.neg (by simp) List.mem_cons_self
  | ax_k_fbox φ ψ =>
    refine tenseProves_imp x₀ (φ.imp ψ).fbox (φ.fbox.imp ψ.fbox) List.mem_cons_self
      (tenseProves_imp x₀ φ.fbox ψ.fbox (by simp) ?_)
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (seqLabels ([] : List (TenseRelAtom L))
      [⟨x₀, φ.fbox.neg⟩, ⟨x₀, ψ.fbox⟩, ⟨x₀, (φ.imp ψ).fbox.neg⟩, ⟨x₀, φ.fbox.imp ψ.fbox⟩,
        ⟨x₀, (φ.imp ψ).fbox.imp (φ.fbox.imp ψ.fbox)⟩])
    obtain ⟨d⟩ : TenseProves «Π» [⟨x₀, y⟩]
        [⟨y, ψ⟩, ⟨x₀, φ.fbox.neg⟩, ⟨x₀, ψ.fbox⟩, ⟨x₀, (φ.imp ψ).fbox.neg⟩,
          ⟨x₀, φ.fbox.imp ψ.fbox⟩, ⟨x₀, (φ.imp ψ).fbox.imp (φ.fbox.imp ψ.fbox)⟩] := by
      have hxy : RelPathClosure «Π» [⟨x₀, y⟩] x₀ y :=
        relPathClosure_of_mem «Π» List.mem_cons_self
      obtain ⟨d0⟩ : TenseProves «Π» [⟨x₀, y⟩]
          [⟨y, φ.neg⟩, ⟨y, (φ.imp ψ).neg⟩, ⟨y, ψ⟩, ⟨x₀, φ.fbox.neg⟩, ⟨x₀, ψ.fbox⟩,
            ⟨x₀, (φ.imp ψ).fbox.neg⟩, ⟨x₀, φ.fbox.imp ψ.fbox⟩,
            ⟨x₀, (φ.imp ψ).fbox.imp (φ.fbox.imp ψ.fbox)⟩] :=
        tenseProves_and y φ.neg.neg ψ.neg (List.mem_cons_of_mem _ List.mem_cons_self)
          (TenseProves.genId (x := y) φ.neg
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          (TenseProves.genId (x := y) ψ (by simp) List.mem_cons_self)
      exact ⟨.fdia (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) hxy
        (.fdia (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hxy d0)⟩
    exact ⟨.fbox (List.mem_cons_of_mem _ List.mem_cons_self) hy d⟩
  | ax_k_pbox φ ψ =>
    refine tenseProves_imp x₀ (φ.imp ψ).pbox (φ.pbox.imp ψ.pbox) List.mem_cons_self
      (tenseProves_imp x₀ φ.pbox ψ.pbox (by simp) ?_)
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (seqLabels ([] : List (TenseRelAtom L))
      [⟨x₀, φ.pbox.neg⟩, ⟨x₀, ψ.pbox⟩, ⟨x₀, (φ.imp ψ).pbox.neg⟩, ⟨x₀, φ.pbox.imp ψ.pbox⟩,
        ⟨x₀, (φ.imp ψ).pbox.imp (φ.pbox.imp ψ.pbox)⟩])
    obtain ⟨d⟩ : TenseProves «Π» [⟨y, x₀⟩]
        [⟨y, ψ⟩, ⟨x₀, φ.pbox.neg⟩, ⟨x₀, ψ.pbox⟩, ⟨x₀, (φ.imp ψ).pbox.neg⟩,
          ⟨x₀, φ.pbox.imp ψ.pbox⟩, ⟨x₀, (φ.imp ψ).pbox.imp (φ.pbox.imp ψ.pbox)⟩] := by
      have hyx : RelPathClosure «Π» [⟨y, x₀⟩] y x₀ :=
        relPathClosure_of_mem «Π» List.mem_cons_self
      obtain ⟨d0⟩ : TenseProves «Π» [⟨y, x₀⟩]
          [⟨y, φ.neg⟩, ⟨y, (φ.imp ψ).neg⟩, ⟨y, ψ⟩, ⟨x₀, φ.pbox.neg⟩, ⟨x₀, ψ.pbox⟩,
            ⟨x₀, (φ.imp ψ).pbox.neg⟩, ⟨x₀, φ.pbox.imp ψ.pbox⟩,
            ⟨x₀, (φ.imp ψ).pbox.imp (φ.pbox.imp ψ.pbox)⟩] :=
        tenseProves_and y φ.neg.neg ψ.neg (List.mem_cons_of_mem _ List.mem_cons_self)
          (TenseProves.genId (x := y) φ.neg
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          (TenseProves.genId (x := y) ψ (by simp) List.mem_cons_self)
      exact ⟨.pdia (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) hyx
        (.pdia (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hyx d0)⟩
    exact ⟨.pbox (List.mem_cons_of_mem _ List.mem_cons_self) hy d⟩
  | ax_gp φ =>
    refine tenseProves_imp x₀ φ φ.pdia.fbox List.mem_cons_self ?_
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (seqLabels ([] : List (TenseRelAtom L))
      [⟨x₀, φ.neg⟩, ⟨x₀, φ.pdia.fbox⟩, ⟨x₀, φ.imp φ.pdia.fbox⟩])
    obtain ⟨d⟩ := TenseProves.genId (x := x₀) φ (R := [⟨x₀, y⟩])
      (Γ := [⟨x₀, φ⟩, ⟨y, φ.pdia⟩, ⟨x₀, φ.neg⟩, ⟨x₀, φ.pdia.fbox⟩, ⟨x₀, φ.imp φ.pdia.fbox⟩])
      List.mem_cons_self (by simp)
    exact ⟨.fbox (List.mem_cons_of_mem _ List.mem_cons_self) hy (.pdia List.mem_cons_self
      (relPathClosure_of_mem «Π» List.mem_cons_self) d)⟩
  | ax_hf φ =>
    refine tenseProves_imp x₀ φ φ.fdia.pbox List.mem_cons_self ?_
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (seqLabels ([] : List (TenseRelAtom L))
      [⟨x₀, φ.neg⟩, ⟨x₀, φ.fdia.pbox⟩, ⟨x₀, φ.imp φ.fdia.pbox⟩])
    obtain ⟨d⟩ := TenseProves.genId (x := x₀) φ (R := [⟨y, x₀⟩])
      (Γ := [⟨x₀, φ⟩, ⟨y, φ.fdia⟩, ⟨x₀, φ.neg⟩, ⟨x₀, φ.fdia.pbox⟩, ⟨x₀, φ.imp φ.fdia.pbox⟩])
      List.mem_cons_self (by simp)
    exact ⟨.pbox (List.mem_cons_of_mem _ List.mem_cons_self) hy (.fdia List.mem_cons_self
      (relPathClosure_of_mem «Π» List.mem_cons_self) d)⟩
  | @ax_path F hF φ =>
    rcases F with ⟨lhs, rhs⟩
    rw [PathAxiom.toSchema_def, TenseFormula.imp_def, TenseModality.neg_prefixDia]
    let Γ₀ : List (LabelledTenseFormula L V) :=
      [⟨x₀, TenseModality.prefixBox rhs φ.neg⟩, ⟨x₀, TenseModality.toFormula lhs φ⟩,
        ⟨x₀, (TenseModality.prefixBox rhs φ.neg).or (TenseModality.toFormula lhs φ)⟩]
    refine tenseProves_or x₀ (TenseModality.prefixBox rhs φ.neg) (TenseModality.toFormula lhs φ)
      List.mem_cons_self ?_
    obtain ⟨y, R', _, hw, hP⟩ := tenseProves_prefixBox «Π» [] Γ₀ x₀ rhs φ.neg List.mem_cons_self
    refine hP ?_
    cases lhs
    · obtain ⟨d0⟩ := TenseProves.genId (x := y) φ (R := R')
        (Γ := ⟨y, φ⟩ :: ⟨y, φ.neg⟩ :: Γ₀) List.mem_cons_self (by simp)
      exact ⟨.fdia (by simp [Γ₀])
        ((relPathClosure_iff «Π» R' x₀ y).mpr ⟨rhs, hw, .mem hF⟩) d0⟩
    · obtain ⟨d0⟩ := TenseProves.genId (x := y) φ (R := R')
        (Γ := ⟨y, φ⟩ :: ⟨y, φ.neg⟩ :: Γ₀) List.mem_cons_self (by simp)
      exact ⟨.pdia (by simp [Γ₀])
        ((relPathClosure_iff «Π» R' y x₀).mpr
          ⟨(rhs.map TenseModality.flip).reverse, hw.reverse, .mem_inv hF⟩) d0⟩
  | @mp φ ψ _ _ ih₁ ih₂ =>
    obtain ⟨d1⟩ := ih₁ x₀
    obtain ⟨d2⟩ := ih₂ x₀
    exact TenseProvesAt.cut
      (TenseProvesAt.weaken (List.Subset.refl _) (List.cons_subset_cons _ (List.nil_subset _))
        ⟨d2, le_rfl⟩)
      (TenseProvesAt.invOr ⟨d1, le_rfl⟩)
  | @nec_fbox φ _ ih =>
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
      (seqLabels ([] : List (TenseRelAtom L)) [⟨x₀, φ.fbox⟩])
    obtain ⟨d⟩ := (ih y).weaken (List.nil_subset _) (List.cons_subset_cons _ (List.nil_subset _))
    exact ⟨.fbox List.mem_cons_self hy d⟩
  | @nec_pbox φ _ ih =>
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
      (seqLabels ([] : List (TenseRelAtom L)) [⟨x₀, φ.pbox⟩])
    obtain ⟨d⟩ := (ih y).weaken (List.nil_subset _) (List.cons_subset_cons _ (List.nil_subset _))
    exact ⟨.pbox List.mem_cons_self hy d⟩

end PaperLib.TenseLogic

end
