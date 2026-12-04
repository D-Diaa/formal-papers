module

public import PaperLib.Logic.Modal.Tense.CutCompleteness
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Zorn

/-!
# Canonical Frame Completeness and Sequent-Hilbert Equivalence for Tense Logic

Canonical Kripke frame completeness for the bidirectional Hilbert calculus $\mathbf{Kt}_\Pi$ over
arbitrary path axioms $\Pi$, together with equivalence between $\mathbf{Kt}_\Pi$ and the cut-free
labelled nested sequent calculus $\mathbf{LNS}_{\mathrm{Kt}}(\Pi)$:

- **Canonical Kripke completeness**: `KtPiProvable.of_validOn` and `ktPiProvable_iff_validOn`,
  constructed via Lindenbaum maximal consistent extensions on negation-normal-form tense formulas
  and the canonical $\Pi$-frame over `V : Type u`.
- **Sequent-Hilbert equivalence**: `TenseProves.toKtPiProvable` and
  `tenseProves_singleton_iff_ktPiProvable`, transferring Kripke frame validity across universe
  levels via `ULift` to link cut-free singleton sequent provability over any infinite label type
  `L : Type w` with Hilbert provability in $\mathbf{Kt}_\Pi$.
- **Separation and non-vacuity witnesses**: `tenseProves_symmetry_and_not_empty` and
  `exists_confluence_ktPiProvable_iff_tenseProves`.

## Main declarations

- `KtPiProvable.of_validOn`, `ktPiProvable_iff_validOn`: canonical Kripke frame completeness and
  soundness-completeness equivalence for $\mathbf{Kt}_\Pi$.
- `TenseProves.toKtPiProvable`, `tenseProves_singleton_iff_ktPiProvable`: equivalence between
  cut-free singleton sequent provability `TenseProves Π [] [⟨x₀, φ⟩]` and `KtPiProvable Π φ`.
- `tenseProves_symmetry_and_not_empty`, `exists_confluence_ktPiProvable_iff_tenseProves`:
  separation and non-vacuity witnesses on concrete path-axiom extensions.
-/

public section

namespace PaperLib.TenseLogic

universe u w

/-! ### Propositional and modal helpers in `KtPiProvable` -/

section HilbertHelpers

variable {V : Type u} {«Π» : Set PathAxiom}

private theorem ctx_const {G A : TenseFormula V} (h : KtPiProvable «Π» A) :
    KtPiProvable «Π» (G.imp A) :=
  .mp (.ax_k A G) h

private theorem ctx_mp {G A B : TenseFormula V}
    (h₁ : KtPiProvable «Π» (G.imp (A.imp B))) (h₂ : KtPiProvable «Π» (G.imp A)) :
    KtPiProvable «Π» (G.imp B) :=
  .mp (.mp (.ax_s G A B) h₁) h₂

private theorem ctx_and {G A B : TenseFormula V}
    (hA : KtPiProvable «Π» (G.imp A)) (hB : KtPiProvable «Π» (G.imp B)) :
    KtPiProvable «Π» (G.imp (A.and B)) :=
  ctx_mp (ctx_mp (ctx_const (.ax_and_intro A B)) hA) hB

private theorem imp_uncurry {A B C : TenseFormula V}
    (h : KtPiProvable «Π» (A.imp (B.imp C))) :
    KtPiProvable «Π» ((A.and B).imp C) :=
  ctx_mp (ctx_mp (ctx_const h) (.ax_and_left A B)) (.ax_and_right A B)

private theorem imp_curry {A B C : TenseFormula V}
    (h : KtPiProvable «Π» ((A.and B).imp C)) :
    KtPiProvable «Π» (A.imp (B.imp C)) :=
  (KtPiProvable.ax_and_intro A B).imp_trans (.mp (.ax_s B (A.and B) C) (ctx_const h))

private theorem of_neg_imp_bot_imp (φ : TenseFormula V) :
    KtPiProvable «Π» ((φ.neg.imp .bot).imp φ) := by
  have h₁ : KtPiProvable «Π» ((φ.neg.imp .bot).imp (TenseFormula.top.imp φ)) :=
    .ax_contra φ .top
  exact ctx_mp h₁ (ctx_const .ax_top)

private theorem of_neg_imp_bot {φ : TenseFormula V}
    (h : KtPiProvable «Π» (φ.neg.imp .bot)) : KtPiProvable «Π» φ :=
  .mp (of_neg_imp_bot_imp φ) h

private theorem imp_bot_imp_neg (φ : TenseFormula V) :
    KtPiProvable «Π» ((φ.imp .bot).imp φ.neg) := by
  simpa using of_neg_imp_bot_imp («Π» := «Π») φ.neg

private theorem neg_and_self_imp_bot (φ : TenseFormula V) :
    KtPiProvable «Π» ((φ.neg.and φ).imp .bot) := by
  have h : KtPiProvable «Π» (φ.neg.imp (φ.imp .bot)) := by
    rw [TenseFormula.imp_def φ .bot]
    exact .ax_or_left φ.neg .bot
  exact imp_uncurry h

private theorem and_conjList_imp_cons (A : TenseFormula V) (L : List (TenseFormula V)) :
    KtPiProvable «Π» ((A.and (TenseFormula.conjList L)).imp (TenseFormula.conjList (A :: L))) := by
  cases L with
  | nil => exact .ax_and_left A .top
  | cons B rest => exact .imp_refl «Π» _

private theorem conjList_cons_imp_and (A : TenseFormula V) (L : List (TenseFormula V)) :
    KtPiProvable «Π» ((TenseFormula.conjList (A :: L)).imp (A.and (TenseFormula.conjList L))) := by
  cases L with
  | nil => exact ctx_and (.imp_refl «Π» A) (ctx_const .ax_top)
  | cons B rest => exact .imp_refl «Π» _

private theorem conjList_mem_imp {L : List (TenseFormula V)} {φ : TenseFormula V} (hφ : φ ∈ L) :
    KtPiProvable «Π» ((TenseFormula.conjList L).imp φ) := by
  induction L with
  | nil => nomatch hφ
  | cons A rest ih =>
    rcases List.mem_cons.mp hφ with rfl | hrest
    · exact (conjList_cons_imp_and φ rest).imp_trans (.ax_and_left φ _)
    · exact (conjList_cons_imp_and A rest).imp_trans
        ((KtPiProvable.ax_and_right A _).imp_trans (ih hrest))

private theorem imp_conjList {G : TenseFormula V} {L : List (TenseFormula V)}
    (h : ∀ φ ∈ L, KtPiProvable «Π» (G.imp φ)) :
    KtPiProvable «Π» (G.imp (TenseFormula.conjList L)) := by
  induction L with
  | nil => exact ctx_const .ax_top
  | cons A rest ih =>
    have hA : KtPiProvable «Π» (G.imp A) := h A List.mem_cons_self
    have hR : KtPiProvable «Π» (G.imp (TenseFormula.conjList rest)) :=
      ih fun φ hφ ↦ h φ (List.mem_cons_of_mem _ hφ)
    exact (ctx_and hA hR).imp_trans (and_conjList_imp_cons A rest)

private theorem conjList_sub_imp {L₁ L₂ : List (TenseFormula V)} (hsub : L₁ ⊆ L₂) :
    KtPiProvable «Π» ((TenseFormula.conjList L₂).imp (TenseFormula.conjList L₁)) :=
  imp_conjList fun _ hφ ↦ conjList_mem_imp (hsub hφ)

private theorem nec_toBox (m : TenseModality) {φ : TenseFormula V}
    (h : KtPiProvable «Π» φ) : KtPiProvable «Π» (m.toBox φ) := by
  cases m <;> [exact .nec_fbox h; exact .nec_pbox h]

private theorem ax_k_toBox (m : TenseModality) (φ ψ : TenseFormula V) :
    KtPiProvable «Π» ((m.toBox (φ.imp ψ)).imp ((m.toBox φ).imp (m.toBox ψ))) := by
  cases m <;> [exact .ax_k_fbox φ ψ; exact .ax_k_pbox φ ψ]

private theorem toBox_mono_imp (m : TenseModality) {φ ψ : TenseFormula V}
    (h : KtPiProvable «Π» (φ.imp ψ)) :
    KtPiProvable «Π» ((m.toBox φ).imp (m.toBox ψ)) :=
  .mp (ax_k_toBox m φ ψ) (nec_toBox m h)

private theorem toBox_and_imp (m : TenseModality) (A B : TenseFormula V) :
    KtPiProvable «Π» (((m.toBox A).and (m.toBox B)).imp (m.toBox (A.and B))) := by
  have h₁ : KtPiProvable «Π» ((m.toBox A).imp (m.toBox (B.imp (A.and B)))) :=
    toBox_mono_imp m (.ax_and_intro A B)
  exact imp_uncurry (h₁.imp_trans (ax_k_toBox m B (A.and B)))

private theorem toBox_conjList_imp (m : TenseModality) (L : List (TenseFormula V)) :
    KtPiProvable «Π»
      ((TenseFormula.conjList (L.map m.toBox)).imp (m.toBox (TenseFormula.conjList L))) := by
  induction L with
  | nil => exact ctx_const (nec_toBox m .ax_top)
  | cons A rest ih =>
    have h₁ := conjList_cons_imp_and («Π» := «Π») (m.toBox A) (rest.map m.toBox)
    have h₂ := ctx_and (.ax_and_left (m.toBox A) _)
      ((KtPiProvable.ax_and_right (m.toBox A) _).imp_trans ih)
    have h₃ := toBox_and_imp («Π» := «Π») m A (TenseFormula.conjList rest)
    have h₄ := toBox_mono_imp m (and_conjList_imp_cons («Π» := «Π») A rest)
    exact h₁.imp_trans (h₂.imp_trans (h₃.imp_trans h₄))

end HilbertHelpers

/-! ### Maximal consistent sets and Lindenbaum extension -/

section CanonicalModel

variable {V : Type u}

private def IsConsistent («Π» : Set PathAxiom) (S : Set (TenseFormula V)) : Prop :=
  ∀ L : List (TenseFormula V), (∀ φ ∈ L, φ ∈ S) →
    ¬ KtPiProvable «Π» ((TenseFormula.conjList L).imp .bot)

private def IsMaxConsistent («Π» : Set PathAxiom) (M : Set (TenseFormula V)) : Prop :=
  IsConsistent «Π» M ∧ ∀ S : Set (TenseFormula V), IsConsistent «Π» S → M ⊆ S → S ⊆ M

private theorem split_mem_insert {S : Set (TenseFormula V)} {A : TenseFormula V}
    {L : List (TenseFormula V)} (hL : ∀ φ ∈ L, φ = A ∨ φ ∈ S) :
    ∃ L₁ : List (TenseFormula V), (∀ χ ∈ L₁, χ ∈ S) ∧ L ⊆ A :: L₁ := by
  induction L with
  | nil => exact ⟨[], (fun _ h ↦ nomatch h), List.nil_subset _⟩
  | cons B rest ih =>
    obtain ⟨L₁, hL₁, hsub⟩ := ih fun φ hφ ↦ hL φ (List.mem_cons_of_mem _ hφ)
    rcases hL B List.mem_cons_self with rfl | hBS
    · exact ⟨L₁, hL₁, List.cons_subset.mpr ⟨List.mem_cons_self, hsub⟩⟩
    · refine ⟨B :: L₁, ?_, ?_⟩
      · intro χ hχ
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hBS
        · exact hL₁ χ hχ
      · refine List.cons_subset.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        intro φ hφ
        rcases List.mem_cons.mp (hsub hφ) with rfl | hφ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ')

private theorem chain_sUnion_mem_list {c : Set (Set (TenseFormula V))}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ L : List (TenseFormula V), (∀ φ ∈ L, φ ∈ ⋃₀ c) → ∃ T ∈ c, ∀ φ ∈ L, φ ∈ T
  | [], _ => let ⟨T, hT⟩ := hne; ⟨T, hT, fun _ h ↦ nomatch h⟩
  | A :: rest, hL => by
    obtain ⟨T₁, hT₁, hA⟩ := hL A List.mem_cons_self
    obtain ⟨T₂, hT₂, hrest⟩ :=
      chain_sUnion_mem_list hc hne rest fun φ hφ ↦ hL φ (List.mem_cons_of_mem _ hφ)
    rcases hc.total hT₁ hT₂ with h₁₂ | h₂₁
    · exact ⟨T₂, hT₂, fun φ hφ ↦
        (List.mem_cons.mp hφ).elim (fun h ↦ h ▸ h₁₂ hA) (hrest φ)⟩
    · exact ⟨T₁, hT₁, fun φ hφ ↦
        (List.mem_cons.mp hφ).elim (fun h ↦ h ▸ hA) fun hm ↦ h₂₁ (hrest φ hm)⟩

private theorem exists_maxConsistent_superset {«Π» : Set PathAxiom} {S₀ : Set (TenseFormula V)}
    (hS₀ : IsConsistent «Π» S₀) :
    ∃ M : Set (TenseFormula V), S₀ ⊆ M ∧ IsMaxConsistent «Π» M := by
  obtain ⟨M, hsub, hmax⟩ := zorn_subset_nonempty {S | IsConsistent «Π» S}
    (fun c hcS hc hne ↦ ⟨⋃₀ c, fun L hL hbot ↦ by
      obtain ⟨T, hTc, hLT⟩ := chain_sUnion_mem_list hc hne L hL
      exact hcS hTc L hLT hbot, fun _ hSc ↦ Set.subset_sUnion_of_mem hSc⟩) S₀ hS₀
  exact ⟨M, hsub, hmax.prop, fun S hS hMS ↦ hmax.le_of_ge hS hMS⟩

private theorem IsMaxConsistent.mem_of_conjList_imp {«Π» : Set PathAxiom}
    {M : Set (TenseFormula V)} (hM : IsMaxConsistent «Π» M)
    {L₁ : List (TenseFormula V)} (hL₁ : ∀ χ ∈ L₁, χ ∈ M) {ψ : TenseFormula V}
    (hp : KtPiProvable «Π» ((TenseFormula.conjList L₁).imp ψ)) : ψ ∈ M := by
  have hcons : IsConsistent «Π» (insert ψ M) := by
    intro L hL hbot
    obtain ⟨L₂, hL₂, hsub⟩ := split_mem_insert hL
    have h₁ : KtPiProvable «Π» ((ψ.and (TenseFormula.conjList L₂)).imp .bot) :=
      (and_conjList_imp_cons ψ L₂).imp_trans ((conjList_sub_imp hsub).imp_trans hbot)
    have h₂ : KtPiProvable «Π» ((TenseFormula.conjList L₂).imp (ψ.imp .bot)) :=
      imp_curry ((ctx_and (.ax_and_right _ _) (.ax_and_left _ _)).imp_trans h₁)
    have hmem : ∀ χ ∈ L₁ ++ L₂, χ ∈ M := fun χ hχ ↦
      (List.mem_append.mp hχ).elim (hL₁ χ) (hL₂ χ)
    have hp₁ : KtPiProvable «Π» ((TenseFormula.conjList (L₁ ++ L₂)).imp ψ) :=
      (conjList_sub_imp (List.subset_append_left L₁ L₂)).imp_trans hp
    have hp₂ : KtPiProvable «Π» ((TenseFormula.conjList (L₁ ++ L₂)).imp (ψ.imp .bot)) :=
      (conjList_sub_imp (List.subset_append_right L₁ L₂)).imp_trans h₂
    exact hM.1 (L₁ ++ L₂) hmem (ctx_mp hp₂ hp₁)
  exact hM.2 (insert ψ M) hcons (Set.subset_insert ψ M) (Set.mem_insert ψ M)

private theorem IsMaxConsistent.mem_of_provable {«Π» : Set PathAxiom}
    {M : Set (TenseFormula V)} (hM : IsMaxConsistent «Π» M) {ψ : TenseFormula V}
    (hp : KtPiProvable «Π» ψ) : ψ ∈ M :=
  hM.mem_of_conjList_imp (L₁ := []) (fun _ h ↦ nomatch h) (ctx_const hp)

private theorem IsMaxConsistent.mem_of_imp_mem {«Π» : Set PathAxiom}
    {M : Set (TenseFormula V)} (hM : IsMaxConsistent «Π» M) {φ ψ : TenseFormula V}
    (himp : φ.imp ψ ∈ M) (hφ : φ ∈ M) : ψ ∈ M := by
  refine hM.mem_of_conjList_imp (L₁ := [φ.imp ψ, φ]) ?_ ?_
  · intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact himp
    · rcases List.mem_singleton.mp hχ with rfl
      exact hφ
  · exact ctx_mp (.ax_and_left (φ.imp ψ) φ) (.ax_and_right (φ.imp ψ) φ)

private theorem IsMaxConsistent.mem_of_provable_imp {«Π» : Set PathAxiom}
    {M : Set (TenseFormula V)} (hM : IsMaxConsistent «Π» M) {φ ψ : TenseFormula V}
    (hp : KtPiProvable «Π» (φ.imp ψ)) (hφ : φ ∈ M) : ψ ∈ M :=
  hM.mem_of_imp_mem (hM.mem_of_provable hp) hφ

private theorem IsMaxConsistent.not_neg_mem_of_mem {«Π» : Set PathAxiom}
    {M : Set (TenseFormula V)} (hM : IsMaxConsistent «Π» M) {φ : TenseFormula V}
    (hφ : φ ∈ M) (hneg : φ.neg ∈ M) : False := by
  refine hM.1 [φ.neg, φ] ?_ (neg_and_self_imp_bot φ)
  intro χ hχ
  rcases List.mem_cons.mp hχ with rfl | hχ
  · exact hneg
  · rcases List.mem_singleton.mp hχ with rfl
    exact hφ

private theorem IsMaxConsistent.neg_mem_iff_not_mem {«Π» : Set PathAxiom}
    {M : Set (TenseFormula V)} (hM : IsMaxConsistent «Π» M) (φ : TenseFormula V) :
    φ.neg ∈ M ↔ φ ∉ M := by
  refine ⟨fun hneg hφ ↦ hM.not_neg_mem_of_mem hφ hneg, fun hnφ ↦ ?_⟩
  have hncons : ¬ IsConsistent «Π» (insert φ M) := fun hcons ↦
    hnφ (hM.2 (insert φ M) hcons (Set.subset_insert φ M) (Set.mem_insert φ M))
  rw [IsConsistent] at hncons
  push Not at hncons
  obtain ⟨L, hL, hbot⟩ := hncons
  obtain ⟨L₁, hL₁, hsub⟩ := split_mem_insert hL
  have h₁ : KtPiProvable «Π» ((φ.and (TenseFormula.conjList L₁)).imp .bot) :=
    (and_conjList_imp_cons φ L₁).imp_trans ((conjList_sub_imp hsub).imp_trans hbot)
  have h₂ : KtPiProvable «Π» ((TenseFormula.conjList L₁).imp (φ.imp .bot)) :=
    imp_curry ((ctx_and (.ax_and_right _ _) (.ax_and_left _ _)).imp_trans h₁)
  exact hM.mem_of_conjList_imp hL₁ (h₂.imp_trans (imp_bot_imp_neg φ))

private theorem IsMaxConsistent.and_mem_iff {«Π» : Set PathAxiom}
    {M : Set (TenseFormula V)} (hM : IsMaxConsistent «Π» M) (φ ψ : TenseFormula V) :
    φ.and ψ ∈ M ↔ φ ∈ M ∧ ψ ∈ M := by
  refine ⟨fun h ↦ ⟨hM.mem_of_provable_imp (.ax_and_left φ ψ) h,
    hM.mem_of_provable_imp (.ax_and_right φ ψ) h⟩, fun ⟨hφ, hψ⟩ ↦ ?_⟩
  exact hM.mem_of_imp_mem (hM.mem_of_provable_imp (.ax_and_intro φ ψ) hφ) hψ

private theorem IsMaxConsistent.or_mem_iff {«Π» : Set PathAxiom}
    {M : Set (TenseFormula V)} (hM : IsMaxConsistent «Π» M) (φ ψ : TenseFormula V) :
    φ.or ψ ∈ M ↔ φ ∈ M ∨ ψ ∈ M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim
    (hM.mem_of_provable_imp (.ax_or_left φ ψ))
    (hM.mem_of_provable_imp (.ax_or_right φ ψ))⟩
  by_contra hnor
  push Not at hnor
  have hand : φ.neg.and ψ.neg ∈ M := (hM.and_mem_iff _ _).mpr
    ⟨(hM.neg_mem_iff_not_mem φ).mpr hnor.1, (hM.neg_mem_iff_not_mem ψ).mpr hnor.2⟩
  exact hM.not_neg_mem_of_mem h hand

/-! ### Canonical Kripke frame and Truth Lemma -/

private abbrev CanonWorld («Π» : Set PathAxiom) (V : Type u) : Type u :=
  {M : Set (TenseFormula V) // IsMaxConsistent «Π» M}

private def canonRel {«Π» : Set PathAxiom} (u v : CanonWorld «Π» V) : Prop :=
  ∀ ψ : TenseFormula V, ψ.fbox ∈ u.1 → ψ ∈ v.1

private theorem canonRel_iff_fdia {«Π» : Set PathAxiom} (u v : CanonWorld «Π» V) :
    canonRel u v ↔ ∀ ψ : TenseFormula V, ψ ∈ v.1 → ψ.fdia ∈ u.1 := by
  constructor
  · intro huv ψ hψ
    by_contra hfdia
    have hbox : ψ.neg.fbox ∈ u.1 := (u.2.neg_mem_iff_not_mem ψ.fdia).mpr hfdia
    exact v.2.not_neg_mem_of_mem hψ (huv ψ.neg hbox)
  · intro h ψ hbox
    by_contra hψ
    have hneg : ψ.neg ∈ v.1 := (v.2.neg_mem_iff_not_mem ψ).mpr hψ
    exact u.2.not_neg_mem_of_mem hbox (h ψ.neg hneg)

private theorem canonRel_iff_pbox {«Π» : Set PathAxiom} (u v : CanonWorld «Π» V) :
    canonRel u v ↔ ∀ ψ : TenseFormula V, ψ.pbox ∈ v.1 → ψ ∈ u.1 := by
  constructor
  · intro huv ψ hpbox
    by_contra hψ
    have hneg : ψ.neg ∈ u.1 := (u.2.neg_mem_iff_not_mem ψ).mpr hψ
    have hfbox : ψ.neg.pdia.fbox ∈ u.1 := u.2.mem_of_provable_imp (.ax_gp ψ.neg) hneg
    exact v.2.not_neg_mem_of_mem hpbox (huv ψ.neg.pdia hfbox)
  · intro h ψ hfbox
    by_contra hψ
    have hneg : ψ.neg ∈ v.1 := (v.2.neg_mem_iff_not_mem ψ).mpr hψ
    have hpbox : ψ.neg.fdia.pbox ∈ v.1 := v.2.mem_of_provable_imp (.ax_hf ψ.neg) hneg
    exact u.2.not_neg_mem_of_mem hfbox (h ψ.neg.fdia hpbox)

private theorem canonRel_iff_pdia {«Π» : Set PathAxiom} (u v : CanonWorld «Π» V) :
    canonRel u v ↔ ∀ ψ : TenseFormula V, ψ ∈ u.1 → ψ.pdia ∈ v.1 := by
  rw [canonRel_iff_pbox]
  constructor
  · intro h ψ hψ
    by_contra hpdia
    have hpbox : ψ.neg.pbox ∈ v.1 := (v.2.neg_mem_iff_not_mem ψ.pdia).mpr hpdia
    exact u.2.not_neg_mem_of_mem hψ (h ψ.neg hpbox)
  · intro h ψ hpbox
    by_contra hψ
    have hneg : ψ.neg ∈ u.1 := (u.2.neg_mem_iff_not_mem ψ).mpr hψ
    exact v.2.not_neg_mem_of_mem hpbox (h ψ.neg hneg)

private theorem rel_canonRel_iff_toBox {«Π» : Set PathAxiom} (m : TenseModality)
    (u v : CanonWorld «Π» V) :
    TenseModality.Rel canonRel m u v ↔ ∀ ψ : TenseFormula V, m.toBox ψ ∈ u.1 → ψ ∈ v.1 := by
  cases m
  · exact Iff.rfl
  · exact canonRel_iff_pbox v u

private theorem rel_canonRel_iff_toFormula {«Π» : Set PathAxiom} (m : TenseModality)
    (u v : CanonWorld «Π» V) :
    TenseModality.Rel canonRel m u v ↔ ∀ ψ : TenseFormula V, ψ ∈ v.1 → m.toFormula ψ ∈ u.1 := by
  cases m
  · exact canonRel_iff_fdia u v
  · exact canonRel_iff_pdia v u

private theorem mem_prefixDia_of_pathRel {«Π» : Set PathAxiom} (s : List TenseModality)
    {u v : CanonWorld «Π» V} (hp : TenseModality.PathRel canonRel s u v)
    {ψ : TenseFormula V} (hψ : ψ ∈ v.1) :
    TenseModality.prefixDia s ψ ∈ u.1 := by
  induction s generalizing u with
  | nil => rcases hp with rfl; exact hψ
  | cons m rest ih =>
    obtain ⟨w, hmw, hrest⟩ := hp
    exact (rel_canonRel_iff_toFormula m u w).mp hmw _ (ih hrest)

private theorem canon_validOn {«Π» : Set PathAxiom} {F : PathAxiom} (hF : F ∈ «Π») :
    F.ValidOn (canonRel («Π» := «Π») (V := V)) := by
  rw [PathAxiom.validOn_iff_pathRel]
  intro u v hpath
  rw [rel_canonRel_iff_toFormula]
  intro ψ hψ
  exact u.2.mem_of_provable_imp (.ax_path hF ψ) (mem_prefixDia_of_pathRel F.rhs hpath hψ)

private theorem exists_canonRel_of_not_toBox_mem {«Π» : Set PathAxiom} (m : TenseModality)
    (u : CanonWorld «Π» V) {ψ : TenseFormula V} (hnot : m.toBox ψ ∉ u.1) :
    ∃ v : CanonWorld «Π» V, TenseModality.Rel canonRel m u v ∧ ψ ∉ v.1 := by
  let S : Set (TenseFormula V) := insert ψ.neg {χ | m.toBox χ ∈ u.1}
  have hcons : IsConsistent «Π» S := by
    intro L hL hbot
    obtain ⟨L₁, hL₁, hsub⟩ := split_mem_insert hL
    have h₁ : KtPiProvable «Π» ((ψ.neg.and (TenseFormula.conjList L₁)).imp .bot) :=
      (and_conjList_imp_cons ψ.neg L₁).imp_trans ((conjList_sub_imp hsub).imp_trans hbot)
    have h₂ : KtPiProvable «Π» ((TenseFormula.conjList L₁).imp (ψ.neg.imp .bot)) :=
      imp_curry ((ctx_and (.ax_and_right _ _) (.ax_and_left _ _)).imp_trans h₁)
    have h₃ : KtPiProvable «Π» ((TenseFormula.conjList L₁).imp ψ) :=
      h₂.imp_trans (of_neg_imp_bot_imp ψ)
    have h₄ : KtPiProvable «Π»
        ((TenseFormula.conjList (L₁.map m.toBox)).imp (m.toBox ψ)) :=
      (toBox_conjList_imp m L₁).imp_trans (toBox_mono_imp m h₃)
    have hmem : ∀ φ ∈ L₁.map m.toBox, φ ∈ u.1 := by
      intro φ hφ
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hφ
      exact hL₁ χ hχ
    exact hnot (u.2.mem_of_conjList_imp hmem h₄)
  obtain ⟨M, hSM, hM⟩ := exists_maxConsistent_superset hcons
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · rw [rel_canonRel_iff_toBox]
    exact fun χ hχ ↦ hSM (Set.mem_insert_of_mem ψ.neg hχ)
  · exact (hM.neg_mem_iff_not_mem ψ).mp (hSM (Set.mem_insert ψ.neg _))

private def canonVal {«Π» : Set PathAxiom} (p : V) (u : CanonWorld «Π» V) : Prop :=
  .atom p ∈ u.1

private theorem canon_truth_iff {«Π» : Set PathAxiom} (ψ : TenseFormula V)
    (u : CanonWorld «Π» V) :
    ψ.Satisfies canonRel canonVal u ↔ ψ ∈ u.1 := by
  induction ψ generalizing u with
  | atom p => exact Iff.rfl
  | negAtom p => exact (u.2.neg_mem_iff_not_mem (.atom p)).symm
  | top => exact ⟨fun _ ↦ u.2.mem_of_provable .ax_top, fun _ ↦ trivial⟩
  | bot =>
    refine ⟨False.elim, fun hbot ↦ ?_⟩
    exact u.2.not_neg_mem_of_mem hbot (u.2.mem_of_provable .ax_top)
  | and A B ihA ihB => simp only [TenseFormula.satisfies_and, ihA, ihB, u.2.and_mem_iff]
  | or A B ihA ihB => simp only [TenseFormula.satisfies_or, ihA, ihB, u.2.or_mem_iff]
  | fbox A ihA =>
    simp only [TenseFormula.satisfies_fbox]
    refine ⟨fun h ↦ ?_, fun hbox v huv ↦ (ihA v).mpr (huv A hbox)⟩
    by_contra hnbox
    obtain ⟨v, huv, hnA⟩ := exists_canonRel_of_not_toBox_mem .fdia u hnbox
    exact hnA ((ihA v).mp (h v huv))
  | fdia A ihA =>
    simp only [TenseFormula.satisfies_fdia]
    refine ⟨fun ⟨v, huv, hAv⟩ ↦ (canonRel_iff_fdia u v).mp huv A ((ihA v).mp hAv), fun hdia ↦ ?_⟩
    have hnbox : A.neg.fbox ∉ u.1 :=
      fun hbox ↦ u.2.not_neg_mem_of_mem hbox (by simpa using hdia)
    obtain ⟨v, huv, hnAneg⟩ := exists_canonRel_of_not_toBox_mem .fdia u hnbox
    have hAv : A ∈ v.1 := by
      by_contra hnA
      exact hnAneg ((v.2.neg_mem_iff_not_mem A).mpr hnA)
    exact ⟨v, huv, (ihA v).mpr hAv⟩
  | pbox A ihA =>
    simp only [TenseFormula.satisfies_pbox]
    refine ⟨fun h ↦ ?_, fun hpbox v hvu ↦ (ihA v).mpr ((canonRel_iff_pbox v u).mp hvu A hpbox)⟩
    by_contra hnpbox
    obtain ⟨v, hvu, hnA⟩ := exists_canonRel_of_not_toBox_mem .pdia u hnpbox
    exact hnA ((ihA v).mp (h v hvu))
  | pdia A ihA =>
    simp only [TenseFormula.satisfies_pdia]
    refine ⟨fun ⟨v, hvu, hAv⟩ ↦ (canonRel_iff_pdia v u).mp hvu A ((ihA v).mp hAv), fun hpdia ↦ ?_⟩
    have hnpbox : A.neg.pbox ∉ u.1 :=
      fun hpbox ↦ u.2.not_neg_mem_of_mem hpbox (by simpa using hpdia)
    obtain ⟨v, hvu, hnAneg⟩ := exists_canonRel_of_not_toBox_mem .pdia u hnpbox
    have hAv : A ∈ v.1 := by
      by_contra hnA
      exact hnAneg ((v.2.neg_mem_iff_not_mem A).mpr hnA)
    exact ⟨v, hvu, (ihA v).mpr hAv⟩

/-- Canonical Kripke frame completeness of $\mathbf{Kt}_\Pi$: if `φ : TenseFormula V` is valid on
every Kripke frame `(W, r)` over `W : Type u` validating all path axioms in `Π`, then `φ` is
provable in the Hilbert system `KtPiProvable Π`. -/
theorem KtPiProvable.of_validOn {«Π» : Set PathAxiom} {φ : TenseFormula V}
    (h : ∀ (W : Type u) (r : W → W → Prop), (∀ F ∈ «Π», F.ValidOn r) → φ.ValidOn r) :
    KtPiProvable «Π» φ := by
  by_contra hnprov
  have hcons : IsConsistent «Π» {φ.neg} := by
    intro L hL hbot
    have hsub : L ⊆ [φ.neg] := fun χ hχ ↦ List.mem_singleton.mpr (hL χ hχ)
    have hneg_bot : KtPiProvable «Π» (φ.neg.imp .bot) :=
      (conjList_sub_imp hsub).imp_trans hbot
    exact hnprov (of_neg_imp_bot hneg_bot)
  obtain ⟨M, hSM, hM⟩ := exists_maxConsistent_superset hcons
  let u₀ : CanonWorld «Π» V := ⟨M, hM⟩
  have hsat : φ.Satisfies canonRel canonVal u₀ :=
    h (CanonWorld «Π» V) canonRel (fun _ hF ↦ canon_validOn hF) canonVal u₀
  have hφM : φ ∈ u₀.1 := (canon_truth_iff φ u₀).mp hsat
  exact hM.not_neg_mem_of_mem hφM (hSM rfl)

/-- Soundness and completeness equivalence for $\mathbf{Kt}_\Pi$: a tense formula `φ` over
`V : Type u` is provable in `KtPiProvable Π` if and only if it is valid on all `Type u` Kripke
frames validating `Π`. -/
theorem ktPiProvable_iff_validOn («Π» : Set PathAxiom) (φ : TenseFormula V) :
    KtPiProvable «Π» φ ↔
      ∀ (W : Type u) (r : W → W → Prop), (∀ F ∈ «Π», F.ValidOn r) → φ.ValidOn r :=
  ⟨fun hp _ _ hPi ↦ hp.validOn_of_provable hPi, KtPiProvable.of_validOn⟩

end CanonicalModel

/-! ### Universe-lifted Kripke transfer and sequent-Hilbert equivalence -/

section SequentHilbertEquiv

private theorem ulift_rel {W : Type u} (r : W → W → Prop) (m : TenseModality)
    (a b : ULift.{w} W) :
    TenseModality.Rel (fun x y : ULift.{w} W ↦ r x.down y.down) m a b ↔
      TenseModality.Rel r m a.down b.down := by
  cases m <;> rfl

private theorem ulift_pathRel {W : Type u} (r : W → W → Prop) (s : List TenseModality)
    (a b : ULift.{w} W) :
    TenseModality.PathRel (fun x y : ULift.{w} W ↦ r x.down y.down) s a b ↔
      TenseModality.PathRel r s a.down b.down := by
  induction s generalizing a with
  | nil => exact ULift.ext_iff
  | cons m rest ih =>
    simp only [TenseModality.pathRel_cons, ulift_rel]
    exact ⟨fun ⟨c, hmc, hrest⟩ ↦ ⟨c.down, hmc, (ih c).mp hrest⟩,
      fun ⟨c, hmc, hrest⟩ ↦ ⟨⟨c⟩, hmc, (ih ⟨c⟩).mpr hrest⟩⟩

private theorem ulift_pathAxiom_validOn {W : Type u} {r : W → W → Prop} {F : PathAxiom}
    (hF : F.ValidOn r) :
    F.ValidOn (fun x y : ULift.{w} W ↦ r x.down y.down) := by
  rw [PathAxiom.validOn_iff_pathRel] at hF ⊢
  intro a b hpath
  rw [ulift_rel]
  exact hF a.down b.down ((ulift_pathRel r F.rhs a b).mp hpath)

private theorem ulift_satisfies {V : Type u} {W : Type u} (r : W → W → Prop)
    (val : V → W → Prop) (ψ : TenseFormula V) (a : ULift.{w} W) :
    ψ.Satisfies (fun x y : ULift.{w} W ↦ r x.down y.down) (fun p x ↦ val p x.down) a ↔
      ψ.Satisfies r val a.down := by
  induction ψ generalizing a with
  | atom | negAtom | top | bot => exact Iff.rfl
  | and _ _ ih₁ ih₂ => simp only [TenseFormula.satisfies_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [TenseFormula.satisfies_or, ih₁, ih₂]
  | fbox _ ih =>
    simp only [TenseFormula.satisfies_fbox]
    exact ⟨fun h b hb ↦ (ih ⟨b⟩).mp (h ⟨b⟩ hb), fun h b hb ↦ (ih b).mpr (h b.down hb)⟩
  | fdia _ ih =>
    simp only [TenseFormula.satisfies_fdia]
    exact ⟨fun ⟨b, hb, hs⟩ ↦ ⟨b.down, hb, (ih b).mp hs⟩,
      fun ⟨b, hb, hs⟩ ↦ ⟨⟨b⟩, hb, (ih ⟨b⟩).mpr hs⟩⟩
  | pbox _ ih =>
    simp only [TenseFormula.satisfies_pbox]
    exact ⟨fun h b hb ↦ (ih ⟨b⟩).mp (h ⟨b⟩ hb), fun h b hb ↦ (ih b).mpr (h b.down hb)⟩
  | pdia _ ih =>
    simp only [TenseFormula.satisfies_pdia]
    exact ⟨fun ⟨b, hb, hs⟩ ↦ ⟨b.down, hb, (ih b).mp hs⟩,
      fun ⟨b, hb, hs⟩ ↦ ⟨⟨b⟩, hb, (ih ⟨b⟩).mpr hs⟩⟩

/-- Completeness of $\mathbf{Kt}_\Pi$ with respect to cut-free labelled nested sequents: any
formula `φ` whose singleton sequent `[] ⊢ [⟨x₀, φ⟩]` is cut-free provable over a decidable label
type `L : Type w` is provable in `KtPiProvable Π`. -/
theorem TenseProves.toKtPiProvable {L : Type w} {V : Type u} [DecidableEq L]
    {«Π» : Set PathAxiom} {x₀ : L} {φ : TenseFormula V}
    (h : TenseProves «Π» ([] : List (TenseRelAtom L)) [⟨x₀, φ⟩]) :
    KtPiProvable «Π» φ := by
  have hval := (tenseSequentValid_singleton_iff «Π» x₀ φ).mp h.sound
  refine KtPiProvable.of_validOn fun W r hPi val w ↦ ?_
  have hsat := hval (ULift.{w} W) (fun a b ↦ r a.down b.down)
    (fun F hF ↦ ulift_pathAxiom_validOn (hPi F hF)) (fun p a ↦ val p a.down) ⟨w⟩
  exact (ulift_satisfies r val φ ⟨w⟩).mp hsat

/-- Equivalence between cut-free labelled singleton sequent provability and Hilbert provability in
$\mathbf{Kt}_\Pi$ over any infinite decidable label type `L : Type w` and variable type
`V : Type u`. -/
theorem tenseProves_singleton_iff_ktPiProvable {L : Type w} {V : Type u}
    [DecidableEq L] [Infinite L] («Π» : Set PathAxiom) (x₀ : L) (φ : TenseFormula V) :
    TenseProves «Π» ([] : List (TenseRelAtom L)) [⟨x₀, φ⟩] ↔ KtPiProvable «Π» φ :=
  ⟨TenseProves.toKtPiProvable, KtPiProvable.toTenseProves x₀⟩

end SequentHilbertEquiv

/-! ### Separation and non-vacuity witnesses -/

/-- Separation witness for symmetry: the Brouwer formula $p \to \Box_F \Diamond_F p$ is unprovable
in the base calculus `TenseProves ∅` over `ℕ`, whereas adjoining the symmetry path axiom
$\Diamond_P p \to \Diamond_F p$ (`⟨.fwd, [.bwd]⟩`) makes it cut-free provable. -/
theorem tenseProves_symmetry_and_not_empty :
    ¬ TenseProves ∅ ([] : List (TenseRelAtom ℕ))
        [⟨0, (TenseFormula.atom ()).imp (TenseFormula.atom ()).fdia.fbox⟩] ∧
      TenseProves {⟨.fwd, [.bwd]⟩} ([] : List (TenseRelAtom ℕ))
        [⟨0, (TenseFormula.atom ()).imp (TenseFormula.atom ()).fdia.fbox⟩] := by
  constructor
  · intro hprov
    have hkt : KtPiProvable ∅ ((TenseFormula.atom ()).imp (TenseFormula.atom ()).fdia.fbox) :=
      hprov.toKtPiProvable
    let r : Bool → Bool → Prop := fun x y ↦ x = false ∧ y = true
    have hsat := hkt.validOn_of_provable (R := r) (fun _ h ↦ nomatch h) (fun _ w ↦ w = false) false
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_atom,
      TenseFormula.satisfies_fbox, TenseFormula.satisfies_fdia] at hsat
    obtain ⟨z, ⟨hz, _⟩, _⟩ := hsat trivial true ⟨rfl, rfl⟩
    exact Bool.false_ne_true hz.symm
  · rw [tenseProves_singleton_iff_ktPiProvable, ktPiProvable_iff_validOn]
    intro W r hPi val w
    have hsymm : ∀ x y : W, r y x → r x y := by
      have hF := hPi ⟨.fwd, [.bwd]⟩ (Set.mem_singleton _)
      rw [PathAxiom.validOn_iff_pathRel] at hF
      intro x y hyx
      exact hF x y ⟨y, hyx, rfl⟩
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_atom,
      TenseFormula.satisfies_fbox, TenseFormula.satisfies_fdia]
    exact fun hw u hwu ↦ ⟨w, hsymm u w hwu, hw⟩

/-- Non-vacuity and separation witness for `tenseProves_singleton_iff_ktPiProvable` over `ℕ`
variables and labels: under the confluence path axiom $\Diamond_P \Diamond_F p \to \Diamond_F p$
(`⟨.fwd, [.bwd, .fwd]⟩`), the dual formula $\Box_F p_0 \to \Box_P \Box_F p_0$ is simultaneously
Hilbert-provable and cut-free sequent-provable, while failing over `Π = ∅`. -/
theorem exists_confluence_ktPiProvable_iff_tenseProves :
    ∃ («Π» : Set PathAxiom) (φ : TenseFormula ℕ),
      KtPiProvable «Π» φ ∧
        TenseProves «Π» ([] : List (TenseRelAtom ℕ)) [⟨0, φ⟩] ∧
        ¬ KtPiProvable ∅ φ := by
  let ax : PathAxiom := ⟨.fwd, [.bwd, .fwd]⟩
  let φ : TenseFormula ℕ := (TenseFormula.atom 0).fbox.imp (TenseFormula.atom 0).fbox.pbox
  have hkt : KtPiProvable {ax} φ := by
    refine KtPiProvable.of_validOn fun W r hPi val x ↦ ?_
    have hconf : ∀ a b c : W, r c a → r c b → r a b := by
      have hF := hPi ax (Set.mem_singleton _)
      rw [PathAxiom.validOn_iff_pathRel] at hF
      exact fun a b c hca hcb ↦ hF a b ⟨c, hca, b, hcb, rfl⟩
    simp only [φ, TenseFormula.satisfies_imp, TenseFormula.satisfies_fbox,
      TenseFormula.satisfies_pbox, TenseFormula.satisfies_atom]
    exact fun hx z hzx y hzy ↦ hx y (hconf x y z hzx hzy)
  refine ⟨{ax}, φ, hkt, (tenseProves_singleton_iff_ktPiProvable {ax} 0 φ).mpr hkt, fun hempty ↦ ?_⟩
  let r : Fin 3 → Fin 3 → Prop := fun a b ↦ a = 0 ∧ (b = 1 ∨ b = 2)
  have hsat := hempty.validOn_of_provable (R := r) (fun _ h ↦ nomatch h) (fun _ _ ↦ False) 1
  simp only [φ, TenseFormula.satisfies_imp, TenseFormula.satisfies_fbox,
    TenseFormula.satisfies_pbox, TenseFormula.satisfies_atom] at hsat
  exact hsat (fun _ ⟨h10, _⟩ ↦ nomatch h10) 0 ⟨rfl, Or.inl rfl⟩ 2 ⟨rfl, Or.inr rfl⟩

end PaperLib.TenseLogic

end
