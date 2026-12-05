module

public import PaperLib.Logic.ProofTheory.BaseExtension.BethFrame
public import PaperLib.Logic.Intuitionistic.Disjunction
public import PaperLib.Logic.Intuitionistic.G4ip
public import PaperLib.Logic.Intuitionistic.Glivenko
public import PaperLib.Order.Extension.ForestPoset

import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.WithBot
import Mathlib.Order.Zorn
import Mathlib.Tactic.TFAE

/-!
# Kripke–Beth Completeness, Gödel–Dugundji, Disjunction Property, and Negative Translation

A standard-Lean-axioms development of core intuitionistic propositional metatheory
(`IntFormula`, `IntProvable`, `ClassicIntProvable`) in `Logic.KripkeTemporalTeam`:

1. **Intuitionistic Kripke and Beth semantics** (`IntuitionisticKripkeFrame`, `BethKripkeFrame`,
   `StutterTree`): persistent Kripke models with Heyting upset duality, monotone bar-closed Beth
   models with the covering lemma (`BethKripkeFrame.Forces.bethClosed`), Beth soundness
   (`intProvable_bethValidOn`), upward-linear Kripke–Beth coincidence, the stuttering-tree Beth
   embedding (`bethForces_iff_kripkeForces_on_trees`) yielding forest-poset Beth completeness
   (`ipc_bethTree_sound_and_complete`), and a branching `Order.ForkPoset` (`3`-element tree)
   witness separating Beth and Kripke forcing on `p ∨ ¬p`.
2. **Completeness, finite model property, and computable `G4ip` decidability**: strong
   prime-filter completeness (`ipc_primeFilter_canonical_completeness`), finite Kripke/Heyting
   completeness (`ipc_kripke_sound_and_finiteModelComplete`, `ipc_kripke_heyting_fmp_tfae`), and
   genuinely computable Dyckhoff `G4ip` decidability (`g4ipDecide`, `ipcDecide`,
   `ipcDecidableProvability`).
3. **Gödel–Dugundji theorem** (`LogicalMatrix`, `godelDugundjiFormula`,
   `godelDugundji_noFiniteCharacteristicMatrix`, `godelDugundji_noFiniteHeytingAlgebra`):
   no finite logical matrix of arbitrary signature and no finite Heyting algebra characterizes
   intuitionistic propositional logic.
4. **Aczel cone gluing and the Disjunction Property** (`ipc_harropGluing_disjunctionProperty`,
   `ipc_disjunctionProperty`) with non-Harrop and classical counterexamples.
5. **Gödel–Gentzen negative translation and Glivenko's theorem**
   (`godelGentzen_negativeTranslation_conservativity`, `glivenko_doubleNegation_theorem`,
   `goedelGentzen_doubleNegation_stable`, `goedelGentzen_glivenko_separation_witness`).

All results depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u v w

namespace Logic.KripkeTemporalTeam
private lemma flag_mem_of_forall_comparable {W : Type w} [PartialOrder W] (α : Flag W) {x : W}
    (h : ∀ y ∈ α, x ≤ y ∨ y ≤ x) : x ∈ α := by
  have hchain : IsChain (· ≤ ·) (insert x (α : Set W)) := by
    intro a ha b hb hab
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact absurd rfl hab
    · exact h b hb'
    · exact (h a ha').symm
    · exact α.maxChain.1 ha' hb' hab
  have heq := α.maxChain.2 hchain (Set.subset_insert x _)
  change x ∈ (α : Set W); rw [heq]; exact Set.mem_insert x _

private lemma exists_flag_mem {W : Type w} [PartialOrder W] (w : W) : ∃ α : Flag W, w ∈ α := by
  obtain ⟨α, hsub⟩ :=
    ((Set.subsingleton_singleton (a := w)).isChain (r := (· ≤ ·))).exists_subset_flag
  exact ⟨α, hsub (Set.mem_singleton w)⟩

/-! ### Section 1: Intuitionistic Kripke Semantics and Heyting Upset Duality -/
/-- A persistent intuitionistic Kripke model over a partial order `W` and variables `P`. -/
@[ext]
structure IntuitionisticKripkeFrame (P : Type u) (W : Type w) [PartialOrder W] where
  /-- Persistent atomic valuation assigning an upper set of worlds to each variable. -/
  val : P → UpperSet W

namespace IntuitionisticKripkeFrame
variable {P : Type u} {W : Type w} [PartialOrder W]
/-- Underlying persistent Kripke valuation `P → UpperSet W`. -/
@[expose] def toKripkeValuation (F : IntuitionisticKripkeFrame P W) : P → UpperSet W := F.val

/-- Evaluation of `toKripkeValuation` on a variable `p`. -/
@[simp, grind =] lemma toKripkeValuation_apply (F : IntuitionisticKripkeFrame P W) (p : P) :
    F.toKripkeValuation p = F.val p := rfl

/-- Intuitionistic Kripke forcing `F.Forces w φ`, bridged directly to `IntFormula.Forces F.val`. -/
@[expose] def Forces (F : IntuitionisticKripkeFrame P W) (w : W) (φ : IntFormula P) : Prop :=
  IntFormula.Forces F.val w φ

/-- Definitional unfolding of `IntuitionisticKripkeFrame.Forces`. -/
lemma forces_def (F : IntuitionisticKripkeFrame P W) (w : W) (φ : IntFormula P) :
    F.Forces w φ = IntFormula.Forces F.val w φ := rfl

/-- Atomic forcing clause in an intuitionistic Kripke frame. -/
@[simp, grind =] theorem forces_var (F : IntuitionisticKripkeFrame P W) (w : W) (p : P) :
    F.Forces w (.var p) ↔ w ∈ F.val p := Iff.rfl

/-- Falsum forcing clause in an intuitionistic Kripke frame. -/
@[simp, grind =] theorem forces_bot (F : IntuitionisticKripkeFrame P W) (w : W) :
    F.Forces w .bot ↔ False := Iff.rfl

/-- Conjunction forcing clause in an intuitionistic Kripke frame. -/
@[simp, grind =] theorem forces_and (F : IntuitionisticKripkeFrame P W) (w : W)
    (φ ψ : IntFormula P) : F.Forces w (φ.and ψ) ↔ F.Forces w φ ∧ F.Forces w ψ := Iff.rfl

/-- Disjunction forcing clause in an intuitionistic Kripke frame. -/
@[simp, grind =] theorem forces_or (F : IntuitionisticKripkeFrame P W) (w : W)
    (φ ψ : IntFormula P) : F.Forces w (φ.or ψ) ↔ F.Forces w φ ∨ F.Forces w ψ := Iff.rfl

/-- Implication forcing clause in an intuitionistic Kripke frame. -/
@[simp, grind =] theorem forces_imp (F : IntuitionisticKripkeFrame P W) (w : W)
    (φ ψ : IntFormula P) :
    F.Forces w (φ.imp ψ) ↔ ∀ ⦃u : W⦄, w ≤ u → F.Forces u φ → F.Forces u ψ := Iff.rfl

/-- Verum forcing clause in an intuitionistic Kripke frame. -/
@[simp] theorem forces_top (F : IntuitionisticKripkeFrame P W) (w : W) :
    F.Forces w .top := IntFormula.forces_top F.val w

/-- Negation forcing clause in an intuitionistic Kripke frame. -/
@[simp, grind =] theorem forces_neg (F : IntuitionisticKripkeFrame P W) (w : W)
    (φ : IntFormula P) : F.Forces w φ.neg ↔ ∀ ⦃u : W⦄, w ≤ u → ¬ F.Forces u φ :=
  IntFormula.forces_neg F.val w φ

/-- Bi-implication forcing clause in an intuitionistic Kripke frame. -/
@[simp, grind =] theorem forces_biimp (F : IntuitionisticKripkeFrame P W) (w : W)
    (φ ψ : IntFormula P) :
    F.Forces w (φ.biimp ψ) ↔ ∀ ⦃u : W⦄, w ≤ u → (F.Forces u φ ↔ F.Forces u ψ) :=
  IntFormula.forces_biimp F.val w φ ψ

/-- Persistence (monotonicity) of Kripke forcing along `≤`. -/
theorem Forces.mono {F : IntuitionisticKripkeFrame P W} {w u : W} {φ : IntFormula P}
    (hwu : w ≤ u) (h : F.Forces w φ) : F.Forces u φ := IntFormula.Forces.mono hwu h

/-- Global validity of `φ` across all worlds of an intuitionistic Kripke frame `F`. -/
@[expose] def ValidOn (F : IntuitionisticKripkeFrame P W) (φ : IntFormula P) : Prop :=
  ∀ w : W, F.Forces w φ

/-- Characterization of `IntuitionisticKripkeFrame.ValidOn` via universal world forcing. -/
@[simp, grind =] theorem validOn_iff (F : IntuitionisticKripkeFrame P W) (φ : IntFormula P) :
    F.ValidOn φ ↔ ∀ w : W, F.Forces w φ := Iff.rfl

/-- Bridge between `IntuitionisticKripkeFrame.ValidOn` and `IntFormula.ValidInKripke`. -/
theorem validOn_iff_validInKripke (F : IntuitionisticKripkeFrame P W) (φ : IntFormula P) :
    F.ValidOn φ ↔ IntFormula.ValidInKripke F.val φ := Iff.rfl

/-- Local Kripke semantic entailment `Entails Γ φ` across all partially ordered Kripke frames. -/
@[expose] def Entails (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  ∀ (W : Type u) [PartialOrder W] (F : IntuitionisticKripkeFrame P W) (w : W),
    (∀ ψ ∈ Γ, F.Forces w ψ) → F.Forces w φ

/-- Characterization of `IntuitionisticKripkeFrame.Entails`. -/
@[simp, grind =] theorem entails_iff (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    Entails Γ φ ↔
      ∀ (W : Type u) [PartialOrder W] (F : IntuitionisticKripkeFrame P W) (w : W),
        (∀ ψ ∈ Γ, F.Forces w ψ) → F.Forces w φ := Iff.rfl

/-- Truth upper set `{w | F.Forces w φ}` of a formula `φ` in `F`. -/
@[expose] def forcingUpperSet (F : IntuitionisticKripkeFrame P W) (φ : IntFormula P) :
    UpperSet W := IntFormula.forcingUpperSet F.val φ

/-- Membership in `F.forcingUpperSet φ` is equivalent to forcing `φ`. -/
@[simp, grind =] theorem mem_forcingUpperSet_iff (F : IntuitionisticKripkeFrame P W) (w : W)
    (φ : IntFormula P) : w ∈ F.forcingUpperSet φ ↔ F.Forces w φ := Iff.rfl

/-- Heyting upset duality: `φ` is valid on `F` iff its evaluation in `(UpperSet W)ᵒᵈ` is `⊤`. -/
theorem validOn_iff_eval_eq_top (F : IntuitionisticKripkeFrame P W) (φ : IntFormula P) :
    F.ValidOn φ ↔ φ.eval (fun p ↦ OrderDual.toDual (F.val p)) = ⊤ :=
  IntFormula.validInKripke_iff_eval_eq_top F.val φ

/-- Canonical prime-filter spectrum Kripke frame associated to a theory `Γ`. -/
@[expose] def canonicalSpectrum (Γ : Set (IntFormula P)) :
    IntuitionisticKripkeFrame P (HeytingSpectrum (IntLindenbaum Γ)) where
  val := IntLindenbaum.spectrumValuation Γ

/-- Prime-filter truth lemma for `canonicalSpectrum Γ`. -/
@[simp, grind =] theorem canonicalSpectrum_forces_iff (Γ : Set (IntFormula P))
    (F : HeytingSpectrum (IntLindenbaum Γ)) (φ : IntFormula P) :
    (canonicalSpectrum Γ).Forces F φ ↔ IntLindenbaum.mk Γ φ ∈ F :=
  IntLindenbaum.forces_spectrumValuation_iff F φ

end IntuitionisticKripkeFrame

/-! ### Section 2: Beth Constructive Semantics, Covering Lemma, Soundness, and Tree Equivalence -/
/-- A constructive Beth model over a partial order `W` and variables `P`: a persistent,
bar-closed atomic valuation `val : W → Set P`. -/
@[ext]
structure BethKripkeFrame (P : Type u) (W : Type w) [PartialOrder W] where
  /-- Atomic valuation assigning to each world `w` the set of atoms forced at `w`. -/
  val : W → Set P
  /-- Upward persistence of atomic truth along `≤`. -/
  mono : ∀ ⦃w u : W⦄, w ≤ u → ∀ p, p ∈ val w → p ∈ val u
  /-- Beth bar-closure condition on maximal chains (`Flag W`). -/
  bethClosed : ∀ w p, (∀ α : Flag W, w ∈ α → ∃ w' ∈ α, p ∈ val w') → p ∈ val w

namespace BethKripkeFrame
variable {P : Type u} {W : Type w} [PartialOrder W]
/-- On any forest poset (`Order.IsForestPoset W`), every `PaperLib.Order.IsBethValuation` is
automatically upward persistent and defines a `BethKripkeFrame P W`. -/
@[expose] def ofForest (hforest : Order.IsForestPoset W) (val : W → Set P)
    (hbeth : PaperLib.Order.IsBethValuation val) : BethKripkeFrame P W where
  val := val
  mono := PaperLib.Order.IsBethValuation.isKripkeValuation_of_downwardLinear
    (fun _ _ _ hac hbc ↦ hforest hac hbc) hbeth
  bethClosed := hbeth

/-- Underlying valuation of a `BethKripkeFrame` satisfies `PaperLib.Order.IsBethValuation`. -/
theorem isBethValuation (F : BethKripkeFrame P W) : PaperLib.Order.IsBethValuation F.val :=
  F.bethClosed

/-- Underlying valuation of a `BethKripkeFrame` satisfies `PaperLib.Order.IsKripkeValuation`. -/
theorem isKripkeValuation (F : BethKripkeFrame P W) : PaperLib.Order.IsKripkeValuation F.val :=
  F.mono

/-- Persistent intuitionistic Kripke frame with the same atomic valuation as `F`. -/
@[expose] def toIntuitionisticKripkeFrame (F : BethKripkeFrame P W) :
    IntuitionisticKripkeFrame P W where
  val p := ⟨{w | p ∈ F.val w}, fun _ _ hwu hp ↦ F.mono hwu p hp⟩

/-- Atomic valuation membership in `F.toIntuitionisticKripkeFrame`. -/
@[simp, grind =] lemma mem_toIntuitionisticKripkeFrame_val (F : BethKripkeFrame P W) (p : P)
    (w : W) : w ∈ F.toIntuitionisticKripkeFrame.val p ↔ p ∈ F.val w := Iff.rfl

/-- Constructive Beth forcing relation `F.Forces w φ` with bar closure on atomic, falsum, and
disjunctive clauses. -/
@[expose] def Forces (F : BethKripkeFrame P W) : W → IntFormula P → Prop
  | w, .var p => PaperLib.Order.bethClosure (fun u ↦ p ∈ F.val u) w
  | w, .bot => ∀ α : Flag W, w ∈ α → False
  | w, .and φ ψ => F.Forces w φ ∧ F.Forces w ψ
  | w, .or φ ψ => PaperLib.Order.bethClosure (fun u ↦ F.Forces u φ ∨ F.Forces u ψ) w
  | w, .imp φ ψ => ∀ ⦃u : W⦄, w ≤ u → F.Forces u φ → F.Forces u ψ

/-- Atomic Beth forcing coincides with atomic valuation membership by bar closure. -/
@[simp, grind =] theorem forces_var (F : BethKripkeFrame P W) (w : W) (p : P) :
    F.Forces w (.var p) ↔ p ∈ F.val w :=
  ⟨F.bethClosed w p, fun h ↦ PaperLib.Order.self_imp_bethClosure h⟩

/-- Falsum is never Beth-forced at any world. -/
@[simp, grind =] theorem forces_bot (F : BethKripkeFrame P W) (w : W) : F.Forces w .bot ↔ False :=
  ⟨fun h ↦ by obtain ⟨α, hwα⟩ := exists_flag_mem w; exact h α hwα, False.elim⟩

/-- Conjunction clause for Beth forcing. -/
@[simp, grind =] theorem forces_and (F : BethKripkeFrame P W) (w : W) (φ ψ : IntFormula P) :
    F.Forces w (φ.and ψ) ↔ F.Forces w φ ∧ F.Forces w ψ := Iff.rfl

/-- Disjunction clause for Beth forcing via maximal-chain bars. -/
@[simp, grind =] theorem forces_or (F : BethKripkeFrame P W) (w : W) (φ ψ : IntFormula P) :
    F.Forces w (φ.or ψ) ↔
      ∀ α : Flag W, w ∈ α → ∃ w' ∈ α, F.Forces w' φ ∨ F.Forces w' ψ := Iff.rfl

/-- Implication clause for Beth forcing. -/
@[simp, grind =] theorem forces_imp (F : BethKripkeFrame P W) (w : W) (φ ψ : IntFormula P) :
    F.Forces w (φ.imp ψ) ↔ ∀ ⦃u : W⦄, w ≤ u → F.Forces u φ → F.Forces u ψ := Iff.rfl

/-- Verum is Beth-forced at every world. -/
@[simp] theorem forces_top (F : BethKripkeFrame P W) (w : W) : F.Forces w .top := fun _ _ h ↦ h

/-- Negation clause for Beth forcing. -/
@[simp, grind =] theorem forces_neg (F : BethKripkeFrame P W) (w : W) (φ : IntFormula P) :
    F.Forces w φ.neg ↔ ∀ ⦃u : W⦄, w ≤ u → ¬ F.Forces u φ := by
  simp only [IntFormula.neg_def, forces_imp, forces_bot, imp_false]

/-- Monotonicity (upward persistence) of Beth forcing for every formula `φ`. -/
theorem Forces.mono {F : BethKripkeFrame P W} {φ : IntFormula P} {w u : W} (hwu : w ≤ u)
    (h : F.Forces w φ) : F.Forces u φ := by
  induction φ generalizing w u with
  | var p => exact (forces_var F u p).mpr (F.mono hwu p ((forces_var F w p).mp h))
  | bot => exact False.elim ((forces_bot F w).mp h)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwu h.1, ih₂ hwu h.2⟩
  | or _ _ ih₁ ih₂ =>
    exact PaperLib.Order.bethClosure.mono (fun _ _ hab hx ↦ hx.imp (ih₁ hab) (ih₂ hab)) hwu h
  | imp _ _ _ _ => exact fun _ huv hvφ ↦ h (hwu.trans huv) hvφ

/-- Beth covering (bar-closure) lemma: every formula `φ` is bar-closed in `F`. -/
theorem Forces.bethClosed {F : BethKripkeFrame P W} {φ : IntFormula P} {w : W}
    (h : PaperLib.Order.bethClosure (fun u ↦ F.Forces u φ) w) : F.Forces w φ := by
  induction φ generalizing w with
  | var p =>
    refine (forces_var F w p).mpr (F.bethClosed w p fun α hwα ↦ ?_)
    obtain ⟨w', hw'α, hfw'⟩ := h α hwα; exact ⟨w', hw'α, (forces_var F w' p).mp hfw'⟩
  | bot =>
    obtain ⟨α, hwα⟩ := exists_flag_mem w; obtain ⟨w', _, hbot⟩ := h α hwα
    exact False.elim ((forces_bot F w').mp hbot)
  | and _ _ ih₁ ih₂ =>
    exact ⟨ih₁ fun α hwα ↦ by obtain ⟨w', hw'α, hf⟩ := h α hwα; exact ⟨w', hw'α, hf.1⟩,
      ih₂ fun α hwα ↦ by obtain ⟨w', hw'α, hf⟩ := h α hwα; exact ⟨w', hw'α, hf.2⟩⟩
  | or _ _ _ _ => intro α hwα; obtain ⟨w', hw'α, hfw'⟩ := h α hwα; exact hfw' α hw'α
  | imp _ _ _ ih₂ =>
    intro u hwu huφ
    refine ih₂ fun α huα ↦ ?_
    obtain ⟨z, hzα, hzimp⟩ :=
      PaperLib.Order.bethClosure.mono (fun _ _ hab hz ↦ hz.mono hab) hwu h α huα
    exact (α.le_or_le hzα huα).elim (fun hzu ↦ ⟨u, huα, hzimp hzu huφ⟩)
      (fun huz ↦ ⟨z, hzα, hzimp le_rfl (huφ.mono huz)⟩)

/-- Global validity of `φ` across all worlds of a Beth frame `F`. -/
@[expose] def ValidOn (F : BethKripkeFrame P W) (φ : IntFormula P) : Prop := ∀ w : W, F.Forces w φ

/-- Characterization of `BethKripkeFrame.ValidOn`. -/
@[simp, grind =] theorem validOn_iff (F : BethKripkeFrame P W) (φ : IntFormula P) :
    F.ValidOn φ ↔ ∀ w : W, F.Forces w φ := Iff.rfl
end BethKripkeFrame
/-- Standalone wrapper `bethForces F w φ` for constructive Beth forcing. -/
@[expose] def bethForces {P : Type u} {W : Type w} [PartialOrder W] (F : BethKripkeFrame P W)
    (w : W) (φ : IntFormula P) : Prop := F.Forces w φ

/-- Equivalence between `bethForces` and `BethKripkeFrame.Forces`. -/
@[simp, grind =] theorem bethForces_iff {P : Type u} {W : Type w} [PartialOrder W]
    (F : BethKripkeFrame P W) (w : W) (φ : IntFormula P) :
    bethForces F w φ ↔ F.Forces w φ := Iff.rfl

/-- Strong local soundness of intuitionistic provability in arbitrary `BethKripkeFrame`s. -/
theorem intProvable_bethForces {P : Type u} {W : Type w} [PartialOrder W]
    {Γ : Set (IntFormula P)} {φ : IntFormula P} (h : IntProvable Γ φ)
    (F : BethKripkeFrame P W) (w : W) (hΓ : ∀ ψ ∈ Γ, F.Forces w ψ) : F.Forces w φ := by
  induction h generalizing w with
  | hyp hψ => exact hΓ _ hψ
  | mp _ _ ih₁ ih₂ => exact ih₁ w hΓ le_rfl (ih₂ w hΓ)
  | axI1 _ _ => exact fun _ _ huφ _ huv _ ↦ huφ.mono huv
  | axI2 _ _ _ =>
    exact fun _ _ h1 _ huv h2 _ hvz hzφ ↦ h1 (huv.trans hvz) hzφ le_rfl (h2 hvz hzφ)
  | axC1 _ _ => exact fun _ _ h ↦ h.1
  | axC2 _ _ => exact fun _ _ h ↦ h.2
  | axC3 _ _ => exact fun _ _ h1 _ huv h2 ↦ ⟨h1.mono huv, h2⟩
  | axD1 _ _ => exact fun _ _ huφ ↦ PaperLib.Order.self_imp_bethClosure (Or.inl huφ)
  | axD2 _ _ => exact fun _ _ huψ ↦ PaperLib.Order.self_imp_bethClosure (Or.inr huψ)
  | axD3 _ _ _ =>
    intro _ _ hφχ _ huv hψχ z hvz hdisj
    refine BethKripkeFrame.Forces.bethClosed fun α hzα ↦ ?_
    obtain ⟨w', hw'α, hw'⟩ := hdisj α hzα
    rcases α.le_or_le hw'α hzα with hw'z | hzw'
    · exact ⟨z, hzα, hw'.elim (fun hφ ↦ hφχ (huv.trans hvz) (hφ.mono hw'z))
        (fun hψ ↦ hψχ hvz (hψ.mono hw'z))⟩
    · exact ⟨w', hw'α, hw'.elim (fun hφ ↦ hφχ ((huv.trans hvz).trans hzw') hφ)
        (fun hψ ↦ hψχ (hvz.trans hzw') hψ)⟩
  | axEFQ _ => exact fun u _ hbot ↦ False.elim ((BethKripkeFrame.forces_bot F u).mp hbot)

/-- Global soundness of empty-context intuitionistic provability in `BethKripkeFrame`s. -/
theorem intProvable_bethValidOn {P : Type u} {W : Type w} [PartialOrder W] {φ : IntFormula P}
    (h : IntProvable (∅ : Set (IntFormula P)) φ) (F : BethKripkeFrame P W) : F.ValidOn φ :=
  fun w ↦ intProvable_bethForces h F w fun _ hmem ↦ False.elim hmem

/-- On any upward-linear poset (`Order.IsUpwardLinear W`, including all linear orders), Beth
forcing and Kripke forcing coincide pointwise for all formulas. -/
theorem bethForces_iff_kripkeForces_of_upwardLinear {P : Type u} {W : Type w} [PartialOrder W]
    (hlin : Order.IsUpwardLinear W) (F : BethKripkeFrame P W) (w : W) (φ : IntFormula P) :
    F.toIntuitionisticKripkeFrame.Forces w φ ↔ F.Forces w φ := by
  have hconst : ∀ (w u : W) (ψ : IntFormula P), w ≤ u →
      (F.toIntuitionisticKripkeFrame.Forces w ψ ↔ F.toIntuitionisticKripkeFrame.Forces u ψ) := by
    intro w₀ u₀ ψ hle
    refine ⟨fun h ↦ h.mono hle, fun hu ↦ ?_⟩
    induction ψ generalizing w₀ u₀ with
    | var p =>
      refine F.bethClosed w₀ p fun α hw₀α ↦ ⟨u₀, flag_mem_of_forall_comparable α fun z hzα ↦
        (α.le_or_le hzα hw₀α).elim (fun h ↦ Or.inr (h.trans hle)) (fun h ↦ (hlin h hle).symm), hu⟩
    | bot => exact hu
    | and _ _ iha ihb => exact ⟨iha w₀ u₀ hle hu.1, ihb w₀ u₀ hle hu.2⟩
    | or _ _ iha ihb => exact hu.imp (iha w₀ u₀ hle) (ihb w₀ u₀ hle)
    | imp _ _ _ ihb =>
      intro v hwv hva
      exact (hlin hwv hle).elim (fun hvu ↦ ihb v u₀ hvu (hu le_rfl (hva.mono hvu)))
        (fun huv ↦ hu huv hva)
  induction φ generalizing w with
  | var _ | bot => simp
  | and _ _ iha ihb => exact and_congr (iha w) (ihb w)
  | imp _ _ iha ihb =>
    exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ imp_congr (iha u) (ihb u)
  | or a b iha ihb =>
    refine ⟨fun h ↦ PaperLib.Order.self_imp_bethClosure (h.imp (iha w).mp (ihb w).mp),
      fun h ↦ ?_⟩
    obtain ⟨α, hwα⟩ := exists_flag_mem w; obtain ⟨w', hw'α, hfw'⟩ := h α hwα
    have hkw' := hfw'.imp (iha w').mpr (ihb w').mpr
    exact (α.le_or_le hw'α hwα).elim
      (fun hw'w ↦ hkw'.imp (fun ha ↦ ha.mono hw'w) (fun hb ↦ hb.mono hw'w))
      (fun hww' ↦ hkw'.imp (hconst w w' a hww').mpr (hconst w w' b hww').mpr)

/-- The stuttering tree `StutterTree W` of a partial order `W`: nonempty nondecreasing finite
paths ordered by list prefix `<+:`. -/
@[ext]
structure StutterTree (W : Type w) [PartialOrder W] where
  /-- Underlying nonempty nondecreasing list of worlds. -/
  path : List W
  /-- The path is nonempty. -/
  ne_nil : path ≠ []
  /-- Adjacent worlds along the path are nondecreasing. -/
  isChain : path.IsChain (· ≤ ·)

namespace StutterTree
variable {W : Type w} [PartialOrder W]
/-- Prefix partial order `s ≤ t ↔ s.path <+: t.path` on `StutterTree W`. -/
instance instPartialOrder : PartialOrder (StutterTree W) where
  le s t := s.path <+: t.path
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := StutterTree.ext (h₁.eq_of_length (h₁.length_le.antisymm h₂.length_le))

/-- Order comparison on `StutterTree W` coincides with list prefix. -/
@[simp, grind =] lemma le_iff {s t : StutterTree W} : s ≤ t ↔ s.path <+: t.path := Iff.rfl

/-- `StutterTree W` is always a forest poset (`Order.IsForestPoset`). -/
theorem isForestPoset : Order.IsForestPoset (StutterTree W) := fun _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦
  (List.append_eq_append_iff.mp (h₁.trans h₂.symm)).imp
    (fun ⟨c, h, _⟩ ↦ ⟨c, h.symm⟩) (fun ⟨c, h, _⟩ ↦ ⟨c, h.symm⟩)

/-- Last world visited by a stuttering path `t : StutterTree W`. -/
@[expose] def last (t : StutterTree W) : W := t.path.getLast t.ne_nil

/-- Definitional unfolding of `StutterTree.last`. -/
lemma last_def (t : StutterTree W) : t.last = t.path.getLast t.ne_nil := rfl

/-- Singleton stuttering path `[w]`. -/
@[expose] def singleton (w : W) : StutterTree W :=
  ⟨[w], List.cons_ne_nil _ _, List.isChain_singleton _⟩

/-- Last world of `StutterTree.singleton w` is `w`. -/
@[simp, grind =] lemma last_singleton (w : W) : (singleton w).last = w := rfl

/-- The last-world map `StutterTree.last` is monotone. -/
theorem last_mono {s t : StutterTree W} (hst : s ≤ t) : s.last ≤ t.last := by
  obtain ⟨r, hr⟩ := hst
  rcases r with _ | ⟨b, bs⟩
  · have heq : s.path = t.path := by simpa using hr
    simp [last, heq]
  · have hpw := List.isChain_iff_pairwise.mp (hr ▸ t.isChain)
    have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
    have hlast : t.last ∈ b :: bs := by
      have : t.path.getLast t.ne_nil = (s.path ++ b :: bs).getLast (by simp [hr, t.ne_nil]) := by
        simp [hr]
      rw [last, this, List.getLast_append_of_ne_nil _ hne]; exact List.getLast_mem hne
    exact (List.pairwise_append.mp hpw).2.2 s.last (List.getLast_mem s.ne_nil) t.last hlast

/-- Append a successor world `u` (`t.last ≤ u`) to a stuttering path `t`. -/
@[expose] def snoc (t : StutterTree W) {u : W} (hu : t.last ≤ u) : StutterTree W where
  path := t.path ++ [u]
  ne_nil := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  isChain := by
    have hpw := List.isChain_iff_pairwise.mp t.isChain
    rw [List.isChain_iff_pairwise, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton.mp hb]; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hlen : 0 < t.path.length := List.length_pos_iff.mpr t.ne_nil
    refine le_trans ?_ hu
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
    · simpa [last, List.getLast_eq_getElem] using List.pairwise_iff_getElem.mp hpw i
        (t.path.length - 1) hi (Nat.sub_lt hlen Nat.zero_lt_one) hlt
    · simp [last, List.getLast_eq_getElem, heq]

/-- Path underlying `t.snoc hu`. -/
@[simp, grind =] lemma path_snoc (t : StutterTree W) {u : W} (hu : t.last ≤ u) :
    (t.snoc hu).path = t.path ++ [u] := rfl

/-- `t ≤ t.snoc hu`. -/
theorem le_snoc (t : StutterTree W) {u : W} (hu : t.last ≤ u) : t ≤ t.snoc hu :=
  List.prefix_append t.path [u]

/-- The last world of `t.snoc hu` is `u`. -/
@[simp, grind =] lemma last_snoc (t : StutterTree W) {u : W} (hu : t.last ≤ u) :
    (t.snoc hu).last = u := by simp [last, snoc]

private def stutter (t : StutterTree W) : ℕ → StutterTree W
  | 0 => t
  | k + 1 => (stutter t k).snoc (le_refl _)

private lemma stutter_last (t : StutterTree W) : ∀ k, (stutter t k).last = t.last
  | 0 => rfl
  | k + 1 => by simpa [stutter] using stutter_last t k

private lemma stutter_length (t : StutterTree W) : ∀ k, (stutter t k).path.length =
    t.path.length + k
  | 0 => by simp [stutter]
  | k + 1 => by simp [stutter, snoc, stutter_length t k]; omega

private lemma stutter_mono (t : StutterTree W) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    stutter t k₁ ≤ stutter t k₂ := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (le_snoc (stutter t m) le_rfl)

/-- Every stuttering node `t` lies on a maximal chain `α : Flag (StutterTree W)` whose nodes all
project below `t.last`. -/
theorem exists_flag_last_le (t : StutterTree W) :
    ∃ α : Flag (StutterTree W), t ∈ α ∧ ∀ s ∈ α, s.last ≤ t.last := by
  have hC : IsChain (· ≤ ·) (Set.range (stutter t)) := by
    intro _ ha _ hb _; obtain ⟨k₁, rfl⟩ := ha; obtain ⟨k₂, rfl⟩ := hb
    exact (le_total k₁ k₂).imp (stutter_mono t) (stutter_mono t)
  obtain ⟨α, hCα⟩ := hC.exists_subset_flag
  refine ⟨α, hCα ⟨0, rfl⟩, fun s hsα ↦ ?_⟩
  let k := s.path.length + 1
  rcases α.le_or_le hsα (hCα ⟨k, rfl⟩) with hsk | hks
  · exact (last_mono hsk).trans_eq (stutter_last t k)
  · have hlen := hks.length_le; rw [stutter_length] at hlen; omega

end StutterTree
/-- Stuttering-tree Beth model associated to an intuitionistic Kripke frame `F`. -/
@[expose] def IntuitionisticKripkeFrame.toBethTreeFrame {P : Type u} {W : Type w} [PartialOrder W]
    (F : IntuitionisticKripkeFrame P W) : BethKripkeFrame P (StutterTree W) where
  val t := {p | t.last ∈ F.val p}
  mono _ _ hst p hp := (F.val p).upper (StutterTree.last_mono hst) hp
  bethClosed t p hbar := by
    obtain ⟨α, htα, hle⟩ := StutterTree.exists_flag_last_le t
    obtain ⟨s, hsα, hps⟩ := hbar α htα
    exact (F.val p).upper (hle s hsα) hps

/-- Stuttering-tree Kripke–Beth forcing equivalence: Beth forcing at `t` in `F.toBethTreeFrame`
coincides with Kripke forcing at `t.last` in `F`. -/
theorem bethForces_iff_kripkeForces_on_trees {P : Type u} {W : Type w} [PartialOrder W]
    (F : IntuitionisticKripkeFrame P W) (t : StutterTree W) (φ : IntFormula P) :
    F.toBethTreeFrame.Forces t φ ↔ F.Forces t.last φ := by
  induction φ generalizing t with
  | var _ => simp [IntuitionisticKripkeFrame.toBethTreeFrame]
  | bot => simp
  | and _ _ iha ihb => exact and_congr (iha t) (ihb t)
  | or _ _ iha ihb =>
    refine ⟨fun h ↦ ?_,
      fun h ↦ PaperLib.Order.self_imp_bethClosure (h.imp (iha t).mpr (ihb t).mpr)⟩
    obtain ⟨α, htα, hle⟩ := StutterTree.exists_flag_last_le t
    obtain ⟨s, hsα, hs⟩ := h α htα
    exact hs.imp (fun ha ↦ ((iha s).mp ha).mono (hle s hsα))
      (fun hb ↦ ((ihb s).mp hb).mono (hle s hsα))
  | imp a b iha ihb =>
    refine ⟨fun h u htu hu ↦ ?_, fun h s hts hsa ↦ ?_⟩
    · have h1 : F.Forces (t.snoc htu).last a := by rw [StutterTree.last_snoc]; exact hu
      have h2 : F.Forces (t.snoc htu).last b :=
        (ihb (t.snoc htu)).mp (h (t.le_snoc htu) ((iha (t.snoc htu)).mpr h1))
      rwa [StutterTree.last_snoc] at h2
    · exact (ihb s).mpr (h (StutterTree.last_mono hts) ((iha s).mp hsa))

/-- Full soundness and completeness of `IPC` with respect to Beth models over forest posets. -/
theorem ipc_bethTree_sound_and_complete {P : Type u} {φ : IntFormula P} :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type u) [PartialOrder W], Order.IsForestPoset W →
        ∀ (F : BethKripkeFrame P W), F.ValidOn φ := by
  refine ⟨fun h _ _ _ F ↦ intProvable_bethValidOn h F, fun h ↦ ?_⟩
  rw [IntProvable.iff_forall_partialOrder_validInKripke]
  intro W _ V _ w
  let F : IntuitionisticKripkeFrame P W := ⟨V⟩
  exact (bethForces_iff_kripkeForces_on_trees F (StutterTree.singleton w) φ).mp
    (h (StutterTree W) StutterTree.isForestPoset F.toBethTreeFrame (StutterTree.singleton w))

/-- `Order.ForkPoset` (`3`-element branching tree) is a forest poset. -/
theorem forkPoset_isForestPoset : Order.IsForestPoset Order.ForkPoset := by
  intro x x' y hxy hx'y
  rcases y with _ | (_ | _)
  · exact Or.inl (by
      rw [le_antisymm hxy (Order.ForkPoset.root_le x),
        le_antisymm hx'y (Order.ForkPoset.root_le x')]; exact le_rfl)
  · rcases Order.ForkPoset.le_left_iff.mp hxy with rfl | rfl
    · exact Or.inl (Order.ForkPoset.root_le x')
    · exact (Order.ForkPoset.le_left_iff.mp hx'y).elim
        (fun h ↦ Or.inr (h ▸ Order.ForkPoset.root_le _)) (fun h ↦ Or.inl (h ▸ le_rfl))
  · rcases Order.ForkPoset.le_right_iff.mp hxy with rfl | rfl
    · exact Or.inl (Order.ForkPoset.root_le x')
    · exact (Order.ForkPoset.le_right_iff.mp hx'y).elim
        (fun h ↦ Or.inr (h ▸ Order.ForkPoset.root_le _)) (fun h ↦ Or.inl (h ▸ le_rfl))

/-- Branching `3`-world Beth frame on `Order.ForkPoset` where `()` holds solely at `left`. -/
@[expose] def forkBethFrame : BethKripkeFrame Unit Order.ForkPoset :=
  BethKripkeFrame.ofForest forkPoset_isForestPoset
    (fun w ↦ if w = Order.ForkPoset.left then {()} else ∅)
    (fun w _ hbar ↦ by
      by_cases hw : w = Order.ForkPoset.left
      · subst hw; simp
      · exfalso
        have hc : IsChain (· ≤ ·) ({Order.ForkPoset.root, Order.ForkPoset.right} : Set _) := by
          rintro a (rfl | rfl) b (rfl | rfl) _
          · exact Or.inl le_rfl
          · exact Or.inl (Order.ForkPoset.root_le _)
          · exact Or.inr (Order.ForkPoset.root_le _)
          · exact Or.inl le_rfl
        obtain ⟨α, hcα⟩ := hc.exists_subset_flag
        have hwα : w ∈ α := by
          rcases w with _ | (_ | _)
          · exact hcα (Or.inl rfl)
          · exact absurd rfl hw
          · exact hcα (Or.inr rfl)
        obtain ⟨w', hw'α, hpw'⟩ := hbar α hwα
        have hw'eq : w' = Order.ForkPoset.left := by by_contra hne; simp [hne] at hpw'
        subst hw'eq
        exact (α.le_or_le hw'α (hcα (Or.inr rfl))).elim
          Order.ForkPoset.not_left_le_right Order.ForkPoset.not_right_le_left)

/-- Branching Beth-vs-Kripke separation witness on `Order.ForkPoset` (`3` worlds):
at `root`, Beth forcing validates `p ∨ ¬p` while neither `p` nor `¬p` is forced at `root`,
and Kripke forcing refutes `p ∨ ¬p` at `root`. -/
theorem forkBethFrame_branching_em_separation :
    forkBethFrame.Forces Order.ForkPoset.root ((IntFormula.var ()).or (IntFormula.var ()).neg) ∧
      ¬ forkBethFrame.Forces Order.ForkPoset.root (.var ()) ∧
      ¬ forkBethFrame.Forces Order.ForkPoset.root (IntFormula.var ()).neg ∧
      ¬ forkBethFrame.toIntuitionisticKripkeFrame.Forces Order.ForkPoset.root
        ((IntFormula.var ()).or (IntFormula.var ()).neg) := by
  have hrl : Order.ForkPoset.right ≠ Order.ForkPoset.left :=
    fun h ↦ Order.ForkPoset.not_right_le_left (h ▸ le_rfl)
  have h0l : Order.ForkPoset.root ≠ Order.ForkPoset.left :=
    fun h ↦ Order.ForkPoset.not_left_le_right (h ▸ Order.ForkPoset.root_le Order.ForkPoset.right)
  have hleft : forkBethFrame.Forces Order.ForkPoset.left (.var ()) := by
    simp [forkBethFrame, BethKripkeFrame.ofForest]
  have hright : forkBethFrame.Forces Order.ForkPoset.right (IntFormula.var ()).neg := by
    rw [BethKripkeFrame.forces_neg]
    intro u hru hu
    have hu_eq : u = Order.ForkPoset.right := by
      rcases u with _ | (_ | _)
      · exact False.elim (Order.ForkPoset.not_right_le_left
          ((le_antisymm hru (Order.ForkPoset.root_le _)) ▸ Order.ForkPoset.root_le _))
      · exact False.elim (Order.ForkPoset.not_right_le_left hru)
      · rfl
    subst hu_eq
    have hmem := (BethKripkeFrame.forces_var forkBethFrame _ _).mp hu
    simp [forkBethFrame, BethKripkeFrame.ofForest, hrl] at hmem
  have hnot_var : ¬ forkBethFrame.Forces Order.ForkPoset.root (.var ()) := by
    rw [BethKripkeFrame.forces_var]
    simp [forkBethFrame, BethKripkeFrame.ofForest, h0l]
  have hnot_neg : ¬ forkBethFrame.Forces Order.ForkPoset.root (IntFormula.var ()).neg := fun h ↦
    (BethKripkeFrame.forces_neg forkBethFrame _ _).mp h
      (Order.ForkPoset.root_le Order.ForkPoset.left) hleft
  refine ⟨fun α _ ↦ ?_, hnot_var, hnot_neg, ?_⟩
  · by_cases hl : Order.ForkPoset.left ∈ α
    · exact ⟨Order.ForkPoset.left, hl, Or.inl hleft⟩
    · refine ⟨Order.ForkPoset.right, flag_mem_of_forall_comparable α fun z hzα ↦ ?_, Or.inr hright⟩
      rcases z with _ | (_ | _)
      · exact Or.inr (Order.ForkPoset.root_le _)
      · exact absurd hzα hl
      · exact Or.inl le_rfl
  · rintro (hp | hnp)
    · exact hnot_var ((BethKripkeFrame.forces_var forkBethFrame _ _).mpr hp)
    · exact hnp (Order.ForkPoset.root_le Order.ForkPoset.left)
        ((BethKripkeFrame.forces_var forkBethFrame _ _).mp hleft)

/-! ### Section 3: Prime-Filter Completeness, Finite Model Property, and Computable `G4ip` -/
/-- Strong Kripke soundness and prime-filter canonical completeness for `IPC`. -/
theorem ipc_primeFilter_canonical_completeness {P : Type u} {Γ : Set (IntFormula P)}
    {φ : IntFormula P} : IntProvable Γ φ ↔ IntuitionisticKripkeFrame.Entails Γ φ :=
  ⟨fun h _ _ _ _ hΓ ↦ h.forces_of_forall_forces hΓ,
    fun h ↦ IntProvable.iff_forall_partialOrder_forces.mpr fun W _ V w hΓ ↦ h W ⟨V⟩ w hΓ⟩

/-- Finite Kripke poset soundness and completeness (the finite model property of `IPC`). -/
theorem ipc_kripke_sound_and_finiteModelComplete {P : Type u} {φ : IntFormula P} :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type v) [PartialOrder W] [Finite W] (F : IntuitionisticKripkeFrame P W),
        F.ValidOn φ := by
  rw [IntProvable.iff_forall_finite_poset_kripkeValidOn_univ.{u, v}]
  exact ⟨fun h W _ _ F w ↦ h W F.val w, fun h W _ _ V w ↦ h W ⟨V⟩ w⟩

/-- Four-way `List.TFAE` linking intuitionistic provability, finite Kripke frame validity, finite
Heyting algebra validity, and forest-poset Beth frame validity. -/
theorem ipc_kripke_heyting_fmp_tfae {P : Type u} (φ : IntFormula P) :
    [IntProvable (∅ : Set (IntFormula P)) φ,
      ∀ (W : Type u) [PartialOrder W] [Finite W] (F : IntuitionisticKripkeFrame P W), F.ValidOn φ,
      ∀ (H : Type u) [HeytingAlgebra H] [Finite H] (v : P → H), φ.eval v = ⊤,
      ∀ (W : Type u) [PartialOrder W], Order.IsForestPoset W →
        ∀ (F : BethKripkeFrame P W), F.ValidOn φ].TFAE := by
  tfae_have 1 ↔ 2 := ipc_kripke_sound_and_finiteModelComplete.{u, u}
  tfae_have 1 ↔ 3 := IntProvable.iff_forall_finite_heyting_eval_eq_top_univ.{u, u}
  tfae_have 1 ↔ 4 := ipc_bethTree_sound_and_complete
  tfae_finish

section ComputableG4ip
private abbrev G4ListLT {P : Type u} (x y : List (IntFormula P) × IntFormula P) : Prop :=
  IntFormula.G4OptionLT ((x.1 : Multiset (IntFormula P)), some x.2)
    ((y.1 : Multiset (IntFormula P)), some y.2)

private theorem g4ListLT_wf {P : Type u} : WellFounded (G4ListLT (P := P)) :=
  InvImage.wf (fun x : List (IntFormula P) × IntFormula P ↦
    ((x.1 : Multiset (IntFormula P)), some x.2)) IntFormula.g4OptionLT_wf

private lemma g4ip_iff_replace_left {P : Type u} {Γ Δ : Multiset (IntFormula P)}
    {φ C : IntFormula P} (h1 : IntProvable (IntFormula.multisetTheory Δ) φ)
    (h2 : ∀ θ ∈ Γ, θ ≠ φ → θ ∈ Δ) :
    IntProvable (IntFormula.multisetTheory Γ) C → IntProvable (IntFormula.multisetTheory Δ) C :=
  fun hp ↦ hp.of_forall_provable fun θ hθ ↦ by
    classical
    rw [IntFormula.mem_multisetTheory_iff] at hθ
    by_cases hEq : θ = φ
    · exact hEq ▸ h1
    · exact .hyp (h2 θ hθ hEq)
variable {P : Type u} [DecidableEq P]
private def findLeftRedexAux (l : List (IntFormula P)) :
    (rem : List (IntFormula P)) → (∀ x ∈ rem, x ∈ l) →
    Option (IntFormula.LeftRedex (l : Multiset (IntFormula P)))
  | [], _ => none
  | φ :: rest, hsub =>
    have hφ : φ ∈ (l : Multiset (IntFormula P)) :=
      Multiset.mem_coe.mpr (hsub φ List.mem_cons_self)
    match φ, hφ with
    | .bot, h => some (.bot h)
    | .and A B, h => some (.and A B h)
    | .or A B, h => some (.or A B h)
    | .imp .bot D, h => some (.impBot D h)
    | .imp (.var p) D, h =>
      if hp : IntFormula.var p ∈ l then some (.impVar p D (Multiset.mem_coe.mpr hp) h)
      else findLeftRedexAux l rest (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
    | .imp (.and A B) D, h => some (.impAnd A B D h)
    | .imp (.or A B) D, h => some (.impOr A B D h)
    | .var _, _ | .imp (.imp _ _) _, _ =>
      findLeftRedexAux l rest (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))

private def findLeftRedexList (l : List (IntFormula P)) :
    Option (IntFormula.LeftRedex (l : Multiset (IntFormula P))) :=
  findLeftRedexAux l l (fun _ h ↦ h)

private lemma findLeftRedexAux_eq_none_imp {l rem : List (IntFormula P)}
    {hsub : ∀ x ∈ rem, x ∈ l} (hnone : findLeftRedexAux l rem hsub = none) :
    ∀ φ ∈ rem, (∃ p : P, φ = .var p) ∨
      (∃ (p : P) (D : IntFormula P), φ = (IntFormula.var p).imp D ∧ IntFormula.var p ∉ l) ∨
      (∃ A B D : IntFormula P, φ = (A.imp B).imp D) := by
  induction rem with
  | nil => intro _ h; exact False.elim (List.not_mem_nil h)
  | cons a rest ih =>
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hrest
    · cases φ with
      | var p => exact Or.inl ⟨p, rfl⟩
      | bot | and _ _ | or _ _ => simp [findLeftRedexAux] at hnone
      | imp X D =>
        cases X with
        | bot | and _ _ | or _ _ => simp [findLeftRedexAux] at hnone
        | imp A B => exact Or.inr (Or.inr ⟨A, B, D, rfl⟩)
        | var p =>
          simp only [findLeftRedexAux] at hnone; split_ifs at hnone with hp
          exact Or.inr (Or.inl ⟨p, D, rfl, hp⟩)
    · cases a with
      | var _ => exact ih (by simpa [findLeftRedexAux] using hnone) φ hrest
      | bot | and _ _ | or _ _ => simp [findLeftRedexAux] at hnone
      | imp X _ =>
        cases X with
        | bot | and _ _ | or _ _ => simp [findLeftRedexAux] at hnone
        | imp _ _ => exact ih (by simpa [findLeftRedexAux] using hnone) φ hrest
        | var _ => simp only [findLeftRedexAux] at hnone; split_ifs at hnone; exact ih hnone φ hrest

private lemma isG4Irreducible_of_findLeftRedexList_eq_none {l : List (IntFormula P)}
    (hnone : findLeftRedexList l = none) :
    IntFormula.IsG4Irreducible (l : Multiset (IntFormula P)) := by
  have hall := findLeftRedexAux_eq_none_imp hnone
  refine ⟨fun r ↦ ?_⟩
  cases r with
  | bot h | and _ _ h | or _ _ h | impBot _ h | impAnd _ _ _ h | impOr _ _ _ h =>
    rcases hall _ (Multiset.mem_coe.mp h) with ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
  | impVar p D hp hi =>
    rcases hall _ (Multiset.mem_coe.mp hi) with ⟨_, h⟩ | ⟨_, _, h, hnp⟩ | ⟨_, _, _, h⟩
    · cases h
    · cases h; exact hnp (Multiset.mem_coe.mp hp)
    · cases h

private def anyImpLImp (l : List (IntFormula P)) (C : IntFormula P)
    (rec : ∀ y, G4ListLT y (l, C) → Bool) :
    (rem : List (IntFormula P)) → (∀ x ∈ rem, x ∈ l) → Bool
  | [], _ => false
  | φ :: rest, hsub =>
    have hφ : φ ∈ (l : Multiset (IntFormula P)) :=
      Multiset.mem_coe.mpr (hsub φ List.mem_cons_self)
    let tailRes := anyImpLImp l C rec rest (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
    match φ, hφ with
    | .imp (.imp X Y) D, h =>
      (rec (X :: (Y.imp D) :: l.erase ((X.imp Y).imp D), Y) (by
        simpa only [G4ListLT, ← Multiset.cons_coe, Multiset.coe_erase] using
          IntFormula.g4OptionLT_impLImp_left (some C) h) &&
       rec (D :: l.erase ((X.imp Y).imp D), C) (by
        simpa only [G4ListLT, ← Multiset.cons_coe, Multiset.coe_erase] using
          IntFormula.g4OptionLT_impLImp_right (some C) h)) || tailRes
    | .var _, _ | .bot, _ | .and _ _, _ | .or _ _, _
    | .imp .bot _, _ | .imp (.var _) _, _ | .imp (.and _ _) _, _ | .imp (.or _ _) _, _ => tailRes

private lemma anyImpLImp_eq_true_iff (l : List (IntFormula P)) (C : IntFormula P)
    (rec : ∀ y, G4ListLT y (l, C) → Bool)
    (hrec : ∀ y hy, rec y hy = true ↔ IntFormula.G4ip (y.1 : Multiset (IntFormula P)) y.2)
    (rem : List (IntFormula P)) (hsub : ∀ x ∈ rem, x ∈ l) :
    anyImpLImp l C rec rem hsub = true ↔
      ∃ X Y D : IntFormula P, ((X.imp Y).imp D) ∈ rem ∧
        IntFormula.G4ip
          (X ::ₘ (Y.imp D) ::ₘ (l : Multiset (IntFormula P)).erase ((X.imp Y).imp D)) Y ∧
        IntFormula.G4ip (D ::ₘ (l : Multiset (IntFormula P)).erase ((X.imp Y).imp D)) C := by
  induction rem with
  | nil => simp [anyImpLImp]
  | cons a rest ih =>
    cases a with
    | imp lhs D =>
      cases lhs with
      | imp X Y =>
        simp only [anyImpLImp, Bool.or_eq_true, Bool.and_eq_true, hrec,
          ← Multiset.cons_coe, Multiset.coe_erase, ih]
        refine ⟨?_, ?_⟩
        · rintro (⟨h1, h2⟩ | ⟨X', Y', D', hmem, h1, h2⟩)
          · exact ⟨X, Y, D, List.mem_cons_self, h1, h2⟩
          · exact ⟨X', Y', D', List.mem_cons_of_mem _ hmem, h1, h2⟩
        · rintro ⟨X', Y', D', hmem, h1, h2⟩
          rcases List.mem_cons.mp hmem with heq | hrest
          · cases heq; exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨X', Y', D', hrest, h1, h2⟩
      | var _ | bot | and _ _ | or _ _ =>
        simp only [anyImpLImp, ih]
        exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
          and_congr_left' (by simp)
    | var _ | bot | and _ _ | or _ _ =>
      simp only [anyImpLImp, ih]
      exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
        and_congr_left' (by simp)

private lemma g4LT_erase {l : List (IntFormula P)} {φ C : IntFormula P}
    (h : IntFormula.G4OptionLT ((l : Multiset (IntFormula P)).erase φ, some C) (↑l, some C)) :
    G4ListLT (l.erase φ, C) (l, C) := by
  simpa only [G4ListLT, Multiset.coe_erase] using h

private lemma g4LT_cons1 {l : List (IntFormula P)} {A φ C : IntFormula P}
    (h : IntFormula.G4OptionLT (A ::ₘ (l : Multiset (IntFormula P)).erase φ, some C)
      (↑l, some C)) : G4ListLT (A :: l.erase φ, C) (l, C) := by
  simpa only [G4ListLT, ← Multiset.cons_coe, Multiset.coe_erase] using h

private lemma g4LT_cons2 {l : List (IntFormula P)} {A B φ C : IntFormula P}
    (h : IntFormula.G4OptionLT (A ::ₘ B ::ₘ (l : Multiset (IntFormula P)).erase φ, some C)
      (↑l, some C)) : G4ListLT (A :: B :: l.erase φ, C) (l, C) := by
  simpa only [G4ListLT, ← Multiset.cons_coe, Multiset.coe_erase] using h

private def g4ipDecideListAux :
    (x : List (IntFormula P) × IntFormula P) → (∀ y, G4ListLT y x → Bool) → Bool
  | (l, C), rec =>
    match findLeftRedexList l with
    | some (.bot _) => true
    | some (.and A B h) =>
      rec (A :: B :: l.erase (A.and B), C) (g4LT_cons2 (IntFormula.g4OptionLT_ctx_and (some C) h))
    | some (.or A B h) =>
      rec (A :: l.erase (A.or B), C) (g4LT_cons1 (IntFormula.g4OptionLT_ctx_or_left (some C) h)) &&
      rec (B :: l.erase (A.or B), C) (g4LT_cons1 (IntFormula.g4OptionLT_ctx_or_right (some C) h))
    | some (.impBot D h) =>
      rec (l.erase (IntFormula.bot.imp D), C)
        (g4LT_erase (IntFormula.g4OptionLT_ctx_impBot (some C) h))
    | some (.impVar p D _ hi) =>
      rec (D :: l.erase ((IntFormula.var p).imp D), C)
        (g4LT_cons1 (IntFormula.g4OptionLT_ctx_impVar (some C) hi))
    | some (.impAnd A B D h) =>
      rec ((A.imp (B.imp D)) :: l.erase ((A.and B).imp D), C)
        (g4LT_cons1 (IntFormula.g4OptionLT_ctx_impAnd (some C) h))
    | some (.impOr A B D h) =>
      rec ((A.imp D) :: (B.imp D) :: l.erase ((A.or B).imp D), C)
        (g4LT_cons2 (IntFormula.g4OptionLT_ctx_impOr (some C) h))
    | none =>
      match C with
      | .and C₁ C₂ =>
        rec (l, C₁) (IntFormula.g4OptionLT_and_left (l : Multiset (IntFormula P)) C₁ C₂) &&
        rec (l, C₂) (IntFormula.g4OptionLT_and_right (l : Multiset (IntFormula P)) C₁ C₂)
      | .imp C₁ C₂ => rec (C₁ :: l, C₂) (by
          simpa only [G4ListLT, ← Multiset.cons_coe] using
            IntFormula.g4OptionLT_impR (l : Multiset (IntFormula P)) C₁ C₂)
      | .var q => decide (IntFormula.var q ∈ l) || anyImpLImp l (.var q) rec l (fun _ h ↦ h)
      | .bot => anyImpLImp l .bot rec l (fun _ h ↦ h)
      | .or C₁ C₂ =>
        rec (l, C₁) (IntFormula.g4OptionLT_or_left (l : Multiset (IntFormula P)) C₁ C₂) ||
        rec (l, C₂) (IntFormula.g4OptionLT_or_right (l : Multiset (IntFormula P)) C₁ C₂) ||
        anyImpLImp l (C₁.or C₂) rec l (fun _ h ↦ h)

private def g4ipDecideList (l : List (IntFormula P)) (C : IntFormula P) : Bool :=
  g4ListLT_wf.fix (fun x rec ↦ g4ipDecideListAux x rec) (l, C)

private lemma g4ip_of_impLImp_mem {Γ : Multiset (IntFormula P)} {X Y D C : IntFormula P}
    (hmem : ((X.imp Y).imp D) ∈ Γ)
    (h1 : IntFormula.G4ip (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D)) Y)
    (h2 : IntFormula.G4ip (D ::ₘ Γ.erase ((X.imp Y).imp D)) C) : IntFormula.G4ip Γ C := by
  rw [← Multiset.cons_erase hmem]; exact .impLImp h1 h2

private lemma g4ip_irreducible_cases {Γ : Multiset (IntFormula P)} {C : IntFormula P}
    (hirr : IntFormula.IsG4Irreducible Γ) (h : IntFormula.G4ip Γ C)
    (hC : (∃ q, C = .var q) ∨ C = .bot ∨ (∃ A B : IntFormula P, C = A.or B)) :
    (∃ q, C = .var q ∧ IntFormula.var q ∈ Γ) ∨
    (∃ A B : IntFormula P, C = A.or B ∧ (IntFormula.G4ip Γ A ∨ IntFormula.G4ip Γ B)) ∨
    (∃ X Y D : IntFormula P, ((X.imp Y).imp D) ∈ Γ ∧
      IntFormula.G4ip (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D)) Y ∧
      IntFormula.G4ip (D ::ₘ Γ.erase ((X.imp Y).imp D)) C) := by
  cases h with
  | ax p _ => exact Or.inl ⟨p, rfl, Multiset.mem_cons_self _ _⟩
  | botL _ _ => exact False.elim (hirr.false (.bot (Multiset.mem_cons_self _ _)))
  | andL _ => exact False.elim (hirr.false (.and _ _ (Multiset.mem_cons_self _ _)))
  | orL _ _ => exact False.elim (hirr.false (.or _ _ (Multiset.mem_cons_self _ _)))
  | impLBot _ => exact False.elim (hirr.false (.impBot _ (Multiset.mem_cons_self _ _)))
  | impLVar _ => exact False.elim (hirr.false (.impVar _ _ (Multiset.mem_cons_self _ _)
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
  | impLAnd _ => exact False.elim (hirr.false (.impAnd _ _ _ (Multiset.mem_cons_self _ _)))
  | impLOr _ => exact False.elim (hirr.false (.impOr _ _ _ (Multiset.mem_cons_self _ _)))
  | andR _ _ | impR _ => rcases hC with ⟨_, hc⟩ | hc | ⟨_, _, hc⟩ <;> cases hc
  | orR1 hA => exact Or.inr (Or.inl ⟨_, _, rfl, Or.inl hA⟩)
  | orR2 hB => exact Or.inr (Or.inl ⟨_, _, rfl, Or.inr hB⟩)
  | @impLImp _ X Y D _ h1 h2 =>
    exact Or.inr (Or.inr ⟨X, Y, D, Multiset.mem_cons_self _ _,
      by simpa [Multiset.erase_cons_head] using h1,
      by simpa [Multiset.erase_cons_head] using h2⟩)

private lemma g4ipDecideList_eq (l : List (IntFormula P)) (C : IntFormula P) :
    g4ipDecideList l C = g4ipDecideListAux (l, C) (fun y _ ↦ g4ipDecideList y.1 y.2) :=
  WellFounded.fix_eq g4ListLT_wf (fun y rec ↦ g4ipDecideListAux y rec) (l, C)

private lemma g4ipDecideList_eq_true_iff (l : List (IntFormula P)) (C : IntFormula P) :
    g4ipDecideList l C = true ↔ IntFormula.G4ip (l : Multiset (IntFormula P)) C := by
  suffices h : ∀ x : List (IntFormula P) × IntFormula P,
      g4ipDecideList x.1 x.2 = true ↔ IntFormula.G4ip (x.1 : Multiset (IntFormula P)) x.2 from
    h (l, C)
  intro x
  refine g4ListLT_wf.induction
    (C := fun y ↦ g4ipDecideList y.1 y.2 = true ↔
      IntFormula.G4ip (y.1 : Multiset (IntFormula P)) y.2) x fun ⟨l, C⟩ ih ↦ ?_
  rw [g4ipDecideList_eq]; dsimp only [g4ipDecideListAux]
  cases hred : findLeftRedexList l with
  | some r =>
    cases r with
    | bot hbot => simp only [true_iff]; rw [← Multiset.cons_erase hbot]; exact .botL _ _
    | and A B hab =>
      dsimp only
      refine (ih _ (g4LT_cons2 (IntFormula.g4OptionLT_ctx_and (some C) hab))).trans ?_
      simp only [← Multiset.cons_coe, ← Multiset.coe_erase, IntFormula.g4ip_iff_intProvable]
      exact ⟨IntFormula.provable_of_multiset_andL hab, g4ip_iff_replace_left
        (IntProvable.and_intro (.hyp (by simp)) (.hyp (by simp)))
        (fun _ hθ hne ↦ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          ((Multiset.mem_erase_of_ne hne).mpr hθ)))⟩
    | or A B hab =>
      dsimp only; rw [Bool.and_eq_true]
      refine (and_congr (ih _ (g4LT_cons1 (IntFormula.g4OptionLT_ctx_or_left (some C) hab)))
        (ih _ (g4LT_cons1 (IntFormula.g4OptionLT_ctx_or_right (some C) hab)))).trans ?_
      simp only [← Multiset.cons_coe, ← Multiset.coe_erase, IntFormula.g4ip_iff_intProvable]
      exact ⟨fun ⟨h1, h2⟩ ↦ IntFormula.provable_of_multiset_orL hab h1 h2, fun hp ↦
        ⟨g4ip_iff_replace_left (.mp (.axD1 _ _) (.hyp (by simp)))
          (fun _ hθ hne ↦ Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hne).mpr hθ)) hp,
         g4ip_iff_replace_left (.mp (.axD2 _ _) (.hyp (by simp)))
          (fun _ hθ hne ↦ Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hne).mpr hθ)) hp⟩⟩
    | impBot D hd =>
      dsimp only
      refine (ih _ (g4LT_erase (IntFormula.g4OptionLT_ctx_impBot (some C) hd))).trans ?_
      simp only [← Multiset.coe_erase, IntFormula.g4ip_iff_intProvable]
      exact ⟨fun h1 ↦ h1.mono fun _ hm ↦
          IntFormula.mem_multisetTheory_iff.mpr (Multiset.mem_of_mem_erase hm),
        g4ip_iff_replace_left (.axEFQ D) (fun _ hθ hne ↦ (Multiset.mem_erase_of_ne hne).mpr hθ)⟩
    | impVar p D hp hi =>
      dsimp only
      refine (ih _ (g4LT_cons1 (IntFormula.g4OptionLT_ctx_impVar (some C) hi))).trans ?_
      simp only [← Multiset.cons_coe, ← Multiset.coe_erase, IntFormula.g4ip_iff_intProvable]
      refine ⟨fun h1 ↦ h1.of_forall_provable fun θ hθ ↦ ?_,
        g4ip_iff_replace_left (.mp (.axI1 D (.var p)) (.hyp (by simp)))
          (fun _ hθ hne ↦ Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hne).mpr hθ))⟩
      rw [IntFormula.mem_multisetTheory_iff, Multiset.mem_cons] at hθ
      exact hθ.elim (fun h ↦ h ▸ .mp (.hyp hi) (.hyp hp))
        (fun h ↦ .hyp (Multiset.mem_of_mem_erase h))
    | impAnd A B D hd =>
      dsimp only
      refine (ih _ (g4LT_cons1 (IntFormula.g4OptionLT_ctx_impAnd (some C) hd))).trans ?_
      simp only [← Multiset.cons_coe, ← Multiset.coe_erase, IntFormula.g4ip_iff_intProvable]
      exact ⟨IntFormula.provable_of_multiset_impLAnd hd, g4ip_iff_replace_left
        (IntProvable.and_imp_iff.mpr (.hyp (by simp)))
        (fun _ hθ hne ↦ Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hne).mpr hθ))⟩
    | impOr A B D hd =>
      dsimp only
      refine (ih _ (g4LT_cons2 (IntFormula.g4OptionLT_ctx_impOr (some C) hd))).trans ?_
      simp only [← Multiset.cons_coe, ← Multiset.coe_erase, IntFormula.g4ip_iff_intProvable]
      exact ⟨IntFormula.provable_of_multiset_impLOr hd, g4ip_iff_replace_left
        (IntProvable.or_imp_iff.mpr ⟨.hyp (by simp), .hyp (by simp)⟩)
        (fun _ hθ hne ↦ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          ((Multiset.mem_erase_of_ne hne).mpr hθ)))⟩
  | none =>
    have hirr := isG4Irreducible_of_findLeftRedexList_eq_none hred
    cases C with
    | and C₁ C₂ =>
      dsimp only
      rw [Bool.and_eq_true,
        ih (l, C₁) (IntFormula.g4OptionLT_and_left (l : Multiset (IntFormula P)) C₁ C₂),
        ih (l, C₂) (IntFormula.g4OptionLT_and_right (l : Multiset (IntFormula P)) C₁ C₂),
        IntFormula.g4ip_iff_intProvable, IntFormula.g4ip_iff_intProvable,
        IntFormula.g4ip_iff_intProvable]
      exact ⟨fun ⟨h1, h2⟩ ↦ IntProvable.and_intro h1 h2,
        fun h ↦ ⟨IntProvable.and_elim_left h, IntProvable.and_elim_right h⟩⟩
    | imp C₁ C₂ =>
      dsimp only
      rw [ih (C₁ :: l, C₂) (by simpa only [G4ListLT, ← Multiset.cons_coe] using
          IntFormula.g4OptionLT_impR (l : Multiset (IntFormula P)) C₁ C₂),
        IntFormula.g4ip_iff_intProvable, IntFormula.g4ip_iff_intProvable,
        ← Multiset.cons_coe, IntFormula.multisetTheory_cons, IntProvable.insert_iff]
    | var q =>
      dsimp only
      rw [Bool.or_eq_true, decide_eq_true_eq,
        anyImpLImp_eq_true_iff l (.var q) _ (fun y hy ↦ ih y hy) l (fun _ h ↦ h)]
      refine ⟨?_, fun hp ↦ ?_⟩
      · rintro (hq | ⟨_, _, _, hmem, h1, h2⟩)
        · rw [← Multiset.cons_erase (Multiset.mem_coe.mpr hq)]; exact .ax q _
        · exact g4ip_of_impLImp_mem (Multiset.mem_coe.mpr hmem) h1 h2
      · rcases g4ip_irreducible_cases hirr hp (Or.inl ⟨q, rfl⟩) with
          ⟨_, hqeq, hmem⟩ | ⟨_, _, hc, _⟩ | ⟨X, Y, D, hmem, h1, h2⟩
        · cases hqeq; exact Or.inl (Multiset.mem_coe.mp hmem)
        · cases hc
        · exact Or.inr ⟨X, Y, D, Multiset.mem_coe.mp hmem, h1, h2⟩
    | bot =>
      dsimp only
      rw [anyImpLImp_eq_true_iff l .bot _ (fun y hy ↦ ih y hy) l (fun _ h ↦ h)]
      refine ⟨fun ⟨_, _, _, hm, h1, h2⟩ ↦ g4ip_of_impLImp_mem (Multiset.mem_coe.mpr hm) h1 h2,
        fun hp ↦ ?_⟩
      rcases g4ip_irreducible_cases hirr hp (Or.inr (Or.inl rfl)) with
        ⟨_, hc, _⟩ | ⟨_, _, hc, _⟩ | ⟨X, Y, D, hmem, h1, h2⟩
      · cases hc
      · cases hc
      · exact ⟨X, Y, D, Multiset.mem_coe.mp hmem, h1, h2⟩
    | or C₁ C₂ =>
      dsimp only
      rw [Bool.or_eq_true, Bool.or_eq_true,
        ih (l, C₁) (IntFormula.g4OptionLT_or_left (l : Multiset (IntFormula P)) C₁ C₂),
        ih (l, C₂) (IntFormula.g4OptionLT_or_right (l : Multiset (IntFormula P)) C₁ C₂),
        anyImpLImp_eq_true_iff l (C₁.or C₂) _ (fun y hy ↦ ih y hy) l (fun _ h ↦ h)]
      refine ⟨?_, fun hp ↦ ?_⟩
      · rintro ((h1 | h2) | ⟨_, _, _, hmem, h1, h2⟩)
        · exact .orR1 h1
        · exact .orR2 h2
        · exact g4ip_of_impLImp_mem (Multiset.mem_coe.mpr hmem) h1 h2
      · rcases g4ip_irreducible_cases hirr hp (Or.inr (Or.inr ⟨C₁, C₂, rfl⟩)) with
          ⟨_, hc, _⟩ | ⟨_, _, heq, hor⟩ | ⟨X, Y, D, hmem, h1, h2⟩
        · cases hc
        · cases heq; exact Or.inl hor
        · exact Or.inr ⟨X, Y, D, Multiset.mem_coe.mp hmem, h1, h2⟩

private lemma g4ipDecideList_perm {l₁ l₂ : List (IntFormula P)} (hperm : l₁.Perm l₂)
    (C : IntFormula P) : g4ipDecideList l₁ C = g4ipDecideList l₂ C := by
  have heq : (l₁ : Multiset (IntFormula P)) = (l₂ : Multiset (IntFormula P)) :=
    Multiset.coe_eq_coe.mpr hperm
  exact Bool.eq_iff_iff.mpr (by rw [g4ipDecideList_eq_true_iff, g4ipDecideList_eq_true_iff, heq])

/-- Genuinely computable (`noncomputable`-free) Dyckhoff `G4ip` decision procedure on multiset
contexts `Γ` and succedents `C`. -/
def g4ipDecide (Γ : Multiset (IntFormula P)) (C : IntFormula P) : Bool :=
  Quot.liftOn Γ (fun l ↦ g4ipDecideList l C) (fun _ _ h ↦ g4ipDecideList_perm h C)

/-- Soundness and completeness of `g4ipDecide` with respect to `IntFormula.G4ip`. -/
theorem g4ipDecide_eq_true_iff (Γ : Multiset (IntFormula P)) (C : IntFormula P) :
    g4ipDecide Γ C = true ↔ IntFormula.G4ip Γ C := by
  induction Γ using Quot.inductionOn with
  | h l => exact g4ipDecideList_eq_true_iff l C

/-- Genuinely computable boolean decision procedure `ipcDecide` for finite-context `IPC`. -/
def ipcDecide (Γ : Finset (IntFormula P)) (φ : IntFormula P) : Bool := g4ipDecide Γ.val φ

/-- Soundness and completeness of `ipcDecide` with respect to `IntProvable`. -/
theorem ipcDecide_eq_true_iff (Γ : Finset (IntFormula P)) (φ : IntFormula P) :
    ipcDecide Γ φ = true ↔ IntProvable (Γ : Set (IntFormula P)) φ := by
  rw [ipcDecide, g4ipDecide_eq_true_iff, IntFormula.g4ip_iff_intProvable]
  have hset : IntFormula.multisetTheory Γ.val = (Γ : Set (IntFormula P)) := by ext; rfl
  rw [hset]

/-- Computable decidability of intuitionistic provability from any finite context `Γ`. -/
def ipcDecidableProvability (Γ : Finset (IntFormula P)) (φ : IntFormula P) :
    Decidable (IntProvable (Γ : Set (IntFormula P)) φ) :=
  decidable_of_iff (ipcDecide Γ φ = true) (ipcDecide_eq_true_iff Γ φ)

/-- Boolean agreement of `ipcDecidableProvability` with `ipcDecide`. -/
@[simp, grind =] theorem decide_ipcDecidableProvability (Γ : Finset (IntFormula P))
    (φ : IntFormula P) :
    @decide (IntProvable (Γ : Set (IntFormula P)) φ) (ipcDecidableProvability Γ φ) =
      ipcDecide Γ φ := by
  cases h : ipcDecide Γ φ
  · have hnp : ¬ IntProvable (Γ : Set (IntFormula P)) φ := fun hp ↦ by
      have ht := (ipcDecide_eq_true_iff Γ φ).mpr hp; simp [h] at ht
    let _inst := ipcDecidableProvability Γ φ; simp [hnp]
  · have hp : IntProvable (Γ : Set (IntFormula P)) φ := (ipcDecide_eq_true_iff Γ φ).mp h
    let _inst := ipcDecidableProvability Γ φ; simp [hp]

/-- Computable decidability of empty-context intuitionistic provability `∅ ⊢_IPC φ`. -/
def ipcDecidableEmptyProvability (φ : IntFormula P) :
    Decidable (IntProvable (∅ : Set (IntFormula P)) φ) :=
  decidable_of_iff (ipcDecide ∅ φ = true) (by
    simpa only [Finset.coe_empty] using ipcDecide_eq_true_iff (∅ : Finset (IntFormula P)) φ)

/-- Boolean agreement of `ipcDecidableEmptyProvability` with `ipcDecide ∅`. -/
@[simp, grind =] theorem decide_ipcDecidableEmptyProvability (φ : IntFormula P) :
    @decide (IntProvable (∅ : Set (IntFormula P)) φ) (ipcDecidableEmptyProvability φ) =
      ipcDecide ∅ φ := by
  cases h : ipcDecide (∅ : Finset (IntFormula P)) φ
  · have hnp : ¬ IntProvable (∅ : Set (IntFormula P)) φ := fun hp ↦ by
      have ht := (ipcDecide_eq_true_iff (∅ : Finset (IntFormula P)) φ).mpr (by simpa using hp)
      simp [h] at ht
    let _inst := ipcDecidableEmptyProvability φ; simp [hnp]
  · have hp : IntProvable (∅ : Set (IntFormula P)) φ := by
      simpa only [Finset.coe_empty] using
        (ipcDecide_eq_true_iff (∅ : Finset (IntFormula P)) φ).mp h
    let _inst := ipcDecidableEmptyProvability φ; simp [hp]

end ComputableG4ip

/-! ### Section 4: Gödel–Dugundji Theorem (No Finite Characteristic Matrix for `IPC`) -/
/-- An arbitrary propositional logical matrix `(M, D, ⊥, ∧, ∨, →)` in the signature of `IntFormula`,
with no algebraic axioms assumed on the operations or designated truth set. -/
@[ext]
structure LogicalMatrix (M : Type u) where
  /-- Designated truth values. -/
  designated : Set M
  /-- Interpretation of `⊥`. -/
  botVal : M
  /-- Interpretation of `∧`. -/
  andOp : M → M → M
  /-- Interpretation of `∨`. -/
  orOp : M → M → M
  /-- Interpretation of `→`. -/
  impOp : M → M → M

namespace LogicalMatrix
variable {M : Type u} {P : Type v} {Q : Type w}
/-- Homomorphic evaluation of an intuitionistic formula in a `LogicalMatrix M`. -/
@[expose] def eval (𝓜 : LogicalMatrix M) (v : P → M) : IntFormula P → M
  | .var p => v p
  | .bot => 𝓜.botVal
  | .and φ ψ => 𝓜.andOp (𝓜.eval v φ) (𝓜.eval v ψ)
  | .or φ ψ => 𝓜.orOp (𝓜.eval v φ) (𝓜.eval v ψ)
  | .imp φ ψ => 𝓜.impOp (𝓜.eval v φ) (𝓜.eval v ψ)

/-- Variable evaluation clause in a logical matrix. -/
@[simp, grind =] lemma eval_var (𝓜 : LogicalMatrix M) (v : P → M) (p : P) :
    𝓜.eval v (.var p) = v p := rfl

/-- Falsum evaluation clause in a logical matrix. -/
@[simp, grind =] lemma eval_bot (𝓜 : LogicalMatrix M) (v : P → M) :
    𝓜.eval v .bot = 𝓜.botVal := rfl

/-- Conjunction evaluation clause in a logical matrix. -/
@[simp, grind =] lemma eval_and (𝓜 : LogicalMatrix M) (v : P → M) (φ ψ : IntFormula P) :
    𝓜.eval v (φ.and ψ) = 𝓜.andOp (𝓜.eval v φ) (𝓜.eval v ψ) := rfl

/-- Disjunction evaluation clause in a logical matrix. -/
@[simp, grind =] lemma eval_or (𝓜 : LogicalMatrix M) (v : P → M) (φ ψ : IntFormula P) :
    𝓜.eval v (φ.or ψ) = 𝓜.orOp (𝓜.eval v φ) (𝓜.eval v ψ) := rfl

/-- Implication evaluation clause in a logical matrix. -/
@[simp, grind =] lemma eval_imp (𝓜 : LogicalMatrix M) (v : P → M) (φ ψ : IntFormula P) :
    𝓜.eval v (φ.imp ψ) = 𝓜.impOp (𝓜.eval v φ) (𝓜.eval v ψ) := rfl

/-- Substitution law for evaluation in any logical matrix `𝓜`. -/
theorem eval_bind (𝓜 : LogicalMatrix M) (v : Q → M) (σ : P → IntFormula Q) (φ : IntFormula P) :
    𝓜.eval v (φ.bind σ) = 𝓜.eval (fun p ↦ 𝓜.eval v (σ p)) φ := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Matrix validity: `φ` evaluates to a designated element under every valuation `v : P → M`. -/
@[expose] def Valid (𝓜 : LogicalMatrix M) (φ : IntFormula P) : Prop :=
  ∀ v : P → M, 𝓜.eval v φ ∈ 𝓜.designated

/-- Characterization of `LogicalMatrix.Valid`. -/
@[simp, grind =] theorem valid_iff (𝓜 : LogicalMatrix M) (φ : IntFormula P) :
    𝓜.Valid φ ↔ ∀ v : P → M, 𝓜.eval v φ ∈ 𝓜.designated := Iff.rfl

/-- Canonical logical matrix associated to a Heyting algebra `H`, with designated set `{⊤}`. -/
@[expose] def ofHeytingAlgebra (H : Type u) [HeytingAlgebra H] : LogicalMatrix H where
  designated := ({⊤} : Set H)
  botVal := (⊥ : H)
  andOp := (· ⊓ ·)
  orOp := (· ⊔ ·)
  impOp := (· ⇨ ·)

/-- Evaluation in `LogicalMatrix.ofHeytingAlgebra H` coincides with `IntFormula.eval`. -/
@[simp, grind =] theorem eval_ofHeytingAlgebra {H : Type u} [HeytingAlgebra H] (v : P → H)
    (φ : IntFormula P) : (ofHeytingAlgebra H).eval v φ = φ.eval v := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => rw [eval_and, IntFormula.eval_and, ih₁, ih₂]; rfl
  | or _ _ ih₁ ih₂ => rw [eval_or, IntFormula.eval_or, ih₁, ih₂]; rfl
  | imp _ _ ih₁ ih₂ => rw [eval_imp, IntFormula.eval_imp, ih₁, ih₂]; rfl

/-- Designated truth set of `LogicalMatrix.ofHeytingAlgebra H`. -/
@[simp, grind =] theorem designated_ofHeytingAlgebra {H : Type u} [HeytingAlgebra H] :
    (ofHeytingAlgebra H).designated = {⊤} := rfl

/-- Validity in `LogicalMatrix.ofHeytingAlgebra H` coincides with `∀ v, φ.eval v = ⊤`. -/
theorem valid_ofHeytingAlgebra_iff {H : Type u} [HeytingAlgebra H]
    (φ : IntFormula P) : (ofHeytingAlgebra H).Valid φ ↔ ∀ v : P → H, φ.eval v = ⊤ := by
  simp only [valid_iff, eval_ofHeytingAlgebra, designated_ofHeytingAlgebra, Set.mem_singleton_iff]
end LogicalMatrix
/-- Inner disjunction layer `⋁_{i < m} (p_i ↔ p_k)` for the Gödel–Dugundji formula. -/
@[expose] def godelDugundjiLayer : ℕ → ℕ → IntFormula ℕ
  | 0, _ => .bot
  | i + 1, k => ((IntFormula.var i).biimp (.var k)).or (godelDugundjiLayer i k)

/-- Gödel–Dugundji formula `⋁_{0 ≤ i < j ≤ n} (p_i ↔ p_j)` on `n + 1` variables. -/
@[expose] def godelDugundjiFormula : ℕ → IntFormula ℕ
  | 0 => .bot
  | n + 1 => (godelDugundjiLayer (n + 1) (n + 1)).or (godelDugundjiFormula n)

private lemma intProvable_layer_bind_eq {i m j : ℕ} (him : i < m) (hij : i ≠ j) :
    IntProvable (∅ : Set (IntFormula ℕ))
      ((godelDugundjiLayer m j).bind (fun k ↦ if k = j then .var i else .var k)) := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero i him)
  | succ m ih =>
    simp only [godelDugundjiLayer, IntFormula.bind_or]
    rcases Nat.lt_succ_iff_lt_or_eq.mp him with hlt | rfl
    · exact .mp (.axD2 _ _) (ih hlt)
    · refine .mp (.axD1 _ _) ?_
      simp only [IntFormula.biimp_def, IntFormula.bind_and, IntFormula.bind_imp,
        IntFormula.bind_var, hij, ↓reduceIte]
      exact IntProvable.and_intro (IntProvable.imp_refl _) (IntProvable.imp_refl _)

/-- Under the substitution identifying `p_j` with `p_i` (`i < j ≤ n`), `godelDugundjiFormula n`
is intuitionistically provable. -/
theorem intProvable_godelDugundjiFormula_bind_eq {i j n : ℕ} (hij : i < j) (hjn : j ≤ n) :
    IntProvable (∅ : Set (IntFormula ℕ))
      ((godelDugundjiFormula n).bind (fun k ↦ if k = j then .var i else .var k)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [godelDugundjiFormula, IntFormula.bind_or]
    rcases Nat.le_iff_lt_or_eq.mp hjn with hlt | rfl
    · exact .mp (.axD2 _ _) (ih (Nat.le_of_lt_succ hlt))
    · exact .mp (.axD1 _ _) (intProvable_layer_bind_eq hij (Nat.ne_of_lt hij))

/-- Dugundji's pigeonhole validity lemma: any IPC-sound logical matrix on a finite carrier `M` of
cardinality `≤ n` validates `godelDugundjiFormula n`. -/
theorem godelDugundjiFormula_valid_of_card_le {M : Type u} [Fintype M] (𝓜 : LogicalMatrix M)
    (hsound : ∀ φ : IntFormula ℕ, IntProvable (∅ : Set (IntFormula ℕ)) φ → 𝓜.Valid φ)
    {n : ℕ} (hcard : Fintype.card M ≤ n) : 𝓜.Valid (godelDugundjiFormula n) := by
  intro v
  have hlt : Fintype.card M < Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_fin]; exact Nat.lt_succ_of_le hcard
  obtain ⟨a, b, hab, hval⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) ↦ v k.1) hlt
  obtain ⟨i, j, hij, hjn, hvij⟩ : ∃ i j, i < j ∧ j ≤ n ∧ v i = v j :=
    (lt_or_gt_of_ne (fun h ↦ hab (Fin.ext h))).elim
      (fun h ↦ ⟨a.1, b.1, h, Nat.le_of_lt_succ b.2, hval⟩)
      (fun h ↦ ⟨b.1, a.1, h, Nat.le_of_lt_succ a.2, hval.symm⟩)
  let σ : ℕ → IntFormula ℕ := fun k ↦ if k = j then .var i else .var k
  have hdes := hsound _ (intProvable_godelDugundjiFormula_bind_eq hij hjn) v
  rw [LogicalMatrix.eval_bind] at hdes
  have hfn : (fun k ↦ 𝓜.eval v (σ k)) = v := by
    funext k; dsimp only [σ]; split_ifs with hk
    · subst hk; exact hvij
    · rfl
  rwa [hfn] at hdes

private def chainValuation (n : ℕ) : ℕ → UpperSet (Fin (n + 1)) :=
  fun k ↦ ⟨{w : Fin (n + 1) | k ≤ w.1}, fun _ _ hle hk ↦ Nat.le_trans hk hle⟩

private lemma not_forces_layer_chain (n m j : ℕ) (hmj : m ≤ j) (hjn : j ≤ n) :
    ¬ IntFormula.Forces (chainValuation n) ⟨0, Nat.zero_lt_succ n⟩ (godelDugundjiLayer m j) := by
  induction m with
  | zero => simp [godelDugundjiLayer]
  | succ m ih =>
    rintro (hbi | hrest)
    · let u : Fin (n + 1) := ⟨m, by omega⟩
      have h0u : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≤ u := Nat.zero_le m
      have hjm : j ≤ m :=
        ((IntFormula.forces_biimp (chainValuation n) _ _ _).mp hbi h0u).mp (Nat.le_refl m)
      omega
    · exact ih (Nat.le_of_succ_le hmj) hrest

private lemma not_forces_godelDugundji_chain (n k : ℕ) (hkn : k ≤ n) :
    ¬ IntFormula.Forces (chainValuation n) ⟨0, Nat.zero_lt_succ n⟩ (godelDugundjiFormula k) := by
  induction k with
  | zero => simp [godelDugundjiFormula]
  | succ k ih =>
    rintro (hlayer | hrest)
    · exact not_forces_layer_chain n (k + 1) (k + 1) le_rfl hkn hlayer
    · exact ih (Nat.le_of_succ_le hkn) hrest

/-- Every Gödel–Dugundji formula `godelDugundjiFormula n` is unprovable in `IPC`, refuted on the
linear Kripke chain `Fin (n + 1)`. -/
theorem not_intProvable_godelDugundjiFormula (n : ℕ) :
    ¬ IntProvable (∅ : Set (IntFormula ℕ)) (godelDugundjiFormula n) := fun hprov ↦
  not_forces_godelDugundji_chain n n le_rfl
    (hprov.forces_of_forall_forces (W := Fin (n + 1)) (V := chainValuation n)
      (w₀ := ⟨0, Nat.zero_lt_succ n⟩) fun _ h ↦ False.elim h)

/-- **Gödel–Dugundji theorem (arbitrary finite logical matrices)**: no finite carrier `M` equipped
with any designated subset and arbitrary operations for `⊥, ∧, ∨, →` characterizes `IPC`. -/
theorem godelDugundji_noFiniteCharacteristicMatrix {M : Type u} [Finite M]
    (𝓜 : LogicalMatrix M) :
    ¬ (∀ φ : IntFormula ℕ, IntProvable (∅ : Set (IntFormula ℕ)) φ ↔ 𝓜.Valid φ) := by
  have : Fintype M := Fintype.ofFinite M; intro hchar
  exact not_intProvable_godelDugundjiFormula (Fintype.card M)
    ((hchar _).mpr (godelDugundjiFormula_valid_of_card_le 𝓜 (fun φ h ↦ (hchar φ).mp h) le_rfl))

/-- **Gödel's theorem (finite Heyting algebras)**: for every finite Heyting algebra `H`, there is
a formula valid in `H` that is not intuitionistically provable; hence no finite Heyting algebra
characterizes `IPC`. -/
theorem godelDugundji_noFiniteHeytingAlgebra {H : Type u} [HeytingAlgebra H] [Finite H] :
    (∃ φ : IntFormula ℕ, (∀ v : ℕ → H, φ.eval v = ⊤) ∧
      ¬ IntProvable (∅ : Set (IntFormula ℕ)) φ) ∧
      ¬ (∀ φ : IntFormula ℕ, IntProvable (∅ : Set (IntFormula ℕ)) φ ↔
        ∀ v : ℕ → H, φ.eval v = ⊤) := by
  have : Fintype H := Fintype.ofFinite H
  have hvalid : ∀ v : ℕ → H, (godelDugundjiFormula (Fintype.card H)).eval v = ⊤ := by
    rw [← LogicalMatrix.valid_ofHeytingAlgebra_iff]
    exact godelDugundjiFormula_valid_of_card_le (LogicalMatrix.ofHeytingAlgebra H)
      (fun φ h ↦ (LogicalMatrix.valid_ofHeytingAlgebra_iff φ).mpr
        (fun v ↦ h.eval_eq_top (IntFormula.modelsTheory_empty v))) le_rfl
  exact ⟨⟨godelDugundjiFormula (Fintype.card H), hvalid,
    not_intProvable_godelDugundjiFormula (Fintype.card H)⟩, fun hchar ↦
    godelDugundji_noFiniteCharacteristicMatrix (LogicalMatrix.ofHeytingAlgebra H)
      (fun φ ↦ (hchar φ).trans (LogicalMatrix.valid_ofHeytingAlgebra_iff φ).symm)⟩

/-! ### Section 5: Aczel Cone Gluing and the Harrop / Pure Disjunction Property -/
/-- Harrop Disjunction Property via Aczel cone gluing (`Order.AczelCone`). -/
theorem ipc_harropGluing_disjunctionProperty {P : Type u} {Γ : Set (IntFormula P)}
    (hΓ : ∀ θ ∈ Γ, θ.IsHarrop) {φ ψ : IntFormula P} :
    IntProvable Γ (φ.or ψ) ↔ IntProvable Γ φ ∨ IntProvable Γ ψ :=
  IntProvable.or_iff_of_forall_isHarrop hΓ

/-- Pure Disjunction Property of `IPC`. -/
theorem ipc_disjunctionProperty {P : Type u} {φ ψ : IntFormula P} :
    IntProvable (∅ : Set (IntFormula P)) (φ.or ψ) ↔
      IntProvable (∅ : Set (IntFormula P)) φ ∨ IntProvable (∅ : Set (IntFormula P)) ψ :=
  IntProvable.empty_or_iff

/-- Non-Harrop counterexample to the relative Disjunction Property in `IPC`. -/
theorem ipc_nonHarrop_disjunction_counterexample {P : Type u} (p : P) :
    IntProvable {((IntFormula.var p).or (IntFormula.var p).neg)}
        ((IntFormula.var p).or (IntFormula.var p).neg) ∧
      ¬ IntProvable {((IntFormula.var p).or (IntFormula.var p).neg)} (.var p) ∧
      ¬ IntProvable {((IntFormula.var p).or (IntFormula.var p).neg)} (IntFormula.var p).neg :=
  (IntProvable.non_harrop_disjunction_counterexample p).2

/-- Failure of the Disjunction Property in classical propositional logic `CPC`. -/
theorem cpc_disjunction_counterexample {P : Type u} (p : P) :
    ClassicIntProvable (∅ : Set (IntFormula P)) ((IntFormula.var p).or (IntFormula.var p).neg) ∧
      ¬ ClassicIntProvable (∅ : Set (IntFormula P)) (.var p) ∧
      ¬ ClassicIntProvable (∅ : Set (IntFormula P)) (IntFormula.var p).neg :=
  ClassicIntProvable.disjunction_property_counterexample p

/-! ### Section 6: Gödel–Gentzen Negative Translation and Glivenko's Theorem -/
/-- Gödel–Gentzen negative translation conservativity (translated and untranslated contexts). -/
theorem godelGentzen_negativeTranslation_conservativity {P : Type u} {Γ : Set (IntFormula P)}
    {φ : IntFormula P} :
    (ClassicIntProvable Γ φ ↔ IntProvable (IntFormula.goedelGentzen '' Γ) φ.goedelGentzen) ∧
      (ClassicIntProvable Γ φ ↔ IntProvable Γ φ.goedelGentzen) :=
  ⟨ClassicIntProvable.iff_intProvable_goedelGentzen,
    ClassicIntProvable.iff_intProvable_goedelGentzen_of_context⟩

/-- Glivenko's double-negation theorem: `Γ ⊢_CPC φ ↔ Γ ⊢_IPC ¬¬φ`. -/
theorem glivenko_doubleNegation_theorem {P : Type u} {Γ : Set (IntFormula P)}
    {φ : IntFormula P} : ClassicIntProvable Γ φ ↔ IntProvable Γ φ.neg.neg :=
  ClassicIntProvable.iff_intProvable_neg_neg

/-- Double-negation stability of the Gödel–Gentzen translation in `IPC`. -/
theorem goedelGentzen_doubleNegation_stable {P : Type u} (Γ : Set (IntFormula P))
    (φ : IntFormula P) : IntProvable Γ (φ.goedelGentzen.neg.neg.imp φ.goedelGentzen) :=
  IntProvable.double_neg_goedelGentzen_imp Γ φ

/-- Concrete separation witness between `IPC` and `CPC` via Gödel–Gentzen and Glivenko. -/
theorem goedelGentzen_glivenko_separation_witness {P : Type u} [Nonempty P] :
    ∃ φ : IntFormula P, ¬ IntProvable (∅ : Set (IntFormula P)) φ ∧
      IntProvable (∅ : Set (IntFormula P)) φ.goedelGentzen ∧
      IntProvable (∅ : Set (IntFormula P)) φ.neg.neg := by
  obtain ⟨φ, hnot, hgg, _, hk⟩ := IntProvable.exists_goedelGentzen_sep_empty (P := P)
  exact ⟨φ, hnot, hgg, hk⟩

/-! ### Section 7: Non-Vacuity and Concrete Separation Witnesses -/
/-- Two-world linear Kripke frame on `Bool` (`false < true`) with `()` holding solely at `true`. -/
@[expose] def boolKripkeFrame : IntuitionisticKripkeFrame Unit Bool where
  val _ := ⟨{b : Bool | b = true}, fun a b hle hb ↦ by
    cases a <;> cases b <;> first | exact rfl | exact hb | exact absurd hle (by decide)⟩

/-- Non-vacuity and refutation witness for `IntuitionisticKripkeFrame`: `boolKripkeFrame` forces
`p` at `true` and refutes `p ∨ ¬p` at `false`. -/
theorem boolKripkeFrame_refutes_em :
    boolKripkeFrame.Forces true (.var ()) ∧
      ¬ boolKripkeFrame.Forces false ((IntFormula.var ()).or (IntFormula.var ()).neg) :=
  ⟨rfl, fun h ↦ h.elim Bool.false_ne_true (fun hnp ↦ hnp (by decide : false ≤ true) rfl)⟩

/-- Concrete Gödel–Dugundji separation witness at `n = 2` on `Bool` vs. `Fin 3`. -/
theorem godelDugundjiFormula_two_bool_valid_and_refuted :
    (∀ v : ℕ → Bool, (godelDugundjiFormula 2).eval v = ⊤) ∧
      ¬ IntProvable (∅ : Set (IntFormula ℕ)) (godelDugundjiFormula 2) := by
  refine ⟨?_, not_intProvable_godelDugundjiFormula 2⟩
  rw [← LogicalMatrix.valid_ofHeytingAlgebra_iff]
  exact godelDugundjiFormula_valid_of_card_le (LogicalMatrix.ofHeytingAlgebra Bool)
    (fun φ h ↦ (LogicalMatrix.valid_ofHeytingAlgebra_iff φ).mpr
      (fun v ↦ h.eval_eq_top (IntFormula.modelsTheory_empty v)))
    (by decide : Fintype.card Bool ≤ 2)

/-- Concrete computable decision witness certifying `∅ ⊢_IPC p₀ → p₀`. -/
theorem ipcDecide_id_witness :
    ipcDecide (∅ : Finset (IntFormula ℕ)) ((IntFormula.var 0).imp (.var 0)) = true ∧
      IntProvable (∅ : Set (IntFormula ℕ)) ((IntFormula.var 0).imp (.var 0)) := by
  have hprov := IntProvable.imp_refl (Γ := (∅ : Set (IntFormula ℕ))) (.var 0)
  exact ⟨(ipcDecide_eq_true_iff (∅ : Finset (IntFormula ℕ)) _).mpr (by simpa using hprov), hprov⟩

/-- Concrete computable decision witness certifying `∅ ⊬_IPC p₀ ∨ ¬p₀`. -/
theorem ipcDecide_not_em_witness :
    ipcDecide (∅ : Finset (IntFormula ℕ)) ((IntFormula.var 0).or (IntFormula.var 0).neg) = false ∧
      ¬ IntProvable (∅ : Set (IntFormula ℕ)) ((IntFormula.var 0).or (IntFormula.var 0).neg) := by
  have hnot := IntProvable.not_intProvable_empty_em (0 : ℕ)
  refine ⟨?_, hnot⟩
  cases h : ipcDecide (∅ : Finset (IntFormula ℕ)) ((IntFormula.var 0).or (IntFormula.var 0).neg)
  · rfl
  · exact False.elim (hnot (by simpa using (ipcDecide_eq_true_iff ∅ _).mp h))

end Logic.KripkeTemporalTeam
end
