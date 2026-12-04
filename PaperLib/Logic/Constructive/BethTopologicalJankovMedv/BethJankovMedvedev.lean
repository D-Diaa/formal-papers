module

public import PaperLib.Logic.Intuitionistic.HereThere
public import PaperLib.Logic.ProofTheory.BaseExtension.BethFrame
public import PaperLib.Computability.TuringDegree.Medvedev

import PaperLib.Computability.TuringDegree.SingleOracle.Substitution
import PaperLib.Order.Heyting.Term
import TauCeti.Computability.SingleOracle.Recursion
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Computability.RecursiveIn
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.UpperLower.Principal
import Mathlib.Tactic.FinCases

/-!
# Beth Tree-Bar Semantics, Jankov–de Jongh Splitting, Intermediate Logics, and Medvedev's Lattice

This module develops four pillars under standard Lean axioms:
1. **Beth semantics & Kripke–Beth translation**: `BethForces`, `BethHeytingAlg`, `StutterTree`,
   `stutterRayFlag`, and `bethSemantics_barCovering_intuitionisticCompl`.
2. **Jankov–de Jongh splitting**: `jankovFormula`, `not_heytingValid_jankovFormula_iff`, and
   `jankovDeJongh_splittingFormula_subframeRefute`.
3. **Intermediate logics `KC`, `LC`, `BD_n`**: `kcLogic`, `lcLogic`, `bdFormula`, `bdLogic`,
   `kripkeValidOn_bdFormula_iff`, and `dummettLC_smetanichKC_jankovFrame_witness`.
4. **Medvedev's lattice `𝔐`**: `MedvedevDegree`, `massDisjUnion`, `massJoin`, `massDiff`,
   `CoheytingAlgebra MedvedevDegree`, and `medvedevMassProblem_brouwerianDistLattice`. -/

public section
universe u v
namespace Logic.LindstromFaginJankov
open Order (ForkPoset PFilter)
open PaperLib.Order (bethClosure self_imp_bethClosure)
open OrderDual (ofDual toDual)

/-! ### Section 1: Beth Tree-Bar Semantics, Nucleus Algebra, and Stutter-Tree Translation -/
section BethSemantics
variable {P : Type u}

/-- Beth tree-bar forcing `BethForces V w φ` on a partial order `W` with atomic assignment
`V : P → Set W`, using `PaperLib.Order.bethClosure` at atoms (over upward closure) and
disjunctions. -/
@[expose] def BethForces {W : Type v} [PartialOrder W] (V : P → Set W) (w : W) :
    IntFormula P → Prop
  | .var p => bethClosure (fun u ↦ ∃ x ≤ u, x ∈ V p) w
  | .bot => False
  | .and φ ψ => BethForces V w φ ∧ BethForces V w ψ
  | .or φ ψ => bethClosure (fun u ↦ BethForces V u φ ∨ BethForces V u ψ) w
  | .imp φ ψ => ∀ u : W, w ≤ u → BethForces V u φ → BethForces V u ψ
@[simp] lemma bethForces_var {W : Type v} [PartialOrder W] (V : P → Set W) (w : W) (p : P) :
    BethForces V w (.var p) ↔ bethClosure (fun u ↦ ∃ x ≤ u, x ∈ V p) w := Iff.rfl
@[simp] lemma bethForces_bot {W : Type v} [PartialOrder W] (V : P → Set W) (w : W) :
    BethForces V w .bot ↔ False := Iff.rfl
@[simp] lemma bethForces_and {W : Type v} [PartialOrder W] (V : P → Set W) (w : W)
    (φ ψ : IntFormula P) : BethForces V w (φ.and ψ) ↔ BethForces V w φ ∧ BethForces V w ψ :=
  Iff.rfl
@[simp] lemma bethForces_or {W : Type v} [PartialOrder W] (V : P → Set W) (w : W)
    (φ ψ : IntFormula P) : BethForces V w (φ.or ψ) ↔
      bethClosure (fun u ↦ BethForces V u φ ∨ BethForces V u ψ) w := Iff.rfl
@[simp] lemma bethForces_imp {W : Type v} [PartialOrder W] (V : P → Set W) (w : W)
    (φ ψ : IntFormula P) :
    BethForces V w (φ.imp ψ) ↔ ∀ u : W, w ≤ u → BethForces V u φ → BethForces V u ψ := Iff.rfl
/-- For an upper-set valuation `V p`, atomic Beth forcing is
`PaperLib.Order.bethClosure (· ∈ V p)`. -/
theorem bethForces_var_of_isUpperSet {W : Type v} [PartialOrder W] {V : P → Set W} {p : P}
    (hU : IsUpperSet (V p)) (w : W) :
    BethForces V w (.var p) ↔ bethClosure (fun u ↦ u ∈ V p) w := by
  simp [show (fun u ↦ ∃ x ≤ u, x ∈ V p) = (· ∈ V p) from
    funext fun _ ↦ propext ⟨fun ⟨_, h, hx⟩ ↦ hU h hx, fun hu ↦ ⟨_, le_rfl, hu⟩⟩]
/-- Beth model validity: `φ` is Beth-forced at every world under `V`. -/
@[expose] def BethValidIn {W : Type v} [PartialOrder W] (V : P → Set W) (φ : IntFormula P) :
    Prop := ∀ w : W, BethForces V w φ
lemma bethValidIn_def {W : Type v} [PartialOrder W] (V : P → Set W) (φ : IntFormula P) :
    BethValidIn V φ = ∀ w : W, BethForces V w φ := rfl
@[simp] lemma bethValidIn_iff {W : Type v} [PartialOrder W] {V : P → Set W} {φ : IntFormula P} :
    BethValidIn V φ ↔ ∀ w : W, BethForces V w φ := Iff.rfl
/-- Beth frame validity on a partial order `W`. -/
@[expose] def BethValidOn (W : Type v) [PartialOrder W] (φ : IntFormula P) : Prop :=
  ∀ V : P → Set W, BethValidIn V φ
lemma bethValidOn_def (W : Type v) [PartialOrder W] (φ : IntFormula P) :
    BethValidOn W φ = ∀ V : P → Set W, BethValidIn V φ := rfl
@[simp] lemma bethValidOn_iff {W : Type v} [PartialOrder W] {φ : IntFormula P} :
    BethValidOn W φ ↔ ∀ V : P → Set W, BethValidIn V φ := Iff.rfl
/-- Semantic Beth consequence across all partially ordered frames in universe `u`. -/
@[expose] def BethEntails (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  ∀ (W : Type u) [PartialOrder W] (V : P → Set W), (∀ ψ ∈ Γ, BethValidIn V ψ) → BethValidIn V φ
lemma bethEntails_def (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    BethEntails Γ φ = ∀ (W : Type u) [PartialOrder W] (V : P → Set W),
      (∀ ψ ∈ Γ, BethValidIn V ψ) → BethValidIn V φ := rfl
@[simp] lemma bethEntails_iff {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    BethEntails Γ φ ↔ ∀ (W : Type u) [PartialOrder W] (V : P → Set W),
      (∀ ψ ∈ Γ, BethValidIn V ψ) → BethValidIn V φ := Iff.rfl
/-- Idempotency of Beth bar closure on any partial order. -/
theorem bethClosure_idem {W : Type v} [PartialOrder W] {Q : W → Prop} {w : W}
    (h : bethClosure (bethClosure Q) w) : bethClosure Q w :=
  fun α hwα ↦ let ⟨_, hxα, hx⟩ := h α hwα; hx α hxα
/-- No world satisfies the Beth bar closure of `False`. -/
theorem not_bethClosure_false {W : Type v} [PartialOrder W] (w : W) :
    ¬ bethClosure (fun _ : W ↦ False) w := fun h ↦
  let ⟨α, hα⟩ := ((Set.subsingleton_singleton (a := w)).isChain (r := (· ≤ ·))).exists_subset_flag
  let ⟨_, _, hb⟩ := h α (hα rfl); hb
/-- Heredity (monotonicity) of `BethForces` on arbitrary partial orders. -/
theorem BethForces.mono {W : Type v} [PartialOrder W] {V : P → Set W} {w u : W} (hwu : w ≤ u)
    {φ : IntFormula P} (h : BethForces V w φ) : BethForces V u φ := by
  induction φ generalizing w u with
  | var _ => exact bethClosure.mono (fun _ _ l ⟨x, hx, p⟩ ↦ ⟨x, hx.trans l, p⟩) hwu h
  | bot => exact h | and _ _ i1 i2 => exact ⟨i1 hwu h.1, i2 hwu h.2⟩
  | or _ _ i1 i2 => exact bethClosure.mono (fun _ _ l x ↦
      x.elim (fun a ↦ Or.inl (i1 l a)) (fun b ↦ Or.inr (i2 l b))) hwu h
  | imp _ _ _ _ => exact fun z hz hφ ↦ h z (hwu.trans hz) hφ
/-- Bar-covering closure: `BethForces V · φ` is fixed by `PaperLib.Order.bethClosure` on any poset
`W`. -/
theorem bethClosure_bethForces_iff {W : Type v} [PartialOrder W] (V : P → Set W) (w : W)
    (φ : IntFormula P) : bethClosure (fun u ↦ BethForces V u φ) w ↔ BethForces V w φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ self_imp_bethClosure h⟩
  induction φ generalizing w with
  | var _ => exact bethClosure_idem h | bot => exact (not_bethClosure_false w h).elim
  | and _ _ ihφ ihψ => exact ⟨ihφ w fun α hw ↦ let ⟨u, hu, h1, _⟩ := h α hw; ⟨u, hu, h1⟩,
      ihψ w fun α hw ↦ let ⟨u, hu, _, h2⟩ := h α hw; ⟨u, hu, h2⟩⟩
  | or _ _ _ _ => exact bethClosure_idem h
  | imp _ _ _ ihψ =>
    intro u hwu huφ; refine ihψ u fun α huα ↦ ?_
    obtain ⟨z, hzα, hzimp⟩ := bethClosure.mono (fun _ _ hle hx ↦ hx.mono hle) hwu h α huα
    exact (α.le_or_le huα hzα).elim (fun huz ↦ ⟨z, hzα, hzimp z le_rfl (huφ.mono huz)⟩)
      fun hzu ↦ ⟨u, huα, hzimp u hzu huφ⟩
/-- The Beth nucleus Heyting algebra `BethHeytingAlg W` of Beth-closed upper sets on `W`. -/
structure BethHeytingAlg (W : Type v) [PartialOrder W] : Type v where
  /-- Underlying upper set of forcing worlds. -/ carrier : UpperSet W
  /-- Closure under Beth bar coverings. -/
  beth_closed : ∀ w : W, bethClosure (fun u ↦ u ∈ carrier) w → w ∈ carrier
namespace BethHeytingAlg
variable {W : Type v} [PartialOrder W]
instance instSetLike : SetLike (BethHeytingAlg W) W where
  coe U := (U.carrier : Set W)
  coe_injective U V h := by cases U; cases V; congr; exact SetLike.coe_injective h
@[ext] theorem ext {U V : BethHeytingAlg W} (h : ∀ w : W, w ∈ U ↔ w ∈ V) : U = V := SetLike.ext h
@[simp] lemma mem_carrier_iff {U : BethHeytingAlg W} {w : W} : w ∈ U.carrier ↔ w ∈ U := Iff.rfl
/-- Applying the Beth bar-covering nucleus to an upper set yields a `BethHeytingAlg W` element. -/
@[expose] def ofUpperSet (U : UpperSet W) : BethHeytingAlg W where
  carrier := ⟨{w | bethClosure (fun u ↦ u ∈ U) w}, fun _ _ hle hw ↦ bethClosure.mono U.upper hle hw⟩
  beth_closed _ hw := bethClosure_idem hw
@[simp] lemma mem_ofUpperSet_iff {U : UpperSet W} {w : W} :
    w ∈ ofUpperSet U ↔ bethClosure (fun u ↦ u ∈ U) w := Iff.rfl
instance instPartialOrder : PartialOrder (BethHeytingAlg W) where
  le U V := (U : Set W) ⊆ V; le_refl _ := Set.Subset.rfl; le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)
/-- Heyting implication on `BethHeytingAlg W`. -/
@[expose] def himpOp (U V : BethHeytingAlg W) : BethHeytingAlg W where
  carrier := ⟨{w | ∀ u, w ≤ u → u ∈ U → u ∈ V}, fun _ _ l hw z hz hzU ↦ hw z (l.trans hz) hzU⟩
  beth_closed w hw u hwu huU := V.beth_closed u fun α huα ↦ by
    obtain ⟨z, hzα, hz⟩ := bethClosure.mono (P := fun v ↦ ∀ z, v ≤ z → z ∈ U → z ∈ V)
      (fun _ _ hle hx z hxz hzU ↦ hx z (hle.trans hxz) hzU) hwu hw α huα
    exact (α.le_or_le huα hzα).elim (fun huz ↦ ⟨z, hzα, hz z le_rfl (U.carrier.upper huz huU)⟩)
      fun hzu ↦ ⟨u, huα, hz u hzu huU⟩
/-- Bottom element `∅` of `BethHeytingAlg W`. -/ @[expose] def botOp : BethHeytingAlg W :=
  ⟨⟨∅, fun _ _ _ h ↦ h⟩, fun w hw ↦ (not_bethClosure_false w hw).elim⟩
instance instHeytingAlgebra : HeytingAlgebra (BethHeytingAlg W) where
  sup U V := ofUpperSet ⟨(U : Set W) ∪ V, U.carrier.upper.union V.carrier.upper⟩
  inf U V := ⟨⟨(U : Set W) ∩ V, U.carrier.upper.inter V.carrier.upper⟩, fun w hw ↦
    ⟨U.beth_closed w fun α h ↦ let ⟨u, hu, h1, _⟩ := hw α h; ⟨u, hu, h1⟩,
     V.beth_closed w fun α h ↦ let ⟨u, hu, _, h2⟩ := hw α h; ⟨u, hu, h2⟩⟩⟩
  top := ⟨⟨Set.univ, fun _ _ _ _ ↦ trivial⟩, fun _ _ ↦ trivial⟩
  bot := botOp; himp := himpOp; compl U := himpOp U botOp; himp_bot _ := rfl
  le_sup_left _ _ _ hw := self_imp_bethClosure (Or.inl hw)
  le_sup_right _ _ _ hw := self_imp_bethClosure (Or.inr hw); sup_le _ _ Z hUZ hVZ w hw :=
    Z.beth_closed w fun α h ↦ let ⟨u, hu, h12⟩ := hw α h; ⟨u, hu, h12.elim (hUZ ·) (hVZ ·)⟩
  inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hw := ⟨h₁ hw, h₂ hw⟩; le_top _ _ _ := trivial; bot_le _ _ h := h.elim
  le_himp_iff a _ _ := ⟨fun h _ hw ↦ h hw.1 _ le_rfl hw.2,
    fun h _ hwa _ hwu hub ↦ h ⟨a.carrier.upper hwu hwa, hub⟩⟩
@[simp] lemma mem_top (w : W) : w ∈ (⊤ : BethHeytingAlg W) := trivial
@[simp] lemma notMem_bot (w : W) : w ∉ (⊥ : BethHeytingAlg W) := id
@[simp] lemma mem_inf_iff {U V : BethHeytingAlg W} {w : W} : w ∈ U ⊓ V ↔ w ∈ U ∧ w ∈ V := Iff.rfl
@[simp] lemma mem_sup_iff {U V : BethHeytingAlg W} {w : W} :
    w ∈ U ⊔ V ↔ bethClosure (fun u ↦ u ∈ U ∨ u ∈ V) w := Iff.rfl
@[simp] lemma mem_himp_iff {U V : BethHeytingAlg W} {w : W} :
    w ∈ U ⇨ V ↔ ∀ u : W, w ≤ u → u ∈ U → u ∈ V := Iff.rfl
/-- Canonical Beth valuation into `BethHeytingAlg W` induced by `V : P → Set W`. -/
@[expose] def valOf (V : P → Set W) (p : P) : BethHeytingAlg W :=
  ofUpperSet ⟨{u | ∃ x ≤ u, x ∈ V p}, fun _ _ hle ⟨x, hx, hxp⟩ ↦ ⟨x, hx.trans hle, hxp⟩⟩
/-- Exact bridge between Heyting evaluation in `BethHeytingAlg W` and `BethForces`. -/
theorem mem_eval_valOf_iff (V : P → Set W) (w : W) (φ : IntFormula P) :
    w ∈ φ.eval (valOf V) ↔ BethForces V w φ := by induction φ generalizing w with
  | var _ => rfl | bot => simp | and _ _ ihφ ihψ => simp [ihφ, ihψ]
  | or _ _ ihφ ihψ => simp only [IntFormula.eval_or, mem_sup_iff, bethForces_or, ihφ, ihψ]
  | imp _ _ ihφ ihψ => simp only [IntFormula.eval_imp, mem_himp_iff, bethForces_imp, ihφ, ihψ]
/-- `BethValidIn V φ` holds iff `φ` evaluates to `⊤` in `BethHeytingAlg W`. -/
theorem eval_valOf_eq_top_iff (V : P → Set W) (φ : IntFormula P) :
    φ.eval (valOf V) = ⊤ ↔ BethValidIn V φ :=
  ⟨fun h w ↦ by rw [← mem_eval_valOf_iff, h]; exact mem_top w,
   fun h ↦ by ext w; simp [mem_eval_valOf_iff, h w]⟩
end BethHeytingAlg
/-- Soundness of intuitionistic provability for Beth tree-bar semantics on all partial orders. -/
theorem bethEntails_of_intProvable {Γ : Set (IntFormula P)} {φ : IntFormula P}
    (hprov : IntProvable Γ φ) : BethEntails Γ φ := fun _ _ V hΓ ↦
  (BethHeytingAlg.eval_valOf_eq_top_iff V φ).mp <| IntProvable.eval_eq_top hprov fun ψ hψ ↦
    (BethHeytingAlg.eval_valOf_eq_top_iff V ψ).mpr (hΓ ψ hψ)
/-- The stuttering-and-stepping tree `StutterTree W`: nonempty monotone paths under prefix order. -/
structure StutterTree (W : Type v) [PartialOrder W] : Type v where
  /-- Nonempty sequence of worlds forming a monotone path. -/ path : List W
  /-- The path is nonempty. -/ nonempty : path ≠ []
  /-- Adjacent worlds along the path are ordered. -/
  step_le : ∀ (i : ℕ) (h : i + 1 < path.length), path[i] ≤ path[i + 1]
namespace StutterTree
variable {W : Type v} [PartialOrder W]
@[ext] theorem ext {σ τ : StutterTree W} (h : σ.path = τ.path) : σ = τ := by
  cases σ; cases τ; simp_all
instance instPartialOrder : PartialOrder (StutterTree W) where
  le σ τ := σ.path <+: τ.path; le_refl σ := List.prefix_refl _
  le_trans _ _ _ := List.IsPrefix.trans; le_antisymm _ _ h₁ h₂ :=
    ext (List.IsPrefix.eq_of_length h₁ (le_antisymm h₁.length_le h₂.length_le))
/-- The terminal world `σ.last` of a path `σ : StutterTree W`. -/
@[expose] def last (σ : StutterTree W) : W := σ.path.getLast σ.nonempty
private lemma getElem_le_of_le (σ : StutterTree W) {i j : ℕ} (hij : i ≤ j)
    (hj : j < σ.path.length) : σ.path[i]'(Nat.lt_of_le_of_lt hij hj) ≤ σ.path[j] := by
  induction j with | zero => cases Nat.eq_zero_of_le_zero hij; exact le_rfl | succ k ih =>
    exact if h : i = k + 1 then by subst h; exact le_rfl else
      (ih (by omega) (by omega)).trans (σ.step_le k hj)
/-- `StutterTree.last` is monotone with respect to prefix order. -/
theorem last_mono {σ τ : StutterTree W} (h : σ ≤ τ) : σ.last ≤ τ.last := by
  obtain ⟨r, hr⟩ := h; have := List.length_pos_of_ne_nil σ.nonempty
  have hle : σ.path.length ≤ τ.path.length := by rw [← hr, List.length_append]; omega
  have h1 : τ.path[σ.path.length - 1]'(by omega) = σ.path[σ.path.length - 1]'(by omega) := by
    simp only [← hr]; exact List.getElem_append_left (by omega)
  rw [last, List.getLast_eq_getElem, last, List.getLast_eq_getElem, ← h1]
  exact τ.getElem_le_of_le (by omega) (by omega)
/-- Extending a path `σ : StutterTree W` by a single successor `u ≥ σ.last`. -/
@[expose] def snoc (σ : StutterTree W) (u : W) (hu : σ.last ≤ u) : StutterTree W where
  path := σ.path ++ [u]; nonempty := (by simp); step_le i hi := by
    rw [List.length_append, List.length_singleton] at hi; by_cases hlt : i + 1 < σ.path.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact σ.step_le i hlt
    · have := List.length_pos_of_ne_nil σ.nonempty; have hi_eq : i = σ.path.length - 1 := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp [show σ.path[i]'(by omega) = σ.last by simp [last, List.getLast_eq_getElem, hi_eq],
        show i + 1 - σ.path.length = 0 by omega, hu]
@[simp] lemma le_snoc (σ : StutterTree W) (u : W) (hu : σ.last ≤ u) : σ ≤ σ.snoc u hu :=
  List.prefix_append σ.path [u]
@[simp] lemma last_snoc (σ : StutterTree W) (u : W) (hu : σ.last ≤ u) :
    (σ.snoc u hu).last = u := by simp [last, snoc]
/-- Stuttering extension `σ.stutter n` appending `n` copies of `σ.last`. -/
@[expose] def stutter (σ : StutterTree W) (n : ℕ) : StutterTree W where
  path := σ.path ++ List.replicate n σ.last; nonempty := by simp [σ.nonempty]
  step_le i hi := by
    rw [List.length_append, List.length_replicate] at hi; by_cases h1 : i + 1 < σ.path.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact σ.step_le i h1
    · by_cases h2 : i < σ.path.length
      · rw [List.getElem_append_left h2, List.getElem_append_right (by omega),
          List.getElem_replicate]
        simp [last, List.getLast_eq_getElem, show i = σ.path.length - 1 by omega]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_replicate, List.getElem_replicate]
@[simp] lemma last_stutter (σ : StutterTree W) (n : ℕ) : (σ.stutter n).last = σ.last := by
  cases n <;> simp [last, stutter, List.getLast_eq_getElem]
/-- The explicit maximal stuttering ray `stutterRayFlag σ : Flag (StutterTree W)`. -/
def stutterRayFlag (σ : StutterTree W) : Flag (StutterTree W) where
  carrier := {τ : StutterTree W | τ ≤ σ} ∪ {τ : StutterTree W | ∃ n : ℕ, τ = σ.stutter n}
  Chain' := by
    have hrep : ∀ a b, a ≤ b → σ.stutter a ≤ σ.stutter b := fun a b h ↦ ⟨List.replicate (b - a)
      σ.last, by simp only [stutter, List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le h]⟩
    rintro τ₁ h₁ τ₂ h₂ -; rcases h₁ with h1 | ⟨n₁, rfl⟩ <;> rcases h₂ with h2 | ⟨n₂, rfl⟩ <;>
      [exact List.prefix_or_prefix_of_prefix h1 h2;
       exact Or.inl (h1.trans (List.prefix_append _ _));
       exact Or.inr (h2.trans (List.prefix_append _ _));
       exact (le_total n₁ n₂).elim (Or.inl ∘ hrep _ _) (Or.inr ∘ hrep _ _)]
  max_chain' := fun s hs hsub ↦ Set.Subset.antisymm hsub fun ρ hρ ↦ by
    classical
    let n := ρ.path.length
    have hρ_le : ρ ≤ σ.stutter n := (if heq : ρ = σ.stutter n then Or.inl heq.le else
      hs hρ (hsub (Or.inr ⟨n, rfl⟩)) heq).elim id fun hge ↦ by
      have hlen := hge.length_le; have := List.length_pos_of_ne_nil σ.nonempty
      simp only [stutter, List.length_append, List.length_replicate, n] at hlen; omega
    have hpre : ∀ {a b : List W}, a <+: (σ.stutter n).path → b <+: (σ.stutter n).path →
        a.length ≤ b.length → a <+: b := fun ha hb hl ↦
      (List.prefix_or_prefix_of_prefix ha hb).elim id fun hba ↦
        (hba.eq_of_length (le_antisymm hba.length_le hl)).symm ▸ List.prefix_refl _
    rcases le_total ρ.path.length σ.path.length with hle | hle
    · exact Or.inl (hpre hρ_le (List.prefix_append σ.path _) hle)
    · refine Or.inr ⟨ρ.path.length - σ.path.length, ext ?_⟩
      obtain ⟨r, hr⟩ := hpre (List.prefix_append σ.path _) hρ_le hle
      obtain ⟨r', hr'⟩ := hρ_le
      have hr_eq : r = List.replicate (ρ.path.length - σ.path.length) σ.last := by
        have hrep : r ++ r' = List.replicate n σ.last := (List.append_right_inj σ.path).mp
          (by simpa [stutter, ← hr, List.append_assoc] using hr')
        rw [show ρ.path.length - σ.path.length = r.length by rw [← hr, List.length_append]; omega]
        exact List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
          List.eq_of_mem_replicate (hrep ▸ List.mem_append_left r' hx)⟩
      simp only [stutter]; rw [← hr_eq, hr]
/-- Pullback valuation on `StutterTree W` induced by a Kripke valuation `V : P → UpperSet W`. -/
@[expose] def liftVal (V : P → UpperSet W) (p : P) : Set (StutterTree W) :=
  {σ : StutterTree W | σ.last ∈ V p}
private lemma bethClosure_last_iff {Q : W → Prop} (hQ : Monotone Q) (σ : StutterTree W) :
    bethClosure (fun τ : StutterTree W ↦ Q τ.last) σ ↔ Q σ.last := by
  refine ⟨fun h ↦ ?_, fun h ↦ self_imp_bethClosure h⟩
  obtain ⟨τ, hτ, hQτ⟩ := h (stutterRayFlag σ) (Or.inl (le_rfl : σ ≤ σ))
  exact hτ.elim (fun hle ↦ hQ (last_mono hle) hQτ) fun ⟨_, e⟩ ↦ by simpa [e, last_stutter] using hQτ
/-- Exact Kripke-to-Beth forcing preservation on `StutterTree W` for all formulas `φ`. -/
theorem bethForces_liftVal_iff (V : P → UpperSet W) (σ : StutterTree W) (φ : IntFormula P) :
    BethForces (liftVal V) σ φ ↔ IntFormula.Forces V σ.last φ := by
  induction φ generalizing σ with
  | var p =>
    rw [bethForces_var_of_isUpperSet (V := liftVal V) (p := p)
      fun _ _ h m ↦ (V p).upper (last_mono h) m]
    exact (bethClosure_last_iff (Q := fun w ↦ w ∈ V p) (V p).upper σ).trans
      (IntFormula.forces_var V σ.last p).symm
  | bot => simp | and _ _ ihφ ihψ => simp [ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [bethForces_or, ihφ, ihψ, IntFormula.forces_or]
    exact bethClosure_last_iff (Q := fun u ↦ IntFormula.Forces V u φ ∨ IntFormula.Forces V u ψ)
      (fun _ _ hle h ↦ h.elim (fun h1 ↦ Or.inl (h1.mono hle)) (fun h2 ↦ Or.inr (h2.mono hle))) σ
  | imp _ _ ihφ ihψ =>
    simp only [bethForces_imp, ihφ, ihψ, IntFormula.forces_imp]
    refine ⟨fun h u hle hu ↦ ?_, fun h τ hστ hτ ↦ h (last_mono hστ) hτ⟩
    simpa [last_snoc] using h (σ.snoc u hle) (le_snoc σ u hle) (by simpa [last_snoc] using hu)
/-- `StutterTree.liftVal` preserves global model validity between Kripke and Beth semantics. -/
theorem bethValidIn_liftVal_iff (V : P → UpperSet W) (φ : IntFormula P) :
    BethValidIn (liftVal V) φ ↔ IntFormula.ValidInKripke V φ :=
  ⟨fun h w ↦ by simpa [last] using (bethForces_liftVal_iff V ⟨[w], by simp, fun _ hi ↦ by
      simp at hi⟩ φ).mp (h _), fun h σ ↦ (bethForces_liftVal_iff V σ φ).mpr (h σ.last)⟩
end StutterTree
/-- **Beth Tree-Bar Intuitionistic Completeness and Mutual Kripke–Beth Translation**:
`IntProvable Γ φ ↔ BethEntails Γ φ`, bar-covering closure for every formula, and faithful
Kripke-to-Beth translation on `StutterTree W`. -/
theorem bethSemantics_barCovering_intuitionisticCompl (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    (IntProvable Γ φ ↔ BethEntails Γ φ) ∧
      (∀ (W : Type u) [PartialOrder W] (V : P → Set W) (w : W),
        bethClosure (fun u ↦ BethForces V u φ) w ↔ BethForces V w φ) ∧
      (∀ (W : Type u) [PartialOrder W] (V : P → UpperSet W) (σ : StutterTree W),
        BethForces (StutterTree.liftVal V) σ φ ↔ IntFormula.Forces V σ.last φ) := by
  refine ⟨⟨bethEntails_of_intProvable, fun hbeth ↦ ?_⟩, fun _ _ V w ↦
    bethClosure_bethForces_iff V w φ, fun _ _ V σ ↦ StutterTree.bethForces_liftVal_iff V σ φ⟩
  rw [IntProvable.iff_forall_partialOrder_validInKripke]; intro W _ V hΓ
  exact (StutterTree.bethValidIn_liftVal_iff V φ).mp (hbeth (StutterTree W) (StutterTree.liftVal V)
    fun ψ hψ ↦ (StutterTree.bethValidIn_liftVal_iff V ψ).mpr (hΓ ψ hψ))
private lemma forkPoset_cases (x : ForkPoset) :
    x = ForkPoset.root ∨ x = ForkPoset.left ∨ x = ForkPoset.right := by
  induction x using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe c => rcases c with ⟨b, ⟨⟩⟩; cases b <;> [exact Or.inr (.inl rfl); exact Or.inr (.inr rfl)]
/-- Non-degenerate Beth vs. Kripke separation witness on `Order.ForkPoset`. -/
theorem beth_kripke_forkPoset_separation :
    let V : Unit → UpperSet ForkPoset := fun _ ↦ ⟨{x | x ≠ ForkPoset.root},
      fun a _ hab ha hb ↦ ha (le_antisymm (hb ▸ hab) (ForkPoset.root_le a))⟩
    BethForces (fun p ↦ (V p : Set ForkPoset)) ForkPoset.root (.var ()) ∧
      ¬ IntFormula.Forces V ForkPoset.root (.var ()) := by
  intro V; refine ⟨?_, fun h ↦ h rfl⟩
  rw [bethForces_var_of_isUpperSet (V := fun p ↦ (V p : Set ForkPoset)) (V ()).upper]
  intro α _; by_cases hl : ForkPoset.left ∈ α
  · exact ⟨.left, hl, fun h ↦ by cases h⟩
  · have hins : (α : Set ForkPoset) = insert .right (α : Set ForkPoset) :=
      α.maxChain.2 (α.chain_le.insert fun u hu _ ↦ by
        rcases forkPoset_cases u with rfl | rfl | rfl <;>
          [exact Or.inr bot_le; exact (hl hu).elim; exact Or.inl le_rfl]) (Set.subset_insert _ _)
    exact ⟨.right, by rw [← SetLike.mem_coe, hins]; exact Set.mem_insert _ _, fun h ↦ by cases h⟩
end BethSemantics

/-! ### Section 2: Jankov–de Jongh Splitting Formulas and Kripke Subframe Refutation -/
section JankovSplitting

/-- Finite conjunction over `Fin n → IntFormula P`. -/
@[expose] def conjFin {P : Type*} : ∀ {n : ℕ}, (Fin n → IntFormula P) → IntFormula P
  | 0, _ => .top | _ + 1, f => (f 0).and (conjFin fun i ↦ f i.succ)
@[simp] lemma eval_conjFin_eq_top_iff {P H : Type*} [HeytingAlgebra H] (v : P → H) :
    ∀ {n : ℕ} (f : Fin n → IntFormula P), (conjFin f).eval v = ⊤ ↔ ∀ i : Fin n, (f i).eval v = ⊤
  | 0, _ => by simp [conjFin]
  | _ + 1, f => by simp only [conjFin, IntFormula.eval_and, inf_eq_top_iff,
      eval_conjFin_eq_top_iff, Fin.forall_fin_succ]
/-- Binary-operation diagram clause for `e : A ≃ Fin n`. -/
@[expose] def jankovBinDiagram {A : Type u} {n : ℕ} (e : A ≃ Fin n) (op : A → A → A)
    (fop : IntFormula ℕ → IntFormula ℕ → IntFormula ℕ) : IntFormula ℕ :=
  conjFin fun i : Fin n ↦ conjFin fun j : Fin n ↦
    (fop (.var i.val) (.var j.val)).biimp (.var (e (op (e.symm i) (e.symm j))).val)
/-- Complete positive Heyting diagram formula of `A` via `e : A ≃ Fin n`. -/
@[expose] def jankovDiagramFormula {A : Type u} [HeytingAlgebra A] {n : ℕ} (e : A ≃ Fin n) :
    IntFormula ℕ :=
  ((IntFormula.var (e ⊥).val).biimp .bot).and <| (jankovBinDiagram e (· ⊓ ·) IntFormula.and).and
    <| (jankovBinDiagram e (· ⊔ ·) IntFormula.or).and (jankovBinDiagram e (· ⇨ ·) IntFormula.imp)
/-- Jankov–de Jongh splitting formula `χ(A) := jankovDiagramFormula e → var (e s)`. -/
@[expose] def jankovFormula {A : Type u} [HeytingAlgebra A] {n : ℕ} (e : A ≃ Fin n) (s : A) :
    IntFormula ℕ := (jankovDiagramFormula e).imp (.var (e s).val)
lemma jankovFormula_def {A : Type u} [HeytingAlgebra A] {n : ℕ} (e : A ≃ Fin n) (s : A) :
    jankovFormula e s = (jankovDiagramFormula e).imp (.var (e s).val) := rfl
/-- Evaluating `jankovDiagramFormula e` under `v : ℕ → B` yields `⊤` iff `a ↦ v (e a).val` is a
Heyting algebra homomorphism `A → B`. -/
theorem eval_jankovDiagramFormula_eq_top_iff {A : Type u} {B : Type v}
    [HeytingAlgebra A] [HeytingAlgebra B] {n : ℕ} (e : A ≃ Fin n) (v : ℕ → B) :
    (jankovDiagramFormula e).eval v = ⊤ ↔
      HeytingAlgebra.IsHeytingHom (fun a : A ↦ v (e a).val) := by
  simp only [jankovDiagramFormula, jankovBinDiagram, IntFormula.eval_and, inf_eq_top_iff,
    eval_conjFin_eq_top_iff, IntFormula.eval_biimp_eq_top_iff, IntFormula.eval_var,
    IntFormula.eval_bot, IntFormula.eval_or, IntFormula.eval_imp, HeytingAlgebra.isHeytingHom_iff]
  refine ⟨fun ⟨hb, hi, hs, hh⟩ ↦ ?_, fun ⟨_, hb, hi, hs, hh⟩ ↦ ⟨hb,
    fun i j ↦ by simpa [e.apply_symm_apply] using (hi (e.symm i) (e.symm j)).symm,
    fun i j ↦ by simpa [e.apply_symm_apply] using (hs (e.symm i) (e.symm j)).symm,
    fun i j ↦ by simpa [e.apply_symm_apply] using (hh (e.symm i) (e.symm j)).symm⟩⟩
  have hh' : ∀ a b, v (e (a ⇨ b)).val = v (e a).val ⇨ v (e b).val :=
    fun a b ↦ by simpa [e.symm_apply_apply] using (hh (e a) (e b)).symm
  exact ⟨by simpa [hb] using hh' ⊥ ⊥, hb,
    fun a b ↦ by simpa [e.symm_apply_apply] using (hi (e a) (e b)).symm,
    fun a b ↦ by simpa [e.symm_apply_apply] using (hs (e a) (e b)).symm, hh'⟩
private lemma injective_of_isOpremum_apply_ne_top {A : Type u} {B : Type v} [HeytingAlgebra A]
    [HeytingAlgebra B] {s : A} (hs : HeytingAlgebra.IsOpremum s) {f : HeytingHom A B}
    (hfs : f s ≠ ⊤) : Function.Injective f := fun a b hab ↦ by
  classical
  by_contra hne; have st : ∀ {x y : A}, f x = f y → ¬ x ≤ y → False := fun {x y} hxy hnot ↦ by
    have hle := OrderHomClass.monotone f
      (hs.2 _ (lt_top_iff_ne_top.mpr fun ht ↦ hnot (himp_eq_top_iff.mp ht)))
    rw [map_himp, hxy, himp_self, top_le_iff] at hle; exact hfs hle
  exact if h1 : a ≤ b then st hab.symm fun h2 ↦ hne (le_antisymm h1 h2) else st hab h1
/-- Canonical refutation valuation for `jankovFormula e s` in `A`. -/
theorem not_heytingValid_jankovFormula_self {A : Type u} [HeytingAlgebra A] {n : ℕ}
    (e : A ≃ Fin n) {s : A} (hs : HeytingAlgebra.IsOpremum s) :
    ¬ HeytingValid A (jankovFormula e s) := fun hval ↦ by
  let v₀ : ℕ → A := fun k ↦ if hk : k < n then e.symm ⟨k, hk⟩ else ⊥
  have hv₀ : ∀ a : A, v₀ (e a).val = a := fun a ↦ by simp [v₀, (e a).isLt]
  have hdiag : (jankovDiagramFormula e).eval v₀ = ⊤ :=
    (eval_jankovDiagramFormula_eq_top_iff e v₀).mpr (by simp [hv₀])
  exact hs.1.ne (by simpa [jankovFormula_def, hdiag, hv₀ s] using hval v₀)
/-- **Jankov's Algebraic Splitting Theorem**:
`¬ HeytingValid B (jankovFormula e s) ↔ HeytingHSLe A B`. -/
theorem not_heytingValid_jankovFormula_iff {A : Type u} {B : Type v}
    [HeytingAlgebra A] [HeytingAlgebra B] {n : ℕ} (e : A ≃ Fin n) {s : A}
    (hs : HeytingAlgebra.IsOpremum s) :
    ¬ HeytingValid B (jankovFormula e s) ↔ HeytingHSLe A B := by
  refine ⟨fun hnot ↦ ?_, fun hle hval ↦ not_heytingValid_jankovFormula_self e hs
    (hle.heytingValid hval)⟩
  rw [heytingValid_iff] at hnot; push Not at hnot; obtain ⟨v, hv⟩ := hnot
  rw [jankovFormula_def, IntFormula.eval_imp, IntFormula.eval_var] at hv
  let F : PFilter B := PFilter.principal ((jankovDiagramFormula e).eval v)
  have hd : (jankovDiagramFormula e).eval (F.heytingMk ∘ v) = ⊤ := by
    rw [← HeytingHomClass.map_intFormula_eval, PFilter.heytingMk_eq_top]; exact le_rfl
  exact (HeytingHSLe.of_injective (f := HeytingHom.ofIsHeytingHom
    ((eval_jankovDiagramFormula_eq_top_iff e _).mp hd)) (injective_of_isOpremum_apply_ne_top hs
    fun heq ↦ hv (himp_eq_top_iff.mpr (PFilter.heytingMk_eq_top.mp heq)))).trans
    (HeytingHSLe.of_surjective F.heytingMk_surjective)
/-- **Jankov Splitting in `IntermediateLogic`**:
`jankovFormula e s ∈ L ↔ ¬ (L ≤ (HeytAlg.of A).logic)`. -/
theorem jankovFormula_mem_iff_not_le_logic {A : Type u} [HeytingAlgebra A] {n : ℕ}
    (e : A ≃ Fin n) {s : A} (hs : HeytingAlgebra.IsOpremum s) (L : IntermediateLogic) :
    jankovFormula e s ∈ L ↔ ¬ (L ≤ (HeytAlg.of A).logic) := by
  refine ⟨fun hmem hle ↦ not_heytingValid_jankovFormula_self e hs (hle hmem), fun hnotle ↦ ?_⟩
  by_contra hnotmem; rw [IntermediateLogic.mem_iff_heytingClassValid_toVariety,
    heytingClassValid_iff] at hnotmem; push Not at hnotmem; obtain ⟨B, hBV, hBref⟩ := hnotmem
  exact hnotle fun φ hφ ↦ ((not_heytingValid_jankovFormula_iff e hs).mp hBref).heytingValid
    (hBV φ hφ)
/-- For a rooted poset `W` with root `r`, `W \ {r}` is the opremum of `OrderDual (UpperSet W)`. -/
@[expose] def rootOpremum {W : Type u} [PartialOrder W] {r : W} (hr : ∀ w : W, r ≤ w) :
    OrderDual (UpperSet W) :=
  toDual ⟨{w : W | w ≠ r}, fun a _ hab ha hb ↦ ha (le_antisymm (hb ▸ hab) (hr a))⟩
/-- `rootOpremum hr` is an opremum of `OrderDual (UpperSet W)`. -/
theorem isOpremum_rootOpremum {W : Type u} [PartialOrder W] {r : W} (hr : ∀ w : W, r ≤ w) :
    HeytingAlgebra.IsOpremum (rootOpremum hr) :=
  ⟨lt_top_iff_ne_top.mpr fun ht ↦ (show r ∈ ofDual (rootOpremum hr) from by rw [ht]; trivial) rfl,
   fun {x} hlt w hw hwr ↦ hlt.ne <| ofDual.injective <| by
     ext u; exact iff_of_true ((ofDual x).upper (hwr ▸ hr u) hw) trivial⟩
/-- Every rooted poset has a subdirectly irreducible dual upper-set Heyting algebra. -/
theorem isSubdirectlyIrreducible_dual_upperSet_of_root {W : Type u} [PartialOrder W] {r : W}
    (hr : ∀ w : W, r ≤ w) : HeytingAlgebra.IsSubdirectlyIrreducible (OrderDual (UpperSet W)) :=
  ⟨rootOpremum hr, isOpremum_rootOpremum hr⟩
/-- Jankov–de Jongh frame formula `χ(W)` for a finite rooted Kripke frame `W`. -/
@[expose] def jankovFrameFormula {W : Type u} [PartialOrder W] {r : W} (hr : ∀ w : W, r ≤ w)
    {n : ℕ} (e : OrderDual (UpperSet W) ≃ Fin n) : IntFormula ℕ :=
  jankovFormula e (rootOpremum hr)
private lemma mem_ofDual_himp_iff {W' : Type v} [Preorder W'] (X Y : OrderDual (UpperSet W'))
    (x : W') : x ∈ ofDual (X ⇨ Y) ↔ ∀ y : W', x ≤ y → y ∈ ofDual X → y ∈ ofDual Y :=
  UpperSet.mem_sdiff_iff (ofDual X) (ofDual Y) x
private lemma kripkeValidOn_Ici_of_kripkeValidOn {W' : Type v} [Preorder W'] {P : Type*}
    {φ : IntFormula P} (h : IntFormula.KripkeValidOn W' φ) (w : W') :
    IntFormula.KripkeValidOn (Set.Ici w) φ := fun V z ↦ by
  let V' : P → UpperSet W' := fun p ↦ ⟨Subtype.val '' (V p : Set (Set.Ici w)), fun _ _ hab
    ⟨x, hx, hxa⟩ ↦ ⟨⟨_, (hxa ▸ x.2).trans hab⟩, (V p).upper (show x ≤ ⟨_, (hxa ▸ x.2).trans hab⟩
      from hxa ▸ hab) hx, rfl⟩⟩
  have hcm : (fun p ↦ (V' p).comap (PseudoEpimorphism.subtypeIci w).toOrderHom) = V := funext
    fun p ↦ by ext ⟨x, hx⟩; exact ⟨fun ⟨y, hm, hq⟩ ↦ (Subtype.ext hq : y = ⟨x, hx⟩) ▸ hm,
      fun h ↦ ⟨_, h, rfl⟩⟩
  have hb := IntFormula.forces_comap_iff (PseudoEpimorphism.subtypeIci w) V' z φ
  change IntFormula.Forces (fun p ↦ (V' p).comap (PseudoEpimorphism.subtypeIci w).toOrderHom)
    z φ ↔ _ at hb; rw [hcm] at hb; exact hb.mpr (h V' z.1)
private def restrictUS {W' : Type v} [Preorder W'] (U : Set W') (X : OrderDual (UpperSet W')) :
    UpperSet U := ⟨Subtype.val ⁻¹' ((ofDual X : UpperSet W') : Set W'),
  fun _ _ hab hx ↦ (ofDual X).upper hab hx⟩
private def restrictUpperSetHom {W' : Type v} [Preorder W'] {U : Set W'} (hU : IsUpperSet U) :
    HeytingHom (OrderDual (UpperSet W')) (OrderDual (UpperSet U)) where
  toFun X := toDual (restrictUS U X)
  map_sup' _ _ := ofDual.injective (by ext; rfl); map_inf' _ _ := ofDual.injective (by ext; rfl)
  map_bot' := ofDual.injective (by ext; rfl); map_himp' X Y := ofDual.injective <| by
    ext x; change x.1 ∈ ofDual (X ⇨ Y) ↔ x ∈ restrictUS U Y \ restrictUS U X
    rw [mem_ofDual_himp_iff X Y x.1, UpperSet.mem_sdiff_iff]
    exact ⟨fun h y hxy hyX ↦ h y.1 hxy hyX, fun h y hxy hyX ↦ h (y := ⟨y, hU hxy x.2⟩) hxy hyX⟩
private lemma mem_ofDual_finsetInf {α W' : Type*} [Preorder W'] (T : Finset α)
    (f : α → OrderDual (UpperSet W')) (x : W') :
    x ∈ ofDual (T.inf f) ↔ ∀ a ∈ T, x ∈ ofDual (f a) := by
  classical
  induction T using Finset.induction_on with | empty => simp | insert a T _ ih =>
    rw [Finset.inf_insert]; change x ∈ ofDual (f a) ∧ x ∈ ofDual (T.inf f) ↔ _; rw [ih]; simp
private lemma mem_ofDual_finsetSup {α W' : Type*} [Preorder W'] (T : Finset α)
    (f : α → OrderDual (UpperSet W')) (x : W') :
    x ∈ ofDual (T.sup f) ↔ ∃ a ∈ T, x ∈ ofDual (f a) := by
  classical
  induction T using Finset.induction_on with | empty => simp | insert a T _ ih =>
    rw [Finset.sup_insert]; change x ∈ ofDual (f a) ∨ x ∈ ofDual (T.sup f) ↔ _; rw [ih]; simp
private lemma exists_world_of_heytingHom_dual_upperSet {W : Type u} {W' : Type v}
    [PartialOrder W] [Finite W] [Preorder W']
    (h : HeytingHom (OrderDual (UpperSet W)) (OrderDual (UpperSet W'))) (x : W') :
    ∃ y : W, ∀ U : UpperSet W, x ∈ ofDual (h (toDual U)) ↔ y ∈ U := by
  classical
  have : Finite (UpperSet W) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have : Fintype W := .ofFinite W; have : Fintype (UpperSet W) := .ofFinite _
  let M := (Finset.univ.filter fun U : UpperSet W ↦ x ∈ ofDual (h (toDual U))).inf toDual
  have hxM : x ∈ ofDual (h M) := by
    rw [map_finset_inf, mem_ofDual_finsetInf]; exact fun U hU ↦ (Finset.mem_filter.mp hU).2
  let Fset := Finset.univ.filter fun y : W ↦ y ∈ ofDual M
  let gIci : W → OrderDual (UpperSet W) := fun y ↦ toDual (UpperSet.Ici y)
  have hMsup : M = Fset.sup gIci := ofDual.injective <| by
    ext z; change z ∈ ofDual M ↔ z ∈ ofDual (Fset.sup gIci); rw [mem_ofDual_finsetSup]
    exact ⟨fun hz ↦ ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, le_rfl⟩,
      fun ⟨_, hy, hyz⟩ ↦ (ofDual M).upper hyz (Finset.mem_filter.mp hy).2⟩
  obtain ⟨y, hyF, hxy⟩ := (mem_ofDual_finsetSup Fset _ x).mp
    (by rwa [← map_finset_sup, ← hMsup] : x ∈ ofDual (Fset.sup (⇑h ∘ gIci)))
  exact ⟨y, fun U ↦ ⟨fun hxU ↦ (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hxU⟩) :
    M ≤ toDual U) (Finset.mem_filter.mp hyF).2, fun hyU ↦ (OrderHomClass.monotone h
      (show gIci y ≤ toDual U from fun _ hz ↦ U.upper hz hyU)) hxy⟩⟩
/-- **Jankov–de Jongh Frame Splitting Theorem**: for any finite rooted Kripke frame `W` (with root
`r`) and any partial order `W'`, `W'` refutes `jankovFrameFormula hr e` iff some principal
generated subframe `Set.Ici w` admits a surjective $p$-morphism onto `W`. -/
theorem jankovDeJongh_splittingFormula_subframeRefute {W : Type u} {W' : Type v}
    [PartialOrder W] [Finite W] [PartialOrder W'] {r : W} (hr : ∀ w : W, r ≤ w)
    {n : ℕ} (e : OrderDual (UpperSet W) ≃ Fin n) :
    ¬ IntFormula.KripkeValidOn W' (jankovFrameFormula hr e) ↔
      ∃ (w : W') (f : PseudoEpimorphism (Set.Ici w) W), Function.Surjective f := by
  classical
  refine ⟨fun hnot ↦ ?_, fun ⟨w, f, hf⟩ hvalid ↦ not_heytingValid_jankovFormula_self e
    (isOpremum_rootOpremum hr) ((heytingValid_dual_upperSet_iff_kripkeValidOn _).mpr
      (IntFormula.KripkeValidOn.of_surjective_pseudoEpimorphism f hf
        (kripkeValidOn_Ici_of_kripkeValidOn hvalid w)))⟩
  rw [← heytingValid_dual_upperSet_iff_kripkeValidOn, heytingValid_iff] at hnot
  push Not at hnot; obtain ⟨v, hv⟩ := hnot
  rw [jankovFrameFormula, jankovFormula_def, IntFormula.eval_imp, IntFormula.eval_var] at hv
  let Ud := ofDual ((jankovDiagramFormula e).eval v)
  have ⟨w₀, hw₀d, hw₀s⟩ : ∃ w : W', w ∈ Ud ∧ w ∉ ofDual (v (e (rootOpremum hr)).val) :=
    by_contra fun h ↦ hv (himp_eq_top_iff.mpr fun w hw ↦ by_contra fun hn ↦ h ⟨w, hw, hn⟩)
  have hdiagW :
      (jankovDiagramFormula e).eval (restrictUpperSetHom (IsUpperSet.Ici w₀) ∘ v) = ⊤ := by
    rw [← HeytingHomClass.map_intFormula_eval]
    exact ofDual.injective (by ext x; exact iff_of_true (Ud.upper x.2 hw₀d) trivial)
  let hW := HeytingHom.ofIsHeytingHom ((eval_jankovDiagramFormula_eq_top_iff e _).mp hdiagW)
  have hinjW := injective_of_isOpremum_apply_ne_top (isOpremum_rootOpremum hr) fun htop ↦
    hw₀s (show (⟨w₀, le_rfl⟩ : Set.Ici w₀) ∈ ofDual (hW (rootOpremum hr)) from by
      rw [htop]; trivial)
  choose p hp using fun x ↦ exists_world_of_heytingHom_dual_upperSet hW x
  let dIci (z : W) := toDual (UpperSet.Ici z); let dIoi (z : W) := toDual (UpperSet.Ioi z)
  have hmono : Monotone p := fun x₁ x₂ hle ↦ (hp x₂ (UpperSet.Ici (p x₁))).mp
    ((ofDual (hW (dIci (p x₁)))).upper hle ((hp x₁ (UpperSet.Ici (p x₁))).mpr le_rfl))
  have hlift : ∀ ⦃x : Set.Ici w₀⦄ ⦃y' : W⦄, p x ≤ y' → ∃ x' : Set.Ici w₀, x ≤ x' ∧ p x' = y' :=
    fun x y' hpx ↦ by_contra fun hno ↦ by
      push Not at hno
      have hx_imp : x ∈ ofDual (hW (dIci y' ⇨ dIoi y')) := by
        rw [map_himp, mem_ofDual_himp_iff]; exact fun x' hxx' hx'U ↦ (hp x' (UpperSet.Ioi y')).mpr
          (lt_of_le_of_ne ((hp x' (UpperSet.Ici y')).mp hx'U) (Ne.symm (hno x' hxx')))
      have hpy := (hp x (ofDual (dIci y' ⇨ dIoi y'))).mp (by simpa using hx_imp)
      rw [mem_ofDual_himp_iff] at hpy; exact lt_irrefl y' (hpy y' hpx le_rfl)
  refine ⟨w₀, ⟨⟨p, hmono⟩, hlift⟩, fun y ↦ ?_⟩
  have hneU : dIci y ≠ dIoi y := fun h ↦ lt_irrefl y <| (congrArg (y ∈ ofDual ·) h).mp le_rfl
  have hsub : ∀ x, x ∈ ofDual (hW (dIoi y)) → x ∈ ofDual (hW (dIci y)) :=
    UpperSet.coe_subset_coe.mpr <| OrderDual.toDual_le_toDual.mp <| OrderHomClass.monotone hW
      (OrderDual.toDual_le_toDual.mpr (UpperSet.coe_subset_coe.mp fun _ hz ↦ le_of_lt hz))
  have hexX : ∃ x : Set.Ici w₀, x ∈ ofDual (hW (dIci y)) ∧ x ∉ ofDual (hW (dIoi y)) := by
    by_contra hno; push Not at hno
    exact hneU (hinjW (ofDual.injective (by ext x; exact ⟨hno x, hsub x⟩)))
  obtain ⟨x, hx1, hx2⟩ := hexX; have hle : y ≤ p x := (hp x (UpperSet.Ici y)).mp hx1
  exact ⟨x, le_antisymm (by_contra fun hnot ↦ hx2 ((hp x (UpperSet.Ioi y)).mpr
    (lt_of_le_of_ne hle fun hq ↦ hnot hq.ge))) hle⟩
end JankovSplitting

/-! ### Section 3: Intermediate Logics `KC`, `LC`, `BD_n`, Hierarchy, and Jankov Splitting -/
section IntermediateLogics

/-- Jankov's logic `KC` (weak excluded middle `¬p₀ ∨ ¬¬p₀`). -/
@[expose] def kcLogic : IntermediateLogic :=
  IntermediateLogic.closure {IntFormula.weakEM (.var 0)}
lemma kcLogic_def : kcLogic = IntermediateLogic.closure {IntFormula.weakEM (.var 0)} := rfl
theorem weakEM_mem_kcLogic : IntFormula.weakEM (.var 0) ∈ kcLogic :=
  IntermediateLogic.subset_closure _ (Set.mem_singleton _)
/-- Dummett's logic `LC` (prelinearity `(p₀ → p₁) ∨ (p₁ → p₀)`). -/
@[expose] def lcLogic : IntermediateLogic :=
  IntermediateLogic.closure {IntFormula.dummett (.var 0) (.var 1)}
lemma lcLogic_def :
    lcLogic = IntermediateLogic.closure {IntFormula.dummett (.var 0) (.var 1)} := rfl
theorem dummett_mem_lcLogic : IntFormula.dummett (.var 0) (.var 1) ∈ lcLogic :=
  IntermediateLogic.subset_closure _ (Set.mem_singleton _)
/-- Hosoi's bounded-depth axiom `bdFormula n`. -/ @[expose] def bdFormula : ℕ → IntFormula ℕ
  | 0 => .bot | n + 1 => (IntFormula.var n).or ((IntFormula.var n).imp (bdFormula n))
@[simp] lemma bdFormula_zero : bdFormula 0 = .bot := rfl
@[simp] lemma bdFormula_succ (n : ℕ) :
    bdFormula (n + 1) = (IntFormula.var n).or ((IntFormula.var n).imp (bdFormula n)) := rfl
/-- Bounded-depth intermediate logic `BD_n := IntermediateLogic.closure {bdFormula n}`. -/
@[expose] def bdLogic (n : ℕ) : IntermediateLogic := IntermediateLogic.closure {bdFormula n}
lemma bdLogic_def (n : ℕ) : bdLogic n = IntermediateLogic.closure {bdFormula n} := rfl
theorem bdFormula_mem_bdLogic (n : ℕ) : bdFormula n ∈ bdLogic n :=
  IntermediateLogic.subset_closure _ (Set.mem_singleton _)
private lemma closure_singleton_le {φ : IntFormula ℕ} {L : IntermediateLogic} (h : φ ∈ L) :
    IntermediateLogic.closure {φ} ≤ L :=
  IntermediateLogic.closure_le.mpr (Set.singleton_subset_iff.mpr h)
private lemma strictMono_fin_cons {W : Type*} [Preorder W] {n : ℕ} {w : W} {g : Fin (n + 1) → W}
    (hg : StrictMono g) (hw : w < g 0) : StrictMono (Fin.cons w g) :=
  Fin.cases (Fin.cases (fun h ↦ absurd h (lt_irrefl _)) fun j _ ↦ lt_of_lt_of_le hw (hg.monotone
    (Fin.zero_le j))) fun _ ↦ Fin.cases (fun h ↦ absurd h (not_lt_of_ge (Fin.zero_le _)))
    fun _ h ↦ hg (Fin.succ_lt_succ_iff.mp h)
private lemma forces_bdFormula_of_no_strictMono {W : Type*} [PartialOrder W] :
    ∀ (n : ℕ) (w : W) (V : ℕ → UpperSet W),
      (¬ ∃ f : Fin (n + 1) → W, f 0 = w ∧ StrictMono f) → IntFormula.Forces V w (bdFormula n)
  | 0, w, _, hno => (hno ⟨fun _ ↦ w, rfl, fun _ _ hij ↦ absurd hij (by omega)⟩).elim
  | n + 1, w, V, hno => by
    classical
    rw [bdFormula_succ, IntFormula.forces_or]
    exact (Classical.em (IntFormula.Forces V w (.var n))).elim Or.inl fun hw ↦ Or.inr fun u hwu hu ↦
      forces_bdFormula_of_no_strictMono n u V fun ⟨g, hg0, hg⟩ ↦ hno ⟨Fin.cons w g, rfl,
        strictMono_fin_cons hg (hg0.symm ▸ lt_of_le_of_ne hwu fun h ↦ hw (h ▸ hu))⟩
private lemma not_forces_bdFormula_of_strictMono {W : Type*} [PartialOrder W] {n : ℕ}
    {f : Fin (n + 1) → W} (hf : StrictMono f) :
    let V : ℕ → UpperSet W := fun k ↦ if k < n then UpperSet.Ici (f ⟨n - k, by omega⟩) else ⊤
    ∀ m ≤ n, ¬ IntFormula.Forces V (f ⟨n - m, by omega⟩) (bdFormula m) := by
  intro V m hm; induction m with
  | zero => simp [bdFormula]
  | succ k ih =>
    intro hforce; rw [bdFormula_succ, IntFormula.forces_or] at hforce
    have hVk : V k = UpperSet.Ici (f ⟨n - k, by omega⟩) := by simp [V, show k < n by omega]
    have hlt : f ⟨n - (k + 1), by omega⟩ < f ⟨n - k, by omega⟩ := hf (by simp [Fin.lt_def]; omega)
    exact hforce.elim (fun h1 ↦ not_lt_of_ge (by simpa [hVk] using h1) hlt) fun h2 ↦
      ih (by omega) (h2 hlt.le (by rw [IntFormula.forces_var, hVk, UpperSet.mem_Ici_iff]))
/-- **Exact Kripke Frame Correspondence for `bdFormula n`**: `W` validates `bdFormula n` iff
`W` contains no strictly increasing chain of `n + 1` elements. -/
theorem kripkeValidOn_bdFormula_iff {W : Type*} [PartialOrder W] (n : ℕ) :
    IntFormula.KripkeValidOn W (bdFormula n) ↔ ¬ ∃ f : Fin (n + 1) → W, StrictMono f :=
  ⟨fun hvalid ⟨_, hf⟩ ↦ not_forces_bdFormula_of_strictMono hf n le_rfl (hvalid _ _),
   fun hno V w ↦ forces_bdFormula_of_no_strictMono n w V fun ⟨_, _, hf⟩ ↦ hno ⟨_, hf⟩⟩
private lemma le_compl_of_inf_le {H : Type*} [HeytingAlgebra H] {x y : H} (h : x ⊓ y ≤ ⊥) :
    x ≤ yᶜ := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (le_bot_iff.mp h))
/-- `ipcLogic < kcLogic` (witnessed by `Order.ForkPoset`). -/
theorem ipcLogic_lt_kcLogic : ipcLogic < kcLogic :=
  lt_of_le_of_ne (by rw [← IntermediateLogic.bot_eq_ipcLogic]; exact bot_le) fun heq ↦
    ForkPoset.not_kripkeValidOn_weakEM (p := (0 : ℕ))
      (IntProvable.kripkeValidOn (mem_ipcLogic_iff.mp (heq ▸ weakEM_mem_kcLogic)))
/-- `kcLogic < lcLogic` (inclusion via `(a ⇨ aᶜ) ⊔ (aᶜ ⇨ a) ≤ aᶜ ⊔ aᶜᶜ`; strictness via
`Bool × Bool`). -/ theorem kcLogic_lt_lcLogic : kcLogic < lcLogic := by
  have hle : kcLogic ≤ lcLogic := kcLogic_def.symm ▸ closure_singleton_le (by
    rw [IntermediateLogic.mem_iff_heytingClassValid_toVariety]; intro H hH v
    have h1 := hH _ dummett_mem_lcLogic (fun k ↦ if k = 0 then v 0 else (v 0)ᶜ)
    simp only [IntFormula.dummett_def, IntFormula.eval_or, IntFormula.eval_imp,
      IntFormula.eval_var, ↓reduceIte, Nat.one_ne_zero] at h1
    simpa [IntFormula.weakEM_def] using top_le_iff.mp (h1 ▸ sup_le_sup (show v 0 ⇨ (v 0)ᶜ ≤
      (v 0)ᶜ from by rw [← himp_bot (v 0), himp_himp, inf_idem]) (le_compl_of_inf_le ((le_inf
      (himp_inf_le (a := (v 0)ᶜ) (b := v 0)) inf_le_right).trans inf_compl_eq_bot.le))))
  refine lt_of_le_of_ne hle fun heq ↦ Order.not_kripkeValidOn_dummett_bool_prod (by decide :
    (0 : ℕ) ≠ 1) <| (heytingValid_dual_upperSet_iff_kripkeValidOn _).mp <| (kcLogic_def.symm ▸
      closure_singleton_le ((heytingValid_dual_upperSet_iff_kripkeValidOn _).mpr
        (Order.kripkeValidOn_weakEM_bool_prod (IntFormula.var 0))) : kcLogic ≤
          (HeytAlg.of (OrderDual (UpperSet (Bool × Bool)))).logic) (heq.symm ▸ dummett_mem_lcLogic)
/-- `lcLogic < htLogic` (inclusion via linearity of `Fin 3`; strictness via `Fin 4`). -/
theorem lcLogic_lt_htLogic : lcLogic < htLogic := by
  have hdum : ∀ {A : Type} [HeytingAlgebra A], (∀ x y : A, x ≤ y ∨ y ≤ x) →
      HeytingValid A (IntFormula.dummett (.var 0) (.var 1)) := fun htot v ↦ by
    simp only [IntFormula.dummett_def, IntFormula.eval_or, IntFormula.eval_imp, IntFormula.eval_var]
    rcases htot (v 0) (v 1) with h | h <;> simp [himp_eq_top_iff.mpr h]
  refine lt_of_le_of_ne (lcLogic_def.symm ▸ closure_singleton_le
    (mem_htLogic_iff_heytingValid_fin_three.mpr (hdum fun x y : Fin 3 ↦ le_total x y))) ?_
  intro heq; have hlc4 : lcLogic ≤ (HeytAlg.of (Fin 4)).logic := lcLogic_def.symm ▸
    closure_singleton_le (hdum fun x y : Fin 4 ↦ le_total x y)
  exact absurd (hlc4 (heq ▸ htAxiom_mem_htLogic) (fun k ↦ if k = 0 then (2 : Fin 4) else 1))
    (by decide)
/-- `bdLogic 1 = cpcLogic`. -/ theorem bdLogic_one_eq_cpcLogic : bdLogic 1 = cpcLogic := by
  have hle : bdLogic 1 ≤ cpcLogic := (bdLogic_def 1).symm ▸
    closure_singleton_le (mem_cpcLogic_iff_heytingValid_bool.mpr heytingValid_bool_em)
  refine le_antisymm hle ?_; by_contra hnot
  exact not_heytingValid_fin_three_em <| mem_htLogic_iff_heytingValid_fin_three.mp <|
    le_htLogic_of_lt_cpcLogic (lt_of_le_of_ne hle fun heq ↦ hnot heq.ge) (bdFormula_mem_bdLogic 1)
/-- `bdLogic 2 < htLogic` (`Bool` has depth 2; `Order.ForkPoset` has depth 2 and refutes
`htAxiom`). -/ theorem bdLogic_two_lt_htLogic : bdLogic 2 < htLogic := by
  have hle : bdLogic 2 ≤ htLogic := (bdLogic_def 2).symm ▸ closure_singleton_le (by
    rw [mem_htLogic_iff_kripkeValidOn_bool, kripkeValidOn_bdFormula_iff]; rintro ⟨f, hf⟩
    have h01 := hf (by decide : (0 : Fin 3) < 1); have h12 := hf (by decide : (1 : Fin 3) < 2)
    revert h01 h12; cases f 0 <;> cases f 1 <;> cases f 2 <;> decide)
  have hfork : bdLogic 2 ≤ (HeytAlg.of (OrderDual (UpperSet ForkPoset))).logic :=
    (bdLogic_def 2).symm ▸ closure_singleton_le (by
      rw [HeytAlg.mem_logic_iff, heytingValid_dual_upperSet_iff_kripkeValidOn,
        kripkeValidOn_bdFormula_iff]; rintro ⟨f, hf⟩
      have h01 := hf (by decide : (0 : Fin 3) < 1); have h12 := hf (by decide : (1 : Fin 3) < 2)
      rcases forkPoset_cases (f 1) with h1 | h1 | h1
      · exact not_lt_of_ge (ForkPoset.root_le _) (h1 ▸ h01)
      all_goals rcases forkPoset_cases (f 2) with h2 | h2 | h2 <;> first
        | exact not_lt_of_ge (ForkPoset.root_le _) (h2 ▸ h12) | exact lt_irrefl _ (h1 ▸ h2 ▸ h12)
        | exact ForkPoset.not_left_le_right (h1 ▸ h2 ▸ h12.le)
        | exact ForkPoset.not_right_le_left (h1 ▸ h2 ▸ h12.le))
  exact lt_of_le_of_ne hle fun heq ↦ not_kripkeValidOn_forkPoset_htAxiom <|
    (heytingValid_dual_upperSet_iff_kripkeValidOn _).mp (hfork (heq ▸ htAxiom_mem_htLogic))
private noncomputable def propBool (P : Prop) : Bool := let _ := Classical.propDecidable P; decide P
private lemma propBool_eq_true {P : Prop} : propBool P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)
private lemma propBool_eq_false {P : Prop} : propBool P = false ↔ ¬ P := by
  simp [← Bool.not_eq_true, propBool_eq_true]
private lemma propBool_inj {P Q : Prop} (h : propBool P = propBool Q) : P ↔ Q := by
  simpa [propBool_eq_true] using congrArg (· = true) h
private lemma propBool_sup {W : Type*} [Preorder W] (X Y : OrderDual (UpperSet W)) (z : W) :
    propBool (z ∈ ofDual (X ⊔ Y)) = (propBool (z ∈ ofDual X) || propBool (z ∈ ofDual Y)) :=
  Bool.eq_iff_iff.mpr (by simp [propBool_eq_true])
private lemma propBool_inf {W : Type*} [Preorder W] (X Y : OrderDual (UpperSet W)) (z : W) :
    propBool (z ∈ ofDual (X ⊓ Y)) = (propBool (z ∈ ofDual X) && propBool (z ∈ ofDual Y)) :=
  Bool.eq_iff_iff.mpr (by simp [propBool_eq_true])
private lemma propBool_himp_eq {W : Type*} [Preorder W] (X Y : OrderDual (UpperSet W)) (x : W)
    (L : List W) (hL : ∀ y : W, x ≤ y ↔ y ∈ L) : propBool (x ∈ ofDual (X ⇨ Y)) =
      L.all fun y ↦ !propBool (y ∈ ofDual X) || propBool (y ∈ ofDual Y) := by
  classical
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    propBool_eq_true, Bool.eq_false_iff, ne_eq, mem_ofDual_himp_iff]
  exact ⟨fun h y hy ↦ if hx : y ∈ ofDual X then Or.inr (h y ((hL y).mpr hy) hx) else Or.inl hx,
    fun h y hxy hx ↦ (h y ((hL y).mp hxy)).elim (absurd hx) id⟩
/-- Root lemma for `Order.ForkPoset`. -/
lemma forkPoset_root_le (x : ForkPoset) : ForkPoset.root ≤ x := ForkPoset.root_le x
/-- Root lemma for `Bool × Bool`. -/
lemma boolProd_bot_le (x : Bool × Bool) : (false, false) ≤ x := by revert x; decide
private lemma heytingHSLe_of_tableHom {W Q : Type*} [PartialOrder W] [HeytingAlgebra Q]
    {r : W} (hr : ∀ w : W, r ≤ w) {n : ℕ} (idx : OrderDual (UpperSet W) → Fin n)
    (val : Fin n → Q) (hbot : val (idx ⊥) = ⊥)
    (hsup : ∀ X Y, val (idx (X ⊔ Y)) = val (idx X) ⊔ val (idx Y))
    (hinf : ∀ X Y, val (idx (X ⊓ Y)) = val (idx X) ⊓ val (idx Y))
    (hhimp : ∀ X Y, val (idx (X ⇨ Y)) = val (idx X) ⇨ val (idx Y))
    (hroot : val (idx (rootOpremum hr)) ≠ ⊤) : HeytingHSLe (OrderDual (UpperSet W)) Q :=
  HeytingHSLe.of_injective (f := ⟨⟨⟨fun X ↦ val (idx X), hsup⟩, hinf⟩, hbot, hhimp⟩)
    (injective_of_isOpremum_apply_ne_top (isOpremum_rootOpremum hr) hroot)
private def forkCode (r l ri : Bool) : Fin 5 :=
  if r then 4 else if l && ri then 3 else if l then 1 else if ri then 2 else 0
private def forkSupT (i j : Fin 5) : Fin 5 := match i.val, j.val with
  | 0, _ => j | _, 0 => i | 4, _ => 4 | _, 4 => 4 | 3, _ => 3 | _, 3 => 3
  | 1, 1 => 1 | 2, 2 => 2 | _, _ => 3
private def forkInfT (i j : Fin 5) : Fin 5 := match i.val, j.val with
  | 0, _ => 0 | _, 0 => 0 | 4, _ => j | _, 4 => i | 3, _ => j | _, 3 => i
  | 1, 1 => 1 | 2, 2 => 2 | _, _ => 0
private def forkHimpT (i j : Fin 5) : Fin 5 := match i.val, j.val with
  | 0, _ => 4 | _, 4 => 4 | 4, _ => j | 1, 1 => 4 | 1, 3 => 4 | 2, 2 => 4 | 2, 3 => 4 | 3, 3 => 4
  | 1, 0 => 2 | 1, 2 => 2 | 2, 0 => 1 | 2, 1 => 1 | 3, 0 => 0 | 3, 1 => 1 | _, _ => 2
private lemma forkCode_tables : ∀ r₁ l₁ ri₁ r₂ l₂ ri₂ : Bool, (!r₁ || (l₁ && ri₁)) = true →
    (!r₂ || (l₂ && ri₂)) = true → forkCode (r₁ || r₂) (l₁ || l₂) (ri₁ || ri₂) =
      forkSupT (forkCode r₁ l₁ ri₁) (forkCode r₂ l₂ ri₂) ∧ forkCode (r₁ && r₂) (l₁ && l₂)
      (ri₁ && ri₂) = forkInfT (forkCode r₁ l₁ ri₁) (forkCode r₂ l₂ ri₂) ∧
    forkCode ((!r₁ || r₂) && ((!l₁ || l₂) && (!ri₁ || ri₂))) (!l₁ || l₂) (!ri₁ || ri₂) =
      forkHimpT (forkCode r₁ l₁ ri₁) (forkCode r₂ l₂ ri₂) := by decide
private noncomputable def forkIdx (X : OrderDual (UpperSet ForkPoset)) : Fin 5 :=
  let _ := Classical.propDecidable; let U := ofDual X
  forkCode (propBool (.root ∈ U)) (propBool (.left ∈ U)) (propBool (.right ∈ U))
private lemma forkUpper_valid (W : UpperSet ForkPoset) : (!propBool (ForkPoset.root ∈ W) ||
    (propBool (ForkPoset.left ∈ W) && propBool (ForkPoset.right ∈ W))) = true := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.eq_false_iff, ne_eq,
    propBool_eq_true]
  exact (Classical.em _).symm.imp_right fun h ↦ ⟨W.upper bot_le h, W.upper bot_le h⟩
private lemma forkIdx_injective : Function.Injective forkIdx := fun X Y h ↦ by
  have hc : ∀ r₁ l₁ ri₁ r₂ l₂ ri₂ : Bool, (!r₁ || (l₁ && ri₁)) = true →
      (!r₂ || (l₂ && ri₂)) = true → forkCode r₁ l₁ ri₁ = forkCode r₂ l₂ ri₂ →
      r₁ = r₂ ∧ l₁ = l₂ ∧ ri₁ = ri₂ := by decide
  obtain ⟨h0, h1, h2⟩ := hc _ _ _ _ _ _ (forkUpper_valid (ofDual X)) (forkUpper_valid (ofDual Y)) h
  apply ofDual.injective; ext z; rcases forkPoset_cases z with rfl | rfl | rfl
  exacts [propBool_inj h0, propBool_inj h1, propBool_inj h2]
private lemma forkIdx_ops (X Y : OrderDual (UpperSet ForkPoset)) :
    forkIdx (X ⊔ Y) = forkSupT (forkIdx X) (forkIdx Y) ∧
    forkIdx (X ⊓ Y) = forkInfT (forkIdx X) (forkIdx Y) ∧
    forkIdx (X ⇨ Y) = forkHimpT (forkIdx X) (forkIdx Y) := by
  have hm := propBool_himp_eq X Y
  have hR := hm .root [.root, .left, .right] fun y ↦ by
    rcases forkPoset_cases y with rfl | rfl | rfl <;> simp
  have hL := hm .left [.left] fun y ↦ ⟨fun h ↦ by rcases forkPoset_cases y with rfl | rfl | rfl <;>
    [exact (ForkPoset.not_left_le_right (h.trans bot_le)).elim; simp;
      exact (ForkPoset.not_left_le_right h).elim], fun h ↦ by simp_all⟩
  have hRi := hm .right [.right] fun y ↦ ⟨fun h ↦ by rcases forkPoset_cases y with rfl | rfl | rfl
    <;> [exact (ForkPoset.not_right_le_left (h.trans bot_le)).elim;
      exact (ForkPoset.not_right_le_left h).elim; simp], fun h ↦ by simp_all⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true] at hR hL hRi
  obtain ⟨h1, h2, h3⟩ := forkCode_tables _ _ _ _ _ _
    (forkUpper_valid (ofDual X)) (forkUpper_valid (ofDual Y))
  exact ⟨by simp only [forkIdx, propBool_sup]; exact h1,
    by simp only [forkIdx, propBool_inf]; exact h2,
    by simp only [forkIdx, hR, hL, hRi]; exact h3⟩
private def forkVal {H : Type*} [HeytingAlgebra H] (a : H) : Fin 5 → H
  | 0 => ⊥ | 1 => aᶜ | 2 => aᶜᶜ | 3 => aᶜ ⊔ aᶜᶜ | 4 => ⊤
private lemma forkVal_sup {H : Type*} [HeytingAlgebra H] (a : H) (i j : Fin 5) :
    forkVal a (forkSupT i j) = forkVal a i ⊔ forkVal a j := by
  fin_cases i <;> fin_cases j <;> simp only [forkVal, forkSupT, Fin.isValue] <;>
    apply le_antisymm <;> simp [le_sup_left, le_sup_right]
private lemma forkVal_inf {H : Type*} [HeytingAlgebra H] (a : H) (i j : Fin 5) :
    forkVal a (forkInfT i j) = forkVal a i ⊓ forkVal a j := by
  fin_cases i <;> fin_cases j <;> simp only [forkVal, forkInfT, Fin.isValue, inf_compl_eq_bot,
    inf_comm aᶜᶜ aᶜ ▸ inf_compl_eq_bot] <;> apply le_antisymm <;>
      simp [le_sup_left, le_sup_right]
private lemma forkVal_himp {H : Type*} [HeytingAlgebra H] (a : H) (i j : Fin 5) :
    forkVal a (forkHimpT i j) = forkVal a i ⇨ forkVal a j := by
  have h1 : aᶜ ⇨ aᶜᶜ = aᶜᶜ := by rw [← himp_bot aᶜ, himp_himp, inf_idem]
  have h2 : aᶜᶜ ⇨ aᶜ = aᶜ := le_antisymm (le_compl_of_inf_le <| ((inf_le_inf_left _
    le_compl_compl).trans (le_inf himp_inf_le inf_le_right)).trans inf_compl_eq_bot.le)
    (le_himp_iff.mpr inf_le_left)
  have h3 : (aᶜ ⊔ aᶜᶜ) ⇨ ⊥ = ⊥ := by rw [himp_bot, compl_sup, inf_compl_eq_bot]
  fin_cases i <;> fin_cases j <;> simp only [forkVal, forkHimpT, Fin.isValue, bot_himp, himp_top,
    top_himp, himp_self, h1, h2, h3, himp_bot aᶜ, himp_bot aᶜᶜ, compl_compl_compl,
    sup_himp_distrib, top_inf_eq, inf_top_eq, himp_eq_top_iff.mpr le_sup_left,
    himp_eq_top_iff.mpr le_sup_right]
private theorem heytingHSLe_fork_of_not_heytingValid_weakEM {H : Type*} [HeytingAlgebra H]
    (hnot : ¬ HeytingValid H (IntFormula.weakEM (.var 0))) :
    HeytingHSLe (OrderDual (UpperSet ForkPoset)) H := by
  rw [heytingValid_iff] at hnot; push Not at hnot; obtain ⟨v, hv⟩ := hnot
  simp only [IntFormula.weakEM_def, IntFormula.eval_or, IntFormula.eval_neg,
    IntFormula.eval_var] at hv
  refine heytingHSLe_of_tableHom forkPoset_root_le forkIdx (forkVal (v 0))
    (by rw [show forkIdx ⊥ = 0 by simp [forkIdx, forkCode, propBool_eq_false.mpr]]; rfl)
    (fun X Y ↦ by rw [(forkIdx_ops X Y).1, forkVal_sup])
    (fun X Y ↦ by rw [(forkIdx_ops X Y).2.1, forkVal_inf])
    (fun X Y ↦ by rw [(forkIdx_ops X Y).2.2, forkVal_himp]) ?_
  have h0 : ForkPoset.root ∉ ofDual (rootOpremum forkPoset_root_le) := (· rfl)
  have h12 : ForkPoset.left ∈ ofDual (rootOpremum forkPoset_root_le) ∧
      ForkPoset.right ∈ ofDual (rootOpremum forkPoset_root_le) := ⟨(by cases ·), (by cases ·)⟩
  rw [show forkIdx (rootOpremum forkPoset_root_le) = 3 by simp [forkIdx, forkCode,
    propBool_eq_false.mpr h0, propBool_eq_true.mpr h12.1, propBool_eq_true.mpr h12.2]]; exact hv
/-- **Jankov-Formula Characterization of `KC`**: `kcLogic` is generated by the Jankov frame
formula of `Order.ForkPoset`. -/ theorem kcLogic_eq_closure_jankovFrameFormula_fork {n : ℕ}
    (e : OrderDual (UpperSet ForkPoset) ≃ Fin n) :
    kcLogic = IntermediateLogic.closure {jankovFrameFormula forkPoset_root_le e} := by
  rw [kcLogic_def]; refine le_antisymm (closure_singleton_le ?_) (closure_singleton_le ?_)
  · rw [IntermediateLogic.mem_iff_heytingClassValid_toVariety]; intro H hH; by_contra hnot
    exact (not_heytingValid_jankovFormula_iff e (isOpremum_rootOpremum forkPoset_root_le)).mpr
      (heytingHSLe_fork_of_not_heytingValid_weakEM hnot)
      (hH _ (IntermediateLogic.subset_closure _ (Set.mem_singleton _)))
  · rw [jankovFrameFormula, jankovFormula_mem_iff_not_le_logic e
      (isOpremum_rootOpremum forkPoset_root_le)]
    exact fun hle ↦ ForkPoset.not_kripkeValidOn_weakEM (p := (0 : ℕ))
      ((heytingValid_dual_upperSet_iff_kripkeValidOn _).mp (hle weakEM_mem_kcLogic))
private def diamCode (b0 b1 b2 b3 : Bool) : Fin 6 := if b0 then 5 else
  if b1 && b2 then 4 else if b1 then 2 else if b2 then 3 else if b3 then 1 else 0
private def diamSupT (i j : Fin 6) : Fin 6 := match i.val, j.val with
  | 0, _ => j | _, 0 => i | 5, _ => 5 | _, 5 => 5 | 4, _ => 4 | _, 4 => 4
  | 1, _ => j | _, 1 => i | 2, 2 => 2 | 3, 3 => 3 | _, _ => 4
private def diamInfT (i j : Fin 6) : Fin 6 := match i.val, j.val with
  | 0, _ => 0 | _, 0 => 0 | 5, _ => j | _, 5 => i | 4, _ => j | _, 4 => i
  | 1, _ => 1 | _, 1 => 1 | 2, 2 => 2 | 3, 3 => 3 | _, _ => 1
private def diamHimpT (i j : Fin 6) : Fin 6 := match i.val, j.val with
  | 0, _ => 5 | _, 5 => 5 | 5, _ => j | 1, 0 => 0 | 1, _ => 5 | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 5
  | 2, 3 => 3 | 2, 4 => 5 | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 2 | 3, 3 => 5 | 3, 4 => 5 | 4, 0 => 0
  | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | _, _ => 5
private def diamValid (b0 b1 b2 b3 : Bool) : Bool :=
  (!b0 || (b1 && b2 && b3)) && (!b1 || b3) && (!b2 || b3)
private lemma diamCode_tables : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool, diamValid a0 a1 a2 a3 = true →
    diamValid b0 b1 b2 b3 = true → diamCode (a0 || b0) (a1 || b1) (a2 || b2) (a3 || b3) =
      diamSupT (diamCode a0 a1 a2 a3) (diamCode b0 b1 b2 b3) ∧ diamCode (a0 && b0) (a1 && b1)
      (a2 && b2) (a3 && b3) = diamInfT (diamCode a0 a1 a2 a3) (diamCode b0 b1 b2 b3) ∧
    diamCode ((!a0 || b0) && ((!a1 || b1) && ((!a2 || b2) && (!a3 || b3)))) (( !a1 || b1) &&
      (!a3 || b3)) ((!a2 || b2) && (!a3 || b3)) (!a3 || b3) =
      diamHimpT (diamCode a0 a1 a2 a3) (diamCode b0 b1 b2 b3) := by decide
private noncomputable def diamIdx (X : OrderDual (UpperSet (Bool × Bool))) : Fin 6 :=
  let _ := Classical.propDecidable; let U := ofDual X
  diamCode (propBool ((false, false) ∈ U)) (propBool ((true, false) ∈ U))
    (propBool ((false, true) ∈ U)) (propBool ((true, true) ∈ U))
private lemma diamUpper_valid (W : UpperSet (Bool × Bool)) :
    diamValid (propBool ((false, false) ∈ W)) (propBool ((true, false) ∈ W))
      (propBool ((false, true) ∈ W)) (propBool ((true, true) ∈ W)) = true := by
  simp only [diamValid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, propBool_eq_true]
  have ok : ∀ {x y : Bool × Bool}, x ≤ y → ¬ x ∈ W ∨ y ∈ W :=
    fun h ↦ (Classical.em _).symm.imp_right (W.upper h)
  refine ⟨⟨(Classical.em _).symm.imp_right fun h ↦ ⟨⟨W.upper (by decide) h,
    W.upper (by decide) h⟩, W.upper (by decide) h⟩, ok (by decide)⟩, ok (by decide)⟩
private lemma diamIdx_injective : Function.Injective diamIdx := fun X Y h ↦ by
  have hc : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool, diamValid a0 a1 a2 a3 = true →
      diamValid b0 b1 b2 b3 = true → diamCode a0 a1 a2 a3 = diamCode b0 b1 b2 b3 →
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by decide
  obtain ⟨h0, h1, h2, h3⟩ := hc _ _ _ _ _ _ _ _
    (diamUpper_valid (ofDual X)) (diamUpper_valid (ofDual Y)) h
  apply ofDual.injective; ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂
  exacts [propBool_inj h0, propBool_inj h2, propBool_inj h1, propBool_inj h3]
private lemma diamIdx_ops (X Y : OrderDual (UpperSet (Bool × Bool))) :
    diamIdx (X ⊔ Y) = diamSupT (diamIdx X) (diamIdx Y) ∧
    diamIdx (X ⊓ Y) = diamInfT (diamIdx X) (diamIdx Y) ∧
    diamIdx (X ⇨ Y) = diamHimpT (diamIdx X) (diamIdx Y) := by
  have hm : ∀ (x : Bool × Bool) (L : List (Bool × Bool)),
      (∀ a b : Bool, x ≤ (a, b) ↔ (a, b) ∈ L) → propBool (x ∈ ofDual (X ⇨ Y)) =
        L.all fun y ↦ !propBool (y ∈ ofDual X) || propBool (y ∈ ofDual Y) :=
    fun x L h ↦ propBool_himp_eq X Y x L fun ⟨a, b⟩ ↦ h a b
  have h0 := hm (false, false) [(false, false), (true, false), (false, true), (true, true)]
    (by decide)
  have h1 := hm (true, false) [(true, false), (true, true)] (by decide)
  have h2 := hm (false, true) [(false, true), (true, true)] (by decide)
  have h3 := hm (true, true) [(true, true)] (by decide)
  simp only [List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3
  obtain ⟨hT1, hT2, hT3⟩ := diamCode_tables _ _ _ _ _ _ _ _
    (diamUpper_valid (ofDual X)) (diamUpper_valid (ofDual Y))
  exact ⟨by simp only [diamIdx, propBool_sup]; exact hT1,
    by simp only [diamIdx, propBool_inf]; exact hT2,
    by simp only [diamIdx, h0, h1, h2, h3]; exact hT3⟩
private def diamVal {Q : Type*} [HeytingAlgebra Q] (x y : Q) : Fin 6 → Q
  | 0 => ⊥ | 1 => x ⊓ y | 2 => x | 3 => y | 4 => x ⊔ y | 5 => ⊤
private lemma diamVal_sup {Q : Type*} [HeytingAlgebra Q] (x y : Q) (i j : Fin 6) :
    diamVal x y (diamSupT i j) = diamVal x y i ⊔ diamVal x y j := by
  have hxy : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  fin_cases i <;> fin_cases j <;> simp only [diamVal, diamSupT, Fin.isValue] <;>
    apply le_antisymm <;> simp [le_sup_left, le_sup_right, inf_le_left, inf_le_right, hxy]
private lemma diamVal_inf {Q : Type*} [HeytingAlgebra Q] (x y : Q) (i j : Fin 6) :
    diamVal x y (diamInfT i j) = diamVal x y i ⊓ diamVal x y j := by
  have hxy : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  fin_cases i <;> fin_cases j <;> simp only [diamVal, diamInfT, Fin.isValue] <;>
    apply le_antisymm <;> simp [inf_le_left, inf_le_right, le_sup_left, le_sup_right, hxy]
private lemma diamVal_himp {Q : Type*} [HeytingAlgebra Q]
    (hsi : HeytingAlgebra.IsSubdirectlyIrreducible Q)
    (hwem : ∀ z : Q, zᶜ ⊔ zᶜᶜ = ⊤) {a b : Q} (hab : (a ⇨ b) ⊔ (b ⇨ a) ≠ ⊤) (i j : Fin 6) :
    diamVal (a ⇨ b) (b ⇨ a) (diamHimpT i j) =
      diamVal (a ⇨ b) (b ⇨ a) i ⇨ diamVal (a ⇨ b) (b ⇨ a) j := by
  have hcb : ∀ z : Q, z ≠ ⊥ → zᶜ = ⊥ := fun z hz ↦ by
    obtain ⟨sQ, hsQ⟩ := hsi; by_contra hne
    have hbc : ∀ u : Q, uᶜ = ⊤ → u = ⊥ :=
      fun u hu ↦ le_bot_iff.mp (by simpa [hu] using inf_compl_eq_bot (a := u))
    exact hsQ.1.ne <| top_le_iff.mp <| (hwem z).symm.trans_le <| sup_le
      (hsQ.2 _ (lt_top_iff_ne_top.mpr fun ht ↦ hz (hbc z ht)))
      (hsQ.2 _ (lt_top_iff_ne_top.mpr fun ht ↦ hne (hbc zᶜ ht)))
  have hfl : ∀ u v : Q, (u ⇨ v) ⇨ (v ⇨ u) = v ⇨ u :=
    fun _ _ ↦ by rw [himp_himp, inf_eq_right.mpr (le_himp_iff.mpr inf_le_left)]
  have hne : ∀ u v : Q, (u ⇨ v) ⊔ (v ⇨ u) ≠ ⊤ → u ⇨ v ≠ ⊥ :=
    fun u v huv h ↦ huv (by rw [h, show v ⇨ u = ⊤ by rw [← hfl u v, h, bot_himp]]; simp)
  have hxne := hne a b hab; have hyne := hne b a (sup_comm (a ⇨ b) (b ⇨ a) ▸ hab)
  have hcne : (a ⇨ b) ⊓ (b ⇨ a) ≠ ⊥ :=
    fun h ↦ hxne <| le_bot_iff.mp <| (le_compl_of_inf_le h.le).trans_eq (hcb _ hyne)
  have hsne : (a ⇨ b) ⊔ (b ⇨ a) ≠ ⊥ := fun h ↦ hxne (le_bot_iff.mp (le_sup_left.trans h.le))
  have hneg0 : ∀ z : Q, z ≠ ⊥ → z ⇨ ⊥ = ⊥ := fun z hz ↦ himp_bot z ▸ hcb z hz
  fin_cases i <;> fin_cases j <;> simp only [diamVal, diamHimpT, Fin.isValue, bot_himp, himp_top,
    top_himp, himp_self, hfl, hneg0 _ hcne, hneg0 _ hxne, hneg0 _ hyne, hneg0 _ hsne,
    himp_inf_distrib, sup_himp_distrib, top_inf_eq, inf_top_eq,
    himp_eq_top_iff.mpr inf_le_left, himp_eq_top_iff.mpr inf_le_right,
    himp_eq_top_iff.mpr (inf_le_left.trans le_sup_left), himp_eq_top_iff.mpr le_sup_left,
    himp_eq_top_iff.mpr le_sup_right]
/-- **Jankov-Formula Characterization of `LC`**: Dummett's prelinearity logic `lcLogic` is
generated by the two Jankov frame formulas of `Order.ForkPoset` and `Bool × Bool`. -/
theorem lcLogic_eq_closure_jankovFrameFormula_fork_diam {n₁ n₂ : ℕ}
    (e₁ : OrderDual (UpperSet ForkPoset) ≃ Fin n₁)
    (e₂ : OrderDual (UpperSet (Bool × Bool)) ≃ Fin n₂) : lcLogic = IntermediateLogic.closure
      {jankovFrameFormula forkPoset_root_le e₁, jankovFrameFormula boolProd_bot_le e₂} := by
  rw [lcLogic_def]; refine le_antisymm (closure_singleton_le ?_) ?_
  · rw [IntermediateLogic.mem_iff_heytingClassValid_toVariety]; intro H hH
    have hv1 := hH _ (IntermediateLogic.subset_closure _ (Set.mem_insert _ _))
    have hv2 := hH _ (IntermediateLogic.subset_closure _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hwemH : HeytingValid H (IntFormula.weakEM (.var 0)) := by_contra fun hnot ↦
      (not_heytingValid_jankovFormula_iff e₁ (isOpremum_rootOpremum
        forkPoset_root_le)).mpr (heytingHSLe_fork_of_not_heytingValid_weakEM hnot) hv1
    by_contra hnotdum; rw [heytingValid_iff] at hnotdum; push Not at hnotdum
    obtain ⟨v, hv⟩ := hnotdum; simp only [IntFormula.dummett_def, IntFormula.eval_or,
      IntFormula.eval_imp, IntFormula.eval_var] at hv
    obtain ⟨F, -, -, hsiF, hsep⟩ := HeytingAlgebra.exists_subdirectlyIrreducible_quotient_separating
      (show ¬ (⊤ ≤ (v 0 ⇨ v 1) ⊔ (v 1 ⇨ v 0)) from fun h ↦ hv (top_le_iff.mp h))
    let π := F.heytingMk; let a := π (v 0) ⇨ π (v 1); let b := π (v 1) ⇨ π (v 0)
    have hwemQ : ∀ z : F.HeytingQuotient, zᶜ ⊔ zᶜᶜ = ⊤ := fun z ↦
      by simpa [IntFormula.weakEM_def] using hwemH.of_surjective F.heytingMk_surjective fun _ ↦ z
    have habQ : a ⊔ b ≠ ⊤ := fun ht ↦ hsep (by rw [map_top, map_sup, map_himp, map_himp, ht])
    have hR0 : (false, false) ∉ ofDual (rootOpremum boolProd_bot_le) := (· rfl)
    have hR12 : (true, false) ∈ ofDual (rootOpremum boolProd_bot_le) ∧
        (false, true) ∈ ofDual (rootOpremum boolProd_bot_le) := ⟨(by cases ·), (by cases ·)⟩
    have hleD := heytingHSLe_of_tableHom boolProd_bot_le diamIdx (diamVal a b)
      (by rw [show diamIdx ⊥ = 0 by simp [diamIdx, diamCode, propBool_eq_false.mpr]]; rfl)
      (fun X Y ↦ by rw [(diamIdx_ops X Y).1, diamVal_sup])
      (fun X Y ↦ by rw [(diamIdx_ops X Y).2.1, diamVal_inf])
      (fun X Y ↦ by rw [(diamIdx_ops X Y).2.2, diamVal_himp hsiF hwemQ habQ])
      (by rw [show diamIdx (rootOpremum boolProd_bot_le) = 4 by simp [diamIdx, diamCode,
        propBool_eq_false.mpr hR0, propBool_eq_true.mpr hR12.1, propBool_eq_true.mpr hR12.2]]
          exact habQ)
    exact (not_heytingValid_jankovFormula_iff e₂ (isOpremum_rootOpremum boolProd_bot_le)).mpr
      (hleD.trans (HeytingHSLe.of_surjective F.heytingMk_surjective)) hv2
  · rw [IntermediateLogic.closure_le]; rintro φ (rfl | rfl) <;>
      rw [SetLike.mem_coe, jankovFrameFormula, jankovFormula_mem_iff_not_le_logic _
        (isOpremum_rootOpremum _)]
    · exact fun hle ↦ ForkPoset.not_kripkeValidOn_dummett (by decide : (0 : ℕ) ≠ 1)
        ((heytingValid_dual_upperSet_iff_kripkeValidOn _).mp (hle dummett_mem_lcLogic))
    · exact fun hle ↦ Order.not_kripkeValidOn_dummett_bool_prod (by decide : (0 : ℕ) ≠ 1)
        ((heytingValid_dual_upperSet_iff_kripkeValidOn _).mp (hle dummett_mem_lcLogic))
/-- **Strict Intermediate Logic Hierarchy and Jankov Frame Witnesses**:
`ipcLogic < kcLogic < lcLogic < htLogic < cpcLogic`, `bdLogic 1 = cpcLogic`,
`bdLogic 2 < htLogic`, exact chain-length characterization of `bdFormula n`, and Jankov frame
characterizations of `kcLogic` and `lcLogic`. -/
theorem dummettLC_smetanichKC_jankovFrame_witness :
    ipcLogic < kcLogic ∧ kcLogic < lcLogic ∧ lcLogic < htLogic ∧ htLogic < cpcLogic ∧
      bdLogic 1 = cpcLogic ∧ bdLogic 2 < htLogic ∧ (∀ (W : Type u) [PartialOrder W] (n : ℕ),
        IntFormula.KripkeValidOn W (bdFormula n) ↔ ¬ ∃ f : Fin (n + 1) → W, StrictMono f) ∧
      (∃ (n₁ n₂ : ℕ) (e₁ : OrderDual (UpperSet ForkPoset) ≃ Fin n₁)
        (e₂ : OrderDual (UpperSet (Bool × Bool)) ≃ Fin n₂),
        kcLogic = IntermediateLogic.closure {jankovFrameFormula forkPoset_root_le e₁} ∧
        lcLogic = IntermediateLogic.closure
          {jankovFrameFormula forkPoset_root_le e₁, jankovFrameFormula boolProd_bot_le e₂}) := by
  classical
  have : Fintype (OrderDual (UpperSet ForkPoset)) := Fintype.ofInjective _ forkIdx_injective
  have : Fintype (OrderDual (UpperSet (Bool × Bool))) := Fintype.ofInjective _ diamIdx_injective
  exact ⟨ipcLogic_lt_kcLogic, kcLogic_lt_lcLogic, lcLogic_lt_htLogic, htLogic_lt_cpcLogic,
    bdLogic_one_eq_cpcLogic, bdLogic_two_lt_htLogic, fun _ _ n ↦ kripkeValidOn_bdFormula_iff n,
    _, _, Fintype.equivFin _, Fintype.equivFin _, kcLogic_eq_closure_jankovFrameFormula_fork _,
    lcLogic_eq_closure_jankovFrameFormula_fork_diam _ _⟩
end IntermediateLogics

/-! ### Section 4: Medvedev's Lattice `𝔐` as a Bounded Distributive Co-Heyting Algebra -/
section MedvedevLattice
open Computability TauCeti.Oracle.Single PaperLib.Oracle.Single

/-- Prepend a Boolean tag bit to an infinite binary sequence. -/
@[expose] def consSeq (b : Bool) (X : ℕ → Bool) : ℕ → Bool | 0 => b | n + 1 => X n
/-- Drop the leading bit of an infinite binary sequence. -/
@[expose] def tailSeq (X : ℕ → Bool) : ℕ → Bool := fun n ↦ X (n + 1)
@[simp] lemma consSeq_zero (b : Bool) (X : ℕ → Bool) : consSeq b X 0 = b := rfl
@[simp] lemma consSeq_succ (b : Bool) (X : ℕ → Bool) (n : ℕ) : consSeq b X (n + 1) = X n := rfl
@[simp] lemma tailSeq_consSeq (b : Bool) (X : ℕ → Bool) : tailSeq (consSeq b X) = X := rfl
/-- Interleave two binary sequences at even and odd indices. -/
@[expose] def joinSeq (X Y : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ if n % 2 = 0 then X (n / 2) else Y (n / 2)
/-- Extract the even-indexed subsequence of `Z`. -/
@[expose] def evenSeq (Z : ℕ → Bool) : ℕ → Bool := fun n ↦ Z (2 * n)
/-- Extract the odd-indexed subsequence of `Z`. -/
@[expose] def oddSeq (Z : ℕ → Bool) : ℕ → Bool := fun n ↦ Z (2 * n + 1)
@[simp] lemma evenSeq_joinSeq (X Y : ℕ → Bool) : evenSeq (joinSeq X Y) = X :=
  funext fun n ↦ by simp [evenSeq, joinSeq]
@[simp] lemma oddSeq_joinSeq (X Y : ℕ → Bool) : oddSeq (joinSeq X Y) = Y := funext fun n ↦ by
  simp [oddSeq, joinSeq, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
@[simp] lemma joinSeq_evenSeq_oddSeq (Z : ℕ → Bool) : joinSeq (evenSeq Z) (oddSeq Z) = Z :=
  funext fun n ↦ by simp only [joinSeq, evenSeq, oddSeq]; split_ifs <;> (congr 1; omega)
/-- Unary-prefix encoding of a program index `e : ℕ` together with an oracle sequence `Z`. -/
@[expose] def encodeCodeSeq (e : ℕ) (Z : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ if n < e then true else if n = e then false else Z (n - (e + 1))
lemma encodeCodeSeq_lt (e : ℕ) (Z : ℕ → Bool) {k : ℕ} (hk : k < e) :
    encodeCodeSeq e Z k = true := by simp [encodeCodeSeq, hk]
lemma encodeCodeSeq_self (e : ℕ) (Z : ℕ → Bool) :
    encodeCodeSeq e Z e = false := by simp [encodeCodeSeq]
lemma encodeCodeSeq_add (e : ℕ) (Z : ℕ → Bool) (n : ℕ) :
    encodeCodeSeq e Z (e + 1 + n) = Z n := by
  simp [encodeCodeSeq, show ¬ (e + 1 + n < e) by omega, show ¬ (e + 1 + n = e) by omega]
/-- Disjoint union `massDisjUnion P Q` (lattice meet `⊓` in Medvedev's lattice). -/
@[expose] def massDisjUnion (P Q : Set (ℕ → Bool)) : Set (ℕ → Bool) :=
  (consSeq false '' P) ∪ (consSeq true '' Q)
/-- Direct product / interleaving `massJoin P Q` (lattice join `⊔` in Medvedev's lattice). -/
@[expose] def massJoin (P Q : Set (ℕ → Bool)) : Set (ℕ → Bool) :=
  {Z : ℕ → Bool | evenSeq Z ∈ P ∧ oddSeq Z ∈ Q}
/-- Brouwerian / co-Heyting difference `massDiff Q P` (`Q \ P` in Medvedev's lattice). -/
@[expose] def massDiff (Q P : Set (ℕ → Bool)) : Set (ℕ → Bool) :=
  {W : ℕ → Bool | ∃ (e : ℕ) (Z : ℕ → Bool), W = encodeCodeSeq e Z ∧
    ∀ Y ∈ P, ∃ h : IsTotalOn (Denumerable.ofNat Code e) (joinSeq Y Z),
      evalTotalSeq (Denumerable.ofNat Code e) (joinSeq Y Z) h ∈ Q}
private noncomputable def primCode {g : ℕ → ℕ} (hg : Primrec g) : Code :=
  (Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hg.to_comp.partrec)).choose
private lemma eval_primCode {g : ℕ → ℕ} (hg : Primrec g) (O : ℕ →. ℕ) (n : ℕ) :
    Code.eval O (primCode hg) n = Part.some (g n) := congrFun
  ((Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hg.to_comp.partrec)).choose_spec O) n
private noncomputable def iteZeroC (a b : ℕ) : Code := primCode <|
  Primrec.ite (Primrec.eq.comp .id (Primrec.const (0 : ℕ))) (.const a) (.const b)
private lemma eval_iteZeroC (a b : ℕ) (O : ℕ →. ℕ) (n : ℕ) :
    Code.eval O (iteZeroC a b) n = Part.some (if n = 0 then a else b) := eval_primCode _ O n
private lemma evalTotalSeq_bit_eq {c₁ c₂ : Code} {X₁ X₂ : ℕ → Bool} {n m : ℕ}
    (heq : Code.eval (boolOracle X₁) c₁ n = Code.eval (boolOracle X₂) c₂ m)
    (h₁ : IsTotalOn c₁ X₁) (h₂ : IsTotalOn c₂ X₂) :
    evalTotalSeq c₁ X₁ h₁ n = evalTotalSeq c₂ X₂ h₂ m := by
  have hm : (Code.eval (boolOracle X₁) c₁ n).get (h₁ n) ∈ Code.eval (boolOracle X₂) c₂ m :=
    heq ▸ Part.get_mem (h₁ n)
  simp only [evalTotalSeq_def, Part.get_eq_of_mem hm (h₂ m)]
private lemma evalTotalSeq_eq_of_eval_eq {c₁ c₂ : Code} {X₁ X₂ : ℕ → Bool}
    (heq : ∀ n, Code.eval (boolOracle X₁) c₁ n = Code.eval (boolOracle X₂) c₂ n)
    (h₂ : IsTotalOn c₂ X₂) :
    ∃ h₁ : IsTotalOn c₁ X₁, evalTotalSeq c₁ X₁ h₁ = evalTotalSeq c₂ X₂ h₂ :=
  ⟨fun n ↦ by rw [heq n]; exact h₂ n, funext fun n ↦ evalTotalSeq_bit_eq (heq n) _ h₂⟩
private lemma eval_comp_total {O : ℕ →. ℕ} {cf cg : Code} {n a : ℕ}
    (ha : Code.eval O cg n = Part.some a) : Code.eval O (Code.comp cf cg) n = Code.eval O cf a :=
  by rw [Code.eval_comp, ha]; exact Part.bind_some _ _
private lemma eval_comp_pair_total {O : ℕ →. ℕ} {cf cg ch : Code} {n a b : ℕ}
    (ha : Code.eval O cg n = Part.some a) (hb : Code.eval O ch n = Part.some b) :
    Code.eval O (Code.comp cf (Code.pair cg ch)) n = Code.eval O cf (Nat.pair a b) := by
  rw [Code.eval_comp, Code.eval_pair, ha, hb,
    show Nat.pair <$> Part.some a <*> Part.some b = Part.some (Nat.pair a b) by simp [Seq.seq]]
  exact Part.bind_some _ _
private lemma eval_univPair {X : ℕ → Bool} {cg ch : Code} {n a b : ℕ}
    (ha : Code.eval (boolOracle X) cg n = Part.some a)
    (hb : Code.eval (boolOracle X) ch n = Part.some b) :
    Code.eval (boolOracle X) (Code.comp Code.universal (Code.pair cg ch)) n =
      Code.eval (boolOracle X) (Denumerable.ofNat Code a) b := by
  rw [eval_comp_pair_total ha hb, show boolOracle X = ((fun k ↦ if X k then 1 else 0) : ℕ → ℕ)
    from funext fun k ↦ by simp [boolOracle_apply], Code.eval_universal]
private lemma eval_oracle_prim {g : ℕ → ℕ} (hg : Primrec g) (X : ℕ → Bool) (n : ℕ) :
    Code.eval (boolOracle X) (Code.comp Code.oracle (primCode hg)) n =
      Part.some (if X (g n) then 1 else 0) := by
  rw [eval_comp_total (eval_primCode hg _ n), Code.eval_oracle, boolOracle_apply]
private lemma unpair_fst_p : Primrec fun p : ℕ ↦ p.unpair.1 := Primrec.fst.comp Primrec.unpair
private lemma unpair_snd_p : Primrec fun p : ℕ ↦ p.unpair.2 := Primrec.snd.comp Primrec.unpair
private lemma medvedev_of_queryMap {P Q : Set (ℕ → Bool)} {g f : ℕ → ℕ} (hg : Primrec g)
    (hf : Primrec f) (hspec : ∀ X ∈ Q, ∃ Y ∈ P,
      ∀ n, (if Y n then 1 else 0) = f (Nat.pair n (if X (g n) then 1 else 0))) :
    MedvedevReducible P Q :=
  let c := Code.comp (primCode hf) (Code.pair (primCode .id) (.comp Code.oracle (primCode hg)))
  ⟨c, fun X hX ↦ by
    obtain ⟨Y, hY, hYeq⟩ := hspec X hX
    have heq : ∀ n, Code.eval (boolOracle X) c n = Part.some (if Y n then 1 else 0) := fun n ↦
      by rw [eval_comp_pair_total (eval_primCode .id _ n) (eval_oracle_prim hg X n),
        eval_primCode hf, id_eq, hYeq n]
    have htot : IsTotalOn c X := fun n ↦ by rw [heq n]; exact trivial
    refine ⟨htot, (show evalTotalSeq c X htot = Y from funext fun n ↦ by
      have hm := Part.get_eq_of_mem (heq n ▸ Part.mem_some _) (htot n)
      simp only [evalTotalSeq_def, hm]; cases Y n <;> simp) ▸ hY⟩⟩
private lemma medvedev_consSeq (b : Bool) (P : Set (ℕ → Bool)) :
    MedvedevReducible (consSeq b '' P) P := by
  refine medvedev_of_queryMap (Primrec.nat_sub.comp .id (.const 1)) (Primrec.ite
    (Primrec.eq.comp unpair_fst_p (.const 0)) (.const (if b then 1 else 0)) unpair_snd_p)
    fun X hX ↦ ⟨consSeq b X, ⟨X, hX, rfl⟩, fun n ↦ ?_⟩
  cases n with | zero => cases b <;> simp [consSeq] | succ k => cases h : X k <;> simp [consSeq, h]
/-- Disjoint union `massDisjUnion P Q` reduces to `P`. -/
theorem medvedevReducible_disjUnion_left (P Q : Set (ℕ → Bool)) :
    MedvedevReducible (massDisjUnion P Q) P :=
  (MedvedevReducible.of_subset Set.subset_union_left).trans (medvedev_consSeq false P)
/-- Disjoint union `massDisjUnion P Q` reduces to `Q`. -/
theorem medvedevReducible_disjUnion_right (P Q : Set (ℕ → Bool)) :
    MedvedevReducible (massDisjUnion P Q) Q :=
  (MedvedevReducible.of_subset Set.subset_union_right).trans (medvedev_consSeq true Q)
/-- Universal meet property of `massDisjUnion`. -/
theorem medvedevReducible_le_disjUnion {R P Q : Set (ℕ → Bool)}
    (hP : MedvedevReducible R P) (hQ : MedvedevReducible R Q) :
    MedvedevReducible R (massDisjUnion P Q) := by
  obtain ⟨c₁, hc₁⟩ := hP; obtain ⟨c₂, hc₂⟩ := hQ; let shC := Code.comp Code.oracle Code.succ
  let c := Code.comp .universal (.pair (.comp (iteZeroC (Encodable.encode (Code.substOracle c₁ shC))
    (Encodable.encode (Code.substOracle c₂ shC))) (.comp .oracle .zero)) (primCode .id))
  have hev : ∀ Z n, Code.eval (boolOracle Z) c n =
      Code.eval (boolOracle (tailSeq Z)) (if Z 0 = false then c₁ else c₂) n := fun Z n ↦ by
    have hsh : Code.eval (boolOracle Z) shC = boolOracle (tailSeq Z) := funext fun k ↦ by
      rw [eval_comp_total (Code.eval_succ k), Code.eval_oracle, boolOracle_apply]; rfl
    rw [eval_univPair (by rw [eval_comp_total (by rw [eval_comp_total (Code.eval_zero n),
      Code.eval_oracle, boolOracle_apply]), eval_iteZeroC]) (eval_primCode .id _ n)]
    cases h0 : Z 0 <;> simp [Code.eval_substOracle, hsh, Denumerable.ofNat_encode]
  refine ⟨c, fun Z hZ ↦ ?_⟩; rcases hZ with ⟨X, hX, rfl⟩ | ⟨Y, hY, rfl⟩
  · obtain ⟨ht, hm⟩ := hc₁ X hX; obtain ⟨_, hs⟩ := evalTotalSeq_eq_of_eval_eq
      (fun n ↦ by have h := hev (consSeq false X) n; simpa using h) ht; exact ⟨_, hs ▸ hm⟩
  · obtain ⟨ht, hm⟩ := hc₂ Y hY; obtain ⟨_, hs⟩ := evalTotalSeq_eq_of_eval_eq
      (fun n ↦ by have h := hev (consSeq true Y) n; simpa using h) ht; exact ⟨_, hs ▸ hm⟩
/-- `P` reduces to `massJoin P Q`. -/
theorem medvedevReducible_join_left (P Q : Set (ℕ → Bool)) :
    MedvedevReducible P (massJoin P Q) :=
  medvedev_of_queryMap (Primrec.nat_mul.comp (.const 2) .id) unpair_snd_p
    fun Z ⟨hE, _⟩ ↦ ⟨evenSeq Z, hE, fun n ↦ by cases h : Z (2 * n) <;> simp [evenSeq, h]⟩
/-- `Q` reduces to `massJoin P Q`. -/
theorem medvedevReducible_join_right (P Q : Set (ℕ → Bool)) :
    MedvedevReducible Q (massJoin P Q) :=
  medvedev_of_queryMap (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 1))
    unpair_snd_p fun Z ⟨_, hO⟩ ↦
      ⟨oddSeq Z, hO, fun n ↦ by cases h : Z (2 * n + 1) <;> simp [oddSeq, h]⟩
/-- Universal join property of `massJoin`. -/
theorem medvedevReducible_join_le {P Q R : Set (ℕ → Bool)}
    (hP : MedvedevReducible P R) (hQ : MedvedevReducible Q R) :
    MedvedevReducible (massJoin P Q) R := by
  obtain ⟨c₁, hc₁⟩ := hP; obtain ⟨c₂, hc₂⟩ := hQ
  have hp : Primrec fun n ↦ if n % 2 = 0 then Encodable.encode c₁ else Encodable.encode c₂ :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0))
      (.const _) (.const _)
  let c := Code.comp .universal (.pair (primCode hp)
    (primCode (Primrec.nat_div.comp .id (.const 2))))
  refine ⟨c, fun X hX ↦ ?_⟩; obtain ⟨h1, hm1⟩ := hc₁ X hX; obtain ⟨h2, hm2⟩ := hc₂ X hX
  have hev : ∀ n, Code.eval (boolOracle X) c n = if n % 2 = 0 then
      Code.eval (boolOracle X) c₁ (n / 2) else Code.eval (boolOracle X) c₂ (n / 2) := fun n ↦ by
    rw [eval_univPair (eval_primCode hp _ n) (eval_primCode _ _ n)]
    split_ifs <;> simp [Denumerable.ofNat_encode]
  have htot : IsTotalOn c X := fun n ↦ by rw [hev n]; split_ifs <;> [exact h1 _; exact h2 _]
  have hseq : evalTotalSeq c X htot = joinSeq (evalTotalSeq c₁ X h1) (evalTotalSeq c₂ X h2) :=
    funext fun n ↦ by by_cases h0 : n % 2 = 0 <;> simp only [joinSeq, h0, ↓reduceIte] <;>
      exact evalTotalSeq_bit_eq (by simpa [h0] using hev n) htot _
  exact ⟨htot, hseq ▸ ⟨by simpa using hm1, by simpa using hm2⟩⟩
/-- Distributivity law `(P ⊔ Q) ⊓ (P ⊔ R) ≤ P ⊔ (Q ⊓ R)` on mass problems. -/
theorem medvedevReducible_le_sup_inf (P Q R : Set (ℕ → Bool)) :
    MedvedevReducible (massDisjUnion (massJoin P Q) (massJoin P R))
      (massJoin P (massDisjUnion Q R)) := by
  let idx : ℕ → ℕ := fun n ↦ if n = 0 then 1
    else if (n - 1) % 2 = 0 then 2 * ((n - 1) / 2) else 2 * ((n - 1) / 2 + 1) + 1
  have hn1 : Primrec (· - 1) := Primrec.nat_sub.comp .id (.const 1)
  have hg : Primrec idx := Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hn1 (.const 2)) (.const 0))
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_div.comp hn1 (.const 2)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp
      (Primrec.nat_div.comp hn1 (.const 2)) (.const 1))) (.const 1)))
  refine medvedev_of_queryMap hg unpair_snd_p fun Z ⟨hE, hO⟩ ↦ ?_
  have st : ∀ b Y, oddSeq Z = consSeq b Y → ∀ n, consSeq b (joinSeq (evenSeq Z) Y) n =
      Z (idx n) := fun b Y hOY n ↦ by
    cases n with | zero => simpa [idx, oddSeq] using (congrFun hOY 0).symm | succ k =>
      simp only [idx, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, consSeq_succ, joinSeq]
      split_ifs <;> [rfl; simpa [oddSeq, consSeq_succ] using (congrFun hOY (k / 2 + 1)).symm]
  rcases hO with ⟨Y, hY, hOY⟩ | ⟨W, hW, hOW⟩ <;>
    [exact ⟨_, Or.inl ⟨joinSeq (evenSeq Z) Y, ⟨by simpa using hE, by simpa using hY⟩, rfl⟩,
      fun n ↦ by simp [st false Y hOY.symm n]⟩;
     exact ⟨_, Or.inr ⟨joinSeq (evenSeq Z) W, ⟨by simpa using hE, by simpa using hW⟩, rfl⟩,
      fun n ↦ by simp [st true W hOW.symm n]⟩]
/-- Co-Heyting adjunction (backward): `Q ≤_s P ⊔ R → Q \ P ≤_s R`. -/
theorem medvedevReducible_diff_le_of_le_join {Q P R : Set (ℕ → Bool)}
    (h : MedvedevReducible Q (massJoin P R)) : MedvedevReducible (massDiff Q P) R := by
  obtain ⟨c, hc⟩ := h; let e := Encodable.encode c
  refine medvedev_of_queryMap (Primrec.nat_sub.comp .id (.const (e + 1))) (Primrec.ite
    (Primrec.nat_lt.comp unpair_fst_p (.const e)) (.const 1) (Primrec.ite
      (Primrec.eq.comp unpair_fst_p (.const e)) (.const 0) unpair_snd_p)) fun Z hZ ↦
    ⟨encodeCodeSeq e Z, ⟨e, Z, rfl, fun Y hY ↦ (Denumerable.ofNat_encode c).symm ▸
      hc (joinSeq Y Z) ⟨by simpa using hY, by simpa using hZ⟩⟩, fun n ↦ by
      simp only [Nat.unpair_pair, encodeCodeSeq]
      by_cases h1 : n < e <;> [simp [h1]; (by_cases h2 : n = e <;> simp [h1, h2])]⟩
/-- Co-Heyting adjunction (forward): `Q \ P ≤_s R → Q ≤_s P ⊔ R`. -/
theorem medvedevReducible_le_join_of_diff_le {Q P R : Set (ℕ → Bool)}
    (h : MedvedevReducible (massDiff Q P) R) : MedvedevReducible Q (massJoin P R) := by
  obtain ⟨d, hd⟩ := h; have hodd : Primrec (2 * · + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 1)
  let oddO := Code.comp Code.oracle (primCode hodd)
  let dNorm := Code.comp (iteZeroC 0 1) (Code.substOracle d oddO)
  let findC := Code.comp (Code.rfind' (.comp dNorm .right)) (.pair .zero .zero)
  have hdiv2 : Primrec fun p : ℕ ↦ p.unpair.2 / 2 := Primrec.nat_div.comp unpair_snd_p (.const 2)
  let cEv := Code.comp Code.oracle (primCode (Primrec.nat_mul.comp (.const 2) hdiv2))
  let cOff := Code.comp dNorm (primCode (Primrec.nat_add.comp
    (Primrec.nat_add.comp unpair_fst_p (.const 1)) hdiv2))
  have hpick : Primrec fun p : ℕ ↦ if p.unpair.2 % 2 = 0 then Encodable.encode cEv else
      Encodable.encode cOff := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp unpair_snd_p
    (.const 2)) (.const 0)) (.const _) (.const _)
  let simB := Code.comp Code.universal (Code.pair (primCode hpick) (primCode .id))
  have hsim : Primrec fun e : ℕ ↦ Encodable.encode
      (Code.substOracle (Denumerable.ofNat Code e) (Code.curry simB e)) :=
    Primrec.encode.comp (Code.primrec₂_substOracle.comp
      ((Primrec.option_getD.comp Primrec.decode (.const Code.zero)).of_eq fun e ↦ by
        simp [Denumerable.decode_eq_ofNat]) (Code.primrec₂_curry.comp (.const simB) .id))
  refine ⟨Code.comp .universal (.pair (.comp (primCode hsim) findC) (primCode .id)),
    fun U ⟨hYU, hZU⟩ ↦ ?_⟩
  let Y := evenSeq U; let Z := oddSeq U; obtain ⟨hdZ, e, Z', hWeq, hspec⟩ := hd Z hZU
  have hdNW : ∀ k, Code.eval (boolOracle U) dNorm k =
      Part.some (if encodeCodeSeq e Z' k then 1 else 0) := fun k ↦ by
    have hsub : Code.eval (boolOracle U) (Code.substOracle d oddO) k =
        Part.some ((Code.eval (boolOracle Z) d k).get (hdZ k)) := by
      rw [Code.eval_substOracle, show Code.eval (boolOracle U) oddO = boolOracle Z from funext
        fun j ↦ eval_oracle_prim hodd U j]; exact Part.eq_some_iff.mpr (Part.get_mem (hdZ k))
    rw [eval_comp_total hsub, eval_iteZeroC, ← congrFun hWeq k, evalTotalSeq_def]
    by_cases hk : (Code.eval (boolOracle Z) d k).get (hdZ k) = 0 <;> simp [hk]
  have hfind : ∀ n, Code.eval (boolOracle U) findC n = Part.some e := fun n ↦ by
    rw [eval_comp_pair_total (Code.eval_zero n) (Code.eval_zero n), Code.eval_rfind']
    let p : ℕ →. Bool := fun k ↦ (fun m ↦ decide (m = 0)) <$>
      Code.eval (boolOracle U) (.comp dNorm .right) (Nat.pair 0 (k + 0))
    have hp : ∀ k, p k = Part.some (decide (encodeCodeSeq e Z' k = false)) := fun k ↦ by
      simp only [p, eval_comp_total (Code.eval_right _), Nat.unpair_pair, Nat.add_zero, hdNW]
      cases encodeCodeSeq e Z' k <;> simp
    have hdom : (Nat.rfind p).Dom :=
      Nat.rfind_dom.mpr ⟨e, by simp [hp, encodeCodeSeq_self], fun {m} _ ↦ by simp [hp]⟩
    have hm := Part.get_mem hdom; have hk_eq : (Nat.rfind p).get hdom = e := le_antisymm
      (not_lt.mp fun h ↦ by simpa [hp, encodeCodeSeq_self] using Nat.rfind_min hm h)
      (not_lt.mp fun h ↦ by simpa [hp, encodeCodeSeq_lt e Z' h] using Nat.rfind_spec hm)
    change (Nat.rfind p).map (· + 0) = Part.some e
    rw [show Nat.rfind p = Part.some e from Part.eq_some_iff.mpr (hk_eq ▸ hm)]; rfl
  have hsimO : Code.eval (boolOracle U) (Code.curry simB e) = boolOracle (joinSeq Y Z') := by
    funext m
    rw [Code.eval_curry, eval_univPair (eval_primCode hpick _ _) (eval_primCode .id _ _),
      Nat.unpair_pair]
    by_cases hp : m % 2 = 0 <;> simp only [hp, ↓reduceIte, Denumerable.ofNat_encode]
    · simp only [cEv, id_eq, Nat.unpair_pair, eval_oracle_prim]
      simp [joinSeq, hp, Y, evenSeq, boolOracle_apply]
    · simp only [cOff, id_eq, Nat.unpair_pair, eval_comp_total (eval_primCode _ _ _)]
      simp [hdNW, encodeCodeSeq_add, boolOracle_apply, joinSeq, hp]
  obtain ⟨htotE, hmemQ⟩ := hspec Y hYU; obtain ⟨htotU, hseq⟩ := evalTotalSeq_eq_of_eval_eq
    (fun n ↦ by rw [eval_univPair (by rw [eval_comp_total (hfind n), eval_primCode hsim])
      (eval_primCode .id _ n), Denumerable.ofNat_encode, Code.eval_substOracle, hsimO]; rfl) htotE
  exact ⟨htotU, hseq ▸ hmemQ⟩
/-- Equivalence relation of mutual Medvedev reducibility on mass problems. -/
@[expose] def medvedevSetoid : Setoid (Set (ℕ → Bool)) where
  r P Q := MedvedevReducible P Q ∧ MedvedevReducible Q P
  iseqv := ⟨fun _ ↦ ⟨.refl _, .refl _⟩, fun h ↦ ⟨h.2, h.1⟩,
    fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩
/-- **Medvedev's Lattice `𝔐`** of mass-problem reducibility degrees. -/
@[expose] def MedvedevDegree : Type := Quotient medvedevSetoid
namespace MedvedevDegree
/-- Canonical quotient projection from a mass problem `P` to its Medvedev degree. -/
@[expose] def mk (P : Set (ℕ → Bool)) : MedvedevDegree := Quotient.mk medvedevSetoid P
instance instLE : LE MedvedevDegree where
  le := Quotient.lift₂ MedvedevReducible fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
@[simp] lemma mk_le_mk_iff {P Q : Set (ℕ → Bool)} : mk P ≤ mk Q ↔ MedvedevReducible P Q := Iff.rfl
instance instPartialOrder : PartialOrder MedvedevDegree where
  le_refl x := Quotient.inductionOn x MedvedevReducible.refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ MedvedevReducible.trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩
instance instBoundedOrder : BoundedOrder MedvedevDegree where
  bot := mk Set.univ; top := mk ∅
  bot_le x := Quotient.inductionOn x fun _ ↦ MedvedevReducible.of_subset (Set.subset_univ _)
  le_top x := Quotient.inductionOn x fun _ ↦ MedvedevReducible.of_subset (Set.empty_subset _)
@[simp] lemma mk_univ_eq_bot : mk Set.univ = ⊥ := rfl
@[simp] lemma mk_empty_eq_top : mk ∅ = ⊤ := rfl
/-- Lattice meet operation on `MedvedevDegree` induced by `massDisjUnion`. -/
@[expose] def infOp : MedvedevDegree → MedvedevDegree → MedvedevDegree :=
  Quotient.lift₂ (fun P Q ↦ mk (massDisjUnion P Q)) fun _ _ _ _ hP hQ ↦ Quotient.sound
    ⟨medvedevReducible_le_disjUnion ((medvedevReducible_disjUnion_left _ _).trans hP.1)
      ((medvedevReducible_disjUnion_right _ _).trans hQ.1), medvedevReducible_le_disjUnion
      ((medvedevReducible_disjUnion_left _ _).trans hP.2)
      ((medvedevReducible_disjUnion_right _ _).trans hQ.2)⟩
/-- Lattice join operation on `MedvedevDegree` induced by `massJoin`. -/
@[expose] def supOp : MedvedevDegree → MedvedevDegree → MedvedevDegree :=
  Quotient.lift₂ (fun P Q ↦ mk (massJoin P Q)) fun _ _ _ _ hP hQ ↦ Quotient.sound
    ⟨medvedevReducible_join_le (hP.1.trans (medvedevReducible_join_left _ _)) (hQ.1.trans
      (medvedevReducible_join_right _ _)), medvedevReducible_join_le (hP.2.trans
      (medvedevReducible_join_left _ _)) (hQ.2.trans (medvedevReducible_join_right _ _))⟩
instance instDistribLattice : DistribLattice MedvedevDegree where
  inf := infOp; sup := supOp
  inf_le_left x y := Quotient.inductionOn₂ x y medvedevReducible_disjUnion_left
  inf_le_right x y := Quotient.inductionOn₂ x y medvedevReducible_disjUnion_right
  le_inf x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ medvedevReducible_le_disjUnion
  le_sup_left x y := Quotient.inductionOn₂ x y medvedevReducible_join_left
  le_sup_right x y := Quotient.inductionOn₂ x y medvedevReducible_join_right
  sup_le x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ medvedevReducible_join_le
  le_sup_inf x y z := Quotient.inductionOn₃ x y z medvedevReducible_le_sup_inf
@[simp] lemma mk_inf (P Q : Set (ℕ → Bool)) : mk P ⊓ mk Q = mk (massDisjUnion P Q) := rfl
@[simp] lemma mk_sup (P Q : Set (ℕ → Bool)) : mk P ⊔ mk Q = mk (massJoin P Q) := rfl
/-- Co-Heyting difference operation on `MedvedevDegree` induced by `massDiff`. -/
@[expose] def sdiffOp : MedvedevDegree → MedvedevDegree → MedvedevDegree :=
  Quotient.lift₂ (fun Q P ↦ mk (massDiff Q P)) fun _ _ _ _ hQ hP ↦ by
    have hd : ∀ {A B C D : Set (ℕ → Bool)}, MedvedevReducible A B → MedvedevReducible D C →
        MedvedevReducible (massDiff A C) (massDiff B D) := fun hA hD ↦
      medvedevReducible_diff_le_of_le_join (hA.trans ((medvedevReducible_le_join_of_diff_le
        (.refl _)).trans (medvedevReducible_join_le (hD.trans (medvedevReducible_join_left _ _))
        (medvedevReducible_join_right _ _)))); exact Quotient.sound ⟨hd hQ.1 hP.2, hd hQ.2 hP.1⟩
/-- **Medvedev's lattice `MedvedevDegree` is a `CoheytingAlgebra`**. -/
instance instCoheytingAlgebra : CoheytingAlgebra MedvedevDegree :=
  CoheytingAlgebra.ofSDiff sdiffOp fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ ↦
    ⟨medvedevReducible_le_join_of_diff_le, medvedevReducible_diff_le_of_le_join⟩
@[simp] lemma mk_sdiff (Q P : Set (ℕ → Bool)) : mk Q \ mk P = mk (massDiff Q P) := rfl
/-- The top element `⊤ = mk ∅` of `MedvedevDegree` is join-irreducible. -/
theorem sup_eq_top_iff {x y : MedvedevDegree} : x ⊔ y = ⊤ ↔ x = ⊤ ∨ y = ⊤ := by
  refine ⟨Quotient.inductionOn₂ x y fun P Q h ↦ by_contra fun hnot ↦ ?_,
    fun h ↦ h.elim (fun hx ↦ by rw [hx, top_sup_eq]) (fun hy ↦ by rw [hy, sup_top_eq])⟩
  push Not at hnot
  obtain ⟨X, hX⟩ : P.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e ↦ hnot.1 (congrArg mk e)
  obtain ⟨Y, hY⟩ : Q.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e ↦ hnot.2 (congrArg mk e)
  exact ((mk_le_mk_iff.mp h.ge).choose_spec (joinSeq X Y)
    ⟨by simpa using hX, by simpa using hY⟩).2
/-- In `MedvedevDegreeᵒᵈ`, every nonzero degree has pseudocomplement `⊥`. -/
theorem dual_compl_eq_bot_of_ne_bot {x : MedvedevDegreeᵒᵈ} (hx : x ≠ ⊥) : xᶜ = ⊥ := by
  by_contra hne
  rcases sup_eq_top_iff.mp (congrArg ofDual (inf_compl_eq_bot (a := x))) with h1 | h2
  exacts [hx (ofDual.injective h1), hne (ofDual.injective h2)]
/-- `MedvedevDegreeᵒᵈ` validates Jankov's weak excluded middle `¬p₀ ∨ ¬¬p₀`. -/
theorem heytingValid_dual_weakEM : HeytingValid MedvedevDegreeᵒᵈ (IntFormula.weakEM (.var 0)) :=
  fun v ↦ by
    simp only [IntFormula.weakEM_def, IntFormula.eval_or, IntFormula.eval_neg, IntFormula.eval_var]
    by_cases h : v 0 = ⊥ <;> [simp [h]; (rw [dual_compl_eq_bot_of_ne_bot h]; simp)]
/-- `MedvedevDegreeᵒᵈ` validates every theorem of Jankov's intermediate logic `kcLogic`. -/
theorem heytingValid_dual_of_mem_kcLogic {φ : IntFormula ℕ} (hφ : φ ∈ kcLogic) :
    HeytingValid MedvedevDegreeᵒᵈ φ := (show kcLogic ≤ (HeytAlg.of MedvedevDegreeᵒᵈ).logic by
  rw [kcLogic_def, IntermediateLogic.closure_le]; rintro _ rfl; exact heytingValid_dual_weakEM) hφ
/-- The mass problem of noncomputable binary sequences `{X : ℕ → Bool | ¬ Computable X}`. -/
@[expose] def noncomputableMassProblem : Set (ℕ → Bool) := {X : ℕ → Bool | ¬ Computable X}
/-- Strict intermediate degree witness `⊥ < mk noncomputableMassProblem < ⊤`. -/
theorem bot_lt_noncomputable_lt_top : (⊥ : MedvedevDegree) < mk noncomputableMassProblem ∧
      mk noncomputableMassProblem < (⊤ : MedvedevDegree) := by
  classical
  have hne : noncomputableMassProblem.Nonempty := by
    obtain ⟨_, _, ⟨Y, hY⟩, -, hnot⟩ := Computability.exists_not_muchnikReducible
    refine ⟨Y, fun hc ↦ hnot fun X _ ↦ ⟨Y, hY, Code.turingReducible_iff_exists_code.mpr ?_⟩⟩
    obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp ((Primrec.ite
      (Primrec.eq.comp .id (.const true)) (.const 1) (.const 0)).to_comp.comp hc).partrec)
    exact ⟨c, by rw [hc, ← boolOracle_eq_toSet_oracle]; funext n; simp [boolOracle_apply]⟩
  refine ⟨lt_of_le_of_ne bot_le fun heq ↦ ?_, lt_of_le_of_ne le_top fun heq ↦ ?_⟩
  · let z : ℕ → Bool := fun _ ↦ false
    obtain ⟨c, hc⟩ : MedvedevReducible noncomputableMassProblem Set.univ := mk_le_mk_iff.mp heq.ge
    obtain ⟨htot, hmem⟩ := hc z trivial
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (Code.isSome_toPartrecCode?_iff.mpr
      (Code.isQueryFree_substOracle_iff.mpr (Or.inr Code.isQueryFree_zero)))
    have hpart : Computable fun n ↦ (Code.eval (boolOracle z) c n).get (htot n) :=
      Partrec.nat_iff.mpr <| (Nat.Partrec.Code.exists_code.mpr ⟨p, rfl⟩).of_eq fun n ↦ by
        rw [← Code.eval_eq_of_toPartrecCode?_eq_some hp (boolOracle z), Code.eval_substOracle,
          show Code.eval (boolOracle z) Code.zero = boolOracle z from funext fun k ↦ by
            simp [Code.eval_zero, boolOracle_apply]]; exact Part.eq_some_iff.mpr (Part.get_mem _)
    exact hmem ((((Primrec.ite (Primrec.eq.comp .id (.const (0 : ℕ))) (.const false)
      (.const true)).to_comp).comp hpart).of_eq fun n ↦ by
        by_cases h0 : (Code.eval (boolOracle z) c n).get (htot n) = 0
        <;> simp [evalTotalSeq_def, h0])
  · obtain ⟨X, hX⟩ := hne; obtain ⟨c, hc⟩ := mk_le_mk_iff.mp heq.ge; exact (hc X hX).2
/-- `MedvedevDegreeᵒᵈ` refutes classical excluded middle `p₀ ∨ ¬p₀`. -/
theorem not_heytingValid_dual_em :
    ¬ HeytingValid MedvedevDegreeᵒᵈ ((IntFormula.var 0).or (IntFormula.var 0).neg) := fun hval ↦ by
  let x : MedvedevDegreeᵒᵈ := toDual (mk noncomputableMassProblem)
  have hxbot : x ≠ ⊥ := fun h ↦ bot_lt_noncomputable_lt_top.2.ne (congrArg ofDual h)
  have htop := hval (fun _ ↦ x)
  simp only [IntFormula.eval_or, IntFormula.eval_neg, IntFormula.eval_var,
    dual_compl_eq_bot_of_ne_bot hxbot, sup_bot_eq] at htop
  exact bot_lt_noncomputable_lt_top.1.ne' (congrArg ofDual htop)
end MedvedevDegree
/-- **Medvedev's Lattice as a Brouwerian Distributive Lattice**: `MedvedevDegree` carries a
`CoheytingAlgebra` structure (making `MedvedevDegreeᵒᵈ` a `HeytingAlgebra`), validates every
theorem of Jankov's logic `kcLogic`, refutes classical excluded middle, and admits a strict
three-degree chain `⊥ < x < ⊤`. -/ theorem medvedevMassProblem_brouwerianDistLattice :
    (∀ φ ∈ kcLogic, HeytingValid MedvedevDegreeᵒᵈ φ) ∧
      ¬ HeytingValid MedvedevDegreeᵒᵈ ((IntFormula.var 0).or (IntFormula.var 0).neg) ∧
      (∃ x : MedvedevDegree, (⊥ : MedvedevDegree) < x ∧ x < (⊤ : MedvedevDegree)) :=
  ⟨fun _ hφ ↦ MedvedevDegree.heytingValid_dual_of_mem_kcLogic hφ,
   MedvedevDegree.not_heytingValid_dual_em,
   ⟨MedvedevDegree.mk MedvedevDegree.noncomputableMassProblem,
    MedvedevDegree.bot_lt_noncomputable_lt_top⟩⟩
end MedvedevLattice

end Logic.LindstromFaginJankov
