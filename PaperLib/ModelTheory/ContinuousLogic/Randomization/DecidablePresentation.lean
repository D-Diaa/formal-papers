module

public import PaperLib.ModelTheory.Decidability.FormulaCoding
public import PaperLib.ModelTheory.ContinuousLogic.Randomization.Presentation
public import PaperLib.ModelTheory.ContinuousLogic.Randomization.RatSimple

import Mathlib.Computability.Halting
import Mathlib.Data.List.GetD

/-!
# Decidable Presentations of Structures and Aware Computable Randomizations

This module formalizes computable and decidable presentations of countable first-order structures
over arbitrary computable languages `ComputableLanguage L`, establishes formula-decoder invariance
for `Presentation.IsComputablePresentation`, `Presentation.IsComputableMap`, and
`Presentation.IsComputableIso`, constructs the induced presentation on `[0, 1)` from any surjective
enumeration, and proves **Cuervo Ovalle–Goldbring's characterization**: a countable discrete
`L`-structure `M` admits a decidable presentation if and only if its Borel randomization over
`([0, 1), unitIcoMeasure)` admits an aware computable presentation.

## Main declarations

- `PaperLib.FirstOrder.Language.IsComputableEnumeration`,
  `PaperLib.FirstOrder.Language.HasComputablePresentation`,
  `PaperLib.FirstOrder.Language.IsDecidableEnumeration`,
  `PaperLib.FirstOrder.Language.HasDecidablePresentation`:
  computable and decidable enumerations/presentations over any `ComputableLanguage L`, together
  with atomic-tag characterization, `HasDecidablePresentation.hasComputablePresentation`,
  and isomorphism invariance (`Equiv.hasComputablePresentation_iff`,
  `Equiv.hasDecidablePresentation_iff`).
- `PaperLib.FirstOrder.Language.Randomization.BTermCode.fold`,
  `PaperLib.FirstOrder.Language.Randomization.BTermCode.computable_fold`,
  `PaperLib.FirstOrder.Language.Randomization.BTermCode.mapEvent`,
  `PaperLib.FirstOrder.Language.Randomization.Presentation.evalBTerm_mapEvent`,
  `Presentation.IsComputablePresentation.of_computable_decoder`,
  `Presentation.IsComputableMap.of_computable_decoder`,
  `Presentation.IsComputableIso.of_computable_decoder`:
  structural recursion on `BTermCode` and invariance of computable presentations, maps, and
  isomorphisms under computable formula-code translations.
- `PaperLib.FirstOrder.Language.Randomization.inducedPresentation`,
  `PaperLib.FirstOrder.Language.Randomization.isComputablePresentation_inducedPresentation`,
  `PaperLib.FirstOrder.Language.Randomization.isAware_inducedPresentation`,
  `hasDecidablePresentation_of_isAware_isComputablePresentation`,
  `hasDecidablePresentation_iff_exists_isAware_isComputablePresentation`:
  induced `[0, 1)` presentation and Cuervo Ovalle–Goldbring's characterization theorem.
- `PaperLib.FirstOrder.Language.Randomization.hasDecidablePresentation_empty_bool`,
  `PaperLib.FirstOrder.Language.Randomization.exists_isAware_isComputablePresentation_empty_bool`,
  `PaperLib.FirstOrder.Language.Randomization.exists_nontrivial_not_hasComputablePresentation`:
  nontrivial positive and negative separation witnesses.

## References

- I. Ben Yaacov and H. J. Keisler, *Randomizations of models as metric structures*,
  Confluentes Math. 1 (2009), no. 2, 197–223, DOI `10.1142/S1793744209000080`.
- N. Cuervo Ovalle and I. Goldbring, *Computable presentations of randomizations*,
  J. Symbolic Logic (2026), DOI `10.1017/jsl.2026.10233`.
- K. Weihrauch, *Computability on computable metric spaces*,
  Theoret. Comput. Sci. 113 (1993), no. 2, 191–210, DOI `10.1016/0304-3975(93)90001-A`.
-/

public section

open _root_.Set _root_.Function _root_.MeasureTheory _root_.Computability
open scoped ENNReal NNReal symmDiff Topology FirstOrder

/-! ### 1. Computable and Decidable Presentations of `L`-Structures -/

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

section ComputableAndDecidablePresentations

/-- A surjective enumeration `e : ℕ → M` is a *computable enumeration* of `M` over a computable
language `L` if its atomic diagram (encoded via `encodeFormula`) is computable. -/
def IsComputableEnumeration (L : Language.{0, 0}) [ComputableLanguage L]
    {M : Type*} [L.Structure M] (e : ℕ → M) : Prop :=
  Function.Surjective e ∧
    ComputablePred fun p : ℕ × List ℕ ↦
      ∃ φ : L.Formula (Fin p.2.length), φ.IsAtomic ∧ encodeFormula φ = p.1 ∧
        φ.Realize (fun i : Fin p.2.length ↦ e p.2[i])

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.IsComputableEnumeration`. -/
theorem isComputableEnumeration_def (L : Language.{0, 0}) [ComputableLanguage L]
    {M : Type*} [L.Structure M] (e : ℕ → M) :
    IsComputableEnumeration L e =
      (Function.Surjective e ∧
        ComputablePred fun p : ℕ × List ℕ ↦
          ∃ φ : L.Formula (Fin p.2.length), φ.IsAtomic ∧ encodeFormula φ = p.1 ∧
            φ.Realize (fun i : Fin p.2.length ↦ e p.2[i])) := by rfl

@[grind =]
theorem isComputableEnumeration_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] {e : ℕ → M} :
    IsComputableEnumeration L e ↔
      Function.Surjective e ∧
        ComputablePred fun p : ℕ × List ℕ ↦
          ∃ φ : L.Formula (Fin p.2.length), φ.IsAtomic ∧ encodeFormula φ = p.1 ∧
            φ.Realize (fun i : Fin p.2.length ↦ e p.2[i]) := by rfl

/-- An `L`-structure `M` *has a computable presentation* if it admits a computable surjective
enumeration `e : ℕ → M`. -/
def HasComputablePresentation (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Prop :=
  ∃ e : ℕ → M, IsComputableEnumeration L e

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.HasComputablePresentation`. -/
theorem hasComputablePresentation_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    HasComputablePresentation L M = ∃ e : ℕ → M, IsComputableEnumeration L e := by rfl

@[grind =]
theorem hasComputablePresentation_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] :
    HasComputablePresentation L M ↔ ∃ e : ℕ → M, IsComputableEnumeration L e := by rfl

/-- A surjective enumeration `e : ℕ → M` is a *decidable enumeration* of `M` over a computable
language `L` if its full elementary diagram (encoded via `encodeFormula`) is computable. -/
@[expose] def IsDecidableEnumeration (L : Language.{0, 0}) [ComputableLanguage L]
    {M : Type*} [L.Structure M] (e : ℕ → M) : Prop :=
  Function.Surjective e ∧
    ComputablePred fun p : ℕ × List ℕ ↦
      ∃ φ : L.Formula (Fin p.2.length), encodeFormula φ = p.1 ∧
        φ.Realize (fun i : Fin p.2.length ↦ e p.2[i])

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.IsDecidableEnumeration`. -/
theorem isDecidableEnumeration_def (L : Language.{0, 0}) [ComputableLanguage L]
    {M : Type*} [L.Structure M] (e : ℕ → M) :
    IsDecidableEnumeration L e =
      (Function.Surjective e ∧
        ComputablePred fun p : ℕ × List ℕ ↦
          ∃ φ : L.Formula (Fin p.2.length), encodeFormula φ = p.1 ∧
            φ.Realize (fun i : Fin p.2.length ↦ e p.2[i])) := by rfl

@[grind =]
theorem isDecidableEnumeration_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] {e : ℕ → M} :
    IsDecidableEnumeration L e ↔
      Function.Surjective e ∧
        ComputablePred fun p : ℕ × List ℕ ↦
          ∃ φ : L.Formula (Fin p.2.length), encodeFormula φ = p.1 ∧
            φ.Realize (fun i : Fin p.2.length ↦ e p.2[i]) := by rfl

/-- An `L`-structure `M` *has a decidable presentation* if it admits a decidable surjective
enumeration `e : ℕ → M`. -/
def HasDecidablePresentation (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Prop :=
  ∃ e : ℕ → M, IsDecidableEnumeration L e

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.HasDecidablePresentation`. -/
theorem hasDecidablePresentation_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    HasDecidablePresentation L M = ∃ e : ℕ → M, IsDecidableEnumeration L e := by rfl

@[grind =]
theorem hasDecidablePresentation_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] :
    HasDecidablePresentation L M ↔ ∃ e : ℕ → M, IsDecidableEnumeration L e := by rfl

/-- Syntactic head-tag characterization of atomic open formulas: `φ : L.Formula α` is atomic if
and only if the outer pair tag of `encodeFormula φ` is `1` (`equalCode`) or `2` (`relCode`). -/
theorem isAtomic_iff_encodeFormula_tag {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] (φ : L.Formula α) :
    φ.IsAtomic ↔ (encodeFormula φ).unpair.1 = 1 ∨ (encodeFormula φ).unpair.1 = 2 := by
  constructor
  · rintro (⟨t₁, t₂⟩ | ⟨R, ts⟩)
    · left; simp [encodeFormula_def, equalCode_def]
    · right; change (encodeBoundedFormula (BoundedFormula.rel R ts)).unpair.1 = 2
      simp [relCode_def]
  · intro htag
    cases φ with
    | falsum => simp [encodeFormula_def, falsumCode_def] at htag
    | equal t₁ t₂ => exact BoundedFormula.IsAtomic.equal t₁ t₂
    | rel R ts => exact BoundedFormula.IsAtomic.rel R ts
    | imp φ₁ φ₂ => simp [encodeFormula_def, impCode_def] at htag
    | all φ₁ => simp [encodeFormula_def, allCode_def] at htag

/-- Every decidable enumeration of `M` is a computable enumeration of `M`. -/
theorem IsDecidableEnumeration.isComputableEnumeration {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] {e : ℕ → M} (h : IsDecidableEnumeration L e) :
    IsComputableEnumeration L e := by
  refine ⟨h.1, ?_⟩
  obtain ⟨decD, hdecD, hdecD_eq⟩ := ComputablePred.computable_iff.mp h.2
  have htag : Computable fun p : ℕ × List ℕ ↦
      decide (p.1.unpair.1 = 1 ∨ p.1.unpair.1 = 2) := by
    have hu1 : Primrec fun p : ℕ × List ℕ ↦ p.1.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
    exact ((Primrec.eq.comp hu1 (Primrec.const 1)).or
      (Primrec.eq.comp hu1 (Primrec.const 2))).decide.to_comp
  refine ComputablePred.computable_iff.mpr ⟨_, Primrec.and.to_comp.comp htag hdecD,
    funext fun ⟨fc, idxs⟩ ↦ propext ?_⟩
  have hspec := eq_iff_iff.mp (congr_fun hdecD_eq (fc, idxs))
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← hspec]
  exact ⟨fun ⟨φ, hat, hφ, hreal⟩ ↦ ⟨hφ ▸ (isAtomic_iff_encodeFormula_tag φ).mp hat, φ, hφ, hreal⟩,
    fun ⟨ht, φ, hφ, hreal⟩ ↦
      ⟨φ, (isAtomic_iff_encodeFormula_tag φ).mpr (hφ.symm ▸ ht), hφ, hreal⟩⟩

/-- Every structure with a decidable presentation has a computable presentation. -/
theorem HasDecidablePresentation.hasComputablePresentation
    {L : Language.{0, 0}} [ComputableLanguage L] {M : Type*} [L.Structure M]
    (h : HasDecidablePresentation L M) : HasComputablePresentation L M :=
  let ⟨e, he⟩ := h
  ⟨e, he.isComputableEnumeration⟩

/-- Any structure with a computable presentation is nonempty. -/
theorem HasComputablePresentation.nonempty {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] (h : HasComputablePresentation L M) : Nonempty M :=
  let ⟨e, _⟩ := h
  ⟨e 0⟩

/-- Any structure with a computable presentation is countable. -/
theorem HasComputablePresentation.countable {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] (h : HasComputablePresentation L M) : Countable M :=
  let ⟨_, he, _⟩ := h
  he.countable

/-- Any structure with a decidable presentation is nonempty. -/
theorem HasDecidablePresentation.nonempty {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] (h : HasDecidablePresentation L M) : Nonempty M :=
  h.hasComputablePresentation.nonempty

/-- Any structure with a decidable presentation is countable. -/
theorem HasDecidablePresentation.countable {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] (h : HasDecidablePresentation L M) : Countable M :=
  h.hasComputablePresentation.countable

/-- Post-composing a computable enumeration with an `L`-isomorphism preserves computability. -/
theorem Equiv.isComputableEnumeration_comp {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N] (g : M ≃[L] N) {e : ℕ → M}
    (he : IsComputableEnumeration L e) : IsComputableEnumeration L (g ∘ e) :=
  ⟨g.surjective.comp he.1, he.2.of_eq fun ⟨_, idxs⟩ ↦ exists_congr fun φ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      (StrongHomClass.realize_formula g φ (v := fun i : Fin idxs.length ↦ e idxs[i])).symm⟩

/-- Post-composing a decidable enumeration with an `L`-isomorphism preserves decidability. -/
theorem Equiv.isDecidableEnumeration_comp {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N] (g : M ≃[L] N) {e : ℕ → M}
    (he : IsDecidableEnumeration L e) : IsDecidableEnumeration L (g ∘ e) :=
  ⟨g.surjective.comp he.1, he.2.of_eq fun ⟨_, idxs⟩ ↦ exists_congr fun φ ↦
    and_congr_right fun _ ↦
      (StrongHomClass.realize_formula g φ (v := fun i : Fin idxs.length ↦ e idxs[i])).symm⟩

/-- `HasComputablePresentation` is invariant under `L`-isomorphism. -/
theorem Equiv.hasComputablePresentation_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N] (g : M ≃[L] N) :
    HasComputablePresentation L M ↔ HasComputablePresentation L N :=
  ⟨fun ⟨e, he⟩ ↦ ⟨g ∘ e, Equiv.isComputableEnumeration_comp g he⟩,
    fun ⟨e, he⟩ ↦ ⟨g.symm ∘ e, Equiv.isComputableEnumeration_comp g.symm he⟩⟩

/-- `HasDecidablePresentation` is invariant under `L`-isomorphism. -/
theorem Equiv.hasDecidablePresentation_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N] (g : M ≃[L] N) :
    HasDecidablePresentation L M ↔ HasDecidablePresentation L N :=
  ⟨fun ⟨e, he⟩ ↦ ⟨g ∘ e, Equiv.isDecidableEnumeration_comp g he⟩,
    fun ⟨e, he⟩ ↦ ⟨g.symm ∘ e, Equiv.isDecidableEnumeration_comp g.symm he⟩⟩

end ComputableAndDecidablePresentations

end PaperLib.FirstOrder.Language

/-! ### 2. Structural Recursion on `BTermCode` and Formula-Decoder Invariance -/

namespace PaperLib.FirstOrder.Language.Randomization

open _root_.FirstOrder _root_.FirstOrder.Language
open PaperLib.FirstOrder.Language PaperLib.MeasureTheory

section DecoderInvariance

namespace BTermCode

/-- Structural catamorphism on `BTermCode`. -/
def fold {σ : Type*} (hspec : ℕ → σ) (hbot htop : σ) (hcompl : σ → σ)
    (hsup hinf : σ → σ → σ) (hevent : ℕ → List ℕ → σ) : BTermCode → σ
  | .spec j => hspec j
  | .bot => hbot
  | .top => htop
  | .compl t => hcompl (t.fold hspec hbot htop hcompl hsup hinf hevent)
  | .sup t₁ t₂ => hsup (t₁.fold hspec hbot htop hcompl hsup hinf hevent)
      (t₂.fold hspec hbot htop hcompl hsup hinf hevent)
  | .inf t₁ t₂ => hinf (t₁.fold hspec hbot htop hcompl hsup hinf hevent)
      (t₂.fold hspec hbot htop hcompl hsup hinf hevent)
  | .event c args => hevent c args

@[simp, grind =] theorem fold_spec {σ : Type*} (hspec : ℕ → σ) (hbot htop : σ) (hcompl : σ → σ)
    (hsup hinf : σ → σ → σ) (hevent : ℕ → List ℕ → σ) (j : ℕ) :
    (spec j).fold hspec hbot htop hcompl hsup hinf hevent = hspec j := by rfl

@[simp, grind =] theorem fold_bot {σ : Type*} (hspec : ℕ → σ) (hbot htop : σ) (hcompl : σ → σ)
    (hsup hinf : σ → σ → σ) (hevent : ℕ → List ℕ → σ) :
    bot.fold hspec hbot htop hcompl hsup hinf hevent = hbot := by rfl

@[simp, grind =] theorem fold_top {σ : Type*} (hspec : ℕ → σ) (hbot htop : σ) (hcompl : σ → σ)
    (hsup hinf : σ → σ → σ) (hevent : ℕ → List ℕ → σ) :
    top.fold hspec hbot htop hcompl hsup hinf hevent = htop := by rfl

@[simp, grind =] theorem fold_compl {σ : Type*} (hspec : ℕ → σ) (hbot htop : σ) (hcompl : σ → σ)
    (hsup hinf : σ → σ → σ) (hevent : ℕ → List ℕ → σ) (t : BTermCode) :
    (compl t).fold hspec hbot htop hcompl hsup hinf hevent =
      hcompl (t.fold hspec hbot htop hcompl hsup hinf hevent) := by rfl

@[simp, grind =] theorem fold_sup {σ : Type*} (hspec : ℕ → σ) (hbot htop : σ) (hcompl : σ → σ)
    (hsup hinf : σ → σ → σ) (hevent : ℕ → List ℕ → σ) (t₁ t₂ : BTermCode) :
    (sup t₁ t₂).fold hspec hbot htop hcompl hsup hinf hevent =
      hsup (t₁.fold hspec hbot htop hcompl hsup hinf hevent)
        (t₂.fold hspec hbot htop hcompl hsup hinf hevent) := by rfl

@[simp, grind =] theorem fold_inf {σ : Type*} (hspec : ℕ → σ) (hbot htop : σ) (hcompl : σ → σ)
    (hsup hinf : σ → σ → σ) (hevent : ℕ → List ℕ → σ) (t₁ t₂ : BTermCode) :
    (inf t₁ t₂).fold hspec hbot htop hcompl hsup hinf hevent =
      hinf (t₁.fold hspec hbot htop hcompl hsup hinf hevent)
        (t₂.fold hspec hbot htop hcompl hsup hinf hevent) := by rfl

@[simp, grind =] theorem fold_event {σ : Type*} (hspec : ℕ → σ) (hbot htop : σ) (hcompl : σ → σ)
    (hsup hinf : σ → σ → σ) (hevent : ℕ → List ℕ → σ) (c : ℕ) (args : List ℕ) :
    (event c args).fold hspec hbot htop hcompl hsup hinf hevent = hevent c args := by rfl

/-- Structural recursion (`BTermCode.fold`) preserves computability. -/
theorem computable_fold {σ : Type*} [Inhabited σ] [Primcodable σ]
    {hspec : ℕ → σ} (hhspec : Computable hspec) {hbot htop : σ}
    {hcompl : σ → σ} (hhcompl : Computable hcompl)
    {hsup : σ → σ → σ} (hhsup : Computable₂ hsup)
    {hinf : σ → σ → σ} (hhinf : Computable₂ hinf)
    {hevent : ℕ → List ℕ → σ} (hhevent : Computable₂ hevent) :
    Computable (fold hspec hbot htop hcompl hsup hinf hevent) := by
  let F : Unit → ℕ → σ := fun _ n ↦
    (Denumerable.ofNat BTermCode n).fold hspec hbot htop hcompl hsup hinf hevent
  let G : Unit → List σ → Option σ := fun _ acc ↦
    let n := acc.length; let q := (n - 2) / 5; let r := (n - 2) % 5
    some <| if n = 0 then hbot else if n = 1 then htop
      else if r = 0 then hspec q
      else if r = 1 then hcompl (acc.getD q default)
      else if r = 2 then hsup (acc.getD q.unpair.1 default) (acc.getD q.unpair.2 default)
      else if r = 3 then hinf (acc.getD q.unpair.1 default) (acc.getD q.unpair.2 default)
      else hevent q.unpair.1 (Denumerable.ofNat (List ℕ) q.unpair.2)
  have hG : Computable₂ G := by
    have hn : Computable fun p : Unit × List σ ↦ p.2.length :=
      Computable.list_length.comp Computable.snd
    have hm := Primrec.nat_sub.to_comp.comp hn (Computable.const 2)
    have hq := Primrec.nat_div.to_comp.comp hm (Computable.const 5)
    have hr := Primrec.nat_mod.to_comp.comp hm (Computable.const 5)
    have hq1 := Computable.fst.comp (Primrec.unpair.to_comp.comp hq)
    have hq2 := Computable.snd.comp (Primrec.unpair.to_comp.comp hq)
    have hgetQ := (Primrec.list_getD (default : σ)).to_comp.comp Computable.snd hq
    have hget1 := (Primrec.list_getD (default : σ)).to_comp.comp Computable.snd hq1
    have hget2 := (Primrec.list_getD (default : σ)).to_comp.comp Computable.snd hq2
    have hev := hhevent.comp hq1 ((Computable.ofNat (List ℕ)).comp hq2)
    have eqc {f : Unit × List σ → ℕ} (hf : Computable f) (k : ℕ) :=
      Primrec.eq.decide.to_comp.comp hf (Computable.const k)
    exact Computable₂.mk <| (Primrec.option_some.to_comp.comp <|
      Computable.cond (eqc hn 0) (Computable.const hbot) <|
      Computable.cond (eqc hn 1) (Computable.const htop) <|
      Computable.cond (eqc hr 0) (hhspec.comp hq) <|
      Computable.cond (eqc hr 1) (hhcompl.comp hgetQ) <|
      Computable.cond (eqc hr 2) (hhsup.comp hget1 hget2) <|
      Computable.cond (eqc hr 3) (hhinf.comp hget1 hget2) hev).of_eq
      fun ⟨_, _⟩ ↦ by simp only [G, Bool.cond_decide]
  have hF : Computable₂ F := Computable.nat_strong_rec F hG fun _ n ↦ by
    obtain ⟨t, rfl⟩ : ∃ t : BTermCode, n = t.encodeCode :=
      ⟨Denumerable.ofNat BTermCode n, by rw [← encode_eq_encodeCode, Denumerable.encode_ofNat]⟩
    have hget : ∀ k < t.encodeCode,
        ((List.range t.encodeCode).map (F ())).getD k default = F () k := fun k hk ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
    have hFe : ∀ u : BTermCode, F () u.encodeCode =
        u.fold hspec hbot htop hcompl hsup hinf hevent := fun u ↦ by
      simp only [F, ← encode_eq_encodeCode, Denumerable.ofNat_encode]
    have htag : ∀ (q r : ℕ), r < 5 → (5 * q + (r + 2) ≠ 0) ∧ (5 * q + (r + 2) ≠ 1) ∧
        (5 * q + (r + 2) - 2) / 5 = q ∧ (5 * q + (r + 2) - 2) % 5 = r :=
      fun q r _ ↦ ⟨by omega, by omega, by omega, by omega⟩
    have hp1 (a b r : ℕ) : a < 5 * Nat.pair a b + (r + 2) :=
      (Nat.left_le_pair a b).trans_lt (by omega)
    have hp2 (a b r : ℕ) : b < 5 * Nat.pair a b + (r + 2) :=
      (Nat.right_le_pair a b).trans_lt (by omega)
    dsimp only [G]; rw [List.length_map, List.length_range, hFe]; congr 1
    cases t with
    | bot => simp [encodeCode_bot]
    | top => simp [encodeCode_top]
    | spec j =>
      obtain ⟨h0, h1, hq, hr⟩ := htag j 0 (by omega)
      simp only [encodeCode_spec, h0, h1, hq, hr, ↓reduceIte]; rfl
    | compl t' =>
      obtain ⟨h0, h1, hq, hr⟩ := htag t'.encodeCode 1 (by omega)
      simp only [encodeCode_compl, h0, h1, hq, hr, ↓reduceIte, Nat.one_ne_zero]
      rw [← encodeCode_compl, hget _ (by simp only [encodeCode_compl]; omega), hFe]; rfl
    | sup t₁ t₂ =>
      obtain ⟨h0, h1, hq, hr⟩ := htag (Nat.pair t₁.encodeCode t₂.encodeCode) 2 (by omega)
      simp only [encodeCode_sup, h0, h1, hq, hr, Nat.unpair_pair, ↓reduceIte,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      rw [← encodeCode_sup,
        hget _ (by simpa only [encodeCode_sup] using hp1 _ _ 2),
        hget _ (by simpa only [encodeCode_sup] using hp2 _ _ 2), hFe, hFe]; rfl
    | inf t₁ t₂ =>
      obtain ⟨h0, h1, hq, hr⟩ := htag (Nat.pair t₁.encodeCode t₂.encodeCode) 3 (by omega)
      simp only [encodeCode_inf, h0, h1, hq, hr, Nat.unpair_pair, ↓reduceIte,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
      rw [← encodeCode_inf,
        hget _ (by simpa only [encodeCode_inf] using hp1 _ _ 3),
        hget _ (by simpa only [encodeCode_inf] using hp2 _ _ 3), hFe, hFe]; rfl
    | event c args =>
      obtain ⟨h0, h1, hq, hr⟩ := htag (Nat.pair c (Encodable.encode args)) 4 (by omega)
      simp only [encodeCode_event, h0, h1, hq, hr, Nat.unpair_pair, Denumerable.ofNat_encode,
        ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff]; rfl
  exact (hF.comp (Computable.const ()) Computable.encode).of_eq fun t ↦ by
    simp only [F, Denumerable.ofNat_encode]

/-- Re-indexes formula-event codes inside a `BTermCode` along `tr : ℕ → ℕ`. -/
def mapEvent (tr : ℕ → ℕ) : BTermCode → BTermCode :=
  fold spec bot top compl sup inf (fun c args ↦ event (tr c) args)

@[simp, grind =] theorem mapEvent_spec (tr : ℕ → ℕ) (j : ℕ) :
    (spec j).mapEvent tr = spec j := by rfl

@[simp, grind =] theorem mapEvent_bot (tr : ℕ → ℕ) : bot.mapEvent tr = bot := by rfl

@[simp, grind =] theorem mapEvent_top (tr : ℕ → ℕ) : top.mapEvent tr = top := by rfl

@[simp, grind =] theorem mapEvent_compl (tr : ℕ → ℕ) (t : BTermCode) :
    (compl t).mapEvent tr = compl (t.mapEvent tr) := by rfl

@[simp, grind =] theorem mapEvent_sup (tr : ℕ → ℕ) (t₁ t₂ : BTermCode) :
    (sup t₁ t₂).mapEvent tr = sup (t₁.mapEvent tr) (t₂.mapEvent tr) := by rfl

@[simp, grind =] theorem mapEvent_inf (tr : ℕ → ℕ) (t₁ t₂ : BTermCode) :
    (inf t₁ t₂).mapEvent tr = inf (t₁.mapEvent tr) (t₂.mapEvent tr) := by rfl

@[simp, grind =] theorem mapEvent_event (tr : ℕ → ℕ) (c : ℕ) (args : List ℕ) :
    (event c args).mapEvent tr = event (tr c) args := by rfl

/-- `BTermCode.mapEvent tr` is computable whenever `tr : ℕ → ℕ` is computable. -/
theorem computable_mapEvent {tr : ℕ → ℕ} (htr : Computable tr) : Computable (mapEvent tr) :=
  computable_fold primrec_spec.to_comp primrec_compl.to_comp primrec₂_sup.to_comp
    primrec₂_inf.to_comp (Computable₂.mk <| primrec₂_event.to_comp.comp
      (htr.comp Computable.fst) Computable.snd)

end BTermCode

namespace Presentation

variable {L : Language} {M : Type*} [L.Structure M]
variable [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]

section SingleSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Evaluating `t.mapEvent tr` under `decode₂` coincides with evaluating `t` under `decode₁`
whenever `∀ c, decode₂ (tr c) = decode₁ c`. -/
theorem evalBTerm_mapEvent (P : Presentation M μ)
    {decode₁ decode₂ : ℕ → Σ n : ℕ, L.Formula (Fin n)} {tr : ℕ → ℕ}
    (hdec : ∀ c : ℕ, decode₂ (tr c) = decode₁ c) (t : BTermCode) :
    P.evalBTerm decode₂ (t.mapEvent tr) = P.evalBTerm decode₁ t := by
  induction t with
  | spec _ | bot | top => simp
  | compl _ ih => simp [ih]
  | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | inf _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | event c args => rw [BTermCode.mapEvent_event, evalBTerm_event, evalBTerm_event, hdec c]

/-- Formula-decoder invariance: if `decode₁` reduces computably to `decode₂` via `tr : ℕ → ℕ`
satisfying `∀ c, decode₂ (tr c) = decode₁ c` and every formula decoded by `decode₂` also appears
in the range of `decode₁`, then any `decode₂`-computable presentation is `decode₁`-computable. -/
theorem IsComputablePresentation.of_computable_decoder {P : Presentation M μ}
    {decode₁ decode₂ : ℕ → Σ n : ℕ, L.Formula (Fin n)} {tr : ℕ → ℕ}
    (htr : Computable tr) (hdec : ∀ c : ℕ, decode₂ (tr c) = decode₁ c)
    (hsurj : ∀ c : ℕ, ∃ c' : ℕ, decode₁ c' = decode₂ c)
    (hP : P.IsComputablePresentation decode₂) :
    P.IsComputablePresentation decode₁ := by
  rw [Presentation.isComputablePresentation_def] at hP ⊢
  rcases hP with ⟨hdense, hK, ⟨fB, hfB, hsB⟩, ⟨fM, hfM, hsM⟩⟩
  classical
  let inv : ℕ → ℕ := fun c ↦ (hsurj c).choose
  have hinv : ∀ c : ℕ, decode₁ (inv c) = decode₂ c := fun c ↦ (hsurj c).choose_spec
  have hdense₁ : DenseRange (P.evalBTerm decode₁) := by
    refine Dense.mono ?_ hdense; rintro _ ⟨t, ht⟩
    exact ⟨t.mapEvent inv, (P.evalBTerm_mapEvent hinv t).trans ht⟩
  have hmap := BTermCode.computable_mapEvent htr
  refine ⟨hdense₁, hK, ⟨fun p ↦ fB (p.1.mapEvent tr, p.2.1.mapEvent tr, p.2.2),
      hfB.comp ((hmap.comp Computable.fst).pair
        ((hmap.comp (Computable.fst.comp Computable.snd)).pair
          (Computable.snd.comp Computable.snd))),
      fun t₁ t₂ ε hε ↦ ?_⟩,
    ⟨fun p ↦ fM (p.1.mapEvent tr, p.2),
      hfM.comp ((hmap.comp Computable.fst).pair Computable.snd), fun t ε hε ↦ ?_⟩⟩
  · simpa only [P.evalBTerm_mapEvent hdec] using hsB (t₁.mapEvent tr) (t₂.mapEvent tr) ε hε
  · simpa only [P.evalBTerm_mapEvent hdec] using hsM (t.mapEvent tr) ε hε

end SingleSpace

section TwoSpaces

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

/-- Formula-decoder invariance for computable maps: if `decode₁` and `decode₂` reduce computably
to each other via `tr₁₂, tr₂₁ : ℕ → ℕ` satisfying `∀ c, decode₂ (tr₁₂ c) = decode₁ c` and
`∀ c, decode₁ (tr₂₁ c) = decode₂ c`, then any `decode₂`-computable map `(FK, FB)` from `P` to `Q`
is also `decode₁`-computable. -/
theorem IsComputableMap.of_computable_decoder {P : Presentation M μ₁} {Q : Presentation M μ₂}
    {decode₁ decode₂ : ℕ → Σ n : ℕ, L.Formula (Fin n)} {tr₁₂ tr₂₁ : ℕ → ℕ}
    (htr₁₂ : Computable tr₁₂) (hdec₁₂ : ∀ c : ℕ, decode₂ (tr₁₂ c) = decode₁ c)
    (htr₂₁ : Computable tr₂₁) (hdec₂₁ : ∀ c : ℕ, decode₁ (tr₂₁ c) = decode₂ c)
    {FK : RandomVar M μ₁ → RandomVar M μ₂} {FB : MeasureAlgebra μ₁ → MeasureAlgebra μ₂}
    (h : IsComputableMap P Q decode₂ FK FB) :
    IsComputableMap P Q decode₁ FK FB := by
  rw [Presentation.isComputableMap_def] at h ⊢
  rcases h with ⟨hK, fB, hfB, hsB⟩
  have hmap₁₂ := BTermCode.computable_mapEvent htr₁₂
  have hmap₂₁ := BTermCode.computable_mapEvent htr₂₁
  refine ⟨hK, fun t ε ↦ (fB (t.mapEvent tr₁₂) ε).mapEvent tr₂₁,
    Computable₂.mk (hmap₂₁.comp (hfB.comp (hmap₁₂.comp Computable.fst) Computable.snd)),
    fun t ε hε ↦ ?_⟩
  rw [← P.evalBTerm_mapEvent hdec₁₂ t, Q.evalBTerm_mapEvent hdec₂₁ (fB (t.mapEvent tr₁₂) ε)]
  exact hsB (t.mapEvent tr₁₂) ε hε

/-- Formula-decoder invariance for computable isomorphisms: if `decode₁` and `decode₂` reduce
computably to each other via `tr₁₂, tr₂₁ : ℕ → ℕ` satisfying `∀ c, decode₂ (tr₁₂ c) = decode₁ c`
and `∀ c, decode₁ (tr₂₁ c) = decode₂ c`, then any `decode₂`-computable isomorphism `(eK, eB)` from
`P` to `Q` is also `decode₁`-computable. -/
theorem IsComputableIso.of_computable_decoder {P : Presentation M μ₁} {Q : Presentation M μ₂}
    {decode₁ decode₂ : ℕ → Σ n : ℕ, L.Formula (Fin n)} {tr₁₂ tr₂₁ : ℕ → ℕ}
    (htr₁₂ : Computable tr₁₂) (hdec₁₂ : ∀ c : ℕ, decode₂ (tr₁₂ c) = decode₁ c)
    (htr₂₁ : Computable tr₂₁) (hdec₂₁ : ∀ c : ℕ, decode₁ (tr₂₁ c) = decode₂ c)
    {eK : RandomVar M μ₁ ≃ RandomVar M μ₂} {eB : MeasureAlgebra μ₁ ≃ MeasureAlgebra μ₂}
    (h : IsComputableIso P Q decode₂ eK eB) :
    IsComputableIso P Q decode₁ eK eB := by
  rw [Presentation.isComputableIso_def] at h ⊢
  rcases h with ⟨hisoK, hisoB, hmeas, hev, hfwd, hbwd⟩
  exact ⟨hisoK, hisoB, hmeas, hev, hfwd.of_computable_decoder htr₁₂ hdec₁₂ htr₂₁ hdec₂₁,
    hbwd.of_computable_decoder htr₁₂ hdec₁₂ htr₂₁ hdec₂₁⟩

end TwoSpaces

end Presentation

end DecoderInvariance

/-! ### 3. Induced Presentations and Cuervo Ovalle–Goldbring Theorem 3.5 -/

section InducedPresentationAndCG

/-- Standard presentation of `RandomVar M unitIcoMeasure` induced by a surjective enumeration
`e : ℕ → M`: $\mathbb{K}$-special points are rational simple random variables pushed forward along
`e`, and $\mathbb{B}$-special points are finite unions of rational half-open intervals. -/
noncomputable def inducedPresentation {M : Type*} [MeasurableSpace M] [DiscreteMeasurableSpace M]
    {e : ℕ → M} (he : Function.Surjective e) : Presentation M unitIcoMeasure where
  kSpecial i := evalRatSimpleOnRV e (Denumerable.ofNat (List ((ℚ × ℚ) × ℕ)) i)
  bSpecial j := evalRatEvent (Denumerable.ofNat (List (ℚ × ℚ)) j)
  dense_kSpecial := denseRange_evalRatSimpleOnRV he

@[simp, grind =] theorem inducedPresentation_kSpecial {M : Type*} [MeasurableSpace M]
    [DiscreteMeasurableSpace M] {e : ℕ → M} (he : Function.Surjective e) (i : ℕ) :
    (inducedPresentation he).kSpecial i =
      evalRatSimpleOnRV e (Denumerable.ofNat (List ((ℚ × ℚ) × ℕ)) i) := by rfl

@[simp, grind =] theorem inducedPresentation_bSpecial {M : Type*} [MeasurableSpace M]
    [DiscreteMeasurableSpace M] {e : ℕ → M} (he : Function.Surjective e) (j : ℕ) :
    (inducedPresentation he).bSpecial j =
      evalRatEvent (Denumerable.ofNat (List (ℚ × ℚ)) j) := by rfl

private def inducedEventRatCode (decD : ℕ × List ℕ → Bool) (c : ℕ) (args : List ℕ) :
    List (ℚ × ℚ) :=
  let ls := (List.range c.unpair.1).map fun k ↦
    Denumerable.ofNat (List ((ℚ × ℚ) × ℕ)) (args.getD k 0)
  ((tupleLevelSets ls).filter fun p ↦ decD (c.unpair.2, p.2)).flatMap Prod.fst

private lemma computable_inducedEventRatCode {decD : ℕ × List ℕ → Bool}
    (hdecD : Computable decD) : Computable₂ (inducedEventRatCode decD) := by
  have hc1 : Computable fun p : ℕ × List ℕ ↦ p.1.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.fst)
  have hc2 : Computable fun p : ℕ × List ℕ ↦ p.1.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.fst)
  have hls : Computable fun p : ℕ × List ℕ ↦
      (List.range p.1.unpair.1).map fun k ↦
        Denumerable.ofNat (List ((ℚ × ℚ) × ℕ)) (p.2.getD k 0) :=
    Computable.list_map (Primrec.list_range.to_comp.comp hc1) <| Computable.to₂ <|
      (Computable.ofNat (List ((ℚ × ℚ) × ℕ))).comp
        ((Primrec.list_getD 0).to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  exact Computable₂.mk <| (computable_list_flatMap
    (computable_list_filter (computable_tupleLevelSets.comp hls)
      (Computable.to₂ <| hdecD.comp ((hc2.comp Computable.fst).pair
        (Computable.snd.comp Computable.snd))))
    (Computable.fst.comp Computable.snd).to₂).of_eq fun _ ↦ rfl

private lemma decD_list_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] {e : ℕ → M} {decD : ℕ × List ℕ → Bool}
    (hdecD_spec : ∀ p : ℕ × List ℕ, decD p = true ↔
      ∃ φ : L.Formula (Fin p.2.length), encodeFormula φ = p.1 ∧
        φ.Realize (fun i : Fin p.2.length ↦ e p.2[i]))
    {n fc : ℕ} {l : List ℕ} {g : Fin n → ℕ} (hlen : l.length = n)
    (hget : ∀ i : Fin l.length, l[i] = g ⟨i.val, hlen ▸ i.isLt⟩) :
    decD (fc, l) = true ↔
      ∃ φ : L.Formula (Fin n), encodeFormula φ = fc ∧ φ.Realize (fun i ↦ e (g i)) := by
  subst hlen
  rw [hdecD_spec]
  simp only [hget]

private lemma decD_ofFn_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] {e : ℕ → M} {decD : ℕ × List ℕ → Bool}
    (hdecD_spec : ∀ p : ℕ × List ℕ, decD p = true ↔
      ∃ φ : L.Formula (Fin p.2.length), encodeFormula φ = p.1 ∧
        φ.Realize (fun i : Fin p.2.length ↦ e p.2[i]))
    (n fc : ℕ) (g : Fin n → ℕ) :
    decD (fc, List.ofFn g) = true ↔
      ∃ φ : L.Formula (Fin n), encodeFormula φ = fc ∧ φ.Realize (fun i ↦ e (g i)) :=
  decD_list_iff hdecD_spec (List.length_ofFn (f := g)) fun i ↦ by simp

private lemma evalRatEvent_inducedEventRatCode {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
    {e : ℕ → M} (he : Function.Surjective e) {decD : ℕ × List ℕ → Bool}
    (hdecD_spec : ∀ p : ℕ × List ℕ, decD p = true ↔
      ∃ φ : L.Formula (Fin p.2.length), encodeFormula φ = p.1 ∧
        φ.Realize (fun i : Fin p.2.length ↦ e p.2[i]))
    (c : ℕ) (args : List ℕ) :
    evalRatEvent (inducedEventRatCode decD c args) =
      (inducedPresentation he).evalBTerm (ComputableLanguage.decodeFormula L) (.event c args) := by
  rw [Presentation.evalBTerm_event]
  have hk : (fun i : Fin (ComputableLanguage.decodeFormula L c).1 ↦
      (inducedPresentation he).kSpecial (args.getD i.1 0)) =
      fun i : Fin (ComputableLanguage.decodeFormula L c).1 ↦ RandomVar.mk unitIcoMeasure
        (evalRatSimpleOn e (Denumerable.ofNat (List ((ℚ × ℚ) × ℕ)) (args.getD i.1 0)))
        (measurable_evalRatSimpleOn e _) :=
    funext fun i ↦ by rw [inducedPresentation_kSpecial, evalRatSimpleOnRV_def]
  rw [hk, eventMap_mk, evalRatEvent_def, MeasureAlgebra.mk_eq_mk_iff]
  suffices hset : evalRatIntervalUnion (inducedEventRatCode decD c args) =
      {ω : UnitIco | (ComputableLanguage.decodeFormula L c).2.Realize
        (fun i : Fin (ComputableLanguage.decodeFormula L c).1 ↦
          evalRatSimpleOn e (Denumerable.ofNat (List ((ℚ × ℚ) × ℕ)) (args.getD i.1 0)) ω)} by
    rw [hset, symmDiff_self, Set.bot_eq_empty, measure_empty]
  rw [inducedEventRatCode,
    evalRatIntervalUnion_filter_tupleLevelSets (P := fun vals ↦ decD (c.unpair.2, vals))]
  ext ω
  simp only [mem_ofPred_eq]
  let g : Fin (ComputableLanguage.decodeFormula L c).1 → ℕ := fun i ↦
    evalRatSimple (Denumerable.ofNat (List ((ℚ × ℚ) × ℕ)) (args.getD i.1 0)) ω
  have hmap : (((List.range c.unpair.1).map fun k ↦
      Denumerable.ofNat (List ((ℚ × ℚ) × ℕ)) (args.getD k 0)).map fun l ↦ evalRatSimple l ω) =
      List.ofFn g := by
    apply List.ext_getElem <;> simp [g, ComputableLanguage.decodeFormula_fst]
  rw [hmap, decD_ofFn_iff hdecD_spec]
  by_cases hcode : isFormulaCode L c.unpair.1 c.unpair.2
  · have henc := ComputableLanguage.encodeFormula_decodeFormula_of_isFormulaCode hcode
    constructor
    · rintro ⟨φ, hφ, hreal⟩
      have hEq : φ = (ComputableLanguage.decodeFormula L c).2 :=
        encodeFormula_injective (hφ.trans henc.symm)
      simpa only [← hEq, evalRatSimpleOn_def] using hreal
    · intro hreal
      exact ⟨(ComputableLanguage.decodeFormula L c).2, henc,
        by simpa only [evalRatSimpleOn_def] using hreal⟩
  · constructor
    · rintro ⟨φ, hφ, _⟩; exact False.elim (hcode ⟨φ, hφ⟩)
    · intro hreal
      have hbot : (ComputableLanguage.decodeFormula L c).2 = ⊥ := by
        have hEq := ComputableLanguage.decodeFormula_of_not_isFormulaCode hcode
        exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      rw [hbot] at hreal
      exact False.elim hreal

/-- Forward construction (Cuervo Ovalle–Goldbring): if `e : ℕ → M` is a decidable enumeration of
`M`, then `inducedPresentation he.1` is a computable presentation of `RandomVar M unitIcoMeasure`
with respect to `ComputableLanguage.decodeFormula L`. -/
theorem isComputablePresentation_inducedPresentation {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
    {e : ℕ → M} (he : IsDecidableEnumeration L e) :
    (inducedPresentation he.1).IsComputablePresentation (ComputableLanguage.decodeFormula L) := by
  obtain ⟨decD, hdecD_comp, hdecD_eq⟩ := ComputablePred.computable_iff.mp he.2
  have hdecD_spec : ∀ p : ℕ × List ℕ, decD p = true ↔
      ∃ φ : L.Formula (Fin p.2.length), encodeFormula φ = p.1 ∧
        φ.Realize (fun i : Fin p.2.length ↦ e p.2[i]) :=
    fun p ↦ (eq_iff_iff.mp (congr_fun hdecD_eq p)).symm
  let P := inducedPresentation he.1
  let toRat : BTermCode → List (ℚ × ℚ) :=
    BTermCode.fold (Denumerable.ofNat (List (ℚ × ℚ))) ratEventBot ratEventTop ratEventCompl
      ratEventUnion ratEventInter (inducedEventRatCode decD)
  have htoRat_comp : Computable toRat :=
    BTermCode.computable_fold (Computable.ofNat (List (ℚ × ℚ))) computable_ratEventCompl
      computable_ratEventUnion computable_ratEventInter (computable_inducedEventRatCode hdecD_comp)
  have htoRat_eval : ∀ t : BTermCode,
      evalRatEvent (toRat t) = P.evalBTerm (ComputableLanguage.decodeFormula L) t := fun t ↦ by
    induction t with
    | spec j => simp only [toRat, BTermCode.fold_spec, Presentation.evalBTerm_spec, P,
        inducedPresentation_bSpecial]
    | bot => simp only [toRat, BTermCode.fold_bot, evalRatEvent_bot, Presentation.evalBTerm_bot]
    | top => simp only [toRat, BTermCode.fold_top, evalRatEvent_top, Presentation.evalBTerm_top]
    | compl t ih => simp only [toRat, BTermCode.fold_compl, evalRatEvent_compl, ih,
        Presentation.evalBTerm_compl]
    | sup t₁ t₂ ih₁ ih₂ =>
      simp only [toRat, BTermCode.fold_sup, evalRatEvent_union, ih₁, ih₂,
        Presentation.evalBTerm_sup]
    | inf t₁ t₂ ih₁ ih₂ =>
      simp only [toRat, BTermCode.fold_inf, evalRatEvent_inter, ih₁, ih₂,
        Presentation.evalBTerm_inf]
    | event c args => exact evalRatEvent_inducedEventRatCode he.1 hdecD_spec c args
  let φNe : L.Formula (Fin 2) := ∼((Term.var (0 : Fin 2) : L.Term (Fin 2)).equal (Term.var 1))
  let cNe : ℕ := Nat.pair 2 (encodeFormula φNe)
  have hfK : Computable fun p : ℕ × ℕ × ℚ ↦
      ratIntervalUnionMeasure (toRat (.event cNe [p.1, p.2.1])) :=
    computable_ratIntervalUnionMeasure.comp <| htoRat_comp.comp <|
      BTermCode.primrec₂_event.to_comp.comp (Computable.const cNe)
        (Computable.list_cons.comp Computable.fst
          (Computable.list_cons.comp (Computable.fst.comp Computable.snd) (Computable.const [])))
  have hfB : Computable fun p : BTermCode × BTermCode × ℚ ↦
      ratIntervalUnionMeasure (ratEventSymmDiff (toRat p.1) (toRat p.2.1)) :=
    computable_ratIntervalUnionMeasure.comp <| computable_ratEventSymmDiff.comp
      (htoRat_comp.comp Computable.fst) (htoRat_comp.comp (Computable.fst.comp Computable.snd))
  have hfM : Computable fun p : BTermCode × ℚ ↦ ratIntervalUnionMeasure (toRat p.1) :=
    computable_ratIntervalUnionMeasure.comp (htoRat_comp.comp Computable.fst)
  rw [Presentation.isComputablePresentation_def]
  refine ⟨Presentation.denseRange_evalBTerm_of_dense_bSpecial denseRange_evalRatEvent _,
    ⟨_, hfK, fun i j ε hε ↦ ?_⟩, ⟨_, hfB, fun t₁ t₂ ε hε ↦ ?_⟩, ⟨_, hfM, fun t ε hε ↦ ?_⟩⟩
  · have hev : P.evalBTerm (ComputableLanguage.decodeFormula L) (.event cNe [i, j]) =
        eventMap φNe ![P.kSpecial i, P.kSpecial j] := by
      rw [Presentation.evalBTerm_event, ComputableLanguage.decodeFormula_pair_encodeFormula φNe]
      refine congrArg (eventMap φNe) (funext fun k ↦ ?_)
      fin_cases k <;> rfl
    have hdist : dist (P.kSpecial i) (P.kSpecial j) =
        (ratIntervalUnionMeasure (toRat (.event cNe [i, j])) : ℝ) := by
      rw [← eventMap_ne_measure_toReal (L := L), ← hev, ← htoRat_eval, evalRatEvent_measure_toReal]
    rw [hdist, sub_self, abs_zero]; exact Rat.cast_pos.mpr hε
  · have hdist : dist (P.evalBTerm (ComputableLanguage.decodeFormula L) t₁)
        (P.evalBTerm (ComputableLanguage.decodeFormula L) t₂) =
        (ratIntervalUnionMeasure (ratEventSymmDiff (toRat t₁) (toRat t₂)) : ℝ) := by
      rw [MeasureAlgebra.dist_eq, ← htoRat_eval t₁, ← htoRat_eval t₂, ← evalRatEvent_symmDiff,
        evalRatEvent_measure_toReal]
    rw [hdist, sub_self, abs_zero]; exact Rat.cast_pos.mpr hε
  · rw [← htoRat_eval t, evalRatEvent_measure_toReal, sub_self, abs_zero]
    exact Rat.cast_pos.mpr hε

/-- Whenever `inducedPresentation he` is a computable presentation of `RandomVar M unitIcoMeasure`,
it is aware. -/
theorem isAware_inducedPresentation_of_isComputablePresentation
    {L : Language} {M : Type*} [L.Structure M]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
    {e : ℕ → M} (he : Function.Surjective e)
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)}
    (hP : (inducedPresentation he).IsComputablePresentation decodeF) :
    (inducedPresentation he).IsAware := by
  have : Nonempty M := ⟨e 0⟩
  rw [Presentation.isAware_iff_exists_computableSeq_constSet hP]
  refine ⟨fun n ↦ RandomVar.const unitIcoMeasure (e n), ?_, ?_⟩
  · rw [Presentation.isComputableSeq_def]
    refine ⟨fun n _ ↦ @Encodable.encode (List ((ℚ × ℚ) × ℕ)) Denumerable.toEncodable
        (ratSimpleConst n),
      Computable₂.mk <| Computable.encode.comp
        ((computable_ratSimpleConst (α := ℕ)).comp Computable.fst),
      fun n ε hε ↦ ?_⟩
    simp only [inducedPresentation_kSpecial,
      @Denumerable.ofNat_encode (List ((ℚ × ℚ) × ℕ)) _ (ratSimpleConst n),
      evalRatSimpleOnRV_ratSimpleConst, dist_self]
    exact Rat.cast_pos.mpr hε
  · ext x; simp only [Set.mem_range, RandomVar.mem_constSet_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨e n, hn⟩, fun ⟨a, ha⟩ ↦ let ⟨n, hn⟩ := he a; ⟨n, hn ▸ ha⟩⟩

/-- For any decidable enumeration `e : ℕ → M`, `inducedPresentation he.1` is aware. -/
theorem isAware_inducedPresentation {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
    {e : ℕ → M} (he : IsDecidableEnumeration L e) :
    (inducedPresentation he.1).IsAware :=
  isAware_inducedPresentation_of_isComputablePresentation he.1
    (isComputablePresentation_inducedPresentation he)

private lemma abs_measure_toReal_sub_le_dist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (a b : MeasureAlgebra μ) :
    |a.measure.toReal - b.measure.toReal| ≤ dist a b := by
  have hle : ∀ x y : MeasureAlgebra μ, x.measure.toReal - y.measure.toReal ≤ dist x y := by
    intro x y
    induction x using MeasureAlgebra.ind with | _ A hA =>
    induction y using MeasureAlgebra.ind with | _ B hB =>
    rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk, MeasureAlgebra.dist_mk_mk,
      measureReal_def]
    have hsub : A ⊆ B ∪ (A ∆ B) := fun ω hωA ↦ by
      by_cases hωB : ω ∈ B
      · exact Or.inl hωB
      · exact Or.inr (Or.inl ⟨hωA, hωB⟩)
    have hmu : μ A ≤ μ B + μ (A ∆ B) := (measure_mono hsub).trans (measure_union_le _ _)
    have hreal : (μ A).toReal ≤ (μ B).toReal + (μ (A ∆ B)).toReal :=
      (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        hmu).trans_eq (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
    linarith
  exact abs_sub_le_iff.mpr ⟨hle a b, by rw [dist_comm]; exact hle b a⟩

private lemma eventMap_const_measure_toReal {L : Language} {M : Type*} [L.Structure M]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (φ : L.Formula (Fin n)) (v : Fin n → M) :
    (eventMap φ (fun i ↦ RandomVar.const μ (v i))).measure.toReal =
      @ite ℝ (φ.Realize v) (Classical.propDecidable _) 1 0 := by
  have hc : (fun i : Fin n ↦ RandomVar.const μ (v i)) =
      fun i : Fin n ↦ RandomVar.mk μ (fun _ ↦ v i) measurable_const :=
    funext fun i ↦ RandomVar.const_def μ (v i)
  rw [hc, eventMap_mk, MeasureAlgebra.measure_mk]
  by_cases h : φ.Realize v
  · rw [ite_eq_left h, show {ω : Ω | φ.Realize v} = Set.univ by ext; simp [h], measure_univ,
      ENNReal.toReal_one]
  · rw [ite_eq_right h, show {ω : Ω | φ.Realize v} = ∅ by ext; simp [h], measure_empty,
      ENNReal.toReal_zero]

/-- Backward recovery (Cuervo Ovalle–Goldbring, over an arbitrary probability space): if `(Ω, μ)`
is a probability space and `RandomVar M μ` admits an aware computable presentation with respect to
`ComputableLanguage.decodeFormula L`, then `M` has a decidable presentation. -/
theorem hasDecidablePresentation_of_isAware_isComputablePresentation
    {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Presentation M μ} (hcomp : P.IsComputablePresentation (ComputableLanguage.decodeFormula L))
    (haware : P.IsAware) :
    HasDecidablePresentation L M := by
  classical
  have hΩ : Nonempty Ω := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have huniv : (Set.univ : Set Ω) = ∅ := eq_empty_of_forall_notMem fun ω _ ↦ hempty.false ω
    have h1 := measure_univ (μ := μ)
    rw [huniv, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hΩ
  have : Nonempty M := by
    obtain ⟨f, _⟩ := Quotient.exists_rep (P.kSpecial 0)
    exact ⟨f.1 ω₀⟩
  obtain ⟨a, ha_seq, ha_range⟩ :=
    (Presentation.isAware_iff_exists_computableSeq_constSet hcomp).mp haware
  rw [Presentation.isComputableSeq_def] at ha_seq
  obtain ⟨f, hf_comp, hf_spec⟩ := ha_seq
  have ha_mem : ∀ k : ℕ, ∃ x : M, RandomVar.const μ x = a k := fun k ↦
    RandomVar.mem_constSet_iff.mp (ha_range ▸ ⟨k, rfl⟩)
  choose e he using ha_mem
  have he_surj : Function.Surjective e := fun x ↦ by
    obtain ⟨k, hk⟩ := ha_range.symm ▸ (RandomVar.mem_constSet_iff.mpr ⟨x, rfl⟩)
    exact ⟨k, RandomVar.const_injective (μ := μ) ((he k).trans hk)⟩
  rw [Presentation.isComputablePresentation_def] at hcomp
  obtain ⟨approxM, happroxM_comp, happroxM_spec⟩ := hcomp.2.2.2
  let stepEps : ℕ → ℚ := fun n ↦ (1 : ℚ) / (8 * ((n : ℚ) + 1))
  have hstepEps_comp : Computable stepEps :=
    computable_rat_div.comp (Computable.const 1)
      (computable_rat_mul.comp (Computable.const 8)
        (computable_rat_add.comp computable_rat_ofNat (Computable.const 1)))
  let approxArgs : List ℕ → List ℕ := fun idxs ↦
    idxs.map fun k ↦ f k (stepEps idxs.length)
  have happroxArgs_comp : Computable approxArgs :=
    Computable.list_map Computable.id <| Computable.to₂ <|
      hf_comp.comp Computable.snd (hstepEps_comp.comp (Computable.list_length.comp Computable.fst))
  let queryTerm : ℕ × List ℕ → BTermCode := fun p ↦
    BTermCode.event (Nat.pair p.2.length p.1) (approxArgs p.2)
  have hqueryTerm_comp : Computable queryTerm :=
    BTermCode.primrec₂_event.to_comp.comp
      (Primrec₂.natPair.to_comp.comp (Computable.list_length.comp Computable.snd) Computable.fst)
      (happroxArgs_comp.comp Computable.snd)
  obtain ⟨decV, hdecV, hdecV_eq⟩ :=
    ComputablePred.computable_iff.mp (computablePred_isFormulaCode L)
  have hvalid_comp : Computable fun p : ℕ × List ℕ ↦ decV (p.2.length, p.1) :=
    hdecV.comp ((Computable.list_length.comp Computable.snd).pair Computable.fst)
  obtain ⟨decLt, hdecLt, hdecLt_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  have hmeas_gt : Computable fun p : ℕ × List ℕ ↦
      decLt ((1 / 2 : ℚ), approxM (queryTerm p, (1 / 8 : ℚ))) :=
    hdecLt.comp ((Computable.const (1 / 2 : ℚ)).pair
      (happroxM_comp.comp (hqueryTerm_comp.pair (Computable.const (1 / 8 : ℚ)))))
  refine ⟨e, he_surj, ComputablePred.computable_iff.mpr
    ⟨_, Primrec.and.to_comp.comp hvalid_comp hmeas_gt, funext fun ⟨fc, idxs⟩ ↦ propext ?_⟩⟩
  dsimp only
  rw [Bool.and_eq_true, ← eq_iff_iff.mp (congr_fun hdecV_eq (idxs.length, fc)),
    ← eq_iff_iff.mp (congr_fun hdecLt_eq
      ((1 / 2 : ℚ), approxM (queryTerm (fc, idxs), (1 / 8 : ℚ))))]
  dsimp only
  let n := idxs.length
  let consts : Fin n → RandomVar M μ := fun i ↦ RandomVar.const μ (e idxs[i])
  let specials : Fin n → RandomVar M μ := fun i ↦ P.kSpecial (f idxs[i] (stepEps n))
  have happrox_err (φ : L.Formula (Fin n)) :
      |(eventMap φ consts).measure.toReal -
        (approxM (queryTerm (encodeFormula φ, idxs), (1 / 8 : ℚ)) : ℝ)| < (1 / 4 : ℝ) := by
    have hδ_pos : (0 : ℚ) < stepEps n := by dsimp [stepEps]; positivity
    have heval : P.evalBTerm (ComputableLanguage.decodeFormula L)
        (queryTerm (encodeFormula φ, idxs)) = eventMap φ specials := by
      dsimp only [queryTerm, n]
      rw [Presentation.evalBTerm_event, ComputableLanguage.decodeFormula_pair_encodeFormula φ]
      dsimp only
      refine congrArg (eventMap φ) (funext fun i ↦ ?_)
      have hlen : (approxArgs idxs).length = idxs.length := by simp [approxArgs]
      rw [List.getD_eq_getElem _ _ (by omega)]; simp [approxArgs, specials, n]
    have hsum_le : dist (eventMap φ consts) (eventMap φ specials) ≤ (1 / 8 : ℝ) := by
      calc dist (eventMap φ consts) (eventMap φ specials)
          ≤ ∑ i : Fin n, dist (consts i) (specials i) := dist_eventMap_le_sum φ consts specials
        _ ≤ ∑ _ : Fin n, (stepEps n : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            dsimp only [consts, specials]; rw [he]; exact (hf_spec idxs[i] (stepEps n) hδ_pos).le
        _ = (n : ℝ) * (1 / (8 * ((n : ℝ) + 1))) := by simp [stepEps]
        _ ≤ 1 / 8 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
            linarith
    have hm1 := (abs_measure_toReal_sub_le_dist (eventMap φ consts) (eventMap φ specials)).trans
      hsum_le
    have hm2 := happroxM_spec (queryTerm (encodeFormula φ, idxs)) (1 / 8) (by norm_num)
    rw [heval] at hm2
    have h8 : ((1 / 8 : ℚ) : ℝ) = 1 / 8 := by norm_num
    rw [h8] at hm2
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp hm1).1, (abs_lt.mp hm2).1],
      by linarith [(abs_le.mp hm1).2, (abs_lt.mp hm2).2]⟩
  constructor
  · rintro ⟨φ, hφ, htrue⟩
    rw [← hφ]
    refine ⟨⟨φ, rfl⟩, ?_⟩
    have herr := (abs_lt.mp (happrox_err φ)).2
    rw [eventMap_const_measure_toReal, ite_eq_left htrue] at herr
    have hhalf : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    exact Rat.cast_lt (K := ℝ).mp (by rw [hhalf]; linarith)
  · rintro ⟨⟨φ, hφ⟩, hgt⟩
    rw [← hφ] at hgt ⊢
    refine ⟨φ, rfl, ?_⟩
    by_contra hfalse
    have herr := (abs_lt.mp (happrox_err φ)).1
    rw [eventMap_const_measure_toReal, ite_eq_right hfalse] at herr
    have hgtR : (1 / 2 : ℝ) < (approxM (queryTerm (encodeFormula φ, idxs), (1 / 8 : ℚ)) : ℝ) := by
      have := Rat.cast_lt (K := ℝ).mpr hgt; norm_num at this; exact this
    linarith

/-- **Cuervo Ovalle–Goldbring characterization**: a countable discrete `L`-structure `M` over a
computable language `L` has a decidable presentation if and only if its Borel randomization over
`([0, 1), unitIcoMeasure)` has an aware computable presentation. -/
theorem hasDecidablePresentation_iff_exists_isAware_isComputablePresentation
    (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M] :
    HasDecidablePresentation L M ↔
      ∃ P : Presentation M unitIcoMeasure,
        P.IsComputablePresentation (ComputableLanguage.decodeFormula L) ∧ P.IsAware :=
  ⟨fun ⟨_, he⟩ ↦ ⟨inducedPresentation he.1,
      isComputablePresentation_inducedPresentation he, isAware_inducedPresentation he⟩,
    fun ⟨_, hcomp, haware⟩ ↦
      hasDecidablePresentation_of_isAware_isComputablePresentation hcomp haware⟩

end InducedPresentationAndCG

/-! ### 4. Separation and Non-Vacuity Witnesses -/

section SeparationWitnesses

private def evalEmptyBoolTerm (vList bList : List Bool) (tc : ℕ) : Bool :=
  let v := tc.unpair.2
  if v % 2 = 0 then vList.getD (v / 2) false else bList.getD (v / 2) false

private def evalEmptyBoolGödel (vList : List Bool) : ℕ → List Bool → Bool
  | fc, bList =>
    let body := fc.unpair.2
    match fc.unpair.1 with
    | 0 => false
    | 1 => decide (evalEmptyBoolTerm vList bList body.unpair.1 =
        evalEmptyBoolTerm vList bList body.unpair.2)
    | 3 =>
      let c₁ := body.unpair.1; let c₂ := body.unpair.2
      (!(if _ : c₁ < fc then evalEmptyBoolGödel vList c₁ bList else false)) ||
        (if _ : c₂ < fc then evalEmptyBoolGödel vList c₂ bList else false)
    | 4 =>
      if _ : body < fc then
        evalEmptyBoolGödel vList body (bList ++ [false]) &&
          evalEmptyBoolGödel vList body (bList ++ [true])
      else false
    | _ => false
  termination_by fc _ => fc

private lemma computable_evalEmptyBoolGödel :
    Computable fun p : (List Bool × ℕ) × List Bool ↦
      evalEmptyBoolGödel p.1.1 p.1.2 p.2 := by
  have hterm : Primrec fun p : (List Bool × List Bool) × ℕ ↦
      evalEmptyBoolTerm p.1.1 p.1.2 p.2 := by
    have hv : Primrec fun p : (List Bool × List Bool) × ℕ ↦ p.2.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hq : Primrec fun p : (List Bool × List Bool) × ℕ ↦ p.2.unpair.2 / 2 :=
      Primrec.nat_div.comp hv (Primrec.const 2)
    exact (Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp hv (Primrec.const 2)) (Primrec.const 0))
      ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) hq)
      ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) hq)).of_eq
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  let child : (List Bool × List Bool) × ℕ → List ((List Bool × List Bool) × ℕ) := fun s ↦
    let tag := s.2.unpair.1; let body := s.2.unpair.2
    if tag = 3 then [(s.1, body.unpair.1), (s.1, body.unpair.2)]
    else if tag = 4 then
      [((s.1.1, s.1.2 ++ [false]), body), ((s.1.1, s.1.2 ++ [true]), body)]
    else []
  let comb : (List Bool × List Bool) × ℕ → List Bool → Option Bool := fun s bs ↦
    let tag := s.2.unpair.1; let body := s.2.unpair.2
    some <| if tag = 0 then false
      else if tag = 1 then
        decide (evalEmptyBoolTerm s.1.1 s.1.2 body.unpair.1 =
          evalEmptyBoolTerm s.1.1 s.1.2 body.unpair.2)
      else if tag = 3 then (!bs.getD 0 false) || bs.getD 1 false
      else if tag = 4 then bs.getD 0 false && bs.getD 1 false
      else false
  have htag : Primrec fun s : (List Bool × List Bool) × ℕ ↦ s.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hbody : Primrec fun s : (List Bool × List Bool) × ℕ ↦ s.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hchild : Primrec child :=
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.list_cons.comp
        (Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp hbody)))
        (Primrec.list_cons.comp
          (Primrec.fst.pair (Primrec.snd.comp (Primrec.unpair.comp hbody))) (Primrec.const [])))
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
        (Primrec.list_cons.comp
          (((Primrec.fst.comp Primrec.fst).pair
              (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) (Primrec.const false))).pair
            hbody)
          (Primrec.list_cons.comp
            (((Primrec.fst.comp Primrec.fst).pair
                (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) (Primrec.const true))).pair
              hbody)
            (Primrec.const [])))
        (Primrec.const []))
  have hcomb : Primrec₂ comb := by
    have ht : Primrec fun p : ((List Bool × List Bool) × ℕ) × List Bool ↦ p.1.2.unpair.1 :=
      htag.comp Primrec.fst
    have hb : Primrec fun p : ((List Bool × List Bool) × ℕ) × List Bool ↦ p.1.2.unpair.2 :=
      hbody.comp Primrec.fst
    have heq1 := Primrec.eq.decide.comp
      (hterm.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.unpair.comp hb))))
      (hterm.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.unpair.comp hb))))
    exact Primrec₂.mk <| Primrec.option_some.comp <|
      Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.const false) <|
      Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) heq1 <|
      Primrec.ite (Primrec.eq.comp ht (Primrec.const 3))
        (Primrec.or.comp
          (Primrec.not.comp ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)))
          ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 1))) <|
      Primrec.ite (Primrec.eq.comp ht (Primrec.const 4))
        (Primrec.and.comp ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0))
          ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 1)))
        (Primrec.const false)
  have hrec : Primrec fun s : (List Bool × List Bool) × ℕ ↦ evalEmptyBoolGödel s.1.1 s.2 s.1.2 :=
    Primrec.nat_omega_rec' (fun s : (List Bool × List Bool) × ℕ ↦
        evalEmptyBoolGödel s.1.1 s.2 s.1.2)
      (m := fun s ↦ s.2) (l := child) (g := comb) Primrec.snd hchild hcomb
      (fun ⟨_, fc⟩ ⟨_, fc'⟩ hmem ↦ by
        dsimp only [child] at hmem
        by_cases h3 : fc.unpair.1 = 3
        · rw [ite_eq_left h3] at hmem
          have hpair : Nat.pair 3 fc.unpair.2 = fc := by rw [← h3, Nat.pair_unpair]
          rcases List.mem_cons.mp hmem with ⟨_, rfl⟩ | hmem2
          · simpa only [impCode_def, Nat.pair_unpair, hpair] using
              lt_impCode_left fc.unpair.2.unpair.1 fc.unpair.2.unpair.2
          · rcases List.mem_cons.mp hmem2 with ⟨_, rfl⟩ | hnil
            · simpa only [impCode_def, Nat.pair_unpair, hpair] using
                lt_impCode_right fc.unpair.2.unpair.1 fc.unpair.2.unpair.2
            · cases hnil
        · rw [ite_eq_right h3] at hmem
          by_cases h4 : fc.unpair.1 = 4
          · rw [ite_eq_left h4] at hmem
            have hpair : Nat.pair 4 fc.unpair.2 = fc := by rw [← h4, Nat.pair_unpair]
            rcases List.mem_cons.mp hmem with ⟨_, rfl⟩ | hmem2
            · simpa only [allCode_def, hpair] using lt_allCode fc.unpair.2
            · rcases List.mem_cons.mp hmem2 with ⟨_, rfl⟩ | hnil
              · simpa only [allCode_def, hpair] using lt_allCode fc.unpair.2
              · cases hnil
          · rw [ite_eq_right h4] at hmem; cases hmem)
      (fun ⟨⟨vL, bL⟩, fc⟩ ↦ by
        conv_rhs => rw [evalEmptyBoolGödel]
        dsimp only [comb, child]
        rcases h : fc.unpair.1 with _ | _ | _ | _ | _ | _
        · simp
        · simp
        · simp
        · have hpair : Nat.pair 3 fc.unpair.2 = fc := by
            rw [show (3 : ℕ) = fc.unpair.1 by omega, Nat.pair_unpair]
          have h1 : fc.unpair.2.unpair.1 < fc := by
            simpa only [impCode_def, Nat.pair_unpair, hpair] using
              lt_impCode_left fc.unpair.2.unpair.1 fc.unpair.2.unpair.2
          have h2 : fc.unpair.2.unpair.2 < fc := by
            simpa only [impCode_def, Nat.pair_unpair, hpair] using
              lt_impCode_right fc.unpair.2.unpair.1 fc.unpair.2.unpair.2
          simp [h1, h2]
        · have hpair : Nat.pair 4 fc.unpair.2 = fc := by
            rw [show (4 : ℕ) = fc.unpair.1 by omega, Nat.pair_unpair]
          have h1 : fc.unpair.2 < fc := by
            simpa only [allCode_def, hpair] using lt_allCode fc.unpair.2
          simp [h1]
        · simp)
  exact (hrec.to_comp.comp (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
    (Computable.snd.comp Computable.fst))).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private local instance instEmptyStructBool : Language.empty.Structure Bool :=
  Language.emptyStructure

private lemma evalEmptyBoolTerm_encodeTerm {n k : ℕ}
    (v : Fin n → Bool) (xs : Fin k → Bool) (t : Language.empty.Term (Fin n ⊕ Fin k)) :
    evalEmptyBoolTerm (List.ofFn v) (List.ofFn xs) (encodeTerm t) = t.realize (Sum.elim v xs) := by
  cases t with
  | func f _ => exact f.elim
  | var x =>
    rcases x with j | i
    · have henc : Encodable.encode (Sum.inl j : Fin n ⊕ Fin k) = 2 * j.val := rfl
      have hmod : (2 * j.val) % 2 = 0 := by omega
      have hdiv : (2 * j.val) / 2 = j.val := by omega
      rw [encodeTerm_var, varCode_def, henc, evalEmptyBoolTerm, Nat.unpair_pair, Term.realize_var]
      dsimp only
      rw [ite_eq_left hmod, hdiv, List.getD_eq_getElem _ _ (by simp [j.isLt])]
      simp
    · have henc : Encodable.encode (Sum.inr i : Fin n ⊕ Fin k) = 2 * i.val + 1 := rfl
      have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
      rw [encodeTerm_var, varCode_def, henc, evalEmptyBoolTerm, Nat.unpair_pair, Term.realize_var]
      dsimp only
      rw [ite_eq_right hmod, hdiv, List.getD_eq_getElem _ _ (by simp [i.isLt])]
      simp

private lemma evalEmptyBoolGödel_encodeBoundedFormula {n : ℕ} (v : Fin n → Bool) :
    ∀ {k : ℕ} (φ : Language.empty.BoundedFormula (Fin n) k) (xs : Fin k → Bool),
      evalEmptyBoolGödel (List.ofFn v) (encodeBoundedFormula φ) (List.ofFn xs) = true ↔
        φ.Realize v xs := by
  intro k φ
  induction φ with
  | falsum => intro xs; rw [evalEmptyBoolGödel]; simp [falsumCode_def, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro xs; rw [evalEmptyBoolGödel]
    simp only [encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair,
      evalEmptyBoolTerm_encodeTerm, decide_eq_true_eq, BoundedFormula.Realize]
  | rel R _ => exact R.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs; rw [evalEmptyBoolGödel]
    have h1 := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h2 := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair] at h1 h2 ⊢
    simp only [h1, h2, ↓reduceDIte, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      ih₁, ih₂, BoundedFormula.realize_imp, imp_iff_not_or]
  | @all k φ₁ ih =>
    intro xs; rw [evalEmptyBoolGödel]
    have h1 := lt_allCode (encodeBoundedFormula φ₁)
    simp only [encodeBoundedFormula_all, allCode_def, Nat.unpair_pair] at h1 ⊢
    have hsnoc : ∀ b : Bool, List.ofFn xs ++ [b] = List.ofFn (Fin.snoc xs b) := fun b ↦ by
      apply List.ext_getElem (by simp); intro m hm1 _
      simp only [List.getElem_ofFn]
      by_cases hmk : m < k
      · rw [List.getElem_append_left (by simp [hmk]), List.getElem_ofFn]
        have hfin : (⟨m, by simp at hm1; omega⟩ : Fin (k + 1)) = (⟨m, hmk⟩ : Fin k).castSucc := rfl
        rw [hfin, Fin.snoc_castSucc]
      · have hm_eq : m = k := by simp at hm1; omega
        subst hm_eq
        rw [List.getElem_append_right (by simp)]
        have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
        rw [hlast, Fin.snoc_last]; simp
    simp only [h1, ↓reduceDIte, Bool.and_eq_true, hsnoc, ih, BoundedFormula.realize_all]
    exact ⟨fun ⟨hf, ht⟩ b ↦ by cases b <;> assumption, fun h ↦ ⟨h false, h true⟩⟩

/-- Positive nontrivial witness: the two-element pure set `(Bool, Language.empty)` has a decidable
presentation. -/
theorem hasDecidablePresentation_empty_bool :
    @HasDecidablePresentation Language.empty _ Bool Language.emptyStructure := by
  change @HasDecidablePresentation Language.empty _ Bool instEmptyStructBool
  let e : ℕ → Bool := fun n ↦ decide (n % 2 = 1)
  have he_surj : Function.Surjective e := fun b ↦ by
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have he_comp : Computable e :=
    Primrec.eq.decide.to_comp.comp
      (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2)) (Computable.const 1)
  obtain ⟨decV, hdecV, hdecV_eq⟩ :=
    ComputablePred.computable_iff.mp (computablePred_isFormulaCode Language.empty)
  have hvalid : Computable fun p : ℕ × List ℕ ↦ decV (p.2.length, p.1) :=
    hdecV.comp ((Computable.list_length.comp Computable.snd).pair Computable.fst)
  have heval : Computable fun p : ℕ × List ℕ ↦
      evalEmptyBoolGödel (p.2.map e) p.1 [] :=
    computable_evalEmptyBoolGödel.comp
      (((Computable.list_map Computable.snd (he_comp.comp Computable.snd).to₂).pair
        Computable.fst).pair (Computable.const []))
  refine ⟨e, he_surj, ComputablePred.computable_iff.mpr
    ⟨_, Primrec.and.to_comp.comp hvalid heval, funext fun ⟨fc, idxs⟩ ↦ propext ?_⟩⟩
  dsimp only
  rw [Bool.and_eq_true, ← eq_iff_iff.mp (congr_fun hdecV_eq (idxs.length, fc))]
  dsimp only
  have hofFn : List.ofFn (fun i : Fin idxs.length ↦ e idxs[i]) = idxs.map e := by
    apply List.ext_getElem <;> simp
  have hnil : ([] : List Bool) = List.ofFn (Fin.elim0 : Fin 0 → Bool) := by simp
  constructor
  · rintro ⟨φ, hφ, hreal⟩
    rw [← hφ]
    refine ⟨⟨φ, rfl⟩, ?_⟩
    rw [← hofFn, hnil, encodeFormula_def, evalEmptyBoolGödel_encodeBoundedFormula]
    exact hreal
  · rintro ⟨⟨φ, hφ⟩, htrue⟩
    rw [← hφ] at htrue ⊢
    refine ⟨φ, rfl, ?_⟩
    rw [← hofFn, hnil, encodeFormula_def, evalEmptyBoolGödel_encodeBoundedFormula] at htrue
    exact htrue

/-- Positive nontrivial witness: the Borel randomization of `(Bool, Language.empty)` over `[0, 1)`
admits an aware computable presentation. -/
theorem exists_isAware_isComputablePresentation_empty_bool :
    ∃ P : Presentation Bool unitIcoMeasure,
      @Presentation.IsComputablePresentation Language.empty Bool Language.emptyStructure
        _ _ _ _ _ _ _ P (ComputableLanguage.decodeFormula Language.empty) ∧ P.IsAware :=
  (@hasDecidablePresentation_iff_exists_isAware_isComputablePresentation
    Language.empty _ Bool Language.emptyStructure _ _ _).mp hasDecidablePresentation_empty_bool

noncomputable section HaltSemiringWitness

private def haltMul (a : ℕ) : ℕ :=
  @ite ℕ (((Denumerable.ofNat Nat.Partrec.Code a).eval 0).Dom) (Classical.propDecidable _) 1 0

private lemma haltMul_eq_one_iff (a : ℕ) :
    haltMul a = 1 ↔ ((Denumerable.ofNat Nat.Partrec.Code a).eval 0).Dom := by
  by_cases h : ((Denumerable.ofNat Nat.Partrec.Code a).eval 0).Dom <;> simp [haltMul, h]

private local instance (priority := 10000) haltSemiringStruct :
    Language.semiring.Structure ℕ where
  funMap {n} f args := match n, f with
    | 0, .zero => 0
    | 0, .one => 1
    | 2, .add => args 0 + args 1
    | 2, .mul => haltMul (args 0)
  RelMap {_} r _ := r.elim

private abbrev srZero : Language.semiring.Functions 0 := semiringFunc.zero

private abbrev srOne : Language.semiring.Functions 0 := semiringFunc.one

private abbrev srAdd : Language.semiring.Functions 2 := semiringFunc.add

private abbrev srMul : Language.semiring.Functions 2 := semiringFunc.mul

private lemma funMap_srOne (args : Fin 0 → ℕ) : Structure.funMap srOne args = 1 := rfl

private lemma funMap_srMul (args : Fin 2 → ℕ) :
    Structure.funMap srMul args = haltMul (args 0) := rfl

private def srZeroT : Language.semiring.Term (Fin 0 ⊕ Fin 0) := Term.func srZero Fin.elim0

private def srOneT : Language.semiring.Term (Fin 0 ⊕ Fin 0) := Term.func srOne Fin.elim0

private def srNumT : ℕ → Language.semiring.Term (Fin 0 ⊕ Fin 0)
  | 0 => srZeroT
  | n + 1 => Term.func srAdd ![srNumT n, srOneT]

private lemma srNumT_realize (v : Fin 0 ⊕ Fin 0 → ℕ) (n : ℕ) : (srNumT n).realize v = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (srNumT n).realize v + srOneT.realize v = n + 1
    rw [ih]; rfl

private lemma srList_ofFn_two {α : Type*} (g : Language.semiring.Term (Fin 0 ⊕ Fin 0) → α)
    (a b : Language.semiring.Term (Fin 0 ⊕ Fin 0)) :
    (List.ofFn fun i : Fin 2 ↦ g (![a, b] i)) = [g a, g b] := by
  simp [List.ofFn_succ]

private lemma not_hasComputablePresentation_haltSemiring :
    ¬ @HasComputablePresentation Language.semiring _ ℕ haltSemiringStruct := by
  let stepCode : ℕ → ℕ := fun tc ↦
    funcCode 2 (ComputableLanguage.encodeFunc srAdd) (Encodable.encode [tc, encodeTerm srOneT])
  have hstep_prim : Primrec stepCode :=
    primrec_funcCode.comp (((Primrec.const 2).pair
      (Primrec.const (ComputableLanguage.encodeFunc srAdd))).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id
        (Primrec.const [encodeTerm srOneT]))))
  have hnum_code : ∀ n : ℕ, encodeTerm (srNumT n) = stepCode^[n] (encodeTerm srZeroT) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', srNumT, encodeTerm_func,
        srList_ofFn_two encodeTerm, ih]
  let haltAtom : Nat.Partrec.Code → Language.semiring.Formula (Fin ([] : List ℕ).length) :=
    fun c ↦ BoundedFormula.equal (Term.func srMul ![srNumT (Encodable.encode c), srZeroT]) srOneT
  have hhalt_prim : Primrec fun c : Nat.Partrec.Code ↦ encodeFormula (haltAtom c) := by
    have hnum_prim : Primrec fun c : Nat.Partrec.Code ↦
        encodeTerm (srNumT (Encodable.encode c)) :=
      (Primrec.nat_iterate Primrec.encode (Primrec.const (encodeTerm srZeroT))
        (hstep_prim.comp Primrec.snd).to₂).of_eq fun c ↦ (hnum_code (Encodable.encode c)).symm
    have hmul_prim : Primrec fun c : Nat.Partrec.Code ↦
        funcCode 2 (ComputableLanguage.encodeFunc srMul)
          (Encodable.encode [encodeTerm (srNumT (Encodable.encode c)), encodeTerm srZeroT]) :=
      primrec_funcCode.comp (((Primrec.const 2).pair
        (Primrec.const (ComputableLanguage.encodeFunc srMul))).pair
        (Primrec.encode.comp (Primrec.list_cons.comp hnum_prim
          (Primrec.const [encodeTerm srZeroT]))))
    refine (primrec₂_equalCode.comp hmul_prim (Primrec.const (encodeTerm srOneT))).of_eq fun c ↦ ?_
    rw [encodeFormula_def]
    dsimp only [haltAtom]
    rw [encodeBoundedFormula_equal, encodeTerm_func, srList_ofFn_two encodeTerm]
  rintro ⟨e, _, hatom⟩
  obtain ⟨decA, hdecA, hdecA_eq⟩ := ComputablePred.computable_iff.mp hatom
  have hred : ComputablePred fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom := by
    refine ComputablePred.computable_iff.mpr ⟨fun c ↦ decA (encodeFormula (haltAtom c), []),
      hdecA.comp (hhalt_prim.to_comp.pair (Computable.const [])),
      funext fun c ↦ propext ?_⟩
    rw [← eq_iff_iff.mp (congr_fun hdecA_eq (encodeFormula (haltAtom c), []))]
    have hreal_atom : ∀ v : Fin ([] : List ℕ).length → ℕ,
        (haltAtom c).Realize v ↔ (c.eval 0).Dom := by
      intro v
      dsimp only [haltAtom, Formula.Realize, BoundedFormula.Realize, srOneT]
      rw [Term.realize_func, Term.realize_func, funMap_srMul, funMap_srOne]
      dsimp only [Matrix.cons_val_zero]
      rw [srNumT_realize, haltMul_eq_one_iff, Denumerable.ofNat_encode]
    constructor
    · intro hdom
      exact ⟨haltAtom c, BoundedFormula.IsAtomic.equal _ _, rfl, (hreal_atom _).mpr hdom⟩
    · rintro ⟨φ, _, hφ, hreal⟩
      obtain rfl : φ = haltAtom c := encodeFormula_injective hφ
      exact (hreal_atom _).mp hreal
  exact ComputablePred.halting_problem 0 hred

/-- Negative nontrivial witness: equipping `ℕ` with halting-problem multiplication over the finite
computable language `Language.semiring` yields a countable infinite structure with no computable
presentation, no decidable presentation, and no aware computable randomization presentation over
`[0, 1)`. -/
theorem exists_nontrivial_not_hasComputablePresentation :
    ∃ inst : Language.semiring.Structure ℕ,
      Infinite ℕ ∧
      ¬ @HasComputablePresentation Language.semiring _ ℕ inst ∧
      ¬ @HasDecidablePresentation Language.semiring _ ℕ inst ∧
      ¬ ∃ P : Presentation ℕ unitIcoMeasure,
          @Presentation.IsComputablePresentation Language.semiring ℕ inst _ _ _ _ _ _ _ P
            (ComputableLanguage.decodeFormula Language.semiring) ∧
          P.IsAware :=
  ⟨haltSemiringStruct, inferInstance, not_hasComputablePresentation_haltSemiring,
    fun h ↦ not_hasComputablePresentation_haltSemiring h.hasComputablePresentation,
    fun h ↦ not_hasComputablePresentation_haltSemiring
      ((@hasDecidablePresentation_iff_exists_isAware_isComputablePresentation
        Language.semiring _ ℕ haltSemiringStruct _ _ _).mpr h).hasComputablePresentation⟩

end HaltSemiringWitness

end SeparationWitnesses

end PaperLib.FirstOrder.Language.Randomization
