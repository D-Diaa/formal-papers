module

public import PaperLib.ModelTheory.ContinuousLogic.Randomization.Basic
public import Mathlib.Computability.RE
public import Mathlib.Data.Rat.Denumerable

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.TuringDegree.Enumeration.Basic

/-!
# Computable Presentations, Fast Names, and Awareness for Randomizations

This module develops the effective metric structure theory of Keisler–Borel randomizations
over probability spaces, following Cuervo Ovalle–Goldbring:
1. **Syntactic $\mathbb{B}$-terms (`BTermCode`)**: inductive syntax for event terms generated from
   $\mathbb{B}$-special points by Boolean operations (`⊥`, `⊤`, `·ᶜ`, `⊔`, `⊓`) and formula-event
   symbols `⟦φ(p_{i₁}, ..., p_{iₙ})⟧`, with a primitive-recursive `Denumerable`/`Primcodable`
   encoding and primitive-recursive constructors.
2. **Presentations and computable presentations (`Presentation`, `GeneratedB`, `IsPresentation`,
   `IsComputablePresentation`)**:
   two-sorted generator pairs `(kSpecial, bSpecial)` of `(RandomVar M μ, MeasureAlgebra μ)` with
   dense $\mathbb{K}$-special points, generated $\mathbb{B}$-events `GeneratedB` and presentation
   density `IsPresentation`, syntactic evaluation `evalBTerm`, and computable presentations
   `IsComputablePresentation P decodeF` (relative to an arbitrary, typically surjective/effective,
   formula enumeration `decodeF`) requiring dense generated $\mathbb{B}$-terms together with
   computable rational approximation of the `RandomVar` metric, `MeasureAlgebra` metric, and
   measure (in arbitrary-`ε : ℚ` and dyadic `2⁻¹ ^ k` forms).
3. **Computable points, sequences, fast names, and computable maps (`IsComputablePoint`,
   `IsComputableSeq`, `IsFastName`, `IsComputableMap`, `IsComputableIso`)**: equivalence between
   computable points and partial/total fast names, preservation of computable points and sequences
   under computable isometries, and canonical transport of presentations along fiberwise
   `L`-automorphisms (`transportFiberMap`) and measure-preserving almost-everywhere isomorphisms
   (`transportAEIso`).
4. **C.e. closed sets and awareness (`IsCEClosed`, `IsAware`)**: computably enumerable open-ball
   intersection predicate, awareness of the embedded constants `RandomVar.constSet M μ`, and the
   uniform computable enumeration criterion `isAware_iff_exists_computableSeq_constSet`.
5. **Concrete examples on `Bool` and `∅`**: explicit examples of computable and non-computable
   points in `RandomVar Bool unitIcoMeasure`, non-c.e. closed singletons, and c.e. closedness of
   `∅`.

## Main declarations

All public declarations live in namespace `PaperLib.FirstOrder.Language.Randomization`:

- `BTermCode`, `BTermCode.instDenumerable`, `BTermCode.primrec_spec`, `BTermCode.primrec_compl`,
  `BTermCode.primrec₂_sup`, `BTermCode.primrec₂_inf`, `BTermCode.primrec₂_event`:
  syntactic $\mathbb{B}$-terms and primitive-recursive encoding.
- `Presentation`, `Presentation.GeneratedB`, `Presentation.IsPresentation`,
  `Presentation.evalBTerm`, `Presentation.denseRange_evalBTerm_iff_isPresentation`,
  `Presentation.denseRange_evalBTerm_of_dense_bSpecial`,
  `Presentation.IsComputablePresentation`, `Presentation.isComputablePresentation_iff_dyadic`:
  presentations of randomizations, generated $\mathbb{B}$-events, term evaluation, and
  computability characterizations (relative to a formula enumeration `decodeF`).
- `Presentation.IsComputablePoint`, `Presentation.IsComputableSeq`, `Presentation.IsFastName`,
  `Presentation.isComputablePoint_iff_exists_isFastName`,
  `Presentation.isComputablePoint_iff_exists_computable_fastName`:
  computable points, computable sequences, and fast-name equivalences.
- `Presentation.IsComputableMap`, `Presentation.IsComputableIso`,
  `Presentation.IsComputableMap.isComputablePoint`,
  `Presentation.IsComputableMap.isComputableSeq`, `Presentation.transportFiberMap`,
  `Presentation.isComputablePresentation_transportFiberMap`,
  `Presentation.isComputableIso_fiberMap`, `Presentation.transportAEIso`,
  `Presentation.isComputablePresentation_transportAEIso`, `Presentation.isComputableIso_aeIso`:
  computable maps/isomorphisms and transport along fiberwise automorphisms and measure-preserving
  almost-everywhere isomorphisms.
- `Presentation.IsCEClosed`, `Presentation.IsAware`,
  `Presentation.isAware_iff_exists_computableSeq_constSet`:
  c.e. closed subsets, awareness, and the computable-enumeration criterion.
- `exists_isComputablePoint_and_not_isComputablePoint_bool`,
  `not_isCEClosed_singleton_of_not_isComputablePoint`, `Presentation.isCEClosed_empty`:
  concrete examples on `Bool` over `PaperLib.MeasureTheory.unitIcoMeasure` and on `∅`.

## References

- I. Ben Yaacov and H. J. Keisler, *Randomizations of models as metric structures*,
  Confluentes Math. 1 (2009), no. 2, 197–223, DOI `10.1142/S1793744209000080`.
- N. Cuervo Ovalle and I. Goldbring, *Computable presentations of randomizations*,
  J. Symbolic Logic (2026), DOI `10.1017/jsl.2026.10233`.
- K. Weihrauch, *Computability on computable metric spaces*,
  Theoret. Comput. Sci. 113 (1993), no. 2, 191–210, DOI `10.1016/0304-3975(93)90001-A`.
-/

public section

open _root_.Set _root_.Filter _root_.Function _root_.MeasureTheory _root_.Computability
open scoped ENNReal NNReal symmDiff Topology FirstOrder

namespace PaperLib.FirstOrder.Language.Randomization

open _root_.FirstOrder _root_.FirstOrder.Language
open PaperLib.FirstOrder.Language PaperLib.MeasureTheory

/-! ### 1. Syntactic $\mathbb{B}$-Terms and Effective Encoding -/

section BTermCodeSection

/-- Syntactic codes for $\mathbb{B}$-generated terms in the two-sorted randomization language:
$\mathbb{B}$-special points, Boolean constants and connectives, and formula-event applications
to lists of $\mathbb{K}$-special indices. -/
inductive BTermCode : Type where
  /-- The `j`-th $\mathbb{B}$-special point. -/
  | spec (j : ℕ) : BTermCode
  /-- Boolean bottom constant `⊥`. -/
  | bot : BTermCode
  /-- Boolean top constant `⊤`. -/
  | top : BTermCode
  /-- Boolean complement `·ᶜ`. -/
  | compl (t : BTermCode) : BTermCode
  /-- Boolean join `· ⊔ ·`. -/
  | sup (t₁ t₂ : BTermCode) : BTermCode
  /-- Boolean meet `· ⊓ ·`. -/
  | inf (t₁ t₂ : BTermCode) : BTermCode
  /-- Formula-event application of formula code `c` to $\mathbb{K}$-special indices `args`. -/
  | event (c : ℕ) (args : List ℕ) : BTermCode
  deriving DecidableEq

namespace BTermCode

/-- `BTermCode` is inhabited by `BTermCode.bot`. -/
instance instInhabited : Inhabited BTermCode := ⟨bot⟩

/-- Bijective encoding of `BTermCode` into `ℕ`. -/
def encodeCode : BTermCode → ℕ
  | bot => 0
  | top => 1
  | spec j => 5 * j + 2
  | compl t => 5 * encodeCode t + 3
  | sup t₁ t₂ => 5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 4
  | inf t₁ t₂ => 5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 5
  | event c args => 5 * Nat.pair c (Encodable.encode args) + 6

@[simp, grind =] theorem encodeCode_bot : encodeCode bot = 0 := by rfl

@[simp, grind =] theorem encodeCode_top : encodeCode top = 1 := by rfl

@[simp, grind =] theorem encodeCode_spec (j : ℕ) : encodeCode (spec j) = 5 * j + 2 := by rfl

@[simp, grind =] theorem encodeCode_compl (t : BTermCode) :
    encodeCode (compl t) = 5 * encodeCode t + 3 := by rfl

@[simp, grind =] theorem encodeCode_sup (t₁ t₂ : BTermCode) :
    encodeCode (sup t₁ t₂) = 5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 4 := by rfl

@[simp, grind =] theorem encodeCode_inf (t₁ t₂ : BTermCode) :
    encodeCode (inf t₁ t₂) = 5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 5 := by rfl

@[simp, grind =] theorem encodeCode_event (c : ℕ) (args : List ℕ) :
    encodeCode (event c args) = 5 * Nat.pair c (Encodable.encode args) + 6 := by rfl

/-- Inverse decoder of `BTermCode.encodeCode` from `ℕ` onto `BTermCode`. -/
def ofNatCode : ℕ → BTermCode
  | 0 => bot
  | 1 => top
  | n + 2 =>
    match n % 5 with
    | 0 => spec (n / 5)
    | 1 => compl (ofNatCode (n / 5))
    | 2 => sup (ofNatCode (n / 5).unpair.1) (ofNatCode (n / 5).unpair.2)
    | 3 => inf (ofNatCode (n / 5).unpair.1) (ofNatCode (n / 5).unpair.2)
    | _ => event (n / 5).unpair.1 (Denumerable.ofNat (List ℕ) (n / 5).unpair.2)
  termination_by n => n
  decreasing_by
    · omega
    · have h1 := Nat.unpair_left_le (n / 5); omega
    · have h2 := Nat.unpair_right_le (n / 5); omega
    · have h1 := Nat.unpair_left_le (n / 5); omega
    · have h2 := Nat.unpair_right_le (n / 5); omega

/-- Round-trip identity `encodeCode (ofNatCode n) = n`. -/
theorem encodeCode_ofNatCode : ∀ n : ℕ, encodeCode (ofNatCode n) = n
  | 0 => by rw [ofNatCode]; rfl
  | 1 => by rw [ofNatCode]; rfl
  | n + 2 => by
    have ihq := encodeCode_ofNatCode (n / 5)
    have ih1 := encodeCode_ofNatCode (n / 5).unpair.1
    have ih2 := encodeCode_ofNatCode (n / 5).unpair.2
    rw [ofNatCode.eq_3]
    rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with
      h | h | h | h | h
    · rw [h]; simp only [encodeCode_spec]; omega
    · rw [h]; simp only [encodeCode_compl, ihq]; omega
    · rw [h]; simp only [encodeCode_sup, ih1, ih2, Nat.pair_unpair]; omega
    · rw [h]; simp only [encodeCode_inf, ih1, ih2, Nat.pair_unpair]; omega
    · rw [h]; simp only [encodeCode_event, Denumerable.encode_ofNat, Nat.pair_unpair]; omega
  termination_by n => n
  decreasing_by
    · omega
    · have h1 := Nat.unpair_left_le (n / 5); omega
    · have h2 := Nat.unpair_right_le (n / 5); omega

/-- Round-trip identity `ofNatCode (encodeCode t) = t`. -/
theorem ofNatCode_encodeCode : ∀ t : BTermCode, ofNatCode (encodeCode t) = t
  | bot => by rw [encodeCode_bot, ofNatCode]
  | top => by rw [encodeCode_top, ofNatCode]
  | spec j => by
    rw [encodeCode_spec, show 5 * j + 2 = (5 * j) + 2 from rfl, ofNatCode.eq_3,
      show (5 * j) % 5 = 0 by omega, show (5 * j) / 5 = j by omega]; rfl
  | compl t => by
    have ih := ofNatCode_encodeCode t
    rw [encodeCode_compl, show 5 * encodeCode t + 3 = (5 * encodeCode t + 1) + 2 from rfl,
      ofNatCode.eq_3, show (5 * encodeCode t + 1) % 5 = 1 by omega,
      show (5 * encodeCode t + 1) / 5 = encodeCode t by omega, ih]; rfl
  | sup t₁ t₂ => by
    have ih1 := ofNatCode_encodeCode t₁; have ih2 := ofNatCode_encodeCode t₂
    rw [encodeCode_sup,
      show 5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 4 =
        (5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 2) + 2 from rfl, ofNatCode.eq_3,
      show (5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 2) % 5 = 2 by omega,
      show (5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 2) / 5 =
        Nat.pair (encodeCode t₁) (encodeCode t₂) by omega, Nat.unpair_pair, ih1, ih2]; rfl
  | inf t₁ t₂ => by
    have ih1 := ofNatCode_encodeCode t₁; have ih2 := ofNatCode_encodeCode t₂
    rw [encodeCode_inf,
      show 5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 5 =
        (5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 3) + 2 from rfl, ofNatCode.eq_3,
      show (5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 3) % 5 = 3 by omega,
      show (5 * Nat.pair (encodeCode t₁) (encodeCode t₂) + 3) / 5 =
        Nat.pair (encodeCode t₁) (encodeCode t₂) by omega, Nat.unpair_pair, ih1, ih2]; rfl
  | event c args => by
    rw [encodeCode_event,
      show 5 * Nat.pair c (Encodable.encode args) + 6 =
        (5 * Nat.pair c (Encodable.encode args) + 4) + 2 from rfl, ofNatCode.eq_3,
      show (5 * Nat.pair c (Encodable.encode args) + 4) % 5 = 4 by omega,
      show (5 * Nat.pair c (Encodable.encode args) + 4) / 5 =
        Nat.pair c (Encodable.encode args) by omega, Nat.unpair_pair, Denumerable.ofNat_encode]
    rfl

/-- Canonical `Denumerable` (hence `Primcodable`) instance on `BTermCode`. -/
instance instDenumerable : Denumerable BTermCode :=
  Denumerable.mk'
    { toFun := encodeCode
      invFun := ofNatCode
      left_inv := ofNatCode_encodeCode
      right_inv := encodeCode_ofNatCode }

@[simp, grind =] theorem encode_eq_encodeCode (t : BTermCode) :
    Encodable.encode t = encodeCode t := by rfl

@[simp, grind =] theorem ofNat_eq_ofNatCode (n : ℕ) :
    Denumerable.ofNat BTermCode n = ofNatCode n := by rfl

/-- The constructor `BTermCode.spec` is primitive recursive. -/
theorem primrec_spec : Primrec spec :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id) (Primrec.const 2))
      |>.of_eq fun _ ↦ rfl

/-- The constructor `BTermCode.compl` is primitive recursive. -/
theorem primrec_compl : Primrec compl :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode)
      (Primrec.const 3)).of_eq fun _ ↦ rfl

/-- The constructor `BTermCode.sup` is primitive recursive. -/
theorem primrec₂_sup : Primrec₂ sup :=
  Primrec₂.encode_iff.1 <| Primrec₂.mk <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 4)).of_eq fun _ ↦ rfl

/-- The constructor `BTermCode.inf` is primitive recursive. -/
theorem primrec₂_inf : Primrec₂ inf :=
  Primrec₂.encode_iff.1 <| Primrec₂.mk <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 5)).of_eq fun _ ↦ rfl

/-- The constructor `BTermCode.event` is primitive recursive. -/
theorem primrec₂_event : Primrec₂ event :=
  Primrec₂.encode_iff.1 <| Primrec₂.mk <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 6)).of_eq fun _ ↦ rfl

end BTermCode

end BTermCodeSection

/-! ### 2. Presentations and Computable Presentations -/

/-- A two-sorted special-point sequence `(kSpecial, bSpecial)` for the randomization
`(RandomVar M μ, MeasureAlgebra μ)`. Since the randomization signature has no function symbols with
codomain $\mathbb{K}$, generated and special points coincide in the $\mathbb{K}$-sort and
`dense_kSpecial` requires `kSpecial` to be dense in `RandomVar M μ`; density of generated
$\mathbb{B}$-points under Boolean operations and `L`-formula events is captured by
`Presentation.IsPresentation` and `DenseRange (P.evalBTerm decodeF)`. -/
@[ext]
structure Presentation (M : Type*) [MeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] where
  /-- Sequence of $\mathbb{K}$-special random variables. -/
  kSpecial : ℕ → RandomVar M μ
  /-- Sequence of $\mathbb{B}$-special events in `MeasureAlgebra μ`. -/
  bSpecial : ℕ → MeasureAlgebra μ
  /-- Density of the $\mathbb{K}$-special points in `RandomVar M μ`. -/
  dense_kSpecial : DenseRange kSpecial

namespace Presentation

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact Computable.computablePred ((hp.decide.comp hf).of_eq fun _ ↦ rfl)

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact Computable.computablePred
    ((Computable.cond hp.decide hq.decide (Computable.const false)).of_eq fun a ↦ by
      by_cases hpa : p a <;> by_cases hqa : q a <;> simp [hpa, hqa])

private lemma computable_ratLt_bool {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ decide (f a < g a) :=
  ((ComputablePred.decide computablePred_rat_lt).comp (hf.pair hg)).of_eq fun _ ↦ rfl

private lemma computablePred_ratLt {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a < g a :=
  Computable.computablePred (computable_ratLt_bool hf hg)

private def effPosRat (ε : ℚ) : ℚ := if 0 < ε then ε else 1

private lemma computable_effPosRat : Computable effPosRat := by
  have hpos : Computable fun ε : ℚ ↦ decide ((0 : ℚ) < ε) :=
    computable_ratLt_bool (Computable.const (0 : ℚ)) Computable.id
  refine (Computable.cond hpos Computable.id (Computable.const (1 : ℚ))).of_eq fun ε ↦ ?_
  by_cases h : (0 : ℚ) < ε
  · rw [effPosRat, ite_eq_left h]; simp [h]
  · rw [effPosRat, ite_eq_right h]; simp [h]

private lemma effPosRat_pos (ε : ℚ) : 0 < effPosRat ε := by
  dsimp only [effPosRat]; split_ifs with h <;> [exact h; norm_num]

private lemma effPosRat_of_pos {ε : ℚ} (hε : 0 < ε) : effPosRat ε = ε :=
  ite_eq_left hε

section GeneratedPoints

variable {M : Type*} [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Events in `MeasureAlgebra μ` generated from `P.bSpecial` and `P.kSpecial` under the Boolean
operations (`⊥`, `⊤`, `·ᶜ`, `⊔`, `⊓`) and `L`-formula event maps `eventMap φ`. -/
inductive GeneratedB (P : Presentation M μ) (L : Language) [L.Structure M] :
    MeasureAlgebra μ → Prop
  | spec (j : ℕ) : GeneratedB P L (P.bSpecial j)
  | bot : GeneratedB P L ⊥
  | top : GeneratedB P L ⊤
  | compl {a : MeasureAlgebra μ} : GeneratedB P L a → GeneratedB P L aᶜ
  | sup {a b : MeasureAlgebra μ} : GeneratedB P L a → GeneratedB P L b → GeneratedB P L (a ⊔ b)
  | inf {a b : MeasureAlgebra μ} : GeneratedB P L a → GeneratedB P L b → GeneratedB P L (a ⊓ b)
  | event {n : ℕ} (φ : L.Formula (Fin n)) (args : Fin n → ℕ) :
      GeneratedB P L (eventMap φ (fun i ↦ P.kSpecial (args i)))

/-- `P` is a two-sorted presentation of the `L`-randomization `(RandomVar M μ, MeasureAlgebra μ)`
if the generated $\mathbb{B}$-events `{a | P.GeneratedB L a}` are dense in `MeasureAlgebra μ`
(together with `P.dense_kSpecial` in `RandomVar M μ`). -/
def IsPresentation (P : Presentation M μ) (L : Language) [L.Structure M] : Prop :=
  Dense {a : MeasureAlgebra μ | P.GeneratedB L a}

/-- Definitional unfolding of `Presentation.IsPresentation`. -/
theorem isPresentation_def (P : Presentation M μ) (L : Language) [L.Structure M] :
    P.IsPresentation L = Dense {a : MeasureAlgebra μ | P.GeneratedB L a} := by rfl

/-- If `P.bSpecial` is dense in `MeasureAlgebra μ`, then `P.IsPresentation L` holds. -/
theorem isPresentation_of_dense_bSpecial {P : Presentation M μ}
    (hb : DenseRange P.bSpecial) (L : Language) [L.Structure M] :
    P.IsPresentation L := by
  refine Dense.mono ?_ hb; rintro _ ⟨j, rfl⟩; exact .spec j

end GeneratedPoints

section EvalAndComputability

variable {L : Language} {M : Type*} [L.Structure M]
variable [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Evaluation of a syntactic $\mathbb{B}$-term `BTermCode` in `MeasureAlgebra μ` with respect to
a presentation `P` and formula enumeration `decodeF : ℕ → Σ n, L.Formula (Fin n)`. -/
noncomputable def evalBTerm (P : Presentation M μ) (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) :
    BTermCode → MeasureAlgebra μ
  | .spec j => P.bSpecial j
  | .bot => ⊥
  | .top => ⊤
  | .compl t => (P.evalBTerm decodeF t)ᶜ
  | .sup t₁ t₂ => P.evalBTerm decodeF t₁ ⊔ P.evalBTerm decodeF t₂
  | .inf t₁ t₂ => P.evalBTerm decodeF t₁ ⊓ P.evalBTerm decodeF t₂
  | .event c args =>
    let ⟨n, φ⟩ := decodeF c
    eventMap φ (fun i : Fin n ↦ P.kSpecial (args.getD i.1 0))

@[simp, grind =] theorem evalBTerm_spec (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) (j : ℕ) :
    P.evalBTerm decodeF (.spec j) = P.bSpecial j := by rfl

@[simp, grind =] theorem evalBTerm_bot (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) :
    P.evalBTerm decodeF .bot = ⊥ := by rfl

@[simp, grind =] theorem evalBTerm_top (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) :
    P.evalBTerm decodeF .top = ⊤ := by rfl

@[simp, grind =] theorem evalBTerm_compl (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) (t : BTermCode) :
    P.evalBTerm decodeF (.compl t) = (P.evalBTerm decodeF t)ᶜ := by rfl

@[simp, grind =] theorem evalBTerm_sup (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) (t₁ t₂ : BTermCode) :
    P.evalBTerm decodeF (.sup t₁ t₂) = P.evalBTerm decodeF t₁ ⊔ P.evalBTerm decodeF t₂ := by rfl

@[simp, grind =] theorem evalBTerm_inf (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) (t₁ t₂ : BTermCode) :
    P.evalBTerm decodeF (.inf t₁ t₂) = P.evalBTerm decodeF t₁ ⊓ P.evalBTerm decodeF t₂ := by rfl

@[simp, grind =] theorem evalBTerm_event (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) (c : ℕ) (args : List ℕ) :
    P.evalBTerm decodeF (.event c args) =
      eventMap (decodeF c).2 (fun i : Fin (decodeF c).1 ↦ P.kSpecial (args.getD i.1 0)) := by rfl

/-- Every syntactic $\mathbb{B}$-term evaluates to an `L`-generated event in `P.GeneratedB L`. -/
theorem evalBTerm_mem_generatedB (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) (t : BTermCode) :
    P.GeneratedB L (P.evalBTerm decodeF t) := by
  induction t with
  | spec j => exact .spec j
  | bot => exact .bot
  | top => exact .top
  | compl _ ih => exact .compl ih
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | event c args => exact .event (decodeF c).2 fun i ↦ args.getD i.1 0

/-- For any surjective formula enumeration `decodeF`, the range of `P.evalBTerm decodeF` coincides
with `{a | P.GeneratedB L a}`. -/
theorem range_evalBTerm_eq_generatedB (P : Presentation M μ)
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)} (hsurj : Function.Surjective decodeF) :
    Set.range (P.evalBTerm decodeF) = {a : MeasureAlgebra μ | P.GeneratedB L a} := by
  ext a; simp only [Set.mem_range, mem_ofPred_eq]
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ P.evalBTerm_mem_generatedB decodeF t, fun h ↦ ?_⟩
  induction h with
  | spec j => exact ⟨.spec j, rfl⟩
  | bot => exact ⟨.bot, rfl⟩
  | top => exact ⟨.top, rfl⟩
  | compl _ ih => rcases ih with ⟨t, ht⟩; exact ⟨.compl t, by simp [ht]⟩
  | sup _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨t₁, h₁⟩; rcases ih₂ with ⟨t₂, h₂⟩; exact ⟨.sup t₁ t₂, by simp [h₁, h₂]⟩
  | inf _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨t₁, h₁⟩; rcases ih₂ with ⟨t₂, h₂⟩; exact ⟨.inf t₁ t₂, by simp [h₁, h₂]⟩
  | @event n φ args =>
    obtain ⟨c, hc⟩ := hsurj ⟨n, φ⟩
    refine ⟨.event c (List.ofFn args), ?_⟩
    rw [evalBTerm_event, hc]; dsimp only
    exact congrArg (eventMap φ) (funext fun i ↦ by simp)

/-- Density of `P.evalBTerm decodeF` implies `P.IsPresentation L`. -/
theorem isPresentation_of_denseRange_evalBTerm {P : Presentation M μ}
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)} (hd : DenseRange (P.evalBTerm decodeF)) :
    P.IsPresentation L := by
  refine Dense.mono ?_ hd; rintro _ ⟨t, ht⟩; exact ht ▸ P.evalBTerm_mem_generatedB decodeF t

/-- When `decodeF` enumerates all `L`-formulas, `DenseRange (P.evalBTerm decodeF)` is equivalent to
`P.IsPresentation L`. -/
theorem denseRange_evalBTerm_iff_isPresentation (P : Presentation M μ)
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)} (hsurj : Function.Surjective decodeF) :
    DenseRange (P.evalBTerm decodeF) ↔ P.IsPresentation L := by
  rw [DenseRange, P.range_evalBTerm_eq_generatedB hsurj, isPresentation_def]

/-- If the raw $\mathbb{B}$-special points `P.bSpecial` are already dense in `MeasureAlgebra μ`,
then the generated $\mathbb{B}$-terms `P.evalBTerm decodeF` are dense for every `decodeF`. -/
theorem denseRange_evalBTerm_of_dense_bSpecial {P : Presentation M μ}
    (hb : DenseRange P.bSpecial) (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) :
    DenseRange (P.evalBTerm decodeF) := by
  refine Dense.mono ?_ hb; rintro _ ⟨j, rfl⟩; exact ⟨.spec j, rfl⟩

/-- A presentation `P` is computable (relative to an arbitrary, typically surjective/effective,
formula enumeration `decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)`) if the generated
$\mathbb{B}$-terms `P.evalBTerm decodeF` are dense in `MeasureAlgebra μ` and the
$\mathbb{K}$-metric on special points, the $\mathbb{B}$-metric on generated $\mathbb{B}$-terms,
and the measure on generated $\mathbb{B}$-terms are uniformly computably approximable to any
positive rational precision `ε : ℚ`. -/
def IsComputablePresentation (P : Presentation M μ) (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) :
    Prop :=
  DenseRange (P.evalBTerm decodeF) ∧
  (∃ approxKDist : ℕ × ℕ × ℚ → ℚ, Computable approxKDist ∧
    ∀ i j (ε : ℚ), 0 < ε →
      |dist (P.kSpecial i) (P.kSpecial j) - (approxKDist (i, j, ε) : ℝ)| < (ε : ℝ)) ∧
  (∃ approxBDist : BTermCode × BTermCode × ℚ → ℚ, Computable approxBDist ∧
    ∀ t₁ t₂ (ε : ℚ), 0 < ε →
      |dist (P.evalBTerm decodeF t₁) (P.evalBTerm decodeF t₂) -
        (approxBDist (t₁, t₂, ε) : ℝ)| < (ε : ℝ)) ∧
  (∃ approxMeasure : BTermCode × ℚ → ℚ, Computable approxMeasure ∧
    ∀ t (ε : ℚ), 0 < ε →
      |(P.evalBTerm decodeF t).measure.toReal - (approxMeasure (t, ε) : ℝ)| < (ε : ℝ))

/-- Definitional unfolding of `Presentation.IsComputablePresentation`. -/
theorem isComputablePresentation_def (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) :
    P.IsComputablePresentation decodeF =
      (DenseRange (P.evalBTerm decodeF) ∧
      (∃ approxKDist : ℕ × ℕ × ℚ → ℚ, Computable approxKDist ∧
        ∀ i j (ε : ℚ), 0 < ε →
          |dist (P.kSpecial i) (P.kSpecial j) - (approxKDist (i, j, ε) : ℝ)| < (ε : ℝ)) ∧
      (∃ approxBDist : BTermCode × BTermCode × ℚ → ℚ, Computable approxBDist ∧
        ∀ t₁ t₂ (ε : ℚ), 0 < ε →
          |dist (P.evalBTerm decodeF t₁) (P.evalBTerm decodeF t₂) -
            (approxBDist (t₁, t₂, ε) : ℝ)| < (ε : ℝ)) ∧
      (∃ approxMeasure : BTermCode × ℚ → ℚ, Computable approxMeasure ∧
        ∀ t (ε : ℚ), 0 < ε →
          |(P.evalBTerm decodeF t).measure.toReal - (approxMeasure (t, ε) : ℝ)| < (ε : ℝ))) := by
  rfl

/-- Any computable presentation has dense generated $\mathbb{B}$-terms. -/
theorem IsComputablePresentation.denseRange_evalBTerm {P : Presentation M μ}
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)} (hP : P.IsComputablePresentation decodeF) :
    DenseRange (P.evalBTerm decodeF) := hP.1

/-- Any computable presentation is a valid two-sorted `L`-presentation (`P.IsPresentation L`). -/
theorem IsComputablePresentation.isPresentation {P : Presentation M μ}
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)} (hP : P.IsComputablePresentation decodeF) :
    P.IsPresentation L :=
  P.isPresentation_of_denseRange_evalBTerm hP.1

private def dyadicModulus (ε : ℚ) : ℕ :=
  if 0 < ε then ε.den else 0

private lemma computable_dyadicModulus : Computable dyadicModulus := by
  have hpos : Computable fun ε : ℚ ↦ decide ((0 : ℚ) < ε) :=
    computable_ratLt_bool (Computable.const (0 : ℚ)) Computable.id
  refine (Computable.cond hpos computable_rat_den (Computable.const 0)).of_eq fun ε ↦ ?_
  by_cases h : (0 : ℚ) < ε
  · rw [dyadicModulus, ite_eq_left h]; simp [h]
  · rw [dyadicModulus, ite_eq_right h]; simp [h]

private lemma two_inv_pow_dyadicModulus_le {ε : ℚ} (hε : 0 < ε) :
    ((2 : ℝ)⁻¹ ^ dyadicModulus ε) ≤ (ε : ℝ) := by
  have hnum : (1 : ℤ) ≤ ε.num := by
    have : (0 : ℤ) < ε.num := Rat.num_pos.mpr hε; omega
  have hnumq : (1 : ℚ) ≤ (ε.num : ℚ) := by exact_mod_cast hnum
  have hden_pos : (0 : ℚ) < (ε.den : ℚ) := Nat.cast_pos.mpr ε.den_pos
  have hε_eq : ε = (ε.num : ℚ) / (ε.den : ℚ) := (Rat.num_div_den ε).symm
  have h1 : (1 : ℚ) / (ε.den : ℚ) ≤ ε := by
    conv_rhs => rw [hε_eq]
    exact div_le_div_of_nonneg_right hnumq hden_pos.le
  have h2 : (ε.den : ℚ) ≤ (2 : ℚ) ^ ε.den := by
    exact_mod_cast (Nat.lt_two_pow_self (n := ε.den)).le
  have hq : (2 : ℚ)⁻¹ ^ dyadicModulus ε ≤ ε := by
    rw [dyadicModulus, ite_eq_left hε, inv_pow, ← one_div]
    exact (one_div_le_one_div_of_le hden_pos h2).trans h1
  have hreal : (((2 : ℚ)⁻¹ ^ dyadicModulus ε : ℚ) : ℝ) ≤ (ε : ℝ) := Rat.cast_le.mpr hq
  simpa using hreal

private lemma computable_rat_two_inv_pow : Computable fun k : ℕ ↦ (2 : ℚ)⁻¹ ^ k :=
  computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Computable.id

private lemma approx_rat_iff_dyadic {α : Type*} [Primcodable α] (g : α → ℝ) :
    (∃ f : α × ℚ → ℚ, Computable f ∧
      ∀ a (ε : ℚ), 0 < ε → |g a - (f (a, ε) : ℝ)| < (ε : ℝ)) ↔
    (∃ f : α × ℕ → ℚ, Computable f ∧
      ∀ a (k : ℕ), |g a - (f (a, k) : ℝ)| < (2 : ℝ)⁻¹ ^ k) := by
  constructor
  · rintro ⟨f, hf, hspec⟩
    refine ⟨fun p ↦ f (p.1, (2 : ℚ)⁻¹ ^ p.2),
      hf.comp (Computable.fst.pair (computable_rat_two_inv_pow.comp Computable.snd)), fun a k ↦ ?_⟩
    have hpos : (0 : ℚ) < (2 : ℚ)⁻¹ ^ k := by positivity
    simpa using hspec a ((2 : ℚ)⁻¹ ^ k) hpos
  · rintro ⟨f, hf, hspec⟩
    refine ⟨fun p ↦ f (p.1, dyadicModulus p.2),
      hf.comp (Computable.fst.pair (computable_dyadicModulus.comp Computable.snd)),
      fun a ε hε ↦ (hspec a (dyadicModulus ε)).trans_le (two_inv_pow_dyadicModulus_le hε)⟩

private lemma approx_pair_rat_iff_dyadic {α β : Type*} [Primcodable α] [Primcodable β]
    (g : α → β → ℝ) :
    (∃ f : α × β × ℚ → ℚ, Computable f ∧
      ∀ a b (ε : ℚ), 0 < ε → |g a b - (f (a, b, ε) : ℝ)| < (ε : ℝ)) ↔
    (∃ f : α × β × ℕ → ℚ, Computable f ∧
      ∀ a b (k : ℕ), |g a b - (f (a, b, k) : ℝ)| < (2 : ℝ)⁻¹ ^ k) := by
  have h := approx_rat_iff_dyadic (fun p : α × β ↦ g p.1 p.2)
  constructor
  · rintro ⟨f, hf, hs⟩
    obtain ⟨f', hf', hs'⟩ := h.mp ⟨fun p ↦ f (p.1.1, p.1.2, p.2),
      hf.comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd)),
      fun ⟨a, b⟩ ε hε ↦ hs a b ε hε⟩
    exact ⟨fun p ↦ f' ((p.1, p.2.1), p.2.2),
      hf'.comp ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)),
      fun a b k ↦ hs' (a, b) k⟩
  · rintro ⟨f, hf, hs⟩
    obtain ⟨f', hf', hs'⟩ := h.mpr ⟨fun p ↦ f (p.1.1, p.1.2, p.2),
      hf.comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd)),
      fun ⟨a, b⟩ k ↦ hs a b k⟩
    exact ⟨fun p ↦ f' ((p.1, p.2.1), p.2.2),
      hf'.comp ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)),
      fun a b ε hε ↦ hs' (a, b) ε hε⟩

/-- Dyadic characterization of `IsComputablePresentation`: rational-precision approximation with
arbitrary `ε : ℚ > 0` is equivalent to dyadic precision `(2 : ℝ)⁻¹ ^ k`. -/
theorem isComputablePresentation_iff_dyadic (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) :
    P.IsComputablePresentation decodeF ↔
      DenseRange (P.evalBTerm decodeF) ∧
      (∃ approxKDist : ℕ × ℕ × ℕ → ℚ, Computable approxKDist ∧
        ∀ i j k : ℕ,
          |dist (P.kSpecial i) (P.kSpecial j) - (approxKDist (i, j, k) : ℝ)| < (2 : ℝ)⁻¹ ^ k) ∧
      (∃ approxBDist : BTermCode × BTermCode × ℕ → ℚ, Computable approxBDist ∧
        ∀ t₁ t₂ (k : ℕ),
          |dist (P.evalBTerm decodeF t₁) (P.evalBTerm decodeF t₂) -
            (approxBDist (t₁, t₂, k) : ℝ)| < (2 : ℝ)⁻¹ ^ k) ∧
      (∃ approxMeasure : BTermCode × ℕ → ℚ, Computable approxMeasure ∧
        ∀ t (k : ℕ),
          |(P.evalBTerm decodeF t).measure.toReal - (approxMeasure (t, k) : ℝ)| <
            (2 : ℝ)⁻¹ ^ k) := by
  rw [isComputablePresentation_def]
  exact and_congr_right' <| and_congr
    (approx_pair_rat_iff_dyadic (fun i j : ℕ ↦ dist (P.kSpecial i) (P.kSpecial j)))
    (and_congr
      (approx_pair_rat_iff_dyadic
        (fun t₁ t₂ : BTermCode ↦ dist (P.evalBTerm decodeF t₁) (P.evalBTerm decodeF t₂)))
      (approx_rat_iff_dyadic (fun t : BTermCode ↦ (P.evalBTerm decodeF t).measure.toReal)))

end EvalAndComputability

/-! ### 3. Computable Points, Sequences, Fast Names, and Computable Maps -/

section ComputableData

variable {M : Type*} [MeasurableSpace M]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A random variable `x : RandomVar M μ` is `P`-computable if there is a computable function
`f : ℚ → ℕ` returning for each `ε > 0` a $\mathbb{K}$-special index `f ε` with
`dist x (P.kSpecial (f ε)) < ε`. -/
def IsComputablePoint (P : Presentation M μ) (x : RandomVar M μ) : Prop :=
  ∃ f : ℚ → ℕ, Computable f ∧ ∀ ε : ℚ, 0 < ε → dist x (P.kSpecial (f ε)) < (ε : ℝ)

/-- Definitional unfolding of `Presentation.IsComputablePoint`. -/
theorem isComputablePoint_def (P : Presentation M μ) (x : RandomVar M μ) :
    P.IsComputablePoint x =
      ∃ f : ℚ → ℕ, Computable f ∧ ∀ ε : ℚ, 0 < ε → dist x (P.kSpecial (f ε)) < (ε : ℝ) := by rfl

/-- Every $\mathbb{K}$-special point `P.kSpecial i` is `P`-computable. -/
theorem isComputablePoint_kSpecial (P : Presentation M μ) (i : ℕ) :
    P.IsComputablePoint (P.kSpecial i) :=
  ⟨fun _ ↦ i, Computable.const i, fun ε hε ↦ by rw [dist_self]; exact Rat.cast_pos.mpr hε⟩

/-- A sequence `x : ℕ → RandomVar M μ` is a `P`-computable sequence if there is a uniformly
computable `f : ℕ → ℚ → ℕ` approximating `x n` within `ε` for every `n` and `ε > 0`. -/
def IsComputableSeq (P : Presentation M μ) (x : ℕ → RandomVar M μ) : Prop :=
  ∃ f : ℕ → ℚ → ℕ, Computable₂ f ∧ ∀ n (ε : ℚ), 0 < ε → dist (x n) (P.kSpecial (f n ε)) < (ε : ℝ)

/-- Definitional unfolding of `Presentation.IsComputableSeq`. -/
theorem isComputableSeq_def (P : Presentation M μ) (x : ℕ → RandomVar M μ) :
    P.IsComputableSeq x =
      ∃ f : ℕ → ℚ → ℕ, Computable₂ f ∧
        ∀ n (ε : ℚ), 0 < ε → dist (x n) (P.kSpecial (f n ε)) < (ε : ℝ) := by rfl

/-- Every term of a `P`-computable sequence is a `P`-computable point. -/
theorem IsComputableSeq.isComputablePoint {P : Presentation M μ} {x : ℕ → RandomVar M μ}
    (hx : P.IsComputableSeq x) (n : ℕ) : P.IsComputablePoint (x n) := by
  rcases hx with ⟨f, hf, hspec⟩
  exact ⟨f n, hf.comp (Computable.const n) Computable.id, hspec n⟩

/-- A partial computable function `φ : ℕ →. ℕ` is a fast name for `x : RandomVar M μ` in `P` if
`φ` is total and satisfies `dist (P.kSpecial ((φ n).get h)) x < 2⁻¹ ^ n` for every `n : ℕ`. -/
def IsFastName (P : Presentation M μ) (x : RandomVar M μ) (φ : ℕ →. ℕ) : Prop :=
  Partrec φ ∧ (∀ n : ℕ, (φ n).Dom) ∧
    ∀ (n : ℕ) (h : (φ n).Dom), dist (P.kSpecial ((φ n).get h)) x < (2 : ℝ)⁻¹ ^ n

/-- Definitional unfolding of `Presentation.IsFastName`. -/
theorem isFastName_def (P : Presentation M μ) (x : RandomVar M μ) (φ : ℕ →. ℕ) :
    P.IsFastName x φ =
      (Partrec φ ∧ (∀ n : ℕ, (φ n).Dom) ∧
        ∀ (n : ℕ) (h : (φ n).Dom), dist (P.kSpecial ((φ n).get h)) x < (2 : ℝ)⁻¹ ^ n) := by rfl

/-- A point `x : RandomVar M μ` is `P`-computable if and only if it has a total computable
fast-name sequence `g : ℕ → ℕ` with `dist (P.kSpecial (g n)) x < 2⁻¹ ^ n`. -/
theorem isComputablePoint_iff_exists_computable_fastName (P : Presentation M μ)
    (x : RandomVar M μ) :
    P.IsComputablePoint x ↔
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ n : ℕ, dist (P.kSpecial (g n)) x < (2 : ℝ)⁻¹ ^ n := by
  constructor
  · rintro ⟨f, hf, hspec⟩
    refine ⟨fun n ↦ f ((2 : ℚ)⁻¹ ^ n), hf.comp computable_rat_two_inv_pow, fun n ↦ ?_⟩
    rw [dist_comm]
    simpa using hspec ((2 : ℚ)⁻¹ ^ n) (by positivity)
  · rintro ⟨g, hg, hspec⟩
    refine ⟨fun ε ↦ g (dyadicModulus ε), hg.comp computable_dyadicModulus, fun ε hε ↦ ?_⟩
    rw [dist_comm]
    exact (hspec (dyadicModulus ε)).trans_le (two_inv_pow_dyadicModulus_le hε)

/-- Fast-name lemma: a point `x : RandomVar M μ` is `P`-computable if and only if it admits a
partial computable fast name `φ : ℕ →. ℕ`. -/
theorem isComputablePoint_iff_exists_isFastName (P : Presentation M μ) (x : RandomVar M μ) :
    P.IsComputablePoint x ↔ ∃ φ : ℕ →. ℕ, P.IsFastName x φ := by
  rw [isComputablePoint_iff_exists_computable_fastName]
  constructor
  · rintro ⟨g, hg, hspec⟩
    exact ⟨fun n ↦ Part.some (g n), hg, fun _ ↦ trivial, fun n _ ↦ hspec n⟩
  · rintro ⟨φ, hφ, hdom, hspec⟩
    let g : ℕ → ℕ := fun n ↦ (φ n).get (hdom n)
    have hg : Computable g := hφ.of_eq_tot fun n ↦ Part.get_mem (hdom n)
    exact ⟨g, hg, fun n ↦ hspec n (hdom n)⟩

end ComputableData

section ComputableMaps

variable {L : Language} {M : Type*} [L.Structure M]
variable [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

/-- A two-sorted map `(FK, FB)` between randomizations is a computable map from `P` to `Q`
(relative to `decodeF`) if `FK` on $\mathbb{K}$-special points and `FB` on generated
$\mathbb{B}$-terms can be uniformly computably approximated by special/generated points of `Q`
to any positive rational precision. -/
def IsComputableMap (P : Presentation M μ₁) (Q : Presentation M μ₂)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n))
    (FK : RandomVar M μ₁ → RandomVar M μ₂)
    (FB : MeasureAlgebra μ₁ → MeasureAlgebra μ₂) : Prop :=
  (∃ fK : ℕ → ℚ → ℕ, Computable₂ fK ∧
    ∀ i (ε : ℚ), 0 < ε → dist (FK (P.kSpecial i)) (Q.kSpecial (fK i ε)) < (ε : ℝ)) ∧
  (∃ fB : BTermCode → ℚ → BTermCode, Computable₂ fB ∧
    ∀ t (ε : ℚ), 0 < ε →
      dist (FB (P.evalBTerm decodeF t)) (Q.evalBTerm decodeF (fB t ε)) < (ε : ℝ))

/-- Definitional unfolding of `Presentation.IsComputableMap`. -/
theorem isComputableMap_def (P : Presentation M μ₁) (Q : Presentation M μ₂)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n))
    (FK : RandomVar M μ₁ → RandomVar M μ₂)
    (FB : MeasureAlgebra μ₁ → MeasureAlgebra μ₂) :
    IsComputableMap P Q decodeF FK FB =
      ((∃ fK : ℕ → ℚ → ℕ, Computable₂ fK ∧
        ∀ i (ε : ℚ), 0 < ε → dist (FK (P.kSpecial i)) (Q.kSpecial (fK i ε)) < (ε : ℝ)) ∧
      (∃ fB : BTermCode → ℚ → BTermCode, Computable₂ fB ∧
        ∀ t (ε : ℚ), 0 < ε →
          dist (FB (P.evalBTerm decodeF t)) (Q.evalBTerm decodeF (fB t ε)) < (ε : ℝ))) := by rfl

/-- A computable isomorphism between two presentations `P` and `Q` consists of a pair of bijections
`(eK, eB)` such that both `(eK, eB)` and `(eK.symm, eB.symm)` are computable maps, `eK` and `eB`
are isometries, `eB` preserves measure, and `(eK, eB)` intertwines all formula-event maps. -/
def IsComputableIso (P : Presentation M μ₁) (Q : Presentation M μ₂)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n))
    (eK : RandomVar M μ₁ ≃ RandomVar M μ₂)
    (eB : MeasureAlgebra μ₁ ≃ MeasureAlgebra μ₂) : Prop :=
  Isometry eK ∧ Isometry eB ∧
  (∀ a : MeasureAlgebra μ₁, (eB a).measure = a.measure) ∧
  (∀ (n : ℕ) (φ : L.Formula (Fin n)) (fs : Fin n → RandomVar M μ₁),
    eventMap φ (eK ∘ fs) = eB (eventMap φ fs)) ∧
  IsComputableMap P Q decodeF eK eB ∧
  IsComputableMap Q P decodeF eK.symm eB.symm

/-- Definitional unfolding of `Presentation.IsComputableIso`. -/
theorem isComputableIso_def (P : Presentation M μ₁) (Q : Presentation M μ₂)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n))
    (eK : RandomVar M μ₁ ≃ RandomVar M μ₂)
    (eB : MeasureAlgebra μ₁ ≃ MeasureAlgebra μ₂) :
    IsComputableIso P Q decodeF eK eB =
      (Isometry eK ∧ Isometry eB ∧
        (∀ a : MeasureAlgebra μ₁, (eB a).measure = a.measure) ∧
        (∀ (n : ℕ) (φ : L.Formula (Fin n)) (fs : Fin n → RandomVar M μ₁),
          eventMap φ (eK ∘ fs) = eB (eventMap φ fs)) ∧
        IsComputableMap P Q decodeF eK eB ∧
        IsComputableMap Q P decodeF eK.symm eB.symm) := by rfl

/-- Symmetry of `IsComputableIso`. -/
theorem IsComputableIso.symm {P : Presentation M μ₁} {Q : Presentation M μ₂}
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)}
    {eK : RandomVar M μ₁ ≃ RandomVar M μ₂}
    {eB : MeasureAlgebra μ₁ ≃ MeasureAlgebra μ₂}
    (h : IsComputableIso P Q decodeF eK eB) :
    IsComputableIso Q P decodeF eK.symm eB.symm := by
  rcases h with ⟨hisoK, hisoB, hmeas, hev, hfwd, hbwd⟩
  refine ⟨?_, ?_, ?_, ?_, hbwd, hfwd⟩
  · refine Isometry.of_dist_eq fun x y ↦ ?_
    simpa using (hisoK.dist_eq (eK.symm x) (eK.symm y)).symm
  · refine Isometry.of_dist_eq fun a b ↦ ?_
    simpa using (hisoB.dist_eq (eB.symm a) (eB.symm b)).symm
  · intro b
    simpa using (hmeas (eB.symm b)).symm
  · intro n φ fs
    have hcomp : eK ∘ (eK.symm ∘ fs) = fs := by ext i; simp
    have h1 := hev n φ (eK.symm ∘ fs)
    rw [hcomp] at h1
    exact (_root_.Equiv.eq_symm_apply eB).mpr h1.symm

/-- A computable map whose $\mathbb{K}$-component is an isometry sends `P`-computable points to
`Q`-computable points. -/
theorem IsComputableMap.isComputablePoint {P : Presentation M μ₁} {Q : Presentation M μ₂}
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)}
    {FK : RandomVar M μ₁ → RandomVar M μ₂} {FB : MeasureAlgebra μ₁ → MeasureAlgebra μ₂}
    (hmap : IsComputableMap P Q decodeF FK FB) (hiso : Isometry FK)
    {x : RandomVar M μ₁} (hx : P.IsComputablePoint x) :
    Q.IsComputablePoint (FK x) := by
  rcases hmap.1 with ⟨fK, hfK, hfK_spec⟩
  rcases hx with ⟨g, hg, hg_spec⟩
  have hhalf : Computable fun ε : ℚ ↦ ε / 2 :=
    computable_rat_div.comp Computable.id (Computable.const (2 : ℚ))
  refine ⟨fun ε ↦ fK (g (ε / 2)) (ε / 2),
    hfK.comp (hg.comp hhalf) hhalf, fun ε hε ↦ ?_⟩
  have hε2 : (0 : ℚ) < ε / 2 := by linarith
  have h1 : dist (FK x) (FK (P.kSpecial (g (ε / 2)))) < ((ε / 2 : ℚ) : ℝ) := by
    rw [hiso.dist_eq]; exact hg_spec (ε / 2) hε2
  have h2 : dist (FK (P.kSpecial (g (ε / 2)))) (Q.kSpecial (fK (g (ε / 2)) (ε / 2))) <
      ((ε / 2 : ℚ) : ℝ) := hfK_spec (g (ε / 2)) (ε / 2) hε2
  calc dist (FK x) (Q.kSpecial (fK (g (ε / 2)) (ε / 2)))
      ≤ dist (FK x) (FK (P.kSpecial (g (ε / 2)))) +
        dist (FK (P.kSpecial (g (ε / 2)))) (Q.kSpecial (fK (g (ε / 2)) (ε / 2))) :=
          dist_triangle _ _ _
    _ < ((ε / 2 : ℚ) : ℝ) + ((ε / 2 : ℚ) : ℝ) := add_lt_add h1 h2
    _ = (ε : ℝ) := by push_cast; ring

/-- A computable map whose $\mathbb{K}$-component is an isometry sends `P`-computable sequences to
`Q`-computable sequences. -/
theorem IsComputableMap.isComputableSeq {P : Presentation M μ₁} {Q : Presentation M μ₂}
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)}
    {FK : RandomVar M μ₁ → RandomVar M μ₂} {FB : MeasureAlgebra μ₁ → MeasureAlgebra μ₂}
    (hmap : IsComputableMap P Q decodeF FK FB) (hiso : Isometry FK)
    {x : ℕ → RandomVar M μ₁} (hx : P.IsComputableSeq x) :
    Q.IsComputableSeq (fun n ↦ FK (x n)) := by
  rcases hmap.1 with ⟨fK, hfK, hfK_spec⟩
  rcases hx with ⟨g, hg, hg_spec⟩
  have hhalf : Computable fun p : ℕ × ℚ ↦ p.2 / 2 :=
    computable_rat_div.comp Computable.snd (Computable.const (2 : ℚ))
  refine ⟨fun n ε ↦ fK (g n (ε / 2)) (ε / 2),
    Computable₂.mk (hfK.comp (hg.comp Computable.fst hhalf) hhalf), fun n ε hε ↦ ?_⟩
  have hε2 : (0 : ℚ) < ε / 2 := by linarith
  have h1 : dist (FK (x n)) (FK (P.kSpecial (g n (ε / 2)))) < ((ε / 2 : ℚ) : ℝ) := by
    rw [hiso.dist_eq]; exact hg_spec n (ε / 2) hε2
  have h2 : dist (FK (P.kSpecial (g n (ε / 2)))) (Q.kSpecial (fK (g n (ε / 2)) (ε / 2))) <
      ((ε / 2 : ℚ) : ℝ) := hfK_spec (g n (ε / 2)) (ε / 2) hε2
  calc dist (FK (x n)) (Q.kSpecial (fK (g n (ε / 2)) (ε / 2)))
      ≤ dist (FK (x n)) (FK (P.kSpecial (g n (ε / 2)))) +
        dist (FK (P.kSpecial (g n (ε / 2)))) (Q.kSpecial (fK (g n (ε / 2)) (ε / 2))) :=
          dist_triangle _ _ _
    _ < ((ε / 2 : ℚ) : ℝ) + ((ε / 2 : ℚ) : ℝ) := add_lt_add h1 h2
    _ = (ε : ℝ) := by push_cast; ring

end ComputableMaps

/-! ### 4. Transport Along Fiberwise Automorphisms and Measure-Preserving AE Isomorphisms -/

section Transport

section FiberTransport

variable {L : Language} {M : Type*} [L.Structure M]
variable [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Transport a presentation `P` along a measurable family of fiberwise `L`-automorphisms `τ`,
sending `kSpecial i` to `RandomVar.fiberMap μ τ hτ (P.kSpecial i)` and keeping `bSpecial` fixed. -/
def transportFiberMap (P : Presentation M μ) (τ : Ω → (M ≃[L] M))
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) : Presentation M μ where
  kSpecial i := RandomVar.fiberMap μ τ hτ (P.kSpecial i)
  bSpecial := P.bSpecial
  dense_kSpecial := by
    refine Metric.denseRange_iff.mpr fun y ε hε ↦ ?_
    obtain ⟨x, rfl⟩ := (RandomVar.fiberMap_bijective μ hτ).2 y
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp P.dense_kSpecial x ε hε
    exact ⟨i, by simpa [RandomVar.dist_fiberMap] using hi⟩

@[simp, grind =] theorem transportFiberMap_kSpecial (P : Presentation M μ) (τ : Ω → (M ≃[L] M))
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) (i : ℕ) :
    (P.transportFiberMap τ hτ).kSpecial i = RandomVar.fiberMap μ τ hτ (P.kSpecial i) := by rfl

@[simp, grind =] theorem transportFiberMap_bSpecial (P : Presentation M μ) (τ : Ω → (M ≃[L] M))
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) (j : ℕ) :
    (P.transportFiberMap τ hτ).bSpecial j = P.bSpecial j := by rfl

/-- Syntactic $\mathbb{B}$-term evaluation is strictly identical on `P` and
`P.transportFiberMap τ hτ`. -/
@[simp, grind =]
theorem evalBTerm_transportFiberMap (P : Presentation M μ) (τ : Ω → (M ≃[L] M))
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a))
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) (t : BTermCode) :
    (P.transportFiberMap τ hτ).evalBTerm decodeF t = P.evalBTerm decodeF t := by
  induction t with
  | spec j | bot | top => rfl
  | compl t ih => simp [ih]
  | sup t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | inf t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | event c args =>
    simp only [evalBTerm_event, transportFiberMap_kSpecial]
    exact eventMap_fiberMap μ hτ (decodeF c).2
      (fun i : Fin (decodeF c).1 ↦ P.kSpecial (args.getD i.1 0))

/-- Transporting a computable presentation along any measurable fiberwise `L`-automorphism
preserves computability. -/
theorem isComputablePresentation_transportFiberMap {P : Presentation M μ}
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)}
    (hP : P.IsComputablePresentation decodeF) (τ : Ω → (M ≃[L] M))
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) :
    (P.transportFiberMap τ hτ).IsComputablePresentation decodeF := by
  rcases hP with ⟨hdense, ⟨fK, hfK, hK⟩, ⟨fB, hfB, hB⟩, ⟨fM, hfM, hM⟩⟩
  refine ⟨by rwa [funext (P.evalBTerm_transportFiberMap τ hτ decodeF)],
    ⟨fK, hfK, fun i j ε hε ↦ ?_⟩, ⟨fB, hfB, fun t₁ t₂ ε hε ↦ ?_⟩, ⟨fM, hfM, fun t ε hε ↦ ?_⟩⟩
  · simpa [transportFiberMap_kSpecial, RandomVar.dist_fiberMap] using hK i j ε hε
  · simpa [evalBTerm_transportFiberMap] using hB t₁ t₂ ε hε
  · simpa [evalBTerm_transportFiberMap] using hM t ε hε

/-- The fiberwise `L`-automorphism `(Equiv.ofBijective (fiberMap μ τ hτ), _root_.Equiv.refl _)` is
a computable isomorphism from `P` to `P.transportFiberMap τ hτ`. -/
theorem isComputableIso_fiberMap (P : Presentation M μ)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) (τ : Ω → (M ≃[L] M))
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) :
    IsComputableIso P (P.transportFiberMap τ hτ) decodeF
      (_root_.Equiv.ofBijective (RandomVar.fiberMap μ τ hτ) (RandomVar.fiberMap_bijective μ hτ))
      (_root_.Equiv.refl (MeasureAlgebra μ)) := by
  refine ⟨RandomVar.isometry_fiberMap μ hτ, isometry_id, fun _ ↦ rfl,
    fun _ φ fs ↦ eventMap_fiberMap μ hτ φ fs, ?_, ?_⟩
  · refine ⟨⟨fun i _ ↦ i, Computable₂.mk Computable.fst, fun i ε hε ↦ ?_⟩,
      ⟨fun t _ ↦ t, Computable₂.mk Computable.fst, fun t ε hε ↦ ?_⟩⟩
    · simp only [_root_.Equiv.ofBijective_apply, transportFiberMap_kSpecial, dist_self]
      exact Rat.cast_pos.mpr hε
    · simp only [_root_.Equiv.refl_apply, evalBTerm_transportFiberMap, dist_self]
      exact Rat.cast_pos.mpr hε
  · refine ⟨⟨fun i _ ↦ i, Computable₂.mk Computable.fst, fun i ε hε ↦ ?_⟩,
      ⟨fun t _ ↦ t, Computable₂.mk Computable.fst, fun t ε hε ↦ ?_⟩⟩
    · have hinv :
          (_root_.Equiv.ofBijective (RandomVar.fiberMap μ τ hτ)
            (RandomVar.fiberMap_bijective μ hτ)).symm
            ((P.transportFiberMap τ hτ).kSpecial i) = P.kSpecial i := by
        apply (_root_.Equiv.ofBijective (RandomVar.fiberMap μ τ hτ)
          (RandomVar.fiberMap_bijective μ hτ)).injective
        simp [transportFiberMap_kSpecial]
      rw [hinv, dist_self]; exact Rat.cast_pos.mpr hε
    · simp only [_root_.Equiv.refl_symm, _root_.Equiv.refl_apply, evalBTerm_transportFiberMap,
        dist_self]
      exact Rat.cast_pos.mpr hε

end FiberTransport

section AEIsoTransport

variable {M : Type*} [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

/-- Transport a presentation `P` on `(Ω₁, μ₁)` along a measure-preserving almost-everywhere
isomorphism `e : MeasurePreservingAEIso μ₁ μ₂`. -/
def transportAEIso (P : Presentation M μ₁) (e : MeasurePreservingAEIso μ₁ μ₂) :
    Presentation M μ₂ where
  kSpecial i := e.mapRandomVar M (P.kSpecial i)
  bSpecial j := e.mapMeasureAlgebra (P.bSpecial j)
  dense_kSpecial := by
    refine Metric.denseRange_iff.mpr fun y ε hε ↦ ?_
    obtain ⟨x, rfl⟩ := (e.mapRandomVar M).surjective y
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp P.dense_kSpecial x ε hε
    exact ⟨i, by simpa [e.dist_mapRandomVar] using hi⟩

@[simp, grind =] theorem transportAEIso_kSpecial (P : Presentation M μ₁)
    (e : MeasurePreservingAEIso μ₁ μ₂) (i : ℕ) :
    (P.transportAEIso e).kSpecial i = e.mapRandomVar M (P.kSpecial i) := by rfl

@[simp, grind =] theorem transportAEIso_bSpecial (P : Presentation M μ₁)
    (e : MeasurePreservingAEIso μ₁ μ₂) (j : ℕ) :
    (P.transportAEIso e).bSpecial j = e.mapMeasureAlgebra (P.bSpecial j) := by rfl

section AEIsoStructure

variable {L : Language} [L.Structure M]

/-- Syntactic $\mathbb{B}$-term evaluation intertwines `transportAEIso` with
`e.mapMeasureAlgebra`. -/
@[simp, grind =]
theorem evalBTerm_transportAEIso (P : Presentation M μ₁) (e : MeasurePreservingAEIso μ₁ μ₂)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) (t : BTermCode) :
    (P.transportAEIso e).evalBTerm decodeF t = e.mapMeasureAlgebra (P.evalBTerm decodeF t) := by
  induction t with
  | spec j => rfl
  | bot | top => simp
  | compl t ih => simp [ih]
  | sup t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | inf t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | event c args =>
    simp only [evalBTerm_event, transportAEIso_kSpecial]
    exact e.eventMap_mapRandomVar (decodeF c).2
      (fun i : Fin (decodeF c).1 ↦ P.kSpecial (args.getD i.1 0))

/-- Transporting a computable presentation along a measure-preserving almost-everywhere
isomorphism preserves computability. -/
theorem isComputablePresentation_transportAEIso {P : Presentation M μ₁}
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)}
    (hP : P.IsComputablePresentation decodeF) (e : MeasurePreservingAEIso μ₁ μ₂) :
    (P.transportAEIso e).IsComputablePresentation decodeF := by
  rcases hP with ⟨hdense, ⟨fK, hfK, hK⟩, ⟨fB, hfB, hB⟩, ⟨fM, hfM, hM⟩⟩
  refine ⟨Metric.denseRange_iff.mpr fun b ε hε ↦ ?_,
    ⟨fK, hfK, fun i j ε hε ↦ ?_⟩, ⟨fB, hfB, fun t₁ t₂ ε hε ↦ ?_⟩, ⟨fM, hfM, fun t ε hε ↦ ?_⟩⟩
  · obtain ⟨a, rfl⟩ := e.mapMeasureAlgebra.surjective b
    obtain ⟨t, ht⟩ := Metric.denseRange_iff.mp hdense a ε hε
    exact ⟨t, by simpa [evalBTerm_transportAEIso, e.dist_mapMeasureAlgebra] using ht⟩
  · simpa [transportAEIso_kSpecial, e.dist_mapRandomVar] using hK i j ε hε
  · simpa [evalBTerm_transportAEIso, e.dist_mapMeasureAlgebra] using hB t₁ t₂ ε hε
  · simpa [evalBTerm_transportAEIso, e.mapMeasureAlgebra_measure] using hM t ε hε

/-- `(e.mapRandomVar M, e.mapMeasureAlgebra)` is a computable isomorphism from `P` to
`P.transportAEIso e`. -/
theorem isComputableIso_aeIso (P : Presentation M μ₁)
    (decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)) (e : MeasurePreservingAEIso μ₁ μ₂) :
    IsComputableIso P (P.transportAEIso e) decodeF (e.mapRandomVar M) e.mapMeasureAlgebra := by
  refine ⟨Isometry.of_dist_eq (e.dist_mapRandomVar (M := M)),
    Isometry.of_dist_eq e.dist_mapMeasureAlgebra, e.mapMeasureAlgebra_measure,
    fun n φ fs ↦ e.eventMap_mapRandomVar φ fs, ?_, ?_⟩
  · refine ⟨⟨fun i _ ↦ i, Computable₂.mk Computable.fst, fun i ε hε ↦ ?_⟩,
      ⟨fun t _ ↦ t, Computable₂.mk Computable.fst, fun t ε hε ↦ ?_⟩⟩
    · simp only [transportAEIso_kSpecial, dist_self]; exact Rat.cast_pos.mpr hε
    · simp only [evalBTerm_transportAEIso, dist_self]; exact Rat.cast_pos.mpr hε
  · refine ⟨⟨fun i _ ↦ i, Computable₂.mk Computable.fst, fun i ε hε ↦ ?_⟩,
      ⟨fun t _ ↦ t, Computable₂.mk Computable.fst, fun t ε hε ↦ ?_⟩⟩
    · rw [transportAEIso_kSpecial, _root_.Equiv.symm_apply_apply, dist_self]
      exact Rat.cast_pos.mpr hε
    · rw [evalBTerm_transportAEIso, _root_.Equiv.symm_apply_apply, dist_self]
      exact Rat.cast_pos.mpr hε

end AEIsoStructure

end AEIsoTransport

end Transport

/-! ### 5. C.e. Closed Subsets, Awareness, and Uniform Enumeration Criterion -/

section Awareness

variable {M : Type*} [MeasurableSpace M]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A subset `X ⊆ RandomVar M μ` is computably enumerable closed (`IsCEClosed`) in `P` if `X` is
closed and the set of pairs `(i, r) : ℕ × ℚ` with `0 < r` whose open ball `B(P.kSpecial i; r)`
meets `X` is computably enumerable. -/
def IsCEClosed (P : Presentation M μ) (X : Set (RandomVar M μ)) : Prop :=
  IsClosed X ∧ REPred (fun p : ℕ × ℚ ↦ 0 < p.2 ∧ ∃ x ∈ X, dist x (P.kSpecial p.1) < (p.2 : ℝ))

/-- Definitional unfolding of `Presentation.IsCEClosed`. -/
theorem isCEClosed_def (P : Presentation M μ) (X : Set (RandomVar M μ)) :
    P.IsCEClosed X =
      (IsClosed X ∧
        REPred (fun p : ℕ × ℚ ↦ 0 < p.2 ∧ ∃ x ∈ X, dist x (P.kSpecial p.1) < (p.2 : ℝ))) := by
  rfl

/-- A presentation `P` of `RandomVar M μ` is aware if the embedded set of constant random
variables `RandomVar.constSet M μ` is c.e. closed in `P`. -/
def IsAware (P : Presentation M μ) : Prop :=
  P.IsCEClosed (RandomVar.constSet M μ)

/-- Definitional unfolding of `Presentation.IsAware`. -/
theorem isAware_def (P : Presentation M μ) :
    P.IsAware = P.IsCEClosed (RandomVar.constSet M μ) := by rfl

end Awareness

section AwarenessProbability

variable {M : Type*} [MeasurableSpace M]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Characterization of `Presentation.IsAware` over a probability space: since
`RandomVar.constSet M μ` is always closed, awareness is equivalent to the c.e.-ness of the
rational-ball intersection predicate. -/
theorem isAware_iff (P : Presentation M μ) :
    P.IsAware ↔
      REPred (fun p : ℕ × ℚ ↦
        0 < p.2 ∧ ∃ a : M, dist (RandomVar.const μ a) (P.kSpecial p.1) < (p.2 : ℝ)) := by
  rw [isAware_def, isCEClosed_def]
  simp only [RandomVar.isClosed_constSet, true_and]
  have hiff : ∀ p : ℕ × ℚ,
      (0 < p.2 ∧ ∃ x ∈ RandomVar.constSet M μ, dist x (P.kSpecial p.1) < (p.2 : ℝ)) ↔
      (0 < p.2 ∧ ∃ a : M, dist (RandomVar.const μ a) (P.kSpecial p.1) < (p.2 : ℝ)) := fun p ↦ by
    refine and_congr_right fun _ ↦ ⟨fun ⟨x, hx, hd⟩ ↦ ?_, fun ⟨a, hd⟩ ↦ ?_⟩
    · rcases RandomVar.mem_constSet_iff.mp hx with ⟨a, rfl⟩; exact ⟨a, hd⟩
    · exact ⟨RandomVar.const μ a, RandomVar.mem_constSet_iff.mpr ⟨a, rfl⟩, hd⟩
  exact ⟨fun h ↦ h.of_eq hiff, fun h ↦ h.of_eq fun p ↦ (hiff p).symm⟩

private lemma exists_computableSeq_constSet_of_rePred
    [Nonempty M] {P : Presentation M μ}
    {approxKDist : ℕ × ℕ × ℚ → ℚ} (happroxK : Computable approxKDist)
    (happroxK_spec : ∀ i j (ε : ℚ), 0 < ε →
      |dist (P.kSpecial i) (P.kSpecial j) - (approxKDist (i, j, ε) : ℝ)| < (ε : ℝ))
    (hre : REPred (fun p : ℕ × ℚ ↦
      0 < p.2 ∧ ∃ a : M, dist (RandomVar.const μ a) (P.kSpecial p.1) < (p.2 : ℝ))) :
    ∃ a : ℕ → RandomVar M μ, P.IsComputableSeq a ∧ Set.range a = RandomVar.constSet M μ := by
  let S : Set (ℕ × ℚ) :=
    {p | 0 < p.2 ∧ p.2 < (1 / 4 : ℚ) ∧
      ∃ a : M, dist (RandomVar.const μ a) (P.kSpecial p.1) < (p.2 : ℝ)}
  have hS_re : REPred (· ∈ S) := by
    have hlt : ComputablePred fun p : ℕ × ℚ ↦ p.2 < (1 / 4 : ℚ) :=
      computablePred_ratLt Computable.snd (Computable.const (1 / 4 : ℚ))
    exact (hre.and hlt.to_re).of_eq fun p ↦ by simp only [S, mem_ofPred_eq]; tauto
  have hS_nonempty : S.Nonempty := by
    obtain ⟨a₀⟩ := ‹Nonempty M›
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp P.dense_kSpecial (RandomVar.const μ a₀) (1 / 8)
      (by norm_num)
    exact ⟨(i, 1 / 8), by norm_num, by norm_num, a₀, by simpa [dist_comm] using hi⟩
  obtain ⟨enum, henum_comp, henum_range⟩ :=
    (PaperLib.rePred_iff_exists_computable_range hS_nonempty).mp hS_re
  have henum_mem : ∀ n : ℕ, enum n ∈ S := fun n ↦ henum_range ▸ ⟨n, rfl⟩
  have huniq : ∀ p ∈ S, ∃! a : M, dist (RandomVar.const μ a) (P.kSpecial p.1) < (p.2 : ℝ) := by
    intro p hp; rcases hp.2.2 with ⟨a, ha⟩
    refine ⟨a, ha, fun b hb ↦ ?_⟩; by_contra hne
    have h1 := RandomVar.dist_const_of_ne (μ := μ) hne
    have hp2 : (p.2 : ℝ) < 1 / 4 := by
      have := Rat.cast_lt (K := ℝ).mpr hp.2.1; norm_num at this; exact this
    have htri : dist (RandomVar.const μ b) (RandomVar.const μ a) < 1 := by
      calc dist (RandomVar.const μ b) (RandomVar.const μ a)
          ≤ dist (RandomVar.const μ b) (P.kSpecial p.1) +
            dist (P.kSpecial p.1) (RandomVar.const μ a) := dist_triangle _ _ _
        _ = dist (RandomVar.const μ b) (P.kSpecial p.1) +
            dist (RandomVar.const μ a) (P.kSpecial p.1) := by rw [dist_comm (P.kSpecial p.1)]
        _ < (p.2 : ℝ) + (p.2 : ℝ) := add_lt_add hb ha
        _ < 1 := by linarith
    linarith
  choose aVal haVal using fun n : ℕ ↦ (henum_mem n).2.2
  let a : ℕ → RandomVar M μ := fun n ↦ RandomVar.const μ (aVal n)
  have ha_range : Set.range a = RandomVar.constSet M μ := by
    ext x; simp only [Set.mem_range, a, RandomVar.mem_constSet_iff]
    refine ⟨fun ⟨n, h⟩ ↦ h ▸ ⟨aVal n, rfl⟩, fun ⟨c, hc_eq⟩ ↦ ?_⟩; subst hc_eq
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp P.dense_kSpecial (RandomVar.const μ c) (1 / 8)
      (by norm_num)
    have hmemS : (i, (1 / 8 : ℚ)) ∈ S :=
      ⟨by norm_num, by norm_num, c, by simpa [dist_comm] using hi⟩
    obtain ⟨n, hn⟩ := henum_range.symm ▸ hmemS
    have hc : dist (RandomVar.const μ c) (P.kSpecial (enum n).1) < ((enum n).2 : ℝ) := by
      rw [hn]; simpa [dist_comm] using hi
    exact ⟨n, congrArg (RandomVar.const μ) ((huniq (enum n) (henum_mem n)).unique (haVal n) hc)⟩
  let condP : (ℕ × ℚ) → ℕ → Prop := fun p m ↦
    (enum m).2 < p.2 ∧ approxKDist ((enum p.1).1, (enum m).1, (1 / 16 : ℚ)) < (3 / 8 : ℚ)
  have hcondP_comp : ComputablePred fun q : (ℕ × ℚ) × ℕ ↦ condP q.1 q.2 := by
    have h1 : ComputablePred fun q : (ℕ × ℚ) × ℕ ↦ (enum q.2).2 < q.1.2 :=
      computablePred_ratLt (Computable.snd.comp (henum_comp.comp Computable.snd))
        (Computable.snd.comp Computable.fst)
    have h2 : ComputablePred fun q : (ℕ × ℚ) × ℕ ↦
        approxKDist ((enum q.1.1).1, (enum q.2).1, (1 / 16 : ℚ)) < (3 / 8 : ℚ) :=
      computablePred_ratLt
        (happroxK.comp
          ((Computable.fst.comp (henum_comp.comp (Computable.fst.comp Computable.fst))).pair
            ((Computable.fst.comp (henum_comp.comp Computable.snd)).pair
              (Computable.const (1 / 16 : ℚ)))))
        (Computable.const (3 / 8 : ℚ))
    exact computablePred_and h1 h2
  have hcondP_ex : ∀ p : ℕ × ℚ, 0 < p.2 → ∃ m : ℕ, condP p m := fun ⟨n, ε⟩ hε ↦ by
    let δ : ℚ := min (ε / 2) (1 / 16)
    have hδ_pos : (0 : ℚ) < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    have hδ_lt_q : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp P.dense_kSpecial (RandomVar.const μ (aVal n))
      (δ : ℝ) (Rat.cast_pos.mpr hδ_pos)
    have hj_16 : dist (RandomVar.const μ (aVal n)) (P.kSpecial j) < (1 / 16 : ℝ) := by
      have hδ16 : (δ : ℝ) ≤ ((1 / 16 : ℚ) : ℝ) :=
        Rat.cast_le.mpr (min_le_right (ε / 2) (1 / 16 : ℚ))
      norm_num at hδ16; exact hj.trans_le hδ16
    have hjd : (j, δ) ∈ S := ⟨hδ_pos, hδ_lt_q, aVal n, hj⟩
    obtain ⟨m, hm⟩ : (j, δ) ∈ Set.range enum := henum_range.symm ▸ hjd
    refine ⟨m, by rw [hm]; exact hδ_lt_ε, ?_⟩
    have hn4 : ((enum n).2 : ℝ) < 1 / 4 := by
      have := Rat.cast_lt (K := ℝ).mpr (henum_mem n).2.1; norm_num at this; exact this
    have hdist_nm : dist (P.kSpecial (enum n).1) (P.kSpecial (enum m).1) < (5 / 16 : ℝ) := by
      calc dist (P.kSpecial (enum n).1) (P.kSpecial (enum m).1)
          ≤ dist (P.kSpecial (enum n).1) (RandomVar.const μ (aVal n)) +
            dist (RandomVar.const μ (aVal n)) (P.kSpecial (enum m).1) := dist_triangle _ _ _
        _ < 1 / 4 + 1 / 16 := add_lt_add (by rw [dist_comm]; exact (haVal n).trans hn4)
            (by rw [hm]; exact hj_16)
        _ = 5 / 16 := by norm_num
    have habs := (abs_lt.mp (happroxK_spec (enum n).1 (enum m).1 (1 / 16) (by norm_num))).1
    exact Rat.cast_lt (K := ℝ).mp (by push_cast at habs ⊢; linarith)
  let condP' : (ℕ × ℚ) → ℕ → Prop := fun p m ↦ condP (p.1, effPosRat p.2) m
  have hcondP'_comp : ComputablePred fun q : (ℕ × ℚ) × ℕ ↦ condP' q.1 q.2 :=
    computablePred_comp hcondP_comp
      (((Computable.fst.comp Computable.fst).pair
        (computable_effPosRat.comp (Computable.snd.comp Computable.fst))).pair Computable.snd)
  have hcondP'_ex : ∀ p : ℕ × ℚ, ∃ m : ℕ, condP' p m := fun p ↦
    hcondP_ex (p.1, effPosRat p.2) (effPosRat_pos p.2)
  let findM : ℕ × ℚ → ℕ := fun p ↦ Nat.find (hcondP'_ex p)
  have hfindM_comp : Computable findM := Computable.find hcondP'_comp hcondP'_ex
  refine ⟨a, ⟨fun n ε ↦ (enum (findM (n, ε))).1,
    Computable₂.mk (Computable.fst.comp (henum_comp.comp hfindM_comp)), fun n ε hε ↦ ?_⟩, ha_range⟩
  set m := findM (n, ε)
  have hm_spec : condP (n, ε) m := by
    have h : condP (n, effPosRat ε) m := Nat.find_spec (hcondP'_ex (n, ε))
    dsimp only [condP] at h ⊢; rwa [effPosRat_of_pos hε] at h
  have ha_eq : aVal m = aVal n := by
    by_contra hne
    have h1 := RandomVar.dist_const_of_ne (μ := μ) hne
    have habs := (abs_lt.mp (happroxK_spec (enum n).1 (enum m).1 (1 / 16) (by norm_num))).2
    have hlt : (approxKDist ((enum n).1, (enum m).1, (1 / 16 : ℚ)) : ℝ) < (3 / 8 : ℝ) := by
      have := Rat.cast_lt (K := ℝ).mpr hm_spec.2; norm_num at this; exact this
    have hdist_mn : dist (P.kSpecial (enum m).1) (P.kSpecial (enum n).1) < (1 / 2 : ℝ) := by
      rw [dist_comm]; push_cast at habs; linarith
    have hn4 : ((enum n).2 : ℝ) < 1 / 4 := by
      have := Rat.cast_lt (K := ℝ).mpr (henum_mem n).2.1; norm_num at this; exact this
    have hm4 : ((enum m).2 : ℝ) < 1 / 4 := by
      have := Rat.cast_lt (K := ℝ).mpr (henum_mem m).2.1; norm_num at this; exact this
    have hA : dist (RandomVar.const μ (aVal m)) (P.kSpecial (enum m).1) < 1 / 4 :=
      (haVal m).trans hm4
    have hC : dist (P.kSpecial (enum n).1) (RandomVar.const μ (aVal n)) < 1 / 4 := by
      rw [dist_comm]; exact (haVal n).trans hn4
    have htri1 := dist_triangle (RandomVar.const μ (aVal m)) (P.kSpecial (enum m).1)
      (RandomVar.const μ (aVal n))
    have htri2 := dist_triangle (P.kSpecial (enum m).1) (P.kSpecial (enum n).1)
      (RandomVar.const μ (aVal n))
    linarith
  dsimp only [a]; rw [← ha_eq]; exact (haVal m).trans (Rat.cast_lt.mpr hm_spec.1)

private lemma rePred_of_exists_computableSeq_constSet {P : Presentation M μ}
    {approxKDist : ℕ × ℕ × ℚ → ℚ} (happroxK : Computable approxKDist)
    (happroxK_spec : ∀ i j (ε : ℚ), 0 < ε →
      |dist (P.kSpecial i) (P.kSpecial j) - (approxKDist (i, j, ε) : ℝ)| < (ε : ℝ))
    {a : ℕ → RandomVar M μ} (ha_seq : P.IsComputableSeq a)
    (hrange : Set.range a = RandomVar.constSet M μ) :
    REPred (fun p : ℕ × ℚ ↦
      0 < p.2 ∧ ∃ c : M, dist (RandomVar.const μ c) (P.kSpecial p.1) < (p.2 : ℝ)) := by
  rcases ha_seq with ⟨f, hf, hf_spec⟩
  let Q : (ℕ × ℚ) × (ℕ × ℕ) → Prop := fun q ↦
    0 < q.1.2 ∧
    approxKDist (q.1.1, f q.2.1 ((2 : ℚ)⁻¹ ^ q.2.2), (2 : ℚ)⁻¹ ^ q.2.2) +
      (2 : ℚ) * ((2 : ℚ)⁻¹ ^ q.2.2) < q.1.2
  have hQ_comp : ComputablePred Q := by
    have hpos : ComputablePred fun q : (ℕ × ℚ) × (ℕ × ℕ) ↦ (0 : ℚ) < q.1.2 :=
      computablePred_ratLt (Computable.const (0 : ℚ)) (Computable.snd.comp Computable.fst)
    have heps : Computable fun q : (ℕ × ℚ) × (ℕ × ℕ) ↦ (2 : ℚ)⁻¹ ^ q.2.2 :=
      computable_rat_two_inv_pow.comp (Computable.snd.comp Computable.snd)
    have hfn : Computable fun q : (ℕ × ℚ) × (ℕ × ℕ) ↦ f q.2.1 ((2 : ℚ)⁻¹ ^ q.2.2) :=
      hf.comp (Computable.fst.comp Computable.snd) heps
    have happ : Computable fun q : (ℕ × ℚ) × (ℕ × ℕ) ↦
        approxKDist (q.1.1, f q.2.1 ((2 : ℚ)⁻¹ ^ q.2.2), (2 : ℚ)⁻¹ ^ q.2.2) :=
      happroxK.comp ((Computable.fst.comp Computable.fst).pair (hfn.pair heps))
    have hlhs := computable_rat_add.comp happ
      (computable_rat_mul.comp (Computable.const (2 : ℚ)) heps)
    exact computablePred_and hpos (computablePred_ratLt hlhs (Computable.snd.comp Computable.fst))
  refine (PaperLib.REPred.exists_primcodable hQ_comp.to_re).of_eq fun ⟨i, r⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨n, k⟩, hrpos, hlt⟩
    have han : a n ∈ RandomVar.constSet M μ := hrange ▸ Set.mem_range_self n
    rcases RandomVar.mem_constSet_iff.mp han with ⟨c, hc⟩
    refine ⟨hrpos, c, ?_⟩; rw [hc]
    have h1r : dist (a n) (P.kSpecial (f n ((2 : ℚ)⁻¹ ^ k))) < (2 : ℝ)⁻¹ ^ k := by
      simpa using hf_spec n ((2 : ℚ)⁻¹ ^ k) (by positivity)
    have h2r : dist (P.kSpecial i) (P.kSpecial (f n ((2 : ℚ)⁻¹ ^ k))) <
        (approxKDist (i, f n ((2 : ℚ)⁻¹ ^ k), (2 : ℚ)⁻¹ ^ k) : ℝ) + (2 : ℝ)⁻¹ ^ k := by
      have := (abs_lt.mp (happroxK_spec i (f n ((2 : ℚ)⁻¹ ^ k)) ((2 : ℚ)⁻¹ ^ k) (by positivity))).2
      push_cast at this; linarith
    have hltR : (approxKDist (i, f n ((2 : ℚ)⁻¹ ^ k), (2 : ℚ)⁻¹ ^ k) : ℝ) +
        2 * ((2 : ℝ)⁻¹ ^ k) < (r : ℝ) := by simpa using Rat.cast_lt (K := ℝ).mpr hlt
    have htri := dist_triangle (a n) (P.kSpecial (f n ((2 : ℚ)⁻¹ ^ k))) (P.kSpecial i)
    rw [dist_comm (P.kSpecial (f n ((2 : ℚ)⁻¹ ^ k))) (P.kSpecial i)] at htri
    linarith
  · rintro ⟨hrpos, c, hc⟩
    obtain ⟨n, hn⟩ : RandomVar.const μ c ∈ Set.range a :=
      hrange.symm ▸ RandomVar.mem_constSet_iff.mpr ⟨c, rfl⟩
    have hgap : (0 : ℝ) < (r : ℝ) - dist (a n) (P.kSpecial i) := by rw [hn]; linarith
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 4 * ((2 : ℝ)⁻¹ ^ k) < (r : ℝ) - dist (a n) (P.kSpecial i) := by
      have ht : Filter.Tendsto (fun k : ℕ ↦ 4 * ((2 : ℝ)⁻¹ ^ k)) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 4
      obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp ht) _ hgap
      have hk0 := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk0
      exact ⟨k, hk0⟩
    refine ⟨(n, k), hrpos, ?_⟩
    have h1r : dist (a n) (P.kSpecial (f n ((2 : ℚ)⁻¹ ^ k))) < (2 : ℝ)⁻¹ ^ k := by
      simpa using hf_spec n ((2 : ℚ)⁻¹ ^ k) (by positivity)
    have h2r : (approxKDist (i, f n ((2 : ℚ)⁻¹ ^ k), (2 : ℚ)⁻¹ ^ k) : ℝ) <
        dist (P.kSpecial i) (P.kSpecial (f n ((2 : ℚ)⁻¹ ^ k))) + (2 : ℝ)⁻¹ ^ k := by
      have := (abs_lt.mp (happroxK_spec i (f n ((2 : ℚ)⁻¹ ^ k)) ((2 : ℚ)⁻¹ ^ k) (by positivity))).1
      push_cast at this; linarith
    have htri : dist (P.kSpecial i) (P.kSpecial (f n ((2 : ℚ)⁻¹ ^ k))) ≤
        dist (a n) (P.kSpecial i) + dist (a n) (P.kSpecial (f n ((2 : ℚ)⁻¹ ^ k))) := by
      rw [dist_comm (a n) (P.kSpecial i)]; exact dist_triangle _ _ _
    exact Rat.cast_lt (K := ℝ).mp (by push_cast; linarith)

/-- **Awareness criterion** (Cuervo Ovalle–Goldbring): a computable presentation `P` of a
randomization over a probability space (with nonempty discrete countable structure `M`) is aware
if and only if there exists a `P`-computable sequence `a : ℕ → RandomVar M μ` whose range is
exactly `RandomVar.constSet M μ`. -/
theorem isAware_iff_exists_computableSeq_constSet
    {L : Language} [L.Structure M] [DiscreteMeasurableSpace M] [Countable M] [Nonempty M]
    {P : Presentation M μ}
    {decodeF : ℕ → Σ n : ℕ, L.Formula (Fin n)} (hP : P.IsComputablePresentation decodeF) :
    P.IsAware ↔
      ∃ a : ℕ → RandomVar M μ, P.IsComputableSeq a ∧ Set.range a = RandomVar.constSet M μ := by
  rcases hP.2.1 with ⟨approxKDist, happroxK, happroxK_spec⟩
  rw [isAware_iff]
  exact ⟨exists_computableSeq_constSet_of_rePred happroxK happroxK_spec,
    fun ⟨_, ha_seq, hrange⟩ ↦
      rePred_of_exists_computableSeq_constSet happroxK happroxK_spec ha_seq hrange⟩

end AwarenessProbability

end Presentation

/-! ### 6. Concrete Examples on `Bool` and `∅` -/

section Examples

/-- Every presentation `P` of `RandomVar Bool unitIcoMeasure` has a `P`-computable point (every
special point) and a non-`P`-computable point (by uncountability of
`RandomVar Bool unitIcoMeasure`). -/
theorem exists_isComputablePoint_and_not_isComputablePoint_bool
    (P : Presentation Bool unitIcoMeasure) :
    (∃ x : RandomVar Bool unitIcoMeasure, P.IsComputablePoint x) ∧
    (∃ y : RandomVar Bool unitIcoMeasure, ¬ P.IsComputablePoint y) := by
  classical
  refine ⟨⟨P.kSpecial 0, P.isComputablePoint_kSpecial 0⟩, ?_⟩
  by_contra hall
  push Not at hall
  let choosePt : Nat.Partrec.Code → RandomVar Bool unitIcoMeasure := fun c ↦
    if h : ∃ x : RandomVar Bool unitIcoMeasure, P.IsFastName x c.eval then
      h.choose
    else P.kSpecial 0
  have hcomp_countable :
      Set.Countable {x : RandomVar Bool unitIcoMeasure | P.IsComputablePoint x} := by
    have hsub : {x : RandomVar Bool unitIcoMeasure | P.IsComputablePoint x} ⊆
        Set.range choosePt := by
      intro x hx
      obtain ⟨φ, hφ⟩ := (P.isComputablePoint_iff_exists_isFastName x).mp hx
      obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hφ.1)
      have hfast : P.IsFastName x c.eval := by
        have hEq : c.eval = φ := funext fun n ↦ by
          have := congrArg (fun f ↦ f n) hc
          simpa using this
        rwa [hEq]
      refine ⟨c, ?_⟩
      have hex : ∃ y : RandomVar Bool unitIcoMeasure, P.IsFastName y c.eval := ⟨x, hfast⟩
      dsimp only [choosePt]
      rw [dite_eq_left hex]
      have hy := hex.choose_spec
      apply eq_of_forall_dist_le
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have h1 : dist hex.choose (P.kSpecial ((c.eval n).get (hy.2.1 n))) < (2 : ℝ)⁻¹ ^ n := by
        rw [dist_comm]; exact hy.2.2 n (hy.2.1 n)
      have h2 := hfast.2.2 n (hfast.2.1 n)
      have htri : dist hex.choose x ≤
          dist hex.choose (P.kSpecial ((c.eval n).get (hy.2.1 n))) +
          dist (P.kSpecial ((c.eval n).get (hfast.2.1 n))) x := dist_triangle _ _ _
      linarith
    exact (Set.countable_range _).mono hsub
  have huniv_countable : Set.Countable (Set.univ : Set (RandomVar Bool unitIcoMeasure)) :=
    hcomp_countable.mono fun x _ ↦ hall x
  let ind : UnitIco → RandomVar Bool unitIcoMeasure := fun t ↦
    RandomVar.mk unitIcoMeasure (fun s ↦ decide (s.1 < t.1)) <| by
      have hEq : (fun s : UnitIco ↦ decide (s.1 < t.1)) =
          fun s : UnitIco ↦ if s.1 < t.1 then true else false := by ext s; simp
      rw [hEq]
      exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
        measurable_const measurable_const
  have hind_inj : Injective ind := by
    intro t₁ t₂ hEq
    by_contra hne
    have hlt_or : t₁.1 < t₂.1 ∨ t₂.1 < t₁.1 := lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h))
    have hdist : dist (ind t₁) (ind t₂) = 0 := by rw [hEq, dist_self]
    rcases hlt_or with hlt | hlt
    · have hsub : Subtype.val ⁻¹' Set.Ico t₁.1 t₂.1 ⊆
          {s : UnitIco | decide (s.1 < t₁.1) ≠ decide (s.1 < t₂.1)} := by
        intro s hs
        simp only [mem_preimage, mem_Ico] at hs
        simp only [mem_ofPred_eq, ne_eq, decide_eq_decide]
        intro hiff; exact (not_lt.mpr hs.1) (hiff.mpr hs.2)
      have hpos : (0 : ℝ) < dist (ind t₁) (ind t₂) := by
        dsimp only [ind]; rw [RandomVar.dist_mk_mk]
        calc (0 : ℝ) < t₂.1 - t₁.1 := sub_pos.mpr hlt
          _ = unitIcoMeasure.real (Subtype.val ⁻¹' Set.Ico t₁.1 t₂.1) :=
              (unitIcoMeasure_real_preimage_Ico t₁.2.1 hlt.le t₂.2.2.le).symm
          _ ≤ unitIcoMeasure.real {s : UnitIco | decide (s.1 < t₁.1) ≠ decide (s.1 < t₂.1)} :=
              measureReal_mono hsub
      linarith
    · have hsub : Subtype.val ⁻¹' Set.Ico t₂.1 t₁.1 ⊆
          {s : UnitIco | decide (s.1 < t₁.1) ≠ decide (s.1 < t₂.1)} := by
        intro s hs
        simp only [mem_preimage, mem_Ico] at hs
        simp only [mem_ofPred_eq, ne_eq, decide_eq_decide]
        intro hiff; exact (not_lt.mpr hs.1) (hiff.mp hs.2)
      have hpos : (0 : ℝ) < dist (ind t₁) (ind t₂) := by
        dsimp only [ind]; rw [RandomVar.dist_mk_mk]
        calc (0 : ℝ) < t₁.1 - t₂.1 := sub_pos.mpr hlt
          _ = unitIcoMeasure.real (Subtype.val ⁻¹' Set.Ico t₂.1 t₁.1) :=
              (unitIcoMeasure_real_preimage_Ico t₂.2.1 hlt.le t₁.2.2.le).symm
          _ ≤ unitIcoMeasure.real {s : UnitIco | decide (s.1 < t₁.1) ≠ decide (s.1 < t₂.1)} :=
              measureReal_mono hsub
      linarith
  have hCountRV : Countable (RandomVar Bool unitIcoMeasure) :=
    Set.countable_univ_iff.mp huniv_countable
  have hCountIco : Countable UnitIco := hind_inj.countable
  have hIco_countable : Set.Countable (Set.Ico (0 : ℝ) 1) := Set.countable_coe_iff.mp hCountIco
  have hvol : volume (Set.Ico (0 : ℝ) 1) = 0 := hIco_countable.measure_zero volume
  rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at hvol
  exact one_ne_zero hvol

/-- Any singleton `{x}` of a non-`P`-computable point fails to be c.e. closed in `P`. -/
theorem not_isCEClosed_singleton_of_not_isComputablePoint
    {M : Type*} [MeasurableSpace M]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Presentation M μ} {x : RandomVar M μ}
    (hx : ¬ P.IsComputablePoint x) : ¬ P.IsCEClosed {x} := by
  intro hce
  apply hx
  have hre : REPred fun p : ℕ × ℚ ↦ 0 < p.2 ∧ dist x (P.kSpecial p.1) < (p.2 : ℝ) :=
    hce.2.of_eq fun p ↦ by simp
  obtain ⟨sel, hsel, hsound, hdom⟩ :=
    PaperLib.REPred.exists_partrec_selector (R := fun ε : ℚ ↦ fun i : ℕ ↦
      0 < ε ∧ dist x (P.kSpecial i) < (ε : ℝ))
      (hre.comp (Computable.snd.pair Computable.fst))
  have htot : ∀ ε : ℚ, (sel (Presentation.effPosRat ε)).Dom := fun ε ↦ by
    rw [hdom]
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp P.dense_kSpecial x
      (Presentation.effPosRat ε : ℝ) (Rat.cast_pos.mpr (Presentation.effPosRat_pos ε))
    exact ⟨i, Presentation.effPosRat_pos ε, by simpa [dist_comm] using hi⟩
  let g : ℚ → ℕ := fun ε ↦ (sel (Presentation.effPosRat ε)).get (htot ε)
  have hg : Computable g :=
    (hsel.comp Presentation.computable_effPosRat).of_eq_tot fun ε ↦ Part.get_mem (htot ε)
  refine ⟨g, hg, fun ε hε ↦ ?_⟩
  have hres := hsound (Presentation.effPosRat ε) (g ε) (Part.get_mem (htot ε))
  simpa [Presentation.effPosRat_of_pos hε] using hres.2

/-- The empty set `∅` is c.e. closed in any presentation `P`. -/
theorem Presentation.isCEClosed_empty {M : Type*} [MeasurableSpace M]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (P : Presentation M μ) : P.IsCEClosed ∅ := by
  refine ⟨isClosed_empty, ?_⟩
  have hnone : Partrec fun _ : ℕ × ℚ ↦ (Part.none : Part Unit) := Partrec.none
  refine hnone.dom_re.of_eq fun p ↦ ?_
  simp

end Examples

end PaperLib.FirstOrder.Language.Randomization
