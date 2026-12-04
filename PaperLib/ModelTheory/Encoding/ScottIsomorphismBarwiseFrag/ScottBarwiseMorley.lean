module

public import PaperLib.ModelTheory.Infinitary.SigmaOrbit
public import PaperLib.ModelTheory.Encoding.LogicAction.StructureSpace
public import TauCeti.ModelTheory.ModelExistence.OmittingTypes
public import TauCeti.ModelTheory.Scott.Height

import PaperLib.ModelTheory.AbstractLogic.Defs
import PaperLib.ModelTheory.BackAndForth.RelationalBridge
import PaperLib.ModelTheory.Infinitary.LopezEscobar
import PaperLib.ModelTheory.Infinitary.PositiveHierarchy
import PaperLib.ModelTheory.Encoding.LogicAction.OrbitPolish
import PaperLib.ModelTheory.Scott.Invariance
import PaperLib.ModelTheory.Scott.QuantifierRank
import TauCeti.ModelTheory.Counting.Morley
import TauCeti.ModelTheory.Infinitary.GraphTranslation.BackTranslate
import TauCeti.ModelTheory.Infinitary.GraphTranslation.Reconstruction
import TauCeti.ModelTheory.Infinitary.Infinite
import TauCeti.ModelTheory.Scott.DenseLinearOrder
import TauCeti.ModelTheory.Scott.ExtensionPair
import TauCeti.ModelTheory.Scott.Finite
import TauCeti.ModelTheory.Scott.Isomorphism
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Scott Canonical Sentences, Barwise Fragments, and the Infinitary Morley Number

This module unifies the model-theoretic, syntactic, and descriptive-set-theoretic foundations of
countably infinitary logic $\mathcal{L}_{\omega_1\omega}$ over canonical shared carriers, proved
under standard Lean axioms:

1. **Ordinal Back-and-Forth Levels and Carol Karp's Theorem**:
   `tupleBFEquiv`, `potentialIsomorphic`, `infinitaryEquivAt`, and `infinitaryEquiv` establish
   quantifier-rank preservation, general-signature Karp's theorem
   (`karpTheorem_infinitaryEquiv_iff_backForth`), coded-carrier Karp equivalence, and countable
   isomorphism characterization.
2. **Tuple Orbit Ranks, Stabilization, and Scott Rank**:
   `tupleOrbitRank`, `scottStabilizationOrdinal`, `scottRank`, `scottHeight`, `piScottRank`, and
   `sigmaScottRank` provide universe-polymorphic isomorphism invariance, successor–limit
   dichotomy, finite-structure bounds, rank-$1$ extension-pair equivalence, and countable-ordinal
   bounds `< ω₁` (`scottRank_countableStructure_isCountableOrd`), reusing
   `FirstOrder.Language.IsScottSentence` and bridging positive $\Sigma/\Pi$ classes to the Lévy
   hierarchy.
3. **Dana Scott's Canonical Sentence and Scott's Isomorphism Theorem**:
   `canonicalScottSentence` constructs a canonical $\mathcal{L}_{\omega_1\omega}$ Scott sentence
   over any countable language, proving `scottIsomorphismTheorem_canonicalSentence_char`,
   quantifier-rank and Lévy $\Pi/\Sigma$ bounds, and the DLO rank-$1$ / uncountable separation
   witness.
4. **Barwise Fragments, Model Existence, Compactness Boundary, and Infinitary Morley Bounds**:
   Compactness for finitary theories in $\mathcal{L}_{\omega_1\omega}$ contrasts with countable
   fragment non-compactness; consistency properties and formation-closed fragments yield model
   existence and omitting types; López–Escobar Borel definability and Morley's dichotomy hold on
   `L.StructureSpace ℕ`; and countable well-orderings and $\beth_\alpha$ are cofinal across
   $\alpha < \omega_1$.

## Main declarations

- `ModelTheory.ScottKPTCooper.karpTheorem_infinitaryEquiv_iff_backForth`
- `ModelTheory.ScottKPTCooper.scottRank_countableStructure_isCountableOrd`
- `ModelTheory.ScottKPTCooper.canonicalScottSentence`
- `ModelTheory.ScottKPTCooper.scottIsomorphismTheorem_canonicalSentence_char`
- `ModelTheory.ScottKPTCooper.theoryω_isCompact_of_finitary`
- `ModelTheory.ScottKPTCooper.countable_fragment_modelExistence`
- `ModelTheory.ScottKPTCooper.countable_fragment_omittingTypes`
- `ModelTheory.ScottKPTCooper.lopezEscobar_structureSpace_iff`
- `ModelTheory.ScottKPTCooper.morley_countableModelClasses_dichotomy`
- `ModelTheory.ScottKPTCooper.beth_lt_omega_one_cofinal`
-/

public section

universe u v w w' w'' o o' uι uκ

namespace ModelTheory.ScottKPTCooper

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language
open TauCeti
open scoped Cardinal Ordinal

/-! ### 1. Back-and-Forth Levels `≡_α` and Carol Karp's Theorem -/

section KarpAndBackForth

variable {L : Language.{u, v}}

section RelationalBF

variable [L.IsRelational]
variable {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- Back-and-forth equivalence of `n`-tuples at ordinal depth `α` in a relational language. -/
noncomputable def tupleBFEquiv (α : Ordinal.{o}) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  TauCeti.BFEquiv (L := L) α n a b

/-- Characterization of `tupleBFEquiv` in terms of `TauCeti.BFEquiv`. -/
@[simp, grind =] theorem tupleBFEquiv_iff (α : Ordinal.{o}) {n : ℕ} (a : Fin n → M)
    (b : Fin n → N) : tupleBFEquiv (L := L) α a b ↔ TauCeti.BFEquiv (L := L) α n a b := Iff.rfl

/-- At level `0`, `tupleBFEquiv` coincides with atomic-type agreement. -/
theorem tupleBFEquiv_zero_iff {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    tupleBFEquiv (L := L) (0 : Ordinal.{o}) a b ↔ TauCeti.SameAtomicType (L := L) a b :=
  TauCeti.BFEquiv.zero

/-- Successor unfolding for `tupleBFEquiv`. -/
theorem tupleBFEquiv_add_one_iff (α : Ordinal.{o}) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    tupleBFEquiv (L := L) (α + 1) a b ↔ tupleBFEquiv (L := L) α a b ∧
      (∀ x : M, ∃ y : N, tupleBFEquiv (L := L) α (Fin.snoc a x) (Fin.snoc b y)) ∧
      (∀ y : N, ∃ x : M, tupleBFEquiv (L := L) α (Fin.snoc a x) (Fin.snoc b y)) :=
  TauCeti.BFEquiv.add_one α a b

/-- Limit unfolding for `tupleBFEquiv`. -/
theorem tupleBFEquiv_limit_iff {α : Ordinal.{o}} (hα : Order.IsSuccLimit α) {n : ℕ}
    (a : Fin n → M) (b : Fin n → N) :
    tupleBFEquiv (L := L) α a b ↔ ∀ β < α, tupleBFEquiv (L := L) β a b :=
  TauCeti.BFEquiv.limit hα a b

/-- Reflexivity of `tupleBFEquiv`. -/
@[refl] theorem tupleBFEquiv_refl (α : Ordinal.{o}) {n : ℕ} (a : Fin n → M) :
    tupleBFEquiv (L := L) α a a := TauCeti.BFEquiv.refl α a

/-- Symmetry of `tupleBFEquiv`. -/
@[symm] theorem tupleBFEquiv_symm {α : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : tupleBFEquiv (L := L) α a b) : tupleBFEquiv (L := L) α b a := h.symm

/-- Transitivity of `tupleBFEquiv`. -/
@[trans] theorem tupleBFEquiv_trans {α : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    {c : Fin n → P} (hab : tupleBFEquiv (L := L) α a b) (hbc : tupleBFEquiv (L := L) α b c) :
    tupleBFEquiv (L := L) α a c := hab.trans hbc

/-- Downward ordinal monotonicity of `tupleBFEquiv`. -/
theorem tupleBFEquiv_mono {α β : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hαβ : α ≤ β) (h : tupleBFEquiv (L := L) β a b) : tupleBFEquiv (L := L) α a b :=
  h.mono hαβ

/-- Tuples equivalent at level `α` satisfy the same infinitary formulas of quantifier rank
`≤ α`. -/
theorem tupleBFEquiv_realize_iff_of_qrank_le {κ : Type uκ} {n : ℕ}
    (φ : L.BoundedFormulaInf κ Empty n) {α : Ordinal.{o}} {a : Fin n → M} {b : Fin n → N}
    (hab : tupleBFEquiv (L := L) α a b)
    (hrank : Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α) (v : Empty → M) (w : Empty → N) :
    φ.Realize v a ↔ φ.Realize w b := TauCeti.BFEquiv.realize_iff_of_qrank_le φ hab hrank v w

end RelationalBF

section GeneralKarp

/-- Two `L`-structures are potentially isomorphic (partially isomorphic) when a nonempty family of
finitely generated partial equivalences has the back-and-forth extension property. -/
def potentialIsomorphic (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : Prop :=
  TauCeti.PotentialIso (L := L) M N

/-- Reflexivity of `potentialIsomorphic`. -/
@[refl, simp] theorem potentialIsomorphic_refl (M : Type w) [L.Structure M] :
    potentialIsomorphic (L := L) M M := (Language.Equiv.refl L M).potentialIso

/-- Agreement on all `L_{∞ω}` sentences with branching carrier `κ`. -/
def infinitaryEquivAt (κ : Type uκ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    Prop := TauCeti.InfEquivAt (L := L) κ M N

/-- Full `L_{∞ω}`-equivalence across all branching carriers in `Type (max w w')`. -/
def infinitaryEquiv (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : Prop :=
  TauCeti.InfEquivW (L := L) M N

/-- Characterization of `infinitaryEquivAt` as agreement on every `L.SentenceInf κ`. -/
@[simp, grind =] theorem infinitaryEquivAt_iff (κ : Type uκ) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    infinitaryEquivAt (L := L) κ M N ↔
      ∀ φ : L.SentenceInf κ, φ.Realize M ↔ φ.Realize N := TauCeti.infEquivAt_iff

/-- Reflexivity of `infinitaryEquivAt`. -/
@[refl] theorem infinitaryEquivAt_refl (κ : Type uκ) (M : Type w) [L.Structure M] :
    infinitaryEquivAt (L := L) κ M M := (infinitaryEquivAt_iff κ).mpr fun _ ↦ Iff.rfl

/-- Reflexivity of `infinitaryEquiv`. -/
@[refl, simp] theorem infinitaryEquiv_refl (M : Type w) [L.Structure M] :
    infinitaryEquiv (L := L) M M :=
  TauCeti.infEquivW_iff.mpr fun κ ↦ infinitaryEquivAt_refl κ M

variable {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- Characterization of `potentialIsomorphic` via `TauCeti.PotentialIso`. -/
@[simp, grind =] theorem potentialIsomorphic_iff :
    potentialIsomorphic (L := L) M N ↔ TauCeti.PotentialIso (L := L) M N := Iff.rfl

/-- Symmetry of `potentialIsomorphic`. -/
@[symm] theorem potentialIsomorphic_symm (h : potentialIsomorphic (L := L) M N) :
    potentialIsomorphic (L := L) N M := h.symm

/-- Transitivity of `potentialIsomorphic`. -/
@[trans] theorem potentialIsomorphic_trans (h₁ : potentialIsomorphic (L := L) M N)
    (h₂ : potentialIsomorphic (L := L) N P) : potentialIsomorphic (L := L) M P := h₁.trans h₂

/-- Any `L`-isomorphism induces a potential isomorphism. -/
theorem potentialIsomorphic_of_equiv (e : M ≃[L] N) :
    potentialIsomorphic (L := L) M N := e.potentialIso

/-- Symmetry of `infinitaryEquivAt`. -/
@[symm] theorem infinitaryEquivAt_symm {κ : Type uκ} (h : infinitaryEquivAt (L := L) κ M N) :
    infinitaryEquivAt (L := L) κ N M :=
  (infinitaryEquivAt_iff κ).mpr fun φ ↦ ((infinitaryEquivAt_iff κ).mp h φ).symm

/-- Transitivity of `infinitaryEquivAt`. -/
@[trans] theorem infinitaryEquivAt_trans {κ : Type uκ} (h₁ : infinitaryEquivAt (L := L) κ M N)
    (h₂ : infinitaryEquivAt (L := L) κ N P) : infinitaryEquivAt (L := L) κ M P :=
  (infinitaryEquivAt_iff κ).mpr fun φ ↦
    ((infinitaryEquivAt_iff κ).mp h₁ φ).trans ((infinitaryEquivAt_iff κ).mp h₂ φ)

/-- Contravariant transport of `infinitaryEquivAt` along an index coding. -/
theorem infinitaryEquivAt_of_reindex {ι : Type uι} {κ : Type uκ} (c : TauCeti.IndexCoding ι κ)
    (h : infinitaryEquivAt (L := L) κ M N) : infinitaryEquivAt (L := L) ι M N :=
  TauCeti.InfEquivAt.of_reindex c h

/-- Characterization of `infinitaryEquiv` in terms of `TauCeti.InfEquivW`. -/
@[simp, grind =] theorem infinitaryEquiv_iff : infinitaryEquiv (L := L) M N ↔
    ∀ κ : Type (max w w'), infinitaryEquivAt (L := L) κ M N := TauCeti.infEquivW_iff

/-- **Karp's Theorem**: over any first-order language `L`, two structures are `L_{∞ω}`-equivalent
if and only if they are potentially isomorphic. -/
theorem karpTheorem_infinitaryEquiv_iff_backForth :
    infinitaryEquiv (L := L) M N ↔ potentialIsomorphic (L := L) M N :=
  (FirstOrder.Language.potentialIso_iff_infEquivW (L := L) (M := M) (N := N)).symm

/-- Symmetry of `infinitaryEquiv`. -/
@[symm] theorem infinitaryEquiv_symm (h : infinitaryEquiv (L := L) M N) :
    infinitaryEquiv (L := L) N M :=
  karpTheorem_infinitaryEquiv_iff_backForth.mpr
    (karpTheorem_infinitaryEquiv_iff_backForth.mp h).symm

/-- Transitivity of `infinitaryEquiv`. -/
@[trans] theorem infinitaryEquiv_trans (h₁ : infinitaryEquiv (L := L) M N)
    (h₂ : infinitaryEquiv (L := L) N P) : infinitaryEquiv (L := L) M P :=
  karpTheorem_infinitaryEquiv_iff_backForth.mpr
    ((karpTheorem_infinitaryEquiv_iff_backForth.mp h₁).trans
      (karpTheorem_infinitaryEquiv_iff_backForth.mp h₂))

/-- **Karp's Theorem at a coded carrier**: `infinitaryEquivAt κ M N ↔ potentialIsomorphic M N`
whenever `N` is coded into `κ`. -/
theorem karpTheorem_infinitaryEquivAt_iff_backForth {κ : Type uκ} (cN : TauCeti.IndexCoding N κ) :
    infinitaryEquivAt (L := L) κ M N ↔ potentialIsomorphic (L := L) M N :=
  (FirstOrder.Language.potentialIso_iff_infEquivAt (L := L) (M := M) (N := N) cN).symm

/-- **Countable Karp Theorem**: countable structures satisfy the same `L_{ω₁ω}` sentences iff
they are `L`-isomorphic. -/
theorem countable_infinitaryEquivAt_nat_iff_iso [Countable M] [Countable N] :
    infinitaryEquivAt (L := L) ℕ M N ↔ Nonempty (M ≃[L] N) :=
  FirstOrder.Language.countable_infEquivAt_nat_iff_nonempty_equiv

/-- Over any language, potential isomorphism with a finite structure is isomorphism. -/
theorem finite_potentialIsomorphic_iff_iso [Finite M] :
    potentialIsomorphic (L := L) M N ↔ Nonempty (M ≃[L] N) :=
  FirstOrder.Language.finite_potentialIso_iff_nonempty_equiv

end GeneralKarp

end KarpAndBackForth

/-! ### 2. Tuple Orbit Ranks, Stabilization, and Scott Ranks -/

section ScottRankAndComplexity

variable {L : Language.{u, v}}

/-- Lévy $\Pi_\beta^{\mathrm{inf}}$ predicate on `L.Sentenceω` (for `β : Ordinal.{0}`). -/
def isLevyPiSentence (β : Ordinal.{0}) (σ : L.Sentenceω) : Prop := σ.IsLevyPi β

/-- Lévy $\Sigma_\beta^{\mathrm{inf}}$ predicate on `L.Sentenceω` (for `β : Ordinal.{0}`). -/
def isLevySigmaSentence (β : Ordinal.{0}) (σ : L.Sentenceω) : Prop := σ.IsLevySigma β

/-- Characterization of `isLevyPiSentence`. -/
@[simp, grind =] theorem isLevyPiSentence_iff (β : Ordinal.{0}) (σ : L.Sentenceω) :
    isLevyPiSentence β σ ↔ σ.IsLevyPi β := Iff.rfl

/-- Characterization of `isLevySigmaSentence`. -/
@[simp, grind =] theorem isLevySigmaSentence_iff (β : Ordinal.{0}) (σ : L.Sentenceω) :
    isLevySigmaSentence β σ ↔ σ.IsLevySigma β := Iff.rfl

/-- Every Lévy $\Pi_\beta^{\mathrm{inf}}$ sentence has `1 ≤ β`. -/
theorem isLevyPiSentence_one_le {β : Ordinal.{0}} {σ : L.Sentenceω} (h : isLevyPiSentence β σ) :
    1 ≤ β := BoundedFormulaInf.IsLevyPi.one_le h

/-- Every Lévy $\Sigma_\beta^{\mathrm{inf}}$ sentence has `1 ≤ β`. -/
theorem isLevySigmaSentence_one_le {β : Ordinal.{0}} {σ : L.Sentenceω}
    (h : isLevySigmaSentence β σ) : 1 ≤ β := BoundedFormulaInf.IsLevySigma.one_le h

/-- Monotonicity of `isLevyPiSentence` along `γ ≤ β`. -/
theorem isLevyPiSentence_mono {γ β : Ordinal.{0}} {σ : L.Sentenceω} (h : isLevyPiSentence γ σ)
    (hγβ : γ ≤ β) : isLevyPiSentence β σ := BoundedFormulaInf.IsLevyPi.mono hγβ h

/-- Monotonicity of `isLevySigmaSentence` along `γ ≤ β`. -/
theorem isLevySigmaSentence_mono {γ β : Ordinal.{0}} {σ : L.Sentenceω}
    (h : isLevySigmaSentence γ σ) (hγβ : γ ≤ β) : isLevySigmaSentence β σ :=
  BoundedFormulaInf.IsLevySigma.mono hγβ h

/-- Cross-polarity promotion from `isLevyPiSentence` to `isLevySigmaSentence`. -/
theorem isLevySigmaSentence_of_isLevyPi_lt {γ β : Ordinal.{0}} {σ : L.Sentenceω}
    (h : isLevyPiSentence γ σ) (hγβ : γ < β) : isLevySigmaSentence β σ :=
  BoundedFormulaInf.IsLevySigma.of_isLevyPi_lt h.one_le hγβ h

/-- Cross-polarity promotion from `isLevySigmaSentence` to `isLevyPiSentence`. -/
theorem isLevyPiSentence_of_isLevySigma_lt {γ β : Ordinal.{0}} {σ : L.Sentenceω}
    (h : isLevySigmaSentence γ σ) (hγβ : γ < β) : isLevyPiSentence β σ :=
  BoundedFormulaInf.IsLevyPi.of_isLevySigma_lt h.one_le hγβ h

/-- Positive $\Sigma_\beta$ predicate on `L.Sentenceω` (for `β : Ordinal.{0}`). -/
def isPositiveSigmaSentence (β : Ordinal.{0}) (σ : L.Sentenceω) : Prop := σ.IsSigma β

/-- Positive $\Pi_\beta$ predicate on `L.Sentenceω` (for `β : Ordinal.{0}`). -/
def isPositivePiSentence (β : Ordinal.{0}) (σ : L.Sentenceω) : Prop := σ.IsPi β

/-- Characterization of `isPositiveSigmaSentence`. -/
@[simp, grind =] theorem isPositiveSigmaSentence_iff (β : Ordinal.{0}) (σ : L.Sentenceω) :
    isPositiveSigmaSentence β σ ↔ σ.IsSigma β := Iff.rfl

/-- Characterization of `isPositivePiSentence`. -/
@[simp, grind =] theorem isPositivePiSentence_iff (β : Ordinal.{0}) (σ : L.Sentenceω) :
    isPositivePiSentence β σ ↔ σ.IsPi β := Iff.rfl

/-- Every positive $\Sigma_\beta$ sentence has `1 ≤ β`. -/
theorem isPositiveSigmaSentence_one_le {β : Ordinal.{0}} {σ : L.Sentenceω}
    (h : isPositiveSigmaSentence β σ) : 1 ≤ β := h.one_le

/-- Every positive $\Pi_\beta$ sentence has `1 ≤ β`. -/
theorem isPositivePiSentence_one_le {β : Ordinal.{0}} {σ : L.Sentenceω}
    (h : isPositivePiSentence β σ) : 1 ≤ β := h.one_le

/-- Monotonicity of `isPositiveSigmaSentence` along `γ ≤ β`. -/
theorem isPositiveSigmaSentence_mono {γ β : Ordinal.{0}} {σ : L.Sentenceω}
    (h : isPositiveSigmaSentence γ σ) (hγβ : γ ≤ β) : isPositiveSigmaSentence β σ :=
  h.mono hγβ

/-- Monotonicity of `isPositivePiSentence` along `γ ≤ β`. -/
theorem isPositivePiSentence_mono {γ β : Ordinal.{0}} {σ : L.Sentenceω}
    (h : isPositivePiSentence γ σ) (hγβ : γ ≤ β) : isPositivePiSentence β σ :=
  h.mono hγβ

/-- Every positive $\Sigma_\beta$ sentence belongs to the Lévy class
$\Sigma_\beta^{\mathrm{inf}}$. -/
theorem isPositiveSigmaSentence_isLevySigma {β : Ordinal.{0}} {σ : L.Sentenceω}
    (h : isPositiveSigmaSentence β σ) : isLevySigmaSentence β σ := h.isLevySigma

/-- Every positive $\Pi_\beta$ sentence belongs to the Lévy class $\Pi_\beta^{\mathrm{inf}}$. -/
theorem isPositivePiSentence_isLevyPi {β : Ordinal.{0}} {σ : L.Sentenceω}
    (h : isPositivePiSentence β σ) : isLevyPiSentence β σ := h.isLevyPi

/-- `M` admits a Lévy $\Pi_\beta^{\mathrm{inf}}$ Scott sentence
(`FirstOrder.Language.IsScottSentence`). -/
def admitsPiScottSentence (M : Type w) [L.Structure M] (β : Ordinal.{0}) : Prop :=
  ∃ σ : L.Sentenceω, FirstOrder.Language.IsScottSentence.{u, v, w, 0} M σ ∧
    isLevyPiSentence β σ

/-- `M` admits a Lévy $\Sigma_\beta^{\mathrm{inf}}$ Scott sentence
(`FirstOrder.Language.IsScottSentence`). -/
def admitsSigmaScottSentence (M : Type w) [L.Structure M] (β : Ordinal.{0}) : Prop :=
  ∃ σ : L.Sentenceω, FirstOrder.Language.IsScottSentence.{u, v, w, 0} M σ ∧
    isLevySigmaSentence β σ

/-- Characterization of `admitsPiScottSentence`. -/
@[simp, grind =] theorem admitsPiScottSentence_iff (M : Type w) [L.Structure M] (β : Ordinal.{0}) :
    admitsPiScottSentence (L := L) M β ↔
      ∃ σ : L.Sentenceω, FirstOrder.Language.IsScottSentence.{u, v, w, 0} M σ ∧
        isLevyPiSentence β σ := Iff.rfl

/-- Characterization of `admitsSigmaScottSentence`. -/
@[simp, grind =] theorem admitsSigmaScottSentence_iff (M : Type w) [L.Structure M]
    (β : Ordinal.{0}) : admitsSigmaScottSentence (L := L) M β ↔
      ∃ σ : L.Sentenceω, FirstOrder.Language.IsScottSentence.{u, v, w, 0} M σ ∧
        isLevySigmaSentence β σ :=
  Iff.rfl

/-- Any Scott sentence characterizing `M` over countable structures in `Type` characterizes `M`
over countable structures in an arbitrary universe `w'`. -/
theorem isScottSentence_uzero_realize_iff {M : Type w} [L.Structure M] {σ : L.Sentenceω}
    (hσ : FirstOrder.Language.IsScottSentence.{u, v, w, 0} M σ)
    {N : Type w'} [L.Structure N] [Countable N] :
    SentenceInf.Realize σ N ↔ Nonempty (M ≃[L] N) := by
  let e : N ≃ Shrink.{0} N := equivShrink.{0} N
  let _ : L.Structure (Shrink.{0} N) := e.inducedStructure
  have : Countable (Shrink.{0} N) := Countable.of_equiv N e
  let f : N ≃[L] Shrink.{0} N := e.inducedStructureEquiv
  rw [StrongHomClass.realize_sentenceInf f σ, (hσ.2 (Shrink.{0} N))]
  exact ⟨fun ⟨g⟩ ↦ ⟨f.symm.comp g⟩, fun ⟨g⟩ ↦ ⟨f.comp g⟩⟩

/-- Parameterless Lévy $\Pi$-Scott rank of `M`. -/
noncomputable def piScottRank (M : Type w) [L.Structure M] : Ordinal.{0} :=
  sInf {β : Ordinal.{0} | admitsPiScottSentence (L := L) M β}

/-- Parameterless Lévy $\Sigma$-Scott rank of `M`. -/
noncomputable def sigmaScottRank (M : Type w) [L.Structure M] : Ordinal.{0} :=
  sInf {β : Ordinal.{0} | admitsSigmaScottSentence (L := L) M β}

/-- Unfolding identity for `piScottRank`. -/
theorem piScottRank_def (M : Type w) [L.Structure M] :
    piScottRank (L := L) M = sInf {β : Ordinal.{0} | admitsPiScottSentence (L := L) M β} := by rfl

/-- Unfolding identity for `sigmaScottRank`. -/
theorem sigmaScottRank_def (M : Type w) [L.Structure M] :
    sigmaScottRank (L := L) M =
      sInf {β : Ordinal.{0} | admitsSigmaScottSentence (L := L) M β} := by rfl

/-- Monotonicity of `admitsPiScottSentence` along `γ ≤ β`. -/
theorem admitsPiScottSentence_mono {M : Type w} [L.Structure M] {γ β : Ordinal.{0}}
    (h : admitsPiScottSentence (L := L) M γ) (hγβ : γ ≤ β) : admitsPiScottSentence (L := L) M β :=
  let ⟨σ, hσ, hpi⟩ := h; ⟨σ, hσ, isLevyPiSentence_mono hpi hγβ⟩

/-- Monotonicity of `admitsSigmaScottSentence` along `γ ≤ β`. -/
theorem admitsSigmaScottSentence_mono {M : Type w} [L.Structure M] {γ β : Ordinal.{0}}
    (h : admitsSigmaScottSentence (L := L) M γ) (hγβ : γ ≤ β) :
    admitsSigmaScottSentence (L := L) M β :=
  let ⟨σ, hσ, hsig⟩ := h; ⟨σ, hσ, isLevySigmaSentence_mono hsig hγβ⟩

/-- Cross-polarity promotion from `admitsPiScottSentence` to `admitsSigmaScottSentence`. -/
theorem admitsPiScottSentence_to_sigma_of_lt {M : Type w} [L.Structure M] {γ β : Ordinal.{0}}
    (h : admitsPiScottSentence (L := L) M γ) (hγβ : γ < β) :
    admitsSigmaScottSentence (L := L) M β :=
  let ⟨σ, hσ, hpi⟩ := h; ⟨σ, hσ, isLevySigmaSentence_of_isLevyPi_lt hpi hγβ⟩

/-- Cross-polarity promotion from `admitsSigmaScottSentence` to `admitsPiScottSentence`. -/
theorem admitsSigmaScottSentence_to_pi_of_lt {M : Type w} [L.Structure M] {γ β : Ordinal.{0}}
    (h : admitsSigmaScottSentence (L := L) M γ) (hγβ : γ < β) :
    admitsPiScottSentence (L := L) M β :=
  let ⟨σ, hσ, hsig⟩ := h; ⟨σ, hσ, isLevyPiSentence_of_isLevySigma_lt hsig hγβ⟩

/-- Any ordinal admitting a $\Pi_\beta$-Scott sentence bounds `piScottRank M`. -/
theorem piScottRank_le {M : Type w} [L.Structure M] {β : Ordinal.{0}}
    (h : admitsPiScottSentence (L := L) M β) : piScottRank (L := L) M ≤ β := csInf_le' h

/-- Any ordinal admitting a $\Sigma_\beta$-Scott sentence bounds `sigmaScottRank M`. -/
theorem sigmaScottRank_le {M : Type w} [L.Structure M] {β : Ordinal.{0}}
    (h : admitsSigmaScottSentence (L := L) M β) : sigmaScottRank (L := L) M ≤ β := csInf_le' h

section RelationalScott

variable [L.IsRelational]

/-- Least simultaneous internal stabilization ordinal of `M`. -/
noncomputable def scottStabilizationOrdinal (M : Type w) [L.Structure M] : Ordinal.{w} :=
  TauCeti.selfStabilizationOrdinal (L := L) M

/-- Simplification equation for `scottStabilizationOrdinal`. -/
@[simp, grind =] theorem scottStabilizationOrdinal_eq (M : Type w) [L.Structure M] :
    scottStabilizationOrdinal (L := L) M = TauCeti.selfStabilizationOrdinal (L := L) M := by rfl

/-- Internal Scott rank `sr(M) = ⨆_{n, a} (orbitRank a + 1)` of `M`. -/
noncomputable def scottRank (M : Type w) [L.Structure M] : Ordinal.{w} :=
  TauCeti.internalScottRank (L := L) M

/-- Simplification equation for `scottRank`. -/
@[simp, grind =] theorem scottRank_eq (M : Type w) [L.Structure M] :
    scottRank (L := L) M = TauCeti.internalScottRank (L := L) M := by rfl

/-- External Scott height of `M`: least external stabilization ordinal against countable models. -/
noncomputable def scottHeight (M : Type w) [L.Structure M] : Ordinal.{w} :=
  TauCeti.scottHeight (L := L) M

/-- Simplification equation for `scottHeight`. -/
@[simp, grind =] theorem scottHeight_eq (M : Type w) [L.Structure M] :
    scottHeight (L := L) M = TauCeti.scottHeight (L := L) M := by rfl

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Tuple orbit rank `tupleOrbitRank a`: least stabilization ordinal of `a`'s internal class. -/
noncomputable def tupleOrbitRank {n : ℕ} (a : Fin n → M) : Ordinal.{w} :=
  TauCeti.orbitRank (L := L) a

/-- Simplification equation for `tupleOrbitRank`. -/
@[simp, grind =] theorem tupleOrbitRank_eq {n : ℕ} (a : Fin n → M) :
    tupleOrbitRank (L := L) a = TauCeti.orbitRank (L := L) a := by rfl

/-- A level `α` bounds `tupleOrbitRank a` iff `α` is orbit-stable for `a`. -/
theorem tupleOrbitRank_le_iff {n : ℕ} (a : Fin n → M) (α : Ordinal.{w}) :
    tupleOrbitRank (L := L) a ≤ α ↔ α ∈ TauCeti.orbitStable (L := L) a :=
  TauCeti.orbitRank_le_iff a α

/-- Equivalence at `tupleOrbitRank a` in a countable relational structure is automorphism-orbit
equivalence. -/
theorem tupleBFEquiv_tupleOrbitRank_iff_exists_aut [Countable M] {n : ℕ} (a b : Fin n → M) :
    tupleBFEquiv (L := L) (tupleOrbitRank (L := L) a) a b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b :=
  TauCeti.bfEquiv_orbitRank_iff_exists_equiv_comp_eq a b

/-- `scottStabilizationOrdinal M ≤ α` iff `M` internally stabilizes completely at `α`. -/
theorem scottStabilizationOrdinal_le_iff (α : Ordinal.{w}) :
    scottStabilizationOrdinal (L := L) M ≤ α ↔ TauCeti.SelfStabilizesCompletely (L := L) M α :=
  TauCeti.selfStabilizationOrdinal_le_iff M

/-- `scottRank M ≤ α` iff every finite tuple in `M` has orbit rank strictly below `α`. -/
theorem scottRank_le_iff (α : Ordinal.{w}) :
    scottRank (L := L) M ≤ α ↔ ∀ (n : ℕ) (a : Fin n → M), tupleOrbitRank (L := L) a < α :=
  TauCeti.internalScottRank_le_iff M α

/-- `scottHeight M ≤ α` iff `M` stabilizes completely externally at `α`. -/
theorem scottHeight_le_iff (α : Ordinal.{w}) :
    scottHeight (L := L) M ≤ α ↔ TauCeti.StabilizesCompletely (L := L) M α :=
  TauCeti.scottHeight_le_iff M

/-- Every relational structure (even empty) has Scott rank at least `1`. -/
theorem one_le_scottRank : 1 ≤ scottRank (L := L) M := TauCeti.one_le_internalScottRank

/-- `scottStabilizationOrdinal M ≤ scottRank M`. -/
theorem scottStabilizationOrdinal_le_scottRank :
    scottStabilizationOrdinal (L := L) M ≤ scottRank (L := L) M :=
  TauCeti.selfStabilizationOrdinal_le_internalScottRank

/-- `scottRank M ≤ scottStabilizationOrdinal M + 1`. -/
theorem scottRank_le_succ_scottStabilizationOrdinal :
    scottRank (L := L) M ≤ scottStabilizationOrdinal (L := L) M + 1 :=
  TauCeti.internalScottRank_le_succ_selfStabilizationOrdinal

/-- Universe-polymorphic isomorphism invariance of `tupleOrbitRank`. -/
theorem lift_tupleOrbitRank_comp (e : M ≃[L] N) {n : ℕ} (a : Fin n → M) :
    Ordinal.lift.{w'} (tupleOrbitRank (L := L) a) =
      Ordinal.lift.{w} (tupleOrbitRank (L := L) (e ∘ a)) :=
  e.lift_orbitRank_comp a

/-- Universe-polymorphic isomorphism invariance of `scottStabilizationOrdinal`. -/
theorem lift_scottStabilizationOrdinal_eq (e : M ≃[L] N) :
    Ordinal.lift.{w'} (scottStabilizationOrdinal (L := L) M) =
      Ordinal.lift.{w} (scottStabilizationOrdinal (L := L) N) :=
  e.lift_selfStabilizationOrdinal_eq

/-- Universe-polymorphic isomorphism invariance of `scottRank`. -/
theorem lift_scottRank_eq (e : M ≃[L] N) :
    Ordinal.lift.{w'} (scottRank (L := L) M) = Ordinal.lift.{w} (scottRank (L := L) N) :=
  e.lift_internalScottRank_eq

/-- Universe-polymorphic isomorphism invariance of `scottHeight`. -/
theorem lift_scottHeight_eq (e : M ≃[L] N) :
    Ordinal.lift.{w'} (scottHeight (L := L) M) = Ordinal.lift.{w} (scottHeight (L := L) N) :=
  e.lift_scottHeight_eq

/-- Same-universe isomorphism invariance of `scottRank`. -/
theorem scottRank_eq_of_equiv {N' : Type w} [L.Structure N'] (e : M ≃[L] N') :
    scottRank (L := L) M = scottRank (L := L) N' := e.internalScottRank_eq

/-- Same-universe isomorphism invariance of `scottHeight`. -/
theorem scottHeight_eq_of_equiv {N' : Type w} [L.Structure N'] (e : M ≃[L] N') :
    scottHeight (L := L) M = scottHeight (L := L) N' := e.scottHeight_eq

/-- Successor–limit dichotomy: `scottRank M` equals either `scottStabilizationOrdinal M` or its
successor. -/
theorem scottRank_eq_stabilization_or_add_one :
    scottRank (L := L) M = scottStabilizationOrdinal (L := L) M ∨
      scottRank (L := L) M = scottStabilizationOrdinal (L := L) M + 1 :=
  internalScottRank_eq_selfStabilizationOrdinal_or_add_one

/-- When `scottRank M = scottStabilizationOrdinal M`, the Scott rank is a limit ordinal. -/
theorem isSuccLimit_of_scottRank_eq_stabilization
    (h : scottRank (L := L) M = scottStabilizationOrdinal (L := L) M) :
    Order.IsSuccLimit (scottRank (L := L) M) :=
  isSuccLimit_of_internalScottRank_eq_selfStabilizationOrdinal h

/-- Every finite relational structure has finite Scott rank `< ω` and `≤ Nat.card M + 1`. -/
theorem scottRank_lt_omega0_of_finite [Finite M] :
    scottRank (L := L) M < ω ∧ scottRank (L := L) M ≤ Nat.card M + 1 :=
  ⟨TauCeti.internalScottRank_lt_omega0 M, TauCeti.internalScottRank_le_natCard_add_one M⟩

/-- Every finite relational structure satisfies `scottRank M = scottStabilizationOrdinal M + 1`. -/
theorem scottRank_eq_stabilization_add_one_of_finite [Finite M] :
    scottRank (L := L) M = scottStabilizationOrdinal (L := L) M + 1 :=
  internalScottRank_eq_selfStabilizationOrdinal_add_one_of_finite

/-- A relational structure has Scott rank `1` if and only if `(M, M)` is an extension pair. -/
theorem scottRank_eq_one_iff_isExtensionPair : scottRank (L :=
    L) M = 1 ↔ L.IsExtensionPair M M :=
  internalScottRank_eq_one_iff_isExtensionPair

/-- Six-way `List.TFAE` characterization of Scott rank `1`. -/
theorem scottRank_eq_one_tfae :
    List.TFAE
      [scottRank (L := L) M = 1, scottRank (L := L) M ≤ 1, scottStabilizationOrdinal (L := L) M = 0,
        TauCeti.SelfStabilizesCompletely (L := L) M (0 : Ordinal.{w}),
        ∀ (n : ℕ) (a : Fin n → M), tupleOrbitRank (L := L) a = 0, L.IsExtensionPair M M] :=
  internalScottRank_eq_one_tfae

/-- Every countable relational structure has `scottRank M < ω₁`. -/
theorem scottRank_lt_omega_one_of_countable [Countable M] : scottRank (L := L) M < ω₁ :=
  TauCeti.internalScottRank_lt_omega_one

end RelationalScott

end ScottRankAndComplexity

/-! ### 3. Dana Scott's Canonical `L_{ω₁,ω}` Sentence and Isomorphism Theorem -/

section ScottIsomorphism

variable {L : Language.{u, v}}

/-- **Canonical Scott Sentence** of a countable structure `M` in an arbitrary countable language
`L` (allowing function and constant symbols): the back-translation of the relational Scott sentence
of the graph expansion of `M`. -/
noncomputable def canonicalScottSentence [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] : L.Sentenceω :=
  let _ := graphExpansion L M
  (TauCeti.scottSentence (L := L.graphLanguage) M).backTranslate

private def graphExpandedEquiv (M : Type w) [L.Structure M] :
    @Language.Equiv L.graphLanguage (L.GraphExpanded M) M _ (L.graphExpansion M) :=
  let _ := graphExpansion L M
  { toEquiv := L.ofGraphExpanded
    map_fun' := fun {_} f _ ↦ isEmptyElim f
    map_rel' := by
      intro n R xs
      cases R with
      | base r => exact (graphExpansion_relMap_base r _).trans (relMap_graphExpanded_base r xs).symm
      | graph f =>
          exact (graphExpansion_relMap_graph f _).trans (relMap_graphExpanded_graph f xs).symm }

/-- `canonicalScottSentence M` holds in `N` (of any cardinality) if and only if `M` and `N` are
potentially isomorphic. -/
theorem canonicalScottSentence_realize_iff_potentialIso [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M]
    (N : Type w') [L.Structure N] :
    SentenceInf.Realize (canonicalScottSentence (L := L) M) N ↔
      potentialIsomorphic (L := L) M N := by
  let _ := graphExpansion L M
  let _ := graphExpansion L N
  have hreal : SentenceInf.Realize (canonicalScottSentence (L := L) M) N ↔
      SentenceInf.Realize (TauCeti.scottSentence (L := L.graphLanguage) M) N := by
    rw [canonicalScottSentence, SentenceInf.realize_def, FormulaInf.realize_def,
      SentenceInf.realize_def, FormulaInf.realize_def]
    exact BoundedFormulaInf.realize_backTranslate
      (TauCeti.scottSentence (L := L.graphLanguage) M) Empty.elim Fin.elim0
  rw [hreal, potentialIsomorphic_iff]
  constructor
  · intro h
    have hpotGr : TauCeti.PotentialIso (L := L.graphLanguage) M N :=
      TauCeti.potentialIso_of_realize_scottSentence M h
    exact potentialIso_iff_graphExpanded.mpr
      ((graphExpandedEquiv M).potentialIso.trans
        (hpotGr.trans (graphExpandedEquiv N).symm.potentialIso))
  · intro hpot
    have hpotGr : TauCeti.PotentialIso (L := L.graphLanguage) (L.GraphExpanded M)
        (L.GraphExpanded N) := potentialIso_iff_graphExpanded.mp hpot
    have hpotMN : TauCeti.PotentialIso (L := L.graphLanguage) M N :=
      (graphExpandedEquiv M).symm.potentialIso.trans
        (hpotGr.trans (graphExpandedEquiv N).potentialIso)
    exact (TauCeti.infEquivAt_iff.mp (hpotMN.infEquivAt ℕ) _).mp
      (TauCeti.realize_scottSentence_self M)

/-- Every countable structure satisfies its `canonicalScottSentence`. -/
@[simp]
theorem canonicalScottSentence_realize_self [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] :
    SentenceInf.Realize (canonicalScottSentence (L := L) M) M :=
  (canonicalScottSentence_realize_iff_potentialIso M M).mpr (potentialIsomorphic_refl M)

/-- **Scott's Isomorphism Theorem**: in any countable first-order language `L`, every countable
structure `M` satisfies `canonicalScottSentence M`, and a countable structure `N` in any universe
satisfies `canonicalScottSentence M` if and only if `M` and `N` are `L`-isomorphic. -/
theorem scottIsomorphismTheorem_canonicalSentence_char [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] :
    SentenceInf.Realize (canonicalScottSentence (L := L) M) M ∧
      ∀ (N : Type w') [L.Structure N] [Countable N],
        (SentenceInf.Realize (canonicalScottSentence (L := L) M) N ↔ Nonempty (M ≃[L] N)) := by
  refine ⟨canonicalScottSentence_realize_self M, fun N _ _ ↦ ?_⟩
  rw [canonicalScottSentence_realize_iff_potentialIso, potentialIsomorphic_iff,
    TauCeti.countable_potentialIso_iff_iso]

/-- `canonicalScottSentence M` is a Scott sentence of `M`. -/
theorem isScottSentence_canonicalScottSentence [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] :
    FirstOrder.Language.IsScottSentence.{u, v, w, w'} (L := L) M
      (canonicalScottSentence (L := L) M) :=
  ⟨canonicalScottSentence_realize_self M,
    fun N _ _ ↦ (scottIsomorphismTheorem_canonicalSentence_char.{u, v, w, w'} M).2 N⟩

private theorem qrank_backTranslate {ι : Type uι} {α : Type uκ} :
    ∀ {n : ℕ} (φ : L.graphLanguage.BoundedFormulaInf ι α n), φ.backTranslate.qrank = φ.qrank
  | _, .falsum => by simp
  | _, .equal _ _ => by simp
  | _, .rel (.base _) _ => by simp
  | _, .rel (.graph _) _ => by simp
  | _, .imp φ ψ => by simp [qrank_backTranslate φ, qrank_backTranslate ψ]
  | _, .all φ => by simp [qrank_backTranslate φ]
  | _, .iSup φs => by simp [qrank_backTranslate]
  | _, .iInf φs => by simp [qrank_backTranslate]

/-- The quantifier rank of `canonicalScottSentence M` is strictly below `ω₁`. -/
theorem canonicalScottSentence_qrank_lt_omega_one [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] :
    (canonicalScottSentence (L := L) M).qrank < ω₁ := by
  let _ := graphExpansion L M; rw [canonicalScottSentence, qrank_backTranslate]
  exact TauCeti.qrank_scottSentence_lt_omega_one M

/-- Every countable structure in a countable language admits a Lévy $\Sigma_\beta^{\mathrm{inf}}$
Scott sentence and a Lévy $\Pi_{\beta+1}^{\mathrm{inf}}$ Scott sentence for some `β < ω₁`. -/
theorem admitsSigmaAndPiScottSentence_lt_omega_one [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] :
    ∃ β : Ordinal.{0}, 1 ≤ β ∧ β < ω₁ ∧
      admitsSigmaScottSentence (L := L) M β ∧ admitsPiScottSentence (L := L) M (β + 1) := by
  obtain ⟨β, ψ, h1β, hβω, hsig, hiff⟩ :=
    BoundedFormulaInf.exists_lt_omega_one_isSigma_realize_iff.{u, v, 0, 0}
      (canonicalScottSentence (L := L) M)
  have hsc : FirstOrder.Language.IsScottSentence.{u, v, w, 0} (L := L) M ψ := by
    refine ⟨?_, fun N _ _ ↦ ?_⟩
    · let e : M ≃ Shrink.{0} M := equivShrink.{0} M
      let _ : L.Structure (Shrink.{0} M) := e.inducedStructure
      let f : M ≃[L] Shrink.{0} M := e.inducedStructureEquiv
      have heq : SentenceInf.Realize ψ (Shrink.{0} M) ↔
          SentenceInf.Realize (canonicalScottSentence (L := L) M) (Shrink.{0} M) := by
        simpa only [SentenceInf.realize_def, FormulaInf.realize_def,
          Subsingleton.elim (default : Fin 0 → Shrink.{0} M) Fin.elim0] using
          hiff (Shrink.{0} M) Empty.elim Fin.elim0
      rw [StrongHomClass.realize_sentenceInf f ψ, heq,
        ← StrongHomClass.realize_sentenceInf f (canonicalScottSentence (L := L) M)]
      exact canonicalScottSentence_realize_self M
    · have heq : SentenceInf.Realize ψ N ↔
          SentenceInf.Realize (canonicalScottSentence (L := L) M) N := by
        simpa only [SentenceInf.realize_def, FormulaInf.realize_def,
          Subsingleton.elim (default : Fin 0 → N) Fin.elim0] using hiff N Empty.elim Fin.elim0
      exact heq.trans ((scottIsomorphismTheorem_canonicalSentence_char M).2 N)
  exact ⟨β, h1β, hβω, ⟨ψ, hsc, hsig.isLevySigma⟩,
    ⟨ψ, hsc, isLevyPiSentence_of_isLevySigma_lt hsig.isLevySigma (lt_add_one β)⟩⟩

/-- Every countable structure in an arbitrary countable language has both `piScottRank M < ω₁` and
`sigmaScottRank M < ω₁`. -/
theorem pi_sigma_scottRank_lt_omega_one [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] :
    piScottRank (L := L) M < ω₁ ∧ sigmaScottRank (L := L) M < ω₁ := by
  obtain ⟨β, -, hβ, hsig, hpi⟩ := admitsSigmaAndPiScottSentence_lt_omega_one (L := L) M
  exact ⟨(piScottRank_le hpi).trans_lt ((Cardinal.isSuccLimit_omega 1).add_one_lt hβ),
    (sigmaScottRank_le hsig).trans_lt hβ⟩

/-- Attainment and adjacent-level bounds for `piScottRank` and `sigmaScottRank`. -/
theorem pi_sigma_scottRank_attainment_and_bounds [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] :
    admitsPiScottSentence (L := L) M (piScottRank (L := L) M) ∧
      admitsSigmaScottSentence (L := L) M (sigmaScottRank (L := L) M) ∧
      sigmaScottRank (L := L) M ≤ piScottRank (L := L) M + 1 ∧
      piScottRank (L := L) M ≤ sigmaScottRank (L := L) M + 1 := by
  obtain ⟨β, -, -, hsig, hpi⟩ := admitsSigmaAndPiScottSentence_lt_omega_one (L := L) M
  have hP := csInf_mem (s := {γ : Ordinal.{0} | admitsPiScottSentence (L := L) M γ}) ⟨β + 1, hpi⟩
  have hS := csInf_mem (s := {γ : Ordinal.{0} | admitsSigmaScottSentence (L := L) M γ}) ⟨β, hsig⟩
  exact ⟨hP, hS, sigmaScottRank_le (admitsPiScottSentence_to_sigma_of_lt hP (lt_add_one _)),
    piScottRank_le (admitsSigmaScottSentence_to_pi_of_lt hS (lt_add_one _))⟩

/-- `piScottRank M ≤ β` if and only if `M` admits a Lévy $\Pi_\beta^{\mathrm{inf}}$ Scott
sentence. -/
theorem piScottRank_le_iff [Countable (Σ k, L.Functions k)] [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] {β : Ordinal.{0}} :
    piScottRank (L := L) M ≤ β ↔ admitsPiScottSentence (L := L) M β :=
  ⟨fun h ↦ admitsPiScottSentence_mono (pi_sigma_scottRank_attainment_and_bounds M).1 h,
    piScottRank_le⟩

/-- `sigmaScottRank M ≤ β` if and only if `M` admits a Lévy $\Sigma_\beta^{\mathrm{inf}}$ Scott
sentence. -/
theorem sigmaScottRank_le_iff [Countable (Σ k, L.Functions k)] [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] {β : Ordinal.{0}} :
    sigmaScottRank (L := L) M ≤ β ↔ admitsSigmaScottSentence (L := L) M β :=
  ⟨fun h ↦ admitsSigmaScottSentence_mono (pi_sigma_scottRank_attainment_and_bounds M).2.1 h,
    sigmaScottRank_le⟩

/-- Every countable structure has `1 ≤ piScottRank M` and `1 ≤ sigmaScottRank M`. -/
theorem one_le_pi_sigma_scottRank [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] :
    1 ≤ piScottRank (L := L) M ∧ 1 ≤ sigmaScottRank (L := L) M := by
  obtain ⟨⟨_, -, hpi⟩, ⟨_, -, hsig⟩, -, -⟩ := pi_sigma_scottRank_attainment_and_bounds (L := L) M
  exact ⟨isLevyPiSentence_one_le hpi, isLevySigmaSentence_one_le hsig⟩

/-- Concrete positive and negative witnesses for the positive/Lévy hierarchies and Scott ranks on
`Bool` over `Language.empty`. -/
theorem levyScottRank_positive_and_negative_witness :
    let _ : Language.empty.Structure Bool := Language.emptyStructure
    isPositiveSigmaSentence (L := Language.empty) 1 ⊤ ∧
      isPositivePiSentence (L := Language.empty) 1 ⊤ ∧
      ¬ isPositiveSigmaSentence (L := Language.empty) 0 ⊤ ∧
      ¬ isPositivePiSentence (L := Language.empty) 0 ⊤ ∧
      ¬ isLevySigmaSentence (L := Language.empty) 0 ⊤ ∧
      ¬ isLevyPiSentence (L := Language.empty) 0 ⊤ ∧
      admitsPiScottSentence (L := Language.empty) Bool (piScottRank (L := Language.empty) Bool) ∧
      admitsSigmaScottSentence (L := Language.empty) Bool
        (sigmaScottRank (L := Language.empty) Bool) ∧
      1 ≤ piScottRank (L := Language.empty) Bool ∧
      piScottRank (L := Language.empty) Bool < ω₁ ∧
      ¬ FirstOrder.Language.IsScottSentence.{0, 0, 0, 0} (L := Language.empty) Bool ⊤ := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  let _ : Language.empty.Structure Unit := Language.emptyStructure
  have hnot : ¬ FirstOrder.Language.IsScottSentence.{0, 0, 0, 0} (L := Language.empty) Bool ⊤ := by
    intro hsc
    obtain ⟨e⟩ := (hsc.2 Unit).mp (by simp [SentenceInf.realize_def, FormulaInf.realize_def])
    have : (false : Bool) = true :=
      e.injective (Subsingleton.elim (e false) (e true))
    exact Bool.false_ne_true this
  exact ⟨BoundedFormulaInf.IsSigma.top le_rfl, BoundedFormulaInf.IsPi.top le_rfl,
    BoundedFormulaInf.not_isSigma_zero, BoundedFormulaInf.not_isPi_zero,
    BoundedFormulaInf.not_isLevySigma_zero, BoundedFormulaInf.not_isLevyPi_zero,
    (pi_sigma_scottRank_attainment_and_bounds Bool).1,
    (pi_sigma_scottRank_attainment_and_bounds Bool).2.1,
    (one_le_pi_sigma_scottRank Bool).1, (pi_sigma_scottRank_lt_omega_one Bool).1, hnot⟩

/-- Every countable relational structure over a countable relational language has all five Scott
invariants strictly below `ω₁`: internal Scott rank, least stabilization ordinal, external Scott
height, parameterless `Π`-Scott rank, and parameterless `Σ`-Scott rank. -/
theorem scottRank_countableStructure_isCountableOrd [L.IsRelational]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] :
    scottRank (L := L) M < ω₁ ∧ scottStabilizationOrdinal (L := L) M < ω₁ ∧
      scottHeight (L := L) M < ω₁ ∧ piScottRank (L := L) M < ω₁ ∧
      sigmaScottRank (L := L) M < ω₁ :=
  ⟨TauCeti.internalScottRank_lt_omega_one, TauCeti.selfStabilizationOrdinal_lt_omega_one M,
    TauCeti.scottHeight_lt_omega_one M, (pi_sigma_scottRank_lt_omega_one (L := L) M).1,
    (pi_sigma_scottRank_lt_omega_one (L := L) M).2⟩

/-- Positive Scott-rank witness and uncountable separation witness via dense linear orders without
endpoints: over a countable relational language `L` and theory `T`, `(ℚ, ≤)` has `scottRank = 1`,
its canonical Scott sentence characterizes nonempty models of `T`, and in every universe `w` there
exist two models `M, N : Type w` of `T` of size `ℵ₁` that are potentially isomorphic and
`L_{∞ω}`-equivalent, yet non-isomorphic. -/
theorem dlo_scottRank_one_and_uncountable_separation_witness :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (_ : Countable (Σ n, L.Relations n))
      (T : L.Theory) (Sℚ : L.Structure ℚ) (M N : Type w)
      (_ : L.Structure M) (_ : L.Structure N),
      @Language.Theory.Model L ℚ Sℚ T ∧ M ⊨ T ∧ N ⊨ T ∧
        @scottRank L _ ℚ Sℚ = 1 ∧
        (∀ (P : Type w') [sP : L.Structure P],
          @SentenceInf.Realize L ℕ (@canonicalScottSentence L _ _ ℚ Sℚ _) P sP ↔
            Nonempty P ∧ @Language.Theory.Model L P sP T) ∧
        #M = ℵ₁ ∧ #N = ℵ₁ ∧
        potentialIsomorphic (L := L) M N ∧
        infinitaryEquiv (L := L) M N ∧
        IsEmpty (M ≃[L] N) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  obtain ⟨M, N, SM, SN, hM, hN, hcM, hcN, hpot, hinf, hiso⟩ :=
    TauCeti.exists_dlo_aleph_one_potentialIso_isEmpty_equiv.{w}
  refine ⟨Language.order, inferInstance, inferInstance, Language.order.dlo,
    Language.orderStructure ℚ, M, N, SM, SN, Language.model_dlo, hM, hN,
    TauCeti.internalScottRank_eq_one_of_dlo ℚ, fun P sP ↦ ?_,
    hcM, hcN, hpot, hinf, hiso⟩
  rw [canonicalScottSentence_realize_iff_potentialIso, potentialIsomorphic_iff]
  constructor
  · intro h
    have heq : ℚ ≅[Language.order] P := TauCeti.PotentialIso.elementarilyEquivalent h
    exact ⟨heq.nonempty, heq.theory_model⟩
  · rintro ⟨_, hdlo⟩
    exact TauCeti.potentialIso_of_dlo ℚ P

end ScottIsomorphism

/-! ### 4. Barwise Fragments, Model Existence, Compactness, and Infinitary Morley Bounds -/

section BarwiseAndCompactness

variable {L : Language.{u, v}}

/-- **Compactness for finitary theories inside `L_{ω₁ω}`**: if `T : L.Theoryω` consists entirely of
finitary sentences and every finite subset of `T` is satisfiable, then `T` is satisfiable. -/
theorem theoryω_isCompact_of_finitary {T : L.Theoryω}
    (hfin : ∀ φ ∈ T, ∃ ψ : L.Sentence, ψ.toOmega = φ)
    (hfsat : ∀ T₀ ⊆ T, T₀.Finite → T₀.IsSatisfiable) : T.IsSatisfiable := by
  let T₁ : L.Theory := {ψ : L.Sentence | ψ.toOmega ∈ T}
  have hTeq : BoundedFormula.toOmega '' T₁ = T := by
    ext φ; refine ⟨fun ⟨_, hψ, h⟩ ↦ h ▸ hψ, fun hφ ↦ ?_⟩
    obtain ⟨ψ, rfl⟩ := hfin φ hφ; exact ⟨ψ, hφ, rfl⟩
  rw [← hTeq, Theoryω.isSatisfiable_image_toOmega_iff,
    Language.Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro S₀ hS₀
  exact Theoryω.isSatisfiable_image_toOmega_iff.mp
    (hfsat (BoundedFormula.toOmega '' (S₀ : L.Theory))
      (fun _ ⟨_, hψ, h⟩ ↦ h ▸ hS₀ hψ) (S₀.finite_toSet.image _))

/-- Biconditional compactness characterization for finitary `L.Theoryω` theories. -/
theorem finitary_theoryω_isSatisfiable_iff_finitelySatisfiable {T : L.Theoryω}
    (hfin : ∀ φ ∈ T, ∃ ψ : L.Sentence, ψ.toOmega = φ) :
    T.IsSatisfiable ↔ ∀ T₀ ⊆ T, T₀.Finite → T₀.IsSatisfiable :=
  ⟨fun hsat _ hsub _ ↦ hsat.mono hsub, theoryω_isCompact_of_finitary hfin⟩

private theorem cardGe_toOmega_empty_injective :
    Function.Injective (fun n : ℕ ↦ (Language.Sentence.cardGe Language.empty n).toOmega) := by
  intro a b hab; by_contra hne
  have hlt : ∀ {m n : ℕ}, m < n →
      (Language.Sentence.cardGe Language.empty m).toOmega =
        (Language.Sentence.cardGe Language.empty n).toOmega → False := by
    intro m n hmn hsame
    let _ : Language.empty.Structure (Fin m) := Language.emptyStructure
    have hm : SentenceInf.Realize (Language.Sentence.cardGe Language.empty m).toOmega (Fin m) := by
      rw [Sentence.realize_toInf, Sentence.realize_cardGe]; simp
    have hn : SentenceInf.Realize (Language.Sentence.cardGe Language.empty n).toOmega (Fin m) :=
      hsame ▸ hm
    rw [Sentence.realize_toInf, Sentence.realize_cardGe] at hn
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at hn
    exact Nat.not_le_of_lt hmn hn
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ hlt h hab) (fun h ↦ hlt h hab.symm)

private theorem cardGe_fin_sup_isModel {T₀ : Language.empty.Theoryω}
    (hsub : ∀ φ ∈ T₀, φ ∈ Set.range fun n : ℕ ↦ (Language.Sentence.cardGe Language.empty n).toOmega)
    (hfin : T₀.Finite) :
    ∃ N : ℕ, ∃ (_ : Nonempty (Fin N)) (_ : Language.empty.Structure (Fin N)),
      T₀.Model (Fin N) := by
  let S : Set ℕ := {n : ℕ | (Language.Sentence.cardGe Language.empty n).toOmega ∈ T₀}
  have hSfin : S.Finite := hfin.preimage fun _ _ _ _ hab ↦ cardGe_toOmega_empty_injective hab
  let N : ℕ := hSfin.toFinset.sup id + 1
  let _ : Nonempty (Fin N) := ⟨⟨0, Nat.succ_pos _⟩⟩
  let _ : Language.empty.Structure (Fin N) := Language.emptyStructure
  refine ⟨N, inferInstance, inferInstance, ?_⟩
  rw [Theoryω.model_iff]; intro φ hφ; obtain ⟨n, rfl⟩ := hsub φ hφ
  have hle : n ≤ hSfin.toFinset.sup id := Finset.le_sup (f := id) (hSfin.mem_toFinset.mpr hφ)
  rw [Sentence.realize_toInf, Sentence.realize_cardGe]
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le]
  exact Nat.le_trans hle (Nat.le_succ _)

private theorem cardGe_insert_not_isSatisfiable {s : Language.empty.Sentenceω}
    (hs : ∀ (M : Type) [Language.empty.Structure M], SentenceInf.Realize s M → Finite M) :
    ¬ Theoryω.IsSatisfiable (insert s
        (Set.range fun n : ℕ ↦ (Language.Sentence.cardGe Language.empty n).toOmega)) := by
  rw [Theoryω.isSatisfiable_iff]; rintro ⟨M, _, _, hM⟩
  have hfin : Finite M := hs M (hM.realize_of_mem (Set.mem_insert _ _))
  let _ : Fintype M := Fintype.ofFinite M
  have hn := hM.realize_of_mem (Set.mem_insert_of_mem _ ⟨Fintype.card M + 1, rfl⟩)
  rw [Sentence.realize_toInf, Sentence.realize_cardGe, Cardinal.mk_fintype] at hn
  exact absurd (Nat.cast_le.mp hn) (Nat.not_succ_le_self _)

private theorem cardGe_insert_finitelySatisfiable {s : Language.empty.Sentenceω}
    (hs : ∀ N : ℕ, [Nonempty (Fin N)] → [Language.empty.Structure (Fin N)] →
      SentenceInf.Realize s (Fin N)) :
    ∀ T₀ : Language.empty.Theoryω,
      T₀ ⊆ insert s
        (Set.range fun n : ℕ ↦ (Language.Sentence.cardGe Language.empty n).toOmega) →
      T₀.Finite → T₀.IsSatisfiable := by
  intro T₀ hT₀ hfin
  let R : Language.empty.Theoryω :=
    Set.range fun n : ℕ ↦ (Language.Sentence.cardGe Language.empty n).toOmega
  obtain ⟨N, _, _, hN⟩ :=
    cardGe_fin_sup_isModel (T₀ := T₀ ∩ R) (fun _ h ↦ h.2) (hfin.subset Set.inter_subset_left)
  refine Theoryω.Model.isSatisfiable (T := T₀) (M := Fin N) ?_
  rw [Theoryω.model_iff]; intro φ hφ
  rcases hT₀ hφ with rfl | ⟨n, rfl⟩
  · exact hs N
  · exact (Theoryω.model_iff.mp hN) _ ⟨hφ, n, rfl⟩

/-- **Failure of countable compactness in countable fragments of `L_{ω₁ω}`**: over
`Language.empty`, the countable formation-closed fragment generated by `infiniteSentence`
contains a countable theory every finite subset of which is satisfiable, yet the whole theory is
unsatisfiable. -/
theorem countable_fragment_nonCompactness_witness :
    ∃ (A : Fragment Language.empty) (T : Language.empty.Theoryω),
      A.FormationClosed ∧ (A : Set (Σ n, Language.empty.BoundedFormulaω Empty n)).Countable ∧
        Fragment.ofSentence Language.empty.infiniteSentence ≤ A ∧
        (∀ φ ∈ T, (⟨0, φ⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈ A) ∧
        T.Countable ∧ (∀ T₀ ⊆ T, T₀.Finite → T₀.IsSatisfiable) ∧ ¬ T.IsSatisfiable := by
  let infS : Language.empty.Sentenceω := Language.empty.infiniteSentence
  let A : Fragment Language.empty := Fragment.formationClosure {⟨0, infS⟩}
  let T : Language.empty.Theoryω :=
    insert infS.not (Set.range fun n : ℕ ↦ (Language.Sentence.cardGe Language.empty n).toOmega)
  have hA : A.FormationClosed := Fragment.formationClosed_formationClosure _
  have hTmem : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈ A := by
    rintro φ (rfl | ⟨n, rfl⟩)
    · exact hA.not_mem_iff.mpr (Fragment.subset_formationClosure _ (Set.mem_singleton _))
    · exact hA.toOmega_mem _
  have hfsat := cardGe_insert_finitelySatisfiable (s := infS.not) fun N _ _ ↦ by
    rw [SentenceInf.realize_not, realize_infiniteSentence_iff]
    exact not_infinite_iff_finite.mpr inferInstance
  have hunsat : ¬ T.IsSatisfiable := cardGe_insert_not_isSatisfiable fun M _ h ↦ by
    rw [SentenceInf.realize_not, realize_infiniteSentence_iff] at h
    exact not_infinite_iff_finite.mp h
  exact ⟨A, T, hA, Fragment.formationClosure_countable (Set.countable_singleton _),
    Fragment.ofSentence_le_iff.mpr (Fragment.subset_formationClosure _ (Set.mem_singleton _)),
    hTmem, (Set.countable_range _).insert _, hfsat, hunsat⟩

/-- Non-compactness witness via `finiteCarrierSentenceω` over `Language.empty`. -/
theorem theoryω_countable_nonCompactness_empty :
    ∃ T : Language.empty.Theoryω,
      T.Countable ∧ (∀ T₀ ⊆ T, T₀.Finite → T₀.IsSatisfiable) ∧ ¬ T.IsSatisfiable := by
  let finS : Language.empty.Sentenceω := Language.empty.finiteCarrierSentenceω
  let T : Language.empty.Theoryω :=
    insert finS (Set.range fun n : ℕ ↦ (Language.Sentence.cardGe Language.empty n).toOmega)
  have hfsat := cardGe_insert_finitelySatisfiable (s := finS) fun N _ _ ↦
    realize_finiteCarrierSentenceω_iff.mpr inferInstance
  have hunsat : ¬ T.IsSatisfiable := cardGe_insert_not_isSatisfiable fun M _ h ↦
    realize_finiteCarrierSentenceω_iff.mp ((AbstractLogic.omega1_realize M finS).mp h)
  exact ⟨T, (Set.countable_range _).insert _, hfsat, hunsat⟩

/-- **Countable Fragment Model Existence**: any countable `s ∈ C.sets` of a `ConsistencyProperty L`
over a countable language has a countable nonempty model in any universe, with all elements named
by Henkin constants. -/
theorem countable_fragment_modelExistence [Countable (Σ n, L.Functions n)]
    [Countable (Σ n, L.Relations n)] (C : ConsistencyProperty L) {s : L[[ℕ]].Theoryω}
    (hs : s ∈ C.sets) (hsc : s.Countable) :
    ∃ (M : Type w) (_ : L[[ℕ]].Structure M),
      Countable M ∧ Nonempty M ∧ s.Model M ∧ Function.Surjective (fun c : ℕ ↦ (L.con c : M)) :=
  C.model_existence hs hsc

/-- **Countable Fragment Omitting Types Theorem**: any satisfiable theory `T` in a countable
formation-closed fragment `A` admits a countable nonempty model omitting any countable family of
non-isolated `A`-types. -/
theorem countable_fragment_omittingTypes {A : Fragment L} {T : L.Theoryω}
    (hAc : (A : Set (Σ n, L.BoundedFormulaω Empty n)).Countable) (hA : A.FormationClosed)
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) (hTs : T.IsSatisfiable)
    {ι : Type*} [Countable ι] {n : ι → ℕ} (p : ∀ i, Set (L.BoundedFormulaω Empty (n i)))
    (hp : ∀ i, ∀ ψ ∈ p i, (⟨n i, ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A)
    (hnp : ∀ i, ¬ Theoryω.IsolatesIn A T (p i)) :
    ∃ (M : Type w) (_ : L.Structure M),
      Countable M ∧ Nonempty M ∧ T.Model M ∧ ∀ i, OmitsType M (p i) :=
  Theoryω.exists_countable_model_omitting hAc hA hT hTs p hp hnp

/-- A partial type in a countable formation-closed fragment realized in every countable nonempty
model of `T` is isolated over `T` in `A`. -/
theorem countable_fragment_isolatesIn_of_realized_everywhere {A : Fragment L} {T : L.Theoryω}
    (hAc : (A : Set (Σ n, L.BoundedFormulaω Empty n)).Countable) (hA : A.FormationClosed)
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) (hTs : T.IsSatisfiable)
    {n : ℕ} {p : Set (L.BoundedFormulaω Empty n)}
    (hp : ∀ ψ ∈ p, (⟨n, ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A)
    (h : ∀ (M : Type w) [L.Structure M] [Countable M] [Nonempty M], T.Model M → ¬ OmitsType M p) :
    Theoryω.IsolatesIn A T p :=
  Theoryω.isolatesIn_of_realized_in_every_countable_model hAc hA hT hTs hp h

end BarwiseAndCompactness

section LopezEscobarAndMorley

variable {L : Language.{u, v}}

/-- Subset of `L.StructureSpace V` consisting of structures realizing `σ : L.Sentenceω`. -/
def structureModelsOf (L : Language.{u, v}) {V : Type w} (σ : L.Sentenceω) :
    Set (StructureSpace L V) :=
  {S | @SentenceInf.Realize L ℕ σ V S.toStructure}

/-- Unfolding identity for `structureModelsOf`. -/
theorem structureModelsOf_def (L : Language.{u, v}) {V : Type w} (σ : L.Sentenceω) :
    structureModelsOf L (V := V) σ = {S | @SentenceInf.Realize L ℕ σ V S.toStructure} := by
  rfl

/-- Membership characterization for `structureModelsOf`. -/
@[simp, grind =] theorem mem_structureModelsOf_iff {V : Type w} {σ : L.Sentenceω}
    {S : StructureSpace L V} :
    S ∈ structureModelsOf L (V := V) σ ↔ @SentenceInf.Realize L ℕ σ V S.toStructure := Iff.rfl

/-- Every `structureModelsOf L σ` is invariant under the logic action of `Equiv.Perm V`. -/
theorem isInvariantBlock_structureModelsOf (V : Type w) (σ : L.Sentenceω) :
    MulAction.IsInvariantBlock (Equiv.Perm V) (structureModelsOf L (V := V) σ) := by
  rintro g _ ⟨S, hS, rfl⟩
  have hS' : @SentenceInf.Realize L ℕ σ V S.toStructure := hS
  have hg : @Language.Equiv L V V S.toStructure (g • S).toStructure := by
    let _ : L.Structure V := S.toStructure
    rw [StructureSpace.toStructure_smul]; exact @Equiv.inducedStructureEquiv L V V S.toStructure g
  exact (@StrongHomClass.realize_sentenceInf L ℕ V V S.toStructure (g • S).toStructure _ _ _ hg
    σ).mp hS'

private theorem mem_structureModelsOf_iff_toGraphConfiguration {V : Type w} {σ : L.Sentenceω}
    {S : StructureSpace L V} :
    S ∈ structureModelsOf L (V := V) σ ↔
      S.toGraphConfiguration ∈
        TauCeti.RelationalConfiguration.modelsOf (V := V) σ.relationalize := by
  rw [mem_structureModelsOf_iff, TauCeti.RelationalConfiguration.mem_modelsOf,
    StructureSpace.toStructure_toGraphConfiguration]
  let _ : L.Structure V := S.toStructure; let _ : L.graphLanguage.Structure V := graphExpansion L V
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def] using
    (BoundedFormulaInf.realize_relationalize σ Empty.elim default).symm

/-- Every `structureModelsOf L σ` in `L.StructureSpace ℕ` is Borel measurable. -/
theorem measurableSet_structureModelsOf (σ : L.Sentenceω) :
    MeasurableSet (structureModelsOf L (V := ℕ) σ) := by
  have heq : structureModelsOf L (V := ℕ) σ = StructureSpace.toGraphConfiguration ⁻¹'
      TauCeti.RelationalConfiguration.modelsOf (V := ℕ) σ.relationalize := by
    ext S; exact mem_structureModelsOf_iff_toGraphConfiguration
  rw [heq]; exact (TauCeti.RelationalConfiguration.measurableSet_modelsOf
    σ.relationalize).preimage StructureSpace.measurable_toGraphConfiguration

private instance instCountableGraphRelations [∀ n, Countable (L.Relations n)]
    [∀ n, Countable (L.Functions n)] (n : ℕ) : Countable (L.graphLanguage.Relations n) :=
  Function.Injective.countable
    (f := fun R : L.graphLanguage.Relations n ↦ (⟨n, R⟩ : Σ k, L.graphLanguage.Relations k))
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem measurableSet_image_toGraphConfiguration [∀ n, Countable (L.Functions n)]
    {B : Set (StructureSpace L ℕ)} (hB : MeasurableSet B) :
    MeasurableSet (StructureSpace.toGraphConfiguration '' B) := by
  have heq : Subtype.val '' (StructureSpace.measurableEquivFuncGraphSet '' B) =
      StructureSpace.toGraphConfiguration '' B := by
    ext c; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hc⟩ ↦
        ⟨S, hS, (StructureSpace.coe_measurableEquivFuncGraphSet_apply S).symm.trans hc⟩,
      fun ⟨S, hS, hc⟩ ↦ ⟨StructureSpace.measurableEquivFuncGraphSet S, ⟨S, hS, rfl⟩,
        (StructureSpace.coe_measurableEquivFuncGraphSet_apply S).trans hc⟩⟩
  rw [← heq]
  exact (MeasurableEmbedding.subtype_coe
    StructureSpace.measurableSet_funcGraphSet).measurableSet_image.mpr
      ((StructureSpace.measurableEquivFuncGraphSet.measurableSet_image).mpr hB)

/-- **López–Escobar Theorem on Full Structure Space `Mod_L(ℕ)`**: in any countable first-order
language `L` (with function symbols permitted), a subset `B ⊆ L.StructureSpace ℕ` is
`Equiv.Perm ℕ`-invariant and Borel measurable iff `B = structureModelsOf L σ` for some
`σ : L.Sentenceω`. -/
theorem lopezEscobar_structureSpace_iff [∀ n, Countable (L.Relations n)]
    [∀ n, Countable (L.Functions n)] {B : Set (StructureSpace L ℕ)} :
    (MulAction.IsInvariantBlock (Equiv.Perm ℕ) B ∧ MeasurableSet B) ↔
      ∃ σ : L.Sentenceω, B = structureModelsOf L (V := ℕ) σ := by
  refine ⟨fun ⟨hinv, hB⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸
    ⟨isInvariantBlock_structureModelsOf ℕ σ, measurableSet_structureModelsOf σ⟩⟩
  let Bgr := StructureSpace.toGraphConfiguration '' B
  have hBgr_inv : MulAction.IsInvariantBlock (Equiv.Perm ℕ) Bgr := by
    rintro g _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    exact ⟨g • S, hinv g (Set.smul_mem_smul_set hS), StructureSpace.toGraphConfiguration_smul g S⟩
  obtain ⟨τ, hτ⟩ :=
    TauCeti.RelationalConfiguration.isInvariantBlock_and_measurableSet_iff_exists_modelsOf.mp
      ⟨hBgr_inv, measurableSet_image_toGraphConfiguration hB⟩
  refine ⟨τ.backTranslate, ?_⟩
  ext S; rw [mem_structureModelsOf_iff]
  have hreal : @SentenceInf.Realize L ℕ τ.backTranslate ℕ S.toStructure ↔
      S.toGraphConfiguration ∈ TauCeti.RelationalConfiguration.modelsOf (V := ℕ) τ := by
    let _ : L.Structure ℕ := S.toStructure; let _ : L.graphLanguage.Structure ℕ :=
      graphExpansion L ℕ
    rw [TauCeti.RelationalConfiguration.mem_modelsOf,
      StructureSpace.toStructure_toGraphConfiguration, SentenceInf.realize_def,
      FormulaInf.realize_def, SentenceInf.realize_def, FormulaInf.realize_def]
    exact BoundedFormulaInf.realize_backTranslate τ Empty.elim Fin.elim0
  rw [hreal, ← hτ]
  exact ⟨fun hS ↦ ⟨S, hS, rfl⟩,
    fun ⟨T, hT, hTS⟩ ↦ StructureSpace.toGraphConfiguration_injective hTS ▸ hT⟩

/-- Invariant-set formulation of `lopezEscobar_structureSpace_iff` via
`StructureSpace.isoSetoid`. -/
theorem lopezEscobar_isoSetoid_structureSpace_iff [∀ n, Countable (L.Relations n)]
    [∀ n, Countable (L.Functions n)] {B : Set (StructureSpace L ℕ)} :
    ((∀ S T : StructureSpace L ℕ, StructureSpace.isoSetoid L ℕ S T → (S ∈ B ↔ T ∈ B)) ∧
        MeasurableSet B) ↔
      ∃ σ : L.Sentenceω, B = structureModelsOf L (V := ℕ) σ := by
  have hinv : MulAction.IsInvariantBlock (Equiv.Perm ℕ) B ↔
      ∀ S T : StructureSpace L ℕ, StructureSpace.isoSetoid L ℕ S T → (S ∈ B ↔ T ∈ B) := by
    constructor
    · intro h S T hST
      obtain ⟨g, rfl⟩ := StructureSpace.isoSetoid_iff_exists_perm_smul_eq.mp hST
      exact ⟨fun hS ↦ h g (Set.smul_mem_smul_set hS),
        fun hgS ↦ by simpa using h g⁻¹ (Set.smul_mem_smul_set hgS)⟩
    · rintro h g _ ⟨S, hS, rfl⟩; exact (h S (g • S) (StructureSpace.isoSetoid_smul g S)).mp hS
  rw [← hinv]; exact lopezEscobar_structureSpace_iff

/-- Every individual isomorphism class `S.isoClass` in `L.StructureSpace ℕ` is Borel measurable
and equals the model set of `canonicalScottSentence S.toStructure`. -/
theorem isoClass_borel_and_eq_canonicalScottSentence [∀ n, Countable (L.Relations n)]
    [∀ n, Countable (L.Functions n)] (S : StructureSpace L ℕ) :
    MeasurableSet S.isoClass ∧
      S.isoClass = structureModelsOf L (V := ℕ)
        (@canonicalScottSentence L _ _ ℕ S.toStructure _) := by
  refine ⟨StructureSpace.measurableSet_isoClass S, ?_⟩
  ext T; rw [StructureSpace.mem_isoClass_iff, mem_structureModelsOf_iff]
  have h1 : @SentenceInf.Realize L ℕ (@canonicalScottSentence L _ _ ℕ S.toStructure _) ℕ
      T.toStructure ↔ @potentialIsomorphic L ℕ ℕ S.toStructure T.toStructure :=
    @canonicalScottSentence_realize_iff_potentialIso L _ _ ℕ S.toStructure _ ℕ T.toStructure
  have h2 : @potentialIsomorphic L ℕ ℕ S.toStructure T.toStructure ↔
      @TauCeti.PotentialIso L ℕ ℕ S.toStructure T.toStructure :=
    @potentialIsomorphic_iff L ℕ ℕ S.toStructure T.toStructure
  have h3 : @TauCeti.PotentialIso L ℕ ℕ S.toStructure T.toStructure ↔
      Nonempty (@Language.Equiv L ℕ ℕ S.toStructure T.toStructure) :=
    @TauCeti.countable_potentialIso_iff_iso L ℕ ℕ S.toStructure T.toStructure _ _
  refine Iff.intro (fun ⟨e⟩ ↦ (h1.trans (h2.trans h3)).mpr ?_) fun h ↦ ?_
  · exact ⟨@Language.Equiv.symm L ℕ ℕ T.toStructure S.toStructure e⟩
  · obtain ⟨e⟩ := (h1.trans (h2.trans h3)).mp h
    exact ⟨@Language.Equiv.symm L ℕ ℕ S.toStructure T.toStructure e⟩

/-- An element `g : Equiv.Perm V` stabilizes `S : L.StructureSpace V` iff `g` is the underlying
permutation of an `L`-automorphism of `S.toStructure`. -/
theorem structureSpace_stabilizer_iff_aut {V : Type w} {g : Equiv.Perm V}
    {S : StructureSpace L V} :
    g • S = S ↔
      ∃ e : @Language.Equiv L V V S.toStructure S.toStructure,
        @Language.Equiv.toEquiv L V V S.toStructure S.toStructure e = g :=
  StructureSpace.smul_eq_self_iff_exists_aut

/-- Cardinality of `L.StructureSpace ℕ` is at most the continuum `2 ^ ℵ₀ = ℶ_ 1`. -/
theorem structureSpace_nat_card_le_two_pow_aleph0 [∀ n, Countable (L.Relations n)]
    [∀ n, Countable (L.Functions n)] :
    #(StructureSpace L ℕ) ≤ 2 ^ ℵ₀ ∧ #(StructureSpace L ℕ) ≤ ℶ_ 1 ∧
      (2 : Cardinal.{max u v}) ^ ℵ₀ = ℶ_ 1 := by
  have hrc : #(TauCeti.RelationalConfiguration L ℕ) ≤ (2 : Cardinal.{v}) ^ ℵ₀ := by
    let eRC : TauCeti.RelationalConfiguration L ℕ ≃
        (TauCeti.RelationalConfiguration.Atom L ℕ → Bool) :=
      { toFun := fun c a ↦ c.eval a, invFun := TauCeti.RelationalConfiguration.mk
        left_inv := fun _ ↦ TauCeti.RelationalConfiguration.ext fun _ ↦
          TauCeti.RelationalConfiguration.eval_mk _ _
        right_inv := fun _ ↦ funext fun _ ↦ TauCeti.RelationalConfiguration.eval_mk _ _ }
    have _ : Countable (TauCeti.RelationalConfiguration.Atom L ℕ) := inferInstance
    rw [Cardinal.mk_congr eRC, Cardinal.mk_arrow]
    have h2 : Cardinal.lift.{v, 0} (#Bool) = (2 : Cardinal.{v}) := by simp
    have hA : Cardinal.lift.{0, v} #(TauCeti.RelationalConfiguration.Atom L ℕ) ≤
        (ℵ₀ : Cardinal.{v}) := by simp
    rw [h2]; exact Cardinal.power_le_power_left (by simp) hA
  have hfn : #(FuncAtom L ℕ → ℕ) ≤ (2 : Cardinal.{u}) ^ ℵ₀ := by
    have _ : Countable (FuncAtom L ℕ) := inferInstance
    rw [Cardinal.mk_arrow]
    have h1 : Cardinal.lift.{0, u} #(FuncAtom L ℕ) ≤ (ℵ₀ : Cardinal.{u}) := by simp
    have hnat : Cardinal.lift.{u, 0} (#ℕ) = (ℵ₀ : Cardinal.{u}) := by simp
    rw [hnat]; simpa [Cardinal.aleph0_power_aleph0, Cardinal.two_power_aleph0] using
      Cardinal.power_le_power_left Cardinal.aleph0_ne_zero h1
  have hsp : #(StructureSpace L ℕ) ≤ (2 : Cardinal.{max u v}) ^ ℵ₀ := by
    rw [PaperLib.FirstOrder.Language.structureSpace_def, Cardinal.mk_prod]
    have hrc' : Cardinal.lift.{u, v} #(TauCeti.RelationalConfiguration L ℕ) ≤
        (2 : Cardinal.{max u v}) ^ ℵ₀ := by simpa using Cardinal.lift_le.{u, v}.mpr hrc
    have hfn' : Cardinal.lift.{v, u} #(FuncAtom L ℕ → ℕ) ≤
        (2 : Cardinal.{max u v}) ^ ℵ₀ := by simpa using Cardinal.lift_le.{v, u}.mpr hfn
    calc Cardinal.lift.{u, v} #(TauCeti.RelationalConfiguration L ℕ) *
            Cardinal.lift.{v, u} #(FuncAtom L ℕ → ℕ)
        ≤ (2 : Cardinal.{max u v}) ^ ℵ₀ * 2 ^ ℵ₀ := mul_le_mul' hrc' hfn'
      _ = 2 ^ ℵ₀ := by rw [← Cardinal.power_add, Cardinal.aleph0_add_aleph0]
  have hbeth : (2 : Cardinal.{max u v}) ^ ℵ₀ = ℶ_ 1 := by
    rw [Cardinal.beth_one, Cardinal.two_power_aleph0]
  exact ⟨hsp, hsp.trans_eq hbeth, hbeth⟩

/-- Type of isomorphism classes of countable models (on `ℕ` and all `Fin n`) of `σ : L.Sentenceω`
inside `L.StructureSpace`. -/
abbrev CountableModelClasses (L : Language.{u, v}) (σ : L.Sentenceω) : Type (max u v) :=
  Quotient ((StructureSpace.isoSetoid L ℕ).comap
    (Subtype.val : structureModelsOf L (V := ℕ) σ → _)) ⊕
    Σ n : ℕ, Quotient ((StructureSpace.isoSetoid L (Fin n)).comap
      (Subtype.val : structureModelsOf L (V := Fin n) σ → _))

private noncomputable def modelsOfStructureSpaceEquivGraph [Countable (Σ k, L.Functions k)]
    (V : Type w) (σ : L.Sentenceω) :
    Quotient ((StructureSpace.isoSetoid L V).comap
      (Subtype.val : structureModelsOf L (V := V) σ → _)) ≃
      Quotient (TauCeti.RelationalConfiguration.isoSetoidOn V
        (graphAxiomsSentence Set.univ Set.countable_univ ⊓ σ.relationalize)) := by
  let σgr : L.graphLanguage.Sentenceω :=
    graphAxiomsSentence Set.univ Set.countable_univ ⊓ σ.relationalize
  have hmem_iff (c : TauCeti.RelationalConfiguration L.graphLanguage V) :
      c ∈ TauCeti.RelationalConfiguration.modelsOf (V := V) σgr ↔
        ∃ hc : c ∈ StructureSpace.funcGraphSet L V,
          StructureSpace.ofFuncGraphSet ⟨c, hc⟩ ∈ structureModelsOf L (V := V) σ := by
    let _ : L.graphLanguage.Structure V := c.toStructure
    rw [TauCeti.RelationalConfiguration.mem_modelsOf, SentenceInf.realize_inf,
      realize_graphAxiomsSentence]
    constructor
    · rintro ⟨hax, hrel⟩
      refine ⟨fun {n} f x ↦ by
        simpa [TauCeti.RelationalConfiguration.toStructure_relMap] using
          hax f (Set.mem_univ (⟨n, f⟩ : Σ k, L.Functions k)) x, ?_⟩
      rw [mem_structureModelsOf_iff_toGraphConfiguration,
        StructureSpace.toGraphConfiguration_ofFuncGraphSet,
        TauCeti.RelationalConfiguration.mem_modelsOf]; exact hrel
    · rintro ⟨hc, hS⟩
      rw [mem_structureModelsOf_iff_toGraphConfiguration,
        StructureSpace.toGraphConfiguration_ofFuncGraphSet,
        TauCeti.RelationalConfiguration.mem_modelsOf] at hS
      refine ⟨fun {k} f _ x ↦ ?_, hS⟩
      simpa [TauCeti.RelationalConfiguration.toStructure_relMap] using hc f x
  let e : (structureModelsOf L (V := V) σ) ≃
      TauCeti.RelationalConfiguration.modelsOf (V := V) σgr :=
    { toFun := fun S ↦ ⟨S.1.toGraphConfiguration, (hmem_iff _).mpr
        ⟨StructureSpace.toGraphConfiguration_mem_funcGraphSet S.1, by
          simp [StructureSpace.ofFuncGraphSet_toGraphConfiguration, S.2]⟩⟩
      invFun := fun c ↦ ⟨StructureSpace.ofFuncGraphSet ⟨c.1, ((hmem_iff c.1).mp c.2).1⟩,
        ((hmem_iff c.1).mp c.2).2⟩
      left_inv := fun S ↦ Subtype.ext (StructureSpace.ofFuncGraphSet_toGraphConfiguration S.1)
      right_inv := fun c ↦ Subtype.ext (StructureSpace.toGraphConfiguration_ofFuncGraphSet _) }
  exact Quotient.congr e fun _ _ ↦ StructureSpace.isoSetoid_iff_toGraphConfiguration

/-- **Infinitary Morley Dichotomy and Continuum Bound**: for every countable language `L` and
every `σ : L.Sentenceω`, `CountableModelClasses L σ` has cardinality either `≤ ℵ₁` or
`= ℶ_ 1 = 2 ^ ℵ₀`. -/
theorem morley_countableModelClasses_dichotomy [∀ n, Countable (L.Relations n)]
    [∀ n, Countable (L.Functions n)] (σ : L.Sentenceω) :
    (#(CountableModelClasses L σ) ≤ ℵ₁ ∨ #(CountableModelClasses L σ) = ℶ_ 1) ∧
      #(CountableModelClasses L σ) ≤ 2 ^ ℵ₀ ∧ #(CountableModelClasses L σ) ≤ ℶ_ 1 ∧
      (2 : Cardinal.{max u v}) ^ ℵ₀ = ℶ_ 1 := by
  let σgr := graphAxiomsSentence Set.univ Set.countable_univ ⊓ σ.relationalize
  let e : CountableModelClasses L σ ≃ TauCeti.CountableModelClasses σgr :=
    (modelsOfStructureSpaceEquivGraph ℕ σ).sumCongr
      (_root_.Equiv.sigmaCongrRight fun n ↦ modelsOfStructureSpaceEquivGraph (Fin n) σ)
  have hcard : #(CountableModelClasses L σ) = TauCeti.countableModelCount σgr := by
    rw [TauCeti.countableModelCount_def]; exact Cardinal.mk_congr e
  have hmorley := TauCeti.morley_countableModelCount (L := L.graphLanguage) σgr
  rw [← hcard] at hmorley
  have hbeth : (2 : Cardinal.{max u v}) ^ ℵ₀ = ℶ_ 1 := by
    rw [Cardinal.beth_one, Cardinal.two_power_aleph0]
  have hdich := hmorley.imp_right fun h ↦ h.trans Cardinal.beth_one.symm
  have hle_beth : #(CountableModelClasses L σ) ≤ ℶ_ 1 := hdich.elim
    (fun h ↦ h.trans (Cardinal.aleph_one_le_continuum.trans Cardinal.beth_one.symm.le)) le_of_eq
  exact ⟨hdich, hle_beth.trans_eq hbeth.symm, hle_beth, hbeth⟩

/-- Every Borel subset of `L.StructureSpace ℕ` meets either at most `ℵ₁` or continuum many (`ℶ_ 1`)
isomorphism classes. -/
theorem structureSpace_borel_morley_dichotomy [∀ n, Countable (L.Relations n)]
    [∀ n, Countable (L.Functions n)] {B : Set (StructureSpace L ℕ)} (hB : MeasurableSet B) :
    #(Quotient ((StructureSpace.isoSetoid L ℕ).comap (Subtype.val : B → _))) ≤ ℵ₁ ∨
      #(Quotient ((StructureSpace.isoSetoid L ℕ).comap (Subtype.val : B → _))) = ℶ_ 1 := by
  let Bgr := StructureSpace.toGraphConfiguration '' B
  have hBgr : MeasurableSet Bgr := measurableSet_image_toGraphConfiguration hB
  let e : B ≃ Bgr :=
    { toFun := fun S ↦ ⟨S.1.toGraphConfiguration, ⟨S.1, S.2, rfl⟩⟩
      invFun := fun c ↦ ⟨Classical.choose c.2, (Classical.choose_spec c.2).1⟩
      left_inv := fun S ↦ by
        have hw : (⟨S.1.toGraphConfiguration, ⟨S.1, S.2, rfl⟩⟩ : Bgr).1 ∈ Bgr := ⟨S.1, S.2, rfl⟩
        exact Subtype.ext
          (StructureSpace.toGraphConfiguration_injective (Classical.choose_spec hw).2)
      right_inv := fun c ↦ Subtype.ext (Classical.choose_spec c.2).2 }
  have hq : #(Quotient ((StructureSpace.isoSetoid L ℕ).comap (Subtype.val : B → _))) =
      #(Quotient ((TauCeti.RelationalConfiguration.isoSetoid L.graphLanguage ℕ).comap
        (Subtype.val : Bgr → _))) :=
    Cardinal.mk_congr (Quotient.congr e fun _ _ ↦
      StructureSpace.isoSetoid_iff_toGraphConfiguration)
  rw [hq]
  exact (TauCeti.mk_isoClasses_le_aleph_one_or_eq_continuum hBgr).imp_right
    fun h ↦ h.trans Cardinal.beth_one.symm

/-- **Countable Well-Orderings Realize Precisely `< ω₁`**: every countable well-ordering has order
type `< ω₁`, and every `α < ω₁` is the order type of `(α.ToType, <)` with `Countable α.ToType`. -/
theorem countableWellOrders_orderType_iff_lt_omega_one :
    (∀ (W : Type u) [Countable W] (r : W → W → Prop) [IsWellOrder W r], Ordinal.type r < ω₁) ∧
      (∀ α : Ordinal.{u}, α < ω₁ →
        ∃ (W : Type u) (_ : Countable W) (r : W → W → Prop) (_ : IsWellOrder W r),
          Ordinal.type r = α) := by
  refine ⟨fun W _ r _ ↦ ?_, fun α hα ↦ ?_⟩
  · rw [← Cardinal.ord_aleph 1, Cardinal.lt_ord, Ordinal.card_type]
    exact (Cardinal.mk_le_aleph0 (α := W)).trans_lt Cardinal.aleph0_lt_aleph_one
  · exact ⟨α.ToType, Cardinal.countable_toType_of_lt_omega_one hα, (· < ·), inferInstance,
      Ordinal.type_toType α⟩

/-- **Cofinality of Countable Ordinals and the Beth Hierarchy Across `< ω₁`**:
`ω₁` is a limit ordinal of cofinality `ℵ₁`, `ℶ_ ω₁ = ⨆ α < ω₁, ℶ_ α`, and every countable sequence
in `< ω₁` or `< ℶ_ ω₁` stays strictly bounded below `ω₁` and `ℶ_ ω₁`. -/
theorem beth_lt_omega_one_cofinal :
    Ordinal.cof (ω₁ : Ordinal.{u}) = ℵ₁ ∧
      (ℶ_ (ω₁ : Ordinal.{u}) = ⨆ α : Set.Iio (ω₁ : Ordinal.{u}), ℶ_ α.1) ∧
      (∀ α : Ordinal.{u}, α < ω₁ → ℶ_ α < ℶ_ ω₁) ∧
      (∀ κ : Cardinal.{u}, κ < ℶ_ (ω₁ : Ordinal.{u}) ↔ ∃ α : Ordinal.{u}, α < ω₁ ∧ κ < ℶ_ α) ∧
      (∀ {ι : Type v} [Countable ι] (f : ι → Ordinal.{u}),
        (∀ i, f i < ω₁) → ⨆ i, f i < ω₁ ∧ ⨆ i, ℶ_ (f i) < ℶ_ (ω₁ : Ordinal.{u})) := by
  have hlim : Order.IsSuccLimit (ω₁ : Ordinal.{u}) := Cardinal.isSuccLimit_omega 1
  have hsup : ℶ_ (ω₁ : Ordinal.{u}) = ⨆ α : Set.Iio (ω₁ : Ordinal.{u}), ℶ_ α.1 :=
    Cardinal.beth_limit hlim
  refine ⟨Cardinal.cof_omega_one, hsup, fun α hα ↦ Cardinal.beth_lt_beth.mpr hα, fun κ ↦ ?_,
    fun {ι} _ f hf ↦ ?_⟩
  · constructor
    · intro hκ; rw [hsup] at hκ
      have hne : Nonempty (Set.Iio (ω₁ : Ordinal.{u})) := ⟨⟨0, Ordinal.omega_pos 1⟩⟩
      have hbdd : BddAbove (Set.range fun α : Set.Iio (ω₁ : Ordinal.{u}) ↦ ℶ_ α.1) :=
        ⟨ℶ_ ω₁, by rintro _ ⟨α, rfl⟩; exact Cardinal.beth_mono α.2.le⟩
      obtain ⟨⟨α, hα⟩, hκα⟩ := (lt_ciSup_iff hbdd).mp hκ; exact ⟨α, hα, hκα⟩
    · rintro ⟨α, hα, hκα⟩; exact hκα.trans (Cardinal.beth_lt_beth.mpr hα)
  · have hsup_ord : ⨆ i, f i < ω₁ := Ordinal.iSup_lt_omega_one hf
    have _hbdd : BddAbove (Set.range fun i ↦ ℶ_ (f i)) :=
      ⟨ℶ_ (⨆ i, f i), by rintro _ ⟨i, rfl⟩; exact Cardinal.beth_mono (Ordinal.le_iSup f i)⟩
    have hsup_beth : ⨆ i, ℶ_ (f i) ≤ ℶ_ (⨆ i, f i) :=
      ciSup_le' fun i ↦ Cardinal.beth_mono (Ordinal.le_iSup f i)
    exact ⟨hsup_ord, hsup_beth.trans_lt (Cardinal.beth_lt_beth.mpr hsup_ord)⟩

/-- Concrete `StructureSpace ℕ` separation witness: `unaryIdSpace` and `unarySuccSpace` occupy
disjoint Borel isomorphism classes in `unaryFuncLanguage.StructureSpace ℕ`, cut out by their
canonical Scott sentences. -/
theorem unaryFunc_structureSpace_orbit_separation :
    PolishSpace (StructureSpace unaryFuncLanguage ℕ) ∧
      BorelSpace (StructureSpace unaryFuncLanguage ℕ) ∧
      MeasurableSet unaryIdSpace.isoClass ∧ MeasurableSet unarySuccSpace.isoClass ∧
      Disjoint unaryIdSpace.isoClass unarySuccSpace.isoClass ∧
      unaryIdSpace.isoClass = structureModelsOf unaryFuncLanguage (V := ℕ)
        (@canonicalScottSentence unaryFuncLanguage _ _ ℕ unaryIdSpace.toStructure _) ∧
      unarySuccSpace.isoClass = structureModelsOf unaryFuncLanguage (V := ℕ)
        (@canonicalScottSentence unaryFuncLanguage _ _ ℕ unarySuccSpace.toStructure _) := by
  have hsep := unaryIdSpace_isoClass_ne_unarySuccSpace_isoClass
  exact ⟨hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2.1, hsep.2.2.2.2.1,
    (isoClass_borel_and_eq_canonicalScottSentence unaryIdSpace).2,
    (isoClass_borel_and_eq_canonicalScottSentence unarySuccSpace).2⟩

/-- Concrete non-invariant Borel witness in `StructureSpace ℕ`: the clopen cylinder
`{S | S.funEval unaryFuncSym ![0] = 1}` is Borel measurable, yet not `Equiv.Perm ℕ`-invariant and
hence not definable by any `L_{ω₁ω}` sentence. -/
theorem clopen_not_invariant_not_definable_structureSpace :
    ∃ B : Set (StructureSpace unaryFuncLanguage ℕ),
      IsClopen B ∧ MeasurableSet B ∧ ¬ MulAction.IsInvariantBlock (Equiv.Perm ℕ) B ∧
        ∀ σ : unaryFuncLanguage.Sentenceω, B ≠ structureModelsOf unaryFuncLanguage (V := ℕ) σ := by
  let B : Set (StructureSpace unaryFuncLanguage ℕ) := {S | S.funEval unaryFuncSym ![0] = 1}
  have hclopen : IsClopen B := StructureSpace.isClopen_setOf_funEval unaryFuncSym ![0] 1
  have hnot_inv : ¬ MulAction.IsInvariantBlock (Equiv.Perm ℕ) B := by
    intro hinv
    let S₁ : StructureSpace unaryFuncLanguage ℕ :=
      StructureSpace.mkSpace (TauCeti.RelationalConfiguration.mk fun a ↦ Empty.elim a.2.1)
        (fun _ ↦ 1)
    have hS₁ : S₁ ∈ B := rfl
    have hgS₁ : (Equiv.swap 0 1 • S₁) ∈ B := hinv (Equiv.swap 0 1) (Set.smul_mem_smul_set hS₁)
    change (Equiv.swap 0 1 • S₁).funEval unaryFuncSym ![0] = 1 at hgS₁
    rw [StructureSpace.funEval_smul] at hgS₁
    have hfun : S₁.funEval unaryFuncSym ((Equiv.swap 0 1).symm ∘ ![0]) = 1 := rfl
    rw [hfun] at hgS₁; simp at hgS₁
  exact ⟨B, hclopen, hclopen.isOpen.measurableSet, hnot_inv,
    fun σ hσ ↦ hnot_inv (hσ ▸ isInvariantBlock_structureModelsOf ℕ σ)⟩

end LopezEscobarAndMorley

end ModelTheory.ScottKPTCooper
