module

public import PaperLib.ModelTheory.Scott.Hierarchy
public import TauCeti.ModelTheory.Scott.Height

import PaperLib.ModelTheory.Scott.Persistence
import PaperLib.ModelTheory.Scott.QuantifierRank
import TauCeti.ModelTheory.Scott.Isomorphism

/-!
# Scott Sentences, Parameterless $\Pi$- and $\Sigma$-Scott Ranks, and Complexity Bounds

This module defines `TauCeti.IsScottSentence`, the complexity-stratified predicates
`TauCeti.AdmitsPiScottSentence` and `TauCeti.AdmitsSigmaScottSentence`, and the parameterless
$\Pi$- and $\Sigma$-Scott ranks `TauCeti.piScottRank` ($\mathrm{SR}_\Pi$) and
`TauCeti.sigmaScottRank` ($\mathrm{SR}_\Sigma$). It proves universe polymorphism, isomorphism and
language-equivalence invariance, general countable existence, relational Scott-sentence and
quantifier-rank criteria, attainment and countable/adjacent-level/height bounds, and sharp
universal and countably infinite lower bounds.

## Main declarations

- `TauCeti.IsScottSentence`, `TauCeti.AdmitsPiScottSentence`, `TauCeti.AdmitsSigmaScottSentence`,
  `TauCeti.piScottRank`, `TauCeti.sigmaScottRank`, `TauCeti.AdmitsPiScottSentence.mono`,
  `TauCeti.AdmitsSigmaScottSentence.mono`,
  `TauCeti.AdmitsPiScottSentence.admitsSigmaScottSentence_of_lt`,
  `TauCeti.AdmitsSigmaScottSentence.admitsPiScottSentence_of_lt`, `TauCeti.piScottRank_le`,
  `TauCeti.sigmaScottRank_le`: Scott-sentence and syntactic admissibility predicates, parameterless
  $\Pi$- and $\Sigma$-Scott ranks in `Ordinal.{0}`, and monotonicity/promotion laws.
- `TauCeti.IsScottSentence.realize_iff`, `TauCeti.IsScottSentence.realize_self`,
  `FirstOrder.Language.Equiv.isScottSentence_iff`,
  `FirstOrder.Language.LEquiv.isScottSentence_onBoundedFormulaInf`,
  `TauCeti.exists_isScottSentence`, `TauCeti.not_isScottSentence_top_empty`: universe-polymorphic
  realization, isomorphism and language-equivalence invariance, general countable existence, and
  nontrivial pure-set non-tautology.
- `TauCeti.isScottSentence_scottSentence`, `TauCeti.isScottSentence_scottSentenceAt`,
  `TauCeti.isScottSentence_scottFormula_scottHeight`, `TauCeti.IsScottSentence.one_le_qrank`,
  `TauCeti.exists_isScottSentence_qrank_le_iff`: relational Scott-sentence criteria, quantifier-rank
  lower bound $1 \le \mathrm{qr}(\sigma)$, and empty-tuple back-and-forth characterization.
- `FirstOrder.Language.Equiv.admitsPiScottSentence_iff`,
  `FirstOrder.Language.Equiv.admitsSigmaScottSentence_iff`,
  `FirstOrder.Language.Equiv.piScottRank_eq`, `FirstOrder.Language.Equiv.sigmaScottRank_eq`,
  `TauCeti.admitsPiScottSentence_piScottRank`, `TauCeti.admitsSigmaScottSentence_sigmaScottRank`,
  `TauCeti.piScottRank_le_iff`, `TauCeti.sigmaScottRank_le_iff`,
  `TauCeti.piScottRank_lt_omega_one`, `TauCeti.sigmaScottRank_lt_omega_one`,
  `TauCeti.sigmaScottRank_le_piScottRank_add_one`,
  `TauCeti.piScottRank_le_sigmaScottRank_add_one`,
  `TauCeti.lift_piScottRank_le_one_add_two_mul_selfStabilizationOrdinal_add_one`,
  `TauCeti.lift_piScottRank_le_one_add_two_mul_scottHeight`,
  `TauCeti.lift_piScottRank_le_scottHeight_of_isSuccLimit`: cross-universe isomorphism invariance,
  attainment, countable bounds, adjacent-level bounds, and stabilization/height upper bounds.
- `TauCeti.one_le_piScottRank`, `TauCeti.piScottRank_eq_one_of_isEmpty`,
  `TauCeti.two_le_piScottRank_of_nonempty`, `TauCeti.piScottRank_eq_one_iff_isEmpty`,
  `TauCeti.three_le_sigmaScottRank_of_infinite`, `TauCeti.two_le_sigmaScottRank`,
  `TauCeti.piScottRank_eq_two_and_sigmaScottRank_eq_three_of_infinite`: sharp universal and
  countably infinite lower bounds and the $\Pi^{\mathrm{inf}}_2$ reduction principle, together with
  nontrivial positive and negative witnesses (`TauCeti.exists_nontrivial_isScottSentence`,
  `TauCeti.exists_nontrivial_not_isScottSentence`,
  `TauCeti.exists_nontrivial_admitsPiScottSentence`,
  `TauCeti.exists_nontrivial_not_admitsPiScottSentence`,
  `TauCeti.exists_nontrivial_admitsSigmaScottSentence`,
  `TauCeti.exists_nontrivial_not_admitsSigmaScottSentence`).
-/

@[expose] public section

universe u v u' v' w w' o

namespace TauCeti

open FirstOrder FirstOrder.Language Fin Ordinal
open scoped Ordinal

section Defs

variable {L : Language.{u, v}}

/-- An $\mathcal{L}_{\omega_1\omega}$-sentence `σ` is a **Scott sentence** of an
$\mathcal{L}$-structure `M` if every countable $\mathcal{L}$-structure `N` in universe `0` satisfies
`σ` precisely when `M` and `N` are $\mathcal{L}$-isomorphic. -/
def IsScottSentence (M : Type w) [L.Structure M] (σ : L.Sentenceω) : Prop :=
  ∀ (N : Type) [L.Structure N] [Countable N], SentenceInf.Realize σ N ↔ Nonempty (M ≃[L] N)

/-- Unfolding characterization of `IsScottSentence` over countable structures in `Type`. -/
@[grind =]
theorem isScottSentence_def (M : Type w) [L.Structure M] (σ : L.Sentenceω) :
    IsScottSentence (L := L) M σ ↔
      ∀ (N : Type) [L.Structure N] [Countable N], SentenceInf.Realize σ N ↔ Nonempty (M ≃[L] N) :=
  Iff.rfl

/-- An $\mathcal{L}$-structure `M` **admits a $\Pi_\beta$-Scott sentence** (for `β : Ordinal.{0}`)
if there exists a Scott sentence `σ` of `M` belonging to $\Pi^{\mathrm{inf}}_\beta$. -/
def AdmitsPiScottSentence (M : Type w) [L.Structure M] (β : Ordinal.{0}) : Prop :=
  ∃ σ : L.Sentenceω, IsScottSentence (L := L) M σ ∧ σ.IsInfPi β

/-- Existential characterization of `AdmitsPiScottSentence`. -/
@[grind =]
theorem admitsPiScottSentence_def (M : Type w) [L.Structure M] (β : Ordinal.{0}) :
    AdmitsPiScottSentence (L := L) M β ↔
      ∃ σ : L.Sentenceω, IsScottSentence (L := L) M σ ∧ σ.IsInfPi β :=
  Iff.rfl

/-- An $\mathcal{L}$-structure `M` **admits a $\Sigma_\beta$-Scott sentence** (for
`β : Ordinal.{0}`) if there exists a Scott sentence `σ` of `M` belonging to
$\Sigma^{\mathrm{inf}}_\beta$. -/
def AdmitsSigmaScottSentence (M : Type w) [L.Structure M] (β : Ordinal.{0}) : Prop :=
  ∃ σ : L.Sentenceω, IsScottSentence (L := L) M σ ∧ σ.IsInfSigma β

/-- Existential characterization of `AdmitsSigmaScottSentence`. -/
@[grind =]
theorem admitsSigmaScottSentence_def (M : Type w) [L.Structure M] (β : Ordinal.{0}) :
    AdmitsSigmaScottSentence (L := L) M β ↔
      ∃ σ : L.Sentenceω, IsScottSentence (L := L) M σ ∧ σ.IsInfSigma β :=
  Iff.rfl

/-- The **parameterless $\Pi$-Scott rank** $\mathrm{SR}_\Pi(M)$, defined as the infimum of all
ordinals `β : Ordinal.{0}` for which `M` admits a $\Pi_\beta$-Scott sentence. -/
noncomputable def piScottRank (M : Type w) [L.Structure M] : Ordinal.{0} :=
  sInf {β : Ordinal.{0} | AdmitsPiScottSentence (L := L) M β}

/-- Explicit `sInf` definition of `piScottRank`. -/
theorem piScottRank_def (M : Type w) [L.Structure M] :
    piScottRank (L := L) M = sInf {β : Ordinal.{0} | AdmitsPiScottSentence (L := L) M β} :=
  rfl

/-- The **parameterless $\Sigma$-Scott rank** $\mathrm{SR}_\Sigma(M)$, defined as the infimum of all
ordinals `β : Ordinal.{0}` for which `M` admits a $\Sigma_\beta$-Scott sentence. -/
noncomputable def sigmaScottRank (M : Type w) [L.Structure M] : Ordinal.{0} :=
  sInf {β : Ordinal.{0} | AdmitsSigmaScottSentence (L := L) M β}

/-- Explicit `sInf` definition of `sigmaScottRank`. -/
theorem sigmaScottRank_def (M : Type w) [L.Structure M] :
    sigmaScottRank (L := L) M = sInf {β : Ordinal.{0} | AdmitsSigmaScottSentence (L := L) M β} :=
  rfl

/-- Upward monotonicity of `AdmitsPiScottSentence` along `γ ≤ β`. -/
theorem AdmitsPiScottSentence.mono {M : Type w} [L.Structure M] {γ β : Ordinal.{0}}
    (h : AdmitsPiScottSentence (L := L) M γ) (hγβ : γ ≤ β) :
    AdmitsPiScottSentence (L := L) M β := by
  obtain ⟨σ, hσ, hpi⟩ := h
  exact ⟨σ, hσ, hpi.mono hγβ⟩

/-- Upward monotonicity of `AdmitsSigmaScottSentence` along `γ ≤ β`. -/
theorem AdmitsSigmaScottSentence.mono {M : Type w} [L.Structure M] {γ β : Ordinal.{0}}
    (h : AdmitsSigmaScottSentence (L := L) M γ) (hγβ : γ ≤ β) :
    AdmitsSigmaScottSentence (L := L) M β := by
  obtain ⟨σ, hσ, hsig⟩ := h
  exact ⟨σ, hσ, hsig.mono hγβ⟩

/-- Strict cross-polarity promotion from `AdmitsPiScottSentence` at `γ` to
`AdmitsSigmaScottSentence` at `β > γ`. -/
theorem AdmitsPiScottSentence.admitsSigmaScottSentence_of_lt {M : Type w} [L.Structure M]
    {γ β : Ordinal.{0}} (h : AdmitsPiScottSentence (L := L) M γ) (hγβ : γ < β) :
    AdmitsSigmaScottSentence (L := L) M β := by
  obtain ⟨σ, hσ, hpi⟩ := h
  exact ⟨σ, hσ, hpi.isInfSigma_of_lt hγβ⟩

/-- Strict cross-polarity promotion from `AdmitsSigmaScottSentence` at `γ` to
`AdmitsPiScottSentence` at `β > γ`. -/
theorem AdmitsSigmaScottSentence.admitsPiScottSentence_of_lt {M : Type w} [L.Structure M]
    {γ β : Ordinal.{0}} (h : AdmitsSigmaScottSentence (L := L) M γ) (hγβ : γ < β) :
    AdmitsPiScottSentence (L := L) M β := by
  obtain ⟨σ, hσ, hsig⟩ := h
  exact ⟨σ, hσ, hsig.isInfPi_of_lt hγβ⟩

/-- Any ordinal `β` admitting a $\Pi_\beta$-Scott sentence bounds `piScottRank M` from above. -/
theorem piScottRank_le {M : Type w} [L.Structure M] {β : Ordinal.{0}}
    (h : AdmitsPiScottSentence (L := L) M β) :
    piScottRank (L := L) M ≤ β :=
  csInf_le' h

/-- Any ordinal `β` admitting a $\Sigma_\beta$-Scott sentence bounds `sigmaScottRank M` above. -/
theorem sigmaScottRank_le {M : Type w} [L.Structure M] {β : Ordinal.{0}}
    (h : AdmitsSigmaScottSentence (L := L) M β) :
    sigmaScottRank (L := L) M ≤ β :=
  csInf_le' h

end Defs

section GeneralScottSentence

variable {L : Language.{u, v}}

/-- **Universe-polymorphic Scott-sentence realization**: if `σ` is a Scott sentence of `M`, then a
countable $\mathcal{L}$-structure `N` in *any* universe satisfies `σ` if and only if `M` and `N`
are $\mathcal{L}$-isomorphic. -/
theorem IsScottSentence.realize_iff {M : Type w} [L.Structure M] {σ : L.Sentenceω}
    (hσ : IsScottSentence (L := L) M σ) {N : Type w'} [L.Structure N] [Countable N] :
    SentenceInf.Realize σ N ↔ Nonempty (M ≃[L] N) := by
  let e : N ≃ Shrink.{0} N := equivShrink.{0} N
  let _ : L.Structure (Shrink.{0} N) := e.inducedStructure
  have : Countable (Shrink.{0} N) := Countable.of_equiv N e
  let f : N ≃[L] Shrink.{0} N := e.inducedStructureEquiv
  rw [StrongHomClass.realize_sentenceInf f σ, hσ (Shrink.{0} N)]
  exact ⟨fun ⟨g⟩ ↦ ⟨f.symm.comp g⟩, fun ⟨g⟩ ↦ ⟨f.comp g⟩⟩

/-- Every countable structure satisfies each of its Scott sentences. -/
theorem IsScottSentence.realize_self {M : Type w} [L.Structure M] [Countable M] {σ : L.Sentenceω}
    (hσ : IsScottSentence (L := L) M σ) :
    SentenceInf.Realize σ M :=
  hσ.realize_iff.mpr ⟨Language.Equiv.refl L M⟩

/-- **Existence of Scott sentences over countable languages**: every countable structure over a
first-order language with countably many function and relation symbols admits an
$\mathcal{L}_{\omega_1\omega}$ Scott sentence. -/
theorem exists_isScottSentence [Countable (Σ k, L.Functions k)] [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] :
    ∃ σ : L.Sentenceω, IsScottSentence (L := L) M σ := by
  obtain ⟨σ, -, hσ⟩ := scott_isomorphism (L := L) M
  exact ⟨σ, fun N _ _ ↦ hσ N⟩

/-- Over the empty language, `⊤` is never a Scott sentence of a nontrivial structure, since the
one-element pure set `Unit` satisfies `⊤` without being isomorphic to `M`. -/
theorem not_isScottSentence_top_empty {M : Type w} [Language.empty.Structure M] [Nontrivial M] :
    ¬IsScottSentence (L := Language.empty) M ⊤ := by
  intro h
  let _ : Language.empty.Structure Unit := Language.emptyStructure
  have htop : SentenceInf.Realize (⊤ : Language.empty.Sentenceω) Unit := by
    simp [SentenceInf.realize_def, FormulaInf.realize_def]
  obtain ⟨e⟩ := (h Unit).mp htop
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact hxy (e.injective (Subsingleton.elim (e x) (e y)))

end GeneralScottSentence

end TauCeti

namespace FirstOrder.Language.Equiv

open TauCeti

variable {L : Language.{u, v}} {M : Type w} {M' : Type w'} [L.Structure M] [L.Structure M']

/-- Being a Scott sentence is invariant under $\mathcal{L}$-isomorphisms across arbitrary
universes. -/
theorem isScottSentence_iff (e : M ≃[L] M') {σ : L.Sentenceω} :
    IsScottSentence (L := L) M σ ↔ IsScottSentence (L := L) M' σ := by
  simp only [isScottSentence_def]
  refine forall_congr' fun N ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ iff_congr Iff.rfl ?_
  exact ⟨fun ⟨f⟩ ↦ ⟨f.comp e.symm⟩, fun ⟨f⟩ ↦ ⟨f.comp e⟩⟩

/-- Admitting a $\Pi_\beta$-Scott sentence is invariant under $\mathcal{L}$-isomorphisms across
arbitrary universes. -/
theorem admitsPiScottSentence_iff (e : M ≃[L] M') {β : Ordinal.{0}} :
    AdmitsPiScottSentence (L := L) M β ↔ AdmitsPiScottSentence (L := L) M' β := by
  simp only [admitsPiScottSentence_def, e.isScottSentence_iff]

/-- Admitting a $\Sigma_\beta$-Scott sentence is invariant under $\mathcal{L}$-isomorphisms across
arbitrary universes. -/
theorem admitsSigmaScottSentence_iff (e : M ≃[L] M') {β : Ordinal.{0}} :
    AdmitsSigmaScottSentence (L := L) M β ↔ AdmitsSigmaScottSentence (L := L) M' β := by
  simp only [admitsSigmaScottSentence_def, e.isScottSentence_iff]

/-- Cross-universe $\mathcal{L}$-isomorphisms preserve `piScottRank`. -/
theorem piScottRank_eq (e : M ≃[L] M') : piScottRank (L := L) M = piScottRank (L := L) M' := by
  simp only [piScottRank_def, e.admitsPiScottSentence_iff]

/-- Cross-universe $\mathcal{L}$-isomorphisms preserve `sigmaScottRank`. -/
theorem sigmaScottRank_eq (e : M ≃[L] M') :
    sigmaScottRank (L := L) M = sigmaScottRank (L := L) M' := by
  simp only [sigmaScottRank_def, e.admitsSigmaScottSentence_iff]

end FirstOrder.Language.Equiv

namespace FirstOrder.Language.LEquiv

open TauCeti

private theorem isExpansionOn_reduct_invLHom {L : Language.{u, v}} {L' : Language.{u', v'}}
    (e : L ≃ᴸ L') (M : Type w) [L.Structure M] :
    let _ := e.invLHom.reduct M; e.toLHom.IsExpansionOn M := by
  let _ : L'.Structure M := e.invLHom.reduct M
  refine ⟨fun fn x ↦ ?_, fun r x ↦ ?_⟩
  · change Structure.funMap ((e.invLHom.comp e.toLHom).onFunction fn) x = _
    rw [e.left_inv]; rfl
  · change Structure.RelMap ((e.invLHom.comp e.toLHom).onRelation r) x = _
    rw [e.left_inv]; rfl

private theorem nonempty_equiv_iff_of_isExpansionOn {L : Language.{u, v}} {L' : Language.{u', v'}}
    (e : L ≃ᴸ L') {M : Type w} {N : Type w'}
    [Language.Structure L M] [Language.Structure L' M] [e.toLHom.IsExpansionOn M]
    [Language.Structure L N] [Language.Structure L' N] [e.toLHom.IsExpansionOn N] :
    Nonempty (M ≃[L'] N) ↔ Nonempty (M ≃[L] N) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨{ toEquiv := f.toEquiv
              map_fun' := fun fn x ↦ by
                rw [← LHom.map_onFunction e.toLHom fn x,
                  ← LHom.map_onFunction e.toLHom fn (f.toFun ∘ x)]
                exact f.map_fun' (e.toLHom.onFunction fn) x
              map_rel' := fun r x ↦ by
                rw [← LHom.map_onRelation e.toLHom r (f.toFun ∘ x),
                  ← LHom.map_onRelation e.toLHom r x]
                exact f.map_rel' (e.toLHom.onRelation r) x }⟩
  · rintro ⟨f⟩
    refine ⟨{ toEquiv := f.toEquiv
              map_fun' := fun {k} fn' x ↦ by
                have hfn : e.toLHom.onFunction (e.invLHom.onFunction fn') = fn' :=
                  congr_fun (congr_fun (congr_arg LHom.onFunction e.right_inv) k) fn'
                rw [← hfn, LHom.map_onFunction e.toLHom, LHom.map_onFunction e.toLHom]
                exact f.map_fun' (e.invLHom.onFunction fn') x
              map_rel' := fun {k} r' x ↦ by
                have hr : e.toLHom.onRelation (e.invLHom.onRelation r') = r' :=
                  congr_fun (congr_fun (congr_arg LHom.onRelation e.right_inv) k) r'
                rw [← hr, LHom.map_onRelation e.toLHom, LHom.map_onRelation e.toLHom]
                exact f.map_rel' (e.invLHom.onRelation r') x }⟩

/-- **Transport of Scott sentences along a language equivalence**: translating an
$\mathcal{L}_{\omega_1\omega}$-sentence `σ` along `e : L ≃ᴸ L'` yields a Scott sentence of `M`
(viewed as an $\mathcal{L}'$-structure via `e.invLHom.reduct M`) if and only if `σ` is a Scott
sentence of `M`. -/
@[simp, grind =]
theorem isScottSentence_onBoundedFormulaInf {L : Language.{u, v}} {L' : Language.{u', v'}}
    (e : L ≃ᴸ L') {M : Type w} [L.Structure M] {σ : L.Sentenceω} :
    (let _ := e.invLHom.reduct M; IsScottSentence (L := L') M (e.toLHom.onBoundedFormulaInf σ)) ↔
      IsScottSentence (L := L) M σ := by
  dsimp only
  let _ : L'.Structure M := e.invLHom.reduct M
  have : e.toLHom.IsExpansionOn M := isExpansionOn_reduct_invLHom e M
  constructor
  · intro h N _ _
    let _ : L'.Structure N := e.invLHom.reduct N
    have : e.toLHom.IsExpansionOn N := isExpansionOn_reduct_invLHom e N
    rw [← LHom.realize_sentenceInf_onBoundedFormulaInf e.toLHom σ, h N,
      nonempty_equiv_iff_of_isExpansionOn e]
  · intro h N' _ _
    let _ : L.Structure N' := e.toLHom.reduct N'
    have : e.toLHom.IsExpansionOn N' := LHom.isExpansionOn_reduct e.toLHom N'
    rw [LHom.realize_sentenceInf_onBoundedFormulaInf e.toLHom σ, h N',
      ← nonempty_equiv_iff_of_isExpansionOn e]

end FirstOrder.Language.LEquiv

namespace TauCeti

open FirstOrder FirstOrder.Language Fin Ordinal
open scoped Ordinal

section RelationalHelpers

variable {L : Language.{u, v}} [L.IsRelational]

@[instance_reducible]
private def nullaryMatchStructure (M : Type w) [L.Structure M] (N : Type w') : L.Structure N where
  funMap f _ := isEmptyElim f
  RelMap {k} r _ :=
    match k, r with
    | 0, r => Structure.RelMap (M := M) r Fin.elim0
    | _ + 1, _ => False

private theorem sameAtomicType_elim0_nullaryMatchStructure (M : Type w) [L.Structure M]
    (N : Type w') :
    let _ := nullaryMatchStructure (L := L) M N
    SameAtomicType (L := L) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  let _ := nullaryMatchStructure (L := L) M N
  rw [sameAtomicType_iff]
  refine ⟨fun i ↦ i.elim0, fun {k} r f ↦ ?_⟩
  cases k with
  | zero =>
    change Structure.RelMap (M := M) r (Fin.elim0 ∘ f) ↔ Structure.RelMap (M := M) r Fin.elim0
    exact iff_of_eq (congrArg (Structure.RelMap (M := M) r) (Subsingleton.elim _ _))
  | succ _ => exact (f 0).elim0

/-- Every Scott sentence of a countable relational structure (including when `M` is empty) has
quantifier rank at least `1`. -/
theorem IsScottSentence.one_le_qrank {M : Type w} [L.Structure M] [Countable M] {σ : L.Sentenceω}
    (hσ : IsScottSentence (L := L) M σ) :
    1 ≤ σ.qrank := by
  by_contra hlt
  have hqr : σ.qrank ≤ (0 : Ordinal.{0}) := (Order.lt_one_iff.mp (not_le.mp hlt)).le
  have hself : σ.Realize Empty.elim (Fin.elim0 : Fin 0 → M) := by
    simpa only [SentenceInf.realize_def, FormulaInf.realize_def,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using hσ.realize_self
  have hiso : ∀ (N : Type) [Countable N], Nonempty (M ≃ N) := fun N _ ↦ by
    let _ : L.Structure N := nullaryMatchStructure (L := L) M N
    have hbf : BFEquiv (L := L) (0 : Ordinal.{0}) 0
        (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) :=
      BFEquiv.zero.mpr (sameAtomicType_elim0_nullaryMatchStructure M N)
    have hiff := hbf.realize_iff_of_qrank_le σ (by simpa using hqr) Empty.elim Empty.elim
    have hN : SentenceInf.Realize σ N := by
      simpa only [SentenceInf.realize_def, FormulaInf.realize_def,
        Subsingleton.elim (default : Fin 0 → N) Fin.elim0] using hiff.mp hself
    exact ((hσ N).mp hN).map Language.Equiv.toEquiv
  obtain ⟨e₁⟩ := hiso Unit
  obtain ⟨e₂⟩ := hiso Bool
  exact Bool.false_ne_true ((e₁.symm.trans e₂).symm.injective (Subsingleton.elim _ _))

end RelationalHelpers

section RelationalScottSentence

variable {L : Language.{u, v}} [L.IsRelational] [Countable (Σ k, L.Relations k)]
variable {M : Type w} [L.Structure M] [Countable M]

/-- The canonical Scott sentence `scottSentence M` of a countable relational structure over a
language with countably many relation symbols is a Scott sentence of `M`. -/
@[simp]
theorem isScottSentence_scottSentence :
    IsScottSentence (L := L) M (scottSentence (L := L) M) :=
  fun N _ _ ↦ realize_scottSentence_iff M N

/-- At every countable internally stabilizing ordinal `α < ω₁`, `scottSentenceAt M α` is a Scott
sentence of `M`. -/
theorem isScottSentence_scottSentenceAt {α : Ordinal.{o}} (hα : α < ω₁)
    (hs : SelfStabilizesCompletely (L := L) M α) :
    IsScottSentence (L := L) M (scottSentenceAt (L := L) M α) :=
  fun N _ _ ↦ realize_scottSentenceAt_iff M hα hs N

/-- The bare empty-tuple Scott formula of `M` at `scottHeight M` is a Scott sentence of `M`. -/
theorem isScottSentence_scottFormula_scottHeight :
    IsScottSentence (L := L) M
      (scottFormula (L := L) (Fin.elim0 : Fin 0 → M) (scottHeight (L := L) M)) := by
  intro N _ _
  rw [SentenceInf.realize_def, FormulaInf.realize_def,
    Subsingleton.elim (default : Fin 0 → N) Fin.elim0,
    realize_scottFormula_iff_bfEquiv _ _ (scottHeight_lt_omega_one (L := L) M),
    ← nonempty_equiv_iff_bfEquiv_scottHeight]

/-- For any countable ordinal `β < ω₁` in universe `0`, a countable relational structure `M` admits
a Scott sentence of quantifier rank at most `β` if and only if empty-tuple back-and-forth
equivalence at level `β` suffices to isolate `M` up to isomorphism among countable structures in
`Type`. -/
theorem exists_isScottSentence_qrank_le_iff {β : Ordinal.{0}} (hβ : β < ω₁) :
    (∃ σ : L.Sentenceω, IsScottSentence (L := L) M σ ∧ σ.qrank ≤ β) ↔
      ∀ (N : Type) [L.Structure N] [Countable N],
        BFEquiv (L := L) β 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
          Nonempty (M ≃[L] N) := by
  constructor
  · rintro ⟨σ, hσ, hqr⟩ N _ _ hbf
    exact (hσ N).mp
      (((bfEquiv_elim0_iff_forall_sentence_qrank_le_uzero hβ).mp hbf σ hqr).mp hσ.realize_self)
  · intro h
    refine ⟨scottFormula (L := L) (Fin.elim0 : Fin 0 → M) β, fun N _ _ ↦ ?_,
      qrank_scottFormula_le (Fin.elim0 : Fin 0 → M) β⟩
    rw [SentenceInf.realize_def, FormulaInf.realize_def,
      Subsingleton.elim (default : Fin 0 → N) Fin.elim0,
      realize_scottFormula_iff_bfEquiv _ _ hβ]
    refine ⟨h N, fun ⟨e⟩ ↦ ?_⟩
    simpa only [Subsingleton.elim (e ∘ Fin.elim0) Fin.elim0] using e.bfEquiv β Fin.elim0

end RelationalScottSentence

section Witnesses

/-- Nontrivial positive witness for `IsScottSentence`: `Bool` in the empty language admits a Scott
sentence. -/
theorem exists_nontrivial_isScottSentence :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (M : Type) (_ : L.Structure M)
      (_ : Countable M) (_ : Nontrivial M) (σ : L.Sentenceω), IsScottSentence (L := L) M σ := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  exact ⟨Language.empty, inferInstance, Bool, inferInstance, inferInstance, inferInstance,
    scottSentence (L := Language.empty) Bool,
    isScottSentence_scottSentence (L := Language.empty) (M := Bool)⟩

/-- Nontrivial negative witness for `IsScottSentence`: `⊤` is not a Scott sentence of `Bool` in the
empty language. -/
theorem exists_nontrivial_not_isScottSentence :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (M : Type) (_ : L.Structure M)
      (_ : Countable M) (_ : Nontrivial M) (σ : L.Sentenceω), ¬IsScottSentence (L := L) M σ := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  exact ⟨Language.empty, inferInstance, Bool, inferInstance, inferInstance, inferInstance, ⊤,
    not_isScottSentence_top_empty (M := Bool)⟩

end Witnesses

section RankBounds

variable {L : Language.{u, v}} [L.IsRelational] [Countable (Σ k, L.Relations k)]
variable {M : Type w} [L.Structure M] [Countable M]

private theorem exists_uzero_of_lt_omega_one {γ : Ordinal.{w}} (hγ : γ < ω₁) :
    ∃ γ₀ : Ordinal.{0}, γ₀ < ω₁ ∧ Ordinal.lift.{w} γ₀ = γ := by
  have hlift : Ordinal.lift.{w} (ω₁ : Ordinal.{0}) = ω₁ := by simp
  exact Ordinal.lt_lift_iff.mp (hlift ▸ hγ)

private theorem exists_admitsPiScottSentence_lt_omega_one :
    ∃ β : Ordinal.{0}, β < ω₁ ∧ Ordinal.lift.{w} β = 1 + 2 * scottHeight (L := L) M ∧
      AdmitsPiScottSentence (L := L) M β := by
  obtain ⟨h₀, hh₀, hlift⟩ := exists_uzero_of_lt_omega_one (scottHeight_lt_omega_one (L := L) M)
  let β : Ordinal.{0} := 1 + 2 * h₀
  have hβ_lt : β < ω₁ := by
    have h1 : (1 : Ordinal.{0}) < ω₁ := Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
    have h2 : (2 : Ordinal.{0}) < ω₁ :=
      (Ordinal.natCast_lt_omega0 2).trans Ordinal.omega0_lt_omega_one
    exact Ordinal.isPrincipal_add_omega 1 h1 (Ordinal.isPrincipal_mul_omega 1 h2 hh₀)
  have hβ_lift : Ordinal.lift.{w} β = 1 + 2 * scottHeight (L := L) M := by simp [β, hlift]
  have hpi : (scottFormula (L := L) (Fin.elim0 : Fin 0 → M)
      (scottHeight (L := L) M)).IsInfPi β := by
    have hpi_w := isInfPi_scottFormula (L := L) (Fin.elim0 : Fin 0 → M) (scottHeight (L := L) M)
    rwa [← hβ_lift, BoundedFormulaInf.isInfPi_def,
      BoundedFormulaInf.infHierarchySigned_lift] at hpi_w
  exact ⟨β, hβ_lt, hβ_lift, _, isScottSentence_scottFormula_scottHeight, hpi⟩

/-- Every countable relational structure over a language with countably many relation symbols
attains its parameterless $\Pi$-Scott rank: `M` admits a $\Pi_{\mathrm{SR}_\Pi(M)}$-Scott
sentence. -/
@[simp]
theorem admitsPiScottSentence_piScottRank :
    AdmitsPiScottSentence (L := L) M (piScottRank (L := L) M) := by
  obtain ⟨β, -, -, hβ⟩ := exists_admitsPiScottSentence_lt_omega_one (L := L) (M := M)
  exact csInf_mem (s := {γ : Ordinal.{0} | AdmitsPiScottSentence (L := L) M γ}) ⟨β, hβ⟩

/-- For any ordinal `β : Ordinal.{0}`, `piScottRank M ≤ β` holds if and only if `M` admits a
$\Pi_\beta$-Scott sentence. -/
theorem piScottRank_le_iff {β : Ordinal.{0}} :
    piScottRank (L := L) M ≤ β ↔ AdmitsPiScottSentence (L := L) M β :=
  ⟨fun h ↦ admitsPiScottSentence_piScottRank.mono h, piScottRank_le⟩

/-- For any countable relational structure over a countable relation language,
`piScottRank M < ω₁`. -/
theorem piScottRank_lt_omega_one : piScottRank (L := L) M < ω₁ := by
  obtain ⟨β, hβ_lt, -, hβ⟩ := exists_admitsPiScottSentence_lt_omega_one (L := L) (M := M)
  exact (piScottRank_le hβ).trans_lt hβ_lt

/-- Every countable relational structure over a language with countably many relation symbols
attains its parameterless $\Sigma$-Scott rank: `M` admits a $\Sigma_{\mathrm{SR}_\Sigma(M)}$-Scott
sentence. -/
@[simp]
theorem admitsSigmaScottSentence_sigmaScottRank :
    AdmitsSigmaScottSentence (L := L) M (sigmaScottRank (L := L) M) :=
  csInf_mem (s := {γ : Ordinal.{0} | AdmitsSigmaScottSentence (L := L) M γ})
    ⟨piScottRank (L := L) M + 1,
      admitsPiScottSentence_piScottRank.admitsSigmaScottSentence_of_lt (lt_add_one _)⟩

/-- For any ordinal `β : Ordinal.{0}`, `sigmaScottRank M ≤ β` holds if and only if `M` admits a
$\Sigma_\beta$-Scott sentence. -/
theorem sigmaScottRank_le_iff {β : Ordinal.{0}} :
    sigmaScottRank (L := L) M ≤ β ↔ AdmitsSigmaScottSentence (L := L) M β :=
  ⟨fun h ↦ admitsSigmaScottSentence_sigmaScottRank.mono h, sigmaScottRank_le⟩

/-- Adjacent-level upper bound: $\mathrm{SR}_\Sigma(M) \le \mathrm{SR}_\Pi(M) + 1$. -/
theorem sigmaScottRank_le_piScottRank_add_one :
    sigmaScottRank (L := L) M ≤ piScottRank (L := L) M + 1 :=
  sigmaScottRank_le
    (admitsPiScottSentence_piScottRank.admitsSigmaScottSentence_of_lt (lt_add_one _))

/-- Adjacent-level upper bound: $\mathrm{SR}_\Pi(M) \le \mathrm{SR}_\Sigma(M) + 1$. -/
theorem piScottRank_le_sigmaScottRank_add_one :
    piScottRank (L := L) M ≤ sigmaScottRank (L := L) M + 1 :=
  piScottRank_le
    (admitsSigmaScottSentence_sigmaScottRank.admitsPiScottSentence_of_lt (lt_add_one _))

/-- For any countable relational structure over a countable relation language,
`sigmaScottRank M < ω₁`. -/
theorem sigmaScottRank_lt_omega_one : sigmaScottRank (L := L) M < ω₁ :=
  sigmaScottRank_le_piScottRank_add_one.trans_lt
    ((Cardinal.isSuccLimit_omega 1).add_one_lt piScottRank_lt_omega_one)

/-- Lifted upper bound on $\mathrm{SR}_\Pi(M)$ in terms of `selfStabilizationOrdinal M`:
$\mathrm{SR}_\Pi(M) \le 1 + 2 \cdot (\alpha_{\mathrm{stab}}(M) + 1)$. -/
theorem lift_piScottRank_le_one_add_two_mul_selfStabilizationOrdinal_add_one :
    Ordinal.lift.{w} (piScottRank (L := L) M) ≤
      1 + 2 * (selfStabilizationOrdinal (L := L) M + 1) := by
  obtain ⟨s₀, -, hlift⟩ :=
    exists_uzero_of_lt_omega_one (selfStabilizationOrdinal_lt_omega_one (L := L) M)
  let β : Ordinal.{0} := 1 + 2 * (s₀ + 1)
  have hβ_lift : Ordinal.lift.{w} β = 1 + 2 * (selfStabilizationOrdinal (L := L) M + 1) := by
    simp [β, hlift]
  have hpi : (scottSentence (L := L) M).IsInfPi β := by
    have hpi_w := isInfPi_scottSentence (L := L) M
    rwa [← hβ_lift, BoundedFormulaInf.isInfPi_def,
      BoundedFormulaInf.infHierarchySigned_lift] at hpi_w
  rw [← hβ_lift, Ordinal.lift_le]
  exact piScottRank_le ⟨scottSentence (L := L) M, isScottSentence_scottSentence, hpi⟩

/-- Lifted upper bound on $\mathrm{SR}_\Pi(M)$ in terms of `scottHeight M`:
$\mathrm{SR}_\Pi(M) \le 1 + 2 \cdot \mathrm{sh}(M)$. -/
theorem lift_piScottRank_le_one_add_two_mul_scottHeight :
    Ordinal.lift.{w} (piScottRank (L := L) M) ≤ 1 + 2 * scottHeight (L := L) M := by
  obtain ⟨β, -, hβ_lift, hβ⟩ := exists_admitsPiScottSentence_lt_omega_one (L := L) (M := M)
  rw [← hβ_lift, Ordinal.lift_le]
  exact piScottRank_le hβ

/-- Whenever the external Scott height `scottHeight M` is a limit ordinal, the lifted parameterless
$\Pi$-Scott rank satisfies $\mathrm{SR}_\Pi(M) \le \mathrm{sh}(M)$. -/
theorem lift_piScottRank_le_scottHeight_of_isSuccLimit
    (hlim : Order.IsSuccLimit (scottHeight (L := L) M)) :
    Ordinal.lift.{w} (piScottRank (L := L) M) ≤ scottHeight (L := L) M :=
  (Ordinal.one_add_two_mul_of_isSuccLimit hlim) ▸ lift_piScottRank_le_one_add_two_mul_scottHeight

end RankBounds

section LowerBounds

variable {L : Language.{u, v}} [L.IsRelational] [Countable (Σ k, L.Relations k)]
variable {M : Type w} [L.Structure M]

/-- Universal lower bound: every countable relational structure (including when `M` is empty) has
parameterless $\Pi$-Scott rank at least `1`. -/
theorem one_le_piScottRank [Countable M] : 1 ≤ piScottRank (L := L) M := by
  by_contra hlt
  have h0 : piScottRank (L := L) M = 0 := Order.lt_one_iff.mp (not_le.mp hlt)
  obtain ⟨σ, hσ, hpi⟩ := admitsPiScottSentence_piScottRank (L := L) (M := M)
  rw [h0] at hpi
  have hqr0 : σ.qrank = 0 := BoundedFormulaInf.qrank_eq_zero_of_infHierarchySigned_zero hpi
  have h1 := hσ.one_le_qrank
  rw [hqr0] at h1
  exact not_le_of_gt (zero_lt_one (α := Ordinal.{0})) h1

/-- Every empty relational structure over a language with countably many relation symbols has
parameterless $\Pi$-Scott rank equal to `1`. -/
@[simp, grind =]
theorem piScottRank_eq_one_of_isEmpty [IsEmpty M] : piScottRank (L := L) M = 1 := by
  apply le_antisymm _ one_le_piScottRank
  let σ : L.Sentenceω :=
    atomicDiagram (L := L) (Fin.elim0 : Fin 0 → M) ⊓ (⊥ : L.BoundedFormulaω Empty 1).all
  refine piScottRank_le ⟨σ, fun N _ _ ↦ ?_, ?_⟩
  · simp only [σ, SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_inf,
      Subsingleton.elim (default : Fin 0 → N) Fin.elim0, realize_atomicDiagram_iff_sameAtomicType,
      BoundedFormulaInf.realize_all, BoundedFormulaInf.realize_bot]
    refine ⟨fun ⟨hsame, hemp⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
    · have : IsEmpty N := ⟨hemp⟩
      let eqv : M ≃ N := _root_.Equiv.equivOfIsEmpty M N
      refine ⟨{ toEquiv := eqv
                map_fun' := fun f _ ↦ isEmptyElim f
                map_rel' := fun {k} r x ↦ ?_ }⟩
      cases k with
      | zero =>
        simpa only [Subsingleton.elim (Fin.elim0 ∘ Fin.elim0 : Fin 0 → M) x,
          Subsingleton.elim (Fin.elim0 ∘ Fin.elim0 : Fin 0 → N) (eqv.toFun ∘ x)] using
          (hsame.rel_iff r Fin.elim0).symm
      | succ _ => exact isEmptyElim (x 0)
    · refine ⟨?_, fun y ↦ isEmptyElim (e.symm y)⟩
      simpa only [Subsingleton.elim (e ∘ Fin.elim0) Fin.elim0] using
        (e.bfEquiv (0 : Ordinal.{0}) Fin.elim0).sameAtomicType
  · rw [BoundedFormulaInf.isInfPi_def, BoundedFormulaInf.infHierarchySigned_inf]
    exact ⟨isInfPi_atomicDiagram (Fin.elim0 : Fin 0 → M),
      (BoundedFormulaInf.infHierarchySigned_all_true 1 _).mpr
        ⟨le_rfl, BoundedFormulaInf.infHierarchySigned_bot true 1⟩⟩

/-- Every nonempty countable relational structure over a language with countably many relation
symbols has parameterless $\Pi$-Scott rank at least `2`. -/
theorem two_le_piScottRank_of_nonempty [Countable M] [Nonempty M] :
    2 ≤ piScottRank (L := L) M := by
  by_contra hlt
  have hsucc : (2 : Ordinal.{0}) = Order.succ 1 := by
    rw [Order.succ_eq_add_one, one_add_one_eq_two]
  have hle1 : piScottRank (L := L) M ≤ 1 := Order.le_of_lt_succ (hsucc ▸ not_le.mp hlt)
  obtain ⟨σ, hσ, hpi1⟩ := piScottRank_le_iff.mp hle1
  let _ : L.Structure Empty := nullaryMatchStructure (L := L) M Empty
  let emb : Empty ↪[L] M :=
    { toFun := Empty.elim
      inj' := fun x ↦ x.elim
      map_fun' := fun f ↦ isEmptyElim f
      map_rel' := fun {k} r x ↦ by
        cases k with
        | zero =>
          change Structure.RelMap (M := M) r (Empty.elim ∘ x) ↔
            Structure.RelMap (M := M) r Fin.elim0
          exact iff_of_eq (congrArg (Structure.RelMap (M := M) r) (Subsingleton.elim _ _))
        | succ _ => exact (x 0).elim }
  have hEmpty : SentenceInf.Realize σ Empty :=
    hpi1.isUniversal_one.realize_sentence_of_embedding emb hσ.realize_self
  obtain ⟨e⟩ := (hσ Empty).mp hEmpty
  obtain ⟨m₀⟩ := ‹Nonempty M›
  exact (e m₀).elim

/-- A countable relational structure over a language with countably many relation symbols has
parameterless $\Pi$-Scott rank equal to `1` if and only if its carrier is empty. -/
theorem piScottRank_eq_one_iff_isEmpty [Countable M] :
    piScottRank (L := L) M = 1 ↔ IsEmpty M := by
  refine ⟨fun h ↦ ?_, fun h ↦ @piScottRank_eq_one_of_isEmpty L _ _ M _ h⟩
  by_contra hne
  rw [not_isEmpty_iff] at hne
  exact (h ▸ two_le_piScottRank_of_nonempty (L := L) (M := M)).not_gt one_lt_two

/-- Every countably infinite relational structure over a language with countably many relation
symbols has parameterless $\Sigma$-Scott rank at least `3`. -/
theorem three_le_sigmaScottRank_of_infinite [Countable M] [Infinite M] :
    3 ≤ sigmaScottRank (L := L) M := by
  by_contra hlt
  have hsucc : (3 : Ordinal.{0}) = Order.succ 2 := by
    rw [Order.succ_eq_add_one]
    norm_cast
  have hle2 : sigmaScottRank (L := L) M ≤ 2 := Order.le_of_lt_succ (hsucc ▸ not_le.mp hlt)
  obtain ⟨σ, hσ, hsig2⟩ := sigmaScottRank_le_iff.mp hle2
  obtain ⟨N, instN, hfinN, -, hrealN⟩ :=
    Language.exists_finite_structure_realize_of_isInfSigma_two hsig2 hσ.realize_self
  let _ : L.Structure N := instN
  have : Countable N := Finite.to_countable
  obtain ⟨e⟩ := hσ.realize_iff.mp hrealN
  have : Finite M := Finite.of_equiv N e.toEquiv.symm
  exact not_finite M

/-- Universal lower bound on $\mathrm{SR}_\Sigma$: every countable relational structure (finite,
infinite, or empty) over a language with countably many relation symbols satisfies
`2 ≤ sigmaScottRank M`. -/
theorem two_le_sigmaScottRank [Countable M] : 2 ≤ sigmaScottRank (L := L) M := by
  by_cases hinf : Infinite M
  · have h23 : (2 : Ordinal.{0}) ≤ 3 := by norm_cast
    exact h23.trans (three_le_sigmaScottRank_of_infinite (L := L) (M := M))
  · rw [not_infinite_iff_finite] at hinf
    by_contra hlt
    have hsucc : (2 : Ordinal.{0}) = Order.succ 1 := by
      rw [Order.succ_eq_add_one, one_add_one_eq_two]
    have hle1 : sigmaScottRank (L := L) M ≤ 1 := Order.le_of_lt_succ (hsucc ▸ not_le.mp hlt)
    obtain ⟨σ, hσ, hsig1⟩ := sigmaScottRank_le_iff.mp hle1
    have hexist : σ.IsExistential := hsig1.isExistential_one
    by_cases hne : Nonempty M
    · obtain ⟨m₀⟩ := hne
      let ret : Option M → M := fun o ↦ o.getD m₀
      let _ : L.Structure (Option M) :=
        { funMap := fun f _ ↦ isEmptyElim f
          RelMap := fun r xs ↦ Structure.RelMap (M := M) r (ret ∘ xs) }
      let emb : M ↪[L] Option M :=
        { toFun := some
          inj' := Option.some_injective M
          map_fun' := fun f ↦ isEmptyElim f
          map_rel' := fun _ _ ↦ Iff.rfl }
      have hOpt : SentenceInf.Realize σ (Option M) :=
        hexist.realize_sentence_embedding emb hσ.realize_self
      obtain ⟨e⟩ := hσ.realize_iff.mp hOpt
      let _ := Fintype.ofFinite M
      have hcard := Fintype.card_congr e.toEquiv
      rw [Fintype.card_option] at hcard
      exact (Nat.lt_succ_self (Fintype.card M)).ne hcard
    · rw [not_nonempty_iff] at hne
      let _ : L.Structure Unit := nullaryMatchStructure (L := L) M Unit
      let emb : M ↪[L] Unit :=
        { toFun := isEmptyElim
          inj' := fun x ↦ isEmptyElim x
          map_fun' := fun f ↦ isEmptyElim f
          map_rel' := fun {k} r x ↦ by
            cases k with
            | zero =>
              change Structure.RelMap (M := M) r Fin.elim0 ↔ Structure.RelMap (M := M) r x
              exact iff_of_eq (congrArg (Structure.RelMap (M := M) r) (Subsingleton.elim _ _))
            | succ _ => exact isEmptyElim (x 0) }
      have hUnit : SentenceInf.Realize σ Unit :=
        hexist.realize_sentence_embedding emb hσ.realize_self
      obtain ⟨e⟩ := (hσ Unit).mp hUnit
      exact isEmptyElim (e.symm ())

/-- Reduction principle for countably infinite structures admitting a $\Pi^{\mathrm{inf}}_2$ Scott
sentence: any such structure has exact complexity `piScottRank M = 2` and
`sigmaScottRank M = 3`. -/
theorem piScottRank_eq_two_and_sigmaScottRank_eq_three_of_infinite [Countable M] [Infinite M]
    (h : AdmitsPiScottSentence (L := L) M 2) :
    piScottRank (L := L) M = 2 ∧ sigmaScottRank (L := L) M = 3 := by
  have hpi : piScottRank (L := L) M = 2 :=
    le_antisymm (piScottRank_le h) two_le_piScottRank_of_nonempty
  refine ⟨hpi, le_antisymm ?_ three_le_sigmaScottRank_of_infinite⟩
  calc sigmaScottRank (L := L) M ≤ piScottRank (L := L) M + 1 :=
        sigmaScottRank_le_piScottRank_add_one
    _ = 2 + 1 := by rw [hpi]
    _ = 3 := by norm_cast

end LowerBounds

section ComplexityWitnesses

/-- Nontrivial positive witness for `AdmitsPiScottSentence`: `Bool` in the empty language admits a
$\Pi_\beta$-Scott sentence at `piScottRank Bool`. -/
theorem exists_nontrivial_admitsPiScottSentence :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (M : Type) (_ : L.Structure M)
      (_ : Countable M) (_ : Nontrivial M) (β : Ordinal.{0}),
      AdmitsPiScottSentence (L := L) M β := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  exact ⟨Language.empty, inferInstance, Bool, inferInstance, inferInstance, inferInstance,
    piScottRank (L := Language.empty) Bool,
    admitsPiScottSentence_piScottRank (L := Language.empty) (M := Bool)⟩

/-- Nontrivial negative witness for `AdmitsPiScottSentence`: `Bool` in the empty language does not
admit a $\Pi_1$-Scott sentence. -/
theorem exists_nontrivial_not_admitsPiScottSentence :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (M : Type) (_ : L.Structure M)
      (_ : Countable M) (_ : Nontrivial M) (β : Ordinal.{0}),
      ¬AdmitsPiScottSentence (L := L) M β := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  refine ⟨Language.empty, inferInstance, Bool, inferInstance, inferInstance, inferInstance, 1,
    fun h ↦ ?_⟩
  exact (two_le_piScottRank_of_nonempty (L := Language.empty) (M := Bool)).not_gt
    ((piScottRank_le h).trans_lt one_lt_two)

/-- Nontrivial positive witness for `AdmitsSigmaScottSentence`: `Bool` in the empty language admits
a $\Sigma_\beta$-Scott sentence at `sigmaScottRank Bool`. -/
theorem exists_nontrivial_admitsSigmaScottSentence :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (M : Type) (_ : L.Structure M)
      (_ : Countable M) (_ : Nontrivial M) (β : Ordinal.{0}),
      AdmitsSigmaScottSentence (L := L) M β := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  exact ⟨Language.empty, inferInstance, Bool, inferInstance, inferInstance, inferInstance,
    sigmaScottRank (L := Language.empty) Bool,
    admitsSigmaScottSentence_sigmaScottRank (L := Language.empty) (M := Bool)⟩

/-- Nontrivial negative witness for `AdmitsSigmaScottSentence`: `Bool` in the empty language does
not admit a $\Sigma_1$-Scott sentence. -/
theorem exists_nontrivial_not_admitsSigmaScottSentence :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (M : Type) (_ : L.Structure M)
      (_ : Countable M) (_ : Nontrivial M) (β : Ordinal.{0}),
      ¬AdmitsSigmaScottSentence (L := L) M β := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  refine ⟨Language.empty, inferInstance, Bool, inferInstance, inferInstance, inferInstance, 1,
    fun h ↦ ?_⟩
  exact (two_le_sigmaScottRank (L := Language.empty) (M := Bool)).not_gt
    ((sigmaScottRank_le h).trans_lt one_lt_two)

end ComplexityWitnesses

end TauCeti
