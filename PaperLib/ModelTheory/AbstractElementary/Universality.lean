module

public import PaperLib.ModelTheory.Stability.Categoricity.Defs
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.ElementarySubstructures

import Mathlib.ModelTheory.Skolem
import TauCeti.ModelTheory.Substructures
import TauCeti.ModelTheory.Substructures.Cardinality

/-!
# Abstract Classes of Structures, Upward Preservation, and the Universality Spectrum

This module formalizes isomorphism-closed abstract classes of first-order structures equipped with
a strong embedding relation (`PaperLib.FirstOrder.Language.StructureClass`), Abstract Elementary
Classes (`PaperLib.FirstOrder.Language.StructureClass.IsAEC`), upward-preserved semantic predicates
and formulas, and Shelah's joint universality numbers and universality spectrum across arbitrary
universes:

1. **Abstract Structure Classes and AECs**: `StructureClass`, strong substructures (`StrongSub`,
   `isStrongEmb_iff_strongSub_range`), coherence (`HasCoherence`), Tarski–Vaught chain unions and
   smoothness (`HasChainUnion`), downward Löwenheim–Skolem–Tarski numbers (`HasLSNumber`), and full
   AECs (`IsAEC`), with canonical constructors `ofTheoryElem`, `ofTheorySub`, `ofTheory`, `ofPred`
   and AEC proofs `isAEC_ofTheoryElem` and `isAEC_ofTheorySub`.
2. **Joint Universality and the Universality Spectrum**: `IsJointlyUniversalPair`,
   `HasJointlyUniversalPair`, `HasUniversalPair`, `univNumberPair`, `univNumber`, and
   `univSpectrum`, including monotonicity, minimum attainment
   (`hasJointlyUniversalPair_univNumberPair`), automatic existence under inclusion
   (`exists_hasJointlyUniversalPair_of_subset`), and lower-bound
   and non-universality criteria (`le_univNumberPair_of_forall_lt_not`,
   `not_hasUniversalPair_of_one_lt_univNumberPair`, `not_mem_univSpectrum_of_one_lt_univNumber`).
3. **Upward-Preserved Predicates and Formulas**: `IsUpwardPreserved`, `IsUpwardPreservedPair`, and
   `IsUpwardPreservedFormula`, positive Boolean/infinitary closure, preservation of quantifier-free
   and existential formulas in every `StructureClass`, preservation of all first-order formulas in
   `ofTheoryElem T`, and failure for universal formulas in `ofTheorySub ∅`.
4. **Concrete Spectral Witnesses**: `univNumber (ofTheorySub ∅) λ λ = 1` over `Language.empty`, and
   `¬ HasUniversalPair ... λ λ` with `univNumber (ofTheoryElem ∅) λ λ = 2` over
   `Theory.propFlagLanguage` for every infinite cardinal $\lambda$.

## Main declarations

- `PaperLib.FirstOrder.Language.StructureClass`,
  `PaperLib.FirstOrder.Language.StructureClass.StrongSub`,
  `PaperLib.FirstOrder.Language.StructureClass.isStrongEmb_iff_strongSub_range`,
  `PaperLib.FirstOrder.Language.StructureClass.HasCoherence`,
  `PaperLib.FirstOrder.Language.StructureClass.HasChainUnion`,
  `PaperLib.FirstOrder.Language.StructureClass.HasLSNumber`,
  `PaperLib.FirstOrder.Language.StructureClass.IsAEC`
- `PaperLib.FirstOrder.Language.StructureClass.ofTheoryElem`,
  `PaperLib.FirstOrder.Language.StructureClass.ofTheorySub`,
  `PaperLib.FirstOrder.Language.StructureClass.ofTheory`,
  `PaperLib.FirstOrder.Language.StructureClass.ofPred`,
  `PaperLib.FirstOrder.Language.StructureClass.isAEC_ofTheoryElem`,
  `PaperLib.FirstOrder.Language.StructureClass.isAEC_ofTheorySub`
- `PaperLib.FirstOrder.Language.StructureClass.IsJointlyUniversalPair`,
  `PaperLib.FirstOrder.Language.StructureClass.HasJointlyUniversalPair`,
  `PaperLib.FirstOrder.Language.StructureClass.HasUniversalPair`,
  `PaperLib.FirstOrder.Language.StructureClass.hasUniversalPair_iff`,
  `PaperLib.FirstOrder.Language.StructureClass.univNumberPair`,
  `PaperLib.FirstOrder.Language.StructureClass.univNumber`,
  `PaperLib.FirstOrder.Language.StructureClass.univSpectrum`,
  `PaperLib.FirstOrder.Language.StructureClass.exists_hasJointlyUniversalPair_of_subset`,
  `PaperLib.FirstOrder.Language.StructureClass.le_univNumberPair_of_forall_lt_not`
- `PaperLib.FirstOrder.Language.StructureClass.IsUpwardPreserved`,
  `PaperLib.FirstOrder.Language.StructureClass.IsUpwardPreservedPair`,
  `PaperLib.FirstOrder.Language.StructureClass.IsUpwardPreservedFormula`,
  `PaperLib.FirstOrder.Language.StructureClass.isUpwardPreservedFormula_of_isQF`,
  `PaperLib.FirstOrder.Language.StructureClass.isUpwardPreservedFormula_of_isExistential`,
  `PaperLib.FirstOrder.Language.StructureClass.isUpwardPreservedFormula_ofTheoryElem`
- `PaperLib.FirstOrder.Language.StructureClass.mem_univSpectrum_ofTheorySub_empty`,
  `PaperLib.FirstOrder.Language.StructureClass.univNumber_ofTheorySub_empty_eq_one`,
  `PaperLib.FirstOrder.Language.StructureClass.not_hasUniversalPair_ofTheoryElem_propFlag`,
  `PaperLib.FirstOrder.Language.StructureClass.univNumber_ofTheoryElem_propFlag_eq_two`
-/

public section

open Cardinal FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### Abstract Classes of Structures and Abstract Elementary Classes -/

section StructureClasses

universe u v w

/-- An isomorphism-closed abstract class $\mathfrak{k} = (K_{\mathfrak{k}}, \le_{\mathfrak{k}})$ of
$\mathcal{L}$-structures in universe $w'$, equipped with a composable strong embedding relation
containing all $\mathcal{L}$-isomorphisms on members of $K_{\mathfrak{k}}$. -/
structure StructureClass.{u', v', w'} (L : Language.{u', v'}) : Type (max u' v' (w' + 1)) where
  /-- Set of $\mathcal{L}$-structures $(M, \mathcal{S}) \in K_{\mathfrak{k}}$ in universe
  $w'$. -/
  memSet : Set (Σ M : Type w', L.Structure M)
  /-- Set of $\mathfrak{k}$-strong $\mathcal{L}$-embeddings
  $(M, N, \mathcal{S}_M, \mathcal{S}_N, f)$ in universe $w'$. -/
  strongEmbSet : Set (Σ (M N : Type w') (_ : L.Structure M) (_ : L.Structure N), M ↪[L] N)
  /-- Closure of $K_{\mathfrak{k}}$ under $\mathcal{L}$-isomorphisms. -/
  mem_of_equiv : ∀ {M N : Type w'} [sM : L.Structure M] [sN : L.Structure N],
    ⟨M, sM⟩ ∈ memSet → (M ≃[L] N) → ⟨N, sN⟩ ∈ memSet
  /-- Every $\mathcal{L}$-isomorphism out of a member of $K_{\mathfrak{k}}$ is a strong
  $\mathcal{L}$-embedding. -/
  isStrongEmb_equiv : ∀ {M N : Type w'} [sM : L.Structure M] [sN : L.Structure N],
    ⟨M, sM⟩ ∈ memSet → (e : M ≃[L] N) → ⟨M, N, sM, sN, e.toEmbedding⟩ ∈ strongEmbSet
  /-- Closure of strong $\mathcal{L}$-embeddings under composition across members of
  $K_{\mathfrak{k}}$. -/
  isStrongEmb_comp : ∀ {M N P : Type w'} [sM : L.Structure M] [sN : L.Structure N]
    [sP : L.Structure P] {f : M ↪[L] N} {g : N ↪[L] P},
    ⟨M, sM⟩ ∈ memSet → ⟨N, sN⟩ ∈ memSet → ⟨P, sP⟩ ∈ memSet →
    ⟨M, N, sM, sN, f⟩ ∈ strongEmbSet → ⟨N, P, sN, sP, g⟩ ∈ strongEmbSet →
    ⟨M, P, sM, sP, g.comp f⟩ ∈ strongEmbSet

namespace StructureClass

variable {L : Language.{u, v}}

/-- Membership predicate $M \in K_{\mathfrak{k}}$ on $\mathcal{L}$-structures in universe $w$. -/
@[expose]
def Mem (𝔨 : StructureClass.{u, v, w} L) (M : Type w) [s : L.Structure M] : Prop :=
  ⟨M, s⟩ ∈ 𝔨.memSet

/-- Definitional unfolding of `StructureClass.Mem`. -/
theorem mem_def (𝔨 : StructureClass.{u, v, w} L) (M : Type w) [s : L.Structure M] :
    𝔨.Mem M = (⟨M, s⟩ ∈ 𝔨.memSet) := by exact rfl

/-- Strong $\mathcal{L}$-embedding predicate ($\le_{\mathfrak{k}}$-embedding) between
$\mathcal{L}$-structures in universe $w$. -/
@[expose]
def IsStrongEmb (𝔨 : StructureClass.{u, v, w} L) {M N : Type w}
    [sM : L.Structure M] [sN : L.Structure N] (f : M ↪[L] N) : Prop :=
  ⟨M, N, sM, sN, f⟩ ∈ 𝔨.strongEmbSet

/-- Definitional unfolding of `StructureClass.IsStrongEmb`. -/
theorem isStrongEmb_def (𝔨 : StructureClass.{u, v, w} L) {M N : Type w}
    [sM : L.Structure M] [sN : L.Structure N] (f : M ↪[L] N) :
    𝔨.IsStrongEmb f = (⟨M, N, sM, sN, f⟩ ∈ 𝔨.strongEmbSet) := by exact rfl

/-- Extensionality for `StructureClass`: two structure classes coincide when they have the same
member structures and the same strong $\mathcal{L}$-embeddings. -/
@[ext]
theorem ext {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    (hMem : ∀ (M : Type w) [L.Structure M], 𝔨₁.Mem M ↔ 𝔨₂.Mem M)
    (hEmb : ∀ {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪[L] N),
      𝔨₁.IsStrongEmb f ↔ 𝔨₂.IsStrongEmb f) :
    𝔨₁ = 𝔨₂ := by
  cases 𝔨₁; cases 𝔨₂; congr
  · ext ⟨M, _⟩; exact @hMem M _
  · ext ⟨M, N, _, _, f⟩; exact @hEmb M N _ _ f

/-- Membership in a `StructureClass` is invariant under $\mathcal{L}$-isomorphisms. -/
theorem mem_iff_of_equiv (𝔨 : StructureClass.{u, v, w} L) {M N : Type w}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    𝔨.Mem M ↔ 𝔨.Mem N :=
  ⟨fun hM ↦ 𝔨.mem_of_equiv hM e, fun hN ↦ 𝔨.mem_of_equiv hN e.symm⟩

/-- The identity embedding on any member of $\mathfrak{k}$ is $\mathfrak{k}$-strong. -/
theorem isStrongEmb_refl (𝔨 : StructureClass.{u, v, w} L) {M : Type w} [L.Structure M]
    (hM : 𝔨.Mem M) :
    𝔨.IsStrongEmb (Embedding.refl L M) :=
  𝔨.isStrongEmb_equiv hM (Language.Equiv.refl L M)

/-- A substructure $S \subseteq N$ is a $\mathfrak{k}$-strong substructure
($S \le_{\mathfrak{k}} N$) when $S \in K_{\mathfrak{k}}$ and $S \hookrightarrow N$ is
$\mathfrak{k}$-strong. -/
@[expose]
def StrongSub (𝔨 : StructureClass.{u, v, w} L) {N : Type w} [L.Structure N]
    (S : L.Substructure N) : Prop :=
  𝔨.Mem S ∧ 𝔨.IsStrongEmb S.subtype

/-- Definitional unfolding of `StructureClass.StrongSub`. -/
theorem strongSub_def (𝔨 : StructureClass.{u, v, w} L) {N : Type w} [L.Structure N]
    (S : L.Substructure N) :
    𝔨.StrongSub S = (𝔨.Mem S ∧ 𝔨.IsStrongEmb S.subtype) := by exact rfl

@[grind =]
theorem strongSub_iff (𝔨 : StructureClass.{u, v, w} L) {N : Type w} [L.Structure N]
    (S : L.Substructure N) :
    𝔨.StrongSub S ↔ 𝔨.Mem S ∧ 𝔨.IsStrongEmb S.subtype := Iff.rfl

/-- Every $\mathfrak{k}$-strong substructure belongs to $\mathfrak{k}$. -/
theorem StrongSub.mem {𝔨 : StructureClass.{u, v, w} L} {N : Type w} [L.Structure N]
    {S : L.Substructure N} (hS : 𝔨.StrongSub S) : 𝔨.Mem S := hS.1

/-- The subtype inclusion of a $\mathfrak{k}$-strong substructure is $\mathfrak{k}$-strong. -/
theorem StrongSub.isStrongEmb {𝔨 : StructureClass.{u, v, w} L} {N : Type w} [L.Structure N]
    {S : L.Substructure N} (hS : 𝔨.StrongSub S) : 𝔨.IsStrongEmb S.subtype := hS.2

/-- For every $N \in K_{\mathfrak{k}}$, the top substructure $\top \subseteq N$ is
$\mathfrak{k}$-strong. -/
theorem strongSub_top (𝔨 : StructureClass.{u, v, w} L) {N : Type w} [L.Structure N]
    (hN : 𝔨.Mem N) :
    𝔨.StrongSub (⊤ : L.Substructure N) := by
  have htop : 𝔨.Mem (⊤ : L.Substructure N) := 𝔨.mem_of_equiv hN Substructure.topEquiv.symm
  exact ⟨htop, 𝔨.isStrongEmb_equiv htop Substructure.topEquiv⟩

/-- For $M, N \in K_{\mathfrak{k}}$ and $f : M \hookrightarrow N$, $f$ is a $\mathfrak{k}$-strong
embedding if and only if its range substructure $f(M) \subseteq N$ is $\mathfrak{k}$-strong. -/
theorem isStrongEmb_iff_strongSub_range (𝔨 : StructureClass.{u, v, w} L) {M N : Type w}
    [L.Structure M] [L.Structure N] (hM : 𝔨.Mem M) (hN : 𝔨.Mem N) (f : M ↪[L] N) :
    𝔨.IsStrongEmb f ↔ 𝔨.StrongSub f.toHom.range := by
  have hR : 𝔨.Mem f.toHom.range := 𝔨.mem_of_equiv hM f.equivRange
  constructor
  · intro hf
    refine ⟨hR, ?_⟩
    have hcomp : f.comp f.equivRange.symm.toEmbedding = f.toHom.range.subtype := by
      ext y
      change f (f.equivRange.symm y) = (y : N)
      rw [← Embedding.equivRange_apply f (f.equivRange.symm y), f.equivRange.apply_symm_apply]
    rw [← hcomp]
    exact 𝔨.isStrongEmb_comp hR hM hN (𝔨.isStrongEmb_equiv hR f.equivRange.symm) hf
  · rintro ⟨_, hsub⟩
    rw [← Embedding.subtype_equivRange f]
    exact 𝔨.isStrongEmb_comp hM hR hN (𝔨.isStrongEmb_equiv hM f.equivRange) hsub

/-- Transitivity of $\mathfrak{k}$-strong substructures along $\mathfrak{k}$-strong inclusions. -/
theorem strongSub_of_inclusion (𝔨 : StructureClass.{u, v, w} L) {N : Type w} [L.Structure N]
    {S₁ S₂ : L.Substructure N} (hle : S₁ ≤ S₂) (hN : 𝔨.Mem N) (hS₁ : 𝔨.Mem S₁)
    (hS₂ : 𝔨.StrongSub S₂) (hinc : 𝔨.IsStrongEmb (Substructure.inclusion hle)) :
    𝔨.StrongSub S₁ := by
  refine ⟨hS₁, ?_⟩
  rw [← Substructure.subtype_comp_inclusion hle]
  exact 𝔨.isStrongEmb_comp hS₁ hS₂.1 hN hinc hS₂.2

/-- Downward Löwenheim–Skolem–Tarski property at cardinal $\mathrm{ls}$: every
$N \in K_{\mathfrak{k}}$ and $A \subseteq N$ admit $S \le_{\mathfrak{k}} N$ with $A \subseteq S$
and $|S| \le \max(|A|, \mathrm{ls})$. -/
@[expose]
def HasLSNumber (𝔨 : StructureClass.{u, v, w} L) (ls : Cardinal.{w}) : Prop :=
  ∀ (N : Type w) [L.Structure N], 𝔨.Mem N → ∀ (A : Set N),
    ∃ S : L.Substructure N, A ⊆ (S : Set N) ∧ 𝔨.StrongSub S ∧ #S ≤ max #A ls

/-- Definitional unfolding of `StructureClass.HasLSNumber`. -/
theorem hasLSNumber_def (𝔨 : StructureClass.{u, v, w} L) (ls : Cardinal.{w}) :
    𝔨.HasLSNumber ls =
      (∀ (N : Type w) [L.Structure N], 𝔨.Mem N → ∀ (A : Set N),
        ∃ S : L.Substructure N, A ⊆ (S : Set N) ∧ 𝔨.StrongSub S ∧ #S ≤ max #A ls) := by exact rfl

/-- Monotonicity of `HasLSNumber` in the Löwenheim–Skolem–Tarski cardinal bound. -/
theorem HasLSNumber.mono {𝔨 : StructureClass.{u, v, w} L} {ls₁ ls₂ : Cardinal.{w}}
    (h : 𝔨.HasLSNumber ls₁) (hle : ls₁ ≤ ls₂) :
    𝔨.HasLSNumber ls₂ := by
  intro N _ hN A
  obtain ⟨S, hAS, hS, hcard⟩ := h N hN A
  exact ⟨S, hAS, hS, hcard.trans (max_le_max_left #A hle)⟩

/-- Coherence axiom: whenever $S_1 \le S_2$ are $\mathfrak{k}$-strong substructures of
$N \in K_{\mathfrak{k}}$, the inclusion $S_1 \hookrightarrow S_2$ is $\mathfrak{k}$-strong. -/
@[expose]
def HasCoherence (𝔨 : StructureClass.{u, v, w} L) : Prop :=
  ∀ {N : Type w} [L.Structure N], 𝔨.Mem N →
    ∀ {S₁ S₂ : L.Substructure N} (hle : S₁ ≤ S₂),
      𝔨.StrongSub S₁ → 𝔨.StrongSub S₂ → 𝔨.IsStrongEmb (Substructure.inclusion hle)

/-- Definitional unfolding of `StructureClass.HasCoherence`. -/
theorem hasCoherence_def (𝔨 : StructureClass.{u, v, w} L) :
    𝔨.HasCoherence =
      (∀ {N : Type w} [L.Structure N], 𝔨.Mem N →
        ∀ {S₁ S₂ : L.Substructure N} (hle : S₁ ≤ S₂),
          𝔨.StrongSub S₁ → 𝔨.StrongSub S₂ → 𝔨.IsStrongEmb (Substructure.inclusion hle)) := by
  exact rfl

/-- Embedding coherence: if $\mathfrak{k}$ satisfies `HasCoherence` and both $g \circ f$ and $g$
are $\mathfrak{k}$-strong embeddings between members of $\mathfrak{k}$, then $f$ is
$\mathfrak{k}$-strong. -/
theorem HasCoherence.isStrongEmb_of_comp {𝔨 : StructureClass.{u, v, w} L} (hcoh : 𝔨.HasCoherence)
    {M N P : Type w} [L.Structure M] [L.Structure N] [L.Structure P]
    {f : M ↪[L] N} {g : N ↪[L] P} (hM : 𝔨.Mem M) (hN : 𝔨.Mem N) (hP : 𝔨.Mem P)
    (hgf : 𝔨.IsStrongEmb (g.comp f)) (hg : 𝔨.IsStrongEmb g) :
    𝔨.IsStrongEmb f := by
  have hR₁ := (𝔨.isStrongEmb_iff_strongSub_range hM hP (g.comp f)).mp hgf
  have hR₂ := (𝔨.isStrongEmb_iff_strongSub_range hN hP g).mp hg
  have hle : (g.comp f).toHom.range ≤ g.toHom.range := Hom.range_comp_le_range f.toHom g.toHom
  have hmid := 𝔨.isStrongEmb_comp hM hR₁.1 hR₂.1
    (𝔨.isStrongEmb_equiv hM (g.comp f).equivRange) (hcoh hP hle hR₁ hR₂)
  have hfac : g.equivRange.symm.toEmbedding.comp
      ((Substructure.inclusion hle).comp (g.comp f).equivRange.toEmbedding) = f := by
    ext x; apply g.injective
    change g (g.equivRange.symm ⟨g (f x), hle (Hom.mem_range_self (g.comp f).toHom x)⟩) = g (f x)
    rw [← Embedding.equivRange_apply g, Language.Equiv.apply_symm_apply]
  rw [← hfac]
  exact 𝔨.isStrongEmb_comp hM hR₂.1 hN hmid (𝔨.isStrongEmb_equiv hR₂.1 g.equivRange.symm)

/-- Tarski–Vaught union-of-chains and smoothness property for $\mathfrak{k}$ on nonempty linearly
ordered monotone families $S : \iota \to \mathcal{L}\text{-}\mathrm{Substructure}\,N$. -/
@[expose]
def HasChainUnion (𝔨 : StructureClass.{u, v, w} L) : Prop :=
  (∀ {N : Type w} [L.Structure N] {ι : Type w} [LinearOrder ι] [Nonempty ι]
      {S : ι → L.Substructure N} (hmono : Monotone S),
      (∀ i, 𝔨.Mem (S i)) →
      (∀ ⦃i j⦄ (hij : i ≤ j), 𝔨.IsStrongEmb (Substructure.inclusion (hmono hij))) →
      𝔨.Mem ↥(⨆ i, S i) ∧ ∀ i, 𝔨.IsStrongEmb (Substructure.inclusion (le_iSup S i))) ∧
  (∀ {N : Type w} [L.Structure N] {ι : Type w} [LinearOrder ι] [Nonempty ι]
      {S : ι → L.Substructure N}, Monotone S →
      𝔨.Mem N → (∀ i, 𝔨.StrongSub (S i)) → 𝔨.StrongSub (⨆ i, S i))

/-- Definitional unfolding of `StructureClass.HasChainUnion`. -/
theorem hasChainUnion_def (𝔨 : StructureClass.{u, v, w} L) :
    𝔨.HasChainUnion =
      ((∀ {N : Type w} [L.Structure N] {ι : Type w} [LinearOrder ι] [Nonempty ι]
          {S : ι → L.Substructure N} (hmono : Monotone S),
          (∀ i, 𝔨.Mem (S i)) →
          (∀ ⦃i j⦄ (hij : i ≤ j), 𝔨.IsStrongEmb (Substructure.inclusion (hmono hij))) →
          𝔨.Mem ↥(⨆ i, S i) ∧ ∀ i, 𝔨.IsStrongEmb (Substructure.inclusion (le_iSup S i))) ∧
      (∀ {N : Type w} [L.Structure N] {ι : Type w} [LinearOrder ι] [Nonempty ι]
          {S : ι → L.Substructure N}, Monotone S →
          𝔨.Mem N → (∀ i, 𝔨.StrongSub (S i)) → 𝔨.StrongSub (⨆ i, S i))) := by exact rfl

/-- An abstract structure class $\mathfrak{k}$ is an Abstract Elementary Class (AEC) with
Löwenheim–Skolem–Tarski number $\mathrm{ls}$ when it satisfies `HasCoherence`, `HasChainUnion`, and
`HasLSNumber ls`. -/
@[expose]
def IsAEC (𝔨 : StructureClass.{u, v, w} L) (ls : Cardinal.{w}) : Prop :=
  𝔨.HasCoherence ∧ 𝔨.HasChainUnion ∧ 𝔨.HasLSNumber ls

/-- Definitional unfolding of `StructureClass.IsAEC`. -/
theorem isAEC_def (𝔨 : StructureClass.{u, v, w} L) (ls : Cardinal.{w}) :
    𝔨.IsAEC ls = (𝔨.HasCoherence ∧ 𝔨.HasChainUnion ∧ 𝔨.HasLSNumber ls) := by exact rfl

@[grind =]
theorem isAEC_iff (𝔨 : StructureClass.{u, v, w} L) (ls : Cardinal.{w}) :
    𝔨.IsAEC ls ↔ 𝔨.HasCoherence ∧ 𝔨.HasChainUnion ∧ 𝔨.HasLSNumber ls := Iff.rfl

/-- Coherence projection from `IsAEC`. -/
theorem IsAEC.hasCoherence {𝔨 : StructureClass.{u, v, w} L} {ls : Cardinal.{w}}
    (h : 𝔨.IsAEC ls) : 𝔨.HasCoherence := h.1

/-- Union-of-chains projection from `IsAEC`. -/
theorem IsAEC.hasChainUnion {𝔨 : StructureClass.{u, v, w} L} {ls : Cardinal.{w}}
    (h : 𝔨.IsAEC ls) : 𝔨.HasChainUnion := h.2.1

/-- Löwenheim–Skolem–Tarski number projection from `IsAEC`. -/
theorem IsAEC.hasLSNumber {𝔨 : StructureClass.{u, v, w} L} {ls : Cardinal.{w}}
    (h : 𝔨.IsAEC ls) : 𝔨.HasLSNumber ls := h.2.2

/-- Monotonicity of `IsAEC` in the Löwenheim–Skolem–Tarski cardinal bound. -/
theorem IsAEC.mono {𝔨 : StructureClass.{u, v, w} L} {ls₁ ls₂ : Cardinal.{w}}
    (h : 𝔨.IsAEC ls₁) (hle : ls₁ ≤ ls₂) : 𝔨.IsAEC ls₂ :=
  ⟨h.1, h.2.1, h.2.2.mono hle⟩

/-! ### Canonical Constructors for First-Order Theories and Predicates -/

/-- The elementary structure class $(\mathrm{Mod}_T, \preceq)$ of nonempty models of $T$ equipped
with elementary $\mathcal{L}$-embeddings. -/
@[expose]
def ofTheoryElem (T : L.Theory) : StructureClass.{u, v, w} L where
  memSet := { p | let _ := p.2; Nonempty p.1 ∧ p.1 ⊨ T }
  strongEmbSet := { p | let _ := p.2.2.1; let _ := p.2.2.2.1
    ∃ g : p.1 ↪ₑ[L] p.2.1, g.toEmbedding = p.2.2.2.2 }
  mem_of_equiv := fun ⟨hne, hM⟩ e ↦
    ⟨⟨e hne.some⟩, (e.toElementaryEmbedding.theory_model_iff T).mp hM⟩
  isStrongEmb_equiv := fun _ e ↦ ⟨e.toElementaryEmbedding, by ext; rfl⟩
  isStrongEmb_comp := fun _ _ _ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦
    ⟨g₂.comp g₁, by
      ext x
      exact (congrArg g₂ (DFunLike.congr_fun hg₁ x)).trans (DFunLike.congr_fun hg₂ _)⟩

@[simp, grind =]
theorem ofTheoryElem_mem_iff (T : L.Theory) (M : Type w) [L.Structure M] :
    (ofTheoryElem.{u, v, w} T).Mem M ↔ Nonempty M ∧ M ⊨ T := Iff.rfl

@[grind =]
theorem ofTheoryElem_isStrongEmb_iff (T : L.Theory) {M N : Type w}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    (ofTheoryElem.{u, v, w} T).IsStrongEmb f ↔ ∃ g : M ↪ₑ[L] N, g.toEmbedding = f := Iff.rfl

@[simp, grind =]
theorem ofTheoryElem_strongSub_iff (T : L.Theory) {N : Type w} [L.Structure N]
    (S : L.Substructure N) :
    (ofTheoryElem.{u, v, w} T).StrongSub S ↔ (Nonempty S ∧ S ⊨ T) ∧ S.IsElementary := by
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨ElementarySubstructure.subtype ⟨S, h⟩, rfl⟩⟩
  rintro ⟨g, hg⟩ n φ x
  have hcoe : ((g : S → N) ∘ x) = ((↑) : S → N) ∘ x :=
    funext fun i ↦ DFunLike.congr_fun hg (x i)
  rw [← hcoe]
  exact g.map_formula φ x

/-- The substructure class $(\mathrm{Mod}_T, \subseteq)$ of nonempty models of $T$ in which all
$\mathcal{L}$-embeddings are strong. -/
@[expose]
def ofTheorySub (T : L.Theory) : StructureClass.{u, v, w} L where
  memSet := { p | let _ := p.2; Nonempty p.1 ∧ p.1 ⊨ T }
  strongEmbSet := Set.univ
  mem_of_equiv := fun ⟨hne, hM⟩ e ↦
    ⟨⟨e hne.some⟩, (e.toElementaryEmbedding.theory_model_iff T).mp hM⟩
  isStrongEmb_equiv := fun _ _ ↦ trivial
  isStrongEmb_comp := fun _ _ _ _ _ ↦ trivial

@[simp, grind =]
theorem ofTheorySub_mem_iff (T : L.Theory) (M : Type w) [L.Structure M] :
    (ofTheorySub.{u, v, w} T).Mem M ↔ Nonempty M ∧ M ⊨ T := Iff.rfl

@[simp]
theorem ofTheorySub_isStrongEmb (T : L.Theory) {M N : Type w}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    (ofTheorySub.{u, v, w} T).IsStrongEmb f := trivial

@[simp, grind =]
theorem ofTheorySub_strongSub_iff (T : L.Theory) {N : Type w} [L.Structure N]
    (S : L.Substructure N) :
    (ofTheorySub.{u, v, w} T).StrongSub S ↔ Nonempty S ∧ S ⊨ T :=
  and_iff_left trivial

/-- Shelah's canonical class $\mathrm{Mod}_T = (\mathrm{Mod}_T, \le_T)$ associated to $T$, using
elementary embeddings when $T$ is complete and arbitrary $\mathcal{L}$-embeddings otherwise. -/
noncomputable def ofTheory (T : L.Theory) : StructureClass.{u, v, w} L := by
  classical
  exact if T.IsComplete then ofTheoryElem T else ofTheorySub T

/-- Definitional characterization of `StructureClass.ofTheory` via completeness of $T$. -/
theorem ofTheory_def (T : L.Theory) :
    ofTheory.{u, v, w} T =
      @ite _ T.IsComplete (Classical.propDecidable T.IsComplete)
        (ofTheoryElem T) (ofTheorySub T) := by
  unfold ofTheory; congr

/-- When $T$ is complete, `ofTheory T` coincides with `ofTheoryElem T`. -/
theorem ofTheory_of_isComplete {T : L.Theory} (hT : T.IsComplete) :
    ofTheory.{u, v, w} T = ofTheoryElem.{u, v, w} T := by
  simp [ofTheory_def, hT]

/-- When $T$ is not complete, `ofTheory T` coincides with `ofTheorySub T`. -/
theorem ofTheory_of_not_isComplete {T : L.Theory} (hT : ¬ T.IsComplete) :
    ofTheory.{u, v, w} T = ofTheorySub.{u, v, w} T := by
  simp [ofTheory_def, hT]

@[simp, grind =]
theorem ofTheory_mem_iff (T : L.Theory) (M : Type w) [L.Structure M] :
    (ofTheory.{u, v, w} T).Mem M ↔ Nonempty M ∧ M ⊨ T := by
  by_cases hT : T.IsComplete
  · rw [ofTheory_of_isComplete hT, ofTheoryElem_mem_iff]
  · rw [ofTheory_of_not_isComplete hT, ofTheorySub_mem_iff]

/-- Abstract structure class $(K_P, \subseteq)$ induced by any isomorphism-invariant predicate $P$
on $\mathcal{L}$-structures in universe $w$, with all $\mathcal{L}$-embeddings strong. -/
def ofPred (P : ∀ (M : Type w) [L.Structure M], Prop)
    (hP : ∀ {M N : Type w} [L.Structure M] [L.Structure N], P M → (M ≃[L] N) → P N) :
    StructureClass.{u, v, w} L where
  memSet := { p | let _ := p.2; P p.1 }
  strongEmbSet := Set.univ
  mem_of_equiv := hP
  isStrongEmb_equiv := fun _ _ ↦ trivial
  isStrongEmb_comp := fun _ _ _ _ _ ↦ trivial

/-- Definitional unfolding of `StructureClass.ofPred`. -/
theorem ofPred_def (P : ∀ (M : Type w) [L.Structure M], Prop)
    (hP : ∀ {M N : Type w} [L.Structure M] [L.Structure N], P M → (M ≃[L] N) → P N) :
    ofPred P hP =
      { memSet := { p | let _ := p.2; P p.1 }
        strongEmbSet := Set.univ
        mem_of_equiv := hP
        isStrongEmb_equiv := fun _ _ ↦ trivial
        isStrongEmb_comp := fun _ _ _ _ _ ↦ trivial } := by exact rfl

@[simp, grind =]
theorem ofPred_mem_iff (P : ∀ (M : Type w) [L.Structure M], Prop)
    (hP : ∀ {M N : Type w} [L.Structure M] [L.Structure N], P M → (M ≃[L] N) → P N)
    (M : Type w) [L.Structure M] :
    (ofPred P hP).Mem M ↔ P M := Iff.rfl

@[simp]
theorem ofPred_isStrongEmb (P : ∀ (M : Type w) [L.Structure M], Prop)
    (hP : ∀ {M N : Type w} [L.Structure M] [L.Structure N], P M → (M ≃[L] N) → P N)
    {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    (ofPred P hP).IsStrongEmb f := trivial

@[simp, grind =]
theorem ofPred_strongSub_iff (P : ∀ (M : Type w) [L.Structure M], Prop)
    (hP : ∀ {M N : Type w} [L.Structure M] [L.Structure N], P M → (M ≃[L] N) → P N)
    {N : Type w} [L.Structure N] (S : L.Substructure N) :
    (ofPred P hP).StrongSub S ↔ P S :=
  and_iff_left trivial

/-! ### AEC Verification for Elementary and Universal First-Order Classes -/

/-- For every first-order theory $T$, `ofTheoryElem T` satisfies coherence. -/
theorem hasCoherence_ofTheoryElem (T : L.Theory) :
    (ofTheoryElem.{u, v, w} T).HasCoherence := by
  intro N _ _ S₁ S₂ hle hS₁ hS₂
  rw [ofTheoryElem_strongSub_iff] at hS₁ hS₂
  rw [ofTheoryElem_isStrongEmb_iff]
  refine ⟨{ toFun := Substructure.inclusion hle
            map_formula' := fun {n} φ x ↦ ?_ }, rfl⟩
  exact (hS₂.2 φ (Substructure.inclusion hle ∘ x)).symm.trans (hS₁.2 φ x)

private lemma elementary_chain_realize {N : Type w} [L.Structure N] {ι : Type w}
    [LinearOrder ι] [Nonempty ι] {S : ι → L.Substructure N} (hmono : Monotone S)
    (helem : ∀ ⦃i j⦄ (hij : i ≤ j),
      ∃ g : S i ↪ₑ[L] S j, g.toEmbedding = Substructure.inclusion (hmono hij))
    {α : Type*} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (i : ι) (v : α → S i) (xs : Fin n → S i),
      φ.Realize (Substructure.inclusion (le_iSup S i) ∘ v)
        (Substructure.inclusion (le_iSup S i) ∘ xs) ↔ φ.Realize v xs := by
  intro n φ
  induction φ with
  | falsum => intros; rfl
  | equal t₁ t₂ =>
    intro i v xs
    exact (BoundedFormula.IsAtomic.equal t₁ t₂).isQF.realize_embedding
      (Substructure.inclusion (le_iSup S i))
  | rel R ts =>
    intro i v xs
    exact (BoundedFormula.IsAtomic.rel R ts).isQF.realize_embedding
      (Substructure.inclusion (le_iSup S i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro i v xs
    exact imp_congr (ih₁ i v xs) (ih₂ i v xs)
  | all φ ih =>
    intro i v xs
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h b
      have hsnoc : Fin.snoc (Substructure.inclusion (le_iSup S i) ∘ xs)
          (Substructure.inclusion (le_iSup S i) b) =
          Substructure.inclusion (le_iSup S i) ∘ Fin.snoc xs b :=
        (Fin.comp_snoc (Substructure.inclusion (le_iSup S i)) xs b).symm
      exact (ih i v (Fin.snoc xs b)).mp (hsnoc ▸ h (Substructure.inclusion (le_iSup S i) b))
    · intro h a
      obtain ⟨j, hj⟩ := (Substructure.mem_iSup_of_directed hmono.directed_le).mp a.2
      let k : ι := max i j
      have hik : i ≤ k := le_max_left i j
      have hjk : j ≤ k := le_max_right i j
      obtain ⟨g, hg⟩ := helem hik
      have hgk : φ.all.Realize (g ∘ v) (g ∘ xs) := (g.map_boundedFormula φ.all v xs).mpr h
      have hv : (g : S i → S k) ∘ v = Substructure.inclusion (hmono hik) ∘ v :=
        funext fun m ↦ DFunLike.congr_fun hg (v m)
      have hxs : (g : S i → S k) ∘ xs = Substructure.inclusion (hmono hik) ∘ xs :=
        funext fun m ↦ DFunLike.congr_fun hg (xs m)
      rw [hv, hxs, BoundedFormula.realize_all] at hgk
      let c : S k := ⟨(a : N), hmono hjk hj⟩
      have hc := (ih k (Substructure.inclusion (hmono hik) ∘ v)
        (Fin.snoc (Substructure.inclusion (hmono hik) ∘ xs) c)).mpr (hgk c)
      have heqv : (Substructure.inclusion (le_iSup S k) ∘
          (Substructure.inclusion (hmono hik) ∘ v)) =
          Substructure.inclusion (le_iSup S i) ∘ v := by exact rfl
      have heqxs : (Substructure.inclusion (le_iSup S k) ∘
          Fin.snoc (Substructure.inclusion (hmono hik) ∘ xs) c) =
          Fin.snoc (Substructure.inclusion (le_iSup S i) ∘ xs) a := by
        funext m
        refine Fin.lastCases ?_ (fun m₀ ↦ ?_) m
        · simp [c]
        · simp
      rwa [heqv, heqxs] at hc

/-- Tarski–Vaught Elementary Chain Theorem for `ofTheoryElem T`: unions of nonempty linearly
ordered elementary chains belong to `ofTheoryElem T`, are elementary over each stage, and remain
elementary in any ambient model of $T$. -/
theorem hasChainUnion_ofTheoryElem (T : L.Theory) :
    (ofTheoryElem.{u, v, w} T).HasChainUnion := by
  constructor
  · intro N _ ι _ hne S hmono hmem hstrong
    have helem : ∀ (i : ι), ∃ g : S i ↪ₑ[L] ↥(⨆ j, S j),
        g.toEmbedding = Substructure.inclusion (le_iSup S i) := by
      intro i
      refine ⟨{ toFun := Substructure.inclusion (le_iSup S i)
                map_formula' := fun {n} φ x ↦ ?_ }, rfl⟩
      have h := elementary_chain_realize hmono hstrong φ i x default
      rwa [Unique.eq_default (Substructure.inclusion (le_iSup S i) ∘ default)] at h
    obtain ⟨i₀⟩ := hne
    obtain ⟨g₀, -⟩ := helem i₀
    obtain ⟨hne₀, hmod₀⟩ := hmem i₀
    exact ⟨⟨⟨g₀ hne₀.some⟩, (g₀.theory_model_iff T).mp hmod₀⟩, helem⟩
  · intro N _ ι _ hne S hmono hN hstrong
    rw [ofTheoryElem_strongSub_iff]
    have hisElem : (⨆ i, S i).IsElementary := by
      refine Substructure.isElementary_of_exists (⨆ i, S i) fun n φ x a ha ↦ ?_
      obtain ⟨k, hk⟩ := Substructure.exists_forall_mem_of_directed hmono.directed_le x
      let xk : Fin n → S k := fun m ↦ ⟨(x m : N), hk m⟩
      have hSk := ((ofTheoryElem_strongSub_iff T (S k)).mp (hstrong k)).2
      let gk : S k ↪ₑ[L] N := ElementarySubstructure.subtype ⟨S k, hSk⟩
      have hexN : φ.ex.Realize (gk ∘ default) (gk ∘ xk) := by
        rw [Subsingleton.elim (gk ∘ default) default]
        exact BoundedFormula.realize_ex.mpr ⟨a, ha⟩
      obtain ⟨b, hb⟩ :=
        BoundedFormula.realize_ex.mp ((gk.map_boundedFormula φ.ex default xk).mp hexN)
      have hbN : φ.Realize default (Fin.snoc ((↑) ∘ x) (b : N)) := by
        have hgk := (gk.map_boundedFormula φ default (Fin.snoc xk b)).mpr hb
        rwa [Subsingleton.elim (gk ∘ default) default, Fin.comp_snoc] at hgk
      exact ⟨⟨(b : N), le_iSup S k b.2⟩, hbN⟩
    let E : L.ElementarySubstructure N := ⟨⨆ i, S i, hisElem⟩
    obtain ⟨i₀⟩ := hne
    obtain ⟨⟨x₀⟩, -⟩ := ((ofTheoryElem_strongSub_iff T (S i₀)).mp (hstrong i₀)).1
    exact ⟨⟨⟨⟨x₀.1, le_iSup S i₀ x₀.2⟩⟩, (E.theory_model_iff T).mpr hN.2⟩, hisElem⟩

/-- Downward Löwenheim–Skolem–Tarski theorem for `ofTheoryElem T` at any infinite cardinal
$\mathrm{ls}$ bounding the symbol cardinality of $\mathcal{L}$. -/
theorem hasLSNumber_ofTheoryElem_of_card_le (T : L.Theory) {ls : Cardinal.{w}}
    (hinf : ℵ₀ ≤ ls) (hcard : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} ls) :
    (ofTheoryElem.{u, v, w} T).HasLSNumber ls := by
  intro N _ ⟨hneN, hmodN⟩ A
  let κ : Cardinal.{w} := max #A ls
  by_cases hle : #N ≤ κ
  · refine ⟨⊤, Set.subset_univ A, (ofTheoryElem T).strongSub_top ⟨hneN, hmodN⟩, ?_⟩
    exact (Cardinal.mk_congr Substructure.topEquiv.toEquiv).trans_le hle
  · push Not at hle
    have hκ_inf : ℵ₀ ≤ κ := hinf.trans (le_max_right #A ls)
    have hA_le : Cardinal.lift.{w} #A ≤ Cardinal.lift.{w} κ := by simp [κ]
    have hL_le : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ :=
      hcard.trans (Cardinal.lift_le.{max u v}.mpr (le_max_right #A ls))
    have hκ_le_N : Cardinal.lift.{w} κ ≤ Cardinal.lift.{w} #N := by simpa using hle.le
    obtain ⟨E, hAE, hEcard⟩ :=
      exists_elementarySubstructure_card_eq L A κ hκ_inf hA_le hL_le hκ_le_N
    rw [Cardinal.lift_id, Cardinal.lift_id] at hEcard
    have hneE : Nonempty E := ElementarySubstructure.instNonempty
    refine ⟨E.toSubstructure, hAE, ?_, hEcard.le⟩
    rw [ofTheoryElem_strongSub_iff]
    exact ⟨⟨hneE, (E.theory_model_iff T).mpr hmodN⟩, E.isElementary⟩

/-- Downward Löwenheim–Skolem–Tarski theorem for `ofTheoryElem T` at
$\max(\aleph_0, |\mathcal{L}|)$. -/
theorem hasLSNumber_ofTheoryElem (T : L.Theory) :
    (ofTheoryElem.{u, v, max (max u v) w} T).HasLSNumber (max ℵ₀ (Cardinal.lift.{w} L.card)) := by
  refine hasLSNumber_ofTheoryElem_of_card_le T (le_max_left _ _) ?_
  have h := Cardinal.lift_le.{max u v}.mpr (le_max_right ℵ₀ (Cardinal.lift.{w} L.card))
  rwa [Cardinal.lift_lift] at h

/-- Every first-order theory $T$ determines an AEC `ofTheoryElem T` at any infinite
$\mathrm{ls} \ge |\mathcal{L}|$. -/
theorem isAEC_ofTheoryElem_of_card_le (T : L.Theory) {ls : Cardinal.{w}}
    (hinf : ℵ₀ ≤ ls) (hcard : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} ls) :
    (ofTheoryElem.{u, v, w} T).IsAEC ls :=
  ⟨hasCoherence_ofTheoryElem T, hasChainUnion_ofTheoryElem T,
    hasLSNumber_ofTheoryElem_of_card_le T hinf hcard⟩

/-- Every first-order theory $T$ determines an AEC `ofTheoryElem T` with
Löwenheim–Skolem–Tarski number $\max(\aleph_0, |\mathcal{L}|)$. -/
theorem isAEC_ofTheoryElem (T : L.Theory) :
    (ofTheoryElem.{u, v, max (max u v) w} T).IsAEC (max ℵ₀ (Cardinal.lift.{w} L.card)) :=
  ⟨hasCoherence_ofTheoryElem T, hasChainUnion_ofTheoryElem T, hasLSNumber_ofTheoryElem T⟩

/-- Coherence holds automatically for `ofTheorySub T`. -/
theorem hasCoherence_ofTheorySub (T : L.Theory) :
    (ofTheorySub.{u, v, w} T).HasCoherence :=
  fun _ _ _ _ _ _ ↦ trivial

private lemma realize_isUniversal_iSup {N : Type w} [L.Structure N] {ι : Type w}
    [LinearOrder ι] [Nonempty ι] {S : ι → L.Substructure N} (hmono : Monotone S)
    {n : ℕ} {ψ : L.BoundedFormula Empty n} (hU : ψ.IsUniversal) :
    (∀ (i : ι) (xs : Fin n → S i), ψ.Realize default xs) →
      ∀ (xs : Fin n → ↥(⨆ i, S i)), ψ.Realize default xs := by
  induction hU with
  | of_isQF hQF =>
    intro hall xs
    obtain ⟨k, hk⟩ := Substructure.exists_forall_mem_of_directed hmono.directed_le xs
    let xsk : Fin _ → S k := fun m ↦ ⟨(xs m : N), hk m⟩
    have hcomp : Substructure.inclusion (le_iSup S k) ∘ xsk = xs := by
      funext m; ext; rfl
    rw [← hcomp, Subsingleton.elim (default : Empty → ↥(⨆ i, S i))
      (Substructure.inclusion (le_iSup S k) ∘ default)]
    exact (hQF.realize_embedding (Substructure.inclusion (le_iSup S k))).mpr (hall k xsk)
  | all _ ih =>
    intro hall xs a
    refine ih (fun i ys ↦ ?_) (Fin.snoc xs a)
    have hcast : Fin.snoc (ys ∘ Fin.castSucc) (ys (Fin.last _)) = ys := by
      funext m
      refine Fin.lastCases ?_ (fun j ↦ ?_) m <;> simp
    rw [← hcast]
    exact hall i (ys ∘ Fin.castSucc) (ys (Fin.last _))

/-- For any universal first-order theory $T$, `ofTheorySub T` satisfies `HasChainUnion`. -/
theorem hasChainUnion_ofTheorySub (T : L.Theory) [hT : T.IsUniversal] :
    (ofTheorySub.{u, v, w} T).HasChainUnion := by
  have hmod_sup : ∀ {N : Type w} [L.Structure N] {ι : Type w} [LinearOrder ι] [Nonempty ι]
      {S : ι → L.Substructure N}, Monotone S → (∀ i, (ofTheorySub T).Mem (S i)) →
      (ofTheorySub T).Mem ↥(⨆ i, S i) := by
    intro N _ ι _ _ S hmono hmem
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨⟨x₀⟩, -⟩ := hmem i₀
    refine ⟨⟨⟨x₀.1, le_iSup S i₀ x₀.2⟩⟩, ⟨fun φ hφ ↦ ?_⟩⟩
    exact realize_isUniversal_iSup hmono (hT.isUniversal_of_mem hφ)
      (fun i xs ↦ Subsingleton.elim xs default ▸ (hmem i).2.realize_of_mem φ hφ) default
  exact ⟨fun hmono hmem _ ↦ ⟨hmod_sup hmono hmem, fun _ ↦ trivial⟩,
    fun hmono _ hstrong ↦ ⟨hmod_sup hmono fun i ↦ (hstrong i).1, trivial⟩⟩

/-- For any universal theory $T$, `ofTheorySub T` has Löwenheim–Skolem–Tarski number $\mathrm{ls}$
for every infinite cardinal $\mathrm{ls} \ge |\mathcal{L}|$. -/
theorem hasLSNumber_ofTheorySub_of_card_le (T : L.Theory) [T.IsUniversal] {ls : Cardinal.{w}}
    (hinf : ℵ₀ ≤ ls) (hcard : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} ls) :
    (ofTheorySub.{u, v, w} T).HasLSNumber ls := by
  intro N _ ⟨⟨x₀⟩, hmodN⟩ A
  let B : Set N := insert x₀ A
  let S : L.Substructure N := Substructure.closure L B
  have hAS : A ⊆ (S : Set N) := (Set.subset_insert x₀ A).trans Substructure.subset_closure
  have hneS : Nonempty S := ⟨⟨x₀, Substructure.subset_closure (Set.mem_insert x₀ A)⟩⟩
  refine ⟨S, hAS, ⟨⟨hneS, Substructure.models_of_isUniversal S T⟩, trivial⟩, ?_⟩
  let κ : Cardinal.{max (max u v) w} := Cardinal.lift.{max u v} (max #A ls)
  have hκ_inf : ℵ₀ ≤ κ := Cardinal.aleph0_le_lift.mpr (hinf.trans (le_max_right #A ls))
  have hF : Cardinal.lift.{max v w} #(Σ n, L.Functions n) ≤ κ := by
    have hfun_le_sym : Cardinal.lift.{v} #(Σ n, L.Functions n) ≤ L.card :=
      Cardinal.mk_le_of_injective (f := fun x : ULift.{v} (Σ n, L.Functions n) ↦ Sum.inl x.down)
        fun _ _ h ↦ ULift.ext (Sum.inl.inj h)
    have h1 := Cardinal.lift_le.{w}.mpr hfun_le_sym
    rw [Cardinal.lift_lift] at h1
    exact (h1.trans hcard).trans (Cardinal.lift_le.{max u v}.mpr (le_max_right #A ls))
  have hB_le : #B ≤ max #A ls := by
    have hmax_inf : ℵ₀ ≤ max #A ls := hinf.trans (le_max_right #A ls)
    exact Cardinal.mk_insert_le.trans
      ((add_le_add (le_max_left #A ls) (Cardinal.one_le_aleph0.trans hmax_inf)).trans
        (Cardinal.add_eq_self hmax_inf).le)
  exact Cardinal.lift_le.{max u v}.mp
    (Substructure.lift_mk_closure_le hκ_inf hF (Cardinal.lift_le.{max u v}.mpr hB_le))

/-- For any universal theory $T$, `ofTheorySub T` has Löwenheim–Skolem–Tarski number
$\max(\aleph_0, |\mathcal{L}|)$. -/
theorem hasLSNumber_ofTheorySub (T : L.Theory) [T.IsUniversal] :
    (ofTheorySub.{u, v, max (max u v) w} T).HasLSNumber (max ℵ₀ (Cardinal.lift.{w} L.card)) := by
  refine hasLSNumber_ofTheorySub_of_card_le T (le_max_left _ _) ?_
  have h := Cardinal.lift_le.{max u v}.mpr (le_max_right ℵ₀ (Cardinal.lift.{w} L.card))
  rwa [Cardinal.lift_lift] at h

/-- Every universal theory $T$ determines an AEC `ofTheorySub T` at any infinite
$\mathrm{ls} \ge |\mathcal{L}|$. -/
theorem isAEC_ofTheorySub_of_card_le (T : L.Theory) [T.IsUniversal] {ls : Cardinal.{w}}
    (hinf : ℵ₀ ≤ ls) (hcard : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} ls) :
    (ofTheorySub.{u, v, w} T).IsAEC ls :=
  ⟨hasCoherence_ofTheorySub T, hasChainUnion_ofTheorySub T,
    hasLSNumber_ofTheorySub_of_card_le T hinf hcard⟩

/-- Every universal theory $T$ determines an AEC `ofTheorySub T` with
Löwenheim–Skolem–Tarski number $\max(\aleph_0, |\mathcal{L}|)$. -/
theorem isAEC_ofTheorySub (T : L.Theory) [T.IsUniversal] :
    (ofTheorySub.{u, v, max (max u v) w} T).IsAEC (max ℵ₀ (Cardinal.lift.{w} L.card)) :=
  ⟨hasCoherence_ofTheorySub T, hasChainUnion_ofTheorySub T, hasLSNumber_ofTheorySub T⟩

/-- If $T$ is either complete or universal, `ofTheory T` is an AEC with Löwenheim–Skolem–Tarski
number $\max(\aleph_0, |\mathcal{L}|)$. -/
theorem isAEC_ofTheory_of_complete_or_universal (T : L.Theory)
    (hT : T.IsComplete ∨ T.IsUniversal) :
    (ofTheory.{u, v, max (max u v) w} T).IsAEC (max ℵ₀ (Cardinal.lift.{w} L.card)) := by
  by_cases hc : T.IsComplete
  · rw [ofTheory_of_isComplete hc]; exact isAEC_ofTheoryElem T
  · rw [ofTheory_of_not_isComplete hc]
    have hu : T.IsUniversal := hT.resolve_left hc
    exact isAEC_ofTheorySub T

/-! ### Jointly Universal Families, Universality Numbers, and the Universality Spectrum -/

/-- A family $(M_i)_{i \in \iota}$ is jointly universal for $(\mathfrak{k}_1, \mathfrak{k}_2)$ at
`(embedCard, univCard)` when every $M_i \in K_{\mathfrak{k}_2}$ has $|M_i| \le \mathrm{univCard}$
and every $N \in K_{\mathfrak{k}_1}$ of cardinality `embedCard` admits a $\mathfrak{k}_2$-strong
embedding into some $M_i$. -/
def IsJointlyUniversalPair (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L)
    (embedCard univCard : Cardinal.{w}) {ι : Type w} (M : ι → Type w)
    [∀ i, L.Structure (M i)] : Prop :=
  (∀ i, 𝔨₂.Mem (M i) ∧ #(M i) ≤ univCard) ∧
    ∀ (N : Type w) [L.Structure N], 𝔨₁.Mem N → #N = embedCard →
      ∃ (i : ι) (f : N ↪[L] M i), 𝔨₂.IsStrongEmb f

/-- Definitional unfolding of `StructureClass.IsJointlyUniversalPair`. -/
theorem isJointlyUniversalPair_def (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L)
    (embedCard univCard : Cardinal.{w}) {ι : Type w} (M : ι → Type w)
    [∀ i, L.Structure (M i)] :
    IsJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard M =
      ((∀ i, 𝔨₂.Mem (M i) ∧ #(M i) ≤ univCard) ∧
        ∀ (N : Type w) [L.Structure N], 𝔨₁.Mem N → #N = embedCard →
          ∃ (i : ι) (f : N ↪[L] M i), 𝔨₂.IsStrongEmb f) := by exact rfl

@[grind =]
theorem isJointlyUniversalPair_iff (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L)
    (embedCard univCard : Cardinal.{w}) {ι : Type w} (M : ι → Type w)
    [∀ i, L.Structure (M i)] :
    IsJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard M ↔
      (∀ i, 𝔨₂.Mem (M i) ∧ #(M i) ≤ univCard) ∧
        ∀ (N : Type w) [L.Structure N], 𝔨₁.Mem N → #N = embedCard →
          ∃ (i : ι) (f : N ↪[L] M i), 𝔨₂.IsStrongEmb f := Iff.rfl

/-- Existence of a jointly universal family for $(\mathfrak{k}_1, \mathfrak{k}_2)$ at powers
`(embedCard, univCard)` indexed by a type $\iota$ of cardinality at most $\kappa$. -/
def HasJointlyUniversalPair (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L)
    (embedCard univCard κ : Cardinal.{w}) : Prop :=
  ∃ (ι : Type w) (_ : #ι ≤ κ) (M : ι → Type w) (_ : ∀ i, L.Structure (M i)),
    IsJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard M

/-- Definitional unfolding of `StructureClass.HasJointlyUniversalPair`. -/
theorem hasJointlyUniversalPair_def (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L)
    (embedCard univCard κ : Cardinal.{w}) :
    HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ =
      (∃ (ι : Type w) (_ : #ι ≤ κ) (M : ι → Type w) (_ : ∀ i, L.Structure (M i)),
        IsJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard M) := by exact rfl

@[grind =]
theorem hasJointlyUniversalPair_iff (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L)
    (embedCard univCard κ : Cardinal.{w}) :
    HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ ↔
      ∃ (ι : Type w) (_ : #ι ≤ κ) (M : ι → Type w) (_ : ∀ i, L.Structure (M i)),
        IsJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard M := Iff.rfl

/-- Existence of a universal model (or at most one-element jointly universal family) for
$(\mathfrak{k}_1, \mathfrak{k}_2)$ at powers `(embedCard, univCard)`. -/
def HasUniversalPair (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L)
    (embedCard univCard : Cardinal.{w}) : Prop :=
  HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard 1

/-- Definitional unfolding of `StructureClass.HasUniversalPair`. -/
theorem hasUniversalPair_def (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L)
    (embedCard univCard : Cardinal.{w}) :
    HasUniversalPair 𝔨₁ 𝔨₂ embedCard univCard =
      HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard 1 := by exact rfl

/-- Any single model $M \in K_{\mathfrak{k}_2}$ of cardinality at most `univCard` into which every
$N \in K_{\mathfrak{k}_1}$ of cardinality `embedCard` strongly embeds witnesses
`HasUniversalPair`. -/
theorem HasUniversalPair.of_universal {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard : Cardinal.{w}} (M : Type w) [L.Structure M]
    (hM : 𝔨₂.Mem M) (hcard : #M ≤ univCard)
    (hemb : ∀ (N : Type w) [L.Structure N], 𝔨₁.Mem N → #N = embedCard →
      ∃ f : N ↪[L] M, 𝔨₂.IsStrongEmb f) :
    HasUniversalPair 𝔨₁ 𝔨₂ embedCard univCard := by
  refine ⟨PUnit.{w + 1}, by simp, fun _ ↦ M, fun _ ↦ inferInstance, fun _ ↦ ⟨hM, hcard⟩, ?_⟩
  intro N _ hN hNcard
  obtain ⟨f, hf⟩ := hemb N hN hNcard
  exact ⟨PUnit.unit, f, hf⟩

/-- Unconditional characterization of `HasUniversalPair`: either $\mathfrak{k}_1$ has no member of
cardinality `embedCard`, or there exists a single universal model $M \in K_{\mathfrak{k}_2}$ of
cardinality at most `univCard`. -/
theorem hasUniversalPair_iff_or {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard : Cardinal.{w}} :
    HasUniversalPair 𝔨₁ 𝔨₂ embedCard univCard ↔
      (∀ (N : Type w) [L.Structure N], 𝔨₁.Mem N → #N ≠ embedCard) ∨
        ∃ (M : Type w) (_ : L.Structure M), 𝔨₂.Mem M ∧ #M ≤ univCard ∧
          ∀ (N : Type w) [L.Structure N], 𝔨₁.Mem N → #N = embedCard →
            ∃ f : N ↪[L] M, 𝔨₂.IsStrongEmb f := by
  constructor
  · rintro ⟨ι, hι, M, instM, hM, huniv⟩
    rcases isEmpty_or_nonempty ι with hempty | hne
    · left
      intro N _ hN hcard
      obtain ⟨i, -⟩ := huniv N hN hcard
      exact isEmptyElim i
    · right
      obtain ⟨i₀⟩ := hne
      have hsub : Subsingleton ι := Cardinal.le_one_iff_subsingleton.mp hι
      refine ⟨M i₀, instM i₀, (hM i₀).1, (hM i₀).2, fun N _ hN hcard ↦ ?_⟩
      obtain ⟨i, f, hf⟩ := huniv N hN hcard
      obtain rfl : i = i₀ := Subsingleton.elim i i₀
      exact ⟨f, hf⟩
  · rintro (hempty | ⟨M, instM, hM, hcard, huniv⟩)
    · refine ⟨PEmpty.{w + 1}, by simp, PEmpty.elim, fun i ↦ i.elim, fun i ↦ i.elim, ?_⟩
      intro N _ hN hcard
      exact (hempty N hN hcard).elim
    · exact @HasUniversalPair.of_universal L 𝔨₁ 𝔨₂ embedCard univCard M instM hM hcard huniv

/-- Whenever $\mathfrak{k}_1$ admits at least one model of cardinality `embedCard`,
`HasUniversalPair 𝔨₁ 𝔨₂ embedCard univCard` is equivalent to the existence of a single universal
model $M \in K_{\mathfrak{k}_2}$ of cardinality at most `univCard`. -/
theorem hasUniversalPair_iff {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard : Cardinal.{w}}
    (hne : ∃ (N : Type w) (_ : L.Structure N), 𝔨₁.Mem N ∧ #N = embedCard) :
    HasUniversalPair 𝔨₁ 𝔨₂ embedCard univCard ↔
      ∃ (M : Type w) (_ : L.Structure M), 𝔨₂.Mem M ∧ #M ≤ univCard ∧
        ∀ (N : Type w) [L.Structure N], 𝔨₁.Mem N → #N = embedCard →
          ∃ f : N ↪[L] M, 𝔨₂.IsStrongEmb f := by
  rw [hasUniversalPair_iff_or]
  refine ⟨?_, Or.inr⟩
  rintro (hempty | hex)
  · obtain ⟨N₀, instN₀, hN₀, hcard₀⟩ := hne
    exact (@hempty N₀ instN₀ hN₀ hcard₀).elim
  · exact hex

/-- Whenever $\mathfrak{k}_2$ admits at least one model of cardinality at most `univCard`,
`HasUniversalPair 𝔨₁ 𝔨₂ embedCard univCard` is equivalent to the existence of a single universal
model in $\mathfrak{k}_2$. -/
theorem hasUniversalPair_iff_of_exists_target {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard : Cardinal.{w}}
    (hne : ∃ (M : Type w) (_ : L.Structure M), 𝔨₂.Mem M ∧ #M ≤ univCard) :
    HasUniversalPair 𝔨₁ 𝔨₂ embedCard univCard ↔
      ∃ (M : Type w) (_ : L.Structure M), 𝔨₂.Mem M ∧ #M ≤ univCard ∧
        ∀ (N : Type w) [L.Structure N], 𝔨₁.Mem N → #N = embedCard →
          ∃ f : N ↪[L] M, 𝔨₂.IsStrongEmb f := by
  rw [hasUniversalPair_iff_or]
  refine ⟨?_, Or.inr⟩
  rintro (hempty | hex)
  · obtain ⟨M₀, instM₀, hM₀, hcard₀⟩ := hne
    exact ⟨M₀, instM₀, hM₀, hcard₀, fun N _ hN hcard ↦ (hempty N hN hcard).elim⟩
  · exact hex

/-- The joint universality number $\mathrm{univ}(\mathrm{embedCard}, \mathrm{univCard},
(\mathfrak{k}_1, \mathfrak{k}_2))$, defined as the minimum cardinal $\kappa$ of a jointly universal
family for $(\mathfrak{k}_1, \mathfrak{k}_2)$ at `(embedCard, univCard)`. -/
noncomputable def univNumberPair (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L)
    (embedCard univCard : Cardinal.{w}) : Cardinal.{w} :=
  sInf {κ : Cardinal.{w} | HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ}

/-- Definitional unfolding of `StructureClass.univNumberPair`. -/
theorem univNumberPair_def (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L)
    (embedCard univCard : Cardinal.{w}) :
    univNumberPair 𝔨₁ 𝔨₂ embedCard univCard =
      sInf {κ : Cardinal.{w} | HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ} := by exact rfl

/-- The universality number $\mathrm{univ}(\mathrm{embedCard}, \mathrm{univCard}, \mathfrak{k})$ of
a single structure class $\mathfrak{k}$. -/
noncomputable def univNumber (𝔨 : StructureClass.{u, v, w} L)
    (embedCard univCard : Cardinal.{w}) : Cardinal.{w} :=
  univNumberPair 𝔨 𝔨 embedCard univCard

/-- Definitional unfolding of `StructureClass.univNumber`. -/
theorem univNumber_def (𝔨 : StructureClass.{u, v, w} L)
    (embedCard univCard : Cardinal.{w}) :
    𝔨.univNumber embedCard univCard = univNumberPair 𝔨 𝔨 embedCard univCard := by exact rfl

/-- The universality spectrum $\mathrm{Univ}(\mathfrak{k})$ of cardinals $\lambda$ at which
$\mathfrak{k}$ admits a universal family of size at most $1$. -/
def univSpectrum (𝔨 : StructureClass.{u, v, w} L) : Set Cardinal.{w} :=
  {lam : Cardinal.{w} | HasUniversalPair 𝔨 𝔨 lam lam}

/-- Definitional unfolding of `StructureClass.univSpectrum`. -/
theorem univSpectrum_def (𝔨 : StructureClass.{u, v, w} L) :
    𝔨.univSpectrum = {lam : Cardinal.{w} | HasUniversalPair 𝔨 𝔨 lam lam} := by exact rfl

@[simp, grind =]
theorem mem_univSpectrum_iff (𝔨 : StructureClass.{u, v, w} L) (lam : Cardinal.{w}) :
    lam ∈ 𝔨.univSpectrum ↔ HasUniversalPair 𝔨 𝔨 lam lam := Iff.rfl

/-- Joint universality is monotone in both the target model size bound `univCard` and the family
index cardinality bound $\kappa$. -/
theorem HasJointlyUniversalPair.mono_card {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard₁ univCard₂ κ₁ κ₂ : Cardinal.{w}}
    (h : HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard₁ κ₁)
    (huniv : univCard₁ ≤ univCard₂) (hκ : κ₁ ≤ κ₂) :
    HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard₂ κ₂ := by
  obtain ⟨ι, hι, M, instM, hM, hemb⟩ := h
  exact ⟨ι, hι.trans hκ, M, instM, fun i ↦ ⟨(hM i).1, (hM i).2.trans huniv⟩, hemb⟩

/-- Any cardinal $\kappa$ witnessing `HasJointlyUniversalPair` bounds `univNumberPair` above. -/
theorem univNumberPair_le {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard κ : Cardinal.{w}}
    (h : HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ) :
    univNumberPair 𝔨₁ 𝔨₂ embedCard univCard ≤ κ :=
  csInf_le (OrderBot.bddBelow _) h

/-- Any cardinal $\kappa$ witnessing `HasJointlyUniversalPair 𝔨 𝔨` bounds `univNumber` above. -/
theorem univNumber_le {𝔨 : StructureClass.{u, v, w} L}
    {embedCard univCard κ : Cardinal.{w}}
    (h : HasJointlyUniversalPair 𝔨 𝔨 embedCard univCard κ) :
    𝔨.univNumber embedCard univCard ≤ κ :=
  univNumberPair_le h

/-- Attainment of the minimum: whenever a jointly universal family exists for
$(\mathfrak{k}_1, \mathfrak{k}_2)$ at `(embedCard, univCard)`, a jointly universal family of
cardinality at most `univNumberPair 𝔨₁ 𝔨₂ embedCard univCard` exists. -/
theorem hasJointlyUniversalPair_univNumberPair {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard : Cardinal.{w}}
    (hex : ∃ κ, HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ) :
    HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard
      (univNumberPair 𝔨₁ 𝔨₂ embedCard univCard) := by
  obtain ⟨κ, hκ⟩ := hex
  exact csInf_mem (⟨κ, hκ⟩ : {κ | HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ}.Nonempty)

/-- Lower bound criterion on `univNumberPair`: if some jointly universal family exists and no family
of size `< χ₂` is jointly universal, then `χ₂ ≤ univNumberPair`. -/
theorem le_univNumberPair_of_not_hasJointlyUniversalPair {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard χ₂ : Cardinal.{w}}
    (hex : ∃ κ₀, HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ₀)
    (hnot : ∀ κ < χ₂, ¬ HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ) :
    χ₂ ≤ univNumberPair 𝔨₁ 𝔨₂ embedCard univCard :=
  le_csInf hex fun κ hκ ↦ not_lt.mp fun hlt ↦ hnot κ hlt hκ

/-- Existence of a jointly universal family when $K_{\mathfrak{k}_1} \subseteq K_{\mathfrak{k}_2}$,
`embedCard ≤ univCard`, and `L.Structure embedCard.out` is $w$-small (automatic whenever
`L : Language.{w, w}` or `L : Language.{0, 0}`). -/
theorem exists_hasJointlyUniversalPair_of_subset {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard : Cardinal.{w}} [Small.{w} (L.Structure embedCard.out)]
    (hsub : ∀ (N : Type w) [L.Structure N], 𝔨₁.Mem N → 𝔨₂.Mem N)
    (hle : embedCard ≤ univCard) :
    ∃ κ : Cardinal.{w}, HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ := by
  let S₀ := { s : L.Structure embedCard.out // @StructureClass.Mem L 𝔨₁ embedCard.out s }
  let eS : S₀ ≃ Shrink.{w} S₀ := equivShrink S₀
  let ι : Type w := Shrink.{w} S₀
  let instM : ∀ i : ι, L.Structure embedCard.out := fun i ↦ (eS.symm i).1
  refine ⟨#ι, ι, le_rfl, fun _ ↦ embedCard.out, instM, ?_, ?_⟩
  · intro i
    exact ⟨@hsub embedCard.out (instM i) (eS.symm i).2, (Cardinal.mk_out embedCard).le.trans hle⟩
  · intro N instN hN hcardN
    obtain ⟨e⟩ := Cardinal.eq.mp (hcardN.trans (Cardinal.mk_out embedCard).symm)
    let s : L.Structure embedCard.out := e.inducedStructure
    let iso : @Language.Equiv L N embedCard.out instN s := e.inducedStructureEquiv
    have hs₁ : @StructureClass.Mem L 𝔨₁ embedCard.out s := 𝔨₁.mem_of_equiv hN iso
    let i : ι := eS ⟨s, hs₁⟩
    have hiso_eq : (eS.symm i).1 = s := congrArg Subtype.val (eS.symm_apply_apply ⟨s, hs₁⟩)
    let iso' : @Language.Equiv L N embedCard.out instN (instM i) :=
      Eq.ndrec (motive := fun st ↦ @Language.Equiv L N embedCard.out instN st) iso hiso_eq.symm
    exact ⟨i, @Language.Equiv.toEmbedding L N embedCard.out instN (instM i) iso',
      @StructureClass.isStrongEmb_equiv L 𝔨₂ N embedCard.out instN (instM i) (hsub N hN) iso'⟩

/-- Unconditional lower bound on `univNumberPair` when $K_{\mathfrak{k}_1} \subseteq
K_{\mathfrak{k}_2}$ and `embedCard ≤ univCard` (with `Small.{w} (L.Structure embedCard.out)`,
automatic for `L : Language.{w, w}` and `L : Language.{0, 0}`). -/
theorem le_univNumberPair_of_forall_lt_not {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard χ₂ : Cardinal.{w}} [Small.{w} (L.Structure embedCard.out)]
    (hsub : ∀ (N : Type w) [L.Structure N], 𝔨₁.Mem N → 𝔨₂.Mem N)
    (hle : embedCard ≤ univCard)
    (hnot : ∀ κ < χ₂, ¬ HasJointlyUniversalPair 𝔨₁ 𝔨₂ embedCard univCard κ) :
    χ₂ ≤ univNumberPair 𝔨₁ 𝔨₂ embedCard univCard :=
  le_univNumberPair_of_not_hasJointlyUniversalPair
    (exists_hasJointlyUniversalPair_of_subset hsub hle) hnot

/-- If `1 < univNumberPair 𝔨₁ 𝔨₂ embedCard univCard`, then $(\mathfrak{k}_1, \mathfrak{k}_2)$
admits no universal model at `(embedCard, univCard)`. -/
theorem not_hasUniversalPair_of_one_lt_univNumberPair {𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L}
    {embedCard univCard : Cardinal.{w}}
    (hlt : 1 < univNumberPair 𝔨₁ 𝔨₂ embedCard univCard) :
    ¬ HasUniversalPair 𝔨₁ 𝔨₂ embedCard univCard :=
  fun h ↦ (hlt.trans_le (univNumberPair_le h)).false

/-- If `1 < 𝔨.univNumber lam lam`, then $\lambda \notin \mathrm{Univ}(\mathfrak{k})$. -/
theorem not_mem_univSpectrum_of_one_lt_univNumber {𝔨 : StructureClass.{u, v, w} L}
    {lam : Cardinal.{w}} (hlt : 1 < 𝔨.univNumber lam lam) :
    lam ∉ 𝔨.univSpectrum :=
  not_hasUniversalPair_of_one_lt_univNumberPair hlt

/-- Whenever $\mathfrak{k}$ admits at least one model of cardinality $\lambda$ (with
`Small.{w} (L.Structure lam.out)`), $\lambda \in \mathrm{Univ}(\mathfrak{k})$ iff
$\mathrm{univ}(\lambda, \lambda, \mathfrak{k}) = 1$. -/
theorem mem_univSpectrum_iff_univNumber_eq_one {𝔨 : StructureClass.{u, v, w} L}
    {lam : Cardinal.{w}} [Small.{w} (L.Structure lam.out)]
    (hne : ∃ (N : Type w) (_ : L.Structure N), 𝔨.Mem N ∧ #N = lam) :
    lam ∈ 𝔨.univSpectrum ↔ 𝔨.univNumber lam lam = 1 := by
  have hge1 : 1 ≤ 𝔨.univNumber lam lam := by
    refine le_univNumberPair_of_forall_lt_not (fun _ _ h ↦ h) le_rfl fun κ hκ hju ↦ ?_
    obtain rfl : κ = 0 := Cardinal.lt_one_iff.mp hκ
    obtain ⟨ι, hι, M, instM, -, huniv⟩ := hju
    obtain ⟨N₀, instN₀, hN₀, hcard₀⟩ := hne
    obtain ⟨i, -⟩ := @huniv N₀ instN₀ hN₀ hcard₀
    have hempty : IsEmpty ι := Cardinal.mk_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hι)
    exact hempty.false i
  refine ⟨fun hmem ↦ le_antisymm (univNumber_le hmem) hge1, fun heq ↦ ?_⟩
  have hju := hasJointlyUniversalPair_univNumberPair
    (exists_hasJointlyUniversalPair_of_subset (𝔨₁ := 𝔨) (𝔨₂ := 𝔨)
      (embedCard := lam) (univCard := lam) (fun _ _ h ↦ h) le_rfl)
  change HasJointlyUniversalPair 𝔨 𝔨 lam lam (𝔨.univNumber lam lam) at hju
  rwa [heq] at hju

/-! ### Upward-Preserved Predicates and First-Order Formulas -/

/-- An $I$-tuple semantic predicate $\Phi$ is $\mathfrak{k}$-upward preserved when every
$\mathfrak{k}$-strong embedding $f : M \hookrightarrow N$ between members of $\mathfrak{k}$ carries
tuples satisfying $\Phi_M$ to tuples satisfying $\Phi_N$. -/
def IsUpwardPreserved (𝔨 : StructureClass.{u, v, w} L) {I : Type*}
    (Φ : ∀ (M : Type w) [L.Structure M], (I → M) → Prop) : Prop :=
  ∀ {M N : Type w} [L.Structure M] [L.Structure N] {f : M ↪[L] N},
    𝔨.Mem M → 𝔨.Mem N → 𝔨.IsStrongEmb f → ∀ (a : I → M), Φ M a → Φ N (f ∘ a)

/-- Definitional unfolding of `StructureClass.IsUpwardPreserved`. -/
theorem isUpwardPreserved_def (𝔨 : StructureClass.{u, v, w} L) {I : Type*}
    (Φ : ∀ (M : Type w) [L.Structure M], (I → M) → Prop) :
    𝔨.IsUpwardPreserved Φ =
      (∀ {M N : Type w} [L.Structure M] [L.Structure N] {f : M ↪[L] N},
        𝔨.Mem M → 𝔨.Mem N → 𝔨.IsStrongEmb f → ∀ (a : I → M), Φ M a → Φ N (f ∘ a)) := by exact rfl

@[grind =]
theorem isUpwardPreserved_iff (𝔨 : StructureClass.{u, v, w} L) {I : Type*}
    (Φ : ∀ (M : Type w) [L.Structure M], (I → M) → Prop) :
    𝔨.IsUpwardPreserved Φ ↔
      ∀ {M N : Type w} [L.Structure M] [L.Structure N] {f : M ↪[L] N},
        𝔨.Mem M → 𝔨.Mem N → 𝔨.IsStrongEmb f → ∀ (a : I → M), Φ M a → Φ N (f ∘ a) := Iff.rfl

/-- Pairwise upward preservation of semantic predicates $(\Phi_1, \Phi_2)$ across
$(\mathfrak{k}_1, \mathfrak{k}_2)$: whenever $M_1 \in K_{\mathfrak{k}_1}$,
$M_2 \in K_{\mathfrak{k}_2}$, and $f : M_1 \hookrightarrow M_2$ is $\mathfrak{k}_2$-strong,
$\Phi_1(M_1, a)$ implies $\Phi_2(M_2, f \circ a)$. -/
def IsUpwardPreservedPair (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L) {I : Type*}
    (Φ₁ Φ₂ : ∀ (M : Type w) [L.Structure M], (I → M) → Prop) : Prop :=
  ∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂] {f : M₁ ↪[L] M₂},
    𝔨₁.Mem M₁ → 𝔨₂.Mem M₂ → 𝔨₂.IsStrongEmb f → ∀ (a : I → M₁), Φ₁ M₁ a → Φ₂ M₂ (f ∘ a)

/-- Definitional unfolding of `StructureClass.IsUpwardPreservedPair`. -/
theorem isUpwardPreservedPair_def (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L) {I : Type*}
    (Φ₁ Φ₂ : ∀ (M : Type w) [L.Structure M], (I → M) → Prop) :
    IsUpwardPreservedPair 𝔨₁ 𝔨₂ Φ₁ Φ₂ =
      (∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂] {f : M₁ ↪[L] M₂},
        𝔨₁.Mem M₁ → 𝔨₂.Mem M₂ → 𝔨₂.IsStrongEmb f →
          ∀ (a : I → M₁), Φ₁ M₁ a → Φ₂ M₂ (f ∘ a)) := by exact rfl

@[grind =]
theorem isUpwardPreservedPair_iff (𝔨₁ 𝔨₂ : StructureClass.{u, v, w} L) {I : Type*}
    (Φ₁ Φ₂ : ∀ (M : Type w) [L.Structure M], (I → M) → Prop) :
    IsUpwardPreservedPair 𝔨₁ 𝔨₂ Φ₁ Φ₂ ↔
      ∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂] {f : M₁ ↪[L] M₂},
        𝔨₁.Mem M₁ → 𝔨₂.Mem M₂ → 𝔨₂.IsStrongEmb f →
          ∀ (a : I → M₁), Φ₁ M₁ a → Φ₂ M₂ (f ∘ a) := Iff.rfl

@[simp, grind =]
theorem isUpwardPreservedPair_self_iff (𝔨 : StructureClass.{u, v, w} L) {I : Type*}
    (Φ : ∀ (M : Type w) [L.Structure M], (I → M) → Prop) :
    IsUpwardPreservedPair 𝔨 𝔨 Φ Φ ↔ 𝔨.IsUpwardPreserved Φ := Iff.rfl

/-- Characterization of `IsUpwardPreserved` via $\mathcal{L}$-isomorphism invariance on
$\mathfrak{k}$ and upward preservation along $\mathfrak{k}$-strong substructures. -/
theorem isUpwardPreserved_iff_equiv_and_strongSub (𝔨 : StructureClass.{u, v, w} L) {I : Type*}
    (Φ : ∀ (M : Type w) [L.Structure M], (I → M) → Prop) :
    𝔨.IsUpwardPreserved Φ ↔
      (∀ {M N : Type w} [L.Structure M] [L.Structure N],
        𝔨.Mem M → ∀ (e : M ≃[L] N) (a : I → M), Φ M a → Φ N (e ∘ a)) ∧
      (∀ {N : Type w} [L.Structure N], 𝔨.Mem N →
        ∀ {S : L.Substructure N}, 𝔨.StrongSub S → ∀ (a : I → S),
          Φ S a → Φ N (S.subtype ∘ a)) := by
  constructor
  · intro h
    refine ⟨fun hM e a ha ↦ h hM (𝔨.mem_of_equiv hM e) (𝔨.isStrongEmb_equiv hM e) a ha, ?_⟩
    intro N _ hN S hS a ha
    exact h hS.1 hN hS.2 a ha
  · rintro ⟨heqv, hsub⟩ M N _ _ f hM hN hf a ha
    have hR : 𝔨.StrongSub f.toHom.range :=
      (𝔨.isStrongEmb_iff_strongSub_range hM hN f).mp hf
    have ha' : Φ f.toHom.range (f.equivRange ∘ a) := heqv hM f.equivRange a ha
    have hcomp : f.toHom.range.subtype ∘ (f.equivRange ∘ a) = f ∘ a := rfl
    exact hcomp ▸ hsub hN hR (f.equivRange ∘ a) ha'

/-- Conjunction of $\mathfrak{k}$-upward preserved predicates is $\mathfrak{k}$-upward preserved. -/
theorem IsUpwardPreserved.and {𝔨 : StructureClass.{u, v, w} L} {I : Type*}
    {Φ Ψ : ∀ (M : Type w) [L.Structure M], (I → M) → Prop}
    (hΦ : 𝔨.IsUpwardPreserved Φ) (hΨ : 𝔨.IsUpwardPreserved Ψ) :
    𝔨.IsUpwardPreserved (fun M _ a ↦ Φ M a ∧ Ψ M a) :=
  fun hM hN hf a ⟨h₁, h₂⟩ ↦ ⟨hΦ hM hN hf a h₁, hΨ hM hN hf a h₂⟩

/-- Disjunction of $\mathfrak{k}$-upward preserved predicates is $\mathfrak{k}$-upward preserved. -/
theorem IsUpwardPreserved.or {𝔨 : StructureClass.{u, v, w} L} {I : Type*}
    {Φ Ψ : ∀ (M : Type w) [L.Structure M], (I → M) → Prop}
    (hΦ : 𝔨.IsUpwardPreserved Φ) (hΨ : 𝔨.IsUpwardPreserved Ψ) :
    𝔨.IsUpwardPreserved (fun M _ a ↦ Φ M a ∨ Ψ M a) :=
  fun hM hN hf a h ↦ h.elim (fun h₁ ↦ Or.inl (hΦ hM hN hf a h₁))
    (fun h₂ ↦ Or.inr (hΨ hM hN hf a h₂))

/-- Arbitrary conjunction of $\mathfrak{k}$-upward preserved predicates is $\mathfrak{k}$-upward
preserved. -/
theorem IsUpwardPreserved.iInf {𝔨 : StructureClass.{u, v, w} L} {I J : Type*}
    {Φ : J → ∀ (M : Type w) [L.Structure M], (I → M) → Prop}
    (hΦ : ∀ j, 𝔨.IsUpwardPreserved (Φ j)) :
    𝔨.IsUpwardPreserved (fun M _ a ↦ ∀ j, Φ j M a) :=
  fun hM hN hf a h j ↦ hΦ j hM hN hf a (h j)

/-- Arbitrary disjunction of $\mathfrak{k}$-upward preserved predicates is $\mathfrak{k}$-upward
preserved. -/
theorem IsUpwardPreserved.iSup {𝔨 : StructureClass.{u, v, w} L} {I J : Type*}
    {Φ : J → ∀ (M : Type w) [L.Structure M], (I → M) → Prop}
    (hΦ : ∀ j, 𝔨.IsUpwardPreserved (Φ j)) :
    𝔨.IsUpwardPreserved (fun M _ a ↦ ∃ j, Φ j M a) :=
  fun hM hN hf a ⟨j, hj⟩ ↦ ⟨j, hΦ j hM hN hf a hj⟩

/-- A first-order $\mathcal{L}$-formula $\varphi$ in free variables $I$ is $\mathfrak{k}$-upward
preserved when its semantic realization is $\mathfrak{k}$-upward preserved. -/
def IsUpwardPreservedFormula (𝔨 : StructureClass.{u, v, w} L) {I : Type*}
    (φ : L.Formula I) : Prop :=
  𝔨.IsUpwardPreserved (fun _ _ a ↦ φ.Realize a)

/-- Definitional unfolding of `StructureClass.IsUpwardPreservedFormula`. -/
theorem isUpwardPreservedFormula_def (𝔨 : StructureClass.{u, v, w} L) {I : Type*}
    (φ : L.Formula I) :
    𝔨.IsUpwardPreservedFormula φ = 𝔨.IsUpwardPreserved (fun _ _ a ↦ φ.Realize a) := by exact rfl

@[grind =]
theorem isUpwardPreservedFormula_iff (𝔨 : StructureClass.{u, v, w} L) {I : Type*}
    (φ : L.Formula I) :
    𝔨.IsUpwardPreservedFormula φ ↔
      ∀ {M N : Type w} [L.Structure M] [L.Structure N] {f : M ↪[L] N},
        𝔨.Mem M → 𝔨.Mem N → 𝔨.IsStrongEmb f →
          ∀ (a : I → M), φ.Realize a → φ.Realize (f ∘ a) := Iff.rfl

/-- Every existential first-order formula is upward-preserved in every `StructureClass`. -/
theorem isUpwardPreservedFormula_of_isExistential (𝔨 : StructureClass.{u, v, w} L) {I : Type*}
    {φ : L.Formula I} (hφ : φ.IsExistential) :
    𝔨.IsUpwardPreservedFormula φ := by
  intro M N _ _ f _ _ _ a ha
  have hreal := hφ.realize_embedding f (v := a) (xs := default) ha
  rwa [Unique.eq_default (f ∘ default)] at hreal

/-- Every quantifier-free first-order formula is upward-preserved in every `StructureClass`. -/
theorem isUpwardPreservedFormula_of_isQF (𝔨 : StructureClass.{u, v, w} L) {I : Type*}
    {φ : L.Formula I} (hφ : φ.IsQF) :
    𝔨.IsUpwardPreservedFormula φ :=
  isUpwardPreservedFormula_of_isExistential 𝔨 hφ.isExistential

/-- Every first-order formula is upward-preserved in `ofTheoryElem T`. -/
theorem isUpwardPreservedFormula_ofTheoryElem (T : L.Theory) {I : Type*}
    (φ : L.Formula I) :
    (ofTheoryElem.{u, v, w} T).IsUpwardPreservedFormula φ := by
  intro M N _ _ f _ _ ⟨g, hg⟩ a ha
  have hcoe : (f ∘ a) = (g ∘ a) := funext fun i ↦ (DFunLike.congr_fun hg (a i)).symm
  rw [hcoe]
  exact (g.map_formula φ a).mpr ha

/-- When $T$ is complete, every first-order formula is upward-preserved in `ofTheory T`. -/
theorem isUpwardPreservedFormula_ofTheory_of_isComplete {T : L.Theory} (hT : T.IsComplete)
    {I : Type*} (φ : L.Formula I) :
    (ofTheory.{u, v, w} T).IsUpwardPreservedFormula φ := by
  rw [ofTheory_of_isComplete hT]
  exact isUpwardPreservedFormula_ofTheoryElem T φ

/-- Sharpness witness: over `Language.empty`, the universal formula $\forall y,\, x = y$ is not
upward-preserved in `ofTheorySub ∅`. -/
theorem not_isUpwardPreservedFormula_forall_eq_ofTheorySub_empty :
    ¬ (ofTheorySub.{0, 0, w} (∅ : Language.empty.Theory)).IsUpwardPreservedFormula
        (((Term.var (Sum.inl ()) : Language.empty.Term (Unit ⊕ Fin 1)).bdEqual
          (Term.var (Sum.inr 0))).all) := by
  let φ : Language.empty.Formula Unit :=
    ((Term.var (Sum.inl ()) : Language.empty.Term (Unit ⊕ Fin 1)).bdEqual
      (Term.var (Sum.inr 0))).all
  intro hup
  let M : Type w := PUnit.{w + 1}
  let N : Type w := ULift.{w} Bool
  let _ : Language.empty.Structure M := Language.emptyStructure
  let _ : Language.empty.Structure N := Language.emptyStructure
  let f : M ↪[Language.empty] N :=
    { toFun := fun _ ↦ ULift.up true
      inj' := fun _ _ _ ↦ Subsingleton.elim _ _
      map_fun' := fun fn _ ↦ Empty.elim fn
      map_rel' := fun r _ ↦ Empty.elim r }
  have hM : (ofTheorySub.{0, 0, w} (∅ : Language.empty.Theory)).Mem M :=
    ⟨inferInstance, Language.model_empty⟩
  have hN : (ofTheorySub.{0, 0, w} (∅ : Language.empty.Theory)).Mem N :=
    ⟨⟨ULift.up true⟩, Language.model_empty⟩
  have haM : φ.Realize (fun _ : Unit ↦ PUnit.unit) := by
    simp [φ, Formula.Realize]
  have haN : φ.Realize (f ∘ fun _ : Unit ↦ PUnit.unit) :=
    hup hM hN trivial (fun _ ↦ PUnit.unit) haM
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Fin.snoc_zero] at haN
  cases ULift.up.inj (haN (ULift.up false))

/-! ### Concrete Positive and Negative Universality Spectrum Witnesses -/

section ConcreteWitnesses

/-- Over `Language.empty`, every nonzero cardinal $\lambda$ belongs to
`univSpectrum (ofTheorySub ∅)`. -/
theorem mem_univSpectrum_ofTheorySub_empty_of_ne_zero {lam : Cardinal.{w}} (hlam : lam ≠ 0) :
    lam ∈ (ofTheorySub.{0, 0, w} (∅ : Language.empty.Theory)).univSpectrum := by
  let _ : Language.empty.Structure lam.out := Language.emptyStructure
  have hne : Nonempty lam.out := Cardinal.mk_ne_zero_iff.mp (by rwa [Cardinal.mk_out])
  refine HasUniversalPair.of_universal lam.out ⟨hne, Language.model_empty⟩
    (Cardinal.mk_out lam).le fun N instN _ hcardN ↦ ?_
  obtain ⟨e⟩ := Cardinal.eq.mp (hcardN.trans (Cardinal.mk_out lam).symm)
  exact ⟨{ toEmbedding := e.toEmbedding
           map_fun' := fun fn _ ↦ Empty.elim fn
           map_rel' := fun r _ ↦ Empty.elim r }, trivial⟩

/-- Over `Language.empty`, every infinite cardinal $\lambda$ belongs to
`univSpectrum (ofTheorySub ∅)`. -/
theorem mem_univSpectrum_ofTheorySub_empty {lam : Cardinal.{w}} (hlam : ℵ₀ ≤ lam) :
    lam ∈ (ofTheorySub.{0, 0, w} (∅ : Language.empty.Theory)).univSpectrum :=
  mem_univSpectrum_ofTheorySub_empty_of_ne_zero (Cardinal.aleph0_pos.trans_le hlam).ne'

/-- Over `Language.empty`, for every infinite cardinal $\lambda$, the universality number of
`ofTheorySub ∅` at $(\lambda, \lambda)$ equals $1$. -/
theorem univNumber_ofTheorySub_empty_eq_one {lam : Cardinal.{w}} (hlam : ℵ₀ ≤ lam) :
    (ofTheorySub.{0, 0, w} (∅ : Language.empty.Theory)).univNumber lam lam = 1 := by
  have hnz : lam ≠ 0 := (Cardinal.aleph0_pos.trans_le hlam).ne'
  have hne : Nonempty lam.out := Cardinal.mk_ne_zero_iff.mp (by rwa [Cardinal.mk_out])
  refine (mem_univSpectrum_iff_univNumber_eq_one
    (𝔨 := ofTheorySub.{0, 0, w} (∅ : Language.empty.Theory)) ?_).mp
    (mem_univSpectrum_ofTheorySub_empty.{w} hlam)
  exact ⟨lam.out, Language.emptyStructure,
    ⟨hne, @Language.model_empty _ _ Language.emptyStructure⟩, Cardinal.mk_out lam⟩

/-- Over `Theory.propFlagLanguage`, for any nonzero cardinal $\lambda$ and $\kappa < 2$,
`ofTheoryElem ∅` has no jointly universal family of size $\le \kappa$ at $(\lambda, \lambda)$. -/
theorem not_hasJointlyUniversalPair_ofTheoryElem_propFlag_of_lt_two {lam κ : Cardinal.{w}}
    (hlam : lam ≠ 0) (hκ : κ < 2) :
    ¬ HasJointlyUniversalPair
        (ofTheoryElem.{0, 0, w} (∅ : Theory.propFlagLanguage.Theory))
        (ofTheoryElem.{0, 0, w} (∅ : Theory.propFlagLanguage.Theory)) lam lam κ := by
  rintro ⟨ι, hι, M, instM, -, huniv⟩
  have hne : Nonempty lam.out := Cardinal.mk_ne_zero_iff.mp (by rwa [Cardinal.mk_out])
  have hcard : #(lam.out) = lam := Cardinal.mk_out lam
  let instT : Theory.propFlagLanguage.Structure lam.out := Theory.propFlagTrueStructure lam.out
  let instF : Theory.propFlagLanguage.Structure lam.out := Theory.propFlagFalseStructure lam.out
  obtain ⟨i₁, _, g₁, _⟩ := @huniv lam.out instT ⟨hne, @Language.model_empty _ _ instT⟩ hcard
  obtain ⟨i₂, _, g₂, _⟩ := @huniv lam.out instF ⟨hne, @Language.model_empty _ _ instF⟩ hcard
  have htrue₁ : @Sentence.Realize _ (M i₁) (instM i₁) Theory.propFlagSentence :=
    (@ElementaryEmbedding.map_sentence _ _ _ instT (instM i₁) g₁ Theory.propFlagSentence).mp
      ((@Theory.realize_propFlagSentence_iff lam.out instT).mpr trivial)
  have hfalse₂ : ¬ @Sentence.Realize _ (M i₂) (instM i₂) Theory.propFlagSentence := fun h2 ↦
    (@Theory.realize_propFlagSentence_iff lam.out instF).mp
      ((@ElementaryEmbedding.map_sentence _ _ _ instF (instM i₂) g₂ Theory.propFlagSentence).mpr h2)
  have hne_i : i₁ ≠ i₂ := fun heq ↦ hfalse₂ (heq ▸ htrue₁)
  let j : ULift.{w} Bool → ι := fun b ↦ if b.down then i₁ else i₂
  have hinj : Function.Injective j := by
    rintro ⟨b₁⟩ ⟨b₂⟩ hjb
    cases b₁ <;> cases b₂
    · rfl
    · exact (hne_i.symm hjb).elim
    · exact (hne_i hjb).elim
    · rfl
  have h2le : (2 : Cardinal.{w}) ≤ #ι := by
    have hcard_bool : #(ULift.{w} Bool) = (2 : Cardinal.{w}) := by simp
    rw [← hcard_bool]
    exact Cardinal.mk_le_of_injective hinj
  exact (h2le.trans hι).not_gt hκ

/-- Over `Theory.propFlagLanguage`, for any infinite cardinal $\lambda$, `ofTheoryElem ∅` admits
no single universal model of cardinality $\lambda$. -/
theorem not_hasUniversalPair_ofTheoryElem_propFlag {lam : Cardinal.{w}} (hlam : ℵ₀ ≤ lam) :
    ¬ HasUniversalPair
        (ofTheoryElem.{0, 0, w} (∅ : Theory.propFlagLanguage.Theory))
        (ofTheoryElem.{0, 0, w} (∅ : Theory.propFlagLanguage.Theory)) lam lam :=
  not_hasJointlyUniversalPair_ofTheoryElem_propFlag_of_lt_two
    (Cardinal.aleph0_pos.trans_le hlam).ne' Cardinal.one_lt_two

/-- Over `Theory.propFlagLanguage`, no infinite cardinal $\lambda$ belongs to
`univSpectrum (ofTheoryElem ∅)`. -/
theorem not_mem_univSpectrum_ofTheoryElem_propFlag {lam : Cardinal.{w}} (hlam : ℵ₀ ≤ lam) :
    lam ∉ (ofTheoryElem.{0, 0, w} (∅ : Theory.propFlagLanguage.Theory)).univSpectrum :=
  not_hasUniversalPair_ofTheoryElem_propFlag hlam

/-- Over `Theory.propFlagLanguage`, for any nonzero cardinal $\lambda$, the two-element family
consisting of the flag-true and flag-false models on `lam.out` is jointly universal for
`ofTheoryElem ∅` at $(\lambda, \lambda)$. -/
theorem hasJointlyUniversalPair_ofTheoryElem_propFlag_two {lam : Cardinal.{w}} (hlam : lam ≠ 0) :
    HasJointlyUniversalPair
      (ofTheoryElem.{0, 0, w} (∅ : Theory.propFlagLanguage.Theory))
      (ofTheoryElem.{0, 0, w} (∅ : Theory.propFlagLanguage.Theory)) lam lam 2 := by
  have hne : Nonempty lam.out := Cardinal.mk_ne_zero_iff.mp (by rwa [Cardinal.mk_out])
  let ι : Type w := ULift.{w} Bool
  let instM : ι → Theory.propFlagLanguage.Structure lam.out :=
    fun b ↦ if b.down then Theory.propFlagTrueStructure lam.out
      else Theory.propFlagFalseStructure lam.out
  refine ⟨ι, by simp [ι], fun _ ↦ lam.out, instM, ?_, ?_⟩
  · intro b
    exact ⟨⟨hne, @Language.model_empty _ _ (instM b)⟩, (Cardinal.mk_out lam).le⟩
  · intro N instN hN hcardN
    obtain ⟨e⟩ := Cardinal.eq.mp (hcardN.trans (Cardinal.mk_out lam).symm)
    by_cases hP : N ⊨ Theory.propFlagSentence
    · let b : ι := ULift.up true
      let _ : Theory.propFlagLanguage.Structure lam.out := instM b
      let iso : N ≃[Theory.propFlagLanguage] lam.out :=
        { toEquiv := e
          map_fun' := fun fn _ ↦ Empty.elim fn
          map_rel' := fun {n} r x ↦ by
            match n, r with
            | 0, () =>
              have hNrel : Structure.RelMap (L := Theory.propFlagLanguage) (M := N) (n := 0) () x :=
                (congrArg (Structure.RelMap (L := Theory.propFlagLanguage) (M := N) (n := 0) ())
                  (Subsingleton.elim x finZeroElim)).mpr
                  ((Theory.realize_propFlagSentence_iff N).mp hP)
              exact ⟨fun _ ↦ hNrel, fun _ ↦ trivial⟩
            | _ + 1, r => exact Empty.elim r }
      exact ⟨b, iso.toEmbedding, iso.toElementaryEmbedding, Embedding.ext fun _ ↦ rfl⟩
    · let b : ι := ULift.up false
      let _ : Theory.propFlagLanguage.Structure lam.out := instM b
      let iso : N ≃[Theory.propFlagLanguage] lam.out :=
        { toEquiv := e
          map_fun' := fun fn _ ↦ Empty.elim fn
          map_rel' := fun {n} r x ↦ by
            match n, r with
            | 0, () =>
              have hNrel :
                  ¬ Structure.RelMap (L := Theory.propFlagLanguage) (M := N) (n := 0) () x := by
                intro hx
                apply hP
                rw [Theory.realize_propFlagSentence_iff]
                exact (congrArg
                  (Structure.RelMap (L := Theory.propFlagLanguage) (M := N) (n := 0) ())
                  (Subsingleton.elim finZeroElim x)).mpr hx
              exact ⟨False.elim, hNrel⟩
            | _ + 1, r => exact Empty.elim r }
      exact ⟨b, iso.toEmbedding, iso.toElementaryEmbedding, Embedding.ext fun _ ↦ rfl⟩

/-- Over `Theory.propFlagLanguage`, for every infinite cardinal $\lambda$, the exact universality
number of `ofTheoryElem ∅` at $(\lambda, \lambda)$ equals $2$. -/
theorem univNumber_ofTheoryElem_propFlag_eq_two {lam : Cardinal.{w}} (hlam : ℵ₀ ≤ lam) :
    (ofTheoryElem.{0, 0, w} (∅ : Theory.propFlagLanguage.Theory)).univNumber lam lam = 2 := by
  have hne : lam ≠ 0 := (Cardinal.aleph0_pos.trans_le hlam).ne'
  refine le_antisymm (univNumber_le (hasJointlyUniversalPair_ofTheoryElem_propFlag_two hne)) ?_
  exact le_univNumberPair_of_not_hasJointlyUniversalPair
    ⟨2, hasJointlyUniversalPair_ofTheoryElem_propFlag_two hne⟩
    (fun κ hκ ↦ not_hasJointlyUniversalPair_ofTheoryElem_propFlag_of_lt_two hne hκ)

end ConcreteWitnesses

end StructureClass

end StructureClasses

end PaperLib.FirstOrder.Language
