module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Computability.NFA
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Opposites
import Mathlib.Algebra.Order.Kleene
import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Finite.Set
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Myhill-Nerode Theorem, Syntactic Monoid, Brzozowski Derivatives, and Minimization

This module develops the classical algebraic and coalgebraic theory of regular languages over an
arbitrary alphabet `α : Type u` using standard Lean axioms only:

1. **Myhill-Nerode right congruence** (`myhillNerodeRightCongr`): the right-invariant equivalence
   relation `u ≡_L v ↔ ∀ w, u ++ w ∈ L ↔ v ++ w ∈ L` on `List α`, its identification with equality
   of left quotients `L.leftQuotient u = L.leftQuotient v`, and Boolean closure properties.
2. **Syntactic congruence and syntactic monoid** (`syntacticMonoidCongr`, `SyntacticMonoid`):
   the coarsest two-sided congruence on `FreeMonoid α` saturating `L`, the quotient monoid
   `SyntacticMonoid L` equipped with its canonical surjective `MonoidHom` (`syntacticHom`),
   language recognition (`RecognizesLanguage`), and the universal/minimality property among
   all recognizing monoids (`syntacticMonoid_universal`).
3. **Canonical minimal DFA, uniqueness, and Myhill-Nerode TFAE** (`myhillNerodeDFA`,
   `IsReachableDFA`, `IsReducedDFA`, `IsMinimalDFA`, `DFAIso`, `myhillNerode_tfae`,
   `myhillNerode_minimalDFA_uniqueness`, `myhillNerode_card_le`): the canonical quotient automaton,
   isomorphism with `Language.toDFA`, the four-way equivalence between regularity, finite
   Myhill-Nerode index, finite syntactic monoid, and finite monoid recognizability, state-count
   optimality, and uniqueness of minimal DFAs up to unique isomorphism.
4. **Brzozowski derivatives and double-reversal minimization** (`brzozowskiDeriv`,
   `brzozowskiWordDeriv`, `brzozowskiDerivative_finiteQuotient`, `reachableSubDFA`,
   `brzozowskiRevDet`, `brzozowskiMinimize`): the full calculus of left-quotient derivatives
   (`0`, `1`, `{[a]}`, `+`, `⊓`, `ᶜ`, `*` with nullability split, `∗`, words), Brzozowski's
   finiteness theorem, and Brzozowski's double-reversal minimization theorem proving that
   `brzozowskiMinimize M` is minimal, language-preserving, and uniquely isomorphic to
   `myhillNerodeDFA M.accepts`.
5. **Pumping lemma and concrete witnesses** (`pumping_lemma_regular`, `anbnLanguage`,
   `primeUnaryLanguage`, `evenParityLanguage`, `evenParityDFA`): the regular pumping lemma,
   non-regularity proofs for `{a^n b^n}` and `{a^p : p prime}`, and an explicit minimal 2-state
   even-parity automaton witnessing non-vacuity of all main definitions and theorems.

## Main declarations

* `Computability.MyhillKernelLamport.myhillNerodeRightCongr`
* `Computability.MyhillKernelLamport.syntacticMonoidCongr`
* `Computability.MyhillKernelLamport.SyntacticMonoid`
* `Computability.MyhillKernelLamport.syntacticMonoid_universal`
* `Computability.MyhillKernelLamport.myhillNerodeDFA`
* `Computability.MyhillKernelLamport.IsReachableDFA`
* `Computability.MyhillKernelLamport.IsReducedDFA`
* `Computability.MyhillKernelLamport.IsMinimalDFA`
* `Computability.MyhillKernelLamport.DFAIso`
* `Computability.MyhillKernelLamport.myhillNerodeDFAIsoToDFA`
* `Computability.MyhillKernelLamport.myhillNerode_tfae`
* `Computability.MyhillKernelLamport.myhillNerode_minimalDFA_uniqueness`
* `Computability.MyhillKernelLamport.myhillNerode_card_le`
* `Computability.MyhillKernelLamport.brzozowskiDeriv`
* `Computability.MyhillKernelLamport.brzozowskiWordDeriv`
* `Computability.MyhillKernelLamport.brzozowskiDerivative_finiteQuotient`
* `Computability.MyhillKernelLamport.reachableSubDFA`
* `Computability.MyhillKernelLamport.brzozowskiRevDet`
* `Computability.MyhillKernelLamport.brzozowskiMinimize`
* `Computability.MyhillKernelLamport.pumping_lemma_regular`
* `Computability.MyhillKernelLamport.anbnLanguage`
* `Computability.MyhillKernelLamport.primeUnaryLanguage`
* `Computability.MyhillKernelLamport.evenParityLanguage`

## Source correspondence

This module corresponds 1-to-1 with its companion TeX outline
`SyntacticMonoidBrzozowski.tex`
(Sections `\label{mnb-sec-mn}`, `\label{mnb-sec-syntactic}`, `\label{mnb-sec-minimal}`,
`\label{mnb-sec-brzozowski}`, and `\label{mnb-sec-pumping}`).

## Formalization notes

None.
-/

public section

universe u v w z

namespace Computability.MyhillKernelLamport

/-! ### Section 1: Myhill-Nerode Right Congruence -/

section MyhillNerodeRightCongr

variable {α : Type u}

/-- The Myhill-Nerode right congruence associated to a language `L`: two words `u` and `v` are
equivalent if they admit the exact same set of accepting suffixes in `L`. -/
def myhillNerodeRightCongr (L : Language α) : Setoid (List α) where
  r u v := ∀ w : List α, u ++ w ∈ L ↔ v ++ w ∈ L
  iseqv :=
    { refl := fun _ _ => Iff.rfl
      symm := fun h w => (h w).symm
      trans := fun h₁ h₂ w => (h₁ w).trans (h₂ w) }

@[simp]
theorem myhillNerodeRightCongr_iff (L : Language α) (u v : List α) :
    (myhillNerodeRightCongr L).r u v ↔ ∀ w : List α, u ++ w ∈ L ↔ v ++ w ∈ L :=
  Iff.rfl

/-- Two words are Myhill-Nerode equivalent for `L` iff they determine the same left quotient. -/
theorem myhillNerodeRightCongr_iff_leftQuotient (L : Language α) (u v : List α) :
    (myhillNerodeRightCongr L).r u v ↔ L.leftQuotient u = L.leftQuotient v := by
  simp only [myhillNerodeRightCongr_iff, Language.ext_iff, Language.mem_leftQuotient]

/-- The Myhill-Nerode equivalence relation is right-invariant under word concatenation. -/
theorem myhillNerodeRightCongr_right_invariant (L : Language α) {u v : List α}
    (h : (myhillNerodeRightCongr L).r u v) (w : List α) :
    (myhillNerodeRightCongr L).r (u ++ w) (v ++ w) := by
  intro t
  simpa only [List.append_assoc] using h (w ++ t)

/-- Right-invariance of `myhillNerodeRightCongr` under appending a single symbol. -/
theorem myhillNerodeRightCongr_append_singleton (L : Language α) {u v : List α}
    (h : (myhillNerodeRightCongr L).r u v) (a : α) :
    (myhillNerodeRightCongr L).r (u ++ [a]) (v ++ [a]) :=
  myhillNerodeRightCongr_right_invariant L h [a]

/-- Myhill-Nerode equivalent words have identical membership in `L`. -/
theorem myhillNerodeRightCongr_mem_iff (L : Language α) {u v : List α}
    (h : (myhillNerodeRightCongr L).r u v) : u ∈ L ↔ v ∈ L := by
  simpa only [List.append_nil] using h []

/-- Complementing a language preserves its Myhill-Nerode right congruence. -/
@[simp]
theorem myhillNerodeRightCongr_compl (L : Language α) :
    myhillNerodeRightCongr Lᶜ = myhillNerodeRightCongr L := by
  ext u v
  simp only [myhillNerodeRightCongr_iff]
  exact forall_congr' fun _ => not_iff_not

/-- Words equivalent for both `L₁` and `L₂` are equivalent for their intersection `L₁ ⊓ L₂`. -/
theorem myhillNerodeRightCongr_inf {L₁ L₂ : Language α} {u v : List α}
    (h₁ : (myhillNerodeRightCongr L₁).r u v) (h₂ : (myhillNerodeRightCongr L₂).r u v) :
    (myhillNerodeRightCongr (L₁ ⊓ L₂)).r u v := fun w =>
  and_congr (h₁ w) (h₂ w)

/-- Words equivalent for both `L₁` and `L₂` are equivalent for their union `L₁ + L₂`. -/
theorem myhillNerodeRightCongr_add {L₁ L₂ : Language α} {u v : List α}
    (h₁ : (myhillNerodeRightCongr L₁).r u v) (h₂ : (myhillNerodeRightCongr L₂).r u v) :
    (myhillNerodeRightCongr (L₁ + L₂)).r u v := fun w => by
  simp only [Language.mem_add]
  exact or_congr (h₁ w) (h₂ w)

/-- The quotient of `List α` by `myhillNerodeRightCongr L` is canonically equivalent to the
set of left quotients `Set.range L.leftQuotient`. -/
noncomputable def myhillNerodeQuotientEquivLeftQuotient (L : Language α) :
    Quotient (myhillNerodeRightCongr L) ≃ Set.range L.leftQuotient := by
  refine Equiv.ofBijective
    (Quotient.lift (fun u => (⟨L.leftQuotient u, ⟨u, rfl⟩⟩ : Set.range L.leftQuotient))
      (fun u v h => Subtype.ext ((myhillNerodeRightCongr_iff_leftQuotient L u v).mp h)))
    ⟨fun q₁ q₂ hq => Quotient.inductionOn₂ q₁ q₂
      (fun u v h => Quotient.sound ((myhillNerodeRightCongr_iff_leftQuotient L u v).mpr
        (congrArg Subtype.val h))) hq,
     fun ⟨_, u, hu⟩ => ⟨Quotient.mk (myhillNerodeRightCongr L) u, Subtype.ext hu⟩⟩

@[simp]
theorem myhillNerodeQuotientEquivLeftQuotient_mk (L : Language α) (u : List α) :
    (myhillNerodeQuotientEquivLeftQuotient L (Quotient.mk (myhillNerodeRightCongr L) u)).val =
      L.leftQuotient u := by
  unfold myhillNerodeQuotientEquivLeftQuotient; rfl

end MyhillNerodeRightCongr

/-! ### Section 2: Syntactic Congruence and Syntactic Monoid -/

section SyntacticMonoid

variable {α : Type u}

/-- The two-sided syntactic congruence `∼_L` on `FreeMonoid α`: two words `u` and `v` are
syntactically congruent if `x ++ u ++ y ∈ L ↔ x ++ v ++ y ∈ L` for all contexts `(x, y)`. -/
def syntacticMonoidCongr (L : Language α) : Con (FreeMonoid α) where
  r u v := ∀ x y : List α, x ++ u.toList ++ y ∈ L ↔ x ++ v.toList ++ y ∈ L
  iseqv :=
    { refl := fun _ _ _ => Iff.rfl
      symm := fun h x y => (h x y).symm
      trans := fun h₁ h₂ x y => (h₁ x y).trans (h₂ x y) }
  mul' := by
    intro u₁ u₂ v₁ v₂ hu hv x y
    simp only [FreeMonoid.toList_mul]
    have h₁ : x ++ (u₁.toList ++ v₁.toList) ++ y ∈ L ↔
        x ++ (u₂.toList ++ v₁.toList) ++ y ∈ L := by
      simpa only [List.append_assoc] using hu x (v₁.toList ++ y)
    have h₂ : x ++ (u₂.toList ++ v₁.toList) ++ y ∈ L ↔
        x ++ (u₂.toList ++ v₂.toList) ++ y ∈ L := by
      simpa only [List.append_assoc] using hv (x ++ u₂.toList) y
    exact h₁.trans h₂

@[simp]
theorem syntacticMonoidCongr_iff (L : Language α) (u v : FreeMonoid α) :
    syntacticMonoidCongr L u v ↔
      ∀ x y : List α, x ++ u.toList ++ y ∈ L ↔ x ++ v.toList ++ y ∈ L :=
  Iff.rfl

/-- Syntactic congruence refines the Myhill-Nerode right congruence. -/
theorem syntacticMonoidCongr_le_myhillNerode (L : Language α) {u v : List α}
    (h : syntacticMonoidCongr L (FreeMonoid.ofList u) (FreeMonoid.ofList v)) :
    (myhillNerodeRightCongr L).r u v := by
  intro w
  simpa only [List.nil_append, FreeMonoid.toList_ofList] using h [] w

/-- Complementing a language preserves its syntactic congruence. -/
@[simp]
theorem syntacticMonoidCongr_compl (L : Language α) :
    syntacticMonoidCongr Lᶜ = syntacticMonoidCongr L := by
  ext u v
  simp only [syntacticMonoidCongr_iff]
  exact forall₂_congr fun _ _ => not_iff_not

/-- The syntactic monoid of a language `L`, defined as the quotient of `FreeMonoid α` by its
syntactic congruence `syntacticMonoidCongr L`. It inherits a canonical `Monoid` instance from
`Con.monoid`. -/
abbrev SyntacticMonoid (L : Language α) : Type u :=
  (syntacticMonoidCongr L).Quotient

/-- The canonical surjective monoid homomorphism from `FreeMonoid α` onto `SyntacticMonoid L`. -/
def syntacticHom (L : Language α) : FreeMonoid α →* SyntacticMonoid L :=
  (syntacticMonoidCongr L).mk'

@[simp]
theorem syntacticHom_apply (L : Language α) (w : FreeMonoid α) :
    syntacticHom L w = (w : SyntacticMonoid L) := by
  unfold syntacticHom; rfl

/-- The canonical homomorphism `syntacticHom L` is surjective. -/
theorem syntacticHom_surjective (L : Language α) :
    Function.Surjective (syntacticHom L) :=
  Con.mk'_surjective

/-- A monoid homomorphism `φ : FreeMonoid α →* M` together with an accepting subset `P : Set M`
recognizes a language `L` if membership in `L` is the preimage of `P` under `φ`. -/
def RecognizesLanguage {M : Type v} [Monoid M] (φ : FreeMonoid α →* M) (P : Set M)
    (L : Language α) : Prop :=
  ∀ w : List α, w ∈ L ↔ φ (FreeMonoid.ofList w) ∈ P

@[simp]
theorem recognizesLanguage_iff {M : Type v} [Monoid M] (φ : FreeMonoid α →* M) (P : Set M)
    (L : Language α) :
    RecognizesLanguage φ P L ↔ ∀ w : List α, w ∈ L ↔ φ (FreeMonoid.ofList w) ∈ P :=
  Iff.rfl

/-- A language `L : Language α` is recognized by a finite monoid if there exist a finite monoid
`M : Type u`, a homomorphism `φ : FreeMonoid α →* M`, and a subset `P : Set M` recognizing `L`. -/
def IsRecognizedByFiniteMonoid (L : Language α) : Prop :=
  ∃ (M : Type u) (_ : Monoid M) (_ : Finite M) (φ : FreeMonoid α →* M) (P : Set M),
    RecognizesLanguage φ P L

/-- Definitional unfolding of `IsRecognizedByFiniteMonoid`. -/
theorem isRecognizedByFiniteMonoid_def (L : Language α) :
    IsRecognizedByFiniteMonoid L =
      (∃ (M : Type u) (_ : Monoid M) (_ : Finite M) (φ : FreeMonoid α →* M) (P : Set M),
        RecognizesLanguage φ P L) := by
  unfold IsRecognizedByFiniteMonoid; rfl

/-- Characterization of `IsRecognizedByFiniteMonoid`. -/
@[simp]
theorem isRecognizedByFiniteMonoid_iff (L : Language α) :
    IsRecognizedByFiniteMonoid L ↔
      ∃ (M : Type u) (_ : Monoid M) (_ : Finite M) (φ : FreeMonoid α →* M) (P : Set M),
        RecognizesLanguage φ P L := by
  unfold IsRecognizedByFiniteMonoid; exact Iff.rfl

/-- The canonical accepting subset of `SyntacticMonoid L` consisting of images of words in `L`. -/
def syntacticAcceptSet (L : Language α) : Set (SyntacticMonoid L) :=
  { q | ∃ w : List α, w ∈ L ∧ syntacticHom L (FreeMonoid.ofList w) = q }

/-- Definitional unfolding of `syntacticAcceptSet`. -/
theorem syntacticAcceptSet_def (L : Language α) :
    syntacticAcceptSet L =
      { q | ∃ w : List α, w ∈ L ∧ syntacticHom L (FreeMonoid.ofList w) = q } := by
  unfold syntacticAcceptSet; rfl

/-- Membership characterization for `syntacticAcceptSet L`. -/
@[simp]
theorem mem_syntacticAcceptSet (L : Language α) (q : SyntacticMonoid L) :
    q ∈ syntacticAcceptSet L ↔ ∃ w : List α, w ∈ L ∧ syntacticHom L (FreeMonoid.ofList w) = q := by
  unfold syntacticAcceptSet; exact Iff.rfl

/-- The canonical homomorphism `syntacticHom L` recognizes `L` via `syntacticAcceptSet L`. -/
theorem syntacticHom_recognizes (L : Language α) :
    RecognizesLanguage (syntacticHom L) (syntacticAcceptSet L) L := by
  intro w
  refine ⟨fun hw => ⟨w, hw, rfl⟩, ?_⟩
  rintro ⟨v, hv, hvw⟩
  have hcon := (Con.eq (syntacticMonoidCongr L)).mp (by simpa only [syntacticHom_apply] using hvw)
  have hmem : v ∈ L ↔ w ∈ L := by
    simpa only [List.nil_append, List.append_nil, FreeMonoid.toList_ofList] using hcon [] []
  exact hmem.mp hv

/-- The kernel of any monoid homomorphism recognizing `L` refines `syntacticMonoidCongr L`. -/
theorem ker_le_syntacticMonoidCongr {M : Type v} [Monoid M] {φ : FreeMonoid α →* M}
    {P : Set M} {L : Language α} (hrec : RecognizesLanguage φ P L) :
    Con.ker φ ≤ syntacticMonoidCongr L := by
  intro u v huv x y
  have heq : φ u = φ v := (Con.ker_rel φ).mp huv
  rw [hrec (x ++ u.toList ++ y), hrec (x ++ v.toList ++ y)]
  have hmap : φ (FreeMonoid.ofList (x ++ u.toList ++ y)) =
      φ (FreeMonoid.ofList (x ++ v.toList ++ y)) := by
    simp only [FreeMonoid.ofList_append, FreeMonoid.ofList_toList, map_mul, heq]
  rw [hmap]

/-- Universal and minimality property of the syntactic monoid: for every surjective monoid
homomorphism `φ : FreeMonoid α →* M` recognizing `L`, there exists a unique monoid homomorphism
`ψ : M →* SyntacticMonoid L` factoring `syntacticHom L` through `φ`, and `ψ` is surjective. -/
theorem syntacticMonoid_universal {M : Type v} [Monoid M] {φ : FreeMonoid α →* M}
    {P : Set M} {L : Language α} (hsurj : Function.Surjective φ)
    (hrec : RecognizesLanguage φ P L) :
    ∃! ψ : M →* SyntacticMonoid L, ψ.comp φ = syntacticHom L := by
  have hle : Con.ker φ ≤ syntacticMonoidCongr L := ker_le_syntacticMonoidCongr hrec
  let e : (Con.ker φ).Quotient ≃* M := Con.quotientKerEquivOfSurjective φ hsurj
  let ψ : M →* SyntacticMonoid L :=
    (Con.map (Con.ker φ) (syntacticMonoidCongr L) hle).comp e.symm.toMonoidHom
  have hfac : ψ.comp φ = syntacticHom L := by
    refine MonoidHom.ext fun w => ?_
    change (Con.map (Con.ker φ) (syntacticMonoidCongr L) hle) (e.symm (φ w)) = syntacticHom L w
    have hinv : e.symm (φ w) = (Con.ker φ).mk' w :=
      e.injective (by rw [e.apply_symm_apply]; rfl)
    rw [hinv]; rfl
  refine ⟨ψ, hfac, fun ψ' hψ' => MonoidHom.ext fun m => ?_⟩
  obtain ⟨w, rfl⟩ := hsurj m
  exact (DFunLike.congr_fun hψ' w).trans (DFunLike.congr_fun hfac w).symm

/-- Every homomorphism factoring `syntacticHom L` through a recognizing homomorphism is
surjective. -/
theorem syntacticMonoid_universal_surjective {M : Type v} [Monoid M] {φ : FreeMonoid α →* M}
    {L : Language α} {ψ : M →* SyntacticMonoid L} (hcomp : ψ.comp φ = syntacticHom L) :
    Function.Surjective ψ := by
  intro q
  obtain ⟨w, hw⟩ := syntacticHom_surjective L q
  exact ⟨φ w, by simpa only [MonoidHom.comp_apply] using (DFunLike.congr_fun hcomp w).trans hw⟩

/-- Any finite monoid recognizing `L` dominates `SyntacticMonoid L` in cardinality and forces
`SyntacticMonoid L` to be finite. -/
theorem syntacticMonoid_finite_and_card_le {M : Type v} [Monoid M] [Finite M]
    {φ : FreeMonoid α →* M} {P : Set M} {L : Language α} (hrec : RecognizesLanguage φ P L) :
    Finite (SyntacticMonoid L) ∧ Nat.card (SyntacticMonoid L) ≤ Nat.card M := by
  have hle : Con.ker φ ≤ syntacticMonoidCongr L := ker_le_syntacticMonoidCongr hrec
  let f : MonoidHom.mrange φ →* SyntacticMonoid L :=
    (Con.map (Con.ker φ) (syntacticMonoidCongr L) hle).comp
      (Con.quotientKerEquivRange φ).symm.toMonoidHom
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨w, rfl⟩ := syntacticHom_surjective L q
    refine ⟨⟨φ w, w, rfl⟩, ?_⟩
    change (Con.map (Con.ker φ) (syntacticMonoidCongr L) hle)
        ((Con.quotientKerEquivRange φ).symm ⟨φ w, w, rfl⟩) = syntacticHom L w
    have hinv : (Con.quotientKerEquivRange φ).symm ⟨φ w, w, rfl⟩ = (Con.ker φ).mk' w :=
      (Con.quotientKerEquivRange φ).injective
        (by rw [(Con.quotientKerEquivRange φ).apply_symm_apply]; rfl)
    rw [hinv]; rfl
  exact ⟨Finite.of_surjective f hf,
    (Nat.card_le_card_of_surjective f hf).trans
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)⟩

/-- Canonical surjection from `SyntacticMonoid L` onto `Quotient (myhillNerodeRightCongr L)`. -/
def syntacticMonoidToMyhillNerode (L : Language α) :
    SyntacticMonoid L → Quotient (myhillNerodeRightCongr L) :=
  fun q => Con.liftOn q (fun u => Quotient.mk (myhillNerodeRightCongr L) u.toList) fun u v h => by
    apply Quotient.sound
    exact syntacticMonoidCongr_le_myhillNerode L
      (by simpa only [FreeMonoid.ofList_toList] using h)

@[simp]
theorem syntacticMonoidToMyhillNerode_coe (L : Language α) (u : FreeMonoid α) :
    syntacticMonoidToMyhillNerode L (u : SyntacticMonoid L) =
      Quotient.mk (myhillNerodeRightCongr L) u.toList := by
  unfold syntacticMonoidToMyhillNerode; rfl

theorem syntacticMonoidToMyhillNerode_mk (L : Language α) (w : List α) :
    syntacticMonoidToMyhillNerode L (syntacticHom L (FreeMonoid.ofList w)) =
      Quotient.mk (myhillNerodeRightCongr L) w := by
  simp only [syntacticHom_apply, syntacticMonoidToMyhillNerode_coe]

/-- The canonical projection `syntacticMonoidToMyhillNerode L` is surjective. -/
theorem syntacticMonoidToMyhillNerode_surjective (L : Language α) :
    Function.Surjective (syntacticMonoidToMyhillNerode L) := fun q =>
  Quotient.inductionOn q fun w =>
    ⟨syntacticHom L (FreeMonoid.ofList w), syntacticMonoidToMyhillNerode_mk L w⟩

end SyntacticMonoid

/-! ### Section 3: Canonical Quotient DFA, Minimality, Uniqueness, and Myhill-Nerode TFAE -/

section MinimalDFA

variable {α : Type u} {σ : Type v} {τ : Type w} {ρ : Type z}

/-- The canonical Myhill-Nerode quotient DFA for a language `L` on
`Quotient (myhillNerodeRightCongr L)`. -/
def myhillNerodeDFA (L : Language α) : DFA α (Quotient (myhillNerodeRightCongr L)) where
  step q a :=
    Quotient.liftOn q (fun u => Quotient.mk (myhillNerodeRightCongr L) (u ++ [a])) fun _ _ h =>
      Quotient.sound (myhillNerodeRightCongr_append_singleton L h a)
  start := Quotient.mk (myhillNerodeRightCongr L) []
  accept :=
    { q | Quotient.liftOn q (fun u => u ∈ L) fun _ _ h =>
      propext (myhillNerodeRightCongr_mem_iff L h) }

@[simp]
theorem myhillNerodeDFA_start (L : Language α) :
    (myhillNerodeDFA L).start = Quotient.mk (myhillNerodeRightCongr L) [] := by
  unfold myhillNerodeDFA; rfl

@[simp]
theorem myhillNerodeDFA_step (L : Language α) (u : List α) (a : α) :
    (myhillNerodeDFA L).step (Quotient.mk (myhillNerodeRightCongr L) u) a =
      Quotient.mk (myhillNerodeRightCongr L) (u ++ [a]) := by
  unfold myhillNerodeDFA; rfl

@[simp]
theorem myhillNerodeDFA_mem_accept (L : Language α) (u : List α) :
    Quotient.mk (myhillNerodeRightCongr L) u ∈ (myhillNerodeDFA L).accept ↔ u ∈ L :=
  Iff.rfl

@[simp]
theorem myhillNerodeDFA_evalFrom (L : Language α) (u w : List α) :
    (myhillNerodeDFA L).evalFrom (Quotient.mk (myhillNerodeRightCongr L) u) w =
      Quotient.mk (myhillNerodeRightCongr L) (u ++ w) := by
  induction w generalizing u with
  | nil => simp only [DFA.evalFrom_nil, List.append_nil]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, myhillNerodeDFA_step, ih, List.append_assoc, List.singleton_append]

@[simp]
theorem myhillNerodeDFA_eval (L : Language α) (w : List α) :
    (myhillNerodeDFA L).eval w = Quotient.mk (myhillNerodeRightCongr L) w := by
  simpa only [DFA.eval, myhillNerodeDFA_start, List.nil_append] using
    myhillNerodeDFA_evalFrom L [] w

@[simp]
theorem myhillNerodeDFA_acceptsFrom (L : Language α) (u : List α) :
    (myhillNerodeDFA L).acceptsFrom (Quotient.mk (myhillNerodeRightCongr L) u) =
      L.leftQuotient u := by
  ext w
  simp only [DFA.mem_acceptsFrom, myhillNerodeDFA_evalFrom, myhillNerodeDFA_mem_accept,
    Language.mem_leftQuotient]

@[simp]
theorem myhillNerodeDFA_accepts (L : Language α) :
    (myhillNerodeDFA L).accepts = L := by
  ext w
  simp only [DFA.mem_accepts, myhillNerodeDFA_eval, myhillNerodeDFA_mem_accept]

/-- A DFA is reachable if every state is reached from the start state by some input word. -/
def IsReachableDFA (M : DFA α σ) : Prop :=
  Function.Surjective M.eval

@[simp]
theorem isReachableDFA_iff (M : DFA α σ) :
    IsReachableDFA M ↔ ∀ s : σ, ∃ w : List α, M.eval w = s :=
  Iff.rfl

/-- A DFA is reduced (observable) if distinct states accept distinct languages. -/
def IsReducedDFA (M : DFA α σ) : Prop :=
  Function.Injective M.acceptsFrom

@[simp]
theorem isReducedDFA_iff (M : DFA α σ) :
    IsReducedDFA M ↔ ∀ s₁ s₂ : σ, M.acceptsFrom s₁ = M.acceptsFrom s₂ → s₁ = s₂ :=
  Iff.rfl

/-- A DFA is minimal if it is both reachable and reduced. -/
def IsMinimalDFA (M : DFA α σ) : Prop :=
  IsReachableDFA M ∧ IsReducedDFA M

@[simp]
theorem isMinimalDFA_iff (M : DFA α σ) :
    IsMinimalDFA M ↔ IsReachableDFA M ∧ IsReducedDFA M :=
  Iff.rfl

/-- Every state of `myhillNerodeDFA L` is reachable from the initial state. -/
theorem myhillNerodeDFA_isReachable (L : Language α) :
    IsReachableDFA (myhillNerodeDFA L) := fun q =>
  Quotient.inductionOn q fun w => ⟨w, myhillNerodeDFA_eval L w⟩

/-- Distinct states of `myhillNerodeDFA L` accept distinct residual languages. -/
theorem myhillNerodeDFA_isReduced (L : Language α) :
    IsReducedDFA (myhillNerodeDFA L) := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂ q₁ q₂ (fun u v huv => Quotient.sound ?_) h
  exact (myhillNerodeRightCongr_iff_leftQuotient L u v).mpr
    (by simpa only [myhillNerodeDFA_acceptsFrom] using huv)

/-- The canonical Myhill-Nerode quotient DFA `myhillNerodeDFA L` is minimal. -/
theorem myhillNerodeDFA_isMinimal (L : Language α) :
    IsMinimalDFA (myhillNerodeDFA L) :=
  ⟨myhillNerodeDFA_isReachable L, myhillNerodeDFA_isReduced L⟩

/-- An isomorphism between two DFAs over the same alphabet `α`. -/
structure DFAIso (M : DFA α σ) (N : DFA α τ) where
  /-- Bijection between state spaces. -/
  toEquiv : σ ≃ τ
  /-- Preservation of the initial state. -/
  map_start : toEquiv M.start = N.start
  /-- Equivariance with respect to the transition function. -/
  map_step : ∀ (s : σ) (a : α), toEquiv (M.step s a) = N.step (toEquiv s) a
  /-- Preservation and reflection of accepting states. -/
  mem_accept_iff : ∀ s : σ, toEquiv s ∈ N.accept ↔ s ∈ M.accept

namespace DFAIso

/-- Two DFA isomorphisms are equal if their underlying state bijections agree pointwise. -/
@[ext]
theorem ext {M : DFA α σ} {N : DFA α τ} {e₁ e₂ : DFAIso M N}
    (h : ∀ s : σ, e₁.toEquiv s = e₂.toEquiv s) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; exact Equiv.ext h

/-- Identity DFA isomorphism. -/
def refl (M : DFA α σ) : DFAIso M M where
  toEquiv := Equiv.refl σ
  map_start := rfl
  map_step _ _ := rfl
  mem_accept_iff _ := Iff.rfl

@[simp]
theorem refl_toEquiv (M : DFA α σ) : (DFAIso.refl M).toEquiv = Equiv.refl σ := by
  unfold refl; rfl

/-- Inverse of a DFA isomorphism. -/
def symm {M : DFA α σ} {N : DFA α τ} (e : DFAIso M N) : DFAIso N M where
  toEquiv := e.toEquiv.symm
  map_start := e.toEquiv.injective (by rw [e.toEquiv.apply_symm_apply, e.map_start])
  map_step t a := e.toEquiv.injective
    (by rw [e.toEquiv.apply_symm_apply, e.map_step, e.toEquiv.apply_symm_apply])
  mem_accept_iff t := by
    simpa only [e.toEquiv.apply_symm_apply] using (e.mem_accept_iff (e.toEquiv.symm t)).symm

@[simp]
theorem symm_toEquiv {M : DFA α σ} {N : DFA α τ} (e : DFAIso M N) :
    e.symm.toEquiv = e.toEquiv.symm := by
  unfold symm; rfl

/-- Composition of DFA isomorphisms. -/
def trans {M : DFA α σ} {N : DFA α τ} {P : DFA α ρ}
    (e₁ : DFAIso M N) (e₂ : DFAIso N P) : DFAIso M P where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_start := by simp only [Equiv.trans_apply, e₁.map_start, e₂.map_start]
  map_step s a := by simp only [Equiv.trans_apply, e₁.map_step, e₂.map_step]
  mem_accept_iff s := by simp only [Equiv.trans_apply, e₂.mem_accept_iff, e₁.mem_accept_iff]

@[simp]
theorem trans_toEquiv {M : DFA α σ} {N : DFA α τ} {P : DFA α ρ}
    (e₁ : DFAIso M N) (e₂ : DFAIso N P) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by
  unfold trans; rfl

@[simp]
theorem map_evalFrom {M : DFA α σ} {N : DFA α τ} (e : DFAIso M N) (s : σ) (w : List α) :
    e.toEquiv (M.evalFrom s w) = N.evalFrom (e.toEquiv s) w := by
  induction w generalizing s with
  | nil => simp only [DFA.evalFrom_nil]
  | cons a w ih => rw [DFA.evalFrom_cons, DFA.evalFrom_cons, ← e.map_step, ih]

@[simp]
theorem map_eval {M : DFA α σ} {N : DFA α τ} (e : DFAIso M N) (w : List α) :
    e.toEquiv (M.eval w) = N.eval w := by
  simp only [DFA.eval, e.map_evalFrom, e.map_start]

/-- A DFA isomorphism preserves the residual language accepted from each state. -/
theorem acceptsFrom_eq {M : DFA α σ} {N : DFA α τ} (e : DFAIso M N) (s : σ) :
    N.acceptsFrom (e.toEquiv s) = M.acceptsFrom s := by
  ext w
  rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, ← e.map_evalFrom, e.mem_accept_iff]

/-- Isomorphic DFAs accept the exact same language. -/
theorem accepts_eq {M : DFA α σ} {N : DFA α τ} (e : DFAIso M N) :
    M.accepts = N.accepts := by
  ext w
  rw [DFA.mem_accepts, DFA.mem_accepts, ← e.map_eval, e.mem_accept_iff]

theorem isReachable_iff {M : DFA α σ} {N : DFA α τ} (e : DFAIso M N) :
    IsReachableDFA M ↔ IsReachableDFA N := by
  refine ⟨fun h t => ?_, fun h s => ?_⟩
  · obtain ⟨w, hw⟩ := h (e.toEquiv.symm t)
    exact ⟨w, by rw [← e.map_eval, hw, e.toEquiv.apply_symm_apply]⟩
  · obtain ⟨w, hw⟩ := h (e.toEquiv s)
    exact ⟨w, e.toEquiv.injective (by rw [e.map_eval, hw])⟩

theorem isReduced_iff {M : DFA α σ} {N : DFA α τ} (e : DFAIso M N) :
    IsReducedDFA M ↔ IsReducedDFA N := by
  refine ⟨fun h t₁ t₂ ht => e.toEquiv.symm.injective (h ?_),
    fun h s₁ s₂ hs => e.toEquiv.injective (h ?_)⟩
  · have ht₁ := e.acceptsFrom_eq (e.toEquiv.symm t₁)
    have ht₂ := e.acceptsFrom_eq (e.toEquiv.symm t₂)
    simp only [Equiv.apply_symm_apply] at ht₁ ht₂
    rw [← ht₁, ← ht₂, ht]
  · rw [e.acceptsFrom_eq, e.acceptsFrom_eq, hs]

theorem isMinimal_iff {M : DFA α σ} {N : DFA α τ} (e : DFAIso M N) :
    IsMinimalDFA M ↔ IsMinimalDFA N :=
  and_congr e.isReachable_iff e.isReduced_iff

end DFAIso

/-- Canonical isomorphism between `myhillNerodeDFA L` and Mathlib's left-quotient automaton
`L.toDFA`. -/
noncomputable def myhillNerodeDFAIsoToDFA (L : Language α) :
    DFAIso (myhillNerodeDFA L) L.toDFA where
  toEquiv := myhillNerodeQuotientEquivLeftQuotient L
  map_start := Subtype.ext (by
    rw [myhillNerodeDFA_start, myhillNerodeQuotientEquivLeftQuotient_mk,
      Language.leftQuotient_nil, Language.start_toDFA])
  map_step q a := Quotient.inductionOn q fun u => Subtype.ext (by
    rw [myhillNerodeDFA_step, myhillNerodeQuotientEquivLeftQuotient_mk, Language.step_toDFA,
      myhillNerodeQuotientEquivLeftQuotient_mk, Language.leftQuotient_append])
  mem_accept_iff q := Quotient.inductionOn q fun u => by
    rw [Language.mem_accept_toDFA, myhillNerodeQuotientEquivLeftQuotient_mk,
      Language.mem_leftQuotient, List.append_nil, myhillNerodeDFA_mem_accept]

/-- Underlying state equivalence of `myhillNerodeDFAIsoToDFA L`. -/
@[simp]
theorem myhillNerodeDFAIsoToDFA_toEquiv (L : Language α) :
    (myhillNerodeDFAIsoToDFA L).toEquiv = myhillNerodeQuotientEquivLeftQuotient L := by
  unfold myhillNerodeDFAIsoToDFA; rfl

/-- Canonical isomorphism from any minimal DFA accepting `L` to `myhillNerodeDFA L`. -/
noncomputable def minimalDFAIsoMyhillNerode {M : DFA α σ} {L : Language α}
    (hmin : IsMinimalDFA M) (hacc : M.accepts = L) :
    DFAIso M (myhillNerodeDFA L) := by
  have hfn : ∀ s : σ, ∃ w : List α, M.eval w = s := hmin.1
  let f : σ → Quotient (myhillNerodeRightCongr L) :=
    fun s => Quotient.mk (myhillNerodeRightCongr L) (Classical.choose (hfn s))
  have hf_eval : ∀ w : List α, f (M.eval w) = Quotient.mk (myhillNerodeRightCongr L) w := by
    intro w
    refine Quotient.sound ((myhillNerodeRightCongr_iff_leftQuotient L _ _).mpr ?_)
    rw [← hacc, Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply,
      Classical.choose_spec (hfn (M.eval w))]
  have hf_bij : Function.Bijective f := by
    refine ⟨fun s₁ s₂ hs => ?_, fun q => Quotient.inductionOn q fun w => ⟨M.eval w, hf_eval w⟩⟩
    obtain ⟨w₁, rfl⟩ := hmin.1 s₁
    obtain ⟨w₂, rfl⟩ := hmin.1 s₂
    rw [hf_eval w₁, hf_eval w₂] at hs
    have hq := (myhillNerodeRightCongr_iff_leftQuotient L w₁ w₂).mp (Quotient.exact hs)
    rw [← hacc, Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply] at hq
    exact hmin.2 hq
  refine
    { toEquiv := Equiv.ofBijective f hf_bij
      map_start := by
        simpa only [Equiv.ofBijective_apply, DFA.eval_nil, myhillNerodeDFA_start] using hf_eval []
      map_step := fun s a => by
        obtain ⟨w, rfl⟩ := hmin.1 s
        change f (M.step (M.eval w) a) = (myhillNerodeDFA L).step (f (M.eval w)) a
        rw [← DFA.eval_append_singleton, hf_eval (w ++ [a]), hf_eval w, myhillNerodeDFA_step]
      mem_accept_iff := fun s => by
        obtain ⟨w, rfl⟩ := hmin.1 s
        change f (M.eval w) ∈ (myhillNerodeDFA L).accept ↔ M.eval w ∈ M.accept
        rw [hf_eval w, myhillNerodeDFA_mem_accept, ← hacc, DFA.mem_accepts] }

/-- **Uniqueness of minimal DFAs**: any two minimal DFAs accepting the same language are
isomorphic via a unique DFA isomorphism. -/
theorem myhillNerode_minimalDFA_uniqueness {M : DFA α σ} {N : DFA α τ}
    (hM : IsMinimalDFA M) (hN : IsMinimalDFA N) (hacc : M.accepts = N.accepts) :
    ∃! _e : DFAIso M N, True := by
  let e : DFAIso M N :=
    (minimalDFAIsoMyhillNerode hM rfl).trans (minimalDFAIsoMyhillNerode hN hacc.symm).symm
  refine ⟨e, trivial, fun e' _ => ?_⟩
  ext s
  obtain ⟨w, rfl⟩ := hM.1 s
  rw [e'.map_eval, e.map_eval]

/-- State-count lower bound: the number of Myhill-Nerode equivalence classes of `L` is at most
the number of states of any finite DFA accepting `L`. -/
theorem myhillNerode_card_le [Finite σ] {L : Language α} (M : DFA α σ) (hM : M.accepts = L) :
    Nat.card (Quotient (myhillNerodeRightCongr L)) ≤ Nat.card σ := by
  let g : Quotient (myhillNerodeRightCongr L) → σ := fun q => M.eval q.out
  refine Nat.card_le_card_of_injective g fun q₁ q₂ h => ?_
  change M.eval q₁.out = M.eval q₂.out at h
  have hq : M.accepts.leftQuotient q₁.out = M.accepts.leftQuotient q₂.out := by
    rw [Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, h]
  rw [hM] at hq
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  exact Quotient.sound ((myhillNerodeRightCongr_iff_leftQuotient L _ _).mpr hq)

/-- A minimal DFA achieves the exact minimum state count among all finite DFAs for its language. -/
theorem minimalDFA_card_le [Finite τ] {M : DFA α σ} {N : DFA α τ}
    (hM : IsMinimalDFA M) (hacc : M.accepts = N.accepts) :
    Nat.card σ ≤ Nat.card τ := by
  rw [Nat.card_congr (minimalDFAIsoMyhillNerode hM hacc).toEquiv]
  exact myhillNerode_card_le N rfl

/-- Conversely, a finite DFA whose state count does not exceed the Myhill-Nerode index of its
language is necessarily minimal. -/
theorem isMinimalDFA_of_card_le [Finite σ] (M : DFA α σ)
    (hcard : Nat.card σ ≤ Nat.card (Quotient (myhillNerodeRightCongr M.accepts))) :
    IsMinimalDFA M := by
  let g : Quotient (myhillNerodeRightCongr M.accepts) → σ := fun q => M.eval q.out
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ h
    change M.eval q₁.out = M.eval q₂.out at h
    have hq : M.accepts.leftQuotient q₁.out = M.accepts.leftQuotient q₂.out := by
      rw [Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, h]
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound ((myhillNerodeRightCongr_iff_leftQuotient M.accepts _ _).mpr hq)
  have hg_bij : Function.Bijective g := hg_inj.bijective_of_nat_card_le hcard
  refine ⟨fun s => let ⟨q, hq⟩ := hg_bij.2 s; ⟨q.out, hq⟩, fun s₁ s₂ hs => ?_⟩
  obtain ⟨q₁, rfl⟩ := hg_bij.2 s₁
  obtain ⟨q₂, rfl⟩ := hg_bij.2 s₂
  have hq : M.accepts.leftQuotient q₁.out = M.accepts.leftQuotient q₂.out := by
    rw [Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, hs]
  have hqeq : q₁ = q₂ := by
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound ((myhillNerodeRightCongr_iff_leftQuotient M.accepts _ _).mpr hq)
  rw [hqeq]

/-- Helper: the transition monoid homomorphism of a DFA into `(Function.End σ)ᵐᵒᵖ` recognizes
`M.accepts`. -/
private theorem dfa_transitionMonoid_recognizes (M : DFA α σ) :
    let φ : FreeMonoid α →* (Function.End σ)ᵐᵒᵖ :=
      FreeMonoid.lift (fun a => MulOpposite.op (fun s => M.step s a))
    let P : Set (Function.End σ)ᵐᵒᵖ := { f | f.unop M.start ∈ M.accept }
    RecognizesLanguage φ P M.accepts := by
  intro φ P w
  have heval : ∀ (u : List α) (s : σ), (φ (FreeMonoid.ofList u)).unop s = M.evalFrom s u := by
    intro u
    induction u with
    | nil =>
      intro s
      simp only [FreeMonoid.ofList_nil, map_one, MulOpposite.unop_one, DFA.evalFrom_nil]
      rfl
    | cons a u ih =>
      intro s
      simp only [FreeMonoid.ofList_cons, map_mul, MulOpposite.unop_mul, DFA.evalFrom_cons]
      have hof : (φ (FreeMonoid.of a)).unop s = M.step s a := by
        simp only [φ, FreeMonoid.lift_eval_of]; rfl
      change (φ (FreeMonoid.ofList u)).unop ((φ (FreeMonoid.of a)).unop s) =
        M.evalFrom (M.step s a) u
      rw [hof, ih]
  simp only [DFA.mem_accepts, DFA.eval, P, Set.mem_ofPred_eq, heval w M.start]

/-- **Myhill-Nerode Theorem (TFAE)**: for any language `L : Language α`, the following are
equivalent:
1. `L` is regular (`L.IsRegular`);
2. the Myhill-Nerode quotient `Quotient (myhillNerodeRightCongr L)` is finite;
3. the syntactic monoid `SyntacticMonoid L` is finite;
4. `L` is recognized by a finite monoid (`IsRecognizedByFiniteMonoid L`). -/
theorem myhillNerode_tfae (L : Language α) :
    List.TFAE
      [ L.IsRegular
      , Finite (Quotient (myhillNerodeRightCongr L))
      , Finite (SyntacticMonoid L)
      , IsRecognizedByFiniteMonoid L ] := by
  tfae_have 1 → 4 := by
    intro hreg
    obtain ⟨σ, hfin, M, hM⟩ := Language.isRegular_iff.{u, u}.mp hreg
    have : Fintype σ := hfin
    have : Finite (Function.End σ)ᵐᵒᵖ := Finite.of_equiv (σ → σ) MulOpposite.opEquiv
    refine ⟨(Function.End σ)ᵐᵒᵖ, inferInstance, inferInstance,
      FreeMonoid.lift (fun a => MulOpposite.op (fun s => M.step s a)),
      { f | f.unop M.start ∈ M.accept }, ?_⟩
    rw [← hM]
    exact dfa_transitionMonoid_recognizes M
  tfae_have 4 → 3 := fun ⟨_, _, _, _, _, hrec⟩ => (syntacticMonoid_finite_and_card_le hrec).1
  tfae_have 3 → 2 := fun _ =>
    Finite.of_surjective (syntacticMonoidToMyhillNerode L)
      (syntacticMonoidToMyhillNerode_surjective L)
  tfae_have 2 → 1 := by
    intro _
    have : Fintype (Quotient (myhillNerodeRightCongr L)) := Fintype.ofFinite _
    exact Language.isRegular_iff.mpr
      ⟨Quotient (myhillNerodeRightCongr L), inferInstance, myhillNerodeDFA L,
        myhillNerodeDFA_accepts L⟩
  tfae_finish

end MinimalDFA

/-! ### Section 4: Brzozowski Derivatives and Double-Reversal Minimization -/

section Brzozowski

variable {α : Type u} {σ : Type v}

/-- The single-symbol Brzozowski derivative of a language `L` with respect to `a : α`,
defined directly as the left quotient `L.leftQuotient [a]`. -/
def brzozowskiDeriv (a : α) (L : Language α) : Language α :=
  L.leftQuotient [a]

/-- The word Brzozowski derivative of a language `L` with respect to `w : List α`,
defined directly as the left quotient `L.leftQuotient w`. -/
def brzozowskiWordDeriv (w : List α) (L : Language α) : Language α :=
  L.leftQuotient w

theorem brzozowskiDeriv_def (a : α) (L : Language α) :
    brzozowskiDeriv a L = L.leftQuotient [a] := by
  unfold brzozowskiDeriv; rfl

theorem brzozowskiWordDeriv_def (w : List α) (L : Language α) :
    brzozowskiWordDeriv w L = L.leftQuotient w := by
  unfold brzozowskiWordDeriv; rfl

@[simp]
theorem mem_brzozowskiDeriv (a : α) (L : Language α) (w : List α) :
    w ∈ brzozowskiDeriv a L ↔ a :: w ∈ L :=
  Iff.rfl

@[simp]
theorem mem_brzozowskiWordDeriv (u w : List α) (L : Language α) :
    w ∈ brzozowskiWordDeriv u L ↔ u ++ w ∈ L :=
  Iff.rfl

@[simp]
theorem brzozowskiDeriv_zero (a : α) :
    brzozowskiDeriv a (0 : Language α) = 0 := by
  ext w; simp only [mem_brzozowskiDeriv, Language.notMem_zero]

@[simp]
theorem brzozowskiDeriv_one (a : α) :
    brzozowskiDeriv a (1 : Language α) = 0 := by
  ext w; simp only [mem_brzozowskiDeriv, Language.mem_one, Language.notMem_zero, List.cons_ne_nil]

@[simp]
theorem brzozowskiDeriv_singleton_self (a : α) :
    brzozowskiDeriv a ({[a]} : Language α) = 1 := by
  ext w
  simp only [mem_brzozowskiDeriv, Language.mem_one]
  exact List.cons_eq_cons.trans (and_iff_right rfl)

theorem brzozowskiDeriv_singleton_of_ne {a b : α} (h : a ≠ b) :
    brzozowskiDeriv a ({[b]} : Language α) = 0 := by
  ext w
  simp only [mem_brzozowskiDeriv, Language.notMem_zero, iff_false]
  exact fun hmem => h (List.cons.inj (Set.mem_singleton_iff.mp hmem)).1

theorem brzozowskiDeriv_singleton [DecidableEq α] (a b : α) :
    brzozowskiDeriv a ({[b]} : Language α) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h; exact brzozowskiDeriv_singleton_self a
  · exact brzozowskiDeriv_singleton_of_ne h

@[simp]
theorem brzozowskiDeriv_add (a : α) (L₁ L₂ : Language α) :
    brzozowskiDeriv a (L₁ + L₂) = brzozowskiDeriv a L₁ + brzozowskiDeriv a L₂ := by
  ext w; simp only [mem_brzozowskiDeriv, Language.mem_add]

@[simp]
theorem brzozowskiDeriv_inf (a : α) (L₁ L₂ : Language α) :
    brzozowskiDeriv a (L₁ ⊓ L₂) = brzozowskiDeriv a L₁ ⊓ brzozowskiDeriv a L₂ := by
  unfold brzozowskiDeriv; ext w; rfl

@[simp]
theorem brzozowskiDeriv_compl (a : α) (L : Language α) :
    brzozowskiDeriv a Lᶜ = (brzozowskiDeriv a L)ᶜ := by
  unfold brzozowskiDeriv; ext w; rfl

/-- Product rule for Brzozowski derivatives when the left factor is nullable (`[] ∈ L₁`). -/
theorem brzozowskiDeriv_mul_of_mem_nil (a : α) {L₁ L₂ : Language α} (h : [] ∈ L₁) :
    brzozowskiDeriv a (L₁ * L₂) = brzozowskiDeriv a L₁ * L₂ + brzozowskiDeriv a L₂ := by
  ext w
  simp only [mem_brzozowskiDeriv, Language.mem_mul, Language.mem_add]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    cases u with
    | nil =>
      right
      simp only [List.nil_append] at huv
      rwa [← huv]
    | cons b u' =>
      left
      simp only [List.cons_append, List.cons.injEq] at huv
      obtain ⟨rfl, rfl⟩ := huv
      exact ⟨u', hu, v, hv, rfl⟩
  · rintro (⟨u, hu, v, hv, rfl⟩ | hw)
    · exact ⟨a :: u, hu, v, hv, rfl⟩
    · exact ⟨[], h, a :: w, hw, rfl⟩

/-- Product rule for Brzozowski derivatives when the left factor is non-nullable (`[] ∉ L₁`). -/
theorem brzozowskiDeriv_mul_of_not_mem_nil (a : α) {L₁ L₂ : Language α} (h : [] ∉ L₁) :
    brzozowskiDeriv a (L₁ * L₂) = brzozowskiDeriv a L₁ * L₂ := by
  ext w
  simp only [mem_brzozowskiDeriv, Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    cases u with
    | nil => exact absurd hu h
    | cons b u' =>
      simp only [List.cons_append, List.cons.injEq] at huv
      obtain ⟨rfl, rfl⟩ := huv
      exact ⟨u', hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨a :: u, hu, v, hv, rfl⟩

/-- Unified product rule for Brzozowski derivatives with nullability case split. -/
theorem brzozowskiDeriv_mul (a : α) (L₁ L₂ : Language α) [Decidable ([] ∈ L₁)] :
    brzozowskiDeriv a (L₁ * L₂) =
      brzozowskiDeriv a L₁ * L₂ + if [] ∈ L₁ then brzozowskiDeriv a L₂ else 0 := by
  split_ifs with h
  · exact brzozowskiDeriv_mul_of_mem_nil a h
  · rw [add_zero]; exact brzozowskiDeriv_mul_of_not_mem_nil a h

/-- Kleene star rule for Brzozowski derivatives: `D_a(L∗) = D_a(L) * L∗`. -/
@[simp]
theorem brzozowskiDeriv_kstar (a : α) (L : Language α) :
    brzozowskiDeriv a L∗ = brzozowskiDeriv a L * L∗ := by
  ext w
  simp only [mem_brzozowskiDeriv, Language.mem_mul]
  constructor
  · intro h
    rw [Language.mem_kstar_iff_exists_nonempty] at h
    obtain ⟨S, hS, hmem⟩ := h
    cases S with
    | nil =>
      simp only [List.flatten_nil] at hS
      exact absurd hS (List.cons_ne_nil a w)
    | cons u S' =>
      obtain ⟨huL, hune⟩ := hmem u List.mem_cons_self
      cases u with
      | nil => exact absurd rfl hune
      | cons b u' =>
        simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hS
        obtain ⟨rfl, rfl⟩ := hS
        exact ⟨u', huL, S'.flatten,
          Language.join_mem_kstar fun y hy => (hmem y (List.mem_cons_of_mem _ hy)).1, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact KleeneAlgebra.mul_kstar_le_kstar L (Language.append_mem_mul hu hv)

@[simp]
theorem brzozowskiWordDeriv_nil (L : Language α) :
    brzozowskiWordDeriv [] L = L := by
  unfold brzozowskiWordDeriv; rfl

theorem brzozowskiWordDeriv_singleton (a : α) (L : Language α) :
    brzozowskiWordDeriv [a] L = brzozowskiDeriv a L := by
  unfold brzozowskiWordDeriv brzozowskiDeriv; rfl

@[simp]
theorem brzozowskiWordDeriv_cons (a : α) (w : List α) (L : Language α) :
    brzozowskiWordDeriv (a :: w) L = brzozowskiWordDeriv w (brzozowskiDeriv a L) :=
  Language.leftQuotient_append L [a] w

@[simp]
theorem brzozowskiWordDeriv_append (u v : List α) (L : Language α) :
    brzozowskiWordDeriv (u ++ v) L = brzozowskiWordDeriv v (brzozowskiWordDeriv u L) :=
  Language.leftQuotient_append L u v

/-- Monotonicity of single-symbol Brzozowski derivatives with respect to language inclusion. -/
theorem brzozowskiDeriv_mono (a : α) {L₁ L₂ : Language α} (h : L₁ ≤ L₂) :
    brzozowskiDeriv a L₁ ≤ brzozowskiDeriv a L₂ := fun _ hw => h hw

/-- Monotonicity of word Brzozowski derivatives with respect to language inclusion. -/
theorem brzozowskiWordDeriv_mono (w : List α) {L₁ L₂ : Language α} (h : L₁ ≤ L₂) :
    brzozowskiWordDeriv w L₁ ≤ brzozowskiWordDeriv w L₂ := fun _ hu => h hu

/-- **Brzozowski's Derivative Finiteness Theorem**: a language is regular if and only if its
family of word derivatives is finite. -/
theorem brzozowskiDerivative_finiteQuotient (L : Language α) :
    L.IsRegular ↔ (Set.range (fun w => brzozowskiWordDeriv w L)).Finite :=
  Language.isRegular_iff_finite_range_leftQuotient

/-- The reachable sub-automaton of a DFA `M`, obtained by restricting its state space to
`Set.range M.eval`. -/
def reachableSubDFA (M : DFA α σ) : DFA α (Set.range M.eval) where
  step s a :=
    ⟨M.step s.val a, let ⟨w, hw⟩ := s.property; ⟨w ++ [a], by rw [DFA.eval_append_singleton, hw]⟩⟩
  start := ⟨M.start, ⟨[], DFA.eval_nil M⟩⟩
  accept := { s | s.val ∈ M.accept }

@[simp]
theorem reachableSubDFA_start_val (M : DFA α σ) :
    (reachableSubDFA M).start.val = M.start := by
  unfold reachableSubDFA; rfl

@[simp]
theorem reachableSubDFA_step_val (M : DFA α σ) (s : Set.range M.eval) (a : α) :
    ((reachableSubDFA M).step s a).val = M.step s.val a := by
  unfold reachableSubDFA; rfl

@[simp]
theorem reachableSubDFA_mem_accept (M : DFA α σ) (s : Set.range M.eval) :
    s ∈ (reachableSubDFA M).accept ↔ s.val ∈ M.accept :=
  Iff.rfl

@[simp]
theorem reachableSubDFA_evalFrom_val (M : DFA α σ) (s : Set.range M.eval) (w : List α) :
    ((reachableSubDFA M).evalFrom s w).val = M.evalFrom s.val w := by
  induction w generalizing s with
  | nil => simp only [DFA.evalFrom_nil]
  | cons a w ih => rw [DFA.evalFrom_cons, DFA.evalFrom_cons, ih, reachableSubDFA_step_val]

@[simp]
theorem reachableSubDFA_eval_val (M : DFA α σ) (w : List α) :
    ((reachableSubDFA M).eval w).val = M.eval w := by
  simpa only [DFA.eval, reachableSubDFA_start_val] using
    reachableSubDFA_evalFrom_val M (reachableSubDFA M).start w

@[simp]
theorem reachableSubDFA_acceptsFrom (M : DFA α σ) (s : Set.range M.eval) :
    (reachableSubDFA M).acceptsFrom s = M.acceptsFrom s.val := by
  ext w
  simp only [DFA.mem_acceptsFrom, reachableSubDFA_mem_accept, reachableSubDFA_evalFrom_val]

@[simp]
theorem reachableSubDFA_accepts (M : DFA α σ) :
    (reachableSubDFA M).accepts = M.accepts := by
  ext w
  simp only [DFA.mem_accepts, reachableSubDFA_mem_accept, reachableSubDFA_eval_val]

/-- The reachable sub-DFA `reachableSubDFA M` is reachable from its start state. -/
theorem reachableSubDFA_isReachable (M : DFA α σ) :
    IsReachableDFA (reachableSubDFA M) := by
  rintro ⟨s, w, rfl⟩
  exact ⟨w, Subtype.ext (reachableSubDFA_eval_val M w)⟩

/-- If `M` is reduced, then its reachable sub-DFA `reachableSubDFA M` is also reduced. -/
theorem reachableSubDFA_isReduced (M : DFA α σ) (h : IsReducedDFA M) :
    IsReducedDFA (reachableSubDFA M) := by
  intro s₁ s₂ hs
  rw [reachableSubDFA_acceptsFrom, reachableSubDFA_acceptsFrom] at hs
  exact Subtype.ext (h hs)

/-- If `M` is reduced, then its reachable sub-DFA `reachableSubDFA M` is minimal. -/
theorem reachableSubDFA_isMinimal_of_isReduced (M : DFA α σ) (h : IsReducedDFA M) :
    IsMinimalDFA (reachableSubDFA M) :=
  ⟨reachableSubDFA_isReachable M, reachableSubDFA_isReduced M h⟩

/-- One half of Brzozowski's algorithm: reverse an NFA `N`, determinize via subset construction,
and trim to its reachable states. -/
def brzozowskiRevDet (N : NFA α σ) : DFA α (Set.range N.reverse.toDFA.eval) :=
  reachableSubDFA N.reverse.toDFA

/-- Definitional unfolding of `brzozowskiRevDet`. -/
theorem brzozowskiRevDet_def (N : NFA α σ) :
    brzozowskiRevDet N = reachableSubDFA N.reverse.toDFA := by
  unfold brzozowskiRevDet; rfl

@[simp]
theorem brzozowskiRevDet_accepts (N : NFA α σ) :
    (brzozowskiRevDet N).accepts = N.accepts.reverse := by
  ext w
  rw [brzozowskiRevDet, reachableSubDFA_accepts, NFA.toDFA_correct, NFA.mem_accepts_reverse,
    Language.mem_reverse]

/-- The reverse-determinized trimmed DFA `brzozowskiRevDet N` is reachable. -/
theorem brzozowskiRevDet_isReachable (N : NFA α σ) :
    IsReachableDFA (brzozowskiRevDet N) :=
  reachableSubDFA_isReachable N.reverse.toDFA

/-- Characterization of the language accepted from a subset state `S` in the reversed
determinization `M.toNFA.reverse.toDFA` of a DFA `M`. -/
private theorem mem_acceptsFrom_reverse_toDFA (M : DFA α σ) (S : Set σ) (u : List α) :
    u ∈ M.toNFA.reverse.toDFA.acceptsFrom S ↔ M.eval u.reverse ∈ S := by
  have heval : M.toNFA.reverse.toDFA.evalFrom S u = M.toNFA.reverse.evalFrom S u := rfl
  rw [DFA.mem_acceptsFrom, heval]
  change (∃ t ∈ M.toNFA.reverse.evalFrom S u, t ∈ ({M.start} : Set σ)) ↔ M.eval u.reverse ∈ S
  have hdisj :
      (∃ t ∈ M.toNFA.reverse.evalFrom S u, t ∈ ({M.start} : Set σ)) ↔
        ¬ Disjoint ({M.start} : Set σ) (M.toNFA.reverse.evalFrom S u) := by
    rw [Set.not_disjoint_iff]
    exact ⟨fun ⟨t, ht₁, ht₂⟩ => ⟨t, ht₂, ht₁⟩, fun ⟨t, ht₁, ht₂⟩ => ⟨t, ht₂, ht₁⟩⟩
  rw [hdisj, NFA.disjoint_evalFrom_reverse_iff, DFA.toNFA_evalFrom_match, Set.not_disjoint_iff]
  constructor
  · rintro ⟨t, htS, htEq⟩
    rw [Set.mem_singleton_iff] at htEq
    change M.evalFrom M.start u.reverse ∈ S
    rwa [← htEq]
  · intro hmem
    exact ⟨M.eval u.reverse, hmem, Set.mem_singleton _⟩

/-- **Brzozowski's Reversal-Determinization Key Lemma**: if `M` is a reachable DFA, then the
determinized reversal `M.toNFA.reverse.toDFA` is already reduced. -/
theorem reverse_toDFA_isReduced_of_isReachable {M : DFA α σ} (hreach : IsReachableDFA M) :
    IsReducedDFA M.toNFA.reverse.toDFA := by
  intro S₁ S₂ hS
  ext q
  obtain ⟨w, rfl⟩ := hreach q
  have h₁ := mem_acceptsFrom_reverse_toDFA M S₁ w.reverse
  have h₂ := mem_acceptsFrom_reverse_toDFA M S₂ w.reverse
  rw [List.reverse_reverse] at h₁ h₂
  rw [← h₁, ← h₂, hS]

/-- Whenever `M` is a reachable DFA, `brzozowskiRevDet M.toNFA` is reduced. -/
theorem brzozowskiRevDet_isReduced_of_isReachable {M : DFA α σ} (hreach : IsReachableDFA M) :
    IsReducedDFA (brzozowskiRevDet M.toNFA) :=
  reachableSubDFA_isReduced M.toNFA.reverse.toDFA (reverse_toDFA_isReduced_of_isReachable hreach)

/-- Whenever `M` is a reachable DFA, `brzozowskiRevDet M.toNFA` is minimal. -/
theorem brzozowskiRevDet_isMinimal_of_isReachable {M : DFA α σ} (hreach : IsReachableDFA M) :
    IsMinimalDFA (brzozowskiRevDet M.toNFA) :=
  ⟨brzozowskiRevDet_isReachable M.toNFA, brzozowskiRevDet_isReduced_of_isReachable hreach⟩

/-- **Brzozowski's Double-Reversal Minimization Algorithm**: apply reverse-determinize-trim twice
to any DFA `M`. -/
def brzozowskiMinimize (M : DFA α σ) :
    DFA α (Set.range (brzozowskiRevDet M.toNFA).toNFA.reverse.toDFA.eval) :=
  brzozowskiRevDet (brzozowskiRevDet M.toNFA).toNFA

/-- Definitional unfolding of `brzozowskiMinimize`. -/
theorem brzozowskiMinimize_def (M : DFA α σ) :
    brzozowskiMinimize M = brzozowskiRevDet (brzozowskiRevDet M.toNFA).toNFA := by
  unfold brzozowskiMinimize; rfl

/-- Brzozowski minimization preserves the accepted language of any DFA. -/
@[simp]
theorem brzozowskiMinimize_accepts (M : DFA α σ) :
    (brzozowskiMinimize M).accepts = M.accepts := by
  rw [brzozowskiMinimize, brzozowskiRevDet_accepts, DFA.toNFA_correct, brzozowskiRevDet_accepts,
    DFA.toNFA_correct, Language.reverse_reverse]

/-- **Brzozowski's Double-Reversal Minimization Theorem**: for every DFA `M`, the automaton
`brzozowskiMinimize M` is minimal. -/
theorem brzozowskiMinimize_isMinimal (M : DFA α σ) :
    IsMinimalDFA (brzozowskiMinimize M) :=
  brzozowskiRevDet_isMinimal_of_isReachable (brzozowskiRevDet_isReachable M.toNFA)

/-- `brzozowskiMinimize M` is canonically isomorphic to the Myhill-Nerode quotient DFA of
`M.accepts`. -/
noncomputable def brzozowskiMinimizeIsoMyhillNerode (M : DFA α σ) :
    DFAIso (brzozowskiMinimize M) (myhillNerodeDFA M.accepts) :=
  minimalDFAIsoMyhillNerode (brzozowskiMinimize_isMinimal M) (brzozowskiMinimize_accepts M)

/-- Finiteness preservation: if `M` has finitely many states, then so does
`brzozowskiMinimize M`. -/
theorem brzozowskiMinimize_finite [Finite σ] (M : DFA α σ) :
    Finite (Set.range (brzozowskiRevDet M.toNFA).toNFA.reverse.toDFA.eval) := by
  have : Finite (Set σ) := inferInstance
  have : Finite (Set.range M.toNFA.reverse.toDFA.eval) := inferInstance
  have : Finite (Set (Set.range M.toNFA.reverse.toDFA.eval)) := inferInstance
  infer_instance

end Brzozowski

/-! ### Section 5: Pumping Lemma, Non-Regular Languages, and Concrete Regular Witness -/

section PumpingAndWitnesses

variable {α : Type u}

/-- **Pumping Lemma for Regular Languages**: every regular language `L` admits a positive pumping
length `p > 0` such that every word `w ∈ L` with `p ≤ w.length` decomposes as `w = x ++ y ++ z`
with `x.length + y.length ≤ p`, `y ≠ []`, and `x ++ y^n ++ z ∈ L` for all `n : ℕ`. -/
theorem pumping_lemma_regular {L : Language α} (hL : L.IsRegular) :
    ∃ p : ℕ, 0 < p ∧ ∀ w ∈ L, p ≤ w.length →
      ∃ x y z : List α, w = x ++ y ++ z ∧ x.length + y.length ≤ p ∧ y ≠ [] ∧
        ∀ n : ℕ, x ++ (List.replicate n y).flatten ++ z ∈ L := by
  obtain ⟨σ, hfin, M, hM⟩ := Language.isRegular_iff.{u, u}.mp hL
  have : Fintype σ := hfin
  have : Nonempty σ := ⟨M.start⟩
  refine ⟨Fintype.card σ, Fintype.card_pos, fun w hw hlen => ?_⟩
  rw [← hM] at hw
  obtain ⟨x, y, z, hxyz, hxy, hy, hpump⟩ := M.pumping_lemma hw hlen
  refine ⟨x, y, z, hxyz, hxy, hy, fun n => ?_⟩
  rw [← hM]
  apply hpump
  have hrep : (List.replicate n y).flatten ∈ ({y} : Language α)∗ :=
    Language.join_mem_kstar fun t ht => Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate ht)
  exact Language.append_mem_mul
    (Language.append_mem_mul (Set.mem_singleton x) hrep) (Set.mem_singleton z)

/-- The canonical non-regular context-free language `{ a^n b^n | n ∈ ℕ }` over `Bool`
(encoding `a` as `false` and `b` as `true`). -/
def anbnLanguage : Language Bool :=
  { w | ∃ n : ℕ, w = List.replicate n false ++ List.replicate n true }

@[simp]
theorem mem_anbnLanguage (w : List Bool) :
    w ∈ anbnLanguage ↔ ∃ n : ℕ, w = List.replicate n false ++ List.replicate n true :=
  Iff.rfl

/-- `{ a^n b^n | n ∈ ℕ }` is not regular. -/
theorem not_isRegular_anbnLanguage : ¬ anbnLanguage.IsRegular := by
  intro hreg
  obtain ⟨p, hp, hpump⟩ := pumping_lemma_regular hreg
  let w : List Bool := List.replicate p false ++ List.replicate p true
  have hw : w ∈ anbnLanguage := ⟨p, rfl⟩
  have hlen : p ≤ w.length := by simp only [w, List.length_append, List.length_replicate]; linarith
  obtain ⟨x, y, z, hxyz, hxy, hy, hiter⟩ := hpump w hw hlen
  have hy_false : ∀ b ∈ y, b = false := by
    intro b hb
    have htake : (x ++ y) = w.take (x.length + y.length) := by
      have h1 : w = (x ++ y) ++ z := hxyz
      rw [h1, List.take_left' (by simp only [List.length_append])]
    have hc : b ∈ w.take (x.length + y.length) := htake ▸ List.mem_append_right x hb
    have htake_w : w.take (x.length + y.length) = List.replicate (x.length + y.length) false := by
      simp only [w, List.take_append, List.take_replicate, List.length_replicate,
        Nat.min_eq_left hxy, Nat.sub_eq_zero_of_le hxy, Nat.zero_min, List.replicate_zero,
        List.append_nil]
    exact List.eq_of_mem_replicate (htake_w ▸ hc)
  obtain ⟨n, hn⟩ : x ++ z ∈ anbnLanguage := by
    simpa only [List.replicate_zero, List.flatten_nil, List.append_nil] using hiter 0
  have hcnt_true_w : w.count true = p := by
    simp only [w, List.count_append, List.count_replicate, beq_iff_eq, Bool.false_eq_true,
      ↓reduceIte, zero_add]
  have hcnt_false_w : w.count false = p := by
    simp only [w, List.count_append, List.count_replicate, beq_iff_eq, Bool.true_eq_false,
      ↓reduceIte, add_zero]
  have hy_count_true : y.count true = 0 :=
    List.count_eq_zero.mpr fun hmem => Bool.noConfusion (hy_false true hmem)
  have hy_count_false : y.count false = y.length :=
    List.count_eq_length.mpr fun b hb => by simp only [hy_false b hb]
  have hcnt_true_xz : (x ++ z).count true = p := by
    have h1 : w.count true = x.count true + y.count true + z.count true := by
      rw [hxyz, List.count_append, List.count_append]
    rw [List.count_append]; omega
  have hcnt_false_xz : (x ++ z).count false + y.length = p := by
    have h1 : w.count false = x.count false + y.count false + z.count false := by
      rw [hxyz, List.count_append, List.count_append]
    rw [List.count_append]; omega
  have hn_true : (x ++ z).count true = n := by
    simp only [hn, List.count_append, List.count_replicate, beq_iff_eq, Bool.false_eq_true,
      ↓reduceIte, zero_add]
  have hn_false : (x ++ z).count false = n := by
    simp only [hn, List.count_append, List.count_replicate, beq_iff_eq, Bool.true_eq_false,
      ↓reduceIte, add_zero]
  have hy_pos : 0 < y.length := List.length_pos_iff.mpr hy
  omega

/-- The unary language of prime-length strings `{ a^p | p prime }` over `Unit`. -/
def primeUnaryLanguage : Language Unit :=
  { w | Nat.Prime w.length }

@[simp]
theorem mem_primeUnaryLanguage (w : List Unit) :
    w ∈ primeUnaryLanguage ↔ Nat.Prime w.length :=
  Iff.rfl

/-- `{ a^p | p prime }` is not regular. -/
theorem not_isRegular_primeUnaryLanguage : ¬ primeUnaryLanguage.IsRegular := by
  intro hreg
  obtain ⟨p, _, hpump⟩ := pumping_lemma_regular hreg
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (p + 2)
  let w : List Unit := List.replicate q ()
  have hw : w ∈ primeUnaryLanguage := by
    simpa only [mem_primeUnaryLanguage, w, List.length_replicate] using hq_prime
  have hlen : p ≤ w.length := by simp only [w, List.length_replicate]; omega
  obtain ⟨x, y, z, hxyz, _, hy, hiter⟩ := hpump w hw hlen
  have hlen_sum : x.length + y.length + z.length = q := by
    have h1 : w.length = x.length + y.length + z.length := by
      rw [hxyz, List.length_append, List.length_append]
    simpa only [w, List.length_replicate] using h1.symm
  have hcomp := hiter (q + 1)
  rw [mem_primeUnaryLanguage] at hcomp
  have hlen_iter : (x ++ (List.replicate (q + 1) y).flatten ++ z).length = q * (1 + y.length) := by
    simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    nlinarith
  rw [hlen_iter] at hcomp
  have hy_pos : 0 < y.length := List.length_pos_iff.mpr hy
  exact Nat.not_prime_mul hq_prime.ne_one (by omega) hcomp

/-- Concrete regular language witness: binary strings containing an even number of `true` bits. -/
def evenParityLanguage : Language Bool :=
  { w | w.count true % 2 = 0 }

@[simp]
theorem mem_evenParityLanguage (w : List Bool) :
    w ∈ evenParityLanguage ↔ w.count true % 2 = 0 :=
  Iff.rfl

/-- Concrete 2-state minimal DFA accepting `evenParityLanguage`. -/
def evenParityDFA : DFA Bool Bool where
  step s a := xor s a
  start := false
  accept := {false}

@[simp]
theorem evenParityDFA_start : evenParityDFA.start = false := by
  unfold evenParityDFA; rfl

@[simp]
theorem evenParityDFA_step (s a : Bool) : evenParityDFA.step s a = xor s a := by
  unfold evenParityDFA; rfl

@[simp]
theorem evenParityDFA_mem_accept (s : Bool) : s ∈ evenParityDFA.accept ↔ s = false :=
  Iff.rfl

private theorem evenParityDFA_evalFrom_eq (s : Bool) (w : List Bool) :
    evenParityDFA.evalFrom s w = xor s (decide (w.count true % 2 = 1)) := by
  induction w generalizing s with
  | nil =>
    simp only [DFA.evalFrom_nil, List.count_nil, Nat.zero_mod, zero_ne_one, decide_false,
      Bool.xor_false]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, evenParityDFA_step, ih]
    cases a
    · simp only [List.count_cons, Bool.xor_false]; rfl
    · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (w.count true) with h | h
      · have h1 : (w.count true + 1) % 2 = 1 := by omega
        rw [h, h1]; cases s <;> rfl
      · have h1 : (w.count true + 1) % 2 = 0 := by omega
        rw [h, h1]; cases s <;> rfl

theorem evenParityDFA_accepts : evenParityDFA.accepts = evenParityLanguage := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, evenParityDFA_start, evenParityDFA_evalFrom_eq,
    evenParityDFA_mem_accept, mem_evenParityLanguage, Bool.false_xor]
  simp only [decide_eq_false_iff_not]
  omega

/-- The even-parity language `evenParityLanguage` is regular. -/
theorem evenParityLanguage_isRegular : evenParityLanguage.IsRegular :=
  Language.isRegular_iff.mpr ⟨Bool, inferInstance, evenParityDFA, evenParityDFA_accepts⟩

/-- The 2-state automaton `evenParityDFA` is minimal. -/
theorem evenParityDFA_isMinimal : IsMinimalDFA evenParityDFA := by
  refine ⟨fun s => ?_, fun s₁ s₂ hs => ?_⟩
  · cases s
    · exact ⟨[], rfl⟩
    · exact ⟨[true], rfl⟩
  · have hnil : ([] ∈ evenParityDFA.acceptsFrom s₁) ↔ ([] ∈ evenParityDFA.acceptsFrom s₂) := by
      rw [hs]
    simp only [DFA.mem_acceptsFrom, DFA.evalFrom_nil, evenParityDFA_mem_accept] at hnil
    cases s₁ <;> cases s₂ <;> first | rfl | exact absurd hnil (by decide)

/-- Non-vacuity witness for `IsMinimalDFA`, `DFAIso`, `myhillNerodeDFA`, `syntacticMonoidCongr`,
and `brzozowskiMinimize`: the 2-state even-parity DFA is minimal, has Myhill-Nerode index `2`,
has a nontrivial syntactic monoid of cardinality `2`, and is isomorphic to its Brzozowski
minimization and to `myhillNerodeDFA evenParityLanguage`. -/
theorem evenParity_nonvacuity_witness :
    IsMinimalDFA evenParityDFA ∧
      Nat.card (Quotient (myhillNerodeRightCongr evenParityLanguage)) = 2 ∧
      Nontrivial (SyntacticMonoid evenParityLanguage) ∧
      Nat.card (SyntacticMonoid evenParityLanguage) = 2 ∧
      IsMinimalDFA (brzozowskiMinimize evenParityDFA) ∧
      Nonempty (DFAIso evenParityDFA (myhillNerodeDFA evenParityLanguage)) ∧
      Nonempty (DFAIso (brzozowskiMinimize evenParityDFA) evenParityDFA) := by
  have hmin : IsMinimalDFA evenParityDFA := evenParityDFA_isMinimal
  have hiso₁ : DFAIso evenParityDFA (myhillNerodeDFA evenParityLanguage) :=
    minimalDFAIsoMyhillNerode hmin evenParityDFA_accepts
  have hcard_mn : Nat.card (Quotient (myhillNerodeRightCongr evenParityLanguage)) = 2 := by
    rw [← Nat.card_congr hiso₁.toEquiv]
    simp only [Nat.card_eq_fintype_card, Fintype.card_bool]
  have hne_syn :
      syntacticHom evenParityLanguage (FreeMonoid.ofList []) ≠
        syntacticHom evenParityLanguage (FreeMonoid.ofList [true]) := by
    intro h
    have hcon := (Con.eq (syntacticMonoidCongr evenParityLanguage)).mp
      (by simpa only [syntacticHom_apply] using h)
    have hmem : [] ∈ evenParityLanguage ↔ [true] ∈ evenParityLanguage := by
      simpa only [List.nil_append, List.append_nil, FreeMonoid.toList_ofList] using hcon [] []
    simp only [mem_evenParityLanguage, List.count_nil, Nat.zero_mod, List.count_cons,
      beq_self_eq_true, ↓reduceIte, true_iff] at hmem
    omega
  have hnontriv : Nontrivial (SyntacticMonoid evenParityLanguage) := ⟨_, _, hne_syn⟩
  have hsyn_le : Nat.card (SyntacticMonoid evenParityLanguage) ≤ 2 := by
    let φ : FreeMonoid Bool →* Multiplicative (ZMod 2) :=
      FreeMonoid.lift (fun b => Multiplicative.ofAdd (if b then (1 : ZMod 2) else 0))
    have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
    have hrec : RecognizesLanguage φ {Multiplicative.ofAdd (0 : ZMod 2)} evenParityLanguage := by
      intro w
      have hφ : φ (FreeMonoid.ofList w) = Multiplicative.ofAdd (w.count true : ZMod 2) := by
        induction w with
        | nil => simp only [FreeMonoid.ofList_nil, map_one, List.count_nil, Nat.cast_zero,
            ofAdd_zero]
        | cons a w ih =>
          rw [FreeMonoid.ofList_cons, map_mul, ih]
          cases a
          · simp only [φ, FreeMonoid.lift_eval_of, Bool.false_eq_true, ↓reduceIte, ofAdd_zero,
              one_mul, List.count_cons]
            rfl
          · simp only [φ, FreeMonoid.lift_eval_of, ↓reduceIte, List.count_cons, beq_self_eq_true,
              Nat.cast_add, Nat.cast_one]
            rw [← ofAdd_add, add_comm]
      rw [mem_evenParityLanguage, Set.mem_singleton_iff, hφ]
      constructor
      · intro h; congr 1; exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr h)
      · intro h
        exact Nat.even_iff.mp (ZMod.natCast_eq_zero_iff_even.mp (Multiplicative.ofAdd.injective h))
    have hle := (syntacticMonoid_finite_and_card_le hrec).2
    rw [Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_eq_fintype_card (α := ZMod 2),
      ZMod.card] at hle
    exact hle
  have hsyn_ge : 2 ≤ Nat.card (SyntacticMonoid evenParityLanguage) := by
    have hfin : Finite (SyntacticMonoid evenParityLanguage) :=
      ((myhillNerode_tfae evenParityLanguage).out 1 3).mp evenParityLanguage_isRegular
    have hle := Nat.card_le_card_of_surjective
      (syntacticMonoidToMyhillNerode evenParityLanguage)
      (syntacticMonoidToMyhillNerode_surjective evenParityLanguage)
    omega
  have hiso₂ : DFAIso (brzozowskiMinimize evenParityDFA) evenParityDFA :=
    (brzozowskiMinimizeIsoMyhillNerode evenParityDFA).trans
      (minimalDFAIsoMyhillNerode hmin rfl).symm
  exact ⟨hmin, hcard_mn, hnontriv, le_antisymm hsyn_le hsyn_ge,
    brzozowskiMinimize_isMinimal evenParityDFA, ⟨hiso₁⟩, ⟨hiso₂⟩⟩

end PumpingAndWitnesses

end Computability.MyhillKernelLamport

end
