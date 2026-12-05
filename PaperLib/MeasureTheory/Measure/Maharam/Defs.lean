module

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import Mathlib.Basic.SetLike.Basic

import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# σ-Subalgebras, Maharam Type, Homogeneous Measure Algebras, and Measure Algebra Isomorphisms

Standard Lean axioms structural foundations of Maharam's theory on `MeasureTheory.MeasureAlgebra μ`
(`PaperLib.MeasureTheory.Measure.MeasureAlgebra`):

1. **σ-subalgebras and σ-generating families** (`MeasureAlgebra.SigmaSubalgebra`,
   `MeasureAlgebra.sigmaSubalgebraGenerated`, `MeasureAlgebra.IsSigmaGenerating`): complete lattice
   structure via carrier intersection, structural induction, and transfer from measurable-space
   generators.
2. **Maharam's cardinal invariant, trace conditioning, and homogeneity**
   (`MeasureAlgebra.maharamType`, `MeasureAlgebra.condMeasure`,
   `MeasureAlgebra.principalIdealOrderIso`, `MeasureAlgebra.IsHomogeneous`): well-ordered cardinal
   attainment, conditioning monotonicity `maharamType (condMeasure μ A) ≤ maharamType μ`, and the
   principal-ideal order isomorphism `{x : MeasureAlgebra μ // x ≤ [A]} ≃o MeasureAlgebra μ_A` with
   valuation scaling `(μ A)⁻¹ * x.measure`.
3. **Measure algebra isomorphisms and invariance** (`MeasureAlgebra.Iso`,
   `MeasureAlgebra.Iso.ofMeasurePreservingEquiv`, `MeasureAlgebra.Iso.condIso`,
   `MeasureAlgebra.Iso.lift_maharamType_eq`, `MeasureAlgebra.Iso.isHomogeneous_iff`): Boolean,
   countable-lattice, and metric preservation, point-level lift from measure-preserving measurable
   equivalences, and invariance of `maharamType` and `IsHomogeneous`.

## Main declarations

- `PaperLib.MeasureTheory.MeasureAlgebra.SigmaSubalgebra`,
  `PaperLib.MeasureTheory.MeasureAlgebra.sigmaSubalgebraGenerated`,
  `PaperLib.MeasureTheory.MeasureAlgebra.IsSigmaGenerating`: σ-subalgebras and σ-generating subsets.
- `PaperLib.MeasureTheory.MeasureAlgebra.maharamType`,
  `PaperLib.MeasureTheory.MeasureAlgebra.condMeasure`,
  `PaperLib.MeasureTheory.MeasureAlgebra.principalIdealOrderIso`,
  `PaperLib.MeasureTheory.MeasureAlgebra.IsHomogeneous`: Maharam type, normalized trace measures,
  principal ideals, and homogeneity.
- `PaperLib.MeasureTheory.MeasureAlgebra.Iso`,
  `PaperLib.MeasureTheory.MeasureAlgebra.Iso.ofMeasurePreservingEquiv`,
  `PaperLib.MeasureTheory.MeasureAlgebra.Iso.condIso`,
  `PaperLib.MeasureTheory.MeasureAlgebra.Iso.condIso_apply`,
  `PaperLib.MeasureTheory.MeasureAlgebra.Iso.maharamType_eq`,
  `PaperLib.MeasureTheory.MeasureAlgebra.Iso.isHomogeneous_iff`: valuation-preserving order
  isomorphisms and invariance of Maharam type and homogeneity.
-/

public section

open Set Cardinal
open scoped ENNReal symmDiff
open _root_.MeasureTheory

universe u v w

namespace PaperLib.MeasureTheory
namespace MeasureAlgebra

/-! ### 1. σ-Subalgebras and σ-Generating Sets in `MeasureAlgebra μ` -/

section SigmaSubalgebra
variable {X : Type*} [MeasurableSpace X]

/-- A $\sigma$-subalgebra of `MeasureTheory.MeasureAlgebra μ`: a subset containing $\top$ and closed
under Boolean complementation and $\mathbb{N}$-indexed countable suprema `MeasureAlgebra.cSup`. -/
structure SigmaSubalgebra (μ : Measure X) where
  /-- Underlying carrier subset of `MeasureTheory.MeasureAlgebra μ`. -/
  carrier : Set (MeasureAlgebra μ)
  /-- Membership of the top element $\top$. -/
  top_mem' : ⊤ ∈ carrier
  /-- Closure under Boolean complementation. -/
  compl_mem' : ∀ ⦃a : MeasureAlgebra μ⦄, a ∈ carrier → aᶜ ∈ carrier
  /-- Closure under $\mathbb{N}$-indexed countable suprema. -/
  cSup_mem' : ∀ ⦃f : ℕ → MeasureAlgebra μ⦄, (∀ n, f n ∈ carrier) → MeasureAlgebra.cSup f ∈ carrier

namespace SigmaSubalgebra
variable {μ : Measure X}

/-- `SetLike` instance identifying a `SigmaSubalgebra μ` with its carrier set. -/
instance instSetLike : SetLike (SigmaSubalgebra μ) (MeasureAlgebra μ) where
  coe B := B.carrier
  coe_injective B₁ B₂ h := by cases B₁; cases B₂; congr

/-- Concrete inclusion partial order on `SigmaSubalgebra μ`. -/
instance instPartialOrder : PartialOrder (SigmaSubalgebra μ) :=
  .ofSetLike (SigmaSubalgebra μ)

/-- Extensionality for `MeasureAlgebra.SigmaSubalgebra`. -/
@[ext] theorem ext {B₁ B₂ : SigmaSubalgebra μ} (h : ∀ a, a ∈ B₁ ↔ a ∈ B₂) : B₁ = B₂ :=
  SetLike.ext h

/-- Every $\sigma$-subalgebra contains $\top$. -/
@[simp] theorem top_mem (B : SigmaSubalgebra μ) : (⊤ : MeasureAlgebra μ) ∈ B := B.top_mem'

/-- Every $\sigma$-subalgebra is closed under Boolean complementation. -/
theorem compl_mem {B : SigmaSubalgebra μ} {a : MeasureAlgebra μ} (ha : a ∈ B) : aᶜ ∈ B :=
  B.compl_mem' ha

/-- Every $\sigma$-subalgebra contains $\bot = \top^{\mathrm{c}}$. -/
@[simp] theorem bot_mem (B : SigmaSubalgebra μ) : (⊥ : MeasureAlgebra μ) ∈ B :=
  compl_top (α := MeasureAlgebra μ) ▸ B.compl_mem B.top_mem

/-- Every $\sigma$-subalgebra is closed under countable suprema over any `[Countable ι]`. -/
theorem cSup_mem {B : SigmaSubalgebra μ} {ι : Type*} [Countable ι] {f : ι → MeasureAlgebra μ}
    (hf : ∀ i, f i ∈ B) : MeasureAlgebra.cSup f ∈ B := by
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · have hbot : MeasureAlgebra.cSup f = ⊥ :=
      le_bot_iff.mp (MeasureAlgebra.cSup_le_iff.mpr fun i ↦ hEmpty.elim i)
    exact hbot ▸ B.bot_mem
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    exact ((MeasureAlgebra.isLUB_range_cSup f).unique
      ((hg.range_comp f) ▸ MeasureAlgebra.isLUB_range_cSup (f ∘ g))) ▸ B.cSup_mem' fun n ↦ hf (g n)

/-- Every $\sigma$-subalgebra is closed under countable infima over any `[Countable ι]`. -/
theorem cInf_mem {B : SigmaSubalgebra μ} {ι : Type*} [Countable ι] {f : ι → MeasureAlgebra μ}
    (hf : ∀ i, f i ∈ B) : MeasureAlgebra.cInf f ∈ B := by
  have heq : MeasureAlgebra.cInf f = (MeasureAlgebra.cSup fun i ↦ (f i)ᶜ)ᶜ := by
    rw [MeasureAlgebra.compl_cSup]; simp
  exact heq ▸ B.compl_mem (B.cSup_mem fun i ↦ B.compl_mem (hf i))

/-- Every $\sigma$-subalgebra is closed under binary joins. -/
theorem sup_mem {B : SigmaSubalgebra μ} {a b : MeasureAlgebra μ} (ha : a ∈ B) (hb : b ∈ B) :
    a ⊔ b ∈ B := by
  have heq : a ⊔ b = MeasureAlgebra.cSup (fun i : Bool ↦ cond i a b) :=
    le_antisymm (sup_le (MeasureAlgebra.le_cSup (fun i : Bool ↦ cond i a b) true)
      (MeasureAlgebra.le_cSup (fun i : Bool ↦ cond i a b) false))
      (MeasureAlgebra.cSup_le_iff.mpr fun i ↦ by cases i; exacts [le_sup_right, le_sup_left])
  exact heq ▸ B.cSup_mem fun i ↦ by cases i; exacts [hb, ha]

/-- Every $\sigma$-subalgebra is closed under binary meets. -/
theorem inf_mem {B : SigmaSubalgebra μ} {a b : MeasureAlgebra μ} (ha : a ∈ B) (hb : b ∈ B) :
    a ⊓ b ∈ B := by
  rw [← compl_compl (a ⊓ b), compl_inf]
  exact B.compl_mem (B.sup_mem (B.compl_mem ha) (B.compl_mem hb))

/-- Every $\sigma$-subalgebra is closed under Boolean difference. -/
theorem sdiff_mem {B : SigmaSubalgebra μ} {a b : MeasureAlgebra μ} (ha : a ∈ B) (hb : b ∈ B) :
    a \ b ∈ B := by rw [_root_.sdiff_eq]; exact B.inf_mem ha (B.compl_mem hb)

/-- Every $\sigma$-subalgebra is closed under Boolean symmetric difference. -/
theorem symmDiff_mem {B : SigmaSubalgebra μ} {a b : MeasureAlgebra μ} (ha : a ∈ B) (hb : b ∈ B) :
    a ∆ b ∈ B := B.sup_mem (B.sdiff_mem ha hb) (B.sdiff_mem hb ha)

/-- Complete lattice structure on `SigmaSubalgebra μ` via carrier intersection. -/
instance instCompleteLattice : CompleteLattice (SigmaSubalgebra μ) :=
  let infS : Set (SigmaSubalgebra μ) → SigmaSubalgebra μ := fun ℬ ↦
    ⟨⋂ B ∈ ℬ, (B : Set (MeasureAlgebra μ)), mem_iInter₂.mpr fun B _ ↦ B.top_mem,
     fun _ ha ↦ mem_iInter₂.mpr fun B hB ↦ B.compl_mem (mem_iInter₂.mp ha B hB),
     fun _ hf ↦ mem_iInter₂.mpr fun B hB ↦ B.cSup_mem fun n ↦ mem_iInter₂.mp (hf n) B hB⟩
  { __ := instPartialOrder
    top := ⟨Set.univ, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
    bot := ⟨{x | x = ⊥ ∨ x = ⊤}, Or.inr rfl,
      by rintro x (rfl | rfl); exacts [Or.inr compl_bot, Or.inl compl_top],
      fun {f} hf ↦ by
        by_cases htop : ∃ n, f n = ⊤
        · rcases htop with ⟨n, hn⟩; exact Or.inr (top_unique (hn ▸ MeasureAlgebra.le_cSup f n))
        · push Not at htop
          exact Or.inl (le_bot_iff.mp (MeasureAlgebra.cSup_le_iff.mpr fun n ↦
            ((hf n).resolve_right (htop n)).le))⟩
    inf := fun B₁ B₂ ↦ ⟨(B₁ : Set (MeasureAlgebra μ)) ∩ B₂, ⟨B₁.top_mem, B₂.top_mem⟩,
      fun _ h ↦ ⟨B₁.compl_mem h.1, B₂.compl_mem h.2⟩,
      fun _ hf ↦ ⟨B₁.cSup_mem fun n ↦ (hf n).1, B₂.cSup_mem fun n ↦ (hf n).2⟩⟩
    sup := fun B₁ B₂ ↦ infS {C | B₁ ≤ C ∧ B₂ ≤ C}
    sInf := infS
    sSup := fun ℬ ↦ infS {C | ∀ B ∈ ℬ, B ≤ C}
    le_top := fun _ _ _ ↦ trivial
    bot_le := fun B _ h ↦ h.elim (fun h0 ↦ h0 ▸ B.bot_mem) (fun h1 ↦ h1 ▸ B.top_mem)
    inf_le_left := fun _ _ ↦ inter_subset_left
    inf_le_right := fun _ _ ↦ inter_subset_right
    le_inf := fun _ _ _ h₁ h₂ ↦ subset_inter h₁ h₂
    le_sup_left := fun _ _ _ ha ↦ mem_iInter₂.mpr fun _ hC ↦ hC.1 ha
    le_sup_right := fun _ _ _ ha ↦ mem_iInter₂.mpr fun _ hC ↦ hC.2 ha
    sup_le := fun _ _ C h₁ h₂ _ ha ↦ mem_iInter₂.mp ha C ⟨h₁, h₂⟩
    isGLB_sInf := fun _ ↦ ⟨fun B hB _ ha ↦ mem_iInter₂.mp ha B hB,
      fun _ hC _ ha ↦ mem_iInter₂.mpr fun B hB ↦ hC hB ha⟩
    isLUB_sSup := fun _ ↦ ⟨fun B hB _ ha ↦ mem_iInter₂.mpr fun _ hC ↦ hC B hB ha,
      fun C hC _ ha ↦ mem_iInter₂.mp ha C hC⟩ }

/-- Every element belongs to `⊤ : SigmaSubalgebra μ`. -/
@[simp] theorem mem_top (a : MeasureAlgebra μ) : a ∈ (⊤ : SigmaSubalgebra μ) := mem_univ a

/-- The bottom $\sigma$-subalgebra consists precisely of `⊥` and `⊤`. -/
@[simp, grind =] theorem mem_bot_iff {a : MeasureAlgebra μ} :
    a ∈ (⊥ : SigmaSubalgebra μ) ↔ a = ⊥ ∨ a = ⊤ := Iff.rfl

/-- Membership in `B₁ ⊓ B₂`. -/
@[simp, grind =] theorem mem_inf_iff {B₁ B₂ : SigmaSubalgebra μ} {a : MeasureAlgebra μ} :
    a ∈ B₁ ⊓ B₂ ↔ a ∈ B₁ ∧ a ∈ B₂ := Iff.rfl

/-- Membership in `sInf ℬ`. -/
@[grind =] theorem mem_sInf_iff {ℬ : Set (SigmaSubalgebra μ)} {a : MeasureAlgebra μ} :
    a ∈ sInf ℬ ↔ ∀ B ∈ ℬ, a ∈ B := mem_iInter₂

end SigmaSubalgebra

/-- The smallest $\sigma$-subalgebra of `MeasureAlgebra μ` containing `S`. -/
def sigmaSubalgebraGenerated {μ : Measure X} (S : Set (MeasureAlgebra μ)) : SigmaSubalgebra μ :=
  sInf {B : SigmaSubalgebra μ | S ⊆ B}

/-- Definitional unfolding of `PaperLib.MeasureTheory.MeasureAlgebra.sigmaSubalgebraGenerated`. -/
theorem sigmaSubalgebraGenerated_def {μ : Measure X} (S : Set (MeasureAlgebra μ)) :
    sigmaSubalgebraGenerated S = sInf {B : SigmaSubalgebra μ | S ⊆ B} := by rfl

/-- `S` is contained in `sigmaSubalgebraGenerated S`. -/
theorem subset_sigmaSubalgebraGenerated {μ : Measure X} (S : Set (MeasureAlgebra μ)) :
    S ⊆ sigmaSubalgebraGenerated S :=
  fun _ ha ↦ SigmaSubalgebra.mem_sInf_iff.mpr fun _ hB ↦ hB ha

/-- Galois property: `sigmaSubalgebraGenerated S ≤ B` holds if and only if `S ⊆ B`. -/
@[simp, grind =] theorem sigmaSubalgebraGenerated_le_iff {μ : Measure X}
    {S : Set (MeasureAlgebra μ)} {B : SigmaSubalgebra μ} :
    sigmaSubalgebraGenerated S ≤ B ↔ S ⊆ B :=
  ⟨(subset_sigmaSubalgebraGenerated S).trans,
   fun h ↦ sInf_le (s := {C : SigmaSubalgebra μ | S ⊆ C}) h⟩

/-- Monotonicity of `sigmaSubalgebraGenerated`. -/
theorem sigmaSubalgebraGenerated_mono {μ : Measure X} {S T : Set (MeasureAlgebra μ)}
    (hST : S ⊆ T) : sigmaSubalgebraGenerated S ≤ sigmaSubalgebraGenerated T :=
  sigmaSubalgebraGenerated_le_iff.mpr (hST.trans (subset_sigmaSubalgebraGenerated T))

/-- The empty set generates the bottom $\sigma$-subalgebra `⊥`. -/
@[simp] theorem sigmaSubalgebraGenerated_empty (μ : Measure X) :
    sigmaSubalgebraGenerated (∅ : Set (MeasureAlgebra μ)) = ⊥ :=
  le_bot_iff.mp (sigmaSubalgebraGenerated_le_iff.mpr (empty_subset _))

/-- `Set.univ` generates the top $\sigma$-subalgebra `⊤`. -/
@[simp] theorem sigmaSubalgebraGenerated_univ (μ : Measure X) :
    sigmaSubalgebraGenerated (Set.univ : Set (MeasureAlgebra μ)) = ⊤ :=
  top_unique fun a _ ↦ subset_sigmaSubalgebraGenerated Set.univ (mem_univ a)

/-- Structural induction principle for `MeasureAlgebra.sigmaSubalgebraGenerated`. -/
@[elab_as_elim] theorem sigmaSubalgebraGenerated_induction {μ : Measure X}
    {S : Set (MeasureAlgebra μ)} {motive : MeasureAlgebra μ → Prop}
    (mem : ∀ a ∈ S, motive a) (top : motive ⊤) (compl : ∀ ⦃a⦄, motive a → motive aᶜ)
    (cSup : ∀ ⦃f : ℕ → MeasureAlgebra μ⦄, (∀ n, motive (f n)) → motive (MeasureAlgebra.cSup f))
    {a : MeasureAlgebra μ} (ha : a ∈ sigmaSubalgebraGenerated S) : motive a :=
  (sigmaSubalgebraGenerated_le_iff (B := ⟨{x | motive x}, top, compl, cSup⟩)).mpr mem ha

/-- A subset `S ⊆ MeasureAlgebra μ` $\sigma$-generates `MeasureAlgebra μ` if the smallest
$\sigma$-subalgebra containing `S` is `⊤`. -/
def IsSigmaGenerating {μ : Measure X} (S : Set (MeasureAlgebra μ)) : Prop :=
  sigmaSubalgebraGenerated S = ⊤

/-- Definitional unfolding of `PaperLib.MeasureTheory.MeasureAlgebra.IsSigmaGenerating`. -/
theorem isSigmaGenerating_def {μ : Measure X} (S : Set (MeasureAlgebra μ)) :
    IsSigmaGenerating S ↔ sigmaSubalgebraGenerated S = ⊤ := Iff.rfl

/-- Simp characterization of `IsSigmaGenerating`. -/
@[simp, grind =] theorem isSigmaGenerating_iff {μ : Measure X} {S : Set (MeasureAlgebra μ)} :
    IsSigmaGenerating S ↔ sigmaSubalgebraGenerated S = ⊤ := Iff.rfl

/-- `Set.univ` always $\sigma$-generates `MeasureAlgebra μ`. -/
theorem isSigmaGenerating_univ {μ : Measure X} :
    IsSigmaGenerating (Set.univ : Set (MeasureAlgebra μ)) := sigmaSubalgebraGenerated_univ μ

/-- Supersets of $\sigma$-generating families are $\sigma$-generating. -/
theorem IsSigmaGenerating.mono {μ : Measure X} {S T : Set (MeasureAlgebra μ)}
    (hS : IsSigmaGenerating S) (hST : S ⊆ T) : IsSigmaGenerating T :=
  top_unique (hS.symm.le.trans (sigmaSubalgebraGenerated_mono hST))

end SigmaSubalgebra

/-- If a family `G ⊆ Set X` generates the ambient measurable space `mX`, its quotient classes
$\sigma$-generate `MeasureAlgebra μ`. -/
theorem isSigmaGenerating_of_eq_generateFrom {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) {G : Set (Set X)} (hgen : mX = MeasurableSpace.generateFrom G) :
    IsSigmaGenerating {a : MeasureAlgebra μ | ∃ s ∈ G, ∃ hs : MeasurableSet s,
      a = MeasureAlgebra.mk μ s hs} := by
  let S := {a : MeasureAlgebra μ | ∃ s ∈ G, ∃ hs : MeasurableSet s, a = MeasureAlgebra.mk μ s hs}
  have hG : ∀ s ∈ G, MeasurableSet s := fun s hs ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  have hmX_le : mX ≤
      { MeasurableSet' := fun E ↦ ∃ hE, MeasureAlgebra.mk μ E hE ∈ sigmaSubalgebraGenerated S
        measurableSet_empty := ⟨.empty, MeasureAlgebra.mk_empty (μ := μ) ▸
          (sigmaSubalgebraGenerated S).bot_mem⟩
        measurableSet_compl := fun _ ⟨hE, hm⟩ ↦ ⟨hE.compl, by
          rw [MeasureAlgebra.mk_compl μ hE]; exact (sigmaSubalgebraGenerated S).compl_mem hm⟩
        measurableSet_iUnion := fun f hf ↦ by
          choose hf_m hf_in using hf
          exact ⟨.iUnion hf_m, MeasureAlgebra.cSup_mk f hf_m ▸
            (sigmaSubalgebraGenerated S).cSup_mem hf_in⟩ } :=
    le_trans (le_of_eq hgen) (MeasurableSpace.generateFrom_le fun s hs ↦
      ⟨hG s hs, subset_sigmaSubalgebraGenerated S ⟨s, hs, hG s hs, rfl⟩⟩)
  exact top_unique fun a _ ↦ MeasureAlgebra.ind (fun E hE ↦ (hmX_le E hE).2) a

/-! ### 2. Maharam Type, Conditional Trace Measures, Principal Ideals, and Homogeneity -/

section MaharamTypeAndCondMeasure
variable {X : Type u} [MeasurableSpace X]

/-- The subtype of $\sigma$-generating subsets of `MeasureAlgebra μ` is inhabited by `Set.univ`. -/
instance instNonemptyIsSigmaGeneratingSubtype (μ : Measure X) :
    Nonempty {S : Set (MeasureAlgebra μ) // MeasureAlgebra.IsSigmaGenerating S} :=
  ⟨⟨Set.univ, MeasureAlgebra.isSigmaGenerating_univ⟩⟩

/-- The **Maharam type** $\tau(\mu)$ of a measure $\mu$: the minimum cardinality of a
$\sigma$-generating subset of `MeasureAlgebra μ`. -/
noncomputable def maharamType (μ : Measure X) : Cardinal.{u} :=
  ⨅ (S : {S : Set (MeasureAlgebra μ) // MeasureAlgebra.IsSigmaGenerating S}), #S.1

/-- Definitional unfolding of `PaperLib.MeasureTheory.MeasureAlgebra.maharamType`. -/
theorem maharamType_def (μ : Measure X) :
    maharamType μ =
      ⨅ (S : {S : Set (MeasureAlgebra μ) // MeasureAlgebra.IsSigmaGenerating S}), #S.1 := by rfl

/-- Any $\sigma$-generating subset `S` bounds `maharamType μ` from above by `#S`. -/
theorem maharamType_le_of_isSigmaGenerating {μ : Measure X} {S : Set (MeasureAlgebra μ)}
    (hS : IsSigmaGenerating S) : maharamType μ ≤ #S :=
  ciInf_le (OrderBot.bddBelow _) (⟨S, hS⟩ : {T : Set (MeasureAlgebra μ) // IsSigmaGenerating T})

/-- Attainment of the Maharam type by a minimal $\sigma$-generating set `S`. -/
theorem exists_isSigmaGenerating_card_eq_maharamType (μ : Measure X) :
    ∃ S : Set (MeasureAlgebra μ), IsSigmaGenerating S ∧ #S = maharamType μ :=
  let ⟨⟨S, hS⟩, hc⟩ :=
    ciInf_mem (fun S : {S : Set (MeasureAlgebra μ) // IsSigmaGenerating S} ↦ #S.1)
  ⟨S, hS, hc⟩

/-- Normalized trace (conditional) measure $\mu_A := \mu(A)^{-1} (\mu \restriction A)$ on $A$. -/
noncomputable def condMeasure (μ : Measure X) (A : Set X) : Measure X := (μ A)⁻¹ • μ.restrict A

/-- Definitional unfolding of `PaperLib.MeasureTheory.MeasureAlgebra.condMeasure`. -/
theorem condMeasure_def (μ : Measure X) (A : Set X) :
    condMeasure μ A = (μ A)⁻¹ • μ.restrict A := by rfl

/-- Evaluation of `condMeasure μ A` on a measurable set `B`. -/
@[simp, grind =] theorem condMeasure_apply (μ : Measure X) (A : Set X) {B : Set X}
    (hB : MeasurableSet B) : condMeasure μ A B = (μ A)⁻¹ * μ (B ∩ A) := by
  rw [condMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hB]

/-- Conditioning on a $\mu$-null set yields the zero measure. -/
theorem condMeasure_eq_zero_of_measure_eq_zero {μ : Measure X} {A : Set X} (h0 : μ A = 0) :
    condMeasure μ A = 0 := by
  ext B hB; simp [condMeasure_apply μ A hB, measure_mono_null inter_subset_right h0]

/-- Whenever $\mu(A) \ne 0$ and $\mu(A) \ne \infty$, `condMeasure μ A` is a probability measure. -/
theorem isProbabilityMeasure_condMeasure {μ : Measure X} {A : Set X} (h0 : μ A ≠ 0)
    (htop : μ A ≠ ∞) : IsProbabilityMeasure (condMeasure μ A) :=
  ⟨by rw [condMeasure_apply μ A .univ, univ_inter, ENNReal.inv_mul_cancel h0 htop]⟩

/-- For a finite measure $\mu$ and $\mu(A) \ne 0$, `condMeasure μ A` is a probability measure. -/
theorem isProbabilityMeasure_condMeasure_of_isFiniteMeasure {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (h0 : μ A ≠ 0) : IsProbabilityMeasure (condMeasure μ A) :=
  isProbabilityMeasure_condMeasure h0 (measure_ne_top μ A)

/-- Conditioning a finite measure on any set yields a finite measure. -/
instance instIsFiniteMeasureCondMeasure {μ : Measure X} [IsFiniteMeasure μ] (A : Set X) :
    IsFiniteMeasure (condMeasure μ A) := by
  by_cases h0 : μ A = 0
  · rw [condMeasure_eq_zero_of_measure_eq_zero h0]; infer_instance
  · have := isProbabilityMeasure_condMeasure_of_isFiniteMeasure h0; infer_instance

/-- Conditioning an atomless measure on any measurable set preserves atomlessness. -/
theorem isAtomless_condMeasure {μ : Measure X} [IsAtomless μ] {A : Set X}
    (hA : MeasurableSet A) : IsAtomless (condMeasure μ A) := by
  by_cases h0 : μ A = 0
  · rw [condMeasure_eq_zero_of_measure_eq_zero h0]; infer_instance
  · have : IsAtomless (μ.restrict A) := IsAtomless.restrict hA
    exact IsAtomless.smul (ENNReal.inv_ne_top.mpr h0)

private noncomputable def toCondAlg (μ : Measure X) (A : Set X) :
    MeasureAlgebra μ → MeasureAlgebra (condMeasure μ A) :=
  Quotient.lift (fun B ↦ MeasureAlgebra.mk (condMeasure μ A) B.1 B.2) fun B₁ B₂ h ↦ by
    rw [MeasureAlgebra.mk_eq_mk_iff, condMeasure_apply μ A (B₁.2.symmDiff B₂.2),
      measure_mono_null inter_subset_left h, mul_zero]

/-- Conditioning on an arbitrary subset `A ⊆ X` never increases the Maharam type. -/
theorem maharamType_condMeasure_le (μ : Measure X) (A : Set X) :
    maharamType (condMeasure μ A) ≤ maharamType μ := by
  obtain ⟨S, hS, hcard⟩ := exists_isSigmaGenerating_card_eq_maharamType μ; rw [← hcard]
  refine (maharamType_le_of_isSigmaGenerating (S := toCondAlg μ A '' S) ?_).trans mk_image_le
  let B := sigmaSubalgebraGenerated (toCondAlg μ A '' S)
  let preB : SigmaSubalgebra μ :=
    { carrier := toCondAlg μ A ⁻¹' B
      top_mem' := B.top_mem
      compl_mem' := MeasureAlgebra.ind fun _ _ ha ↦ B.compl_mem ha
      cSup_mem' := fun {f} hf ↦ by
        choose E hE using fun n ↦ MeasureAlgebra.ofMeasurableSubtype_surjective μ (f n)
        have hfE : ∀ n, f n = MeasureAlgebra.mk μ (E n).1 (E n).2 :=
          fun n ↦ (hE n).symm.trans (MeasureAlgebra.ofMeasurableSubtype_apply μ (E n))
        have hmem : ∀ n, MeasureAlgebra.mk (condMeasure μ A) (E n).1 (E n).2 ∈ B := fun n ↦ by
          have hn := hf n; rw [mem_preimage, hfE n] at hn; exact hn
        rw [mem_preimage, funext hfE, MeasureAlgebra.cSup_mk]
        change MeasureAlgebra.mk (condMeasure μ A) (⋃ n, (E n).1) _ ∈ B
        rw [← MeasureAlgebra.cSup_mk (fun n ↦ (E n).1) (fun n ↦ (E n).2)]
        exact B.cSup_mem hmem }
  have hpre : preB = ⊤ := top_unique (hS ▸ sigmaSubalgebraGenerated_le_iff.mpr
    fun x hx ↦ subset_sigmaSubalgebraGenerated _ (mem_image_of_mem _ hx))
  refine top_unique (MeasureAlgebra.ind fun D hD _ ↦ ?_)
  have htop_mem : MeasureAlgebra.mk μ D hD ∈ preB := hpre ▸ SigmaSubalgebra.mem_top _
  exact htop_mem

/-- Principal-ideal order isomorphism between `{x : MeasureAlgebra μ // x ≤ [A]}` and
`MeasureAlgebra (condMeasure μ A)` whenever `μ A ≠ ∞`. -/
noncomputable def principalIdealOrderIso {μ : Measure X} {A : Set X}
    (hA : MeasurableSet A) (hAfin : μ A ≠ ∞) :
    {x : MeasureAlgebra μ // x ≤ MeasureAlgebra.mk μ A hA} ≃o
      MeasureAlgebra (condMeasure μ A) :=
  let fwd : MeasureAlgebra μ → MeasureAlgebra (condMeasure μ A) :=
    Quotient.lift (fun B ↦ MeasureAlgebra.mk (condMeasure μ A) B.1 B.2) fun B₁ B₂ h ↦ by
      rw [MeasureAlgebra.mk_eq_mk_iff, condMeasure_apply μ A (B₁.2.symmDiff B₂.2),
        measure_mono_null inter_subset_left h, mul_zero]
  let bwd : MeasureAlgebra (condMeasure μ A) → MeasureAlgebra μ :=
    Quotient.lift (fun C ↦ MeasureAlgebra.mk μ (C.1 ∩ A) (C.2.inter hA)) fun C₁ C₂ h ↦ by
      rw [MeasureAlgebra.mk_eq_mk_iff, show (C₁.1 ∩ A) ∆ (C₂.1 ∩ A) = (C₁.1 ∆ C₂.1) ∩ A by
        ext z; simp only [mem_symmDiff, mem_inter_iff]; tauto]
      have hcond : (μ A)⁻¹ * μ ((C₁.1 ∆ C₂.1) ∩ A) = 0 := by
        rwa [← condMeasure_apply μ A (C₁.2.symmDiff C₂.2)]
      exact (eq_or_ne (μ A) 0).elim (measure_mono_null inter_subset_right) fun _ ↦
        (mul_eq_zero.mp hcond).resolve_left (ENNReal.inv_ne_zero.mpr hAfin)
  { toFun := fun x ↦ fwd x.1
    invFun := fun y ↦ ⟨bwd y, MeasureAlgebra.ind (fun C hC ↦ by
      change MeasureAlgebra.mk μ (C ∩ A) (hC.inter hA) ≤ MeasureAlgebra.mk μ A hA
      rw [MeasureAlgebra.mk_le_mk_iff, sdiff_eq_empty.mpr inter_subset_right, measure_empty]) y⟩
    left_inv := fun ⟨b, hb⟩ ↦ Subtype.ext <| by
      revert hb; refine MeasureAlgebra.ind (fun B hB hb ↦ ?_) b
      change MeasureAlgebra.mk μ (B ∩ A) (hB.inter hA) = MeasureAlgebra.mk μ B hB
      rw [MeasureAlgebra.mk_le_mk_iff] at hb
      rw [MeasureAlgebra.mk_eq_mk_iff, show (B ∩ A) ∆ B = B \ A by
        ext z; simp only [mem_symmDiff, mem_inter_iff, Set.mem_sdiff]; tauto]
      exact hb
    right_inv := MeasureAlgebra.ind fun C hC ↦ by
      change MeasureAlgebra.mk (condMeasure μ A) (C ∩ A) (hC.inter hA) =
        MeasureAlgebra.mk (condMeasure μ A) C hC
      rw [MeasureAlgebra.mk_eq_mk_iff, condMeasure_apply μ A ((hC.inter hA).symmDiff hC),
        show ((C ∩ A) ∆ C) ∩ A = ∅ by
          ext z; simp only [mem_inter_iff, mem_symmDiff, mem_empty_iff_false, iff_false]; tauto,
        measure_empty, mul_zero]
    map_rel_iff' := fun {x₁ x₂} ↦ by
      rcases x₁ with ⟨a₁, ha₁⟩; rcases x₂ with ⟨a₂, ha₂⟩; revert ha₁ ha₂
      refine MeasureAlgebra.ind (fun B₁ hB₁ ↦ ?_) a₁
      refine MeasureAlgebra.ind (fun B₂ hB₂ ha₁ _ ↦ ?_) a₂
      rw [MeasureAlgebra.mk_le_mk_iff] at ha₁
      change MeasureAlgebra.mk (condMeasure μ A) B₁ hB₁ ≤
          MeasureAlgebra.mk (condMeasure μ A) B₂ hB₂ ↔
        MeasureAlgebra.mk μ B₁ hB₁ ≤ MeasureAlgebra.mk μ B₂ hB₂
      rw [MeasureAlgebra.mk_le_mk_iff, MeasureAlgebra.mk_le_mk_iff,
        condMeasure_apply μ A (hB₁.diff hB₂)]
      have hsplit : B₁ \ B₂ = ((B₁ \ B₂) ∩ A) ∪ ((B₁ \ B₂) \ A) := (inter_union_sdiff _ _).symm
      have hnull : μ ((B₁ \ B₂) \ A) = 0 :=
        measure_mono_null (fun _ hz ↦ show _ ∈ B₁ \ A from ⟨hz.1.1, hz.2⟩) ha₁
      by_cases hA0 : μ A = 0
      · have hBA0 : μ ((B₁ \ B₂) ∩ A) = 0 := measure_mono_null inter_subset_right hA0
        rw [hBA0, mul_zero, hsplit, measure_union_null hBA0 hnull]
      · rw [mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.mpr hAfin)]
        exact ⟨fun h ↦ hsplit ▸ measure_union_null h hnull, measure_mono_null inter_subset_left⟩ }

/-- Forward action of `principalIdealOrderIso` on `[B]`. -/
@[simp, grind =] theorem principalIdealOrderIso_apply_mk {μ : Measure X} {A B : Set X}
    (hA : MeasurableSet A) (hAfin : μ A ≠ ∞) (hB : MeasurableSet B)
    (hle : MeasureAlgebra.mk μ B hB ≤ MeasureAlgebra.mk μ A hA) :
    principalIdealOrderIso hA hAfin ⟨MeasureAlgebra.mk μ B hB, hle⟩ =
      MeasureAlgebra.mk (condMeasure μ A) B hB := by rfl

/-- Inverse action of `principalIdealOrderIso` on `[C]`. -/
@[simp, grind =] theorem principalIdealOrderIso_symm_apply_mk {μ : Measure X} {A C : Set X}
    (hA : MeasurableSet A) (hAfin : μ A ≠ ∞) (hC : MeasurableSet C) :
    ((principalIdealOrderIso hA hAfin).symm (MeasureAlgebra.mk (condMeasure μ A) C hC)).1 =
      MeasureAlgebra.mk μ (C ∩ A) (hC.inter hA) := by rfl

/-- Valuation scaling along `principalIdealOrderIso`:
$\overline{\mu_A}(\Psi_A(x)) = \mu(A)^{-1} \bar{\mu}(x)$. -/
theorem measure_principalIdealOrderIso {μ : Measure X} {A : Set X} (hA : MeasurableSet A)
    (hAfin : μ A ≠ ∞) (x : {x : MeasureAlgebra μ // x ≤ MeasureAlgebra.mk μ A hA}) :
    (principalIdealOrderIso hA hAfin x).measure = (μ A)⁻¹ * x.1.measure := by
  rcases x with ⟨b, hb⟩; revert hb; refine MeasureAlgebra.ind (fun B hB hb ↦ ?_) b
  rw [principalIdealOrderIso_apply_mk, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
    condMeasure_apply μ A hB]; rw [MeasureAlgebra.mk_le_mk_iff] at hb
  rw [show μ B = μ (B ∩ A) by
    conv_lhs => rw [← inter_union_sdiff B A]
    rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hB.diff hA), hb,
      add_zero]]

/-- A measure $\mu$ has a **homogeneous** measure algebra if `MeasureAlgebra μ` contains a nonzero
element and every measurable set $A$ with $\mu(A) \ne 0$ satisfies
`maharamType (condMeasure μ A) = maharamType μ`. -/
def IsHomogeneous (μ : Measure X) : Prop :=
  (∃ a : MeasureAlgebra μ, a ≠ ⊥) ∧
    ∀ ⦃A : Set X⦄, MeasurableSet A → μ A ≠ 0 →
      MeasureAlgebra.maharamType (MeasureAlgebra.condMeasure μ A) = MeasureAlgebra.maharamType μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.MeasureAlgebra.IsHomogeneous`. -/
theorem isHomogeneous_def (μ : Measure X) :
    IsHomogeneous μ ↔ (∃ a : MeasureAlgebra μ, a ≠ ⊥) ∧
      ∀ ⦃A : Set X⦄, MeasurableSet A → μ A ≠ 0 →
        maharamType (condMeasure μ A) = maharamType μ := Iff.rfl

/-- Equivalence characterization of `MeasureAlgebra.IsHomogeneous`. -/
@[grind =] theorem isHomogeneous_iff {μ : Measure X} :
    IsHomogeneous μ ↔ (∃ a : MeasureAlgebra μ, a ≠ ⊥) ∧
      ∀ ⦃A : Set X⦄, MeasurableSet A → μ A ≠ 0 →
        maharamType (condMeasure μ A) = maharamType μ := Iff.rfl

/-- Nonzero witness extracted from `MeasureAlgebra.IsHomogeneous`. -/
theorem IsHomogeneous.exists_ne_bot {μ : Measure X} (h : IsHomogeneous μ) :
    ∃ a : MeasureAlgebra μ, a ≠ ⊥ := h.1

/-- Conditional Maharam-type constancy extracted from `MeasureAlgebra.IsHomogeneous`. -/
theorem IsHomogeneous.maharamType_condMeasure_eq {μ : Measure X} (h : IsHomogeneous μ)
    {A : Set X} (hA : MeasurableSet A) (hA0 : μ A ≠ 0) :
    maharamType (condMeasure μ A) = maharamType μ := h.2 hA hA0

/-- For `[NeZero μ]`, homogeneity simplifies to constancy of `maharamType` on positive sets. -/
theorem isHomogeneous_iff_of_neZero {μ : Measure X} [NeZero μ] :
    IsHomogeneous μ ↔
      ∀ ⦃A : Set X⦄, MeasurableSet A → μ A ≠ 0 → maharamType (condMeasure μ A) = maharamType μ :=
  and_iff_right ⟨⊤, top_ne_bot⟩

end MaharamTypeAndCondMeasure

/-! ### 3. Measure Algebra Isomorphisms and Invariance of Maharam Type and Homogeneity -/

section OrderIsoAndMeasureAlgebraIso

/-- Every `OrderIso` between measure algebras commutes with countable suprema `cSup`. -/
theorem orderIso_map_cSup {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : MeasureAlgebra μ ≃o MeasureAlgebra ν)
    {ι : Type*} [Countable ι] (f : ι → MeasureAlgebra μ) :
    e (MeasureAlgebra.cSup f) = MeasureAlgebra.cSup (fun i ↦ e (f i)) := by
  have hlub : IsLUB (e '' Set.range f) (e (MeasureAlgebra.cSup f)) := by
    rw [OrderIso.isLUB_image, e.symm_apply_apply]; exact MeasureAlgebra.isLUB_range_cSup f
  rw [← Set.range_comp] at hlub
  exact hlub.unique (MeasureAlgebra.isLUB_range_cSup (fun i ↦ e (f i)))

/-- Every `OrderIso` between measure algebras commutes with countable infima `cInf`. -/
theorem orderIso_map_cInf {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : MeasureAlgebra μ ≃o MeasureAlgebra ν)
    {ι : Type*} [Countable ι] (f : ι → MeasureAlgebra μ) :
    e (MeasureAlgebra.cInf f) = MeasureAlgebra.cInf (fun i ↦ e (f i)) := by
  have hglb : IsGLB (e '' Set.range f) (e (MeasureAlgebra.cInf f)) := by
    rw [OrderIso.isGLB_image, e.symm_apply_apply]; exact MeasureAlgebra.isGLB_range_cInf f
  rw [← Set.range_comp] at hglb
  exact hglb.unique (MeasureAlgebra.isGLB_range_cInf (fun i ↦ e (f i)))

/-- Pushforward order isomorphism `SigmaSubalgebra μ ≃o SigmaSubalgebra ν` along an `OrderIso`. -/
def SigmaSubalgebra.mapOrderIso {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : MeasureAlgebra μ ≃o MeasureAlgebra ν) :
    SigmaSubalgebra μ ≃o SigmaSubalgebra ν where
  toFun B := ⟨e '' B, ⟨⊤, B.top_mem, top_unique (e.symm_apply_le.mp le_top)⟩,
    by rintro _ ⟨a, ha, rfl⟩; exact ⟨aᶜ, B.compl_mem ha, map_compl' e a⟩,
    fun {f} hf ↦ ⟨MeasureAlgebra.cSup fun n ↦ e.symm (f n),
      B.cSup_mem fun n ↦ by obtain ⟨a, ha, h⟩ := hf n; rwa [← h, e.symm_apply_apply],
      by rw [orderIso_map_cSup]; simp only [e.apply_symm_apply]⟩⟩
  invFun C := ⟨e.symm '' C, ⟨⊤, C.top_mem, top_unique (e.symm.symm_apply_le.mp le_top)⟩,
    by rintro _ ⟨b, hb, rfl⟩; exact ⟨bᶜ, C.compl_mem hb, map_compl' e.symm b⟩,
    fun {f} hf ↦ ⟨MeasureAlgebra.cSup fun n ↦ e (f n),
      C.cSup_mem fun n ↦ by obtain ⟨b, hb, h⟩ := hf n; rwa [← h, e.apply_symm_apply],
      by rw [orderIso_map_cSup]; simp only [e.symm_apply_apply]⟩⟩
  left_inv B := by ext a; change a ∈ e.symm '' (e '' B) ↔ a ∈ B; simp
  right_inv C := by ext b; change b ∈ e '' (e.symm '' C) ↔ b ∈ C; simp
  map_rel_iff' := image_subset_image_iff e.injective

/-- Carrier set of `SigmaSubalgebra.mapOrderIso e B`. -/
@[simp, grind =] theorem SigmaSubalgebra.coe_mapOrderIso {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : MeasureAlgebra μ ≃o MeasureAlgebra ν) (B : SigmaSubalgebra μ) :
    (SigmaSubalgebra.mapOrderIso e B : Set (MeasureAlgebra ν)) = e '' B := by rfl

private lemma isSigmaGenerating_image_of_orderIso {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} (e : MeasureAlgebra μ ≃o MeasureAlgebra ν)
    {S : Set (MeasureAlgebra μ)} (hS : IsSigmaGenerating S) : IsSigmaGenerating (e '' S) := by
  refine top_unique fun b _ ↦ ?_
  have hsub : S ⊆ (SigmaSubalgebra.mapOrderIso e).symm (sigmaSubalgebraGenerated (e '' S)) :=
    fun a ha ↦ ⟨e a, subset_sigmaSubalgebraGenerated _ (mem_image_of_mem e ha),
      e.symm_apply_apply a⟩
  have hmem : e.symm b ∈ (SigmaSubalgebra.mapOrderIso e).symm
      (sigmaSubalgebraGenerated (e '' S)) :=
    (hS ▸ sigmaSubalgebraGenerated_le_iff.mpr hsub) (SigmaSubalgebra.mem_top _)
  rcases hmem with ⟨c, hc, hcb⟩; rwa [← e.symm.injective hcb]

/-- `OrderIso` image preserves `IsSigmaGenerating`. -/
theorem isSigmaGenerating_image_orderIso_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : MeasureAlgebra μ ≃o MeasureAlgebra ν)
    {S : Set (MeasureAlgebra μ)} : IsSigmaGenerating (e '' S) ↔ IsSigmaGenerating S :=
  ⟨fun h ↦ by simpa [image_image] using isSigmaGenerating_image_of_orderIso e.symm h,
   isSigmaGenerating_image_of_orderIso e⟩

private lemma lift_maharamType_le_of_orderIso {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : MeasureAlgebra μ ≃o MeasureAlgebra ν) :
    Cardinal.lift.{u} (maharamType ν) ≤ Cardinal.lift.{v} (maharamType μ) := by
  obtain ⟨S, hS, hcard⟩ := exists_isSigmaGenerating_card_eq_maharamType μ
  exact (Cardinal.lift_le.mpr (maharamType_le_of_isSigmaGenerating
    (isSigmaGenerating_image_of_orderIso e hS))).trans_eq
    ((Cardinal.lift_mk_eq'.mpr ⟨(Equiv.Set.image e S e.injective).symm⟩).trans
      (congrArg Cardinal.lift hcard))

/-- Universe-polymorphic Maharam-type invariance across any `OrderIso` of measure algebras. -/
theorem lift_maharamType_eq_of_orderIso {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : MeasureAlgebra μ ≃o MeasureAlgebra ν) :
    Cardinal.lift.{v} (maharamType μ) = Cardinal.lift.{u} (maharamType ν) :=
  le_antisymm (lift_maharamType_le_of_orderIso e.symm) (lift_maharamType_le_of_orderIso e)

/-- Same-universe Maharam-type invariance across any `OrderIso` of measure algebras. -/
theorem maharamType_eq_of_orderIso {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : MeasureAlgebra μ ≃o MeasureAlgebra ν) :
    maharamType μ = maharamType ν := Cardinal.lift_inj.mp (lift_maharamType_eq_of_orderIso e)

/-- Valuation-preserving order isomorphism between `MeasureAlgebra μ` and `MeasureAlgebra ν`. -/
structure Iso {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) extends MeasureAlgebra μ ≃o MeasureAlgebra ν where
  /-- Preservation of the measure valuation `MeasureAlgebra.measure`. -/
  map_measure' : ∀ a : MeasureAlgebra μ, (toRelIso a).measure = a.measure

namespace Iso

section General
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Underlying `OrderIso` of a `MeasureAlgebra.Iso`. -/
abbrev toOrderIso (e : Iso μ ν) : MeasureAlgebra μ ≃o MeasureAlgebra ν := e.toRelIso

/-- `MeasureAlgebra.Iso μ ν` is an `EquivLike` type. -/
instance instEquivLike : EquivLike (Iso μ ν) (MeasureAlgebra μ) (MeasureAlgebra ν) where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.toRelIso.left_inv
  right_inv e := e.toRelIso.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `MeasureAlgebra.Iso μ ν` is an `OrderIsoClass`. -/
instance instOrderIsoClass :
    OrderIsoClass (Iso μ ν) (MeasureAlgebra μ) (MeasureAlgebra ν) where
  map_le_map_iff e _ _ := e.toRelIso.map_rel_iff

/-- Extensionality for `MeasureAlgebra.Iso`. -/
@[ext] theorem ext {e₁ e₂ : Iso μ ν} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- `Iso` preserves `⊤`. -/
theorem map_top (e : Iso μ ν) : e ⊤ = ⊤ := top_unique (e.toOrderIso.symm_apply_le.mp le_top)

/-- `Iso` preserves `⊥`. -/
theorem map_bot (e : Iso μ ν) : e ⊥ = ⊥ := bot_unique (e.toOrderIso.le_symm_apply.mp bot_le)

/-- `Iso` preserves binary joins. -/
theorem map_sup (e : Iso μ ν) (a b : MeasureAlgebra μ) : e (a ⊔ b) = e a ⊔ e b :=
  le_antisymm (e.toOrderIso.le_symm_apply.mp (sup_le (e.toOrderIso.le_symm_apply.mpr le_sup_left)
    (e.toOrderIso.le_symm_apply.mpr le_sup_right)))
    (sup_le (e.toOrderIso.monotone le_sup_left) (e.toOrderIso.monotone le_sup_right))

/-- `Iso` preserves binary meets. -/
theorem map_inf (e : Iso μ ν) (a b : MeasureAlgebra μ) : e (a ⊓ b) = e a ⊓ e b :=
  le_antisymm (le_inf (e.toOrderIso.monotone inf_le_left) (e.toOrderIso.monotone inf_le_right))
    (e.toOrderIso.symm_apply_le.mp (le_inf (e.toOrderIso.symm_apply_le.mpr inf_le_left)
      (e.toOrderIso.symm_apply_le.mpr inf_le_right)))

/-- `Iso` preserves Boolean complements. -/
theorem map_compl (e : Iso μ ν) (a : MeasureAlgebra μ) : e aᶜ = (e a)ᶜ := map_compl' e.toOrderIso a

/-- `Iso` preserves Boolean difference. -/
theorem map_sdiff (e : Iso μ ν) (a b : MeasureAlgebra μ) : e (a \ b) = e a \ e b := by
  rw [_root_.sdiff_eq, _root_.sdiff_eq, e.map_inf, e.map_compl]

/-- `Iso` preserves Boolean symmetric difference. -/
@[grind =] theorem map_symmDiff (e : Iso μ ν) (a b : MeasureAlgebra μ) :
    e (a ∆ b) = e a ∆ e b := _root_.map_symmDiff e a b

/-- `Iso` commutes with countable suprema `cSup`. -/
@[simp, grind =] theorem map_cSup (e : Iso μ ν) {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) :
    e (MeasureAlgebra.cSup f) = MeasureAlgebra.cSup (fun i ↦ e (f i)) :=
  orderIso_map_cSup e.toRelIso f

/-- `Iso` commutes with countable infima `cInf`. -/
@[simp, grind =] theorem map_cInf (e : Iso μ ν) {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) :
    e (MeasureAlgebra.cInf f) = MeasureAlgebra.cInf (fun i ↦ e (f i)) :=
  orderIso_map_cInf e.toRelIso f

/-- `Iso` preserves the measure valuation `MeasureAlgebra.measure`. -/
@[simp, grind =] theorem map_measure (e : Iso μ ν) (a : MeasureAlgebra μ) :
    (e a).measure = a.measure := e.map_measure' a

/-- `Iso` preserves `dist` on finite measure algebras. -/
@[simp, grind =] theorem dist_map [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : Iso μ ν)
    (a b : MeasureAlgebra μ) : dist (e a) (e b) = dist a b := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, ← e.map_symmDiff, e.map_measure]

/-- Identity measure algebra isomorphism. -/
def refl (μ : Measure X) : Iso μ μ := ⟨OrderIso.refl (MeasureAlgebra μ), fun _ ↦ rfl⟩

/-- Evaluation of `Iso.refl`. -/
@[simp, grind =] theorem refl_apply (a : MeasureAlgebra μ) : Iso.refl μ a = a := by rfl

/-- Inverse of a measure algebra isomorphism. -/
def symm (e : Iso μ ν) : Iso ν μ :=
  ⟨e.toRelIso.symm, fun b ↦ (e.map_measure (e.toRelIso.symm b)).symm.trans
    (congrArg MeasureAlgebra.measure (e.toRelIso.apply_symm_apply b))⟩

/-- Left inverse law for `Iso.symm`. -/
@[simp, grind =] theorem symm_apply_apply (e : Iso μ ν) (a : MeasureAlgebra μ) :
    e.symm (e a) = a := e.toRelIso.symm_apply_apply a

/-- Right inverse law for `Iso.symm`. -/
@[simp, grind =] theorem apply_symm_apply (e : Iso μ ν) (b : MeasureAlgebra ν) :
    e (e.symm b) = b := e.toRelIso.apply_symm_apply b

/-- A measure-preserving measurable equivalence `e : X ≃ᵐ Y` induces a canonical measure algebra
isomorphism `MeasureAlgebra.Iso μ ν` sending `[A]` to `[e.symm ⁻¹' A]`. -/
noncomputable def ofMeasurePreservingEquiv (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) :
    Iso μ ν :=
  let hs : MeasurePreserving e.symm ν μ := he.symm e
  ⟨{ toFun := Quotient.lift
       (fun A ↦ MeasureAlgebra.mk ν (e.symm ⁻¹' A.1) (e.symm.measurable A.2)) fun A B h ↦ by
         rw [MeasureAlgebra.mk_eq_mk_iff, ← preimage_symmDiff,
           hs.measure_preimage (A.2.symmDiff B.2).nullMeasurableSet]; exact h
     invFun := Quotient.lift (fun B ↦ MeasureAlgebra.mk μ (e ⁻¹' B.1) (e.measurable B.2))
       fun A B h ↦ by
         rw [MeasureAlgebra.mk_eq_mk_iff, ← preimage_symmDiff,
           he.measure_preimage (A.2.symmDiff B.2).nullMeasurableSet]; exact h
     left_inv := MeasureAlgebra.ind fun A hA ↦ by
       change MeasureAlgebra.mk μ (e ⁻¹' (e.symm ⁻¹' A)) _ = MeasureAlgebra.mk μ A hA
       congr 1; ext x; simp
     right_inv := MeasureAlgebra.ind fun B hB ↦ by
       change MeasureAlgebra.mk ν (e.symm ⁻¹' (e ⁻¹' B)) _ = MeasureAlgebra.mk ν B hB
       congr 1; ext y; simp
     map_rel_iff' := fun {a b} ↦ by
       induction a using MeasureAlgebra.ind with | _ A hA =>
       induction b using MeasureAlgebra.ind with | _ B hB =>
       change MeasureAlgebra.mk ν (e.symm ⁻¹' A) _ ≤ MeasureAlgebra.mk ν (e.symm ⁻¹' B) _ ↔
         MeasureAlgebra.mk μ A hA ≤ MeasureAlgebra.mk μ B hB
       rw [MeasureAlgebra.mk_le_mk_iff, MeasureAlgebra.mk_le_mk_iff, ← Set.preimage_sdiff,
         hs.measure_preimage (hA.diff hB).nullMeasurableSet] },
   MeasureAlgebra.ind fun A hA ↦ by
     change (MeasureAlgebra.mk ν (e.symm ⁻¹' A) (e.symm.measurable hA)).measure =
       (MeasureAlgebra.mk μ A hA).measure
     rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk]
     exact hs.measure_preimage hA.nullMeasurableSet⟩

/-- Action of `ofMeasurePreservingEquiv` on `[A]`. -/
@[simp, grind =] theorem ofMeasurePreservingEquiv_apply_mk (e : X ≃ᵐ Y)
    (he : MeasurePreserving e μ ν) {A : Set X} (hA : MeasurableSet A) :
    ofMeasurePreservingEquiv e he (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk ν (e.symm ⁻¹' A) (e.symm.measurable hA) := by rfl

/-- Universe-polymorphic invariance of `maharamType` under `MeasureAlgebra.Iso`. -/
theorem lift_maharamType_eq (e : Iso μ ν) :
    Cardinal.lift.{v} (maharamType μ) = Cardinal.lift.{u} (maharamType ν) :=
  lift_maharamType_eq_of_orderIso e.toRelIso

/-- Induced measure algebra isomorphism between `condMeasure μ A` and `condMeasure ν B` when
`e [A] = [B]` and `μ, ν` are finite measures. -/
noncomputable def condIso [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : Iso μ ν)
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : e (MeasureAlgebra.mk μ A hA) = MeasureAlgebra.mk ν B hB) :
    Iso (condMeasure μ A) (condMeasure ν B) :=
  let eIdeal : {x : MeasureAlgebra μ // x ≤ MeasureAlgebra.mk μ A hA} ≃o
      {y : MeasureAlgebra ν // y ≤ MeasureAlgebra.mk ν B hB} :=
    { toFun := fun x ↦ ⟨e x.1, hAB ▸ (OrderIsoClass.map_le_map_iff e).mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1,
        (OrderIsoClass.map_le_map_iff e).mp (by simpa [hAB] using y.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := OrderIsoClass.map_le_map_iff e }
  let pA := principalIdealOrderIso (μ := μ) hA (measure_ne_top μ A)
  let pB := principalIdealOrderIso (μ := ν) hB (measure_ne_top ν B)
  ⟨pA.symm.trans (eIdeal.trans pB), fun u ↦ by
    have hmeas_eq : ν B = μ A := by
      rw [← MeasureAlgebra.measure_mk B hB, ← hAB, e.map_measure, MeasureAlgebra.measure_mk]
    obtain ⟨x, rfl⟩ := pA.surjective u
    change (pB (eIdeal (pA.symm (pA x)))).measure = (pA x).measure
    rw [pA.symm_apply_apply, measure_principalIdealOrderIso, measure_principalIdealOrderIso,
      hmeas_eq]
    exact congrArg ((μ A)⁻¹ * ·) (e.map_measure x.1)⟩

/-- Evaluation of `Iso.condIso` via the principal-ideal order isomorphisms. -/
@[simp, grind =] theorem condIso_apply [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : Iso μ ν)
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : e (MeasureAlgebra.mk μ A hA) = MeasureAlgebra.mk ν B hB)
    (u : MeasureAlgebra (condMeasure μ A)) :
    e.condIso hA hB hAB u =
      principalIdealOrderIso hB (measure_ne_top ν B)
        ⟨e ((principalIdealOrderIso hA (measure_ne_top μ A)).symm u).1,
          hAB ▸ (OrderIsoClass.map_le_map_iff e).mpr
            ((principalIdealOrderIso hA (measure_ne_top μ A)).symm u).2⟩ := by rfl

private lemma isHomogeneous_of_iso [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : Iso μ ν)
    (hH : IsHomogeneous μ) : IsHomogeneous ν := by
  rcases hH with ⟨⟨a, ha⟩, hhom⟩
  refine ⟨⟨e a, fun h0 ↦ ha (EquivLike.injective e (h0.trans e.map_bot.symm))⟩, fun B hB hB0 ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, e a₀ = MeasureAlgebra.mk ν B hB := ⟨e.symm _, e.apply_symm_apply _⟩
  induction a₀ using MeasureAlgebra.ind with | _ A hA =>
  have hA0 : μ A ≠ 0 := by
    rwa [← MeasureAlgebra.measure_mk A hA, ← e.map_measure (MeasureAlgebra.mk μ A hA), ha₀,
      MeasureAlgebra.measure_mk]
  exact Cardinal.lift_inj.mp ((e.condIso hA hB ha₀).lift_maharamType_eq.symm.trans
    ((congrArg Cardinal.lift (hhom hA hA0)).trans e.lift_maharamType_eq))

/-- Measure algebra isomorphisms between finite measures preserve `MeasureAlgebra.IsHomogeneous`. -/
theorem isHomogeneous_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : Iso μ ν) :
    IsHomogeneous μ ↔ IsHomogeneous ν := ⟨isHomogeneous_of_iso e, isHomogeneous_of_iso e.symm⟩

end General

/-- Composition of measure algebra isomorphisms. -/
def trans {X : Type u} {Y : Type v} {W : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
    {μ : Measure X} {ν : Measure Y} {κ : Measure W} (e₁ : Iso μ ν) (e₂ : Iso ν κ) : Iso μ κ :=
  ⟨e₁.toRelIso.trans e₂.toRelIso, fun a ↦ (e₂.map_measure (e₁ a)).trans (e₁.map_measure a)⟩

/-- Evaluation of `Iso.trans`. -/
@[simp, grind =] theorem trans_apply {X : Type u} {Y : Type v} {W : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
    {μ : Measure X} {ν : Measure Y} {κ : Measure W} (e₁ : Iso μ ν) (e₂ : Iso ν κ)
    (a : MeasureAlgebra μ) : e₁.trans e₂ a = e₂ (e₁ a) := by rfl

/-- Same-universe invariance of `maharamType` under `MeasureAlgebra.Iso`. -/
theorem maharamType_eq {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Iso μ ν) : maharamType μ = maharamType ν :=
  maharamType_eq_of_orderIso e.toRelIso

end Iso
end OrderIsoAndMeasureAlgebraIso
end MeasureAlgebra
end PaperLib.MeasureTheory
