module

public import PaperLib.Order.CompleteBooleanAlgebra.MeasureAlgebraGaifman.MeasureAlgebraGaifman
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.SetTheory.Cardinal.Ordinal

import PaperLib.Order.BooleanAlgebra.IndependentFamily
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.OuterMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Order.Basic
import TauCeti.Order.SymmDiff

/-!
# Loomis–Sikorski Borel Representation, Sikorski Injectivity, Cardinality, and Weak Distributivity

Four pillars of $\sigma$-complete and complete Boolean algebra theory under standard Lean axioms:
Baire and full Borel Loomis–Sikorski representations modulo meagre sets, Sikorski injectivity and
its completeness converse via retracts, the continuum bound $|B| \ge 2^{\aleph_0}$ via independent
families, and weak $(\omega, \omega)$-distributivity (`Order.GanterMeasureArguesian`) of finite
measure algebras separated from full $(\omega, \omega)$-distributivity and Baire regular opens.

## Main declarations

- `sigmaBooleanAlgebraOfIsSigmaComplete`, `isSigmaComplete_of_sigmaBooleanAlgebra`,
  `baireMeasurableSpace_le_borel`, `loomisSikorski_sigmaBoolean_borelModMeager_iso`,
  `stoneSpectrum_extremallyDisconnected`, `BorelSet`, `meagerBorelIdeal`,
  `loomisSikorskiCompleteBorelIso`: Baire and full Borel Loomis–Sikorski representations.
- `sikorskiExtension_completeBoolean_isInjective`, `sikorskiExtension_subalgebra`,
  `sikorskiRetract_of_injective_into_booleanAlgebra`, `completeBoolean_of_monotone_retract`,
  `isComplete_iff_injective`: Sikorski injectivity and retract characterizations of completeness.
- `completeBoolean_infinite_uncountableCard_2Aleph0`, `sigmaBoolean_infinite_card_ge_twoAleph0`,
  `not_exists_countablyInfinite_sigmaBooleanAlgebra`,
  `completeBoolean_twoPow_indepFamily_of_disjoint`,
  `finiteCofiniteNat_countablyInfinite_and_not_isSigmaComplete`: continuum bounds and sharpness.
- `IsOmegaDistributive`, `isWeaklyOmegaDistributive_iff_eq`,
  `isWeaklyOmegaDistributive_iff_monotone`, `MeasureNullQuotient`,
  `isWeaklyOmegaDistributive_measureNullQuotient`,
  `atomless_measureAlgebra_weaklyOmegaDistributive_witness`,
  `not_isWeaklyOmegaDistributive_regularOpen_natFun`: weak distributivity and separation witnesses.

## Source correspondence

Corresponds 1-to-1 to `LoomisSikorskiRepresentation.tex` (`\label{lsbi:sec_main}`):
- `\label{lsbi:subsec_loomis}`: `lsbi:def_sigma_bridge`–`lsbi:thm_loomis_borel`
- `\label{lsbi:subsec_sikorski}`: `lsbi:thm_sikorski_injective`–`lsbi:thm_complete_iff_injective`
- `\label{lsbi:subsec_continuum}`: `lsbi:lem_indep_injective`–`lsbi:ex_fincofin_sharpness`
- `\label{lsbi:subsec_weak_dist}`: `lsbi:def_weak_dist`–`lsbi:thm_regular_open_not_weak_dist`
-/

public section

universe u v

namespace Order.LoomisGratzerEsakia

open Filter Set Topology Cardinal MeasureTheory
open scoped Cardinal ENNReal

/-! ### 1. Loomis–Sikorski Representation (Baire and Borel Modulo Meagre) -/

section SigmaBridgeAndBaire

/-- Construct `SigmaBooleanAlgebra B` from `BooleanAlgebra.IsSigmaComplete B`. -/
@[expose, instance_reducible]
noncomputable def sigmaBooleanAlgebraOfIsSigmaComplete (B : Type*) [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] : SigmaBooleanAlgebra B where
  csup f := BooleanAlgebra.cSup f; le_csup f k := BooleanAlgebra.le_cSup f k
  csup_le {_ _} h := BooleanAlgebra.cSup_le h

/-- `SigmaBooleanAlgebra.csup` under `sigmaBooleanAlgebraOfIsSigmaComplete` is
`BooleanAlgebra.cSup`. -/
@[simp] theorem csup_sigmaBooleanAlgebraOfIsSigmaComplete {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] (f : ℕ → B) :
    @SigmaBooleanAlgebra.csup B (sigmaBooleanAlgebraOfIsSigmaComplete B) f =
      BooleanAlgebra.cSup f := by rfl

/-- Every `SigmaBooleanAlgebra B` satisfies `BooleanAlgebra.IsSigmaComplete B`. -/
theorem isSigmaComplete_of_sigmaBooleanAlgebra (B : Type*) [SigmaBooleanAlgebra B] :
    BooleanAlgebra.IsSigmaComplete B := by
  rw [BooleanAlgebra.isSigmaComplete_iff_forall_seq]
  exact fun f ↦ ⟨SigmaBooleanAlgebra.csup f,
    by rintro _ ⟨n, rfl⟩; exact SigmaBooleanAlgebra.le_csup f n,
    fun u hu ↦ SigmaBooleanAlgebra.csup_le fun n ↦ hu (Set.mem_range_self n)⟩

/-- Every clopen-generated Baire-measurable set is Borel measurable. -/
theorem baireMeasurableSpace_le_borel (X : Type*) [TopologicalSpace X] :
    Order.PriestleySikorski.baireMeasurableSpace X ≤ borel X := by
  rw [Order.PriestleySikorski.baireMeasurableSpace_def]
  exact MeasurableSpace.generateFrom_le fun _ hU ↦
    MeasurableSpace.measurableSet_generateFrom hU.isOpen

/-- Every bundled Baire set `S : Order.PriestleySikorski.BaireSet X` is Borel measurable. -/
theorem baireSet_measurableSet_borel {X : Type*} [TopologicalSpace X]
    (S : Order.PriestleySikorski.BaireSet X) : @MeasurableSet X (borel X) (S : Set X) :=
  baireMeasurableSpace_le_borel X (S : Set X) (Order.PriestleySikorski.baireSet_measurableSet S)

/-- **Loomis–Sikorski isomorphism (Baire/Borel modulo meagre)** for any $\sigma$-Boolean algebra
`B`. -/
@[nolint defsWithUnderscore]
noncomputable def loomisSikorski_sigmaBoolean_borelModMeager_iso (B : Type u)
    [SigmaBooleanAlgebra B] :
    SigmaBooleanEquiv B
      (Order.PriestleySikorski.meagerBaireIdeal (StoneSpectrum B)).toIdeal.BooleanQuotient :=
  Order.PriestleySikorski.loomisSikorskiEquiv B

/-- Explicit evaluation of `loomisSikorski_sigmaBoolean_borelModMeager_iso B` at `b : B`. -/
@[simp] theorem loomisSikorski_sigmaBoolean_borelModMeager_iso_apply (B : Type u)
    [SigmaBooleanAlgebra B] (b : B) :
    loomisSikorski_sigmaBoolean_borelModMeager_iso B b =
      (Order.PriestleySikorski.meagerBaireIdeal (StoneSpectrum B)).toIdeal.mkBooleanQuotient
        (Order.PriestleySikorski.baireSetOfClopen (StoneSpectrum.basicClopen b)) := by
  exact Order.PriestleySikorski.loomisSikorskiEquiv_apply B b

/-- Existential Loomis–Sikorski quotient representation via Borel-measurable Baire sets modulo
meagre sets. -/
theorem loomisSikorski_sigmaBoolean_exists_baire_borel_quotient (B : Type u)
    [SigmaBooleanAlgebra B] :
    ∃ (X : Type u) (_ : TopologicalSpace X)
      (I : SigmaIdeal (Order.PriestleySikorski.BaireSet X)),
      (∀ S : Order.PriestleySikorski.BaireSet X, @MeasurableSet X (borel X) (S : Set X)) ∧
      (∀ S : Order.PriestleySikorski.BaireSet X, S ∈ I ↔ IsMeagre (S : Set X)) ∧
      Nonempty (SigmaBooleanEquiv B I.toIdeal.BooleanQuotient) :=
  ⟨StoneSpectrum B, inferInstance, Order.PriestleySikorski.meagerBaireIdeal (StoneSpectrum B),
    fun S ↦ baireSet_measurableSet_borel S,
      fun _ ↦ Order.PriestleySikorski.mem_meagerBaireIdeal_iff,
    ⟨loomisSikorski_sigmaBoolean_borelModMeager_iso B⟩⟩

end SigmaBridgeAndBaire

section ExtremallyDisconnectedAndBorel

/-- The Stone spectrum of a complete Boolean algebra is extremally disconnected: the closure of
every open subset is open. -/
theorem stoneSpectrum_extremallyDisconnected (B : Type*) [CompleteBooleanAlgebra B] :
    ∀ U : Set (StoneSpectrum B), IsOpen U → IsOpen (closure U) := by
  intro U hU
  let a : B := ⨆ b : {b : B // StoneSpectrum.basicSet b ⊆ U}, b.1
  have hcl : closure U = StoneSpectrum.basicSet a := by
    apply Subset.antisymm
    · refine closure_minimal (fun x hxU ↦ ?_) (StoneSpectrum.isClosed_basicSet a)
      obtain ⟨_, ⟨b, rfl⟩, hxb, hbU⟩ :=
        (StoneSpectrum.isTopologicalBasis_range_basicSet (B := B)).exists_subset_of_mem_open hxU hU
      exact (StoneSpectrum.basicSet_subset_iff.mpr
        (le_iSup (fun y : {b : B // StoneSpectrum.basicSet b ⊆ U} ↦ y.1) ⟨b, hbU⟩)) hxb
    · intro x hxa
      rw [mem_closure_iff]
      intro W hW hxW
      obtain ⟨_, ⟨c, rfl⟩, hxc, hcW⟩ :=
        (StoneSpectrum.isTopologicalBasis_range_basicSet (B := B)).exists_subset_of_mem_open hxW hW
      by_contra hne
      have ha_le : a ≤ cᶜ := iSup_le fun ⟨b, hbU⟩ ↦ by
        have hbc_empty : StoneSpectrum.basicSet (b ⊓ c) = ∅ := by
          rw [StoneSpectrum.basicSet_inf]
          ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          exact fun hyb hyc ↦ hne ⟨y, hcW hyc, hbU hyb⟩
        have hbc_bot : b ⊓ c = ⊥ :=
          StoneSpectrum.basicSet_injective (hbc_empty.trans StoneSpectrum.basicSet_bot.symm)
        exact (disjoint_iff_inf_le.mpr hbc_bot.le).le_compl_right
      have hxc' : x ∈ StoneSpectrum.basicSet cᶜ :=
        (StoneSpectrum.basicSet_subset_iff.mpr ha_le) hxa
      rw [StoneSpectrum.basicSet_compl] at hxc'
      exact hxc' hxc
  rw [hcl]; exact StoneSpectrum.isOpen_basicSet a

/-- Bundled Borel-measurable subsets of a topological space $X$ (elements of `borel X`). -/
structure BorelSet (X : Type*) [TopologicalSpace X] where
  /-- Underlying subset of $X$. -/
  carrier : Set X
  /-- Proof of Borel measurability in `borel X`. -/
  measurable' : @MeasurableSet X (borel X) carrier

section BorelSetInstances
variable {X : Type*} [TopologicalSpace X]

/-- `SetLike` instance for `BorelSet X`. -/
instance instSetLikeBorelSet : SetLike (BorelSet X) X where
  coe s := s.carrier; coe_injective s t h := by cases s; cases t; congr

/-- Inclusion partial order on `BorelSet X`. -/
instance instPartialOrderBorelSet : PartialOrder (BorelSet X) :=
  PartialOrder.ofSetLike (BorelSet X)

/-- Extensionality for `BorelSet X`. -/
@[ext] theorem borelSet_ext {s t : BorelSet X} (h : (s : Set X) = t) : s = t :=
  SetLike.coe_injective h

@[simp, norm_cast] theorem borelSet_coe_mk (s : Set X) (hs : @MeasurableSet X (borel X) s) :
    ((⟨s, hs⟩ : BorelSet X) : Set X) = s := rfl

@[simp] theorem borelSet_mem_mk {s : Set X} {hs : @MeasurableSet X (borel X) s} {x : X} :
    x ∈ (⟨s, hs⟩ : BorelSet X) ↔ x ∈ s := Iff.rfl

/-- Every `s : BorelSet X` is Borel measurable. -/
theorem borelSet_measurableSet (s : BorelSet X) : @MeasurableSet X (borel X) (s : Set X) :=
  s.measurable'

/-- Boolean algebra structure on `BorelSet X` given by set-theoretic operations. -/
instance instBooleanAlgebraBorelSet : BooleanAlgebra (BorelSet X) where
  __ := instPartialOrderBorelSet
  bot := ⟨∅, @MeasurableSet.empty X (borel X)⟩; bot_le _ := Set.empty_subset _
  top := ⟨Set.univ, @MeasurableSet.univ X (borel X)⟩; le_top _ := Set.subset_univ _
  sup s t := ⟨(s : Set X) ∪ t, s.measurable'.union t.measurable'⟩
  le_sup_left _ _ := Set.subset_union_left; le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf s t := ⟨(s : Set X) ∩ t, s.measurable'.inter t.measurable'⟩
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf s t u := (Set.union_inter_distrib_left (s : Set X) t u).superset
  compl s := ⟨(s : Set X)ᶜ, s.measurable'.compl⟩
  sdiff s t := ⟨(s : Set X) \ t, s.measurable'.diff t.measurable'⟩
  himp s t := ⟨(t : Set X) ∪ (s : Set X)ᶜ, t.measurable'.union s.measurable'.compl⟩
  sdiff_eq s t := borelSet_ext (Set.sdiff_eq (s := (s : Set X)) (t := (t : Set X)))
  himp_eq _ _ := borelSet_ext rfl
  inf_compl_le_bot s := (Set.inter_compl_self (s : Set X)).subset
  top_le_sup_compl s := (Set.union_compl_self (s : Set X)).symm.subset

/-- Default empty element in `BorelSet X`. -/
instance instInhabitedBorelSet : Inhabited (BorelSet X) := ⟨⊥⟩

/-- `BorelSet X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivialBorelSet [Nonempty X] : Nontrivial (BorelSet X) :=
  ⟨⊥, ⊤, fun h ↦ Set.empty_ne_univ (congrArg SetLike.coe h)⟩

@[simp, norm_cast] theorem borelSet_coe_bot : ((⊥ : BorelSet X) : Set X) = ∅ := rfl

@[simp, norm_cast] theorem borelSet_coe_top : ((⊤ : BorelSet X) : Set X) = Set.univ := rfl

@[simp, norm_cast] theorem borelSet_coe_inf (s t : BorelSet X) :
    ((s ⊓ t : BorelSet X) : Set X) = (s : Set X) ∩ t := rfl

@[simp, norm_cast] theorem borelSet_coe_sup (s t : BorelSet X) :
    ((s ⊔ t : BorelSet X) : Set X) = (s : Set X) ∪ t := rfl

@[simp, norm_cast] theorem borelSet_coe_compl (s : BorelSet X) :
    ((sᶜ : BorelSet X) : Set X) = (s : Set X)ᶜ := rfl

@[simp, norm_cast] theorem borelSet_coe_sdiff (s t : BorelSet X) :
    ((s \ t : BorelSet X) : Set X) = (s : Set X) \ t := rfl

@[simp, norm_cast] theorem borelSet_coe_symmDiff (s t : BorelSet X) :
    ((symmDiff s t : BorelSet X) : Set X) = symmDiff (s : Set X) (t : Set X) := rfl

/-- $\sigma$-Boolean algebra structure on `BorelSet X` with countable unions as `csup`. -/
instance instSigmaBooleanAlgebraBorelSet : SigmaBooleanAlgebra (BorelSet X) where
  csup s := ⟨⋃ n : ℕ, (s n : Set X),
    @MeasurableSet.iUnion X ℕ (borel X) _ _ fun n ↦ (s n).measurable'⟩
  le_csup s k := Set.subset_iUnion (fun n ↦ (s n : Set X)) k; csup_le {_ _} h := Set.iUnion_subset h

@[simp, norm_cast] theorem borelSet_coe_csup (s : ℕ → BorelSet X) :
    ((SigmaBooleanAlgebra.csup s : BorelSet X) : Set X) = ⋃ n : ℕ, (s n : Set X) := rfl

@[simp, norm_cast] theorem borelSet_coe_cinf (s : ℕ → BorelSet X) :
    ((SigmaBooleanAlgebra.cinf s : BorelSet X) : Set X) = ⋂ n : ℕ, (s n : Set X) := by
  rw [SigmaBooleanAlgebra.cinf_def, borelSet_coe_compl, borelSet_coe_csup]; ext x; simp

/-- Embed a bundled clopen set into `BorelSet X`. -/
def borelSetOfClopen (U : TopologicalSpace.Clopens X) : BorelSet X :=
  ⟨(U : Set X), MeasurableSpace.measurableSet_generateFrom U.isClopen.isOpen⟩

/-- Definitional unfolding of `borelSetOfClopen`. -/
theorem borelSetOfClopen_def (U : TopologicalSpace.Clopens X) :
    borelSetOfClopen U =
      ⟨(U : Set X), MeasurableSpace.measurableSet_generateFrom U.isClopen.isOpen⟩ := by rfl

@[simp] theorem coe_borelSetOfClopen (U : TopologicalSpace.Clopens X) :
    ((borelSetOfClopen U : BorelSet X) : Set X) = (U : Set X) := by rfl

@[simp] theorem mem_borelSetOfClopen {U : TopologicalSpace.Clopens X} {x : X} :
    x ∈ borelSetOfClopen U ↔ x ∈ U := by rfl

end BorelSetInstances

section MeagerBorelIdeal
variable (X : Type*) [TopologicalSpace X]

/-- The $\sigma$-ideal `meagerBorelIdeal X` of meagre Borel subsets of $X$. -/
def meagerBorelIdeal : SigmaIdeal (BorelSet X) where
  carrier := {S : BorelSet X | IsMeagre (S : Set X)}
  lower' {_ _} hST hT := hT.mono hST
  nonempty' := ⟨⊥,
    by change IsMeagre ((⊥ : BorelSet X) : Set X); rw [borelSet_coe_bot]; exact IsMeagre.empty⟩
  directed' S hS T hT := ⟨S ⊔ T, by
    change IsMeagre ((S ⊔ T : BorelSet X) : Set X); rw [borelSet_coe_sup]; exact hS.union hT,
    le_sup_left, le_sup_right⟩
  csup_mem' s hs := by
    change IsMeagre ((SigmaBooleanAlgebra.csup s : BorelSet X) : Set X)
    rw [borelSet_coe_csup]; exact isMeagre_iUnion hs

section
variable {X}
/-- Membership in `meagerBorelIdeal X` is equivalent to meagreness of the underlying set. -/
@[simp] theorem mem_meagerBorelIdeal_iff {S : BorelSet X} :
    S ∈ meagerBorelIdeal X ↔ IsMeagre (S : Set X) := by rfl
end

end MeagerBorelIdeal

private lemma isNowhereDense_closure_diff_of_isOpen {X : Type*} [TopologicalSpace X]
    {W : Set X} (hW : IsOpen W) : IsNowhereDense (closure W \ W) := by
  rw [IsNowhereDense, (isClosed_closure.sdiff hW).closure_eq, Set.eq_empty_iff_forall_notMem]
  intro x hx
  rcases (mem_closure_iff.mp (interior_subset hx).1) _ isOpen_interior hx with ⟨y, hy_int, hyW⟩
  exact (interior_subset hy_int).2 hyW

private lemma isMeagre_symmDiff_csup_clopens_borel {B : Type*} [SigmaBooleanAlgebra B]
    {s : ℕ → Set (StoneSpectrum B)} {U : ℕ → TopologicalSpace.Clopens (StoneSpectrum B)}
    (hsU : ∀ n : ℕ, IsMeagre (symmDiff (s n) (U n : Set (StoneSpectrum B)))) :
    IsMeagre (symmDiff (⋃ n : ℕ, s n)
      ((SigmaBooleanAlgebra.csup U : TopologicalSpace.Clopens (StoneSpectrum B))
        : Set (StoneSpectrum B))) := by
  rw [TopologicalSpace.Clopens.coe_csup]
  let W : Set (StoneSpectrum B) := ⋃ n : ℕ, (U n : Set (StoneSpectrum B))
  have h1 : IsMeagre (symmDiff (⋃ n : ℕ, s n) W) :=
    (isMeagre_iUnion hsU).mono Set.iUnion_symmDiff_iUnion_subset
  have h2 : IsMeagre (symmDiff W (closure W)) :=
    (isNowhereDense_closure_diff_of_isOpen (isOpen_iUnion fun n ↦ (U n).isOpen)).isMeagre.mono
      fun _ hx ↦ hx.elim (fun h ↦ False.elim (h.2 (subset_closure h.1))) id
  exact (h1.union h2).mono (symmDiff_triangle _ W _)

private lemma clopen_eq_of_symmDiff_isMeagre_borel {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {U V : TopologicalSpace.Clopens X} (h : IsMeagre (symmDiff (U : Set X) (V : Set X))) : U =
      V := by
  have hopen : IsOpen (symmDiff (U : Set X) (V : Set X)) :=
    (U.isClopen.isOpen.sdiff V.isClopen.isClosed).union
      (V.isClopen.isOpen.sdiff U.isClopen.isClosed)
  have hemp : symmDiff (U : Set X) (V : Set X) = ∅ := by
    by_contra hne; exact not_isMeagre_of_isOpen hopen (Set.nonempty_iff_ne_empty.mpr hne) h
  exact TopologicalSpace.Clopens.ext (symmDiff_eq_bot.mp hemp)

private lemma symmDiff_union_sub {α : Type*} (s t u v : Set α) :
    symmDiff (s ∪ t) (u ∪ v) ⊆ symmDiff s u ∪ symmDiff t v := by
  intro x; simp only [Set.mem_symmDiff, mem_union]; tauto

private lemma symmDiff_inter_sub {α : Type*} (s t u v : Set α) :
    symmDiff (s ∩ t) (u ∩ v) ⊆ symmDiff s u ∪ symmDiff t v := by
  intro x; simp only [Set.mem_symmDiff, mem_inter_iff, mem_union]; tauto

/-- On `StoneSpectrum B` for complete `B`, every Borel set differs from a unique clopen set by a
meagre symmetric difference. -/
theorem existsUnique_clopen_symmDiff_isMeagre_borel {B : Type*} [CompleteBooleanAlgebra B]
    (S : BorelSet (StoneSpectrum B)) :
    ∃! U : TopologicalSpace.Clopens (StoneSpectrum B),
      IsMeagre (symmDiff (S : Set (StoneSpectrum B)) (U : Set (StoneSpectrum B))) := by
  have hBaire : BaireSpace (StoneSpectrum B) := Order.PriestleySikorski.stoneSpectrum_baireSpace B
  let m : MeasurableSpace (StoneSpectrum B) := borel (StoneSpectrum B)
  have hBorelSpace : @BorelSpace (StoneSpectrum B) _ m := ⟨rfl⟩
  have hbm : BaireMeasurableSet (S : Set (StoneSpectrum B)) :=
    @MeasurableSet.baireMeasurableSet (StoneSpectrum B) _ (S : Set (StoneSpectrum B)) m
      hBorelSpace S.measurable'
  obtain ⟨R, hSR, _⟩ := hbm.existsUnique_regularOpen_residualEq
  have hclOpen : IsOpen (closure (R : Set (StoneSpectrum B))) :=
    stoneSpectrum_extremallyDisconnected B (R : Set (StoneSpectrum B)) R.isOpen
  have hReqCl : (R : Set (StoneSpectrum B)) = closure (R : Set (StoneSpectrum B)) :=
    R.interior_closure_coe.symm.trans hclOpen.interior_eq
  let U : TopologicalSpace.Clopens (StoneSpectrum B) :=
    ⟨(R : Set (StoneSpectrum B)), ⟨hReqCl ▸ isClosed_closure, R.isOpen⟩⟩
  have hSU : IsMeagre (symmDiff (S : Set (StoneSpectrum B)) (U : Set (StoneSpectrum B))) := by
    have hEq := Filter.eventuallyEqSet_iff.mp hSR
    have hcompl : (symmDiff (S : Set (StoneSpectrum B)) (U : Set (StoneSpectrum B)))ᶜ =
        {x | x ∈ (S : Set (StoneSpectrum B)) ↔ x ∈ (U : Set (StoneSpectrum B))} := by
      ext x; simp [iff_iff_implies_and_implies]
    change (symmDiff (S : Set (StoneSpectrum B))
      (U : Set (StoneSpectrum B)))ᶜ ∈ residual (StoneSpectrum B)
    rw [hcompl]; exact hEq
  refine ⟨U, hSU, fun V hV ↦ clopen_eq_of_symmDiff_isMeagre_borel ?_⟩
  refine (hV.union hSU).mono ?_
  rw [symmDiff_comm (S : Set (StoneSpectrum B)) (V : Set (StoneSpectrum B))]
  exact symmDiff_triangle (V : Set (StoneSpectrum B)) (S : Set (StoneSpectrum B))
    (U : Set (StoneSpectrum B))

section BorelToClopensHom
variable (B : Type*) [CompleteBooleanAlgebra B]

/-- Canonical $\sigma$-Boolean homomorphism sending each Borel subset of `StoneSpectrum B` to its
unique clopen representative modulo meagre sets. -/
noncomputable def borelToClopensHom :
    SigmaBooleanHom (BorelSet (StoneSpectrum B)) (TopologicalSpace.Clopens (StoneSpectrum B)) where
  toFun S := (existsUnique_clopen_symmDiff_isMeagre_borel S).choose
  map_sup' S T := ((existsUnique_clopen_symmDiff_isMeagre_borel (S ⊔ T)).choose_spec.2 _ <| by
    dsimp only; rw [TopologicalSpace.Clopens.coe_sup]
    exact ((existsUnique_clopen_symmDiff_isMeagre_borel S).choose_spec.1.union
      (existsUnique_clopen_symmDiff_isMeagre_borel T).choose_spec.1).mono
      (symmDiff_union_sub _ _ _ _)).symm
  map_inf' S T := ((existsUnique_clopen_symmDiff_isMeagre_borel (S ⊓ T)).choose_spec.2 _ <| by
    dsimp only; rw [TopologicalSpace.Clopens.coe_inf]
    exact ((existsUnique_clopen_symmDiff_isMeagre_borel S).choose_spec.1.union
      (existsUnique_clopen_symmDiff_isMeagre_borel T).choose_spec.1).mono
      (symmDiff_inter_sub _ _ _ _)).symm
  map_top' := ((existsUnique_clopen_symmDiff_isMeagre_borel ⊤).choose_spec.2 ⊤ <| by
    change IsMeagre (symmDiff Set.univ (Set.univ : Set (StoneSpectrum B)))
    rw [symmDiff_self]; exact IsMeagre.empty).symm
  map_bot' := ((existsUnique_clopen_symmDiff_isMeagre_borel ⊥).choose_spec.2 ⊥ <| by
    change IsMeagre (symmDiff ∅ (∅ : Set (StoneSpectrum B)))
    rw [symmDiff_self]; exact IsMeagre.empty).symm
  map_csup' s := ((existsUnique_clopen_symmDiff_isMeagre_borel
      (SigmaBooleanAlgebra.csup s)).choose_spec.2 _ <| by
    dsimp only; exact isMeagre_symmDiff_csup_clopens_borel fun n ↦
      (existsUnique_clopen_symmDiff_isMeagre_borel (s n)).choose_spec.1).symm

variable {B}

/-- The symmetric difference of `S` and `borelToClopensHom B S` is meagre. -/
theorem symmDiff_borelToClopensHom_isMeagre (S : BorelSet (StoneSpectrum B)) :
    IsMeagre (symmDiff (S : Set (StoneSpectrum B))
      ((borelToClopensHom B S : TopologicalSpace.Clopens (StoneSpectrum B))
        : Set (StoneSpectrum B))) :=
  (existsUnique_clopen_symmDiff_isMeagre_borel S).choose_spec.1

/-- `borelToClopensHom B S = U` iff the symmetric difference of `S` and `U` is meagre. -/
theorem borelToClopensHom_eq_iff (S : BorelSet (StoneSpectrum B))
    (U : TopologicalSpace.Clopens (StoneSpectrum B)) :
    borelToClopensHom B S = U ↔
      IsMeagre (symmDiff (S : Set (StoneSpectrum B)) (U : Set (StoneSpectrum B))) :=
  ⟨fun h ↦ h ▸ symmDiff_borelToClopensHom_isMeagre S,
    fun h ↦ ((existsUnique_clopen_symmDiff_isMeagre_borel S).choose_spec.2 U h).symm⟩

@[simp] theorem borelToClopensHom_borelSetOfClopen
    (U : TopologicalSpace.Clopens (StoneSpectrum B)) :
    borelToClopensHom B (borelSetOfClopen U) = U :=
  (borelToClopensHom_eq_iff (borelSetOfClopen U) U).mpr <| by
    rw [coe_borelSetOfClopen, symmDiff_self]; exact IsMeagre.empty

@[simp] theorem borelToClopensHom_eq_bot_iff (S : BorelSet (StoneSpectrum B)) :
    borelToClopensHom B S = ⊥ ↔ S ∈ meagerBorelIdeal (StoneSpectrum B) := by
  rw [borelToClopensHom_eq_iff, TopologicalSpace.Clopens.coe_bot,
    show symmDiff (S : Set (StoneSpectrum B)) (∅ : Set (StoneSpectrum B)) = (S : Set _) from
      symmDiff_bot (S : Set (StoneSpectrum B)), mem_meagerBorelIdeal_iff]

end BorelToClopensHom

private noncomputable def borelQuotientLiftHom (B : Type u) [CompleteBooleanAlgebra B] :
    SigmaBooleanHom (meagerBorelIdeal (StoneSpectrum B)).toIdeal.BooleanQuotient
      (TopologicalSpace.Clopens (StoneSpectrum B)) :=
  (meagerBorelIdeal (StoneSpectrum B)).liftSigmaBooleanQuotient (borelToClopensHom B)
    fun S hS ↦ (borelToClopensHom_eq_bot_iff S).mpr hS

private lemma borelQuotientLiftHom_eq_bot_iff (B : Type u) [CompleteBooleanAlgebra B]
    (q : (meagerBorelIdeal (StoneSpectrum B)).toIdeal.BooleanQuotient) :
    borelQuotientLiftHom B q = ⊥ ↔ q = ⊥ := by
  induction q using Order.Ideal.BooleanQuotient.ind with | h S =>
  rw [borelQuotientLiftHom, SigmaIdeal.liftSigmaBooleanQuotient_mk, borelToClopensHom_eq_bot_iff,
    Order.Ideal.mkBooleanQuotient_eq_bot_iff, SigmaIdeal.mem_toIdeal]

private noncomputable def borelQuotientEquivClopens (B : Type u) [CompleteBooleanAlgebra B] :
    SigmaBooleanEquiv (meagerBorelIdeal (StoneSpectrum B)).toIdeal.BooleanQuotient
      (TopologicalSpace.Clopens (StoneSpectrum B)) where
  toFun := borelQuotientLiftHom B
  invFun U := (meagerBorelIdeal (StoneSpectrum B)).toIdeal.mkBooleanQuotient (borelSetOfClopen U)
  left_inv := Order.Ideal.BooleanQuotient.ind fun S ↦ by
    change (meagerBorelIdeal (StoneSpectrum B)).toIdeal.mkBooleanQuotient
        (borelSetOfClopen (borelQuotientLiftHom B
          ((meagerBorelIdeal (StoneSpectrum B)).toIdeal.mkBooleanQuotient S))) =
      (meagerBorelIdeal (StoneSpectrum B)).toIdeal.mkBooleanQuotient S
    rw [borelQuotientLiftHom, SigmaIdeal.liftSigmaBooleanQuotient_mk,
      Order.Ideal.mkBooleanQuotient_eq_iff, SigmaIdeal.mem_toIdeal, mem_meagerBorelIdeal_iff,
      borelSet_coe_symmDiff, coe_borelSetOfClopen, symmDiff_comm]
    exact symmDiff_borelToClopensHom_isMeagre S
  right_inv U := by
    change borelQuotientLiftHom B
      ((meagerBorelIdeal (StoneSpectrum B)).toIdeal.mkBooleanQuotient (borelSetOfClopen U)) = U
    rw [borelQuotientLiftHom, SigmaIdeal.liftSigmaBooleanQuotient_mk,
      borelToClopensHom_borelSetOfClopen]
  map_rel_iff' {q₁ q₂} := by
    change borelQuotientLiftHom B q₁ ≤ borelQuotientLiftHom B q₂ ↔ q₁ ≤ q₂
    rw [← sdiff_eq_bot_iff, ← map_sdiff (borelQuotientLiftHom B) q₁ q₂,
      borelQuotientLiftHom_eq_bot_iff B (q₁ \ q₂), sdiff_eq_bot_iff]

/-- **Full Borel Loomis–Sikorski isomorphism for complete Boolean algebras**: every complete
Boolean algebra `B` is $\sigma$-Boolean isomorphic to `BorelSet (StoneSpectrum B)` modulo
`meagerBorelIdeal (StoneSpectrum B)`. -/
noncomputable def loomisSikorskiCompleteBorelIso (B : Type u)
    [CompleteBooleanAlgebra B] :
    SigmaBooleanEquiv B (meagerBorelIdeal (StoneSpectrum B)).toIdeal.BooleanQuotient :=
  (StoneSpectrum.sigmaBooleanEquivClopens B).trans (borelQuotientEquivClopens B).symm

/-- Explicit evaluation of `loomisSikorskiCompleteBorelIso B` on `b : B`. -/
@[simp] theorem loomisSikorskiCompleteBorelIso_apply (B : Type u)
    [CompleteBooleanAlgebra B] (b : B) :
    loomisSikorskiCompleteBorelIso B b =
      (meagerBorelIdeal (StoneSpectrum B)).toIdeal.mkBooleanQuotient
        (borelSetOfClopen (StoneSpectrum.basicClopen b)) := by rfl

/-- Existential full Borel quotient representation for complete Boolean algebras. -/
theorem loomisSikorski_completeBoolean_exists_borel_quotient (B : Type u)
    [CompleteBooleanAlgebra B] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (I : SigmaIdeal (BorelSet X)),
      (∀ U : Set X, IsOpen U → IsOpen (closure U)) ∧
      (∀ S : BorelSet X, S ∈ I ↔ IsMeagre (S : Set X)) ∧
      Nonempty (SigmaBooleanEquiv B I.toIdeal.BooleanQuotient) :=
  ⟨StoneSpectrum B, inferInstance, meagerBorelIdeal (StoneSpectrum B),
    stoneSpectrum_extremallyDisconnected B, fun _ ↦ mem_meagerBorelIdeal_iff,
    ⟨loomisSikorskiCompleteBorelIso B⟩⟩

end ExtremallyDisconnectedAndBorel

/-! ### 2. Sikorski's Injectivity Theorem and Completeness Converse -/

section SikorskiInjectivity

/-- **Sikorski's injectivity theorem**: every complete Boolean algebra `B` is injective in the
category of Boolean algebras and bounded lattice homomorphisms. -/
theorem sikorskiExtension_completeBoolean_isInjective {A C : Type*} (B : Type*)
    [BooleanAlgebra A] [BooleanAlgebra C] [CompleteBooleanAlgebra B]
    (ι : BoundedLatticeHom A C) (hι : Function.Injective ι) (f : BoundedLatticeHom A B) :
    ∃ g : BoundedLatticeHom C B, g.comp ι = f :=
  Order.PriestleySikorski.sikorski_completeBoolean_injective ι hι f

/-- **Sikorski's subalgebra extension theorem**. -/
theorem sikorskiExtension_subalgebra {A : Type*} (B : Type*)
    [BooleanAlgebra A] [CompleteBooleanAlgebra B]
    (S : BooleanSubalgebra A) (f₀ : BoundedLatticeHom S B) :
    ∃ f : BoundedLatticeHom A B, ∀ s : S, f s.1 = f₀ s :=
  Order.PriestleySikorski.sikorski_subalgebra_extension S f₀

/-- **Sikorski's retract theorem**: every embedding of a complete Boolean algebra `B` into a
Boolean algebra `C` admits a Boolean retraction. -/
theorem sikorskiRetract_of_injective_into_booleanAlgebra {C : Type*} (B : Type*)
    [BooleanAlgebra C] [CompleteBooleanAlgebra B]
    (ι : BoundedLatticeHom B C) (hι : Function.Injective ι) :
    ∃ r : BoundedLatticeHom C B, r.comp ι = BoundedLatticeHom.id B :=
  Order.PriestleySikorski.sikorski_retract_of_injective ι hι

/-- **Completeness of monotone retracts**. -/
theorem completeBoolean_of_monotone_retract {B C : Type*} [BooleanAlgebra B]
    [CompleteBooleanAlgebra C] {ι : B → C} {r : C → B}
    (hι : Monotone ι) (hr : Monotone r) (hri : ∀ b : B, r (ι b) = b) :
    ∀ S : Set B, ∃ u : B, IsLUB S u := fun S ↦
  ⟨r (sSup (ι '' S)),
    fun x hx ↦ by rw [← hri x]; exact hr (le_sSup (Set.mem_image_of_mem ι hx)),
    fun u hu ↦ by rw [← hri u]; refine hr (sSup_le ?_); rintro _ ⟨x, hx, rfl⟩; exact hι (hu hx)⟩

private lemma isGLB_compl_image_of_isLUB {B : Type*} [BooleanAlgebra B] {S : Set B} {u : B}
    (hu : IsLUB (Compl.compl '' S) u) : IsGLB S uᶜ :=
  ⟨fun x hx ↦ compl_le_iff_compl_le.mpr (hu.1 ⟨x, hx, rfl⟩), fun b hb ↦
    le_compl_iff_le_compl.mpr (hu.2 <| by rintro _ ⟨x, hx, rfl⟩; exact compl_le_compl (hb hx))⟩

/-- Construct a `CompleteBooleanAlgebra B` extending `BooleanAlgebra B` definitionally from
existence of all least upper bounds. -/
@[expose, instance_reducible]
noncomputable def completeBooleanAlgebraOfExistsIsLUB {B : Type*} [hB : BooleanAlgebra B]
    (h : ∀ S : Set B, ∃ u : B, IsLUB S u) : CompleteBooleanAlgebra B where
  __ := hB
  sSup S := Classical.choose (h S); isLUB_sSup S := Classical.choose_spec (h S)
  sInf S := (Classical.choose (h (Compl.compl '' S)))ᶜ
  isGLB_sInf S := by exact isGLB_compl_image_of_isLUB (Classical.choose_spec (h (Compl.compl '' S)))

/-- Construct a `CompleteBooleanAlgebra B` from a monotone retraction off a complete Boolean
algebra `C`. -/
@[expose, instance_reducible]
noncomputable def completeBooleanAlgebraOfMonotoneRetract {B C : Type*} [BooleanAlgebra B]
    [CompleteBooleanAlgebra C] {ι : B → C} {r : C → B}
    (hι : Monotone ι) (hr : Monotone r) (hri : ∀ b : B, r (ι b) = b) : CompleteBooleanAlgebra B :=
  completeBooleanAlgebraOfExistsIsLUB (completeBoolean_of_monotone_retract hι hr hri)

/-- `B` is complete iff it is a Boolean retract of its Stone regular-open completion. -/
theorem isComplete_iff_exists_retract_stoneRegularOpen (B : Type*) [BooleanAlgebra B] :
    (∀ S : Set B, ∃ u : B, IsLUB S u) ↔
      ∃ r : BoundedLatticeHom (Order.PriestleySikorski.RegularOpenSet (StoneSpectrum B)) B,
        r.comp (Order.PriestleySikorski.stoneRegularOpenEmbedding B) = BoundedLatticeHom.id B := by
  constructor
  · intro h; let _ : CompleteBooleanAlgebra B := completeBooleanAlgebraOfExistsIsLUB h
    exact sikorskiRetract_of_injective_into_booleanAlgebra B
      (Order.PriestleySikorski.stoneRegularOpenEmbedding B)
      Order.PriestleySikorski.stoneRegularOpenEmbedding_injective
  · rintro ⟨r, hr⟩
    exact completeBoolean_of_monotone_retract
      (OrderHomClass.monotone (Order.PriestleySikorski.stoneRegularOpenEmbedding B))
      (OrderHomClass.monotone r) fun b ↦ congrArg (fun f ↦ f b) hr

/-- `B` is complete iff it is a Boolean retract of its Dedekind–MacNeille normal-ideal
completion `BooleanAlgebra.NormalIdeal B`. -/
theorem isComplete_iff_exists_retract_normalIdeal (B : Type*) [BooleanAlgebra B] :
    (∀ S : Set B, ∃ u : B, IsLUB S u) ↔
      ∃ r : BoundedLatticeHom (BooleanAlgebra.NormalIdeal B) B,
        r.comp (BooleanAlgebra.NormalIdeal.ofElem B) = BoundedLatticeHom.id B := by
  constructor
  · intro h; let _ : CompleteBooleanAlgebra B := completeBooleanAlgebraOfExistsIsLUB h
    exact sikorskiRetract_of_injective_into_booleanAlgebra B
      (BooleanAlgebra.NormalIdeal.ofElem B) BooleanAlgebra.NormalIdeal.ofElem_injective
  · rintro ⟨r, hr⟩
    exact completeBoolean_of_monotone_retract
      (OrderHomClass.monotone (BooleanAlgebra.NormalIdeal.ofElem B))
      (OrderHomClass.monotone r) fun b ↦ congrArg (fun f ↦ f b) hr

/-- **Sikorski's characterization of injective Boolean algebras**: `B : Type u` is complete iff it
is injective in the category of Boolean algebras in universe `u`. -/
theorem isComplete_iff_injective (B : Type u) [BooleanAlgebra B] :
    (∀ S : Set B, ∃ u : B, IsLUB S u) ↔
      ∀ (A C : Type u) [BooleanAlgebra A] [BooleanAlgebra C]
        (ι : BoundedLatticeHom A C), Function.Injective ι →
        ∀ (f : BoundedLatticeHom A B), ∃ g : BoundedLatticeHom C B, g.comp ι = f := by
  constructor
  · intro h A C _ _ ι hι f
    let _ : CompleteBooleanAlgebra B := completeBooleanAlgebraOfExistsIsLUB h
    exact sikorskiExtension_completeBoolean_isInjective B ι hι f
  · intro hinj; rw [isComplete_iff_exists_retract_normalIdeal]
    exact hinj B (BooleanAlgebra.NormalIdeal B) (BooleanAlgebra.NormalIdeal.ofElem B)
      BooleanAlgebra.NormalIdeal.ofElem_injective (BoundedLatticeHom.id B)

end SikorskiInjectivity

/-! ### 3. Uncountable Continuum Bound $|B| \ge 2^{\aleph_0}$ and Infinite Independent Families -/

section ContinuumBoundAndIndep

/-- Every Boolean-independent family `x : ι → B` is injective. -/
theorem isIndepFamily_injective {ι B : Type*} [BooleanAlgebra B] {x : ι → B}
    (hx : BooleanAlgebra.IsIndepFamily x) : Function.Injective x := by
  classical
  intro i j hij; by_contra hne
  let F : Finset ι := {i, j}
  let σ : F → Bool := fun k ↦ if k.1 = i then true else false
  have hbot : (F.attach.inf fun k ↦ BooleanAlgebra.polarize (x k.1) (σ k)) = ⊥ := by
    apply le_bot_iff.mp
    have h1 : (F.attach.inf fun k ↦ BooleanAlgebra.polarize (x k.1) (σ k)) ≤ x i := by
      simpa [σ] using Finset.inf_le (f := fun k : F ↦ BooleanAlgebra.polarize (x k.1) (σ k))
        (Finset.mem_attach F ⟨i, Finset.mem_insert_self i {j}⟩)
    have h2 : (F.attach.inf fun k ↦ BooleanAlgebra.polarize (x k.1) (σ k)) ≤ (x j)ᶜ := by
      have hji : j ≠ i := Ne.symm hne
      simpa [σ, hji] using Finset.inf_le (f := fun k : F ↦ BooleanAlgebra.polarize (x k.1) (σ k))
        (Finset.mem_attach F ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
    rw [hij] at h1; exact (le_inf h1 h2).trans inf_compl_eq_bot.le
  exact (BooleanAlgebra.isIndepFamily_iff.mp hx F σ) hbot

/-- Every infinite $\sigma$-Boolean algebra `B` contains a continuum-sized independent family. -/
theorem sigmaBoolean_infinite_exists_continuum_indepFamily (B : Type u)
    [SigmaBooleanAlgebra B] [Infinite B] :
    ∃ x : ((2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})).ord.ToType →
      B, BooleanAlgebra.IsIndepFamily x :=
  BooleanAlgebra.exists_isIndepFamily_continuum_of_sigma_lub B fun g ↦
    ⟨SigmaBooleanAlgebra.csup g, by rintro _ ⟨n, rfl⟩; exact SigmaBooleanAlgebra.le_csup g n,
      fun u hu ↦ SigmaBooleanAlgebra.csup_le fun n ↦ hu (Set.mem_range_self n)⟩

/-- Every infinite $\sigma$-Boolean algebra `B` has cardinality at least $2^{\aleph_0}$. -/
theorem sigmaBoolean_infinite_card_ge_twoAleph0 (B : Type u) [SigmaBooleanAlgebra B] [Infinite B] :
    (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ #B := by
  obtain ⟨x, hx⟩ := sigmaBoolean_infinite_exists_continuum_indepFamily B
  simpa [Cardinal.mk_toType,
    Cardinal.card_ord] using Cardinal.mk_le_of_injective (isIndepFamily_injective hx)

/-- Every infinite $\sigma$-Boolean algebra `B` is uncountable. -/
theorem sigmaBoolean_infinite_uncountable (B : Type u) [SigmaBooleanAlgebra B] [Infinite B] :
    Uncountable B := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  exact (Cardinal.cantor (ℵ₀ : Cardinal.{u})).trans_le (sigmaBoolean_infinite_card_ge_twoAleph0 B)

/-- Every infinite $\sigma$-complete Boolean algebra `B` satisfies $2^{\aleph_0} \le |B|$. -/
theorem isSigmaComplete_infinite_card_ge_twoAleph0 (B : Type u) [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] [Infinite B] : (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤
      #B := by
  let _ : SigmaBooleanAlgebra B := sigmaBooleanAlgebraOfIsSigmaComplete B
  exact sigmaBoolean_infinite_card_ge_twoAleph0 B

/-- Every infinite $\sigma$-complete Boolean algebra `B` is uncountable. -/
theorem isSigmaComplete_infinite_uncountable (B : Type u) [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] [Infinite B] : Uncountable B := by
  let _ : SigmaBooleanAlgebra B := sigmaBooleanAlgebraOfIsSigmaComplete B
  exact sigmaBoolean_infinite_uncountable B

/-- No countably infinite $\sigma$-Boolean algebra exists. -/
theorem not_exists_countablyInfinite_sigmaBooleanAlgebra :
    ¬ ∃ (B : Type u) (_ : SigmaBooleanAlgebra B), Infinite B ∧ Countable B := by
  rintro ⟨B, _, _, hcnt⟩; exact not_countable_iff.mpr (sigmaBoolean_infinite_uncountable B) hcnt

/-- **Uncountable continuum bound for infinite complete Boolean algebras**. -/
theorem completeBoolean_infinite_uncountableCard_2Aleph0 (B : Type u)
    [CompleteBooleanAlgebra B] [Infinite B] :
    (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ #B ∧ Uncountable B :=
  ⟨sigmaBoolean_infinite_card_ge_twoAleph0 B, sigmaBoolean_infinite_uncountable B⟩

/-- Every infinite pairwise disjoint family of nonzero elements in a complete Boolean algebra `B`
induces a $2^{|\alpha|}$-sized independent family in `B`. -/
theorem completeBoolean_twoPow_indepFamily_of_disjoint {α : Type u} {B : Type v}
    [CompleteBooleanAlgebra B] [Infinite α] {a : α → B}
    (hne : ∀ i, a i ≠ ⊥) (hdisj : Pairwise (Function.onFun Disjoint a)) :
    ∃ x : ((2 : Cardinal.{u}) ^ #α).ord.ToType → B, BooleanAlgebra.IsIndepFamily x :=
  BooleanAlgebra.exists_isIndepFamily_two_pow_of_disjoint hne hdisj

/-- Cardinality lower bound $2^{|\alpha|} \le |B|$ from an infinite pairwise disjoint family. -/
theorem completeBoolean_card_ge_twoPow_of_disjoint {α B : Type u}
    [CompleteBooleanAlgebra B] [Infinite α] {a : α → B}
    (hne : ∀ i, a i ≠ ⊥) (hdisj : Pairwise (Function.onFun Disjoint a)) : (2 : Cardinal.{u}) ^ #α ≤
      #B := by
  obtain ⟨x, hx⟩ := completeBoolean_twoPow_indepFamily_of_disjoint hne hdisj
  simpa [Cardinal.mk_toType,
    Cardinal.card_ord] using Cardinal.mk_le_of_injective (isIndepFamily_injective hx)

/-- Exact cardinality `#BooleanAlgebra.FiniteCofiniteNat = ℵ₀`. -/
theorem card_finiteCofiniteNat : #BooleanAlgebra.FiniteCofiniteNat = ℵ₀ := by
  let e : BooleanAlgebra.FiniteCofiniteNat ≃ BooleanAlgebra.finCofinSubalgebra ℕ :=
    { toFun := fun A ↦ ⟨(A : Set ℕ),
      BooleanAlgebra.mem_finCofinSubalgebra_iff.mpr A.finite_or_compl_finite⟩
      invFun := fun A ↦ BooleanAlgebra.FiniteCofiniteNat.mk (A : Set ℕ)
        (BooleanAlgebra.mem_finCofinSubalgebra_iff.mp A.2)
      left_inv := fun _ ↦ BooleanAlgebra.FiniteCofiniteNat.ext fun _ ↦ Iff.rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact (Cardinal.mk_congr e).trans
    ((BooleanAlgebra.card_finCofinSubalgebra ℕ).trans Cardinal.mk_nat)

/-- `BooleanAlgebra.FiniteCofiniteNat` is countable. -/
theorem countable_finiteCofiniteNat : Countable BooleanAlgebra.FiniteCofiniteNat := by
  rw [← Cardinal.mk_le_aleph0_iff, card_finiteCofiniteNat]

/-- **Sharpness witness**: `BooleanAlgebra.FiniteCofiniteNat` is countably infinite and therefore
fails to be $\sigma$-complete. -/
theorem finiteCofiniteNat_countablyInfinite_and_not_isSigmaComplete :
    #BooleanAlgebra.FiniteCofiniteNat = ℵ₀ ∧ Countable BooleanAlgebra.FiniteCofiniteNat ∧
    Infinite BooleanAlgebra.FiniteCofiniteNat ∧
    ¬ BooleanAlgebra.IsSigmaComplete BooleanAlgebra.FiniteCofiniteNat := by
  refine ⟨card_finiteCofiniteNat, countable_finiteCofiniteNat, inferInstance, fun _ ↦ ?_⟩
  exact not_countable_iff.mpr (isSigmaComplete_infinite_uncountable
    BooleanAlgebra.FiniteCofiniteNat) countable_finiteCofiniteNat

end ContinuumBoundAndIndep

/-! ### 4. Weak $(\omega, \omega)$-Distributivity of Measure Algebras and Separation Witnesses -/

section WeakDistributivity

/-- $(\omega, \omega)$-distributivity of a complete Boolean algebra `B`. -/
def IsOmegaDistributive (B : Type*) [CompleteBooleanAlgebra B] : Prop :=
  ∀ a : ℕ → ℕ → B, (⨅ n : ℕ, ⨆ m : ℕ, a n m) = ⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)

/-- Definitional unfolding of `IsOmegaDistributive`. -/
theorem isOmegaDistributive_def (B : Type*) [CompleteBooleanAlgebra B] :
    IsOmegaDistributive B =
      (∀ a : ℕ → ℕ → B, (⨅ n : ℕ, ⨆ m : ℕ, a n m) = ⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)) := by rfl

@[simp, grind =] theorem isOmegaDistributive_iff {B : Type*} [CompleteBooleanAlgebra B] :
    IsOmegaDistributive B ↔
      ∀ a : ℕ → ℕ → B, (⨅ n : ℕ, ⨆ m : ℕ, a n m) = ⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n) := by rfl

private lemma iSup_iInf_le_iInf_iSup {B : Type*} [CompleteBooleanAlgebra B] (a : ℕ → ℕ → B) :
    (⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)) ≤ ⨅ n : ℕ, ⨆ m : ℕ, a n m :=
  iSup_le fun f ↦ le_iInf fun n ↦ (iInf_le (fun k ↦ a k (f k)) n).trans (le_iSup (a n) (f n))

private lemma iSup_iInf_biSup_le_iInf_iSup {B : Type*} [CompleteBooleanAlgebra B] (a : ℕ → ℕ → B) :
    (⨆ f : ℕ → ℕ, ⨅ n : ℕ, ⨆ k ≤ f n, a n k) ≤ ⨅ n : ℕ, ⨆ m : ℕ, a n m :=
  iSup_le fun f ↦ le_iInf fun n ↦
    (iInf_le (fun j ↦ ⨆ k ≤ f j, a j k) n).trans (iSup₂_le fun k _ ↦ le_iSup (a n) k)

/-- Equality characterization of `Order.GanterMeasureArguesian.IsWeaklyOmegaDistributive`. -/
theorem isWeaklyOmegaDistributive_iff_eq {B : Type*} [CompleteBooleanAlgebra B] :
    Order.GanterMeasureArguesian.IsWeaklyOmegaDistributive B ↔
      ∀ a : ℕ → ℕ → B, (⨅ n : ℕ, ⨆ m : ℕ, a n m) = ⨆ f : ℕ → ℕ, ⨅ n : ℕ, ⨆ k ≤ f n, a n k :=
  ⟨fun h a ↦ le_antisymm (h a) (iSup_iInf_biSup_le_iInf_iSup a), fun h a ↦ (h a).le⟩

/-- Every $(\omega, \omega)$-distributive complete Boolean algebra is weakly
$(\omega, \omega)$-distributive. -/
theorem isWeaklyOmegaDistributive_of_isOmegaDistributive {B : Type*} [CompleteBooleanAlgebra B]
    (h : IsOmegaDistributive B) : Order.GanterMeasureArguesian.IsWeaklyOmegaDistributive B :=
  fun a ↦ (h a).le.trans (iSup_mono fun f ↦ iInf_mono fun n ↦
    le_iSup₂ (f := fun k (_ : k ≤ f n) ↦ a n k) (f n) le_rfl)

/-- Every complete atomic Boolean algebra is $(\omega, \omega)$-distributive. -/
theorem isOmegaDistributive_of_completeAtomicBooleanAlgebra (B : Type*)
    [CompleteAtomicBooleanAlgebra B] : IsOmegaDistributive B := fun _ ↦ iInf_iSup_eq

/-- Positive witness: the power set `Set α` is $(\omega, \omega)$-distributive for any type `α`. -/
theorem isOmegaDistributive_set (α : Type*) : IsOmegaDistributive (Set α) :=
  isOmegaDistributive_of_completeAtomicBooleanAlgebra (Set α)

/-- Positive witness: the two-element Boolean algebra `Bool` is $(\omega, \omega)$-distributive. -/
theorem isOmegaDistributive_bool : IsOmegaDistributive Bool :=
  isOmegaDistributive_of_completeAtomicBooleanAlgebra Bool

/-- Monotone-row characterization of weak $(\omega, \omega)$-distributivity. -/
theorem isWeaklyOmegaDistributive_iff_monotone {B : Type*} [CompleteBooleanAlgebra B] :
    Order.GanterMeasureArguesian.IsWeaklyOmegaDistributive B ↔
      ∀ a : ℕ → ℕ → B, (∀ n, Monotone (a n)) →
        (⨅ n : ℕ, ⨆ m : ℕ, a n m) = ⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n) := by
  rw [isWeaklyOmegaDistributive_iff_eq]; constructor
  · intro h a hmono
    have hrow : ∀ (f : ℕ → ℕ) (n : ℕ), (⨆ k ≤ f n, a n k) = a n (f n) := fun f n ↦
      le_antisymm (iSup₂_le fun k hk ↦ hmono n hk) (le_iSup₂ (f :=
        fun k (_ : k ≤ f n) ↦ a n k) (f n) le_rfl)
    simpa only [hrow] using h a
  · intro h a
    let b : ℕ → ℕ → B := fun n m ↦ ⨆ k ≤ m, a n k
    have hb_mono : ∀ n, Monotone (b n) := fun n _ _ hm ↦
      iSup₂_le fun k hk ↦ le_iSup₂ (f := fun j (_ : j ≤ _) ↦ a n j) k (hk.trans hm)
    have hb_sup : ∀ n, (⨆ m : ℕ, b n m) = ⨆ m : ℕ, a n m := fun n ↦
      le_antisymm (iSup_le fun _ ↦ iSup₂_le fun k _ ↦ le_iSup (a n) k)
        (iSup_le fun m ↦ (le_iSup₂ (f :=
          fun k (_ : k ≤ m) ↦ a n k) m le_rfl).trans (le_iSup (b n) m))
    simpa only [hb_sup] using h b hb_mono

/-- Bundled measurable subsets of a measurable space `(X, Σ)`. -/
structure MeasurableSubalgebra (X : Type*) [MeasurableSpace X] where
  /-- Underlying subset of `X`. -/
  carrier : Set X
  /-- Proof of measurability. -/
  measurable' : MeasurableSet carrier

section MeasurableSubalgebraInstances
variable {X : Type*} [MeasurableSpace X]

/-- `SetLike` instance for `MeasurableSubalgebra X`. -/
instance instSetLikeMeasurableSubalgebra : SetLike (MeasurableSubalgebra X) X where
  coe s := s.carrier; coe_injective s t h := by cases s; cases t; congr

/-- Inclusion partial order on `MeasurableSubalgebra X`. -/
instance instPartialOrderMeasurableSubalgebra : PartialOrder (MeasurableSubalgebra X) :=
  PartialOrder.ofSetLike (MeasurableSubalgebra X)

/-- Extensionality for `MeasurableSubalgebra X`. -/
@[ext] theorem measurableSubalgebra_ext {s t : MeasurableSubalgebra X} (h : (s : Set X) = t) :
    s = t := SetLike.coe_injective h

/-- Boolean algebra structure on `MeasurableSubalgebra X` via set-theoretic operations. -/
instance instBooleanAlgebraMeasurableSubalgebra : BooleanAlgebra (MeasurableSubalgebra X) where
  __ := instPartialOrderMeasurableSubalgebra
  bot := ⟨∅, MeasurableSet.empty⟩; bot_le _ := Set.empty_subset _
  top := ⟨Set.univ, MeasurableSet.univ⟩; le_top _ := Set.subset_univ _
  sup s t := ⟨(s : Set X) ∪ t, s.measurable'.union t.measurable'⟩
  le_sup_left _ _ := Set.subset_union_left; le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf s t := ⟨(s : Set X) ∩ t, s.measurable'.inter t.measurable'⟩
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf s t u := (Set.union_inter_distrib_left (s : Set X) t u).superset
  compl s := ⟨(s : Set X)ᶜ, s.measurable'.compl⟩
  sdiff s t := ⟨(s : Set X) \ t, s.measurable'.diff t.measurable'⟩
  himp s t := ⟨(t : Set X) ∪ (s : Set X)ᶜ, t.measurable'.union s.measurable'.compl⟩
  sdiff_eq s t := measurableSubalgebra_ext (Set.sdiff_eq (s := (s : Set X)) (t := (t : Set X)))
  himp_eq _ _ := measurableSubalgebra_ext rfl
  inf_compl_le_bot s := (Set.inter_compl_self (s : Set X)).subset
  top_le_sup_compl s := (Set.union_compl_self (s : Set X)).symm.subset

/-- Default empty element in `MeasurableSubalgebra X`. -/
instance instInhabitedMeasurableSubalgebra : Inhabited (MeasurableSubalgebra X) := ⟨⊥⟩

/-- $\sigma$-Boolean algebra structure on `MeasurableSubalgebra X` via countable unions. -/
instance instSigmaBooleanAlgebraMeasurableSubalgebra :
    SigmaBooleanAlgebra (MeasurableSubalgebra X) where
  csup s := ⟨⋃ n : ℕ, (s n : Set X), MeasurableSet.iUnion fun n ↦ (s n).measurable'⟩
  le_csup s k := Set.subset_iUnion (fun n ↦ (s n : Set X)) k; csup_le {_ _} h := Set.iUnion_subset h

@[simp, norm_cast] theorem measurableSubalgebra_coe_bot :
    ((⊥ : MeasurableSubalgebra X) : Set X) = ∅ := rfl

@[simp, norm_cast] theorem measurableSubalgebra_coe_top :
    ((⊤ : MeasurableSubalgebra X) : Set X) = Set.univ := rfl

@[simp, norm_cast] theorem measurableSubalgebra_coe_sup (s t : MeasurableSubalgebra X) :
    ((s ⊔ t : MeasurableSubalgebra X) : Set X) = (s : Set X) ∪ t := rfl

@[simp, norm_cast] theorem measurableSubalgebra_coe_inf (s t : MeasurableSubalgebra X) :
    ((s ⊓ t : MeasurableSubalgebra X) : Set X) = (s : Set X) ∩ t := rfl

@[simp, norm_cast] theorem measurableSubalgebra_coe_compl (s : MeasurableSubalgebra X) :
    ((sᶜ : MeasurableSubalgebra X) : Set X) = (s : Set X)ᶜ := rfl

@[simp, norm_cast] theorem measurableSubalgebra_coe_sdiff (s t : MeasurableSubalgebra X) :
    ((s \ t : MeasurableSubalgebra X) : Set X) = (s : Set X) \ t := rfl

@[simp, norm_cast] theorem measurableSubalgebra_coe_csup (s : ℕ → MeasurableSubalgebra X) :
    ((SigmaBooleanAlgebra.csup s : MeasurableSubalgebra X) : Set X) = ⋃ n : ℕ, (s n : Set X) := rfl

end MeasurableSubalgebraInstances

/-- The $\sigma$-ideal of $\mu$-null measurable subsets of `X`. -/
def measureNullIdeal {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    SigmaIdeal (MeasurableSubalgebra X) where
  carrier := {A : MeasurableSubalgebra X | μ (A : Set X) = 0}
  lower' {_ _} hAB hB := measure_mono_null hAB hB
  nonempty' := ⟨⊥, by change μ ((⊥ : MeasurableSubalgebra X) : Set X) = 0; simp⟩
  directed' A hA B hB := ⟨A ⊔ B, by
    change μ ((A ⊔ B : MeasurableSubalgebra X) : Set X) = 0
    rw [measurableSubalgebra_coe_sup]; exact measure_union_null hA hB, le_sup_left, le_sup_right⟩
  csup_mem' s hs := by
    change μ ((SigmaBooleanAlgebra.csup s : MeasurableSubalgebra X) : Set X) = 0
    rw [measurableSubalgebra_coe_csup]; exact measure_iUnion_null hs

@[simp] theorem mem_measureNullIdeal_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : MeasurableSubalgebra X} : A ∈ measureNullIdeal μ ↔ μ (A : Set X) = 0 := by rfl

/-- Canonical measure-null quotient algebra of `(X, Σ, μ)`. -/
abbrev MeasureNullQuotient {X : Type*} [MeasurableSpace X] (μ : Measure X) : Type _ :=
  (measureNullIdeal μ).toIdeal.BooleanQuotient

/-- Quotient class of a measurable set `A` in `MeasureNullQuotient μ`. -/
def measureNullQuotientMk {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : Set X) (hA : MeasurableSet A) : MeasureNullQuotient μ :=
  (measureNullIdeal μ).toIdeal.mkBooleanQuotient ⟨A, hA⟩

/-- Definitional unfolding of `measureNullQuotientMk`. -/
theorem measureNullQuotientMk_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : Set X) (hA : MeasurableSet A) :
    measureNullQuotientMk μ A hA = (measureNullIdeal μ).toIdeal.mkBooleanQuotient ⟨A, hA⟩ := by rfl

/-- Induced measure valuation on `MeasureNullQuotient μ`. -/
def measureNullQuotientMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    MeasureNullQuotient μ → ℝ≥0∞ :=
  Quotient.lift (fun A : MeasurableSubalgebra X ↦ μ (A : Set X)) fun A B hAB ↦
    measure_congr (measure_symmDiff_eq_zero_iff.mp (show μ (symmDiff (A : Set X) (B : Set X)) = 0
      from hAB))

@[simp] theorem measureNullQuotientMeasure_mk {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : Set X) (hA : MeasurableSet A) :
    measureNullQuotientMeasure μ (measureNullQuotientMk μ A hA) = μ A := by rfl

@[simp] theorem measureNullQuotientMeasure_bot {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    measureNullQuotientMeasure μ (⊥ : MeasureNullQuotient μ) = 0 := by exact measure_empty

@[simp] theorem measureNullQuotientMeasure_top {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    measureNullQuotientMeasure μ (⊤ : MeasureNullQuotient μ) = μ Set.univ := by rfl

/-- An element of `MeasureNullQuotient μ` has measure zero iff it equals `⊥`. -/
theorem measureNullQuotientMeasure_eq_zero_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : MeasureNullQuotient μ} : measureNullQuotientMeasure μ a = 0 ↔ a = ⊥ := by
  induction a using Order.Ideal.BooleanQuotient.ind with | h A =>
  change μ (A : Set X) = 0 ↔ (measureNullIdeal μ).toIdeal.mkBooleanQuotient A = ⊥
  rw [Order.Ideal.mkBooleanQuotient_eq_bot_iff, SigmaIdeal.mem_toIdeal, mem_measureNullIdeal_iff]

/-- The induced measure valuation on `MeasureNullQuotient μ` is monotone. -/
theorem measureNullQuotientMeasure_mono {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : MeasureNullQuotient μ} (hab : a ≤ b) :
    measureNullQuotientMeasure μ a ≤ measureNullQuotientMeasure μ b := by
  induction a using Order.Ideal.BooleanQuotient.ind with | h A =>
  induction b using Order.Ideal.BooleanQuotient.ind with | h B =>
  rw [Order.Ideal.mkBooleanQuotient_le_iff, SigmaIdeal.mem_toIdeal, mem_measureNullIdeal_iff,
    measurableSubalgebra_coe_sdiff] at hab
  change μ (A : Set X) ≤ μ (B : Set X)
  calc
    μ (A : Set X) ≤ μ ((B : Set X) ∪ ((A : Set X) \ B)) := measure_mono fun x hx ↦
      (em (x ∈ (B : Set X))).elim Or.inl fun hB ↦ Or.inr ⟨hx, hB⟩
    _ ≤ μ (B : Set X) + μ ((A : Set X) \ B) := measure_union_le _ _
    _ = μ (B : Set X) := by rw [hab, add_zero]

private lemma measureNullQuotientMeasure_sup_of_disjoint {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a b : MeasureNullQuotient μ} (hd : Disjoint a b) :
    measureNullQuotientMeasure μ (a ⊔ b) =
      measureNullQuotientMeasure μ a + measureNullQuotientMeasure μ b := by
  induction a using Order.Ideal.BooleanQuotient.ind with | h A =>
  induction b using Order.Ideal.BooleanQuotient.ind with | h B =>
  have hinf : (measureNullIdeal μ).toIdeal.mkBooleanQuotient (A ⊓ B) = ⊥ := by
    rw [InfHomClass.map_inf]; exact hd.eq_bot
  rw [Order.Ideal.mkBooleanQuotient_eq_bot_iff, SigmaIdeal.mem_toIdeal, mem_measureNullIdeal_iff,
    measurableSubalgebra_coe_inf] at hinf
  exact measure_union₀ B.measurable'.nullMeasurableSet hinf

private lemma measureNullQuotientMeasure_csup_le_tsum {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : ℕ → MeasureNullQuotient μ) :
    measureNullQuotientMeasure μ (SigmaBooleanAlgebra.csup f) ≤
      ∑' n : ℕ, measureNullQuotientMeasure μ (f n) := by
  have hrep : ∀ n, ∃ A : MeasurableSubalgebra X,
      (measureNullIdeal μ).toIdeal.mkBooleanQuotient A = f n := fun n ↦
    Order.Ideal.BooleanQuotient.ind (fun A ↦ ⟨A, rfl⟩) (f n)
  choose A hA using hrep
  have hcsup : SigmaBooleanAlgebra.csup f =
      (measureNullIdeal μ).toIdeal.mkBooleanQuotient (SigmaBooleanAlgebra.csup A) := by
    have hmap := SigmaBooleanHomClass.map_csup (B := MeasureNullQuotient μ)
      (measureNullIdeal μ).mkSigmaBooleanQuotient A
    rw [SigmaIdeal.mkSigmaBooleanQuotient_apply] at hmap
    simp_rw [SigmaIdeal.mkSigmaBooleanQuotient_apply, hA] at hmap
    exact hmap.symm
  rw [hcsup]
  change μ (⋃ n : ℕ, (A n : Set X)) ≤ ∑' n : ℕ, measureNullQuotientMeasure μ (f n)
  exact (measure_iUnion_le _).trans (tsum_le_tsum fun n ↦ by rw [← hA n]; exact le_rfl)

/-- Completeness of `MeasureNullQuotient μ` for every finite measure $\mu$. -/
theorem exists_isLUB_measureNullQuotient {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (S : Set (MeasureNullQuotient μ)) :
    ∃ u : MeasureNullQuotient μ, IsLUB S u := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨⊥, isLUB_empty_iff.mpr isBot_bot⟩
  let C : Set (MeasureNullQuotient μ) :=
    {u | ∃ f : ℕ → MeasureNullQuotient μ, (∀ n, f n ∈ S) ∧ u = SigmaBooleanAlgebra.csup f}
  let val : MeasureNullQuotient μ → ℝ := fun u ↦ (measureNullQuotientMeasure μ u).toReal
  have hfin : ∀ u : MeasureNullQuotient μ, measureNullQuotientMeasure μ u ≠ ⊤ := fun u ↦
    ne_top_of_le_ne_top (measure_ne_top μ Set.univ) (measureNullQuotientMeasure_mono le_top)
  have hC_ne : (val '' C).Nonempty :=
    ⟨val s₀, s₀, ⟨fun _ ↦ s₀, fun _ ↦ hs₀, (SigmaBooleanAlgebra.csup_const s₀).symm⟩, rfl⟩
  have hC_bdd : BddAbove (val '' C) := ⟨val ⊤, by
    rintro _ ⟨_, _, rfl⟩
    exact ENNReal.toReal_mono (hfin ⊤) (measureNullQuotientMeasure_mono le_top)⟩
  let M : ℝ := sSup (val '' C)
  have happrox : ∀ k : ℕ, ∃ g : ℕ → MeasureNullQuotient μ,
      (∀ j, g j ∈ S) ∧ M - 1 / ((k : ℝ) + 1) < val (SigmaBooleanAlgebra.csup g) := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨_, ⟨g, hgS, rfl⟩, rfl⟩, hgt⟩ :=
      (lt_csSup_iff hC_bdd hC_ne).mp (show M - 1 / ((k : ℝ) + 1) < M by linarith)
    exact ⟨g, hgS, hgt⟩
  choose g hgS hgt using happrox
  let diag : ℕ → MeasureNullQuotient μ := fun m ↦ g (Nat.unpair m).1 (Nat.unpair m).2
  let uStar : MeasureNullQuotient μ := SigmaBooleanAlgebra.csup diag
  have hgk_le : ∀ k : ℕ, SigmaBooleanAlgebra.csup (g k) ≤ uStar := fun k ↦
    SigmaBooleanAlgebra.csup_le fun j ↦ by
      rw [show g k j = diag (Nat.pair k j) from by simp [diag, Nat.unpair_pair]]
      exact SigmaBooleanAlgebra.le_csup diag (Nat.pair k j)
  have hval_uStar : val uStar = M := by
    apply le_antisymm (le_csSup hC_bdd ⟨uStar, ⟨diag, fun m ↦ hgS _ _, rfl⟩, rfl⟩)
    by_contra hlt; push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have h1 := hgt k
    have h2 : val (SigmaBooleanAlgebra.csup (g k)) ≤ val uStar :=
      ENNReal.toReal_mono (hfin uStar) (measureNullQuotientMeasure_mono (hgk_le k))
    linarith
  refine ⟨uStar, fun x hxS ↦ ?_, fun w hw ↦ SigmaBooleanAlgebra.csup_le fun m ↦ hw (hgS _ _)⟩
  let f' : ℕ → MeasureNullQuotient μ := fun n ↦ if n = 0 then x else diag (n - 1)
  have hsup_eq : uStar ⊔ x = SigmaBooleanAlgebra.csup f' := le_antisymm
    (sup_le (SigmaBooleanAlgebra.csup_le fun m ↦ by
      simpa [f'] using SigmaBooleanAlgebra.le_csup f' (m + 1))
      (by simpa [f'] using SigmaBooleanAlgebra.le_csup f' 0))
    (SigmaBooleanAlgebra.csup_le fun n ↦ by
      cases n with
      | zero => simp [f']
      | succ m => simpa [f'] using (SigmaBooleanAlgebra.le_csup diag m).trans le_sup_left)
  have hmemC : uStar ⊔ x ∈ C := ⟨f', fun n ↦ by
    cases n with
    | zero => simpa [f'] using hxS
    | succ m => simpa [f'] using hgS _ _, hsup_eq⟩
  have hval_le : val (uStar ⊔ x) ≤ val uStar := by
    rw [hval_uStar]; exact le_csSup hC_bdd ⟨uStar ⊔ x, hmemC, rfl⟩
  have hmeas_eq : measureNullQuotientMeasure μ (uStar ⊔ x) =
      measureNullQuotientMeasure μ uStar :=
    le_antisymm ((ENNReal.toReal_le_toReal (hfin _) (hfin _)).mp hval_le)
      (measureNullQuotientMeasure_mono le_sup_left)
  have hadd : measureNullQuotientMeasure μ uStar + measureNullQuotientMeasure μ (x \ uStar) =
      measureNullQuotientMeasure μ uStar + 0 := by
    rw [add_zero, ← measureNullQuotientMeasure_sup_of_disjoint disjoint_sdiff_self_right,
      sup_sdiff_self_right, hmeas_eq]
  exact sdiff_eq_bot_iff.mp
    (measureNullQuotientMeasure_eq_zero_iff.mp ((ENNReal.add_right_inj (hfin uStar)).mp hadd))

/-- Complete Boolean algebra structure on `MeasureNullQuotient μ` for every finite measure $\mu$.
-/
@[expose, instance_reducible]
noncomputable def completeBooleanAlgebraMeasureNullQuotient {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : CompleteBooleanAlgebra (MeasureNullQuotient μ) :=
  completeBooleanAlgebraOfExistsIsLUB (exists_isLUB_measureNullQuotient μ)

/-- Every atomless measure (`[NoAtoms μ]`) has an atomless measure-null quotient algebra. -/
theorem isAtomless_measureNullQuotient {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NoAtoms μ] : BooleanAlgebra.IsAtomless (MeasureNullQuotient μ) := by
  rw [BooleanAlgebra.isAtomless_iff]; intro a ha
  induction a using Order.Ideal.BooleanQuotient.ind with | h A =>
  have hpos : 0 < μ (A : Set X) := pos_iff_ne_zero.mpr fun h0 ↦
    ha.ne' (measureNullQuotientMeasure_eq_zero_iff.mp h0)
  obtain ⟨B, hBA, hBm, hBpos, hBlt⟩ := NoAtoms.exists_measurable_subset_lt A.measurable' hpos
  let b : MeasureNullQuotient μ := measureNullQuotientMk μ B hBm
  have hb_pos : ⊥ < b := bot_lt_iff_ne_bot.mpr fun hbot ↦
    hBpos.ne' (by simpa [b] using measureNullQuotientMeasure_eq_zero_iff.mpr hbot)
  have hb_le : b ≤ (measureNullIdeal μ).toIdeal.mkBooleanQuotient A := by
    dsimp [b]
    rw [measureNullQuotientMk_def, Order.Ideal.mkBooleanQuotient_le_iff, SigmaIdeal.mem_toIdeal,
      mem_measureNullIdeal_iff, measurableSubalgebra_coe_sdiff]
    have hBA' : B ⊆ (A : Set X) := hBA
    change μ (B \ (A : Set X)) = 0; rw [Set.sdiff_eq_empty.mpr hBA', measure_empty]
  exact ⟨b, hb_pos, lt_of_le_of_ne hb_le fun heq ↦
    hBlt.ne (congrArg (measureNullQuotientMeasure μ) heq)⟩

private lemma tendsto_measure_csup_sdiff_zero_quot {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a : ℕ → MeasureNullQuotient μ} (hmono : Monotone a) :
    Tendsto (fun m : ℕ ↦ measureNullQuotientMeasure μ (SigmaBooleanAlgebra.csup a \ a m))
      atTop (𝓝 0) := by
  have hrep : ∀ n, ∃ A : MeasurableSubalgebra X,
      (measureNullIdeal μ).toIdeal.mkBooleanQuotient A = a n := fun n ↦
    Order.Ideal.BooleanQuotient.ind (fun A ↦ ⟨A, rfl⟩) (a n)
  choose A hA using hrep
  let B : ℕ → Set X := fun m ↦ ⋃ k ≤ m, (A k : Set X)
  have hB : ∀ m, MeasurableSet (B m) := fun m ↦
    MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ (A k).measurable'
  have hB_mono : Monotone B := fun m₁ m₂ hm ↦
    biUnion_subset_biUnion_left (show {k : ℕ | k ≤ m₁} ⊆ {k : ℕ | k ≤ m₂} from
      fun _ hk ↦ le_trans hk hm)
  have hmkB : ∀ m, measureNullQuotientMk μ (B m) (hB m) = a m := fun m ↦ by
    apply le_antisymm
    · rw [← hA m, measureNullQuotientMk_def, Order.Ideal.mkBooleanQuotient_le_iff,
        SigmaIdeal.mem_toIdeal, mem_measureNullIdeal_iff, measurableSubalgebra_coe_sdiff]
      change μ (B m \ (A m : Set X)) = 0
      have hsub : B m \ (A m : Set X) ⊆ ⋃ k : {k : ℕ // k ≤ m}, ((A k.1 : Set X) \ A m) := by
        intro x ⟨hxB, hxn⟩; rcases mem_iUnion₂.mp hxB with ⟨k, hk, hxk⟩
        exact mem_iUnion.mpr ⟨⟨k, hk⟩, hxk, hxn⟩
      refine measure_mono_null hsub (measure_iUnion_null fun ⟨k, hk⟩ ↦ ?_)
      have hle : (measureNullIdeal μ).toIdeal.mkBooleanQuotient (A k) ≤
          (measureNullIdeal μ).toIdeal.mkBooleanQuotient (A m) := by
        rw [hA k, hA m]; exact hmono hk
      rwa [Order.Ideal.mkBooleanQuotient_le_iff, SigmaIdeal.mem_toIdeal,
        mem_measureNullIdeal_iff, measurableSubalgebra_coe_sdiff] at hle
    · rw [← hA m, measureNullQuotientMk_def, Order.Ideal.mkBooleanQuotient_le_iff,
        SigmaIdeal.mem_toIdeal, mem_measureNullIdeal_iff, measurableSubalgebra_coe_sdiff]
      change μ ((A m : Set X) \ B m) = 0
      have hsub : (A m : Set X) ⊆ B m := fun x hx ↦ mem_iUnion₂.mpr ⟨m, le_rfl, hx⟩
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  have hUnion : (⋃ m : ℕ, B m) = ⋃ n : ℕ, (A n : Set X) := by
    ext x; simp only [mem_iUnion, B]
    exact ⟨fun ⟨_, k, _, hxk⟩ ↦ ⟨k, hxk⟩, fun ⟨k, hxk⟩ ↦ ⟨k, k, le_rfl, hxk⟩⟩
  have hmkSup : measureNullQuotientMk μ (⋃ m : ℕ, B m) (.iUnion hB) =
      SigmaBooleanAlgebra.csup a := by
    have hmap := SigmaBooleanHomClass.map_csup (B := MeasureNullQuotient μ)
      (measureNullIdeal μ).mkSigmaBooleanQuotient A
    rw [SigmaIdeal.mkSigmaBooleanQuotient_apply] at hmap
    simp_rw [SigmaIdeal.mkSigmaBooleanQuotient_apply, hA] at hmap
    rw [measureNullQuotientMk_def, show (⟨⋃ m : ℕ, B m, .iUnion hB⟩ : MeasurableSubalgebra X) =
        SigmaBooleanAlgebra.csup A from measurableSubalgebra_ext hUnion]
    exact hmap
  let C : ℕ → Set X := fun m ↦ (⋃ k : ℕ, B k) \ B m
  have hC_inter : (⋂ m : ℕ, C m) = ∅ := by
    ext x; simp only [mem_iInter, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false, iff_false, C]
    intro hx; obtain ⟨m, hxm⟩ := (hx 0).1; exact (hx m).2 hxm
  simp_rw [show ∀ m, measureNullQuotientMeasure μ (SigmaBooleanAlgebra.csup a \ a m) = μ (C m) from
    fun m ↦ by
      rw [← hmkSup, ← hmkB m, measureNullQuotientMk_def, measureNullQuotientMk_def,
        ← map_sdiff]; rfl]
  have htend := MeasureTheory.tendsto_measure_iInter_atTop
    (fun m ↦ ((MeasurableSet.iUnion hB).diff (hB m)).nullMeasurableSet)
    (fun _ _ hm ↦ Set.sdiff_subset_sdiff_right (hB_mono hm)) ⟨0, measure_ne_top μ (C 0)⟩
  rw [hC_inter, measure_empty] at htend; exact htend

private lemma half_pos_ennreal : (0 : ℝ≥0∞) < 1 / 2 := by simp

private lemma tsum_half_pow_shift (k : ℕ) :
    (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1 + k)) = (1 / 2 : ℝ≥0∞) ^ k := by
  have hterm : ∀ n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1 + k) =
      (1 / 2 : ℝ≥0∞) ^ (k + 1) * (1 / 2 : ℝ≥0∞) ^ n := fun n ↦ by rw [← pow_add]; congr 1; omega
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
    rw [ENNReal.sub_eq_of_eq_add (by simp)]; exact (ENNReal.add_halves 1).symm
  rw [hsub, pow_succ, mul_assoc, ENNReal.mul_inv_cancel half_pos_ennreal.ne' (by simp), mul_one]

/-- **Weak $(\omega, \omega)$-distributivity of finite measure algebras**. -/
theorem isWeaklyOmegaDistributive_measureNullQuotient {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    @Order.GanterMeasureArguesian.IsWeaklyOmegaDistributive (MeasureNullQuotient μ)
      (completeBooleanAlgebraMeasureNullQuotient μ) := by
  let _ : CompleteBooleanAlgebra (MeasureNullQuotient μ) :=
    completeBooleanAlgebraMeasureNullQuotient μ
  have hcsup_eq : ∀ g : ℕ → MeasureNullQuotient μ,
      (⨆ n : ℕ, g n) = SigmaBooleanAlgebra.csup g := fun g ↦
    isLUB_iSup.unique ⟨by rintro _ ⟨n, rfl⟩; exact SigmaBooleanAlgebra.le_csup g n,
      fun w hw ↦ SigmaBooleanAlgebra.csup_le fun n ↦ hw (Set.mem_range_self n)⟩
  rw [isWeaklyOmegaDistributive_iff_monotone]; intro a hmono
  let u : MeasureNullQuotient μ := ⨅ n : ℕ, ⨆ m : ℕ, a n m
  let v : MeasureNullQuotient μ := ⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)
  apply le_antisymm _ (iSup_iInf_le_iInf_iSup a)
  suffices h0 : measureNullQuotientMeasure μ (u \ v) = 0 from
    sdiff_eq_bot_iff.mp (measureNullQuotientMeasure_eq_zero_iff.mp h0)
  have hbound : ∀ k : ℕ, measureNullQuotientMeasure μ (u \ v) ≤ (1 / 2 : ℝ≥0∞) ^ k := fun k ↦ by
    have hchoose : ∀ n : ℕ, ∃ m : ℕ,
        measureNullQuotientMeasure μ (SigmaBooleanAlgebra.csup (a n) \ a n m) ≤
          (1 / 2 : ℝ≥0∞) ^ (n + 1 + k) := fun n ↦ by
      obtain ⟨m, hm⟩ := ((tendsto_measure_csup_sdiff_zero_quot (μ := μ) (hmono n)).eventually
        (gt_mem_nhds (ENNReal.pow_pos half_pos_ennreal (n + 1 + k)))).exists
      exact ⟨m, hm.le⟩
    choose f hf using hchoose
    have hle_diff : u \ v ≤ ⨆ n : ℕ, ((⨆ m : ℕ, a n m) \ a n (f n)) := by
      have h1 : u \ v ≤ u \ (⨅ n : ℕ, a n (f n)) :=
        sdiff_le_sdiff_left (le_iSup (fun g : ℕ → ℕ ↦ ⨅ n : ℕ, a n (g n)) f)
      have h2 : u \ (⨅ n : ℕ, a n (f n)) = ⨆ n : ℕ, (u \ a n (f n)) := by
        rw [BooleanAlgebra.sdiff_eq, compl_iInf, inf_iSup_eq]
        exact iSup_congr fun n ↦ (BooleanAlgebra.sdiff_eq u (a n (f n))).symm
      rw [h2] at h1
      exact h1.trans (iSup_mono fun n ↦ sdiff_le_sdiff_right (iInf_le (fun j ↦ ⨆ m, a j m) n))
    have hsup_eq : (⨆ n : ℕ, ((⨆ m : ℕ, a n m) \ a n (f n))) =
        SigmaBooleanAlgebra.csup fun n : ℕ ↦ SigmaBooleanAlgebra.csup (a n) \ a n (f n) := by
      simp_rw [hcsup_eq]
    calc
      measureNullQuotientMeasure μ (u \ v) ≤
          measureNullQuotientMeasure μ
            (SigmaBooleanAlgebra.csup fun n : ℕ ↦ SigmaBooleanAlgebra.csup (a n) \ a n (f n)) := by
        rw [← hsup_eq]; exact measureNullQuotientMeasure_mono hle_diff
      _ ≤ ∑' n : ℕ, measureNullQuotientMeasure μ (SigmaBooleanAlgebra.csup (a n) \ a n (f n)) :=
        measureNullQuotientMeasure_csup_le_tsum _
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1 + k) := tsum_le_tsum hf
      _ = (1 / 2 : ℝ≥0∞) ^ k := tsum_half_pow_shift k
  exact le_antisymm (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Eventually.of_forall hbound))
    bot_le

private lemma bernoulliMeasure_half_singleton (b : Bool) :
    ProbabilityTheory.bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval) {b} =
      1 / 2 := by
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      MeasurableSet.of_discrete (by simp) rfl, ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal (unitInterval.symm (⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) = 1 / 2
    rw [unitInterval.coe_symm_eq, show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      MeasurableSet.of_discrete rfl (by simp)]
    simp [ENNReal.coe_nnreal_eq]

private lemma bernoulliHomMeasure_half_pi_singleton (S : ℕ → Bool) (N : ℕ) :
    ProbabilityTheory.bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num⟩
      (Set.pi (Finset.range N : Set ℕ) fun n ↦ {S n}) = (1 / 2 : ℝ≥0∞) ^ N := by
  rw [ProbabilityTheory.bernoulliHomMeasure_def, ProbabilityTheory.bernoulliProdMeasure_def,
    Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
  calc
    ∏ n ∈ Finset.range N,
        ProbabilityTheory.bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval)
          {S n} =
        ∏ _n ∈ Finset.range N, (1 / 2 : ℝ≥0∞) :=
      Finset.prod_congr rfl fun n _ ↦ bernoulliMeasure_half_singleton (S n)
    _ = (1 / 2 : ℝ≥0∞) ^ N := by simp

private lemma bernoulliHomMeasure_half_singleton_zero (ω : ℕ → Bool) :
    ProbabilityTheory.bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num⟩ {ω} = 0 := by
  have hbound : ∀ N : ℕ,
      ProbabilityTheory.bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num⟩ {ω} ≤
        (1 / 2 : ℝ≥0∞) ^ N := fun N ↦ by
    rw [← bernoulliHomMeasure_half_pi_singleton ω N]
    exact measure_mono fun x hx n _ ↦ by rw [Set.mem_singleton_iff.mp hx]; rfl
  exact le_antisymm (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Eventually.of_forall hbound))
    bot_le

/-- The fair Bernoulli product probability measure
`ProbabilityTheory.bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num⟩` has no atoms. -/
theorem noAtoms_bernoulliHomMeasure_half :
    NoAtoms (ProbabilityTheory.bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num⟩) := by
  let μ := ProbabilityTheory.bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num⟩
  change NoAtoms μ
  rw [noAtoms_iff_forall_exists]; intro s hs hpos; by_contra hno
  let C : ℕ → Set (ℕ → Bool) := fun n ↦ {ω : ℕ → Bool | ω n = true}
  have hC : ∀ n, MeasurableSet (C n) := fun n ↦ by
    change MeasurableSet ((fun ω : ℕ → Bool ↦ ω n) ⁻¹' {true})
    exact (measurable_pi_apply n) MeasurableSet.of_discrete
  have hdich : ∀ n, μ (s ∩ C n) = 0 ∨ μ (s \ C n) = 0 := fun n ↦ by
    by_contra hboth; push Not at hboth
    have hlt : μ (s ∩ C n) < μ s := by
      rw [← measure_inter_add_sdiff s (hC n)]
      exact ENNReal.lt_add_right (measure_ne_top _ _) hboth.2
    exact hno ⟨s ∩ C n, Set.inter_subset_left, hs.inter (hC n), pos_iff_ne_zero.mpr hboth.1, hlt⟩
  let b : ℕ → Bool := fun n ↦ if μ (s ∩ C n) = 0 then false else true
  have hnull : ∀ n, μ (s ∩ {ω | ω n ≠ b n}) = 0 := fun n ↦ by
    by_cases h0 : μ (s ∩ C n) = 0
    · rw [show {ω : ℕ → Bool | ω n ≠ b n} = C n from by ext ω; simp [b, h0, C]]; exact h0
    · rw [show s ∩ {ω : ℕ → Bool | ω n ≠ b n} = s \ C n from by ext ω; simp [b, h0, C]]
      exact (hdich n).resolve_left h0
  have hsub : s ⊆ {b} ∪ ⋃ n : ℕ, (s ∩ {ω | ω n ≠ b n}) := fun ω hω ↦
    (em (ω = b)).elim Or.inl fun hne ↦
      let ⟨n, hn⟩ := Function.ne_iff.mp hne; Or.inr (mem_iUnion.mpr ⟨n, hω, hn⟩)
  exact hpos.ne' (measure_mono_null hsub
    (measure_union_null (bernoulliHomMeasure_half_singleton_zero b) (measure_iUnion_null hnull)))

/-- **Separation witness (atomless measure algebra)**:
`MeasureNullQuotient (ProbabilityTheory.bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num⟩)` is atomless,
infinite, and weakly $(\omega, \omega)$-distributive, yet not $(\omega, \omega)$-distributive. -/
theorem atomless_measureAlgebra_weaklyOmegaDistributive_witness :
    let μ := ProbabilityTheory.bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num⟩
    BooleanAlgebra.IsAtomless (MeasureNullQuotient μ) ∧ Infinite (MeasureNullQuotient μ) ∧
    @Order.GanterMeasureArguesian.IsWeaklyOmegaDistributive (MeasureNullQuotient μ)
      (completeBooleanAlgebraMeasureNullQuotient μ) ∧
    ¬ @IsOmegaDistributive (MeasureNullQuotient μ)
      (completeBooleanAlgebraMeasureNullQuotient μ) := by
  intro μ
  let _ : NoAtoms μ := noAtoms_bernoulliHomMeasure_half
  let C : ℕ → Set (ℕ → Bool) := fun n ↦ {ω : ℕ → Bool | ω n = true}
  have hC : ∀ n, MeasurableSet (C n) := fun n ↦ by
    change MeasurableSet ((fun ω : ℕ → Bool ↦ ω n) ⁻¹' {true})
    exact (measurable_pi_apply n) MeasurableSet.of_discrete
  have hInf : Infinite (MeasureNullQuotient μ) := by
    refine Infinite.of_injective (fun n : ℕ ↦ measureNullQuotientMk μ (C n) (hC n)) ?_
    intro m n hmn; dsimp only at hmn; by_contra hne
    have hdiff0 : μ (C m \ C n) = 0 := by
      have h1 : measureNullQuotientMk μ (C m) (hC m) \
          measureNullQuotientMk μ (C n) (hC n) = ⊥ := by rw [hmn]; exact sdiff_self
      rwa [measureNullQuotientMk_def, measureNullQuotientMk_def, ← map_sdiff,
        Order.Ideal.mkBooleanQuotient_eq_bot_iff, SigmaIdeal.mem_toIdeal,
        mem_measureNullIdeal_iff] at h1
    have hsub : Set.pi ({m, n} : Finset ℕ)
        (fun k ↦ if k = m then ({true} : Set Bool) else {false}) ⊆ C m \ C n := fun ω hω ↦
      ⟨by simpa [C] using hω m (by simp), by
        have hn : ω n = false := by simpa [Ne.symm hne] using hω n (by simp)
        simp [C, hn]⟩
    have hpos : μ (Set.pi ({m, n} : Finset ℕ)
        (fun k ↦ if k = m then ({true} : Set Bool) else {false})) = 1 / 4 := by
      dsimp [μ]
      rw [ProbabilityTheory.bernoulliHomMeasure_def, ProbabilityTheory.bernoulliProdMeasure_def,
        Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete, Finset.prod_pair hne]
      simp only [ite_true, Ne.symm hne, ite_false]
      rw [bernoulliMeasure_half_singleton true, bernoulliMeasure_half_singleton false, one_div,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have h0 : (1 / 4 : ℝ≥0∞) = 0 := hpos.symm.trans (measure_mono_null hsub hdiff0)
    norm_num at h0
  refine ⟨isAtomless_measureNullQuotient μ, hInf, isWeaklyOmegaDistributive_measureNullQuotient μ,
    ?_⟩
  let _ : CompleteBooleanAlgebra (MeasureNullQuotient μ) :=
    completeBooleanAlgebraMeasureNullQuotient μ
  intro hDist
  let A : ℕ → ℕ → Set (ℕ → Bool) := fun n m ↦
    if m = 0 then C n else if m = 1 then (C n)ᶜ else ∅
  have hA_meas : ∀ n m, MeasurableSet (A n m) := fun n m ↦ by
    dsimp [A]; split_ifs; exacts [hC n, (hC n).compl, MeasurableSet.empty]
  let a : ℕ → ℕ → MeasureNullQuotient μ := fun n m ↦ measureNullQuotientMk μ (A n m) (hA_meas n m)
  have hlhs : (⨅ n : ℕ, ⨆ m : ℕ, a n m) = ⊤ :=
    le_antisymm le_top (le_iInf fun n ↦ by
      have h01 : a n 0 ⊔ a n 1 = ⊤ := by
        change (measureNullIdeal μ).toIdeal.mkBooleanQuotient ⟨C n, hC n⟩ ⊔
          (measureNullIdeal μ).toIdeal.mkBooleanQuotient ⟨(C n)ᶜ, (hC n).compl⟩ = ⊤
        rw [← SupHomClass.map_sup,
          show (⟨C n, hC n⟩ ⊔ ⟨(C n)ᶜ, (hC n).compl⟩ : MeasurableSubalgebra (ℕ → Bool)) = ⊤ from
            measurableSubalgebra_ext (Set.union_compl_self (C n)), TopHomClass.map_top]
      exact h01.symm.le.trans (sup_le (le_iSup (a n) 0) (le_iSup (a n) 1)))
  have hrhs : (⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)) = ⊥ := by
    refine le_antisymm (iSup_le fun f ↦ ?_) bot_le
    by_cases h01 : ∀ n, f n = 0 ∨ f n = 1
    · suffices h0 : measureNullQuotientMeasure μ (⨅ n : ℕ, a n (f n)) = 0 from
        (measureNullQuotientMeasure_eq_zero_iff.mp h0).le
      have hbound : ∀ N : ℕ, measureNullQuotientMeasure μ (⨅ n : ℕ, a n (f n)) ≤
          (1 / 2 : ℝ≥0∞) ^ N := fun N ↦ by
        let S : ℕ → Bool := fun n ↦ if f n = 0 then true else false
        let P : Set (ℕ → Bool) := Set.pi (Finset.range N : Set ℕ) fun n ↦ {S n}
        have hP_meas : MeasurableSet P :=
          MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
        have hleP : (⨅ n : ℕ, a n (f n)) ≤ measureNullQuotientMk μ P hP_meas := by
          have hP_eq : (⟨P, hP_meas⟩ : MeasurableSubalgebra (ℕ → Bool)) =
              (Finset.range N).inf fun n ↦ (⟨A n (f n), hA_meas n (f n)⟩ :
                MeasurableSubalgebra (ℕ → Bool)) := by
            apply measurableSubalgebra_ext
            have hcoe : (((Finset.range N).inf fun n ↦
                (⟨A n (f n), hA_meas n (f n)⟩ : MeasurableSubalgebra (ℕ → Bool)) :
                MeasurableSubalgebra (ℕ → Bool)) : Set (ℕ → Bool)) =
                ⋂ n ∈ Finset.range N, A n (f n) := by
              induction Finset.range N using Finset.induction_on with
              | empty => simp
              | insert k s _ ih =>
                rw [Finset.inf_insert, measurableSubalgebra_coe_inf, ih]
                ext ω; simp only [mem_inter_iff, mem_iInter, Finset.mem_insert]
                exact ⟨fun ⟨hk, hs⟩ n hn ↦ hn.elim (fun h ↦ h ▸ hk) (hs n),
                  fun h ↦ ⟨h k (Or.inl rfl), fun n hn ↦ h n (Or.inr hn)⟩⟩
            rw [hcoe]; ext ω; simp only [P, mem_iInter]; constructor
            · intro hω n hn; rcases h01 n with h0 | h1
              · simpa [A, S, C, h0] using hω n hn
              · have hne : f n ≠ 0 := by omega
                have hf : ω n = false := by simpa [S, hne] using hω n hn
                simp [A, C, h1, hf]
            · intro hω n hn; rcases h01 n with h0 | h1
              · simpa [A, S, C, h0] using hω n hn
              · have hne : f n ≠ 0 := by omega
                have hnt : ω n ≠ true := by simpa [A, C, h1] using hω n hn
                simp [S, hne, Bool.eq_false_iff.mpr hnt]
          rw [measureNullQuotientMk_def, hP_eq, map_finset_inf]
          exact Finset.le_inf fun n _ ↦ iInf_le (fun k ↦ a k (f k)) n
        calc
          measureNullQuotientMeasure μ (⨅ n : ℕ, a n (f n)) ≤
              measureNullQuotientMeasure μ (measureNullQuotientMk μ P hP_meas) :=
            measureNullQuotientMeasure_mono hleP
          _ = (1 / 2 : ℝ≥0∞) ^ N := by
            rw [measureNullQuotientMeasure_mk]; exact bernoulliHomMeasure_half_pi_singleton S N
      exact le_antisymm (ge_of_tendsto
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Eventually.of_forall hbound))
        bot_le
    · push Not at h01; obtain ⟨n₀, hn0, hn1⟩ := h01
      have hbot : a n₀ (f n₀) = ⊥ := by
        change (measureNullIdeal μ).toIdeal.mkBooleanQuotient ⟨A n₀ (f n₀), hA_meas n₀ (f n₀)⟩ = ⊥
        rw [Order.Ideal.mkBooleanQuotient_eq_bot_iff, SigmaIdeal.mem_toIdeal,
          mem_measureNullIdeal_iff]; change μ (A n₀ (f n₀)) = 0; simp [A, hn0, hn1]
      exact (iInf_le (fun n ↦ a n (f n)) n₀).trans hbot.le
  have hcontra := hDist a; rw [hlhs, hrhs] at hcontra
  have hm := congrArg (measureNullQuotientMeasure μ) hcontra; simp at hm

/-- **Negative sharpness witness (regular open algebra of Baire space $\mathbb{N}^{\mathbb{N}}$)**:
`Order.PriestleySikorski.RegularOpenSet (ℕ → ℕ)` is nontrivial and fails to be weakly
$(\omega, \omega)$-distributive. -/
theorem not_isWeaklyOmegaDistributive_regularOpen_natFun :
    Nontrivial (Order.PriestleySikorski.RegularOpenSet (ℕ → ℕ)) ∧
    ¬ Order.GanterMeasureArguesian.IsWeaklyOmegaDistributive
      (Order.PriestleySikorski.RegularOpenSet (ℕ → ℕ)) := by
  refine ⟨inferInstance, fun hWeak ↦ ?_⟩
  let U : ℕ → ℕ → Set (ℕ → ℕ) := fun n m ↦ {α : ℕ → ℕ | α n = m}
  let a : ℕ → ℕ → Order.PriestleySikorski.RegularOpenSet (ℕ → ℕ) := fun n m ↦
    ⟨U n m, ((isClopen_discrete ({m} : Set ℕ)).preimage (continuous_apply n)).isRegularOpen⟩
  have hlhs : (⨅ n : ℕ, ⨆ m : ℕ, a n m) = ⊤ :=
    le_antisymm le_top (le_iInf fun n ↦ (TopologicalSpace.RegularOpen.ext <| by
      rw [TopologicalSpace.RegularOpen.coe_iSup, TopologicalSpace.RegularOpen.coe_top,
        show (⋃ m : ℕ, (a n m : Set (ℕ → ℕ))) = Set.univ from by
          ext α; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨α n, rfl⟩,
        closure_univ, interior_univ]).symm.le)
  have hrhs : (⨆ f : ℕ → ℕ, ⨅ n : ℕ, ⨆ k ≤ f n, a n k) = ⊥ := by
    refine le_antisymm (iSup_le fun f ↦ ?_) bot_le
    let V : ℕ → Set (ℕ → ℕ) := fun n ↦ {α : ℕ → ℕ | α n ≤ f n}
    let v : ℕ → Order.PriestleySikorski.RegularOpenSet (ℕ → ℕ) := fun n ↦
      ⟨V n, ((isClopen_discrete (Set.Iic (f n))).preimage (continuous_apply n)).isRegularOpen⟩
    have hle : (⨅ n : ℕ, ⨆ k ≤ f n, a n k) ≤ ⨅ n : ℕ, v n := iInf_mono fun n ↦
      iSup₂_le fun k hk α hα ↦ by change α n ≤ f n; exact (show α n = k from hα) ▸ hk
    have hinf_bot : (⨅ n : ℕ, v n) = ⊥ := by
      apply TopologicalSpace.RegularOpen.ext
      rw [TopologicalSpace.RegularOpen.coe_iInf, TopologicalSpace.RegularOpen.coe_bot]
      refine Set.eq_empty_iff_forall_notMem.mpr fun α hα ↦ ?_
      have hnhds : (⋂ n : ℕ, V n) ∈ 𝓝 α := mem_interior_iff_mem_nhds.mp (by simpa [v] using hα)
      rw [nhds_pi, Filter.mem_pi'] at hnhds
      obtain ⟨I, t, ht, hsub⟩ := hnhds
      obtain ⟨n₀, hn₀⟩ := Infinite.exists_notMem_finset I
      let β : ℕ → ℕ := Function.update α n₀ (f n₀ + 1)
      have hβ_mem : β ∈ (I : Set ℕ).pi t := fun i hi ↦ by
        have hne : i ≠ n₀ := fun h ↦ hn₀ (h ▸ Finset.mem_coe.mp hi)
        change Function.update α n₀ (f n₀ + 1) i ∈ t i
        rw [Function.update_of_ne hne]; exact mem_of_mem_nhds (ht i)
      have hβ_V : β n₀ ≤ f n₀ := (mem_iInter.mp (hsub hβ_mem)) n₀
      dsimp [β] at hβ_V; rw [Function.update_self] at hβ_V; omega
    exact hle.trans hinf_bot.le
  have hcontra := hWeak a; rw [hlhs, hrhs] at hcontra; exact top_ne_bot (le_antisymm hcontra bot_le)

end WeakDistributivity

end Order.LoomisGratzerEsakia
