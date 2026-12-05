module

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Topology.Spectral.Hom

import PaperLib.FieldTheory.IsRealClosed.Basic
import PaperLib.FieldTheory.IsRealClosed.RealClosure
import PaperLib.LinearAlgebra.QuadraticForm.CasselsPfister
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.Data.List.PermanencesMinusVariations
import TauCeti.FieldTheory.RealClosure.Hom
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots
import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine
import TauCeti.RingTheory.Polynomial.Reductum
import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex
import TauCeti.RingTheory.Polynomial.Subresultant.Signed
import TauCeti.Topology.Spectral.ConstructibleTopology
import TauCeti.Topology.Spectral.PatchCriterion

/-! # Real Spectrum, Preordering Cones, Positivstellensatz, and Hilbert's 17th Problem

This module develops preordering cones (`IsPreorderingCone`), Coste–Roy's real spectrum `Sper`
with its Harrison and constructible topologies (`SpectralSpace` and `IsSpectralMap`), the abstract
and semialgebraic Krivine–Stengle Positivstellensätze (`krivineStengle_abstractPositivstellensatz`,
`stengle_semialgebraic_empty_iff`), Artin–Lang multivariate sign transfer
(`exists_sign_eval_eq_of_isRealClosed`), Hilbert's 17th problem (`artinSeventeenth_*`), and
Motzkin's counterexample. -/

public section

namespace PaperLib.FieldTheory.StengleRamificationKrull

universe u v

open TopologicalSpace Topology Polynomial MvPolynomial
open scoped Matrix

/-! ### Section 1: Preordering Cones -/

section PreorderingCones

/-- A subsemiring `T : Subsemiring A` is a **preordering cone** on `A` if it contains every
square (`a ^ 2 ∈ T`) and excludes `-1` (`-1 ∉ T`). -/
@[expose] def IsPreorderingCone {A : Type u} [CommRing A] (T : Subsemiring A) : Prop :=
  T.IsPreordering

/-- Definitional equality for `IsPreorderingCone`. -/
theorem isPreorderingCone_def {A : Type u} [CommRing A] (T : Subsemiring A) :
    IsPreorderingCone T = T.IsPreordering := rfl

/-- Characterization of `IsPreorderingCone` in terms of `Subsemiring.IsPreordering`. -/
@[simp, grind =] theorem isPreorderingCone_iff {A : Type u} [CommRing A] {T : Subsemiring A} :
    IsPreorderingCone T ↔ T.IsPreordering := Iff.rfl

/-- Elementwise square-closure and `-1` exclusion characterization of `IsPreorderingCone`. -/
theorem isPreorderingCone_iff_sq_and_neg_one {A : Type u} [CommRing A] {T : Subsemiring A} :
    IsPreorderingCone T ↔ (∀ a : A, a ^ 2 ∈ T) ∧ (-1 : A) ∉ T :=
  ⟨fun h ↦ ⟨fun a ↦ h.pow_two_mem a, h.2⟩,
    fun ⟨hsq, hn1⟩ ↦ ⟨by rintro x ⟨a, rfl⟩; simpa [sq] using hsq a, hn1⟩⟩

/-- Sums-of-squares characterization of `IsPreorderingCone`. -/
theorem isPreorderingCone_iff_sumSq_le {A : Type u} [CommRing A] {T : Subsemiring A} :
    IsPreorderingCone T ↔ Subsemiring.sumSq A ≤ T ∧ (-1 : A) ∉ T :=
  ⟨fun h ↦ ⟨h.sumSq_le, h.2⟩, fun ⟨hsum, hn1⟩ ↦ Subsemiring.IsPreordering.of_sumSq_le hsum hn1⟩

/-- Every preordering cone contains `Subsemiring.sumSq A`. -/
theorem IsPreorderingCone.sumSq_le {A : Type u} [CommRing A] {T : Subsemiring A}
    (hT : IsPreorderingCone T) : Subsemiring.sumSq A ≤ T := Subsemiring.IsPreordering.sumSq_le hT

/-- Every preordering cone contains every square. -/
theorem IsPreorderingCone.sq_mem {A : Type u} [CommRing A] {T : Subsemiring A}
    (hT : IsPreorderingCone T) (a : A) : a ^ 2 ∈ T := hT.pow_two_mem a

/-- Every preordering cone contains every sum of squares. -/
theorem IsPreorderingCone.mem_of_isSumSq {A : Type u} [CommRing A] {T : Subsemiring A}
    (hT : IsPreorderingCone T) {s : A} (hs : IsSumSq s) : s ∈ T :=
  Subsemiring.IsPreordering.mem_of_isSumSq hT hs

/-- Every preordering cone excludes `-1`. -/
theorem IsPreorderingCone.neg_one_notMem {A : Type u} [CommRing A] {T : Subsemiring A}
    (hT : IsPreorderingCone T) : (-1 : A) ∉ T := hT.2

/-- Contravariant pullback of a preordering cone along a ring homomorphism. -/
theorem IsPreorderingCone.comap {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) {T : Subsemiring B} (hT : IsPreorderingCone T) : IsPreorderingCone (T.comap f) :=
  ⟨by rintro x ⟨a, rfl⟩; exact hT.mem_of_isSquare ⟨f a, by simp [map_mul]⟩,
    fun h ↦ hT.neg_one_notMem (by simpa [Subsemiring.mem_comap] using h)⟩

/-- `Subsemiring.preorderingClosure G` is a preordering cone iff `-1` lies outside it. -/
theorem isPreorderingCone_preorderingClosure_iff {A : Type u} [CommRing A] (G : Set A) :
    IsPreorderingCone (Subsemiring.preorderingClosure G) ↔
      (-1 : A) ∉ Subsemiring.preorderingClosure G :=
  ⟨fun h ↦ h.neg_one_notMem, fun hn1 ↦
    Subsemiring.IsPreordering.of_sumSq_le (Subsemiring.sumSq_le_preorderingClosure G) hn1⟩

/-- Over a field `K`, adjoining `a` to a preordering cone `T` preserves preordering iff `-a ∉ T`. -/
theorem IsPreorderingCone.adjoin_of_neg_notMem_field {K : Type u} [Field K] {T : Subsemiring K}
    (hT : IsPreorderingCone T) {a : K} (hna : -a ∉ T) :
    IsPreorderingCone ((isPreorderingCone_iff.mp hT).adjoin a) := by
  have hP : T.IsPreordering := hT
  refine ⟨by rintro _ ⟨b, rfl⟩; exact hP.le_adjoin a (hP.mul_self_mem b), fun hn1 ↦ hna ?_⟩
  obtain ⟨u, hu, v, hv, heq⟩ := (hP.mem_adjoin a (-1)).mp hn1
  have hv0 : v ≠ 0 := by
    rintro rfl; simp only [mul_zero, add_zero] at heq
    exact absurd (heq.symm ▸ hu) hP.neg_one_notMem
  rw [show -a = (1 + u) * v⁻¹ from (eq_mul_inv_iff_mul_eq₀ hv0).mpr (by linear_combination heq)]
  exact T.mul_mem (T.add_mem T.one_mem hu) (hP.inv_mem hv)
end PreorderingCones

/-! ### Section 2: Coste–Roy Real Spectrum `Sper` and Hochster Spectrality -/

section RealSpectrumSpectral

/-- Coste–Roy's **real spectrum** `Sper A` of a commutative ring `A`, consisting of all prime cones
(`Subsemiring.IsOrdering`). -/
@[ext] structure Sper (A : Type u) [CommRing A] where
  /-- The underlying prime-cone subsemiring. -/
  asSubsemiring : Subsemiring A
  /-- Proof that `asSubsemiring` is a prime cone (`Subsemiring.IsOrdering`). -/
  isOrdering : asSubsemiring.IsOrdering

namespace Sper

section SperBasic

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

/-- Set-like membership of elements in a prime cone `α : Sper A`. -/
instance instSetLike : SetLike (Sper A) A where
  coe α := α.asSubsemiring
  coe_injective α β h := by cases α; cases β; congr 1; exact SetLike.coe_injective h

/-- Every prime cone `α : Sper A` is a subsemiring of `A`. -/
instance instSubsemiringClass : SubsemiringClass (Sper A) A where
  add_mem {α} := α.asSubsemiring.add_mem; zero_mem {α} := α.asSubsemiring.zero_mem
  mul_mem {α} := α.asSubsemiring.mul_mem; one_mem {α} := α.asSubsemiring.one_mem

/-- Membership in `α.asSubsemiring` coincides with `a ∈ α`. -/
@[simp] theorem mem_asSubsemiring {α : Sper A} {a : A} : a ∈ α.asSubsemiring ↔ a ∈ α := Iff.rfl

/-- Membership in `Sper.mk P hP`. -/
@[simp] theorem mem_mk (P : Subsemiring A) (hP : P.IsOrdering) (a : A) :
    a ∈ (⟨P, hP⟩ : Sper A) ↔ a ∈ P := Iff.rfl

/-- Every point of `Sper A` is a preordering cone. -/
theorem isPreorderingCone (α : Sper A) : IsPreorderingCone α.asSubsemiring :=
  α.isOrdering.isPreordering

/-- `-1` does not belong to any prime cone. -/
@[simp] theorem neg_one_notMem (α : Sper A) : (-1 : A) ∉ α :=
  α.isOrdering.isPreordering.neg_one_notMem

/-- Total cone property: `a ∈ α ∨ -a ∈ α`. -/
theorem mem_or_neg_mem (α : Sper A) (a : A) : a ∈ α ∨ -a ∈ α :=
  Subsemiring.isSpanning_def.mp α.isOrdering.isSpanning a

/-- Squares lie in every prime cone. -/
theorem sq_mem (α : Sper A) (a : A) : a ^ 2 ∈ α := α.isOrdering.isPreordering.pow_two_mem a

/-- Prime-cone property: `-(a * b) ∈ α → a ∈ α ∨ b ∈ α`. -/
theorem mem_or_mem_of_neg_mul_mem (α : Sper A) {a b : A} (h : -(a * b) ∈ α) : a ∈ α ∨ b ∈ α :=
  (α.isOrdering.isPreordering.isOrdering_iff.mp α.isOrdering) a b h

/-- Inclusion partial order on prime cones `Sper A`. -/
instance instPartialOrder : PartialOrder (Sper A) :=
  PartialOrder.lift (fun α : Sper A ↦ (α : Set A)) SetLike.coe_injective

/-- Support ideal `α ∩ (-α)` of a prime cone `α : Sper A`. -/
@[expose] def supportIdeal (α : Sper A) : Ideal A :=
  α.asSubsemiring.supportIdeal α.isOrdering.isSpanning

/-- Characterization of membership in `α.supportIdeal`. -/
@[simp, grind =] theorem mem_supportIdeal_iff {α : Sper A} {a : A} :
    a ∈ α.supportIdeal ↔ a ∈ α ∧ -a ∈ α := by
  rw [supportIdeal, Subsemiring.mem_supportIdeal, Subsemiring.mem_support]; rfl

/-- The support ideal `α ∩ (-α)` of a prime cone is prime. -/
instance isPrime_supportIdeal (α : Sper A) : α.supportIdeal.IsPrime :=
    α.isOrdering.isPrime_supportIdeal

/-- Support map `Sper A → PrimeSpectrum A`. -/
@[expose] def support (α : Sper A) : PrimeSpectrum A := ⟨α.supportIdeal, α.isPrime_supportIdeal⟩

/-- Underlying ideal of `α.support`. -/
@[simp] theorem asIdeal_support (α : Sper A) : α.support.asIdeal = α.supportIdeal := rfl

/-- Basic positivity locus `{α : Sper A | -f ∉ α}`. -/
@[expose] def posLocus (f : A) : Set (Sper A) := {α : Sper A | -f ∉ α}

/-- Membership in `posLocus f`. -/
@[simp, grind =] theorem mem_posLocus_iff {f : A} {α : Sper A} : α ∈ posLocus f ↔ -f ∉ α := Iff.rfl

/-- Equivalence between `α ∈ posLocus f` and `f ∈ α ∧ f ∉ α.supportIdeal`. -/
theorem mem_posLocus_iff_mem_and_notMem_supportIdeal {f : A} {α : Sper A} :
    α ∈ posLocus f ↔ f ∈ α ∧ f ∉ α.supportIdeal := by
  rw [mem_posLocus_iff, mem_supportIdeal_iff]
  exact ⟨fun h ↦ ⟨(α.mem_or_neg_mem f).resolve_right h, fun ⟨_, hn⟩ ↦ h hn⟩, fun ⟨_,
    hn⟩ h ↦ hn ⟨‹_›, h⟩⟩

/-- Disjointness of `posLocus f` and `posLocus (-f)`. -/
theorem posLocus_inter_neg (f : A) : posLocus f ∩ posLocus (-f) = ∅ := by
  ext α; simp only [Set.mem_inter_iff, mem_posLocus_iff, neg_neg, Set.mem_empty_iff_false,
    iff_false]
  exact fun ⟨h1, h2⟩ ↦ (α.mem_or_neg_mem f).elim h2 h1

/-- Multiplicative decomposition of `posLocus (f * g)`. -/
theorem posLocus_mul (f g : A) :
    posLocus (f * g) = (posLocus f ∩ posLocus g) ∪ (posLocus (-f) ∩ posLocus (-g)) := by
  ext α; simp only [mem_posLocus_iff, Set.mem_union, Set.mem_inter_iff, neg_neg]
  refine ⟨fun hfg ↦ ?_, fun h hn ↦ h.elim
    (fun ⟨hf, hg⟩ ↦ (α.mem_or_mem_of_neg_mul_mem (by simpa [neg_mul, mul_neg] using hn)).elim hf hg)
    (fun ⟨hf, hg⟩ ↦ (α.mem_or_mem_of_neg_mul_mem hn).elim hf hg)⟩
  by_cases hf : f ∈ α
  · exact Or.inl ⟨fun h ↦ hfg (mem_supportIdeal_iff.mp
        (α.supportIdeal.mul_mem_right g (mem_supportIdeal_iff.mpr ⟨hf, h⟩))).2,
      fun hng ↦ hfg (by simpa [mul_neg] using mul_mem hf hng)⟩
  · exact Or.inr ⟨hf, fun hg ↦ hfg (by
      simpa [neg_mul] using mul_mem ((α.mem_or_neg_mem f).resolve_left hf) hg)⟩

/-- Square identity `posLocus (f ^ 2) = posLocus f ∪ posLocus (-f)`. -/
theorem posLocus_sq (f : A) : posLocus (f ^ 2) = posLocus f ∪ posLocus (-f) := by
  rw [sq, posLocus_mul, Set.inter_self, Set.inter_self]

/-- Preimage of Zariski basic opens under `Sper.support`. -/
theorem support_preimage_basicOpen (f : A) :
    support ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) = posLocus (f ^ 2) := by
  ext α; simp only [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, asIdeal_support,
    posLocus_sq, Set.mem_union, mem_posLocus_iff, neg_neg, mem_supportIdeal_iff]
  exact ⟨fun h ↦ by by_cases hf : f ∈ α <;> [exact Or.inl fun hn ↦ h ⟨hf, hn⟩; exact Or.inr hf],
    by rintro (hnf | hf) ⟨h1, h2⟩ <;> contradiction⟩

/-- Basic Harrison open `⋂ f ∈ s, posLocus f`. -/
@[expose] def basicOpen (s : Finset A) : Set (Sper A) := ⋂ f ∈ s, posLocus f

/-- Membership characterization for `Sper.basicOpen`. -/
theorem mem_basicOpen_iff {s : Finset A} {α : Sper A} :
    α ∈ basicOpen s ↔ ∀ f ∈ s, -f ∉ α := by simp [basicOpen]

/-- Union of generator finsets intersects basic Harrison opens. -/
theorem basicOpen_union [DecidableEq A] (s₁ s₂ : Finset A) :
    basicOpen (s₁ ∪ s₂) = basicOpen s₁ ∩ basicOpen s₂ := by
  ext α; simp [mem_basicOpen_iff, or_imp, forall_and]

/-- Nonnegativity locus `{α : Sper A | S ⊆ α}`. -/
@[expose] def nonnegLocus (S : Set A) : Set (Sper A) := {α : Sper A | S ⊆ (α : Set A)}

/-- Membership in `Sper.nonnegLocus`. -/
@[simp, grind =] theorem mem_nonnegLocus_iff {S : Set A} {α : Sper A} :
    α ∈ nonnegLocus S ↔ S ⊆ (α : Set A) := Iff.rfl

/-- Nonnegativity locus of `preorderingClosure G` agrees with that of `G`. -/
theorem nonnegLocus_preorderingClosure (G : Set A) :
    nonnegLocus (Subsemiring.preorderingClosure G : Set A) = nonnegLocus G := by
  ext α; simp only [mem_nonnegLocus_iff]
  change (Subsemiring.preorderingClosure G : Set A) ⊆ (α.asSubsemiring : Set A) ↔ _
  rw [SetLike.coe_subset_coe, Subsemiring.preorderingClosure_le_iff]
  exact ⟨fun ⟨_, hG⟩ ↦ hG, fun hG ↦ ⟨α.isPreorderingCone.sumSq_le, hG⟩⟩

/-- The **Harrison topology** on `Sper A`. -/
instance instTopologicalSpace : TopologicalSpace (Sper A) :=
  TopologicalSpace.generateFrom (Set.range (posLocus (A := A)))

/-- Every `posLocus f` is open in the Harrison topology. -/
@[simp] theorem isOpen_posLocus (f : A) : IsOpen (posLocus f) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, rfl⟩

/-- Basic Harrison opens form a topological basis for `Sper A`. -/
theorem isTopologicalBasis_range_basicOpen :
    IsTopologicalBasis (Set.range (basicOpen (A := A))) where
  exists_subset_inter := by
    classical
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ α hα
    exact ⟨basicOpen (s₁ ∪ s₂), ⟨s₁ ∪ s₂, rfl⟩, by rwa [basicOpen_union],
      (basicOpen_union s₁ s₂).subset⟩
  sUnion_eq := Set.eq_univ_of_forall fun _ ↦
    Set.mem_sUnion.mpr ⟨basicOpen ∅, ⟨∅, rfl⟩, by simp [mem_basicOpen_iff]⟩
  eq_generateFrom := le_antisymm
    (le_generateFrom fun _ ⟨_, h⟩ ↦ h ▸ isOpen_biInter_finset fun _ _ ↦ isOpen_posLocus _)
    (TopologicalSpace.generateFrom_anti fun _ ⟨f, h⟩ ↦ ⟨{f}, h ▸ by simp [basicOpen]⟩)

/-- Every `basicOpen s` is open in the Harrison topology. -/
@[simp] theorem isOpen_basicOpen (s : Finset A) : IsOpen (basicOpen s) :=
  isTopologicalBasis_range_basicOpen.isOpen ⟨s, rfl⟩

/-- Continuity of `Sper.support : Sper A → PrimeSpectrum A`. -/
@[continuity, fun_prop] theorem continuous_support : Continuous (support (A := A)) :=
  PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr fun _ ⟨f, h⟩ ↦ by
    subst h; rw [support_preimage_basicOpen f]; exact isOpen_posLocus (f ^ 2)

/-- Specialization order in `Sper A` coincides with prime-cone inclusion. -/
@[simp, grind =] theorem specializes_iff_le {α β : Sper A} : α ⤳ β ↔ α ≤ β := by
  rw [specializes_iff_forall_open]
  refine ⟨fun h a ha ↦ by_contra fun haβ ↦
      h (posLocus (-a)) (isOpen_posLocus (-a)) (by simpa using haβ) (by simpa using ha),
    fun h U hU hβU ↦ ?_⟩
  obtain ⟨_, ⟨s, rfl⟩, hβs, hsU⟩ :=
    isTopologicalBasis_range_basicOpen.exists_subset_of_mem_open hβU hU
  exact hsU (mem_basicOpen_iff.mpr fun f hf hn ↦ mem_basicOpen_iff.mp hβs f hf (h hn))

/-- The Harrison topology on `Sper A` is Kolmogorov (`T0Space`). -/
instance instT0Space : T0Space (Sper A) :=
  ⟨OrderEmbedding.ofMapLEIff nhds (fun {_ _} ↦ specializes_iff_le) |>.inj'⟩

/-- Characteristic Boolean indicator `Sper A → (A → Bool)`. -/
@[expose] noncomputable def charMap (α : Sper A) (a : A) : Bool := by classical exact decide (a ∈ α)

/-- `charMap α a = true ↔ a ∈ α`. -/
@[simp] theorem charMap_eq_true_iff {α : Sper A} {a : A} : charMap α a = true ↔ a ∈ α := by
  classical simp [charMap]

/-- `charMap α a = false ↔ a ∉ α`. -/
@[simp] theorem charMap_eq_false_iff {α : Sper A} {a : A} : charMap α a = false ↔ a ∉ α := by
  classical simp [charMap]

/-- Injectivity of `charMap`. -/
theorem charMap_injective : Function.Injective (charMap (A := A)) := fun _ _ h ↦
  SetLike.ext' <| Set.ext fun a ↦ by simpa [charMap] using congrFun h a
end SperBasic

/-- Constructible (patch) topology on `Sper A`. -/
@[expose, instance_reducible]
noncomputable def constructibleTopology (A : Type u) [CommRing A] : TopologicalSpace (Sper A) :=
  TopologicalSpace.induced (charMap (A := A)) inferInstance

section SperConstructible

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

/-- Closedness of the image of `Sper A` inside the Stone space `A → Bool`. -/
theorem isClosed_range_charMap : IsClosed (Set.range (charMap (A := A))) := by
  let cyl (r : A) (b : Bool) : Set (A → Bool) := {c | c r = b}
  have hc (r : A) (b : Bool) : IsClosed (cyl r b) :=
    isClosed_singleton.preimage (continuous_apply r)
  have heq : Set.range (charMap (A := A)) = cyl 0 true ∩ cyl 1 true ∩ cyl (-1) false ∩
      (⋂ a, ⋂ b, cyl a false ∪ cyl b false ∪ cyl (a + b) true) ∩
      (⋂ a, ⋂ b, cyl a false ∪ cyl b false ∪ cyl (a * b) true) ∩
      (⋂ a, cyl a true ∪ cyl (-a) true) ∩
      (⋂ a, ⋂ b, cyl (-(a * b)) false ∪ cyl a true ∪ cyl b true) := by
    ext c; simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_ofPred_eq, cyl, Bool.eq_false_iff, ne_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨α, rfl⟩
      refine ⟨⟨⟨⟨⟨⟨by simp, by simp⟩, by simp⟩, fun a b ↦ ?_⟩, fun a b ↦ ?_⟩,
        fun a ↦ (α.mem_or_neg_mem a).imp charMap_eq_true_iff.mpr charMap_eq_true_iff.mpr⟩,
        fun a b ↦ ?_⟩
      · by_cases ha : a ∈ α <;> by_cases hb : b ∈ α <;> simp [ha, hb, add_mem]
      · by_cases ha : a ∈ α <;> by_cases hb : b ∈ α <;> simp [ha, hb, mul_mem]
      · by_cases hab : -(a * b) ∈ α
        · exact (α.mem_or_mem_of_neg_mul_mem hab).imp
            (fun ha ↦ Or.inr (charMap_eq_true_iff.mpr ha)) charMap_eq_true_iff.mpr
        · exact Or.inl (Or.inl (by simpa using hab))
    · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, hn1⟩, hadd⟩, hmul⟩, hspan⟩, hord⟩
      let P : Subsemiring A :=
        { carrier := {a : A | c a = true}, zero_mem' := h0, one_mem' := h1
          add_mem' := fun {a b} ha hb ↦ (hadd a b).resolve_left (·.elim (· ha) (· hb))
          mul_mem' := fun {a b} ha hb ↦ (hmul a b).resolve_left (·.elim (· ha) (· hb)) }
      have hpre : P.IsPreordering := ⟨by
        rintro _ ⟨y, rfl⟩
        exact (hspan y).elim (fun h ↦ P.mul_mem h h) fun h ↦ by
          simpa [P, neg_mul, mul_neg] using P.mul_mem h h, hn1⟩
      refine ⟨⟨P, hpre.isOrdering_iff.mpr fun a b hab ↦
        (hord a b).elim (·.elim (fun h' ↦ absurd hab h') Or.inl) Or.inr⟩,
        funext fun a ↦ by by_cases ha : c a = true <;> simp [ha, P]⟩
  rw [heq]; refine ((((((hc 0 true).inter (hc 1 true)).inter (hc (-1) false)).inter ?_).inter
    ?_).inter (isClosed_iInter fun a ↦ (hc a true).union (hc (-a) true))).inter ?_ <;>
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ((hc _ _).union (hc _ _)).union (hc _ _)

/-- Closed embedding of `(Sper A, constructibleTopology A)` into `A → Bool`. -/
theorem isClosedEmbedding_charMap :
    @Topology.IsClosedEmbedding (Sper A) (A → Bool) (constructibleTopology A) inferInstance
      charMap :=
  let _ := constructibleTopology A
  { eq_induced := rfl, injective := charMap_injective, isClosed_range := isClosed_range_charMap }

/-- Compactness of the constructible topology on `Sper A`. -/
theorem compactSpace_constructible : @CompactSpace (Sper A) (constructibleTopology A) :=
  let _ := constructibleTopology A
  ⟨by rw [← Set.preimage_univ (f := charMap (A := A))]
      exact isClosedEmbedding_charMap.isCompact_preimage isCompact_univ⟩

/-- Hausdorffness of the constructible topology on `Sper A`. -/
theorem t2Space_constructible : @T2Space (Sper A) (constructibleTopology A) :=
  let _ := constructibleTopology A; isClosedEmbedding_charMap.isEmbedding.t2Space

/-- Every `posLocus f` is clopen in `constructibleTopology A`. -/
theorem isClopen_constructible_posLocus (f : A) :
    @IsClopen (Sper A) (constructibleTopology A) (posLocus f) :=
  let _ := constructibleTopology A
  have hc : Continuous (fun α : Sper A ↦ charMap α (-f)) :=
    (continuous_apply (-f)).comp (@continuous_induced_dom (Sper A) (A → Bool) charMap inferInstance)
  by rw [show posLocus f = (fun α : Sper A ↦ charMap α (-f)) ⁻¹' {false} from by ext α; simp]
     exact ⟨(isClosed_discrete _).preimage hc, (isOpen_discrete _).preimage hc⟩

/-- `Sper A` equipped with the Harrison topology is a `SpectralSpace`. -/
instance instSpectralSpace : SpectralSpace (Sper A) :=
  TauCeti.spectralSpace_of_isClopen_generateFrom rfl compactSpace_constructible
    (by rintro _ ⟨f, rfl⟩; exact isClopen_constructible_posLocus f)

/-- Every basic Harrison open `basicOpen s` is quasi-compact. -/
theorem isCompact_basicOpen (s : Finset A) : IsCompact (basicOpen s) := by
  rw [show basicOpen s = ⋂₀ (posLocus '' (s : Set A)) from by ext α; simp [mem_basicOpen_iff]]
  exact TauCeti.isCompact_sInter_of_isClopen_generateFrom (t := instTopologicalSpace) rfl
    compactSpace_constructible (by rintro _ ⟨f, rfl⟩; exact isClopen_constructible_posLocus f)
    (by rintro _ ⟨f, _, rfl⟩; exact ⟨f, rfl⟩)

/-- Every `posLocus f` is quasi-compact. -/
theorem isCompact_posLocus (f : A) : IsCompact (posLocus f) :=
  TauCeti.isCompact_of_isClopen_generateFrom (t := instTopologicalSpace) rfl
    compactSpace_constructible (by rintro _ ⟨g, rfl⟩; exact isClopen_constructible_posLocus g)
    ⟨f, rfl⟩

/-- Compact opens in `Sper A` are precisely finite unions of `basicOpen`s. -/
theorem isCompact_open_iff_finite_union_basicOpen {U : Set (Sper A)} (hU : IsOpen U) :
    IsCompact U ↔ ∃ I : Finset (Finset A), U = ⋃ s ∈ I, basicOpen s := by
  refine ⟨fun hcomp ↦ ?_, fun ⟨I, hIU⟩ ↦ hIU ▸ I.isCompact_biUnion fun s _ ↦ isCompact_basicOpen s⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun s : {s : Finset A // basicOpen s ⊆ U} ↦ basicOpen s.1) (fun s ↦ isOpen_basicOpen s.1)
    fun _ hαU ↦ let ⟨_, ⟨s, rfl⟩, hαs, hsU⟩ :=
      isTopologicalBasis_range_basicOpen.exists_subset_of_mem_open hαU hU
      Set.mem_iUnion.mpr ⟨⟨s, hsU⟩, hαs⟩
  classical
  refine ⟨t.image Subtype.val, Set.Subset.antisymm (fun _ hαU ↦ ?_) fun _ hαI ↦ ?_⟩
  · obtain ⟨s, hst, hαs⟩ := Set.mem_iUnion₂.mp (ht hαU)
    exact Set.mem_iUnion₂.mpr ⟨s.1, Finset.mem_image_of_mem _ hst, hαs⟩
  · obtain ⟨_, hsI, hαs⟩ := Set.mem_iUnion₂.mp hαI
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hsI; exact s'.2 hαs

/-- Contravariant functoriality `Sper.comap`. -/
@[expose] def comap (φ : A →+* B) (β : Sper B) : Sper A :=
  ⟨β.asSubsemiring.comap φ, β.isOrdering.comap φ⟩

/-- Membership in `comap φ β`. -/
@[simp] theorem mem_comap_iff {φ : A →+* B} {β : Sper B} {a : A} :
    a ∈ comap φ β ↔ φ a ∈ β := Iff.rfl

/-- Preimage of `posLocus` under `comap`. -/
@[simp] theorem preimage_comap_posLocus (φ : A →+* B) (f : A) :
    comap φ ⁻¹' posLocus f = posLocus (φ f) := by ext β; simp

/-- Preimage of `basicOpen` under `comap`. -/
theorem preimage_comap_basicOpen [DecidableEq B] (φ : A →+* B) (s : Finset A) :
    comap φ ⁻¹' basicOpen s = basicOpen (s.image φ) := by ext β; simp [mem_basicOpen_iff]

/-- Continuity of `Sper.comap`. -/
@[continuity, fun_prop] theorem continuous_comap (φ : A →+* B) : Continuous (comap φ) :=
  continuous_generateFrom_iff.mpr fun _ ⟨f, h⟩ ↦
    (h ▸ preimage_comap_posLocus φ f).symm ▸ isOpen_posLocus (φ f)

/-- Real spectrum point induced by a homomorphism into a linearly ordered ring. -/
@[expose] def ofRingHom {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (φ : A →+* F) : Sper A :=
  comap φ ⟨Subsemiring.nonneg F, by
    have hspan : (Subsemiring.nonneg F).IsSpanning :=
      Subsemiring.isSpanning_def.mpr fun a ↦ (le_total 0 a).imp id neg_nonneg.mpr
    exact Subsemiring.IsOrdering.of_isPrime_supportIdeal hspan (by
      rw [show (Subsemiring.nonneg F).supportIdeal hspan = ⊥ from by
        ext a; simp only [Subsemiring.mem_supportIdeal, Subsemiring.mem_support,
          Subsemiring.mem_nonneg, neg_nonneg, Ideal.mem_bot]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by simp [h]⟩]; exact Ideal.isPrime_bot)⟩

/-- Membership in `ofRingHom φ`. -/
@[simp] theorem mem_ofRingHom_iff {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {φ : A →+* F} {a : A} : a ∈ ofRingHom φ ↔ 0 ≤ φ a := Iff.rfl
end SperConstructible
end Sper

/-- Equivalence between `Sper.constructibleTopology A` and Mathlib's constructible topology. -/
theorem realSpectrum_constructibleTopology_eq (A : Type u) [CommRing A] :
    Sper.constructibleTopology A = _root_.constructibleTopology (Sper A) := by
  have hchar_cont : @Continuous (Sper A) (A → Bool)
      (_root_.constructibleTopology (Sper A)) inferInstance Sper.charMap := by
    refine @continuous_pi (Sper A) A (fun _ ↦ Bool) (_root_.constructibleTopology (Sper A))
      inferInstance Sper.charMap fun a ↦
        (@continuous_discrete_rng Bool (Sper A) (_root_.constructibleTopology (Sper A))
          inferInstance inferInstance (fun α ↦ Sper.charMap α a)).mpr fun b ↦ ?_
    cases b with
    | false =>
      rw [show (fun α : Sper A ↦ Sper.charMap α a) ⁻¹' {false} =
        Sper.posLocus (-a) from by ext; simp]
      exact (Sper.isCompact_posLocus _).isOpen_constructibleTopology_of_isOpen
        (Sper.isOpen_posLocus _)
    | true =>
      rw [show (fun α : Sper A ↦ Sper.charMap α a) ⁻¹' {true} =
        (Sper.posLocus (-a))ᶜ from by ext; simp]
      exact ((Sper.isCompact_posLocus _).isClosed_constructibleTopology_of_isOpen
        (Sper.isOpen_posLocus _)).isOpen_compl
  have hle : _root_.constructibleTopology (Sper A) ≤ Sper.constructibleTopology A :=
    (@continuous_id_iff_le (Sper A) (_root_.constructibleTopology (Sper A))
      (Sper.constructibleTopology A)).mp
      ((@continuous_induced_rng (Sper A) (A → Bool) (Sper A) Sper.charMap id inferInstance
        (_root_.constructibleTopology (Sper A))).mpr hchar_cont)
  refine le_antisymm (fun S hS ↦ ?_) hle
  have hSc1 := @IsClosed.isCompact (Sper A) (_root_.constructibleTopology (Sper A)) Sᶜ
    (TauCeti.compactSpace_constructibleTopology (Sper A))
    ((@isClosed_compl_iff (Sper A) (_root_.constructibleTopology (Sper A)) S).mpr hS)
  have hSc2 : @IsCompact (Sper A) (Sper.constructibleTopology A) (id '' Sᶜ) :=
    @IsCompact.image (Sper A) (Sper A) (_root_.constructibleTopology (Sper A))
      (Sper.constructibleTopology A) Sᶜ id hSc1 (continuous_id_iff_le.mpr hle)
  exact (@isClosed_compl_iff (Sper A) (Sper.constructibleTopology A) S).mp
    (@IsCompact.isClosed (Sper A) (Sper.constructibleTopology A) Sper.t2Space_constructible _
      (by simpa using hSc2))

/-- Functorial pullback `Sper.comap φ` is a spectral map. -/
theorem realSpectrum_isSpectralMap_comap {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (φ : A →+* B) : IsSpectralMap (Sper.comap φ) := by
  classical
  refine ⟨Sper.continuous_comap φ, fun U hUo hUc ↦ ?_⟩
  obtain ⟨I, hIU⟩ := (Sper.isCompact_open_iff_finite_union_basicOpen hUo).mp hUc
  rw [hIU, Set.preimage_iUnion₂]
  exact I.isCompact_biUnion fun s _ ↦ by
    rw [Sper.preimage_comap_basicOpen]; exact Sper.isCompact_basicOpen (s.image φ)

/-- Support map `Sper.support : Sper A → PrimeSpectrum A` is a spectral map. -/
theorem realSpectrum_isSpectralMap_support (A : Type u) [CommRing A] :
    IsSpectralMap (Sper.support (A := A)) := by
  refine ⟨Sper.continuous_support, fun U hUo hUc ↦ ?_⟩
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover
    (fun r : {r : A // (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) ⊆ U} ↦
      (PrimeSpectrum.basicOpen r.1 : Set (PrimeSpectrum A)))
    (fun _ ↦ PrimeSpectrum.isOpen_basicOpen) fun p hp ↦
      let ⟨_, ⟨r, rfl⟩, hpr, hrU⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hUo
      Set.mem_iUnion.mpr ⟨⟨r, hrU⟩, hpr⟩
  rw [show U = ⋃ r ∈ t, (PrimeSpectrum.basicOpen r.1 : Set (PrimeSpectrum A)) from
    Set.Subset.antisymm ht fun p hp ↦
      let ⟨r, _, hpr⟩ := Set.mem_iUnion₂.mp hp; r.2 hpr, Set.preimage_iUnion₂]
  exact t.isCompact_biUnion fun r _ ↦ by
    rw [Sper.support_preimage_basicOpen]; exact Sper.isCompact_posLocus (r.1 ^ 2)

/-- **Hochster Spectrality of Coste–Roy's Real Spectrum**.
See also `realSpectrum_isSpectralMap_comap` for spectrality of the pullback map `Sper.comap`. -/
theorem realSpectrum_constructibleHarrison_spectral (A : Type u) [CommRing A] :
    SpectralSpace (Sper A) ∧ (∀ f : A, IsOpen (Sper.posLocus f) ∧ IsCompact (Sper.posLocus f)) ∧
      (∀ s : Finset A, IsOpen (Sper.basicOpen s) ∧ IsCompact (Sper.basicOpen s)) ∧
      Sper.constructibleTopology A = _root_.constructibleTopology (Sper A) ∧
      (@CompactSpace (Sper A) (Sper.constructibleTopology A) ∧
        @T2Space (Sper A) (Sper.constructibleTopology A)) ∧ IsSpectralMap (Sper.support (A := A)) :=
  ⟨Sper.instSpectralSpace, fun f ↦ ⟨Sper.isOpen_posLocus f, Sper.isCompact_posLocus f⟩,
    fun s ↦ ⟨Sper.isOpen_basicOpen s, Sper.isCompact_basicOpen s⟩,
    realSpectrum_constructibleTopology_eq A,
    ⟨Sper.compactSpace_constructible, Sper.t2Space_constructible⟩,
    realSpectrum_isSpectralMap_support A⟩
end RealSpectrumSpectral

/-! ### Section 3: Abstract and Semialgebraic Krivine–Stengle Positivstellensätze -/

section KrivineStengle

/-- **Abstract Krivine–Stengle Positivstellensatz** over an arbitrary commutative ring `A`. -/
theorem krivineStengle_abstractPositivstellensatz {A : Type u} [CommRing A]
    {T : Subsemiring A} (hT : Subsemiring.sumSq A ≤ T) (f : A) :
    (Sper.nonnegLocus (T : Set A) = ∅ ↔ (-1 : A) ∈ T) ∧
      ((∀ α ∈ Sper.nonnegLocus (T : Set A), f ∈ α.supportIdeal) ↔ ∃ k : ℕ, -(f ^ (2 * k)) ∈ T) ∧
      ((∀ α ∈ Sper.nonnegLocus (T : Set A), α ∈ Sper.posLocus f) ↔
        ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₂ * f = 1 + t₁) ∧
      ((∀ α ∈ Sper.nonnegLocus (T : Set A), f ∈ α) ↔
        ∃ k : ℕ, ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₂ * f = f ^ (2 * k) + t₁) :=
  ⟨by rw [← Subsemiring.forall_not_isOrdering_iff_neg_one_mem hT, Set.eq_empty_iff_forall_notMem]
      exact ⟨fun h P hTP hP ↦ h ⟨P, hP⟩ hTP, fun h ⟨P, hP⟩ hTP ↦ h P hTP hP⟩,
   by rw [← Subsemiring.forall_mem_supportIdeal_iff_exists_neg_even_pow_mem hT f]
      exact ⟨fun h P hP hTP ↦ h ⟨P, hP⟩ hTP, fun h ⟨P, hP⟩ hTP ↦ h P hP hTP⟩,
   by rw [← Subsemiring.forall_mem_and_notMem_supportIdeal_iff hT f]
      exact ⟨fun h P hP hTP ↦ Sper.mem_posLocus_iff_mem_and_notMem_supportIdeal.mp (h ⟨P, hP⟩ hTP),
        fun h ⟨P, hP⟩ hTP ↦ Sper.mem_posLocus_iff_mem_and_notMem_supportIdeal.mpr (h P hP hTP)⟩,
   by rw [← Subsemiring.forall_mem_of_isOrdering_iff hT f]
      exact ⟨fun h P hP hTP ↦ h ⟨P, hP⟩ hTP, fun h ⟨P, hP⟩ hTP ↦ h P hP hTP⟩⟩

section ArtinLang

open TauCeti TauCeti.SignDetermination

private lemma exists_eval_sign_eq_iff_tarskiQuery {K J : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Fintype J] [DecidableEq J]
    (Q : J → K[X]) (τ : J → SignType) :
    (∃ t : K, ∀ j : J, SignType.sign ((Q j).eval t) = τ j) ↔
      0 < (fullInverse J *ᵥ fun e ↦ (tarskiQuery (sampleProduct Q) (∏ j, Q j ^ (e j).val) : ℚ)) τ ∨
        0 < (fullInverse J *ᵥ fun e ↦
          (tarskiQuery (sampleProduct Q).derivative (∏ j, Q j ^ (e j).val) : ℚ)) τ ∨
        (∀ j : J, SignType.sign (Q j).leadingCoeff = τ j) ∨
        (∀ j : J, SignType.sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = τ j) := by
  classical
  have hmem (j : J) : Q j ∈ (Finset.univ : Finset J).toList.map Q :=
    List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
  constructor
  · rintro ⟨x, hx⟩; obtain ⟨y, hy, hsign⟩ := exists_mem_signSamples_sign_eq Q x
    have hyτ (j : J) : SignType.sign ((Q j).eval y) = τ j := (hsign j).trans (hx j)
    rcases (mem_signSamples (sampleProduct Q) y).mp hy with hr | hdr | hbot | htop
    · left; rw [fullInverse_mulVec_tarskiQuery]; dsimp only
      rw [Nat.cast_pos, Finset.signCount_pos]; exact ⟨y, hr, hyτ⟩
    · right; left; rw [fullInverse_mulVec_tarskiQuery]; dsimp only
      rw [Nat.cast_pos, Finset.signCount_pos]; exact ⟨y, hdr, hyτ⟩
    · right; right; right
      obtain ⟨B, hB⟩ := List.exists_signs_atBot ((Finset.univ : Finset J).toList.map Q)
      let z : K := min y B - 1
      refine fun j ↦ (hB _ (hmem j) z (by dsimp [z]; linarith [min_le_right y B])).symm.trans
        ((?_ : SignType.sign ((Q j).eval z) = SignType.sign ((Q j).eval y)).trans (hyτ j))
      by_cases hj : Q j = 0; · simp [hj]
      · refine (Q j).sign_eval_const (by dsimp [z]; linarith [min_le_left y B]) fun w hw hw0 ↦ ?_
        have hroot := eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q hj) hw0
        have := Finset.single_le_sum (fun r _ ↦ abs_nonneg r)
          (Multiset.mem_toFinset.mpr ((mem_roots (sampleProduct_ne_zero Q)).mpr hroot))
        rw [hbot] at *; linarith [neg_abs_le w, this, hw.2]
    · right; right; left
      obtain ⟨B, hB⟩ := List.exists_signs_atTop ((Finset.univ : Finset J).toList.map Q)
      let z : K := max y B + 1
      refine fun j ↦ (hB _ (hmem j) z (by dsimp [z]; linarith [le_max_right y B])).symm.trans
        ((?_ : SignType.sign ((Q j).eval z) = SignType.sign ((Q j).eval y)).trans (hyτ j))
      by_cases hj : Q j = 0; · simp [hj]
      · refine ((Q j).sign_eval_const
          (by dsimp [z]; linarith [le_max_left y B]) fun w hw hw0 ↦ ?_).symm
        have hroot := eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q hj) hw0
        have := Finset.single_le_sum (fun r _ ↦ abs_nonneg r)
          (Multiset.mem_toFinset.mpr ((mem_roots (sampleProduct_ne_zero Q)).mpr hroot))
        rw [htop] at *; linarith [le_abs_self w, this, hw.1]
  · rintro (hq | hdq | htop | hbot)
    · rw [fullInverse_mulVec_tarskiQuery, Nat.cast_pos, Finset.signCount_pos] at hq
      exact let ⟨t, _, ht⟩ := hq; ⟨t, ht⟩
    · rw [fullInverse_mulVec_tarskiQuery, Nat.cast_pos, Finset.signCount_pos] at hdq
      exact let ⟨t, _, ht⟩ := hdq; ⟨t, ht⟩
    · obtain ⟨B, hB⟩ := List.exists_signs_atTop ((Finset.univ : Finset J).toList.map Q)
      exact ⟨B + 1, fun j ↦ (hB _ (hmem j) (B + 1) (lt_add_one B)).trans (htop j)⟩
    · obtain ⟨B, hB⟩ := List.exists_signs_atBot ((Finset.univ : Finset J).toList.map Q)
      exact ⟨B - 1, fun j ↦ (hB _ (hmem j) (B - 1) (sub_one_lt B)).trans (hbot j)⟩

private def EqOnSign {A K₁ K₂ : Type*} [CommRing A] [Field K₁] [LinearOrder K₁]
    [Field K₂] [LinearOrder K₂] (S : Finset A) (ψ₁ : A →+* K₁) (ψ₂ : A →+* K₂) : Prop :=
  ∀ a ∈ S, SignType.sign (ψ₁ a) = SignType.sign (ψ₂ a)

private noncomputable def polySupp {A : Type*} [CommRing A] (P : A[X]) : Finset A := by
  classical exact (Finset.range (P.natDegree + 1)).image P.coeff

private lemma poly_map_eq_zero_iff {A K : Type*} [CommRing A] [CommRing K]
    (P : A[X]) (ψ : A →+* K) :
    P.map ψ = 0 ↔ ∀ i ∈ Finset.range (P.natDegree + 1), ψ (P.coeff i) = 0 := by
  refine ⟨fun h i _ ↦ by simpa [Polynomial.coeff_map] using congrArg (·.coeff i) h, fun h ↦ ?_⟩
  apply AddMonoidAlgebra.ext; ext i; by_cases hi : i < P.natDegree + 1
  · simpa [Polynomial.coeff_map] using h i (Finset.mem_range.mpr hi)
  · simp [Polynomial.coeff_map,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]

private lemma map_eq_zero_iff_of_eqOnSign {A K₁ K₂ : Type*} [CommRing A] [Field K₁]
    [LinearOrder K₁] [Field K₂] [LinearOrder K₂] {P : A[X]} {ψ₁ : A →+* K₁} {ψ₂ : A →+* K₂}
    (hS : EqOnSign (polySupp P) ψ₁ ψ₂) : P.map ψ₁ = 0 ↔ P.map ψ₂ = 0 := by
  classical
  rw [poly_map_eq_zero_iff, poly_map_eq_zero_iff]; refine forall₂_congr fun i hi ↦ ?_
  rw [← sign_eq_zero_iff (a := ψ₁ (P.coeff i)), hS _ (Finset.mem_image_of_mem _ hi),
    sign_eq_zero_iff]

private lemma natDegree_map_eq_of_eqOnSign {A K₁ K₂ : Type*} [CommRing A] [Field K₁]
    [LinearOrder K₁] [Field K₂] [LinearOrder K₂] {P : A[X]} {ψ₁ : A →+* K₁} {ψ₂ : A →+* K₂}
    (hS : EqOnSign (polySupp P) ψ₁ ψ₂) : (P.map ψ₁).natDegree = (P.map ψ₂).natDegree := by
  classical
  have hle (k : ℕ) : (P.map ψ₁).natDegree ≤ k ↔ (P.map ψ₂).natDegree ≤ k := by
    simp only [Polynomial.natDegree_le_iff_coeff_eq_zero]
    refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
    by_cases hi : i < P.natDegree + 1
    · have hs := hS (P.coeff i) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
      simp only [Polynomial.coeff_map]
      rw [← sign_eq_zero_iff (a := ψ₁ (P.coeff i)), hs, sign_eq_zero_iff]
    · simp [Polynomial.coeff_map,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

private lemma leading_sign_eq_of_eqOnSign {A K₁ K₂ : Type*} [CommRing A] [Field K₁]
    [LinearOrder K₁] [IsStrictOrderedRing K₁] [Field K₂] [LinearOrder K₂] [IsStrictOrderedRing K₂]
    {P : A[X]} {ψ₁ : A →+* K₁} {ψ₂ : A →+* K₂} (hS : EqOnSign (polySupp P) ψ₁ ψ₂) :
    SignType.sign (P.map ψ₁).leadingCoeff = SignType.sign (P.map ψ₂).leadingCoeff ∧
      SignType.sign ((P.map ψ₁).leadingCoeff * (-1) ^ (P.map ψ₁).natDegree) =
        SignType.sign ((P.map ψ₂).leadingCoeff * (-1) ^ (P.map ψ₂).natDegree) := by
  classical
  have hdeg := natDegree_map_eq_of_eqOnSign hS
  have hlead : SignType.sign (P.map ψ₁).leadingCoeff = SignType.sign (P.map ψ₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, ← hdeg, Polynomial.coeff_map,
      Polynomial.coeff_map]
    exact hS _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le natDegree_map_le)))
  refine ⟨hlead, ?_⟩; rw [← hdeg, sign_mul, sign_mul, hlead]; congr 1
  rcases Nat.even_or_odd (P.map ψ₁).natDegree with h | h <;> simp [h.neg_one_pow]

private noncomputable def tarskiSupp {A : Type*} [CommRing A] (P Q : A[X]) : Finset A := by
  classical
  exact polySupp P ∪ (Finset.range (P.natDegree + 1)).biUnion fun d ↦
    let Rd := P.reductum (d + 1); let a₀ := Rd.leadingCoeff; let M := Rd.integralNormalization
    let H := (M.derivative * (Polynomial.C (a₀ ^ Q.natDegree) * Q.scaleRoots a₀)) %ₘ M
    polySupp H ∪ (Finset.range (H.natDegree + 1)).biUnion fun e ↦
      (Finset.range (M.natDegree + 1)).image
        (Polynomial.signedPsc M (H.reductum (e + 1)) M.natDegree e)

private lemma tarskiQuery_map_normalize {A K : Type*} [CommRing A] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (P Q : A[X]) (ψ : A →+* K) (d : ℕ)
    (hx : P.map ψ ≠ 0) (hd : (P.map ψ).natDegree = d) :
    let Rd := P.reductum (d + 1); let M := Rd.integralNormalization
    let N := Polynomial.C (Rd.leadingCoeff ^ Q.natDegree) * Q.scaleRoots Rd.leadingCoeff
    tarskiQuery (P.map ψ) (Q.map ψ) = tarskiQuery (M.map ψ) (N.map ψ) := by
  intro Rd M N
  have hmap : Rd.map ψ = P.map ψ := by dsimp [Rd]; rw [← hd, map_reductum_natDegree_map_add_one]
  have hdeg : (Rd.map ψ).natDegree = Rd.natDegree := by
    have h := natDegree_reductum_natDegree_map_add_one ψ P; rw [hd] at h; rw [h, hmap, hd]
  have hlc : (P.map ψ).leadingCoeff = ψ Rd.leadingCoeff := by
    simp only [← hmap, leadingCoeff, Polynomial.coeff_map, hdeg]
  have ha : ψ Rd.leadingCoeff ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr hx
  rw [← integralNormalization_map _ _ ha, hmap, tarskiQuery_integralNormalization fun z _ ↦ ?_]
  rw [hlc, Polynomial.eval_map, sign_eval₂_C_pow_mul_scaleRoots _ _ ha, Polynomial.eval_map]

private lemma tarskiQuery_map_pmv {A K : Type*} [CommRing A] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (M N H : A[X]) (ψ : A →+* K) (e : ℕ)
    (hM_monic : M.Monic) (hH_def : H = (M.derivative * N) %ₘ M) (he : (H.map ψ).natDegree = e) :
    tarskiQuery (M.map ψ) (N.map ψ) = (((List.range (M.natDegree + 1)).reverse.map
      (Polynomial.signedPsc M (H.reductum (e + 1)) M.natDegree e)).map
        ψ).permanencesMinusVariations := by
  have hH : H.map ψ = ((M.map ψ).derivative * N.map ψ) % M.map ψ := by
    rw [hH_def, map_modByMonic _ hM_monic, modByMonic_eq_mod _ (hM_monic.map ψ),
      Polynomial.map_mul, derivative_map]
  rw [tarskiQuery_eq_permanencesMinusVariations_signedPsc, hM_monic.natDegree_map, ← hH, he]
  have hred := map_reductum_natDegree_map_add_one ψ H; rw [he] at hred; rw [← hred]
  rw [show Polynomial.signedPsc (M.map ψ) ((H.reductum (e + 1)).map ψ) M.natDegree e =
    fun j ↦ ψ (Polynomial.signedPsc M (H.reductum (e + 1)) M.natDegree e j) from
      _root_.funext fun _ ↦ signedPsc_map_map _ _ _ _ _ _, List.map_map]; rfl

private lemma tarskiQuery_map_eq_of_eqOnSign {A K₁ K₂ : Type*} [CommRing A] [Field K₁]
    [LinearOrder K₁] [IsStrictOrderedRing K₁] [IsRealClosed K₁] [Field K₂] [LinearOrder K₂]
    [IsStrictOrderedRing K₂] [IsRealClosed K₂] (P Q : A[X]) {ψ₁ : A →+* K₁} {ψ₂ : A →+* K₂}
    (hS : EqOnSign (tarskiSupp P Q) ψ₁ ψ₂) :
    tarskiQuery (P.map ψ₁) (Q.map ψ₁) = tarskiQuery (P.map ψ₂) (Q.map ψ₂) := by
  classical
  have hS_P : EqOnSign (polySupp P) ψ₁ ψ₂ := fun a ha ↦ hS a (Finset.mem_union_left _ ha)
  by_cases hx1 : P.map ψ₁ = 0
  · rw [hx1, (map_eq_zero_iff_of_eqOnSign hS_P).mp hx1, tarskiQuery_zero_left,
      tarskiQuery_zero_left]
  · have hx2 : P.map ψ₂ ≠ 0 := mt (map_eq_zero_iff_of_eqOnSign hS_P).mpr hx1
    set d := (P.map ψ₁).natDegree
    have hd₂ : (P.map ψ₂).natDegree = d := (natDegree_map_eq_of_eqOnSign hS_P).symm
    let Rd := P.reductum (d + 1); let M := Rd.integralNormalization
    let N := Polynomial.C (Rd.leadingCoeff ^ Q.natDegree) * Q.scaleRoots Rd.leadingCoeff
    let H := (M.derivative * N) %ₘ M
    have hmap₁ : Rd.map ψ₁ = P.map ψ₁ := by
      dsimp [Rd, d]; exact map_reductum_natDegree_map_add_one ψ₁ P
    have hM_monic : M.Monic :=
      monic_integralNormalization fun h0 ↦ hx1 (by rw [← hmap₁, h0, Polynomial.map_zero])
    have hS_d : EqOnSign (polySupp H ∪ (Finset.range (H.natDegree + 1)).biUnion fun e ↦
        (Finset.range (M.natDegree + 1)).image
          (Polynomial.signedPsc M (H.reductum (e + 1)) M.natDegree e)) ψ₁ ψ₂ := fun a ha ↦
      hS a (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le natDegree_map_le), ha⟩))
    set e := (H.map ψ₁).natDegree
    have he₂ : (H.map ψ₂).natDegree = e :=
      (natDegree_map_eq_of_eqOnSign fun a ha ↦ hS_d a (Finset.mem_union_left _ ha)).symm
    let L : List A := (List.range (M.natDegree + 1)).reverse.map
      (Polynomial.signedPsc M (H.reductum (e + 1)) M.natDegree e)
    rw [tarskiQuery_map_normalize P Q ψ₁ d hx1 rfl, tarskiQuery_map_normalize P Q ψ₂ d hx2 hd₂,
      tarskiQuery_map_pmv M N H ψ₁ e hM_monic rfl rfl,
      tarskiQuery_map_pmv M N H ψ₂ e hM_monic rfl he₂]
    change (L.map ψ₁).permanencesMinusVariations = (L.map ψ₂).permanencesMinusVariations
    rw [← List.permanencesMinusVariations_map_sign (L.map ψ₁),
      ← List.permanencesMinusVariations_map_sign (L.map ψ₂)]
    congr 1; simp only [List.map_map, Function.comp_def]; refine List.map_congr_left fun j hj ↦ ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    exact hS_d _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_range.mpr (Nat.lt_succ_of_le natDegree_map_le),
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by simpa using hk))⟩))

private noncomputable def stepSupp {A : Type*} [CommRing A] {m : ℕ} (P : Fin m → A[X]) :
    Finset A := by
  classical exact (Finset.univ : Finset (Fin m)).biUnion (fun j ↦ polySupp (P j)) ∪
    ((Finset.univ : Finset (Finset (Fin m))).biUnion fun S ↦
      (Finset.univ : Finset (Fin m → Fin 3)).biUnion fun e ↦
        tarskiSupp (∏ j ∈ S, P j) (∏ j, P j ^ (e j).val) ∪
          tarskiSupp (∏ j ∈ S, P j).derivative (∏ j, P j ^ (e j).val))

private lemma exists_eval_sign_eq_iff_of_eqOnSign {A K₁ K₂ : Type*} [CommRing A] [Field K₁]
    [LinearOrder K₁] [IsStrictOrderedRing K₁] [IsRealClosed K₁] [Field K₂] [LinearOrder K₂]
    [IsStrictOrderedRing K₂] [IsRealClosed K₂] {m : ℕ} (P : Fin m → A[X]) (τ : Fin m → SignType)
    {ψ₁ : A →+* K₁} {ψ₂ : A →+* K₂} (hS : EqOnSign (stepSupp P) ψ₁ ψ₂) :
    (∃ t : K₁, ∀ j : Fin m, SignType.sign (((P j).map ψ₁).eval t) = τ j) ↔
      (∃ t : K₂, ∀ j : Fin m, SignType.sign (((P j).map ψ₂).eval t) = τ j) := by
  classical
  have hP (j : Fin m) : EqOnSign (polySupp (P j)) ψ₁ ψ₂ := fun a ha ↦
    hS a (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩))
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ (P j).map ψ₁ ≠ 0
  have hB₁ : sampleProduct (fun j ↦ (P j).map ψ₁) = (∏ j ∈ S, P j).map ψ₁ := by
    rw [sampleProduct_def, Polynomial.map_prod]
    exact Finset.prod_congr (by ext j; simp [S]) fun _ _ ↦ rfl
  have hB₂ : sampleProduct (fun j ↦ (P j).map ψ₂) = (∏ j ∈ S, P j).map ψ₂ := by
    rw [sampleProduct_def, Polynomial.map_prod]
    exact Finset.prod_congr (by ext j; simp [S, (map_eq_zero_iff_of_eqOnSign (hP j)).not])
      fun _ _ ↦ rfl
  have hT (e : Fin m → Fin 3) :
      tarskiQuery (sampleProduct (fun j ↦ (P j).map ψ₁)) (∏ j, (P j).map ψ₁ ^ (e j).val) =
        tarskiQuery (sampleProduct (fun j ↦ (P j).map ψ₂)) (∏ j, (P j).map ψ₂ ^ (e j).val) ∧
      tarskiQuery (sampleProduct (fun j ↦ (P j).map ψ₁)).derivative
          (∏ j, (P j).map ψ₁ ^ (e j).val) =
        tarskiQuery (sampleProduct (fun j ↦ (P j).map ψ₂)).derivative
          (∏ j, (P j).map ψ₂ ^ (e j).val) := by
    have hm (a : A) (ha : a ∈ tarskiSupp (∏ j ∈ S, P j) (∏ j, P j ^ (e j).val) ∪
        tarskiSupp (∏ j ∈ S, P j).derivative (∏ j, P j ^ (e j).val)) : a ∈ stepSupp P :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, ha⟩⟩)
    exact ⟨by simp only [hB₁, hB₂, ← Polynomial.map_pow, ← Polynomial.map_prod]
              exact tarskiQuery_map_eq_of_eqOnSign _ _ fun a ha ↦
                hS a (hm a (Finset.mem_union_left _ ha)),
           by simp only [hB₁, hB₂, Polynomial.derivative_map, ← Polynomial.map_pow,
                ← Polynomial.map_prod]
              exact tarskiQuery_map_eq_of_eqOnSign _ _ fun a ha ↦
                hS a (hm a (Finset.mem_union_right _ ha))⟩
  rw [exists_eval_sign_eq_iff_tarskiQuery, exists_eval_sign_eq_iff_tarskiQuery]
  simp_rw [fun e ↦ (hT e).1, fun e ↦ (hT e).2, fun j ↦ (leading_sign_eq_of_eqOnSign (hP j)).1,
    fun j ↦ (leading_sign_eq_of_eqOnSign (hP j)).2]

private lemma eval_map_finSuccEquiv {R K : Type*} [CommRing R] [CommRing K] {n : ℕ}
    (α : R →+* K) (t : K) (y : Fin n → K) (q : MvPolynomial (Fin (n + 1)) R) :
    ((finSuccEquiv R n q).map (eval₂Hom α y)).eval t = eval₂ α (Fin.cons t y) q :=
  RingHom.congr_fun (show ((Polynomial.evalRingHom t).comp
      (Polynomial.mapRingHom (eval₂Hom α y))).comp (finSuccEquiv R n).toRingHom =
      eval₂Hom α (Fin.cons t y) by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [finSuccEquiv_apply]
    · intro i; cases i using Fin.cases <;> simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]) q

private theorem exists_sign_eval_fin_aux {R F : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [IsRealClosed F] (φ : R →+* F) :
    ∀ (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) R) (z : Fin n → F),
      ∃ x : Fin n → R,
        ∀ j : Fin m, SignType.sign (MvPolynomial.eval x (p j)) = SignType.sign (eval₂ φ z (p j))
  | 0, _, p, z => by
    refine ⟨Fin.elim0, fun j ↦ ?_⟩
    have hev : eval₂ φ z (p j) = φ (MvPolynomial.eval Fin.elim0 (p j)) := by
      induction p j using MvPolynomial.induction_on with
      | C c => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂] | mul_X _ i _ => exact i.elim0
    rw [hev]; set r := MvPolynomial.eval Fin.elim0 (p j); rcases lt_trichotomy r 0 with hr | hr | hr
    · rw [sign_neg hr, sign_neg (by simpa using φ.strictMono_of_isRealClosed hr)]
    · simp [hr]
    · rw [sign_pos hr, sign_pos (by simpa using φ.strictMono_of_isRealClosed hr)]
  | n + 1, m, p, z => by
    let P : Fin m → (MvPolynomial (Fin n) R)[X] := fun j ↦ finSuccEquiv R n (p j)
    let τ : Fin m → SignType := fun j ↦ SignType.sign (eval₂ φ z (p j))
    let S := stepSupp P; let eS := S.equivFin
    obtain ⟨x₀, hx₀⟩ := exists_sign_eval_fin_aux φ n S.card (fun k ↦ (eS.symm k).1) (Fin.tail z)
    have hEq : EqOnSign S (MvPolynomial.eval x₀) (eval₂Hom φ (Fin.tail z)) := fun a ha ↦ by
      simpa [coe_eval₂Hom] using hx₀ (eS ⟨a, ha⟩)
    obtain ⟨t₀, ht₀⟩ := (exists_eval_sign_eq_iff_of_eqOnSign P τ hEq).mpr
      ⟨z 0, fun j ↦ by dsimp [P, τ]; rw [eval_map_finSuccEquiv, Fin.cons_self_tail]⟩
    refine ⟨Fin.cons t₀ x₀, fun j ↦ ?_⟩
    have hevR := eval_map_finSuccEquiv (RingHom.id R) t₀ x₀ (p j)
    rw [MvPolynomial.eval₂_id, show eval₂Hom (RingHom.id R) x₀ = MvPolynomial.eval x₀ by
      apply MvPolynomial.ringHom_ext <;> simp] at hevR
    rw [← hevR]; exact ht₀ j

/-- **Artin–Lang Multivariate Sign Transfer** across real closed fields. -/
theorem exists_sign_eval_eq_of_isRealClosed {R : Type*} {F : Type*} {σ : Type*} {J : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    [Finite σ] [Finite J] (φ : R →+* F) (p : J → MvPolynomial σ R) (z : σ → F) :
    ∃ x : σ → R,
      ∀ j : J, SignType.sign (MvPolynomial.eval x (p j)) = SignType.sign (eval₂ φ z (p j)) := by
  cases nonempty_fintype σ; cases nonempty_fintype J
  let eσ := Fintype.equivFin σ; let eJ := Fintype.equivFin J
  obtain ⟨y, hy⟩ := exists_sign_eval_fin_aux φ (Fintype.card σ) (Fintype.card J)
    (fun k ↦ rename eσ (p (eJ.symm k))) (z ∘ eσ.symm)
  exact ⟨y ∘ eσ, fun j ↦ by
    simpa [Function.comp_def, Equiv.symm_apply_apply, eval_rename, eval₂_rename] using hy (eJ j)⟩

private lemma ringHom_eq_eval₂_comp_C {σ R F : Type*} [CommRing R] [CommRing F]
    (ψ : MvPolynomial σ R →+* F) (p : MvPolynomial σ R) :
    ψ p = eval₂ (ψ.comp C) (fun i ↦ ψ (X i)) p :=
  RingHom.congr_fun (show ψ = eval₂Hom (ψ.comp C) (fun i ↦ ψ (X i)) by
    apply MvPolynomial.ringHom_ext <;> simp) p
end ArtinLang

private lemma nonneg_of_isSumSq {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {s : R} (hs : IsSumSq s) : 0 ≤ s := by
  induction hs with | zero => rfl | sq_add _ _ ih => exact add_nonneg (mul_self_nonneg _) ih

private lemma eval_nonneg_of_isSumSq {R σ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {s : MvPolynomial σ R} (hs : IsSumSq s) (x : σ → R) : 0 ≤ MvPolynomial.eval x s :=
  nonneg_of_isSumSq (hs.map (MvPolynomial.eval x))

private lemma eval_nonneg_of_mem_preorderingClosure {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {G : Set (MvPolynomial σ R)} {t : MvPolynomial σ R}
    (ht : t ∈ Subsemiring.preorderingClosure G) {x : σ → R}
    (hx : ∀ g ∈ G, 0 ≤ MvPolynomial.eval x g) : 0 ≤ MvPolynomial.eval x t := by
  induction ht using Subsemiring.closure_induction with
  | mem _ hp => exact hp.elim (by rintro ⟨a, rfl⟩; simp [sq_nonneg]) (hx _)
  | zero => simp | one => simp
  | add _ _ _ _ ih1 ih2 => simpa [map_add] using add_nonneg ih1 ih2
  | mul _ _ _ _ ih1 ih2 => simpa [map_mul] using mul_nonneg ih1 ih2

private lemma eval_pos_of_mem_submonoid {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {U H : Set (MvPolynomial σ R)} {m : MvPolynomial σ R}
    (hm : m ∈ Submonoid.closure (U ∪ (fun h ↦ h ^ 2) '' H)) {x : σ → R}
    (hxU : ∀ u ∈ U, 0 < MvPolynomial.eval x u) (hxH : ∀ h ∈ H, MvPolynomial.eval x h ≠ 0) :
    0 < MvPolynomial.eval x m := by
  induction hm using Submonoid.closure_induction with
  | mem _ hp =>
    rcases hp with hpU | ⟨h, hh, rfl⟩
    · exact hxU _ hpU
    · simpa [map_pow] using pow_two_pos_of_ne_zero (hxH h hh)
  | one => simp | mul _ _ _ _ ih1 ih2 => simpa [map_mul] using mul_pos ih1 ih2

private lemma eval_zero_of_mem_ideal {R σ : Type*} [Field R]
    {E : Set (MvPolynomial σ R)} {e : MvPolynomial σ R} (he : e ∈ Ideal.span E) {x : σ → R}
    (hxE : ∀ e ∈ E, MvPolynomial.eval x e = 0) : MvPolynomial.eval x e = 0 := by
  induction he using Submodule.span_induction with
  | mem _ hp => exact hxE _ hp | zero => simp
  | add _ _ _ _ ih1 ih2 => simp [ih1, ih2] | smul _ _ _ ih => simp [smul_eq_mul, ih]

/-- **General Mixed Semialgebraic Stengle Positivstellensatz**. -/
theorem stengle_semialgebraic_empty_iff {R : Type u} {σ : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Finite σ]
    {G U H E : Set (MvPolynomial σ R)}
    (hG : G.Finite) (hU : U.Finite) (hH : H.Finite) (hE : E.Finite) :
    {x : σ → R | (∀ g ∈ G, 0 ≤ MvPolynomial.eval x g) ∧ (∀ u ∈ U, 0 < MvPolynomial.eval x u) ∧
        (∀ h ∈ H, MvPolynomial.eval x h ≠ 0) ∧ (∀ e ∈ E, MvPolynomial.eval x e = 0)} = ∅ ↔
      ∃ t ∈ Subsemiring.preorderingClosure (G ∪ U),
        ∃ m ∈ Submonoid.closure (U ∪ (fun h ↦ h ^ 2) '' H), ∃ e ∈ Ideal.span E, t + m + e = 0 := by
  classical
  let T₀ := Subsemiring.preorderingClosure (G ∪ U)
  let M := Submonoid.closure (U ∪ (fun h ↦ h ^ 2) '' H); let I₀ := Ideal.span E; constructor
  · intro hemp; by_contra! hnot
    let T : Subsemiring (MvPolynomial σ R) :=
      { carrier := {a | ∃ t ∈ T₀, ∃ e ∈ I₀, a = t + e}
        zero_mem' := ⟨0, T₀.zero_mem, 0, I₀.zero_mem, by simp⟩
        one_mem' := ⟨1, T₀.one_mem, 0, I₀.zero_mem, by simp⟩
        add_mem' := fun ⟨_, ht₁, _, he₁, ha⟩ ⟨_, ht₂, _, he₂, hb⟩ ↦
          ⟨_, T₀.add_mem ht₁ ht₂, _, I₀.add_mem he₁ he₂, by subst ha hb; ring⟩
        mul_mem' := fun ⟨t₁, ht₁, e₁, he₁, ha⟩ ⟨t₂, ht₂, e₂, he₂, hb⟩ ↦
          ⟨_, T₀.mul_mem ht₁ ht₂, t₁ * e₂ + e₁ * t₂ + e₁ * e₂, I₀.add_mem (I₀.add_mem
            (I₀.mul_mem_left _ he₂) (I₀.mul_mem_right _ he₁)) (I₀.mul_mem_left _ he₂),
            by subst ha hb; ring⟩ }
    have hT_sum : Subsemiring.sumSq (MvPolynomial σ R) ≤ T := fun s hs ↦
      ⟨s, Subsemiring.sumSq_le_preorderingClosure _ hs, 0, I₀.zero_mem, by simp⟩
    have hMT : (M : Set (MvPolynomial σ R)) ⊆ T := fun m hm ↦ ⟨m, by
      induction hm using Submonoid.closure_induction with
      | mem _ hx =>
        rcases hx with hu | ⟨h, -, rfl⟩
        · exact Subsemiring.subset_preorderingClosure _ (Or.inr hu)
        · exact Subsemiring.sumSq_le_preorderingClosure _
            (Subsemiring.mem_sumSq.mpr (IsSquare.sq h).isSumSq)
      | one => exact T₀.one_mem | mul _ _ _ _ ih1 ih2 => exact T₀.mul_mem ih1 ih2,
      0, I₀.zero_mem, by simp⟩
    obtain ⟨P, hP, hTP, hdisj⟩ := Subsemiring.exists_le_isOrdering_disjoint_supportIdeal hT_sum hMT
      (by rintro m hm ⟨t, ht, e, he, hme⟩; exact hnot t ht m hm e he (by linear_combination -hme))
    obtain ⟨F, field, order, hoF, hrF, ψ, hker, hiff⟩ := hP.exists_realClosed_ringHom
    let _ : Field F := field; let _ : LinearOrder F := order
    let S_all : Finset (MvPolynomial σ R) :=
      hG.toFinset ∪ (hU.toFinset ∪ hH.toFinset.image (· ^ 2)) ∪ hE.toFinset
    obtain ⟨x, hx⟩ :=
      exists_sign_eval_eq_of_isRealClosed (ψ.comp C) (fun p : S_all ↦ p.1) (fun i ↦ ψ (X i))
    have hx_sign (p : MvPolynomial σ R) (hp : p ∈ S_all) :
        SignType.sign (MvPolynomial.eval x p) = SignType.sign (ψ p) := by
      rw [ringHom_eq_eval₂_comp_C ψ p]; exact hx ⟨p, hp⟩
    have hM_pos {m : MvPolynomial σ R} (hm : m ∈ M) : 0 < ψ m :=
      lt_of_le_of_ne ((hiff m).mp (hTP (hMT hm))) fun h0 ↦
        Set.disjoint_left.mp hdisj hm (hker ▸ RingHom.mem_ker.mpr h0.symm)
    have hmem_loc : x ∈ {x : σ → R | (∀ g ∈ G, 0 ≤ MvPolynomial.eval x g) ∧
        (∀ u ∈ U, 0 < MvPolynomial.eval x u) ∧ (∀ h ∈ H, MvPolynomial.eval x h ≠ 0) ∧
        (∀ e ∈ E, MvPolynomial.eval x e = 0)} := by
      refine ⟨fun g hg ↦ ?_, fun u hu ↦ ?_, fun h hh ↦ ?_, fun e he ↦ ?_⟩
      · have hs := hx_sign g (by simp [S_all, hg])
        have hnn := (hiff g).mp
          (hTP ⟨g, Subsemiring.subset_preorderingClosure _ (Or.inl hg), 0, I₀.zero_mem, by simp⟩)
        by_contra! hlt; rw [sign_neg hlt] at hs; exact (sign_eq_neg_one_iff.mp hs.symm).not_ge hnn
      · have hs := hx_sign u (by simp [S_all, hu])
        rwa [sign_pos (hM_pos (Submonoid.subset_closure (Or.inl hu))), sign_eq_one_iff] at hs
      · have hs := hx_sign (h ^ 2) (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hH.mem_toFinset.mpr hh)))))
        rw [sign_pos (hM_pos (Submonoid.subset_closure (Or.inr ⟨h, hh, rfl⟩))),
          sign_eq_one_iff, map_pow] at hs
        intro h0; rw [h0, sq, zero_mul] at hs; exact lt_irrefl 0 hs
      · have hs := hx_sign e (by simp [S_all, he])
        have he_ker : e ∈ P.supportIdeal hP.isSpanning :=
          (Subsemiring.mem_supportIdeal hP.isSpanning).mpr (Subsemiring.mem_support.mpr
            ⟨hTP ⟨0, T₀.zero_mem, e, Ideal.subset_span he, by simp⟩,
              hTP ⟨0, T₀.zero_mem, -e, I₀.neg_mem (Ideal.subset_span he), by simp⟩⟩)
        have hψe : ψ e = 0 := RingHom.mem_ker.mp (hker.symm ▸ he_ker)
        rwa [hψe, sign_zero, sign_eq_zero_iff] at hs
    rw [hemp] at hmem_loc; exact hmem_loc
  · rintro ⟨t, ht, m, hm, e, he, hsum⟩
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨hxG, hxU, hxH, hxE⟩
    have ht_nn := eval_nonneg_of_mem_preorderingClosure ht fun p hp ↦
      hp.elim (hxG p) (fun hu ↦ (hxU p hu).le)
    have h0 : MvPolynomial.eval x (t + m + e) = 0 := by rw [hsum, map_zero]
    rw [map_add, map_add, eval_zero_of_mem_ideal he hxE, add_zero] at h0
    linarith [eval_pos_of_mem_submonoid hm hxU hxH]

private lemma exists_pow_of_mem_submonoid_closure_sq_singleton {A : Type*} [CommRing A] {f x : A}
    (hx : x ∈ Submonoid.closure ((fun h ↦ h ^ 2) '' ({f} : Set A))) :
    ∃ k : ℕ, x = (f ^ 2) ^ k := by
  induction hx using Submonoid.closure_induction with
  | mem _ hp => obtain ⟨_, hh, rfl⟩ := hp; rw [Set.mem_singleton_iff.mp hh]; exact ⟨1, by simp⟩
  | one => exact ⟨0, by simp⟩
  | mul _ _ _ _ ih1 ih2 =>
    obtain ⟨k₁, rfl⟩ := ih1; obtain ⟨k₂, rfl⟩ := ih2; exact ⟨k₁ + k₂, by rw [pow_add]⟩

private lemma exists_neg_even_pow_mem_of_eval_zero {R : Type u} {σ : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Finite σ]
    {G : Set (MvPolynomial σ R)} (hG : G.Finite) (f : MvPolynomial σ R) :
    (∀ x ∈ {x : σ → R | ∀ g ∈ G, 0 ≤ MvPolynomial.eval x g}, MvPolynomial.eval x f = 0) ↔
      ∃ k : ℕ, -(f ^ (2 * k)) ∈ Subsemiring.preorderingClosure G := by
  constructor
  · intro hvan
    have hemp : {x : σ → R | (∀ g ∈ G, 0 ≤ MvPolynomial.eval x g) ∧
        (∀ u ∈ (∅ : Set (MvPolynomial σ R)), 0 < MvPolynomial.eval x u) ∧
        (∀ h ∈ ({f} : Set (MvPolynomial σ R)), MvPolynomial.eval x h ≠ 0) ∧
        (∀ e ∈ (∅ : Set (MvPolynomial σ R)), MvPolynomial.eval x e = 0)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨hxG, -, hxH, -⟩; exact hxH f rfl (hvan x hxG)
    obtain ⟨t, ht, m, hm, e, he, hsum0⟩ := (stengle_semialgebraic_empty_iff hG Set.finite_empty
      (Set.finite_singleton f) Set.finite_empty).mp hemp
    have he0 : e = 0 := by simpa using he
    obtain ⟨k, rfl⟩ := exists_pow_of_mem_submonoid_closure_sq_singleton (by simpa using hm)
    exact ⟨k, (show -(f ^ (2 * k)) = t by rw [pow_mul]; linear_combination -hsum0 + he0) ▸
      (by simpa [Set.union_empty] using ht)⟩
  · rintro ⟨k, hk⟩ x hx
    have hge := eval_nonneg_of_mem_preorderingClosure hk hx; rw [map_neg, map_pow, pow_mul] at hge
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, Left.nonneg_neg_iff] at hge; linarith
    · have h0 : (MvPolynomial.eval x f ^ 2) ^ k = 0 :=
        le_antisymm (neg_nonneg.mp hge) (pow_nonneg (sq_nonneg _) k)
      exact pow_eq_zero_iff two_ne_zero |>.mp (pow_eq_zero_iff hk0 |>.mp h0)

/-- **Krivine–Stengle Positivstellensatz for Finitely Generated Preorderings** over any real closed
field `R` (`[Finite σ]`). -/
theorem krivineStengle_finitelyGenerated_preordering {R : Type u} {σ : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Finite σ]
    {G : Set (MvPolynomial σ R)} (hG : G.Finite) (f : MvPolynomial σ R) :
    let T := Subsemiring.preorderingClosure G
    let S_G : Set (σ → R) := {x : σ → R | ∀ g ∈ G, 0 ≤ MvPolynomial.eval x g}
    (S_G = ∅ ↔ (-1 : MvPolynomial σ R) ∈ T) ∧
      ((∀ x ∈ S_G, MvPolynomial.eval x f = 0) ↔ ∃ k : ℕ, -(f ^ (2 * k)) ∈ T) ∧
      ((∀ x ∈ S_G, 0 < MvPolynomial.eval x f) ↔ ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₂ * f = 1 + t₁) ∧
      ((∀ x ∈ S_G, 0 ≤ MvPolynomial.eval x f) ↔
        ∃ k : ℕ, ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₂ * f = f ^ (2 * k) + t₁) ∧
      ((∀ x ∈ S_G, 0 ≤ MvPolynomial.eval x f) ↔ ∀ α ∈ Sper.nonnegLocus G, f ∈ α) := by
  classical
  let T := Subsemiring.preorderingClosure G
  let S_G : Set (σ → R) := {x : σ → R | ∀ g ∈ G, 0 ≤ MvPolynomial.eval x g}
  have hsum : Subsemiring.sumSq (MvPolynomial σ R) ≤ T := Subsemiring.sumSq_le_preorderingClosure G
  have hsumIns : Subsemiring.sumSq (MvPolynomial σ R) ≤
      Subsemiring.preorderingClosure (insert (-f) G) := Subsemiring.sumSq_le_preorderingClosure _
  have hle_ins {P : Subsemiring (MvPolynomial σ R)} (hP : P.IsOrdering) :
      Subsemiring.preorderingClosure (insert (-f) G) ≤ P ↔ T ≤ P ∧ -f ∈ P := by
    dsimp only [T]
    simp only [Subsemiring.preorderingClosure_le_iff, Set.insert_subset_iff,
      hP.isPreordering.sumSq_le, true_and]; exact and_comm
  have hemp : ∀ {H : Set (MvPolynomial σ R)}, H.Finite →
      ({x : σ → R | ∀ g ∈ H, 0 ≤ MvPolynomial.eval x g} = ∅ ↔
        (-1 : MvPolynomial σ R) ∈ Subsemiring.preorderingClosure H) := fun hH ↦
    ⟨fun h ↦ by
       obtain ⟨k, hk⟩ := (exists_neg_even_pow_mem_of_eval_zero hH 1).mp (by simp [h])
       simpa using hk,
     fun hn1 ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
       have h0 := eval_nonneg_of_mem_preorderingClosure hn1 hx; norm_num at h0⟩
  have hstrict : (∀ x ∈ S_G, 0 < MvPolynomial.eval x f) ↔ ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₂ * f = 1 + t₁ := by
    have hpos_iff : (∀ x ∈ S_G, 0 < MvPolynomial.eval x f) ↔
        {x : σ → R | ∀ g ∈ insert (-f) G, 0 ≤ MvPolynomial.eval x g} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, forall_eq_or_imp, map_neg,
        Left.nonneg_neg_iff]
      exact ⟨fun h x hx ↦ (h x hx.2).not_ge hx.1,
        fun h x hxG ↦ lt_of_not_ge fun hle ↦ h x ⟨hle, hxG⟩⟩
    rw [hpos_iff, hemp (hG.insert (-f)),
      ← Subsemiring.forall_not_isOrdering_iff_neg_one_mem hsumIns,
      ← Subsemiring.forall_mem_and_notMem_supportIdeal_iff hsum f]
    refine ⟨fun hall P hP hGP ↦ ?_, fun hall P hle hP ↦ ?_⟩
    · have hnf : -f ∉ P := fun hnf ↦ hall P ((hle_ins hP).mpr ⟨hGP, hnf⟩) hP
      exact ⟨(Subsemiring.isSpanning_def.mp hP.isSpanning f).resolve_right hnf, fun hs ↦
        hnf (Subsemiring.mem_support.mp ((Subsemiring.mem_supportIdeal hP.isSpanning).mp hs)).2⟩
    · obtain ⟨hGP, hnf⟩ := (hle_ins hP).mp hle
      exact (hall P hP hGP).2 ((Subsemiring.mem_supportIdeal hP.isSpanning).mpr
        (Subsemiring.mem_support.mpr ⟨(hall P hP hGP).1, hnf⟩))
  have hnonneg : (∀ x ∈ S_G, 0 ≤ MvPolynomial.eval x f) ↔
      ∃ k : ℕ, ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₂ * f = f ^ (2 * k) + t₁ := by
    have heq_van : (∀ x ∈ S_G, 0 ≤ MvPolynomial.eval x f) ↔
        ∀ x ∈ {x : σ → R | ∀ g ∈ insert (-f) G, 0 ≤ MvPolynomial.eval x g},
          MvPolynomial.eval x f = 0 := by
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, forall_eq_or_imp, map_neg,
        Left.nonneg_neg_iff]
      exact ⟨fun h x ⟨hxf, hxG⟩ ↦ le_antisymm hxf (h x hxG),
        fun h x hxG ↦ le_of_not_gt fun hlt ↦ hlt.ne (h x ⟨hlt.le, hxG⟩)⟩
    rw [heq_van, exists_neg_even_pow_mem_of_eval_zero (hG.insert (-f)) f,
      ← Subsemiring.forall_mem_supportIdeal_iff_exists_neg_even_pow_mem hsumIns f,
      ← Subsemiring.forall_mem_of_isOrdering_iff hsum f]
    refine ⟨fun hall P hP hGP ↦ ?_, fun hall P hP hle ↦ ?_⟩
    · rcases Subsemiring.isSpanning_def.mp hP.isSpanning f with hf | hnf; · exact hf
      · exact (Subsemiring.mem_support.mp ((Subsemiring.mem_supportIdeal hP.isSpanning).mp
          (hall P hP ((hle_ins hP).mpr ⟨hGP, hnf⟩)))).1
    · obtain ⟨hGP, hnf⟩ := (hle_ins hP).mp hle
      exact (Subsemiring.mem_supportIdeal hP.isSpanning).mpr
        (Subsemiring.mem_support.mpr ⟨hall P hP hGP, hnf⟩)
  refine ⟨hemp hG, exists_neg_even_pow_mem_of_eval_zero hG f, hstrict, hnonneg, ?_⟩
  rw [hnonneg, ← Sper.nonnegLocus_preorderingClosure G,
    (krivineStengle_abstractPositivstellensatz hsum f).2.2.2]
end KrivineStengle

/-! ### Section 4: Artin's Solution to Hilbert's 17th Problem -/

section ArtinSeventeenth

private lemma exists_sq_mul_eq_isSumSq_of_isSumSq_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    {s : FractionRing R} (hs : IsSumSq s) : ∃ q : R, q ≠ 0 ∧ ∃ t : R, IsSumSq t ∧
      algebraMap R (FractionRing R) q ^ 2 * s = algebraMap R (FractionRing R) t := by
  induction hs with
  | zero => exact ⟨1, one_ne_zero, 0, .zero, by simp⟩
  | @sq_add a s _ ih =>
    obtain ⟨q₀, hq₀, t₀, ht₀, heq⟩ := ih
    obtain ⟨p, q₁, hq₁, ha⟩ := IsFractionRing.div_surjective (A := R) a
    have ha' : algebraMap R (FractionRing R) q₁ * a = algebraMap R (FractionRing R) p := by
      rw [← ha, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq₁)]
    refine ⟨q₁ * q₀, mul_ne_zero (nonZeroDivisors.ne_zero hq₁) hq₀, (q₀ * p) ^ 2 + q₁ ^ 2 * t₀,
      (IsSquare.sq (q₀ * p)).isSumSq.add ((IsSquare.sq q₁).isSumSq.mul ht₀), ?_⟩
    simp only [map_add, map_mul, map_pow]
    calc (algebraMap R (FractionRing R) q₁ * algebraMap R (FractionRing R) q₀) ^ 2 * (a * a + s)
        = (algebraMap R (FractionRing R) q₀ * (algebraMap R (FractionRing R) q₁ * a)) ^ 2 +
          algebraMap R (FractionRing R) q₁ ^ 2 * (algebraMap R (FractionRing R) q₀ ^ 2 * s) := by
          ring
      _ = _ := by rw [ha', heq]

private lemma isSumSq_fractionRing_of_sq_mul_eq_isSumSq {R : Type*} [CommRing R] [IsDomain R]
    {f q t : R} (hq : q ≠ 0) (ht : IsSumSq t) (heq : q ^ 2 * f = t) :
    IsSumSq (algebraMap R (FractionRing R) f) := by
  let ι := algebraMap R (FractionRing R)
  have hq0 : ι q ≠ 0 := by simpa [ι] using (IsFractionRing.injective R (FractionRing R)).ne hq
  rw [show ι f = ι t * (ι q)⁻¹ ^ 2 by
    rw [← (by simpa only [ι, map_mul, map_pow] using congrArg ι heq : ι q ^ 2 * ι f = ι t)]
    field_simp [hq0]]
  exact (ht.map ι).mul (IsSquare.sq (ι q)⁻¹).isSumSq

private lemma eval_nonneg_of_sq_mul_eq_isSumSq {R : Type u} {σ : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {f q t : MvPolynomial σ R} (hq : q ≠ 0) (ht : IsSumSq t) (heq : q ^ 2 * f = t)
    (x₀ : σ → R) : 0 ≤ MvPolynomial.eval x₀ f := by
  by_contra! hlt
  obtain ⟨y, hy⟩ : ∃ y : σ → R, MvPolynomial.eval y q ≠ 0 :=
    by_contra fun hall ↦ hq (MvPolynomial.funext fun y ↦ by push Not at hall; simpa using hall y)
  let lineMap : MvPolynomial σ R →+* R[X] :=
    eval₂Hom Polynomial.C fun i ↦ Polynomial.C (x₀ i) + Polynomial.X * Polynomial.C (y i - x₀ i)
  have hline (p : MvPolynomial σ R) (u : R) :
      (lineMap p).eval u = MvPolynomial.eval (fun i ↦ x₀ i + u * (y i - x₀ i)) p :=
    RingHom.congr_fun (show (Polynomial.evalRingHom u).comp lineMap =
      MvPolynomial.eval (fun i ↦ x₀ i + u * (y i - x₀ i)) by
        apply MvPolynomial.ringHom_ext <;> simp [lineMap]) p
  let Pq := lineMap q; let Pf := lineMap f
  have hPq0 : Pq ≠ 0 := fun h0 ↦ hy (by simpa [Pq, hline] using congrArg (·.eval 1) h0)
  have hPf0 : Pf.eval 0 < 0 := by simpa [Pf, hline] using hlt
  obtain ⟨H, hH⟩ : Polynomial.X ∣ Pf - Polynomial.C (Pf.eval 0) := by
    simpa using Polynomial.dvd_iff_isRoot.mpr (by simp : (Pf - Polynomial.C (Pf.eval 0)).eval 0 = 0)
  let M : R := ∑ i ∈ H.support, |H.coeff i| + 1; have hM_pos : 0 < M := by positivity
  let δ : R := min 1 ((-Pf.eval 0) / (2 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (neg_pos.mpr hPf0) (by linarith))
  have hseq_inj : Function.Injective (fun n : ℕ ↦ δ / ((n : R) + 2)) := fun m n hmn ↦ by
    have hinv : ((m : R) + 2)⁻¹ = ((n : R) + 2)⁻¹ :=
      mul_left_cancel₀ hδ_pos.ne' (by simpa [div_eq_mul_inv] using hmn)
    exact Nat.cast_injective (by linarith [inv_injective hinv] : (m : R) = (n : R))
  obtain ⟨_, ⟨n, rfl⟩, hn_notMem⟩ := Set.not_subset.mp fun hs ↦
    (Set.infinite_range_of_injective hseq_inj).not_finite (Pq.roots.toFinset.finite_toSet.subset hs)
  set u : R := δ / ((n : R) + 2); have hu0 : 0 < u := div_pos hδ_pos (by positivity)
  have huδ : u < δ := div_lt_self hδ_pos (by have : (0 : R) ≤ n := Nat.cast_nonneg n; linarith)
  have hH_le : |H.eval u| ≤ M := by
    rw [Polynomial.eval_eq_sum]
    calc |∑ i ∈ H.support, H.coeff i * u ^ i|
        ≤ ∑ i ∈ H.support, |H.coeff i * u ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ H.support, |H.coeff i| := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hu0.le i)]
          simpa using mul_le_mul_of_nonneg_left
            (pow_le_one₀ hu0.le (huδ.le.trans (min_le_left _ _))) (abs_nonneg _)
      _ ≤ M := by simp [M]
  have hdiff : Pf.eval u - Pf.eval 0 = u * H.eval u := by
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using
      congrArg (fun p : R[X] ↦ p.eval u) hH
  have hmul : u * M < (-Pf.eval 0) / 2 := (mul_lt_mul_of_pos_right huδ hM_pos).trans_le <|
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  have hPfu : Pf.eval u < 0 := by
    linarith [mul_le_mul_of_nonneg_left ((le_abs_self (H.eval u)).trans hH_le) hu0.le]
  have hlin := congrArg (MvPolynomial.eval (fun i ↦ x₀ i + u * (y i - x₀ i))) heq
  rw [map_mul, map_pow, ← hline, ← hline] at hlin
  exact (mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero fun h0 ↦ hn_notMem
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPq0).mpr h0))) hPfu).not_ge
    (hlin ▸ eval_nonneg_of_isSumSq ht _)

private lemma eval_nonneg_of_isSumSq_fractionRing {R : Type u} {σ : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] {f : MvPolynomial σ R}
    (hf : IsSumSq (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) f))
    (x₀ : σ → R) : 0 ≤ MvPolynomial.eval x₀ f := by
  obtain ⟨q, hq, t, ht, heq⟩ := exists_sq_mul_eq_isSumSq_of_isSumSq_fractionRing hf
  exact eval_nonneg_of_sq_mul_eq_isSumSq hq ht
    ((IsFractionRing.injective (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)))
      (by simpa [map_mul, map_pow] using heq)) x₀

private lemma isSumSq_fractionRing_of_pos_cert {K : Type*} {σ : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f t₁ t₂ : MvPolynomial σ K} (ht₁ : IsSumSq t₁) (ht₂ : IsSumSq t₂) {k : ℕ}
    (heq : t₂ * f = f ^ (2 * k) + t₁) :
    IsSumSq (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) f) := by
  by_cases ht₂0 : t₂ = 0
  · subst ht₂0; rw [zero_mul] at heq
    rcases eq_or_ne k 0 with rfl | hk0
    · have h0 : MvPolynomial.eval (fun _ : σ ↦ (0 : K)) (f ^ 0 + t₁) = 0 := by rw [← heq, map_zero]
      rw [pow_zero, map_add, map_one] at h0
      linarith [eval_nonneg_of_isSumSq ht₁ (fun _ : σ ↦ (0 : K))]
    · have hf0 : f = 0 := MvPolynomial.funext fun x ↦ by
        have hx : (MvPolynomial.eval x f ^ 2) ^ k + MvPolynomial.eval x t₁ = 0 := by
          simpa [map_add, map_pow, pow_mul] using (congrArg (MvPolynomial.eval x) heq).symm
        exact pow_eq_zero_iff two_ne_zero |>.mp (pow_eq_zero_iff hk0 |>.mp
          (le_antisymm (by linarith [eval_nonneg_of_isSumSq ht₁ x]) (pow_nonneg (sq_nonneg _) k)))
      simp [hf0]
  · exact isSumSq_fractionRing_of_sq_mul_eq_isSumSq ht₂0 (by
      rw [sq, mul_assoc, heq, pow_mul']; exact ht₂.mul ((IsSquare.sq _).isSumSq.add ht₁)) rfl

private lemma exists_fin_sum_sq_of_isSumSq {R : Type*} [CommRing R] {s : R} (hs : IsSumSq s) :
    ∃ (n : ℕ) (p : Fin n → R), s = ∑ i : Fin n, p i ^ 2 := by
  induction hs with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | @sq_add a _ _ ih =>
    obtain ⟨n, p, rfl⟩ :=
      ih; exact ⟨n + 1, Fin.snoc p a, by rw [Fin.sum_univ_castSucc]; simp [sq, add_comm]⟩

private lemma isSumSq_of_fin_sum_sq {R : Type*} [CommRing R] {n : ℕ} (p : Fin n → R) :
    IsSumSq (∑ i : Fin n, p i ^ 2) := by
  induction n with
  | zero => simp
  | succ _ ih => rw [Fin.sum_univ_castSucc]; exact (ih _).add (IsSquare.sq _).isSumSq

/-- **Artin's Solution to Hilbert's 17th Problem (Cleared-Denominator Form)**. -/
theorem artinSeventeenth_clearedDenominator_iff {R : Type u} {σ : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Finite σ]
    (f : MvPolynomial σ R) :
    (∀ x : σ → R, 0 ≤ MvPolynomial.eval x f) ↔
      ∃ (n : ℕ) (p : Fin n → MvPolynomial σ R) (q : MvPolynomial σ R),
        q ≠ 0 ∧ q ^ 2 * f = ∑ i : Fin n, p i ^ 2 := by
  refine ⟨fun hpsd ↦ ?_, fun ⟨_, p, _, hq,
    heq⟩ ↦ eval_nonneg_of_sq_mul_eq_isSumSq hq (isSumSq_of_fin_sum_sq p) heq⟩
  obtain ⟨_, t₁, ht₁, t₂, ht₂, heq⟩ := (krivineStengle_finitelyGenerated_preordering
    (G := (∅ : Set (MvPolynomial σ R))) Set.finite_empty f).2.2.2.1.mp (fun x _ ↦ hpsd x)
  have hpre {s : MvPolynomial σ R} (hs : s ∈ Subsemiring.preorderingClosure ∅) : IsSumSq s := by
    induction hs using Subsemiring.closure_induction with
    | mem _ hp => exact hp.elim (by rintro ⟨a, rfl⟩; exact (IsSquare.sq a).isSumSq) (by simp)
    | zero => exact .zero | one => exact .one
    | add _ _ _ _ ih1 ih2 => exact ih1.add ih2 | mul _ _ _ _ ih1 ih2 => exact ih1.mul ih2
  obtain ⟨q, hq, t, ht, hqt⟩ := exists_sq_mul_eq_isSumSq_of_isSumSq_fractionRing
    (isSumSq_fractionRing_of_pos_cert (hpre ht₁) (hpre ht₂) heq)
  obtain ⟨n, p, hp⟩ := exists_fin_sum_sq_of_isSumSq ht
  exact ⟨n, p, q, hq, ((IsFractionRing.injective (MvPolynomial σ R)
    (FractionRing (MvPolynomial σ R))) (by simpa [map_mul, map_pow] using hqt)).trans hp⟩

/-- **Artin's Solution to Hilbert's 17th Problem**: over any real closed field `R` (`[Finite σ]`),
`f : MvPolynomial σ R` is everywhere nonnegative on `σ → R` if and only if `f` is a sum of
squares in `FractionRing (MvPolynomial σ R)`. -/
theorem artinSeventeenth_psdRatFunc_sumOfSquares {R : Type u} {σ : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Finite σ]
    (f : MvPolynomial σ R) :
    (∀ x : σ → R, 0 ≤ MvPolynomial.eval x f) ↔
      IsSumSq (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) f) :=
  ⟨fun hpsd ↦ let ⟨_, p, _, hq, heq⟩ := (artinSeventeenth_clearedDenominator_iff f).mp hpsd
      isSumSq_fractionRing_of_sq_mul_eq_isSumSq hq (isSumSq_of_fin_sum_sq p) heq,
    eval_nonneg_of_isSumSq_fractionRing⟩

/-- Square-free-order formulation of Artin's 17th problem for `[IsRealClosed R]`. -/
theorem artinSeventeenth_psdRatFunc_sumOfSquares_of_isRealClosed {R : Type u} {σ : Type v}
    [Field R] [IsRealClosed R] [Finite σ] (f : MvPolynomial σ R) :
    (∀ x : σ → R, IsSquare (MvPolynomial.eval x f)) ↔
      IsSumSq (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) f) := by
  let _ : LinearOrder R := IsRealClosed.linearOrder R
  have _ : IsStrictOrderedRing R := IsRealClosed.isStrictOrderedRing R
  simp_rw [show ∀ a : R, IsSquare a ↔ 0 ≤ a from fun a ↦ by simp [sub_zero]]
  exact artinSeventeenth_psdRatFunc_sumOfSquares f

/-- Rational-function formulation of Artin's 17th problem for fractions `n / d`. -/
theorem artinSeventeenth_fractionRing_iff {R : Type u} {σ : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Finite σ]
    (n d : MvPolynomial σ R) (hd : d ≠ 0) :
    (∀ x : σ → R, MvPolynomial.eval x d ≠ 0 → 0 ≤ MvPolynomial.eval x n / MvPolynomial.eval x d) ↔
      IsSumSq (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) n /
        algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) d) := by
  let ι := algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R))
  have hd0 : ι d ≠ 0 := by
    simpa [ι] using (IsFractionRing.injective (MvPolynomial σ R)
      (FractionRing (MvPolynomial σ R))).ne hd
  rw [show IsSumSq (ι n / ι d) ↔ IsSumSq (ι (n * d)) from
      ⟨fun h ↦ (show ι (n * d) = (ι n / ι d) * ι d ^ 2 by rw [map_mul]; field_simp [hd0]) ▸
          h.mul (IsSquare.sq (ι d)).isSumSq,
       fun h ↦ (show ι n / ι d = ι (n * d) * (ι d)⁻¹ ^ 2 by rw [map_mul]; field_simp [hd0]) ▸
          h.mul (IsSquare.sq (ι d)⁻¹).isSumSq⟩, ← artinSeventeenth_psdRatFunc_sumOfSquares (n * d)]
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · by_cases hdx : MvPolynomial.eval x d = 0; · simp [hdx]
    · rw [map_mul, show MvPolynomial.eval x n * MvPolynomial.eval x d =
        (MvPolynomial.eval x n / MvPolynomial.eval x d) * MvPolynomial.eval x d ^ 2 by
          field_simp [hdx]]
      exact mul_nonneg (h x hdx) (sq_nonneg _)
  · rw [show MvPolynomial.eval x n / MvPolynomial.eval x d =
      (MvPolynomial.eval x n * MvPolynomial.eval x d) / MvPolynomial.eval x d ^ 2 by
        field_simp [hx]]
    exact div_nonneg (by simpa [map_mul] using h x) (sq_nonneg _)

/-- Univariate specialization of Artin's 17th problem inside `RatFunc R`. -/
theorem artinSeventeenth_ratFunc_univariate {R : Type u}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (p : R[X]) :
    (∀ x : R, 0 ≤ p.eval x) ↔ IsSumSq (algebraMap R[X] (RatFunc R) p) := by
  let e : MvPolynomial Unit R ≃+* R[X] := (MvPolynomial.uniqueAlgEquiv R Unit).toRingEquiv
  let eFrac : FractionRing (MvPolynomial Unit R) ≃+* RatFunc R :=
    IsFractionRing.ringEquivOfRingEquiv e
  let f : MvPolynomial Unit R := e.symm p
  have heval (x : R) : p.eval x = MvPolynomial.eval (fun _ ↦ x) f := by
    change p.eval x = MvPolynomial.eval (fun _ ↦ x) ((MvPolynomial.uniqueAlgEquiv R Unit).symm p)
    rw [← MvPolynomial.eval₂_id, MvPolynomial.eval₂_uniqueAlgEquiv_symm]; simp
  rw [show (∀ x : R, 0 ≤ p.eval x) ↔ ∀ y : Unit → R, 0 ≤ MvPolynomial.eval y f from
      ⟨fun h y ↦ (heval (y ())).symm ▸ h (y ()), fun h x ↦ (heval x).symm ▸ h (fun _ ↦ x)⟩,
    artinSeventeenth_psdRatFunc_sumOfSquares f]
  have happ : eFrac (algebraMap (MvPolynomial Unit R) (FractionRing (MvPolynomial Unit R)) f) =
      algebraMap R[X] (RatFunc R) p := by
    have hcomm : eFrac.toRingHom.comp (algebraMap (MvPolynomial Unit R) _) =
        (algebraMap R[X] (RatFunc R)).comp e.toRingHom := by ext x <;> simp [eFrac]
    simpa [RingEquiv.coe_toRingHom, show e f = p from e.apply_symm_apply p] using
      RingHom.congr_fun hcomm f
  exact ⟨fun h ↦ happ ▸ h.map eFrac.toRingHom,
    fun h ↦ (eFrac.symm_apply_eq.mpr happ.symm) ▸ h.map eFrac.symm.toRingHom⟩

private lemma isSumSq_rat_of_nonneg {q : ℚ} (hq : 0 ≤ q) : IsSumSq q := by
  have hnat : ∀ n : ℕ, IsSumSq (n : ℚ) := fun n ↦ by
    induction n with | zero => simp | succ _ ih => simpa [Nat.cast_succ] using ih.add .one
  have hnum : (q.num : ℚ) = (q.num.natAbs : ℕ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  have hdiv : q = (q.num.natAbs : ℚ) * (q.den : ℚ) * ((q.den : ℚ)⁻¹) ^ 2 := by
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    (conv_lhs => rw [← Rat.num_div_den q, hnum]); field_simp [hden0]
  rw [hdiv]; exact ((hnat q.num.natAbs).mul (hnat q.den)).mul (IsSquare.sq ((q.den : ℚ)⁻¹)).isSumSq

/-- **Artin's Solution to Hilbert's 17th Problem over `ℚ`**. -/
theorem artinSeventeenth_rat_psdRatFunc_sumOfSquares {σ : Type v} [Finite σ]
    (f : MvPolynomial σ ℚ) :
    (∀ x : σ → ℚ, 0 ≤ MvPolynomial.eval x f) ↔
      IsSumSq (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) f) := by
  refine ⟨fun hpsd ↦ by_contra fun hnot ↦ ?_, eval_nonneg_of_isSumSq_fractionRing⟩
  have hord : ¬ ∀ P : Subsemiring (MvPolynomial σ ℚ),
      P.IsOrdering → Subsemiring.sumSq (MvPolynomial σ ℚ) ≤ P → f ∈ P := by
    rw [Subsemiring.forall_mem_of_isOrdering_iff le_rfl f]; rintro ⟨_, _, ht₁, _, ht₂, heq⟩
    exact hnot (isSumSq_fractionRing_of_pos_cert (Subsemiring.mem_sumSq.mp ht₁)
      (Subsemiring.mem_sumSq.mp ht₂) heq)
  push Not at hord; obtain ⟨P, hP, -, hfP⟩ := hord
  obtain ⟨F, field, order, hoF, _, ψ, _, hiff⟩ := hP.exists_realClosed_ringHom
  let _ : Field F := field; let _ : LinearOrder F := order
  have hψf : ψ f < 0 := lt_of_not_ge fun hge ↦ hfP ((hiff f).mpr hge)
  let φ : RealClosure ℚ →+* F := IsRealClosure.liftRingHom (R := RealClosure ℚ) (ψ.comp C)
    fun q hq ↦ by
      rw [← sub_zero ((ψ.comp C) q), ← IsRealClosed.linearOrder_le_iff (R := F),
        ← IsRealClosed.linearOrder_unique order hoF.toIsOrderedRing]
      exact nonneg_of_isSumSq ((isSumSq_rat_of_nonneg hq).map _)
  let fRC := f.map (algebraMap ℚ (RealClosure ℚ))
  obtain ⟨y, hy⟩ := exists_sign_eval_eq_of_isRealClosed φ (fun _ : Unit ↦ fRC) (fun i ↦ ψ (X i))
  have hy_neg : MvPolynomial.eval y fRC < 0 := by
    have hs := hy ()
    rwa [show eval₂ φ (fun i ↦ ψ (X i)) fRC = ψ f by
      dsimp only [fRC]
      rw [MvPolynomial.eval₂_map, IsRealClosure.liftRingHom_comp_algebraMap,
        ← ringHom_eq_eval₂_comp_C ψ f], sign_neg hψf, sign_eq_neg_one_iff] at hs
  let ι : RealClosure ℚ →+* ℝ := IsRealClosure.liftRingHom (R := RealClosure ℚ) (algebraMap ℚ ℝ)
    fun q hq ↦ ⟨Real.sqrt (q : ℝ),
      by simpa [← sq] using (Real.sq_sqrt (Rat.cast_nonneg.mpr hq)).symm⟩
  let z : σ → ℝ := fun i ↦ ι (y i); let fR := f.map (algebraMap ℚ ℝ)
  have hcomp : ι.comp (algebraMap ℚ (RealClosure ℚ)) = algebraMap ℚ ℝ :=
    IsRealClosure.liftRingHom_comp_algebraMap (R := RealClosure ℚ) (algebraMap ℚ ℝ) _
  have hz_neg : MvPolynomial.eval z fR < 0 := by
    rw [show fR = fRC.map ι by dsimp only [fR, fRC]; rw [MvPolynomial.map_map, hcomp],
      MvPolynomial.eval_map, ← map_zero ι,
      show MvPolynomial.eval₂ ι z fRC = ι (MvPolynomial.eval y fRC) by
        simpa [z] using (MvPolynomial.hom_eval₂ fRC (RingHom.id (RealClosure ℚ)) ι y).symm]
    exact ι.strictMono_of_isRealClosed hy_neg
  let a := MvPolynomial.eval z fR
  obtain ⟨x, hx⟩ := (DenseRange.piMap fun _ : σ ↦ Rat.denseRange_cast).exists_mem_open
    ((Metric.isOpen_ball (x := a) (ε := -a)).preimage (MvPolynomial.continuous_eval fR))
    ⟨z, by simpa [a] using neg_pos.mpr hz_neg⟩
  have hx_eval : MvPolynomial.eval (Pi.map (fun _ : σ ↦ (Rat.cast : ℚ → ℝ)) x) fR =
      ((MvPolynomial.eval x f : ℚ) : ℝ) := by
    dsimp only [fR]; rw [MvPolynomial.eval_map, show Pi.map (fun _ : σ ↦ (Rat.cast : ℚ → ℝ)) x =
      fun i ↦ algebraMap ℚ ℝ (x i) by ext i; simp [Pi.map, eq_ratCast]]
    simpa only [RingHom.comp_id, MvPolynomial.eval₂_id, eq_ratCast] using
      (MvPolynomial.hom_eval₂ f (RingHom.id ℚ) (algebraMap ℚ ℝ) x).symm
  have hdist := Metric.mem_ball.mp hx
  dsimp only at hdist; rw [Real.dist_eq, abs_lt, hx_eval] at hdist
  exact (Rat.cast_lt.mp (by rw [Rat.cast_zero]; linarith :
    ((MvPolynomial.eval x f : ℚ) : ℝ) < ((0 : ℚ) : ℝ))).not_ge (hpsd x)
end ArtinSeventeenth
/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/
section Witnesses

-- Positive and negative witnesses for `IsPreorderingCone`.
example (σ : Type u) :
    IsPreorderingCone (Subsemiring.nonneg ℚ) ∧
      IsPreorderingCone (Subsemiring.sumSq (MvPolynomial σ ℝ)) ∧
      ¬ IsPreorderingCone (⊤ : Subsemiring ℤ) ∧ ¬ IsPreorderingCone (Subsemiring.sumSq (ZMod 2)) :=
  ⟨⟨by rintro x ⟨a, rfl⟩; exact mul_self_nonneg a, by norm_num⟩,
   Subsemiring.IsPreordering.of_sumSq_le le_rfl fun hn1 ↦ by
     have := eval_nonneg_of_isSumSq (Subsemiring.mem_sumSq.mp hn1) (fun _ : σ ↦ (0 : ℝ))
     norm_num at this, fun h ↦ h.neg_one_notMem trivial,
   fun h ↦ h.neg_one_notMem ((by decide : (-1 : ZMod 2) = 1 * 1) ▸
     Subsemiring.mem_sumSq.mpr (IsSumSq.mul_self 1))⟩

-- Nonemptiness, emptiness, and spectrality witnesses for `Sper`.
example :
    Nonempty (Sper ℤ) ∧ Nonempty (Sper ℚ) ∧ IsEmpty (Sper (ZMod 2)) ∧
      SpectralSpace (Sper (MvPolynomial (Fin 2) ℝ)) :=
  ⟨⟨Sper.ofRingHom (RingHom.id ℤ)⟩, ⟨Sper.ofRingHom (RingHom.id ℚ)⟩,
    ⟨fun α ↦ α.neg_one_notMem ((by decide : (-1 : ZMod 2) = 1 ^ 2) ▸ α.sq_mem 1)⟩,
    Sper.instSpectralSpace⟩

/-- The classical **Motzkin polynomial** `X₀⁴ X₁² + X₀² X₁⁴ - 3 X₀² X₁² + 1 ∈ ℝ[X₀, X₁]`. -/
@[expose] noncomputable def motzkinPolynomial : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 -
    3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + 1

/-- Definitional formula for `motzkinPolynomial`. -/
theorem motzkinPolynomial_def : motzkinPolynomial =
    MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 -
      3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + 1 := rfl

/-- Sharpness witness for Hilbert's 17th problem via the Motzkin polynomial. -/
theorem motzkinPoly_psd_not_sumSq_yet_ratFunc_sumSq :
    (∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x motzkinPolynomial) ∧
      MvPolynomial.eval ![1, 1] motzkinPolynomial = 0 ∧ ¬ IsSumSq motzkinPolynomial ∧
      IsSumSq (algebraMap (MvPolynomial (Fin 2) ℝ)
        (FractionRing (MvPolynomial (Fin 2) ℝ)) motzkinPolynomial) := by
  have hmotz_eq : motzkinPolynomial = QuadraticForm.motzkinPoly ℝ := by
    rw [motzkinPolynomial_def, QuadraticForm.motzkinPoly_def]
  have hpsd : ∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x motzkinPolynomial := fun x ↦
    hmotz_eq ▸ eval_nonneg_of_sq_mul_eq_isSumSq (q := 1 + MvPolynomial.X 0 ^ 2)
      (fun h0 ↦ by have := congrArg (MvPolynomial.eval fun _ ↦ (0 : ℝ)) h0; norm_num at this)
      (isSumSq_of_fin_sum_sq (QuadraticForm.motzkinNum ℝ))
      (QuadraticForm.one_add_X_sq_sq_mul_motzkinPoly ℝ) x
  exact ⟨hpsd, by simp [motzkinPolynomial]; norm_num, fun hsq ↦ by
      obtain ⟨_, p, hp⟩ := exists_fin_sum_sq_of_isSumSq hsq
      exact QuadraticForm.not_exists_sum_sq_eq_motzkinPoly ⟨p, hp.symm.trans hmotz_eq⟩,
    (artinSeventeenth_psdRatFunc_sumOfSquares motzkinPolynomial).mp hpsd⟩

-- Concrete rational witness for Hilbert's 17th problem over `ℚ`.
example :
    (∀ x : Fin 1 → ℚ, 0 ≤ MvPolynomial.eval x (MvPolynomial.X 0 ^ 2 + MvPolynomial.C 2)) ∧
      IsSumSq (algebraMap (MvPolynomial (Fin 1) ℚ)
        (FractionRing (MvPolynomial (Fin 1) ℚ)) (MvPolynomial.X 0 ^ 2 + MvPolynomial.C 2)) :=
  ⟨fun x ↦ by simp only [map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]; positivity,
    (artinSeventeenth_rat_psdRatFunc_sumOfSquares _).mp fun x ↦ by
      simp only [map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]; positivity⟩
end Witnesses
end PaperLib.FieldTheory.StengleRamificationKrull
end
