module

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import PaperLib.Algebra.MonoidFactorization.Hierarchy
public import Mathlib.Basic.ENNReal.Basic
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import PaperLib.Algebra.Group.Equiv.FinsuppAut
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.GroupTheory.Finiteness
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elasticity, Acceptable Elasticity, and Strongly Reduced Presentations

This module develops additive element and monoid elasticities (`addElementElasticity`,
`addMonoidElasticity`), acceptable elasticity (`HasAcceptableAddElasticity`), pointed indexed
atom-sum characterizations of `addFactorizationLengths`, guarded `ℝ`-supremum formulas, strongly
reduced presentations (`presentationLattice`, `IsStronglyReducedPresentation`,
`presentationPairSubmonoid`, `IsMinimalGeneratingFamily`), and the Hilbert-basis elasticity formula
of Rosales, García-Sánchez, and García-García (*Semigroup Forum* 68 (2004), Theorem 15), together
with a concrete `[Nontrivial]` benchmark on `AffineAddMonoid.cuspSubmonoid = ⟨2, 3⟩ ⊆ ℕ`.

## Main declarations

- `AddCommMonoid.addElementElasticity`, `AddCommMonoid.addMonoidElasticity`,
  `AddCommMonoid.HasAcceptableAddElasticity`, `IsAddUnit.addElementElasticity_eq_zero`,
  `AddIrreducible.addElementElasticity_eq_one`, `AddCommMonoid.one_le_addElementElasticity`,
  `AddCommMonoid.isHalfFactorialAddMonoid_iff_addMonoidElasticity_le_one`,
  `AddCommMonoid.isHalfFactorialAddMonoid_iff_addMonoidElasticity_eq_one`.
- `AddEquiv.addElementElasticity_apply`, `AddEquiv.addMonoidElasticity_congr`,
  `AddEquiv.hasAcceptableAddElasticity_iff`, `AddCommMonoid.addElementElasticity_toReduced`,
  `AddCommMonoid.addMonoidElasticity_reducedAddMonoid`,
  `AddCommMonoid.hasAcceptableAddElasticity_reducedAddMonoid_iff`.
- `AddCommMonoid.mem_addFactorizationLengths_iff_exists_fin_sum`,
  `AddCommMonoid.addElementElasticity_eq_sSup_div_sInf`,
  `AddCommMonoid.toReal_addElementElasticity_eq_sSup`,
  `AddCommMonoid.toReal_addElementElasticity_eq_sSup_atomSum`,
  `AddCommMonoid.toReal_addMonoidElasticity_eq_sSup`,
  `AddCommMonoid.hasAcceptableAddElasticity_iff_toReal`.
- `AddCommMonoid.presentationLattice`, `AddCommMonoid.presentationLattice_eq_closure_toricIdeal`,
  `AddCommMonoid.IsStronglyReducedPresentation`,
  `AddCommMonoid.isStronglyReducedPresentation_of_pos_weight`,
  `AddCommMonoid.presentationPairSubmonoid`, `AddCommMonoid.IsMinimalGeneratingFamily`,
  `AddCommMonoid.IsStronglyReducedPresentation.isFiniteFactorizationAddMonoid_closure`,
  `AddCommMonoid.IsStronglyReducedPresentation.addMonoidElasticity_closure_lt_top`,
  `AddCommMonoid.addMonoidElasticity_closure_eq_iSup_hilbertBasis`,
  `AddCommMonoid.toReal_addMonoidElasticity_closure_eq_sup'_hilbertBasis`,
  `AddCommMonoid.hasAcceptableAddElasticity_closure_of_isCancelAdd`.
- `AffineAddMonoid.addElementElasticity_six_cuspSubmonoid`,
  `AffineAddMonoid.addMonoidElasticity_cuspSubmonoid`,
  `AffineAddMonoid.hasAcceptableAddElasticity_cuspSubmonoid`.
-/

@[expose] public section

open Function PaperLib
open _root_.PaperLib.AddCommMonoid
open scoped ENNReal

/-! ### Element Elasticity, Monoid Elasticity, and Acceptable Elasticity -/

namespace AddCommMonoid

section Defs

/-- The additive element elasticity `ρ(x) = ⨆ m, n ∈ L(x), m / n` in `ℝ≥0∞`. -/
noncomputable def addElementElasticity {M : Type*} [AddCommMonoid M] (x : M) : ℝ≥0∞ :=
  ⨆ m ∈ addFactorizationLengths x, ⨆ n ∈ addFactorizationLengths x, (m : ℝ≥0∞) / (n : ℝ≥0∞)
/-- Definitional unfolding of `AddCommMonoid.addElementElasticity`. -/
lemma addElementElasticity_def {M : Type*} [AddCommMonoid M] (x : M) :
    addElementElasticity x =
      ⨆ m ∈ addFactorizationLengths x, ⨆ n ∈ addFactorizationLengths x,
        (m : ℝ≥0∞) / (n : ℝ≥0∞) := rfl

/-- The global additive monoid elasticity `ρ(M) = ⨆_{x ∉ M×} ρ(x)` in `ℝ≥0∞`. -/
noncomputable def addMonoidElasticity (M : Type*) [AddCommMonoid M] : ℝ≥0∞ :=
  ⨆ (x : M) (_ : ¬ IsAddUnit x), addElementElasticity x
/-- Definitional unfolding of `AddCommMonoid.addMonoidElasticity`. -/
lemma addMonoidElasticity_def (M : Type*) [AddCommMonoid M] :
    addMonoidElasticity M = ⨆ (x : M) (_ : ¬ IsAddUnit x), addElementElasticity x := rfl

/-- An additive commutative monoid `M` has *acceptable elasticity* if there exists a non-unit
`x : M` whose element elasticity attains `addMonoidElasticity M`. -/
def HasAcceptableAddElasticity (M : Type*) [AddCommMonoid M] : Prop :=
  ∃ x : M, ¬ IsAddUnit x ∧ addElementElasticity x = addMonoidElasticity M
/-- Definitional unfolding of `AddCommMonoid.HasAcceptableAddElasticity`. -/
lemma hasAcceptableAddElasticity_def (M : Type*) [AddCommMonoid M] :
    HasAcceptableAddElasticity M =
      (∃ x : M, ¬ IsAddUnit x ∧ addElementElasticity x = addMonoidElasticity M) := rfl
/-- Explicit equivalence characterization of `AddCommMonoid.HasAcceptableAddElasticity`. -/
@[grind =] lemma hasAcceptableAddElasticity_iff (M : Type*) [AddCommMonoid M] :
    HasAcceptableAddElasticity M ↔
      ∃ x : M, ¬ IsAddUnit x ∧ addElementElasticity x = addMonoidElasticity M := Iff.rfl

end Defs

section BasicAPI

variable {M : Type*} [AddCommMonoid M]

/-- Upper-bound characterization of `addElementElasticity x` in `ℝ≥0∞`. -/
lemma addElementElasticity_le_iff {x : M} {c : ℝ≥0∞} :
    addElementElasticity x ≤ c ↔
      ∀ m ∈ addFactorizationLengths x, ∀ n ∈ addFactorizationLengths x,
        (m : ℝ≥0∞) / (n : ℝ≥0∞) ≤ c := by simp [addElementElasticity_def]
/-- Every ratio `m / n` of lengths in `addFactorizationLengths x` is at most
`addElementElasticity x`. -/
lemma div_le_addElementElasticity {x : M} {m n : ℕ}
    (hm : m ∈ addFactorizationLengths x) (hn : n ∈ addFactorizationLengths x) :
    (m : ℝ≥0∞) / (n : ℝ≥0∞) ≤ addElementElasticity x :=
  addElementElasticity_le_iff.mp le_rfl m hm n hn
/-- Upper-bound characterization of `addMonoidElasticity M` in `ℝ≥0∞`. -/
lemma addMonoidElasticity_le_iff {c : ℝ≥0∞} :
    addMonoidElasticity M ≤ c ↔ ∀ x : M, ¬ IsAddUnit x → addElementElasticity x ≤ c := by
  simp [addMonoidElasticity_def]
/-- Every non-unit `x : M` satisfies `addElementElasticity x ≤ addMonoidElasticity M`. -/
theorem addElementElasticity_le_addMonoidElasticity {x : M} (hx : ¬ IsAddUnit x) :
    addElementElasticity x ≤ addMonoidElasticity M :=
  addMonoidElasticity_le_iff.mp le_rfl x hx
/-- Every additive unit `u : M` has element elasticity `0`. -/
theorem _root_.IsAddUnit.addElementElasticity_eq_zero {u : M} (hu : IsAddUnit u) :
    addElementElasticity u = 0 := by
  simp [addElementElasticity_def, PaperLib.IsAddUnit.addFactorizationLengths_eq hu]
/-- The additive identity `0 : M` has element elasticity `0`. -/
@[simp] theorem addElementElasticity_zero : addElementElasticity (0 : M) = 0 :=
  isAddUnit_zero.addElementElasticity_eq_zero
/-- If every element of `M` is an additive unit, then `addMonoidElasticity M = 0`. -/
theorem addMonoidElasticity_eq_zero_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    addMonoidElasticity M = 0 :=
  le_antisymm (addMonoidElasticity_le_iff.mpr fun x hx ↦ absurd (h x) hx) (by simp)
/-- Every additive atom `a : M` has element elasticity `1`. -/
theorem _root_.AddIrreducible.addElementElasticity_eq_one {a : M} (ha : AddIrreducible a) :
    addElementElasticity a = 1 := by
  simp [addElementElasticity_def, PaperLib.AddIrreducible.addFactorizationLengths_eq ha]

/-- In an atomic additive commutative monoid, every non-unit `x : M` satisfies
`1 ≤ addElementElasticity x`. -/
theorem one_le_addElementElasticity [IsAtomicAddMonoid M] {x : M} (hx : ¬ IsAddUnit x) :
    1 ≤ addElementElasticity x := by
  obtain ⟨n, hn⟩ := IsAtomicAddMonoid.addFactorizationLengths_nonempty x
  have hn_pos : 0 < n := pos_of_mem_addFactorizationLengths hx hn
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hn_pos.ne') (ENNReal.natCast_ne_top n) ▸
    div_le_addElementElasticity hn hn

/-- In an atomic additive commutative monoid, a non-unit `x : M` has `addElementElasticity x = 1`
if and only if `addFactorizationLengths x` is a subsingleton. -/
theorem addElementElasticity_eq_one_iff_subsingleton [IsAtomicAddMonoid M] {x : M}
    (hx : ¬ IsAddUnit x) :
    addElementElasticity x = 1 ↔ (addFactorizationLengths x).Subsingleton := by
  refine ⟨fun heq m hm n hn ↦ ?_, fun hsub ↦ le_antisymm ?_ (one_le_addElementElasticity hx)⟩
  · have hle : ∀ {u v : ℕ}, u ∈ addFactorizationLengths x → v ∈ addFactorizationLengths x →
        u ≤ v := fun {u v} hu hv ↦ by
      have hv0 : v ≠ 0 := (pos_of_mem_addFactorizationLengths hx hv).ne'
      have hdiv : (u : ℝ≥0∞) / (v : ℝ≥0∞) ≤ 1 := heq ▸ div_le_addElementElasticity hu hv
      rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hv0))
        (Or.inl (ENNReal.natCast_ne_top v)), one_mul] at hdiv
      exact_mod_cast hdiv
    exact le_antisymm (hle hm hn) (hle hn hm)
  · rw [addElementElasticity_le_iff]; intro m hm n hn; rw [hsub hm hn]
    have hn0 : n ≠ 0 := (pos_of_mem_addFactorizationLengths hx hn).ne'
    exact (ENNReal.div_self (Nat.cast_ne_zero.mpr hn0) (ENNReal.natCast_ne_top n)).le

/-- In an atomic additive commutative monoid possessing a non-unit, `1 ≤ addMonoidElasticity M`. -/
theorem one_le_addMonoidElasticity [IsAtomicAddMonoid M] (h : ∃ x : M, ¬ IsAddUnit x) :
    1 ≤ addMonoidElasticity M :=
  let ⟨_, hx⟩ := h
  (one_le_addElementElasticity hx).trans (addElementElasticity_le_addMonoidElasticity hx)

/-- An atomic additive commutative monoid `M` is half-factorial if and only if
`addMonoidElasticity M ≤ 1`. -/
theorem isHalfFactorialAddMonoid_iff_addMonoidElasticity_le_one [IsAtomicAddMonoid M] :
    IsHalfFactorialAddMonoid M ↔ addMonoidElasticity M ≤ 1 := by
  refine ⟨fun _ ↦ addMonoidElasticity_le_iff.mpr fun x hx ↦
    ((addElementElasticity_eq_one_iff_subsingleton hx).mpr
      (IsHalfFactorialAddMonoid.subsingleton_lengths x)).le, fun hle ↦ ⟨fun x ↦ ?_⟩⟩
  by_cases hx : IsAddUnit x
  · rw [PaperLib.IsAddUnit.addFactorizationLengths_eq hx]; exact Set.subsingleton_singleton
  · exact (addElementElasticity_eq_one_iff_subsingleton hx).mp
      (le_antisymm (hle.trans' (addElementElasticity_le_addMonoidElasticity hx))
        (one_le_addElementElasticity hx))

/-- An atomic additive commutative monoid `M` possessing a non-unit is half-factorial if and only
if `addMonoidElasticity M = 1`. -/
theorem isHalfFactorialAddMonoid_iff_addMonoidElasticity_eq_one [IsAtomicAddMonoid M]
    (h : ∃ x : M, ¬ IsAddUnit x) :
    IsHalfFactorialAddMonoid M ↔ addMonoidElasticity M = 1 := by
  rw [isHalfFactorialAddMonoid_iff_addMonoidElasticity_le_one]
  exact ⟨fun hle ↦ le_antisymm hle (one_le_addMonoidElasticity h), fun heq ↦ heq.le⟩

end BasicAPI

end AddCommMonoid

/-! ### Equivalence and Reduction Invariance of Elasticity -/

section EquivAndReduction

open _root_.AddCommMonoid

namespace AddEquiv

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- Additive equivalences preserve factorization length sets. -/
@[simp] theorem addFactorizationLengths_apply (e : M ≃+ N) (x : M) :
    addFactorizationLengths (e x) = addFactorizationLengths x := by
  ext n; simp only [mem_addFactorizationLengths_iff, mem_addFactorizationsOf_iff]
  refine ⟨fun ⟨w, hw, hlen⟩ ↦ ⟨(PaperLib.AddEquiv.addFactorizationEquiv e).symm w, ?_, ?_⟩,
    fun ⟨z, hz, hlen⟩ ↦ ⟨PaperLib.AddEquiv.addFactorizationEquiv e z, ?_, ?_⟩⟩
  · apply (PaperLib.AddEquiv.toReducedAddEquiv e).injective
    rw [← PaperLib.AddEquiv.addFactorizationMap_addFactorizationEquiv e,
      (PaperLib.AddEquiv.addFactorizationEquiv e).apply_symm_apply, hw,
      PaperLib.AddEquiv.toReducedAddEquiv_toReduced e]
  · rw [← hlen, ← PaperLib.AddEquiv.addFactorizationLength_addFactorizationEquiv e
        ((PaperLib.AddEquiv.addFactorizationEquiv e).symm w),
      (PaperLib.AddEquiv.addFactorizationEquiv e).apply_symm_apply]
  · rw [PaperLib.AddEquiv.addFactorizationMap_addFactorizationEquiv e, hz,
      PaperLib.AddEquiv.toReducedAddEquiv_toReduced e]
  · rw [PaperLib.AddEquiv.addFactorizationLength_addFactorizationEquiv e, hlen]

/-- Additive equivalences preserve element elasticity. -/
@[simp] theorem addElementElasticity_apply (e : M ≃+ N) (x : M) :
    addElementElasticity (e x) = addElementElasticity x := by
  simp [addElementElasticity_def, e.addFactorizationLengths_apply]

private lemma addMonoidElasticity_le_of_addEquiv (e : M ≃+ N) :
    addMonoidElasticity M ≤ addMonoidElasticity N :=
  addMonoidElasticity_le_iff.mpr fun x hx ↦
    e.addElementElasticity_apply x ▸ addElementElasticity_le_addMonoidElasticity
      (fun hu ↦ hx ((AddEquiv.isAddUnit_map e).mp hu))

/-- Additive equivalences preserve global monoid elasticity. -/
theorem addMonoidElasticity_congr (e : M ≃+ N) :
    addMonoidElasticity M = addMonoidElasticity N :=
  le_antisymm (addMonoidElasticity_le_of_addEquiv e) (addMonoidElasticity_le_of_addEquiv e.symm)

/-- Additive equivalences preserve `HasAcceptableAddElasticity`. -/
theorem hasAcceptableAddElasticity_iff (e : M ≃+ N) :
    HasAcceptableAddElasticity M ↔ HasAcceptableAddElasticity N := by
  simp only [AddCommMonoid.hasAcceptableAddElasticity_iff, e.addMonoidElasticity_congr]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ ⟨e x, fun hu ↦ hx ((AddEquiv.isAddUnit_map e).mp hu),
    by rwa [e.addElementElasticity_apply]⟩, fun ⟨y, hy, heq⟩ ↦ ⟨e.symm y, fun hu ↦ hy ?_, ?_⟩⟩
  · simpa using (AddEquiv.isAddUnit_map e).mpr hu
  · simpa using heq

end AddEquiv

namespace AddCommMonoid

private noncomputable def reducedSelfEquiv (M : Type*) [AddCommMonoid M] :
    ReducedAddMonoid M ≃+ ReducedAddMonoid (ReducedAddMonoid M) :=
  AddEquiv.ofBijective toReduced
    ⟨fun a b hab ↦ by
      obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hab
      rw [AddUnits.eq_zero u, AddUnits.val_zero, add_zero] at hu; exact hu,
    toReduced_surjective⟩

private noncomputable def reducedAtomEquiv (M : Type*) [AddCommMonoid M] :
    {a : ReducedAddMonoid M // AddIrreducible a} ≃
      {b : ReducedAddMonoid (ReducedAddMonoid M) // AddIrreducible b} where
  toFun a := ⟨reducedSelfEquiv M a.1, a.2.map (reducedSelfEquiv M)⟩
  invFun b := ⟨(reducedSelfEquiv M).symm b.1, b.2.map (reducedSelfEquiv M).symm⟩
  left_inv a := Subtype.ext ((reducedSelfEquiv M).symm_apply_apply a.1)
  right_inv b := Subtype.ext ((reducedSelfEquiv M).apply_symm_apply b.1)

private noncomputable def factorReducedEquivLocal (M : Type*) [AddCommMonoid M] :
    AddFactorization M ≃+ AddFactorization (ReducedAddMonoid M) :=
  Finsupp.domCongr (reducedAtomEquiv M)

variable {M : Type*} [AddCommMonoid M]

private lemma addFactorizationLengths_toReduced_eq (x : M) :
    addFactorizationLengths (toReduced x) = addFactorizationLengths x := by
  have hintertwine : ∀ z : AddFactorization M,
      addFactorizationMap (ReducedAddMonoid M) (factorReducedEquivLocal M z) =
        reducedSelfEquiv M (addFactorizationMap M z) ∧
        addFactorizationLength (ReducedAddMonoid M) (factorReducedEquivLocal M z) =
          addFactorizationLength M z := fun z ↦ by
    refine z.induction ⟨by simp, by simp⟩ fun a n f _ _ ih ↦ ?_
    have hsingle : factorReducedEquivLocal M (Finsupp.single a n) =
        Finsupp.single (reducedAtomEquiv M a) n :=
      PaperLib.Finsupp.domCongr_single _ a n
    refine ⟨?_, ?_⟩
    · rw [map_add, map_add, hsingle, addFactorizationMap_single, ih.1]
      change n • reducedSelfEquiv M a.1 + reducedSelfEquiv M (addFactorizationMap M f) =
        reducedSelfEquiv M (addFactorizationMap M (Finsupp.single a n + f))
      rw [map_add, addFactorizationMap_single, map_add, map_nsmul]
    · rw [map_add, map_add, map_add, hsingle, addFactorizationLength_single,
        addFactorizationLength_single, ih.2]
  ext n; simp only [mem_addFactorizationLengths_iff, mem_addFactorizationsOf_iff]
  refine ⟨fun ⟨w, hw, hlen⟩ ↦ ⟨(factorReducedEquivLocal M).symm w, ?_, ?_⟩,
    fun ⟨z, hz, hlen⟩ ↦ ⟨factorReducedEquivLocal M z, ?_, ?_⟩⟩
  · apply (reducedSelfEquiv M).injective
    rw [← (hintertwine ((factorReducedEquivLocal M).symm w)).1,
      (factorReducedEquivLocal M).apply_symm_apply, hw]
    rfl
  · rw [← hlen, ← (hintertwine ((factorReducedEquivLocal M).symm w)).2,
      (factorReducedEquivLocal M).apply_symm_apply]
  · rw [(hintertwine z).1, hz]; rfl
  · rw [(hintertwine z).2, hlen]

/-- Passing to `ReducedAddMonoid M` preserves element elasticity. -/
@[simp] theorem addElementElasticity_toReduced (x : M) :
    addElementElasticity (toReduced x) = addElementElasticity x := by
  simp [addElementElasticity_def, addFactorizationLengths_toReduced_eq]
variable (M) in
/-- Passing to `ReducedAddMonoid M` preserves global monoid elasticity. -/
@[simp] theorem addMonoidElasticity_reducedAddMonoid :
    addMonoidElasticity (ReducedAddMonoid M) = addMonoidElasticity M := by
  refine le_antisymm (addMonoidElasticity_le_iff.mpr fun y hy ↦ ?_)
    (addMonoidElasticity_le_iff.mpr fun x hx ↦ ?_)
  · obtain ⟨x, rfl⟩ := toReduced_surjective y
    rw [addElementElasticity_toReduced]
    exact addElementElasticity_le_addMonoidElasticity
      (fun hu ↦ hy (by rw [toReduced_eq_zero_iff.mpr hu]; exact isAddUnit_zero))
  · rw [← addElementElasticity_toReduced x]
    exact addElementElasticity_le_addMonoidElasticity
      (by rwa [isAddUnit_iff_eq_zero, toReduced_eq_zero_iff])
variable (M) in
/-- `ReducedAddMonoid M` has acceptable elasticity if and only if `M` does. -/
theorem hasAcceptableAddElasticity_reducedAddMonoid_iff :
    HasAcceptableAddElasticity (ReducedAddMonoid M) ↔ HasAcceptableAddElasticity M := by
  simp only [hasAcceptableAddElasticity_iff, addMonoidElasticity_reducedAddMonoid]
  refine ⟨fun ⟨y, hy, heq⟩ ↦ ?_, fun ⟨x, hx, heq⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := toReduced_surjective y
    exact ⟨x, fun hu ↦ hy (by rw [toReduced_eq_zero_iff.mpr hu]; exact isAddUnit_zero),
      by rwa [addElementElasticity_toReduced] at heq⟩
  · exact ⟨toReduced x, by rwa [isAddUnit_iff_eq_zero, toReduced_eq_zero_iff],
      by rwa [addElementElasticity_toReduced]⟩
end AddCommMonoid

end EquivAndReduction

/-! ### Indexed Atom Sums and Guarded Real-Supremum Characterizations -/

namespace AddCommMonoid

section AtomSums

/-- In any additive commutative monoid `M`, the sum of an `m`-tuple of atoms has `m` among its
factorization lengths. -/
theorem mem_addFactorizationLengths_of_fin_sum {M : Type*} [AddCommMonoid M] {m : ℕ} {x : M}
    {a : Fin m → M} (ha : ∀ i, a i ∈ addAtomSet M) (hsum : ∑ i, a i = x) :
    m ∈ addFactorizationLengths x := by
  induction m generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hsum.symm
    subst hx0; rw [addFactorizationLengths_zero]; exact Set.mem_singleton 0
  | succ m ih =>
    rw [← hsum, Fin.sum_univ_succ]
    have h0 : 1 ∈ addFactorizationLengths (a 0) := by
      rw [PaperLib.AddIrreducible.addFactorizationLengths_eq (mem_addAtomSet_iff.mp (ha 0))]
      exact Set.mem_singleton 1
    simpa [Nat.add_comm] using add_mem_addFactorizationLengths_add h0 (ih (fun j ↦ ha j.succ) rfl)

/-- In a pointed additive commutative monoid (`Subsingleton (AddUnits M)`), `m` belongs to
`addFactorizationLengths x` if and only if `x` is the sum of an `m`-tuple of atoms in
`addAtomSet M`. -/
theorem mem_addFactorizationLengths_iff_exists_fin_sum {M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] {m : ℕ} {x : M} :
    m ∈ addFactorizationLengths x ↔
      ∃ a : Fin m → M, (∀ i, a i ∈ addAtomSet M) ∧ ∑ i, a i = x := by
  refine ⟨fun hm ↦ ?_, fun ⟨a, ha, hsum⟩ ↦ mem_addFactorizationLengths_of_fin_sum ha hsum⟩
  obtain ⟨z, hz, rfl⟩ := mem_addFactorizationLengths_iff.mp hm
  suffices h : ∀ w : AddFactorization M,
      ∃ a : Fin (addFactorizationLength M w) → M,
        (∀ i, a i ∈ addAtomSet M) ∧
          ∑ i, a i = (toReducedEquiv M).symm (addFactorizationMap M w) by
    obtain ⟨a, ha, hsum⟩ := h z
    exact ⟨a, ha, by rw [hsum, mem_addFactorizationsOf_iff.mp hz, ← toReducedEquiv_apply,
      (toReducedEquiv M).symm_apply_apply]⟩
  intro w; refine w.induction ?_ ?_
  · have hemp : ∀ i : Fin (addFactorizationLength M 0), False := fun i ↦
      Nat.not_lt_zero i.1 (by simpa using i.2)
    refine ⟨fun i ↦ (hemp i).elim, fun i ↦ (hemp i).elim, ?_⟩
    rw [Finset.sum_eq_zero (fun i _ ↦ (hemp i).elim), map_zero, map_zero]
  · intro b k f _ _ ih
    obtain ⟨af, haf, hsumf⟩ := ih
    let b₀ : M := (toReducedEquiv M).symm b.1
    have hb₀ : b₀ ∈ addAtomSet M := by
      rw [mem_addAtomSet_iff, ← addIrreducible_toReduced_iff, toReduced_toReducedEquiv_symm]
      exact b.2
    have hlen : addFactorizationLength M (Finsupp.single b k + f) =
        k + addFactorizationLength M f := by rw [map_add, addFactorizationLength_single]
    let g : Fin (k + addFactorizationLength M f) → M := Fin.append (fun _ ↦ b₀) af
    refine ⟨g ∘ finCongr hlen, fun i ↦ ?_, ?_⟩
    · simp only [comp_apply]
      exact Fin.addCases (fun _ ↦ by simp [g, Fin.append_left, hb₀])
        (fun j ↦ by simp [g, Fin.append_right, haf j]) (finCongr hlen i)
    · rw [comp_def, Equiv.sum_comp (finCongr hlen) g, Fin.sum_univ_add]
      simp only [g, Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hsumf]
      rw [map_add (addFactorizationMap M), addFactorizationMap_single,
        map_add (toReducedEquiv M).symm, map_nsmul (toReducedEquiv M).symm]

end AtomSums

section BFMAndRealSup

/-- In a bounded factorization additive monoid, every length set is bounded above. -/
theorem _root_.IsBoundedFactorizationAddMonoid.bddAbove_addFactorizationLengths
    {M : Type*} [AddCommMonoid M] [IsBoundedFactorizationAddMonoid M] (x : M) :
    BddAbove (addFactorizationLengths x) :=
  Set.finite_iff_bddAbove.mp (IsBoundedFactorizationAddMonoid.finite_lengths x)
/-- In an atomic additive monoid, `sInf (addFactorizationLengths x)` is the least factorization
length of `x`. -/
theorem _root_.IsBoundedFactorizationAddMonoid.isLeast_sInf_addFactorizationLengths
    {M : Type*} [AddCommMonoid M] [IsAtomicAddMonoid M] (x : M) :
    IsLeast (addFactorizationLengths x) (sInf (addFactorizationLengths x)) :=
  ⟨Nat.sInf_mem (IsAtomicAddMonoid.addFactorizationLengths_nonempty x), fun _ ↦ Nat.sInf_le⟩
/-- In a bounded factorization additive monoid, `sSup (addFactorizationLengths x)` is the greatest
factorization length of `x`. -/
theorem _root_.IsBoundedFactorizationAddMonoid.isGreatest_sSup_addFactorizationLengths
    {M : Type*} [AddCommMonoid M] [IsBoundedFactorizationAddMonoid M] (x : M) :
    IsGreatest (addFactorizationLengths x) (sSup (addFactorizationLengths x)) :=
  let hbdd := _root_.IsBoundedFactorizationAddMonoid.bddAbove_addFactorizationLengths x
  ⟨Nat.sSup_mem (IsAtomicAddMonoid.addFactorizationLengths_nonempty x) hbdd,
    fun _ hn ↦ le_csSup hbdd hn⟩
/-- In an atomic additive monoid, every non-unit `x : M` satisfies
`1 ≤ sInf (addFactorizationLengths x)`. -/
theorem _root_.IsBoundedFactorizationAddMonoid.one_le_sInf_addFactorizationLengths
    {M : Type*} [AddCommMonoid M] [IsAtomicAddMonoid M] {x : M} (hx : ¬ IsAddUnit x) :
    1 ≤ sInf (addFactorizationLengths x) :=
  pos_of_mem_addFactorizationLengths hx
    (_root_.IsBoundedFactorizationAddMonoid.isLeast_sInf_addFactorizationLengths x).1
/-- In a bounded factorization additive monoid, `sInf L(x) ≤ sSup L(x)` for every `x : M`. -/
theorem _root_.IsBoundedFactorizationAddMonoid.sInf_le_sSup_addFactorizationLengths
    {M : Type*} [AddCommMonoid M] [IsBoundedFactorizationAddMonoid M] (x : M) :
    sInf (addFactorizationLengths x) ≤ sSup (addFactorizationLengths x) :=
  (_root_.IsBoundedFactorizationAddMonoid.isLeast_sInf_addFactorizationLengths x).2
    (_root_.IsBoundedFactorizationAddMonoid.isGreatest_sSup_addFactorizationLengths x).1

/-- In a bounded factorization additive monoid, `addElementElasticity x` equals
`(↑(sSup L(x)) : ℝ≥0∞) / (↑(sInf L(x)) : ℝ≥0∞)`. -/
theorem addElementElasticity_eq_sSup_div_sInf {M : Type*} [AddCommMonoid M]
    [IsBoundedFactorizationAddMonoid M] (x : M) :
    addElementElasticity x = (↑(sSup (addFactorizationLengths x)) : ℝ≥0∞) /
      (↑(sInf (addFactorizationLengths x)) : ℝ≥0∞) := by
  have hmin := _root_.IsBoundedFactorizationAddMonoid.isLeast_sInf_addFactorizationLengths x
  have hmax := _root_.IsBoundedFactorizationAddMonoid.isGreatest_sSup_addFactorizationLengths x
  refine le_antisymm (addElementElasticity_le_iff.mpr fun m hm n hn ↦ ?_)
    (div_le_addElementElasticity hmax.1 hmin.1)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (Nat.cast_le.mpr (hmax.2 hm))
    (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hmin.2 hn)))
/-- In a bounded factorization additive monoid, every element has finite element elasticity
(`addElementElasticity x < ⊤`). -/
theorem addElementElasticity_lt_top {M : Type*} [AddCommMonoid M]
    [IsBoundedFactorizationAddMonoid M] (x : M) : addElementElasticity x < ⊤ := by
  by_cases hx : IsAddUnit x
  · rw [_root_.IsAddUnit.addElementElasticity_eq_zero hx]; exact ENNReal.zero_lt_top
  · rw [addElementElasticity_eq_sSup_div_sInf]
    have h1 := _root_.IsBoundedFactorizationAddMonoid.one_le_sInf_addFactorizationLengths hx
    exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne')
private lemma isGreatest_addElementElasticityRealSet {M : Type*} [AddCommMonoid M]
    [IsBoundedFactorizationAddMonoid M] {x : M} (hx : ¬ IsAddUnit x) :
    IsGreatest
      {r : ℝ | ∃ m ∈ addFactorizationLengths x, ∃ n ∈ addFactorizationLengths x,
        r = (m : ℝ) / (n : ℝ)}
      ((↑(sSup (addFactorizationLengths x)) : ℝ) /
        (↑(sInf (addFactorizationLengths x)) : ℝ)) := by
  have hmin := _root_.IsBoundedFactorizationAddMonoid.isLeast_sInf_addFactorizationLengths x
  have hmax := _root_.IsBoundedFactorizationAddMonoid.isGreatest_sSup_addFactorizationLengths x
  have h1 := _root_.IsBoundedFactorizationAddMonoid.one_le_sInf_addFactorizationLengths hx
  refine ⟨⟨_, hmax.1, _, hmin.1, rfl⟩, ?_⟩
  rintro r ⟨m, hm, n, hn, rfl⟩
  have hmin_pos : (0 : ℝ) < (↑(sInf (addFactorizationLengths x)) : ℝ) := by exact_mod_cast h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hmin_pos (by exact_mod_cast hmin.2 hn)
  exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hmax.2 hm) hn_pos.le)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmin_pos (by exact_mod_cast hmin.2 hn))
/-- In an atomic additive monoid, the set of real length ratios of any element is nonempty. -/
theorem addElementElasticityRealSet_nonempty {M : Type*} [AddCommMonoid M] [IsAtomicAddMonoid M]
    (x : M) :
    {r : ℝ | ∃ m ∈ addFactorizationLengths x, ∃ n ∈ addFactorizationLengths x,
      r = (m : ℝ) / (n : ℝ)}.Nonempty :=
  let ⟨m, hm⟩ := IsAtomicAddMonoid.addFactorizationLengths_nonempty x
  ⟨(m : ℝ) / (m : ℝ), m, hm, m, hm, rfl⟩
/-- In a bounded factorization additive monoid, the set of real length ratios of a non-unit `x` is
bounded above in `ℝ`. -/
theorem bddAbove_addElementElasticityRealSet {M : Type*} [AddCommMonoid M]
    [IsBoundedFactorizationAddMonoid M] {x : M} (hx : ¬ IsAddUnit x) :
    BddAbove {r : ℝ | ∃ m ∈ addFactorizationLengths x, ∃ n ∈ addFactorizationLengths x,
      r = (m : ℝ) / (n : ℝ)} :=
  (isGreatest_addElementElasticityRealSet hx).bddAbove
/-- In a bounded factorization additive monoid, for any non-unit `x : M`,
`(addElementElasticity x).toReal` equals the `ℝ`-supremum of length ratios `m / n`. -/
theorem toReal_addElementElasticity_eq_sSup {M : Type*} [AddCommMonoid M]
    [IsBoundedFactorizationAddMonoid M] {x : M} (hx : ¬ IsAddUnit x) :
    (addElementElasticity x).toReal =
      sSup {r : ℝ | ∃ m ∈ addFactorizationLengths x, ∃ n ∈ addFactorizationLengths x,
        r = (m : ℝ) / (n : ℝ)} := by
  rw [(isGreatest_addElementElasticityRealSet hx).csSup_eq,
    addElementElasticity_eq_sSup_div_sInf, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
private lemma atomSumSet_eq_realSet {M : Type*} [AddCommMonoid M] [Subsingleton (AddUnits M)]
    (x : M) :
    {r : ℝ | ∃ (m n : ℕ) (a : Fin m → M) (b : Fin n → M),
      (∀ i, a i ∈ addAtomSet M) ∧ (∀ j, b j ∈ addAtomSet M) ∧
        x = ∑ i, a i ∧ x = ∑ j, b j ∧ r = (m : ℝ) / (n : ℝ)} =
    {r : ℝ | ∃ m ∈ addFactorizationLengths x, ∃ n ∈ addFactorizationLengths x,
      r = (m : ℝ) / (n : ℝ)} := by
  ext r; simp only [Set.mem_ofPred_eq, mem_addFactorizationLengths_iff_exists_fin_sum]
  exact ⟨fun ⟨m, n, a, b, ha, hb, hxa, hxb, hr⟩ ↦
      ⟨m, ⟨a, ha, hxa.symm⟩, n, ⟨b, hb, hxb.symm⟩, hr⟩,
    fun ⟨m, ⟨a, ha, hxa⟩, n, ⟨b, hb, hxb⟩, hr⟩ ↦ ⟨m, n, a, b, ha, hb, hxa.symm, hxb.symm, hr⟩⟩
/-- In a pointed atomic additive monoid, the set of real length ratios over indexed atom-sum
factorizations of `x` is nonempty. -/
theorem addElementElasticityAtomSumSet_nonempty {M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [IsAtomicAddMonoid M] (x : M) :
    {r : ℝ | ∃ (m n : ℕ) (a : Fin m → M) (b : Fin n → M),
      (∀ i, a i ∈ addAtomSet M) ∧ (∀ j, b j ∈ addAtomSet M) ∧
        x = ∑ i, a i ∧ x = ∑ j, b j ∧ r = (m : ℝ) / (n : ℝ)}.Nonempty := by
  rw [atomSumSet_eq_realSet]; exact addElementElasticityRealSet_nonempty x
/-- In a pointed bounded factorization additive monoid, the set of real length ratios over indexed
atom-sum factorizations of a nonzero element `x` is bounded above in `ℝ`. -/
theorem bddAbove_addElementElasticityAtomSumSet {M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [IsBoundedFactorizationAddMonoid M] {x : M} (hx : x ≠ 0) :
    BddAbove {r : ℝ | ∃ (m n : ℕ) (a : Fin m → M) (b : Fin n → M),
      (∀ i, a i ∈ addAtomSet M) ∧ (∀ j, b j ∈ addAtomSet M) ∧
        x = ∑ i, a i ∧ x = ∑ j, b j ∧ r = (m : ℝ) / (n : ℝ)} := by
  rw [atomSumSet_eq_realSet]
  exact bddAbove_addElementElasticityRealSet (by rwa [isAddUnit_iff_eq_zero])
/-- In a pointed bounded factorization additive monoid, for every nonzero `x : M`,
`(addElementElasticity x).toReal` equals the `ℝ`-supremum of ratios `m / n` over all pairs of
indexed atom decompositions `x = ∑ i, a i = ∑ j, b j`. -/
theorem toReal_addElementElasticity_eq_sSup_atomSum {M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [IsBoundedFactorizationAddMonoid M] {x : M} (hx : x ≠ 0) :
    (addElementElasticity x).toReal =
      sSup {r : ℝ | ∃ (m n : ℕ) (a : Fin m → M) (b : Fin n → M),
        (∀ i, a i ∈ addAtomSet M) ∧ (∀ j, b j ∈ addAtomSet M) ∧
          x = ∑ i, a i ∧ x = ∑ j, b j ∧ r = (m : ℝ) / (n : ℝ)} := by
  rw [atomSumSet_eq_realSet]
  exact toReal_addElementElasticity_eq_sSup (by rwa [isAddUnit_iff_eq_zero])
/-- When `M` has at least one non-unit, the set of real element elasticities over non-units is
nonempty. -/
theorem addMonoidElasticityRealSet_nonempty {M : Type*} [AddCommMonoid M]
    (h : ∃ x : M, ¬ IsAddUnit x) :
    {r : ℝ | ∃ x : M, ¬ IsAddUnit x ∧ r = (addElementElasticity x).toReal}.Nonempty :=
  let ⟨x, hx⟩ := h; ⟨(addElementElasticity x).toReal, x, hx, rfl⟩
/-- When `addMonoidElasticity M < ⊤`, the set of real element elasticities over non-units is
bounded above by `(addMonoidElasticity M).toReal`. -/
theorem bddAbove_addMonoidElasticityRealSet {M : Type*} [AddCommMonoid M]
    (hfin : addMonoidElasticity M < ⊤) :
    BddAbove {r : ℝ | ∃ x : M, ¬ IsAddUnit x ∧ r = (addElementElasticity x).toReal} :=
  ⟨(addMonoidElasticity M).toReal, fun _ ⟨_, hx, hr⟩ ↦
    hr ▸ ENNReal.toReal_mono hfin.ne (addElementElasticity_le_addMonoidElasticity hx)⟩
/-- When `M` has a non-unit and `addMonoidElasticity M < ⊤`, `(addMonoidElasticity M).toReal`
equals the `ℝ`-supremum of `(addElementElasticity x).toReal` over all non-units `x : M`. -/
theorem toReal_addMonoidElasticity_eq_sSup {M : Type*} [AddCommMonoid M]
    (h : ∃ x : M, ¬ IsAddUnit x) (hfin : addMonoidElasticity M < ⊤) :
    (addMonoidElasticity M).toReal =
      sSup {r : ℝ | ∃ x : M, ¬ IsAddUnit x ∧ r = (addElementElasticity x).toReal} := by
  let S : Set ℝ := {r : ℝ | ∃ x : M, ¬ IsAddUnit x ∧ r = (addElementElasticity x).toReal}
  have hne : S.Nonempty := addMonoidElasticityRealSet_nonempty h
  have hbdd : BddAbove S := bddAbove_addMonoidElasticityRealSet hfin
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨_, hx, hr⟩ ↦
    hr ▸ ENNReal.toReal_mono hfin.ne (addElementElasticity_le_addMonoidElasticity hx))
  obtain ⟨x₀, hx₀⟩ := h
  have h0_le : 0 ≤ sSup S := le_trans ENNReal.toReal_nonneg (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  have hle_ofReal : addMonoidElasticity M ≤ ENNReal.ofReal (sSup S) :=
    addMonoidElasticity_le_iff.mpr fun x hx ↦ by
      have hx_lt := lt_of_le_of_lt (addElementElasticity_le_addMonoidElasticity hx) hfin
      rw [← ENNReal.ofReal_toReal hx_lt.ne]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨x, hx, rfl⟩)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ofReal).trans_eq
    (ENNReal.toReal_ofReal h0_le)
/-- When `addMonoidElasticity M < ⊤`, `M` has acceptable elasticity if and only if some non-unit
`x : M` satisfies `(addElementElasticity x).toReal = (addMonoidElasticity M).toReal`. -/
theorem hasAcceptableAddElasticity_iff_toReal {M : Type*} [AddCommMonoid M]
    (hfin : addMonoidElasticity M < ⊤) :
    HasAcceptableAddElasticity M ↔
      ∃ x : M, ¬ IsAddUnit x ∧
        (addElementElasticity x).toReal = (addMonoidElasticity M).toReal := by
  rw [hasAcceptableAddElasticity_iff]
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  have hx_lt := lt_of_le_of_lt (addElementElasticity_le_addMonoidElasticity hx) hfin
  exact (ENNReal.toReal_eq_toReal_iff' hx_lt.ne hfin.ne).symm
end BFMAndRealSup

end AddCommMonoid

/-! ### Strongly Reduced Presentations and the Rosales–García-Sánchez–García-García Formula -/

namespace AddCommMonoid

section Presentations

variable {M : Type*} [AddCommMonoid M] {t : ℕ}

private def evalVecHom (a : Fin t → M) : (Fin t → ℕ) →+ M where
  toFun α := ∑ i, α i • a i
  map_zero' := by simp
  map_add' _ _ := by simp [add_nsmul, Finset.sum_add_distrib]

private def lenVecHom (t : ℕ) : (Fin t → ℕ) →+ ℕ where
  toFun α := ∑ i, α i
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

/-- The presentation lattice `Λ_a ≤ (Fin t → ℤ)` generated by exponent differences `α - β` of
relations `∑ i, α i • a i = ∑ i, β i • a i` for `a : Fin t → M`. -/
def presentationLattice (a : Fin t → M) : AddSubgroup (Fin t → ℤ) :=
  AddSubgroup.closure
    {v : Fin t → ℤ | ∃ α β : Fin t → ℕ,
      (∑ i, α i • a i = ∑ i, β i • a i) ∧ v = fun i ↦ (α i : ℤ) - (β i : ℤ)}
/-- Definitional unfolding of `AddCommMonoid.presentationLattice`. -/
lemma presentationLattice_def (a : Fin t → M) :
    presentationLattice a =
      AddSubgroup.closure
        {v : Fin t → ℤ | ∃ α β : Fin t → ℕ,
          (∑ i, α i • a i = ∑ i, β i • a i) ∧ v = fun i ↦ (α i : ℤ) - (β i : ℤ)} := rfl

/-- Every element of `presentationLattice a` writes directly as `(U i : ℤ) - (V i : ℤ)` for some
`U V : Fin t → ℕ` satisfying `∑ i, U i • a i = ∑ i, V i • a i`. -/
@[grind =] theorem mem_presentationLattice_iff {a : Fin t → M} {v : Fin t → ℤ} :
    v ∈ presentationLattice a ↔
      ∃ U V : Fin t → ℕ,
        (∑ i, U i • a i = ∑ i, V i • a i) ∧ v = fun i ↦ (U i : ℤ) - (V i : ℤ) := by
  refine ⟨fun hv ↦ ?_, fun h ↦ AddSubgroup.subset_closure h⟩
  induction hv using AddSubgroup.closure_induction with
  | mem _ hw => exact hw
  | zero => exact ⟨0, 0, rfl, by ext; simp⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨Ux, Vx, hx, rfl⟩ := ihx; obtain ⟨Uy, Vy, hy, rfl⟩ := ihy
    exact ⟨Ux + Uy, Vx + Vy,
      by simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hx, hy],
      by ext i; simp only [Pi.add_apply]; push_cast; ring⟩
  | neg _ _ ihx =>
    obtain ⟨Ux, Vx, hx, rfl⟩ := ihx; exact ⟨Vx, Ux, hx.symm, by ext i; simp⟩

/-- Over any nontrivial commutative ring `R`, `presentationLattice a` coincides with the additive
subgroup generated by exponent differences of pure binomials `X^α - X^β` in
`TauCeti.toricIdeal R a`. -/
theorem presentationLattice_eq_closure_toricIdeal (R : Type*) [CommRing R] [Nontrivial R]
    (a : Fin t → M) :
    presentationLattice a =
      AddSubgroup.closure
        {v : Fin t → ℤ | ∃ α β : Fin t →₀ ℕ,
          MvPolynomial.monomial α (1 : R) - MvPolynomial.monomial β 1 ∈ TauCeti.toricIdeal R a ∧
            v = fun i ↦ (α i : ℤ) - (β i : ℤ)} := by
  rw [presentationLattice_def]; congr 1; ext v
  have hlc : ∀ u : Fin t →₀ ℕ, Finsupp.linearCombination ℕ a u = ∑ i : Fin t, u i • a i :=
    fun u ↦ by
      rw [Finsupp.linearCombination_apply]
      exact Finsupp.sum_fintype u (fun i n ↦ n • a i) (fun _ ↦ zero_nsmul _)
  simp only [Set.mem_ofPred_eq, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff, hlc]
  exact ⟨fun ⟨α, β, hsum, hv⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm α,
      Finsupp.equivFunOnFinite.symm β, hsum, hv⟩,
    fun ⟨α, β, hsum, hv⟩ ↦ ⟨α, β, hsum, hv⟩⟩

/-- A presentation `a : Fin t → M` is *strongly reduced* if `presentationLattice a` meets the
nonnegative orthant `Fin t → ℕ` only at `0`. -/
def IsStronglyReducedPresentation (a : Fin t → M) : Prop :=
  ∀ α : Fin t → ℕ, (fun i ↦ (α i : ℤ)) ∈ presentationLattice a → α = 0
/-- Definitional unfolding of `AddCommMonoid.IsStronglyReducedPresentation`. -/
lemma isStronglyReducedPresentation_def (a : Fin t → M) :
    IsStronglyReducedPresentation a =
      (∀ α : Fin t → ℕ, (fun i ↦ (α i : ℤ)) ∈ presentationLattice a → α = 0) := rfl
/-- Equivalence characterization of `AddCommMonoid.IsStronglyReducedPresentation`. -/
@[grind =] lemma isStronglyReducedPresentation_iff {a : Fin t → M} :
    IsStronglyReducedPresentation a ↔
      ∀ α : Fin t → ℕ, (fun i ↦ (α i : ℤ)) ∈ presentationLattice a → α = 0 := Iff.rfl

/-- **Positive weight criterion**: if there exists an additive homomorphism `w : M →+ ℕ` taking a
strictly positive value on every `a i`, then `IsStronglyReducedPresentation a` holds. -/
theorem isStronglyReducedPresentation_of_pos_weight {a : Fin t → M} (w : M →+ ℕ)
    (hw : ∀ i : Fin t, 0 < w (a i)) : IsStronglyReducedPresentation a := by
  intro α hα
  obtain ⟨U, V, hUV, heq⟩ := mem_presentationLattice_iff.mp hα
  have hU : ∀ i : Fin t, U i = α i + V i := fun i ↦ by have := congrFun heq i; omega
  have hw_eq : w (∑ i, U i • a i) = w (∑ i, V i • a i) := congrArg w hUV
  simp only [map_sum, map_nsmul, smul_eq_mul] at hw_eq
  have hsplit : ∑ i : Fin t, U i * w (a i) =
      (∑ i : Fin t, α i * w (a i)) + ∑ i : Fin t, V i * w (a i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hU i, Nat.add_mul]
  rw [hsplit] at hw_eq
  have hzero : ∑ i : Fin t, α i * w (a i) = 0 := by omega
  ext i
  exact (Nat.mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hzero) i (Finset.mem_univ i))).resolve_right
    (hw i).ne'

/-- The additive submonoid of pairs `(α, β) : (Fin t → ℕ) × (Fin t → ℕ)` whose difference
`α - β` belongs to `presentationLattice a`. -/
def presentationPairSubmonoid (a : Fin t → M) : AddSubmonoid ((Fin t → ℕ) × (Fin t → ℕ)) where
  carrier := {p | (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) ∈ presentationLattice a}
  zero_mem' := by
    change (fun _ : Fin t ↦ ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) ∈ presentationLattice a
    have h0 : (fun _ : Fin t ↦ ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 0 := by ext; simp
    rw [h0]; exact (presentationLattice a).zero_mem
  add_mem' {p q} hp hq := by
    change (fun i ↦ (((p + q).1 i : ℕ) : ℤ) - (((p + q).2 i : ℕ) : ℤ)) ∈ presentationLattice a
    have heq : (fun i ↦ (((p + q).1 i : ℕ) : ℤ) - (((p + q).2 i : ℕ) : ℤ)) =
        (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) + (fun i ↦ (q.1 i : ℤ) - (q.2 i : ℤ)) := by
      ext i; simp; ring
    rw [heq]; exact (presentationLattice a).add_mem hp hq
/-- Definitional unfolding of `AddCommMonoid.presentationPairSubmonoid`. -/
lemma presentationPairSubmonoid_def (a : Fin t → M) :
    (presentationPairSubmonoid a : Set ((Fin t → ℕ) × (Fin t → ℕ))) =
      {p | (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) ∈ presentationLattice a} := rfl
/-- Membership characterization for `AddCommMonoid.presentationPairSubmonoid`. -/
@[simp, grind =]
lemma mem_presentationPairSubmonoid_iff {a : Fin t → M} {p : (Fin t → ℕ) × (Fin t → ℕ)} :
    p ∈ presentationPairSubmonoid a ↔
      (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) ∈ presentationLattice a := Iff.rfl

/-- By Dickson's lemma (`AddSubmonoid.fg_of_subtractive`), `presentationPairSubmonoid a` is a
finitely generated submonoid of `(Fin t → ℕ) × (Fin t → ℕ)`. -/
theorem fg_presentationPairSubmonoid (a : Fin t → M) : (presentationPairSubmonoid a).FG := by
  refine AddSubmonoid.fg_of_subtractive fun p hp q hpq ↦ ?_
  rw [mem_presentationPairSubmonoid_iff] at hp hpq ⊢
  have heq : (fun i ↦ (q.1 i : ℤ) - (q.2 i : ℤ)) =
      (fun i ↦ (((p + q).1 i : ℕ) : ℤ) - (((p + q).2 i : ℕ) : ℤ)) -
        (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) := by ext i; simp; ring
  rw [heq]; exact (presentationLattice a).sub_mem hpq hp
/-- Finite generation instance on `presentationPairSubmonoid a`. -/
instance instAddMonoidFGPresentationPairSubmonoid (a : Fin t → M) :
    AddMonoid.FG (presentationPairSubmonoid a) :=
  (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (fg_presentationPairSubmonoid a)
/-- `presentationPairSubmonoid a` is an affine additive monoid. -/
theorem isAffineAddMonoid_presentationPairSubmonoid (a : Fin t → M) :
    IsAffineAddMonoid (presentationPairSubmonoid a) :=
  (fg_presentationPairSubmonoid a).isAffineAddMonoid
/-- Affine additive monoid instance on `presentationPairSubmonoid a`. -/
instance instIsAffineAddMonoidPresentationPairSubmonoid (a : Fin t → M) :
    IsAffineAddMonoid (presentationPairSubmonoid a) :=
  isAffineAddMonoid_presentationPairSubmonoid a
/-- Every diagonal basis pair `(Pi.single i 1, Pi.single i 1)` lies in
`presentationPairSubmonoid a`. -/
theorem single_pair_mem_presentationPairSubmonoid (a : Fin t → M) (i : Fin t) :
    (Pi.single i 1, Pi.single i 1) ∈ presentationPairSubmonoid a := by
  let e : Fin t → ℕ := Pi.single i 1
  have h0 : (fun j : Fin t ↦ (e j : ℤ) - (e j : ℤ)) = 0 := funext fun _ ↦ sub_self _
  rw [mem_presentationPairSubmonoid_iff, h0]; exact (presentationLattice a).zero_mem
/-- Under `IsStronglyReducedPresentation a`, every nonzero element of `presentationPairSubmonoid a`
has strictly positive first-component coordinate sum. -/
theorem IsStronglyReducedPresentation.sum_fst_pos {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) {p : presentationPairSubmonoid a} (hp : p ≠ 0) :
    0 < ∑ i, p.1.1 i := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hp ?_
  have hp1 : p.1.1 = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
  have hneg := (presentationLattice a).neg_mem p.2
  have hmem2 : (fun i ↦ (p.1.2 i : ℤ)) ∈ presentationLattice a := by
    convert hneg using 1; ext i; rw [hp1]; simp
  exact Subtype.ext (Prod.ext hp1 (ha p.1.2 hmem2))
/-- Under `IsStronglyReducedPresentation a`, every nonzero element of `presentationPairSubmonoid a`
has strictly positive second-component coordinate sum. -/
theorem IsStronglyReducedPresentation.sum_snd_pos {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) {p : presentationPairSubmonoid a} (hp : p ≠ 0) :
    0 < ∑ i, p.1.2 i := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hp ?_
  have hp2 : p.1.2 = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
  have hp_mem : (fun i ↦ (p.1.1 i : ℤ) - (p.1.2 i : ℤ)) ∈ presentationLattice a := p.2
  have hmem1 : (fun i ↦ (p.1.1 i : ℤ)) ∈ presentationLattice a := by
    convert hp_mem using 1; ext i; rw [hp2]; simp
  exact Subtype.ext (Prod.ext (ha p.1.1 hmem1) hp2)
/-- Under `IsStronglyReducedPresentation a`, every diagonal basis pair
`(Pi.single i 1, Pi.single i 1)` belongs to the Hilbert basis of `presentationPairSubmonoid a`. -/
theorem IsStronglyReducedPresentation.single_pair_mem_hilbertBasis {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) (i : Fin t) :
    (⟨(Pi.single i 1, Pi.single i 1), single_pair_mem_presentationPairSubmonoid a i⟩ :
      presentationPairSubmonoid a) ∈
        AffineAddMonoid.hilbertBasis (presentationPairSubmonoid a) := by
  rw [AffineAddMonoid.mem_hilbertBasis_iff, addIrreducible_iff_of_subsingleton_addUnits]
  refine ⟨fun h0 ↦ ?_, fun q r hqr ↦ ?_⟩
  · have : (1 : ℕ) = 0 := by
      simpa using congrFun (congrArg (fun z : presentationPairSubmonoid a ↦ z.1.1) h0) i
    omega
  · have hsum1 : 1 = (∑ j, q.1.1 j) + ∑ j, r.1.1 j := by
      simpa [Finset.sum_add_distrib] using congrArg (fun f : Fin t → ℕ ↦ ∑ j, f j)
        (congrArg (fun z : presentationPairSubmonoid a ↦ z.1.1) hqr)
    exact if hq : q = 0 then Or.inl hq else Or.inr (by_contra fun hr ↦ by
      have := ha.sum_fst_pos hq; have := ha.sum_fst_pos hr; omega)
/-- Under `IsStronglyReducedPresentation a` and `[NeZero t]`, the Hilbert basis of
`presentationPairSubmonoid a` is nonempty. -/
theorem IsStronglyReducedPresentation.hilbertBasis_presentationPairSubmonoid_nonempty
    [NeZero t] {a : Fin t → M} (ha : IsStronglyReducedPresentation a) :
    (AffineAddMonoid.hilbertBasis (presentationPairSubmonoid a)).Nonempty :=
  ⟨_, ha.single_pair_mem_hilbertBasis ⟨0, NeZero.pos t⟩⟩
/-- Under `IsStronglyReducedPresentation a`, there exists `C ≥ 1` such that
`∑ i, α i ≤ C * ∑ i, β i` for all `(α, β) ∈ presentationPairSubmonoid a`. -/
theorem IsStronglyReducedPresentation.exists_pos_nat_bound {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ α β : Fin t → ℕ,
      (α, β) ∈ presentationPairSubmonoid a → ∑ i, α i ≤ C * ∑ i, β i := by
  let H := AffineAddMonoid.hilbertBasis (presentationPairSubmonoid a)
  let C : ℕ := max 1 (H.sup fun q ↦ ∑ i, q.1.1 i)
  refine ⟨C, le_max_left _ _, fun α β hmem ↦ ?_⟩
  have hp_mem : (⟨(α, β), hmem⟩ : presentationPairSubmonoid a) ∈
      AddSubmonoid.closure (H : Set (presentationPairSubmonoid a)) := by
    rw [AffineAddMonoid.closure_hilbertBasis]; trivial
  refine AddSubmonoid.closure_induction
    (motive := fun x _ ↦ ∑ i, x.1.1 i ≤ C * ∑ i, x.1.2 i) ?_ (by simp)
    (fun u v _ _ _ _ ↦ by
      change ∑ i, (u.1.1 i + v.1.1 i) ≤ C * ∑ i, (u.1.2 i + v.1.2 i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Nat.mul_add]; omega) hp_mem
  intro q hq
  have hq2 : 1 ≤ ∑ i, q.1.2 i :=
    ha.sum_snd_pos (AffineAddMonoid.mem_hilbertBasis_iff.mp hq).ne_zero
  have hq1 : ∑ i, q.1.1 i ≤ C :=
    le_trans (Finset.le_sup (f := fun r : presentationPairSubmonoid a ↦ ∑ i, r.1.1 i) hq)
      (le_max_right _ _)
  exact le_trans (by omega : ∑ i, q.1.1 i ≤ C * 1) (Nat.mul_le_mul_left C hq2)
private lemma mem_closure_range_iff_exists_sum_nsmul (a : Fin t → M) (x : M) :
    x ∈ AddSubmonoid.closure (Set.range a) ↔ ∃ α : Fin t → ℕ, ∑ i, α i • a i = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨α, hα⟩ ↦ hα ▸ AddSubmonoid.sum_mem _ fun i _ ↦
    AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) (α i)⟩
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hs => obtain ⟨i, rfl⟩ := hs; exact ⟨Pi.single i 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ihu ihv =>
    obtain ⟨α, rfl⟩ := ihu; obtain ⟨β, rfl⟩ := ihv
    exact ⟨α + β, by simp [add_nsmul, Finset.sum_add_distrib]⟩
/-- Under `IsStronglyReducedPresentation a`, the generated submonoid
`AddSubmonoid.closure (Set.range a)` is pointed (`Subsingleton (AddUnits _)`). -/
theorem IsStronglyReducedPresentation.subsingleton_addUnits_closure {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) :
    Subsingleton (AddUnits (AddSubmonoid.closure (Set.range a))) := by
  rw [subsingleton_addUnits_iff]; intro u v huv
  obtain ⟨α, hα⟩ := (mem_closure_range_iff_exists_sum_nsmul a u.1).mp u.2
  obtain ⟨β, hβ⟩ := (mem_closure_range_iff_exists_sum_nsmul a v.1).mp v.2
  have hsum0 : ∑ i, (α + β) i • a i = ∑ i, (0 : Fin t → ℕ) i • a i := by
    simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hα, hβ, Pi.zero_apply,
      zero_nsmul, Finset.sum_const_zero]
    exact congrArg Subtype.val huv
  have hαβ0 : α + β = 0 := ha (α + β)
    (AddSubgroup.subset_closure ⟨α + β, 0, hsum0, by ext i; simp⟩)
  have hα0 : α = 0 := funext fun i ↦ by
    change α i = 0
    have hi : α i + β i = 0 := by simpa using congrFun hαβ0 i
    omega
  exact Subtype.ext (by rw [← hα, hα0]; simp)
private lemma addIrreducible_mem_of_submonoid_closure {N : Type*} [AddCommMonoid N] {T : Set N}
    (hunits : Subsingleton (AddUnits (AddSubmonoid.closure T)))
    {b : AddSubmonoid.closure T} (hb : AddIrreducible b) : b.1 ∈ T := by
  let _ := hunits
  have hmem : ∀ (y : N) (hy : y ∈ AddSubmonoid.closure T),
      AddIrreducible (⟨y, hy⟩ : AddSubmonoid.closure T) → y ∈ T := fun y hy ↦ by
    induction hy using AddSubmonoid.closure_induction with
    | mem _ hs => exact fun _ ↦ hs
    | zero => exact fun h0 ↦ absurd h0 not_addIrreducible_zero
    | add u v hu hv ihu ihv =>
      intro huv
      rcases (addIrreducible_iff_of_subsingleton_addUnits.mp huv).2 ⟨u, hu⟩ ⟨v, hv⟩ rfl with
        hu0 | hv0
      · have hu' : u = 0 := congrArg Subtype.val hu0
        subst hu'; simpa using ihv (by simpa using huv)
      · have hv' : v = 0 := congrArg Subtype.val hv0
        subst hv'; simpa using ihu (by simpa using huv)
  exact hmem b.1 b.2 hb
private lemma exists_exp_of_mem_addFactorizationLengths_closure {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) {x : AddSubmonoid.closure (Set.range a)} {m : ℕ}
    (hm : m ∈ addFactorizationLengths x) :
    ∃ α : Fin t → ℕ, (∑ i, α i • a i = x.1) ∧ ∑ i, α i = m := by
  let S := AddSubmonoid.closure (Set.range a)
  let _ : Subsingleton (AddUnits S) := ha.subsingleton_addUnits_closure
  obtain ⟨f, hf_atom, hf_sum⟩ := mem_addFactorizationLengths_iff_exists_fin_sum.mp hm
  have hex : ∀ k : Fin m, ∃ i : Fin t, a i = (f k).1 := fun k ↦
    addIrreducible_mem_of_submonoid_closure ha.subsingleton_addUnits_closure
      (mem_addAtomSet_iff.mp (hf_atom k))
  choose idx hidx using hex
  let α : Fin t → ℕ := ∑ k : Fin m, Pi.single (idx k) 1
  refine ⟨α, ?_, ?_⟩
  · change evalVecHom a α = x.1; rw [map_sum]
    have h1 : ∑ k : Fin m, evalVecHom a (Pi.single (idx k) 1) = ∑ k : Fin m, (f k).1 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [evalVecHom, hidx k]
    rw [h1, ← hf_sum]; exact (map_sum S.subtype f Finset.univ).symm
  · change lenVecHom t α = m; rw [map_sum]; simp [lenVecHom]
/-- Under `IsStronglyReducedPresentation a`, `AddSubmonoid.closure (Set.range a)` is an atomic
additive monoid. -/
theorem IsStronglyReducedPresentation.isAtomicAddMonoid_closure {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) :
    IsAtomicAddMonoid (AddSubmonoid.closure (Set.range a)) := by
  let S := AddSubmonoid.closure (Set.range a)
  let _ : Subsingleton (AddUnits S) := ha.subsingleton_addUnits_closure
  obtain ⟨C, _, hC⟩ := ha.exists_pos_nat_bound
  have hno_chain : ¬ ∃ f : ℕ → S, ∀ n : ℕ, ∃ d : S, ¬ IsAddUnit d ∧ f n = f (n + 1) + d := by
    rintro ⟨f, hf⟩
    choose d hd hfd using hf
    obtain ⟨β₀, hβ₀⟩ := (mem_closure_range_iff_exists_sum_nsmul a (f 0).1).mp (f 0).2
    let B : ℕ := C * ∑ i, β₀ i
    have hchain : ∀ k : ℕ, ∃ γ : Fin t → ℕ,
        k ≤ ∑ i, γ i ∧ (∑ i, γ i • a i) + (f k).1 = (f 0).1 := fun k ↦ by
      induction k with
      | zero => exact ⟨0, Nat.zero_le _, by simp⟩
      | succ k ih =>
        obtain ⟨γ, hγlen, hγeq⟩ := ih
        obtain ⟨δ, hδ⟩ := (mem_closure_range_iff_exists_sum_nsmul a (d k).1).mp (d k).2
        have hδ_pos : 0 < ∑ i, δ i := Nat.pos_of_ne_zero fun h0 ↦ hd k (by
          have hδ0 : δ = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
          rw [isAddUnit_iff_eq_zero]; apply Subtype.ext; rw [← hδ, hδ0]; simp)
        refine ⟨γ + δ, by simp only [Pi.add_apply, Finset.sum_add_distrib]; omega, ?_⟩
        have hfk : (f k).1 = (f (k + 1)).1 + (d k).1 := congrArg Subtype.val (hfd k)
        simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hδ]
        rw [add_assoc, add_comm (d k).1 (f (k + 1)).1, ← hfk, hγeq]
    obtain ⟨γ, hγlen, hγeq⟩ := hchain (B + 1)
    obtain ⟨η, hη⟩ := (mem_closure_range_iff_exists_sum_nsmul a (f (B + 1)).1).mp (f (B + 1)).2
    have hmem : (γ + η, β₀) ∈ presentationPairSubmonoid a :=
      AddSubgroup.subset_closure ⟨γ + η, β₀, by
        simp [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hη, hγeq, hβ₀], rfl⟩
    have hle := hC (γ + η) β₀ hmem
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hle; omega
  have hwf : WellFounded (fun y x : S ↦ ∃ d : S, ¬ IsAddUnit d ∧ x = y + d) := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    exact ⟨fun ⟨f, hf⟩ ↦ hno_chain ⟨f, hf⟩⟩
  refine ⟨fun x₀ hx₀ ↦ hwf.induction
    (C := fun x : S ↦ ¬ IsAddUnit x → (addFactorizationsOf x).Nonempty)
    x₀ (fun x ih hx ↦ ?_) hx₀⟩
  by_cases hirr : AddIrreducible x
  · rw [PaperLib.AddIrreducible.addFactorizationsOf_eq hirr]
    exact Set.singleton_nonempty _
  · rw [addIrreducible_iff] at hirr
    push Not at hirr
    obtain ⟨u, v, huv, hu, hv⟩ := hirr hx
    obtain ⟨zu, hzu⟩ := ih u ⟨v, hv, huv⟩ hu
    obtain ⟨zv, hzv⟩ := ih v ⟨u, hu, huv.trans (add_comm u v)⟩ hv
    exact ⟨zu + zv, huv ▸ add_mem_addFactorizationsOf_add hzu hzv⟩

/-- Under `IsStronglyReducedPresentation a`, `AddSubmonoid.closure (Set.range a)` is a finite
factorization additive monoid. -/
theorem IsStronglyReducedPresentation.isFiniteFactorizationAddMonoid_closure {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) :
    IsFiniteFactorizationAddMonoid (AddSubmonoid.closure (Set.range a)) := by
  classical
  let S := AddSubmonoid.closure (Set.range a)
  let _ : Subsingleton (AddUnits S) := ha.subsingleton_addUnits_closure
  let _ : IsAtomicAddMonoid S := ha.isAtomicAddMonoid_closure
  obtain ⟨C, _, hC⟩ := ha.exists_pos_nat_bound
  have _ : Finite {r : ReducedAddMonoid S // AddIrreducible r} := by
    let aS : Fin t → S := fun i ↦ ⟨a i, AddSubmonoid.subset_closure (Set.mem_range_self i)⟩
    have hsurj : ∀ r : {r : ReducedAddMonoid S // AddIrreducible r},
        ∃ i : Fin t, toReduced (aS i) = r.1 := fun r ↦ by
      let b : S := (toReducedEquiv S).symm r.1
      have hb_irr : AddIrreducible b := by
        rw [← addIrreducible_toReduced_iff, toReduced_toReducedEquiv_symm]; exact r.2
      obtain ⟨i, hi⟩ := addIrreducible_mem_of_submonoid_closure
        ha.subsingleton_addUnits_closure hb_irr
      exact ⟨i, by rw [show aS i = b from Subtype.ext hi, toReduced_toReducedEquiv_symm]⟩
    choose idx hidx using hsurj
    exact Finite.of_injective idx fun r₁ r₂ heq ↦ Subtype.ext
      ((hidx r₁).symm.trans ((congrArg (fun i ↦ toReduced (aS i)) heq).trans (hidx r₂)))
  refine { finite_factorizations := fun x ↦ ?_ }
  obtain ⟨β, hβ⟩ := (mem_closure_range_iff_exists_sum_nsmul a x.1).mp x.2
  let B : ℕ := C * ∑ i, β i
  have hbound : ∀ z ∈ addFactorizationsOf x,
      ∀ r : {r : ReducedAddMonoid S // AddIrreducible r}, z r ≤ B := fun z hz r ↦ by
    obtain ⟨α, hαx, hαlen⟩ :=
      exists_exp_of_mem_addFactorizationLengths_closure ha
        (mem_addFactorizationLengths_iff.mpr ⟨z, hz, rfl⟩)
    have hmem : (α, β) ∈ presentationPairSubmonoid a :=
      mem_presentationPairSubmonoid_iff.mpr
        (AddSubgroup.subset_closure ⟨α, β, hαx.trans hβ.symm, rfl⟩)
    have hlen_le : addFactorizationLength S z ≤ B := hαlen ▸ hC α β hmem
    by_cases hr : r ∈ z.support
    · exact le_trans (by
        rw [addFactorizationLength_apply, Finsupp.sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr) hlen_le
    · rw [Finsupp.notMem_support_iff.mp hr]; exact Nat.zero_le B
  let φ : addFactorizationsOf x →
      ({r : ReducedAddMonoid S // AddIrreducible r} → Fin (B + 1)) :=
    fun z r ↦ ⟨z.1 r, Nat.lt_succ_of_le (hbound z.1 z.2 r)⟩
  have _ : Finite (addFactorizationsOf x) := Finite.of_injective φ fun _ _ heq ↦
    Subtype.ext (Finsupp.ext fun r ↦ congrArg Fin.val (congrFun heq r))
  exact Set.toFinite (addFactorizationsOf x)

/-- Under `IsStronglyReducedPresentation a`, `AddSubmonoid.closure (Set.range a)` is a bounded
factorization additive monoid. -/
theorem IsStronglyReducedPresentation.isBoundedFactorizationAddMonoid_closure {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) :
    IsBoundedFactorizationAddMonoid (AddSubmonoid.closure (Set.range a)) := by
  let _ := ha.isFiniteFactorizationAddMonoid_closure; infer_instance

/-- Under `IsStronglyReducedPresentation a`, `AddSubmonoid.closure (Set.range a)` has finite
global monoid elasticity (`addMonoidElasticity _ < ⊤`). -/
theorem IsStronglyReducedPresentation.addMonoidElasticity_closure_lt_top {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) :
    addMonoidElasticity (AddSubmonoid.closure (Set.range a)) < ⊤ := by
  obtain ⟨C, _, hC⟩ := ha.exists_pos_nat_bound
  refine lt_of_le_of_lt ?_ (ENNReal.natCast_lt_top C)
  refine addMonoidElasticity_le_iff.mpr fun x hx ↦ addElementElasticity_le_iff.mpr ?_
  intro m hm n hn
  have hn0 : n ≠ 0 := (pos_of_mem_addFactorizationLengths hx hn).ne'
  obtain ⟨α, hαx, rfl⟩ := exists_exp_of_mem_addFactorizationLengths_closure ha hm
  obtain ⟨β, hβx, rfl⟩ := exists_exp_of_mem_addFactorizationLengths_closure ha hn
  have hmem : (α, β) ∈ presentationPairSubmonoid a :=
    mem_presentationPairSubmonoid_iff.mpr
      (AddSubgroup.subset_closure ⟨α, β, hαx.trans hβx.symm, rfl⟩)
  rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hn0))
    (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hC α β hmem

/-- An indexed family `a : Fin t → M` is a *minimal generating family* if `a` is injective and no
`a i` belongs to the submonoid generated by `{a j | j ≠ i}`. -/
def IsMinimalGeneratingFamily (a : Fin t → M) : Prop :=
  Injective a ∧ ∀ i : Fin t, a i ∉ AddSubmonoid.closure (a '' {j : Fin t | j ≠ i})
/-- Definitional unfolding of `AddCommMonoid.IsMinimalGeneratingFamily`. -/
lemma isMinimalGeneratingFamily_def (a : Fin t → M) :
    IsMinimalGeneratingFamily a =
      (Injective a ∧ ∀ i : Fin t, a i ∉ AddSubmonoid.closure (a '' {j : Fin t | j ≠ i})) := rfl
/-- Equivalence characterization of `AddCommMonoid.IsMinimalGeneratingFamily`. -/
@[grind =] lemma isMinimalGeneratingFamily_iff {a : Fin t → M} :
    IsMinimalGeneratingFamily a ↔
      Injective a ∧ ∀ i : Fin t, a i ∉ AddSubmonoid.closure (a '' {j : Fin t | j ≠ i}) := Iff.rfl

/-- Under `IsStronglyReducedPresentation a`, `IsMinimalGeneratingFamily a` holds if and only if
`a` is injective and the generators `a i` form `addAtomSet (AddSubmonoid.closure (Set.range a))`. -/
theorem IsStronglyReducedPresentation.isMinimalGeneratingFamily_iff_range_eq_addAtomSet
    {a : Fin t → M} (ha : IsStronglyReducedPresentation a) :
    IsMinimalGeneratingFamily a ↔
      Injective a ∧
        Set.range (fun i : Fin t ↦
          (⟨a i, AddSubmonoid.subset_closure (Set.mem_range_self i)⟩ :
            AddSubmonoid.closure (Set.range a))) =
          addAtomSet (AddSubmonoid.closure (Set.range a)) := by
  let S := AddSubmonoid.closure (Set.range a)
  let _ : Subsingleton (AddUnits S) := ha.subsingleton_addUnits_closure
  let aS : Fin t → S := fun i ↦ ⟨a i, AddSubmonoid.subset_closure (Set.mem_range_self i)⟩
  rw [isMinimalGeneratingFamily_iff]
  refine and_congr_right fun hinj ↦ ⟨fun hmin ↦ Set.Subset.antisymm ?_ fun b hb ↦ ?_,
    fun hrange i hai ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    let e : Fin t → ℕ := Pi.single i 1
    rw [mem_addAtomSet_iff, addIrreducible_iff_of_subsingleton_addUnits]
    refine ⟨fun h0 ↦ hmin i ?_, fun u v huv ↦ ?_⟩
    · have hai0 : a i = 0 := congrArg Subtype.val h0
      rw [hai0]; exact zero_mem _
    · obtain ⟨α, hα⟩ := (mem_closure_range_iff_exists_sum_nsmul a u.1).mp u.2
      obtain ⟨β, hβ⟩ := (mem_closure_range_iff_exists_sum_nsmul a v.1).mp v.2
      have hsum : ∑ j : Fin t, (α + β) j • a j = ∑ j : Fin t, e j • a j := by
        simp only [e, Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hα, hβ,
          Pi.single_apply, ite_smul, one_nsmul, zero_nsmul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        exact (congrArg Subtype.val huv).symm
      by_cases hi0 : (α + β) i = 0
      · exfalso; apply hmin i
        have hs := Finset.add_sum_erase Finset.univ (fun j ↦ (α + β) j • a j) (Finset.mem_univ i)
        rw [hi0, zero_nsmul, zero_add] at hs
        have h1 : ∑ j : Fin t, e j • a j = a i := by simp [e]
        rw [← h1, ← hsum, ← hs]
        exact AddSubmonoid.sum_mem _ fun j hj ↦ AddSubmonoid.nsmul_mem _
          (AddSubmonoid.subset_closure
            (⟨j, (Finset.mem_erase.mp hj).1, rfl⟩ : a j ∈ a '' {k : Fin t | k ≠ i})) _
      · have hle_all : ∀ j : Fin t, e j ≤ (α + β) j := fun j ↦ by
          by_cases hji : j = i
          · subst hji; rw [show e j = 1 by simp [e]]; exact Nat.pos_of_ne_zero hi0
          · simp [e, Pi.single_eq_of_ne hji]
        let γ : Fin t → ℕ := fun j ↦ (α + β) j - e j
        have hγ0 : γ = 0 := ha γ (AddSubgroup.subset_closure ⟨α + β, e, hsum, by
          ext j; dsimp only [γ]; have := hle_all j; omega⟩)
        have hαβ_eq : ∀ j : Fin t, α j + β j = e j := fun j ↦ by
          have hj0 : (α + β) j - e j = 0 := congrFun hγ0 j
          have hjle := hle_all j; change α j + β j = e j
          have : (α + β) j = α j + β j := rfl; omega
        have h_i : α i + β i = 1 := by simpa [e] using hαβ_eq i
        rcases (by omega : α i = 0 ∨ β i = 0) with hαi | hβi
        · refine Or.inl (Subtype.ext ?_)
          have hα0 : α = 0 := funext fun j ↦ by
            change α j = 0
            by_cases hji : j = i
            · exact hji ▸ hαi
            · have := hαβ_eq j; simp [e, Pi.single_eq_of_ne hji] at this; omega
          rw [← hα, hα0]; simp
        · refine Or.inr (Subtype.ext ?_)
          have hβ0 : β = 0 := funext fun j ↦ by
            change β j = 0
            by_cases hji : j = i
            · exact hji ▸ hβi
            · have := hαβ_eq j; simp [e, Pi.single_eq_of_ne hji] at this; omega
          rw [← hβ, hβ0]; simp
  · obtain ⟨i, hi⟩ := addIrreducible_mem_of_submonoid_closure
      ha.subsingleton_addUnits_closure (mem_addAtomSet_iff.mp hb)
    exact ⟨i, Subtype.ext hi⟩
  · have hirr : AddIrreducible (aS i) := mem_addAtomSet_iff.mp (hrange ▸ ⟨i, rfl⟩)
    let T : Set S := aS '' {j : Fin t | j ≠ i}
    have hmemT : aS i ∈ AddSubmonoid.closure T := by
      have hlift : ∀ (y : M) (_ : y ∈ AddSubmonoid.closure (a '' {j : Fin t | j ≠ i})),
          ∃ hyS : y ∈ S, (⟨y, hyS⟩ : S) ∈ AddSubmonoid.closure T := fun y hy ↦ by
        induction hy using AddSubmonoid.closure_induction with
        | mem _ hs =>
          obtain ⟨j, hj, rfl⟩ := hs; exact ⟨(aS j).2, AddSubmonoid.subset_closure ⟨j, hj, rfl⟩⟩
        | zero => exact ⟨zero_mem S, zero_mem _⟩
        | add _ _ _ _ ihu ihv =>
          obtain ⟨huS, huT⟩ := ihu; obtain ⟨hvS, hvT⟩ := ihv
          exact ⟨add_mem huS hvS, add_mem huT hvT⟩
      exact (hlift (a i) hai).2
    have hunitsT : Subsingleton (AddUnits (AddSubmonoid.closure T)) := inferInstance
    have hirrT : AddIrreducible (⟨aS i, hmemT⟩ : AddSubmonoid.closure T) := by
      rw [addIrreducible_iff_of_subsingleton_addUnits] at hirr ⊢
      refine ⟨fun h0 ↦ hirr.1 (congrArg Subtype.val h0), fun u v huv ↦ ?_⟩
      rcases hirr.2 u.1 v.1 (congrArg Subtype.val huv) with hu0 | hv0
      · exact Or.inl (Subtype.ext hu0)
      · exact Or.inr (Subtype.ext hv0)
    obtain ⟨j, hj_ne, hji⟩ := addIrreducible_mem_of_submonoid_closure (T := T) hunitsT hirrT
    exact hj_ne (hinj (congrArg Subtype.val hji))

private lemma mem_addFactorizationLengths_closure_iff_of_minimal {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) (hmin : IsMinimalGeneratingFamily a)
    {x : AddSubmonoid.closure (Set.range a)} {m : ℕ} :
    m ∈ addFactorizationLengths x ↔
      ∃ α : Fin t → ℕ, (∑ i, α i • a i = x.1) ∧ ∑ i, α i = m := by
  refine ⟨exists_exp_of_mem_addFactorizationLengths_closure ha, ?_⟩
  rintro ⟨α, hαx, rfl⟩
  let S := AddSubmonoid.closure (Set.range a)
  let aS : Fin t → S := fun i ↦ ⟨a i, AddSubmonoid.subset_closure (Set.mem_range_self i)⟩
  have hrange := ((ha.isMinimalGeneratingFamily_iff_range_eq_addAtomSet).mp hmin).2
  have haS_atom : ∀ i : Fin t, AddIrreducible (aS i) := fun i ↦
    mem_addAtomSet_iff.mp (hrange ▸ ⟨i, rfl⟩)
  have hnsmul_len : ∀ (i : Fin t) (k : ℕ), k ∈ addFactorizationLengths (k • aS i) :=
    fun i k ↦ by
      induction k with
      | zero => simp [addFactorizationLengths_zero]
      | succ k ih =>
        rw [succ_nsmul]
        have h1 : 1 ∈ addFactorizationLengths (aS i) := by
          rw [PaperLib.AddIrreducible.addFactorizationLengths_eq (haS_atom i)]
          exact Set.mem_singleton 1
        simpa [Nat.add_comm] using add_mem_addFactorizationLengths_add ih h1
  have hfinset_len : ∀ s : Finset (Fin t),
      (∑ i ∈ s, α i) ∈ addFactorizationLengths (∑ i ∈ s, α i • aS i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [addFactorizationLengths_zero]
    | insert j s hjs ih =>
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
      exact add_mem_addFactorizationLengths_add (hnsmul_len j (α j)) ih
  have hx_eq : ∑ i : Fin t, α i • aS i = x := Subtype.ext (by
    change S.subtype (∑ i : Fin t, α i • aS i) = x.1
    rw [map_sum]; simpa using hαx)
  simpa [hx_eq] using hfinset_len Finset.univ

private lemma shift_relation_sum_eq {a : Fin t → M} {α β U V : Fin t → ℕ}
    (hUV : ∑ i, U i • a i = ∑ i, V i • a i) (hadd : α + V = β + U) (k : ℕ) :
    ∑ i, (k • α + U) i • a i = ∑ i, (k • β + V) i • a i := by
  change evalVecHom a (k • α + U) = evalVecHom a (k • β + V)
  induction k with
  | zero => simp [evalVecHom, hUV]
  | succ k ih =>
    have hUV' : evalVecHom a U = evalVecHom a V := hUV
    have hadd' : evalVecHom a α + evalVecHom a V = evalVecHom a β + evalVecHom a U := by
      rw [← map_add, hadd, map_add]
    calc
      evalVecHom a ((k + 1) • α + U)
          = evalVecHom a α + evalVecHom a (k • α + U) := by rw [succ_nsmul', add_assoc, map_add]
      _ = evalVecHom a (k • β) + (evalVecHom a α + evalVecHom a V) := by rw [ih, map_add]; abel
      _ = evalVecHom a ((k + 1) • β) + evalVecHom a U := by rw [hadd', succ_nsmul', map_add]; abel
      _ = evalVecHom a ((k + 1) • β + V) := by rw [hUV', ← map_add]

/-- **Rosales–García-Sánchez–García-García Elasticity Formula** (*Semigroup Forum* 68 (2004),
Theorem 15, `ℝ≥0∞` form): for any strongly reduced minimal generating family
`a : Fin t → M`, the monoid elasticity of `AddSubmonoid.closure (Set.range a)` equals the supremum
of `(∑ i, p.1.1 i) / (∑ i, p.1.2 i)` over the Hilbert basis of `presentationPairSubmonoid a`. -/
theorem addMonoidElasticity_closure_eq_iSup_hilbertBasis {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) (hmin : IsMinimalGeneratingFamily a) :
    addMonoidElasticity (AddSubmonoid.closure (Set.range a)) =
      ⨆ p ∈ AffineAddMonoid.hilbertBasis (presentationPairSubmonoid a),
        (∑ i, p.1.1 i : ℝ≥0∞) / (∑ i, p.1.2 i : ℝ≥0∞) := by
  let S := AddSubmonoid.closure (Set.range a)
  let H := AffineAddMonoid.hilbertBasis (presentationPairSubmonoid a)
  let μ : ℝ≥0∞ := ⨆ p ∈ H, (∑ i, p.1.1 i : ℝ≥0∞) / (∑ i, p.1.2 i : ℝ≥0∞)
  refine le_antisymm ?_ ?_
  · have hpair_le : ∀ p : presentationPairSubmonoid a,
        ((∑ i, p.1.1 i : ℕ) : ℝ≥0∞) ≤ μ * ((∑ i, p.1.2 i : ℕ) : ℝ≥0∞) := fun p ↦ by
      have hp_mem : p ∈ AddSubmonoid.closure (H : Set (presentationPairSubmonoid a)) := by
        rw [AffineAddMonoid.closure_hilbertBasis]; trivial
      refine AddSubmonoid.closure_induction
        (motive := fun x _ ↦ ((∑ i, x.1.1 i : ℕ) : ℝ≥0∞) ≤ μ * ((∑ i, x.1.2 i : ℕ) : ℝ≥0∞))
        ?_ (by simp) (fun u v _ _ ihu ihv ↦ ?_) hp_mem
      · intro q hq
        have hq2 : (∑ i, q.1.2 i) ≠ 0 :=
          (ha.sum_snd_pos (AffineAddMonoid.mem_hilbertBasis_iff.mp hq).ne_zero).ne'
        have hle_μ : ((∑ i, q.1.1 i : ℕ) : ℝ≥0∞) / ((∑ i, q.1.2 i : ℕ) : ℝ≥0∞) ≤ μ := by
          rw [Nat.cast_sum, Nat.cast_sum]
          exact le_biSup (fun p : presentationPairSubmonoid a ↦
            (∑ i, p.1.1 i : ℝ≥0∞) / (∑ i, p.1.2 i : ℝ≥0∞)) hq
        exact (ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hq2))
          (Or.inl (ENNReal.natCast_ne_top _))).mp hle_μ
      · have h1 : ∑ i, (u + v).1.1 i = (∑ i, u.1.1 i) + ∑ i, v.1.1 i := Finset.sum_add_distrib
        have h2 : ∑ i, (u + v).1.2 i = (∑ i, u.1.2 i) + ∑ i, v.1.2 i := Finset.sum_add_distrib
        rw [h1, h2, Nat.cast_add, Nat.cast_add, mul_add]; exact add_le_add ihu ihv
    refine addMonoidElasticity_le_iff.mpr fun x hx ↦ addElementElasticity_le_iff.mpr ?_
    intro m hm n hn
    have hn0 : n ≠ 0 := (pos_of_mem_addFactorizationLengths hx hn).ne'
    obtain ⟨α, hαx, rfl⟩ := (mem_addFactorizationLengths_closure_iff_of_minimal ha hmin).mp hm
    obtain ⟨β, hβx, rfl⟩ := (mem_addFactorizationLengths_closure_iff_of_minimal ha hmin).mp hn
    have hmem : (α, β) ∈ presentationPairSubmonoid a :=
      mem_presentationPairSubmonoid_iff.mpr
        (AddSubgroup.subset_closure ⟨α, β, hαx.trans hβx.symm, rfl⟩)
    exact (ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hn0))
      (Or.inl (ENNReal.natCast_ne_top _))).mpr (hpair_le ⟨(α, β), hmem⟩)
  · refine iSup₂_le fun p hp ↦ ?_
    have hp0 : p ≠ 0 := (AffineAddMonoid.mem_hilbertBasis_iff.mp hp).ne_zero
    let A : ℕ := ∑ i, p.1.1 i; let B : ℕ := ∑ i, p.1.2 i
    have hA_pos : 0 < A := ha.sum_fst_pos hp0; have hB_pos : 0 < B := ha.sum_snd_pos hp0
    obtain ⟨U, V, hUV, heq⟩ := mem_presentationLattice_iff.mp p.2
    have hadd : p.1.1 + V = p.1.2 + U := funext fun i ↦ by
      have hi := congrFun heq i; change p.1.1 i + V i = p.1.2 i + U i; omega
    have hfin : addMonoidElasticity S < ⊤ := ha.addMonoidElasticity_closure_lt_top
    let ρ : ℝ := (addMonoidElasticity S).toReal
    have hk_bound : ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) * ((A : ℝ) - ρ * (B : ℝ)) ≤
          ρ * ((∑ i, V i : ℕ) : ℝ) - ((∑ i, U i : ℕ) : ℝ) := fun k hk ↦ by
      let xk : S := ⟨∑ i, (k • p.1.1 + U) i • a i,
        (mem_closure_range_iff_exists_sum_nsmul a _).mpr ⟨k • p.1.1 + U, rfl⟩⟩
      have hmk_eq : ∑ i, (k • p.1.1 + U) i = k * A + ∑ i, U i := by
        simp [A, Pi.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hnk_eq : ∑ i, (k • p.1.2 + V) i = k * B + ∑ i, V i := by
        simp [B, Pi.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hmk : k * A + ∑ i, U i ∈ addFactorizationLengths xk :=
        (mem_addFactorizationLengths_closure_iff_of_minimal ha hmin).mpr
          ⟨k • p.1.1 + U, rfl, hmk_eq⟩
      have hnk : k * B + ∑ i, V i ∈ addFactorizationLengths xk :=
        (mem_addFactorizationLengths_closure_iff_of_minimal ha hmin).mpr
          ⟨k • p.1.2 + V, (shift_relation_sum_eq hUV hadd k).symm, hnk_eq⟩
      have hmk_pos : 0 < k * A + ∑ i, U i := Nat.add_pos_left (Nat.mul_pos hk hA_pos) _
      have hnk_pos : 0 < k * B + ∑ i, V i := Nat.add_pos_left (Nat.mul_pos hk hB_pos) _
      have hxk_nu : ¬ IsAddUnit xk := fun hu ↦ by
        rw [PaperLib.IsAddUnit.addFactorizationLengths_eq hu, Set.mem_singleton_iff] at hmk; omega
      have hreal := ENNReal.toReal_mono hfin.ne
        ((div_le_addElementElasticity hmk hnk).trans
          (addElementElasticity_le_addMonoidElasticity hxk_nu))
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
      have hden_pos : (0 : ℝ) < ((k * B + ∑ i, V i : ℕ) : ℝ) := by exact_mod_cast hnk_pos
      have hmul := (div_le_iff₀ hden_pos).mp hreal
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul] at hmul
      change (k : ℝ) * ((A : ℝ) - ρ * (B : ℝ)) ≤
        ρ * ((∑ i, V i : ℕ) : ℝ) - ((∑ i, U i : ℕ) : ℝ)
      dsimp only [ρ]; linarith
    have hAB_real : (A : ℝ) / (B : ℝ) ≤ ρ := by
      have hB_real : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      rw [div_le_iff₀ hB_real]; by_contra hnot
      have hδ : 0 < (A : ℝ) - ρ * (B : ℝ) := by linarith
      let R : ℝ := max 0 (ρ * ((∑ i, V i : ℕ) : ℝ) - ((∑ i, U i : ℕ) : ℝ))
      let k : ℕ := Nat.floor (R / ((A : ℝ) - ρ * (B : ℝ))) + 1
      have hgt : R / ((A : ℝ) - ρ * (B : ℝ)) < (k : ℝ) := by
        dsimp only [k]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      have hR_lt : R < (k : ℝ) * ((A : ℝ) - ρ * (B : ℝ)) := (div_lt_iff₀ hδ).mp hgt
      have hR_ge : ρ * ((∑ i, V i : ℕ) : ℝ) - ((∑ i, U i : ℕ) : ℝ) ≤ R := le_max_right _ _
      linarith [hk_bound k (Nat.le_add_left 1 _)]
    have hdiv_ne_top : (A : ℝ≥0∞) / (B : ℝ≥0∞) ≠ ⊤ :=
      (ENNReal.div_lt_top (ENNReal.natCast_ne_top A) (Nat.cast_ne_zero.mpr hB_pos.ne')).ne
    have hAB_enn : (A : ℝ≥0∞) / (B : ℝ≥0∞) ≤ addMonoidElasticity S := by
      rw [← ENNReal.toReal_le_toReal hdiv_ne_top hfin.ne, ENNReal.toReal_div,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast]; exact hAB_real
    simpa only [A, B, Nat.cast_sum] using hAB_enn

/-- **Rosales–García-Sánchez–García-García Elasticity Formula** (`Finset.sup'` form in `ℝ`): for
any nonempty strongly reduced minimal generating family `a : Fin t → M`, the real elasticity
`(addMonoidElasticity (AddSubmonoid.closure (Set.range a))).toReal` equals the maximum of
`(∑ i, (p.1.1 i : ℝ)) / (∑ i, (p.1.2 i : ℝ))` over the Hilbert basis of
`presentationPairSubmonoid a`. -/
theorem toReal_addMonoidElasticity_closure_eq_sup'_hilbertBasis [NeZero t] {a : Fin t → M}
    (ha : IsStronglyReducedPresentation a) (hmin : IsMinimalGeneratingFamily a) :
    (addMonoidElasticity (AddSubmonoid.closure (Set.range a))).toReal =
      (AffineAddMonoid.hilbertBasis (presentationPairSubmonoid a)).sup'
        ha.hilbertBasis_presentationPairSubmonoid_nonempty
        (fun p ↦ (∑ i, (p.1.1 i : ℝ)) / (∑ i, (p.1.2 i : ℝ))) := by
  let S := AddSubmonoid.closure (Set.range a)
  let H := AffineAddMonoid.hilbertBasis (presentationPairSubmonoid a)
  have hH := ha.hilbertBasis_presentationPairSubmonoid_nonempty
  have hfin : addMonoidElasticity S < ⊤ := ha.addMonoidElasticity_closure_lt_top
  have heq := addMonoidElasticity_closure_eq_iSup_hilbertBasis ha hmin
  let M_R : ℝ := H.sup' hH (fun p ↦ (∑ i, (p.1.1 i : ℝ)) / (∑ i, (p.1.2 i : ℝ)))
  refine le_antisymm ?_ ?_
  · obtain ⟨p₀, hp₀⟩ := hH
    have hM_nonneg : 0 ≤ M_R := le_trans (by positivity)
      (Finset.le_sup' (f := fun p : presentationPairSubmonoid a ↦
        (∑ i, (p.1.1 i : ℝ)) / (∑ i, (p.1.2 i : ℝ))) hp₀)
    have hle_ofReal : addMonoidElasticity S ≤ ENNReal.ofReal M_R := by
      rw [heq]; refine iSup₂_le fun p hp ↦ ?_
      have hp0 : p ≠ 0 := (AffineAddMonoid.mem_hilbertBasis_iff.mp hp).ne_zero
      have hB0 : (∑ i, p.1.2 i) ≠ 0 := (ha.sum_snd_pos hp0).ne'
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      have hdiv_ne_top : ((∑ i, p.1.1 i : ℕ) : ℝ≥0∞) / ((∑ i, p.1.2 i : ℕ) : ℝ≥0∞) ≠ ⊤ :=
        (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr hB0)).ne
      rw [← ENNReal.ofReal_toReal hdiv_ne_top, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, Nat.cast_sum, Nat.cast_sum]
      exact ENNReal.ofReal_le_ofReal (Finset.le_sup'
        (f := fun q : presentationPairSubmonoid a ↦
          (∑ i, (q.1.1 i : ℝ)) / (∑ i, (q.1.2 i : ℝ))) hp)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ofReal).trans_eq
      (ENNReal.toReal_ofReal hM_nonneg)
  · refine Finset.sup'_le hH _ fun p hp ↦ ?_
    have hle : ((∑ i, p.1.1 i : ℕ) : ℝ≥0∞) / ((∑ i, p.1.2 i : ℕ) : ℝ≥0∞) ≤
        addMonoidElasticity S := by
      rw [Nat.cast_sum, Nat.cast_sum, heq]
      exact le_biSup (fun q : presentationPairSubmonoid a ↦
        (∑ i, q.1.1 i : ℝ≥0∞) / (∑ i, q.1.2 i : ℝ≥0∞)) hp
    have hreal := ENNReal.toReal_mono hfin.ne hle
    rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Nat.cast_sum, Nat.cast_sum] at hreal

/-- When `M` is cancellative (`[IsCancelAdd M]`), every nonempty strongly reduced minimal
generating family `a : Fin t → M` generates a submonoid with acceptable elasticity. -/
theorem hasAcceptableAddElasticity_closure_of_isCancelAdd [IsCancelAdd M] [NeZero t]
    {a : Fin t → M} (ha : IsStronglyReducedPresentation a) (hmin : IsMinimalGeneratingFamily a) :
    HasAcceptableAddElasticity (AddSubmonoid.closure (Set.range a)) := by
  let S := AddSubmonoid.closure (Set.range a)
  let H := AffineAddMonoid.hilbertBasis (presentationPairSubmonoid a)
  have hH := ha.hilbertBasis_presentationPairSubmonoid_nonempty
  obtain ⟨p, hpH, hp_max⟩ := Finset.exists_mem_eq_sup' hH
    (fun q : presentationPairSubmonoid a ↦ (∑ i, (q.1.1 i : ℝ)) / (∑ i, (q.1.2 i : ℝ)))
  have hp0 : p ≠ 0 := (AffineAddMonoid.mem_hilbertBasis_iff.mp hpH).ne_zero
  obtain ⟨U, V, hUV, heq⟩ := mem_presentationLattice_iff.mp p.2
  have hadd : p.1.1 + V = p.1.2 + U := funext fun i ↦ by
    have hi := congrFun heq i; change p.1.1 i + V i = p.1.2 i + U i; omega
  have hαβ_eq : ∑ i, p.1.1 i • a i = ∑ i, p.1.2 i • a i := by
    have h1 : evalVecHom a p.1.1 + evalVecHom a V = evalVecHom a p.1.2 + evalVecHom a U := by
      rw [← map_add, hadd, map_add]
    have hUV' : evalVecHom a U = evalVecHom a V := hUV
    rw [← hUV'] at h1; exact add_right_cancel h1
  let x : S := ⟨∑ i, p.1.1 i • a i, (mem_closure_range_iff_exists_sum_nsmul a _).mpr ⟨p.1.1, rfl⟩⟩
  have hm : ∑ i, p.1.1 i ∈ addFactorizationLengths x :=
    (mem_addFactorizationLengths_closure_iff_of_minimal ha hmin).mpr ⟨p.1.1, rfl, rfl⟩
  have hn : ∑ i, p.1.2 i ∈ addFactorizationLengths x :=
    (mem_addFactorizationLengths_closure_iff_of_minimal ha hmin).mpr ⟨p.1.2, hαβ_eq.symm, rfl⟩
  have hx_nu : ¬ IsAddUnit x := fun hu ↦ by
    have hpos := ha.sum_fst_pos hp0
    rw [PaperLib.IsAddUnit.addFactorizationLengths_eq hu, Set.mem_singleton_iff] at hm; omega
  have hfin : addMonoidElasticity S < ⊤ := ha.addMonoidElasticity_closure_lt_top
  refine (hasAcceptableAddElasticity_iff_toReal hfin).mpr ⟨x, hx_nu, ?_⟩
  refine le_antisymm
    (ENNReal.toReal_mono hfin.ne (addElementElasticity_le_addMonoidElasticity hx_nu)) ?_
  rw [toReal_addMonoidElasticity_closure_eq_sup'_hilbertBasis ha hmin, hp_max]
  have hdiv_le : ((∑ i, p.1.1 i : ℕ) : ℝ≥0∞) / ((∑ i, p.1.2 i : ℕ) : ℝ≥0∞) ≤
      addElementElasticity x := div_le_addElementElasticity hm hn
  have hx_lt := lt_of_le_of_lt (addElementElasticity_le_addMonoidElasticity hx_nu) hfin
  have hreal := ENNReal.toReal_mono hx_lt.ne hdiv_le
  rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_sum, Nat.cast_sum] at hreal
end Presentations
end AddCommMonoid

/-! ### Concrete Nontrivial Benchmark: Numerical Cusp Semigroup `⟨2, 3⟩ ⊆ ℕ` -/

section CuspBenchmark
open _root_.AddCommMonoid
namespace AffineAddMonoid

/-- `cuspSubmonoid = ⟨2, 3⟩ ⊆ ℕ` is nontrivial. -/
instance instNontrivialCuspSubmonoid : Nontrivial cuspSubmonoid :=
  ⟨⟨⟨2, by simp⟩, 0, by decide⟩⟩

private lemma cuspSubmonoid_atom_bounds {y : cuspSubmonoid}
    (hy : y ∈ addAtomSet cuspSubmonoid) : 2 ≤ y.1 ∧ y.1 ≤ 3 := by
  have hmem : y ∈ hilbertBasis cuspSubmonoid :=
    mem_hilbertBasis_iff.mpr (mem_addAtomSet_iff.mp hy)
  rw [hilbertBasis_cuspSubmonoid] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl <;> decide

private lemma addElementElasticity_cuspSubmonoid_le (x : cuspSubmonoid) :
    addElementElasticity x ≤ 3 / 2 := by
  by_cases hx : IsAddUnit x
  · rw [_root_.IsAddUnit.addElementElasticity_eq_zero hx]; exact by simp
  · refine addElementElasticity_le_iff.mpr fun m hm n hn ↦ ?_
    have hn0 : n ≠ 0 := (pos_of_mem_addFactorizationLengths hx hn).ne'
    obtain ⟨u, hu_atom, hu_sum⟩ := mem_addFactorizationLengths_iff_exists_fin_sum.mp hm
    obtain ⟨v, hv_atom, hv_sum⟩ := mem_addFactorizationLengths_iff_exists_fin_sum.mp hn
    have h2m : 2 * m ≤ x.1 := by
      have hval : ∑ i : Fin m, (u i).1 = x.1 := by simpa using congrArg Subtype.val hu_sum
      have hle : ∑ _ : Fin m, 2 ≤ ∑ i : Fin m, (u i).1 :=
        Finset.sum_le_sum fun i _ ↦ (cuspSubmonoid_atom_bounds (hu_atom i)).1
      simpa [hval, Nat.mul_comm] using hle
    have hx3n : x.1 ≤ 3 * n := by
      have hval : ∑ j : Fin n, (v j).1 = x.1 := by simpa using congrArg Subtype.val hv_sum
      have hle : ∑ j : Fin n, (v j).1 ≤ ∑ _ : Fin n, 3 :=
        Finset.sum_le_sum fun j _ ↦ (cuspSubmonoid_atom_bounds (hv_atom j)).2
      simpa [hval, Nat.mul_comm] using hle
    have hmn : 2 * m ≤ 3 * n := le_trans h2m hx3n
    rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hn0))
      (Or.inl (ENNReal.natCast_ne_top n))]
    have h2_ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    have hmul2 : (3 / 2 : ℝ≥0∞) * (n : ℝ≥0∞) = (3 * (n : ℝ≥0∞)) / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    rw [hmul2, ENNReal.le_div_iff_mul_le (Or.inl h2_ne) (Or.inl h2_top)]
    calc
      (m : ℝ≥0∞) * 2 = ((2 * m : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((3 * n : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hmn
      _ = 3 * (n : ℝ≥0∞) := by push_cast; ring

/-- In `cuspSubmonoid = ⟨2, 3⟩ ⊆ ℕ`, the element `6` has elasticity `3 / 2`. -/
theorem addElementElasticity_six_cuspSubmonoid :
    addElementElasticity (⟨6, by simp⟩ : cuspSubmonoid) = 3 / 2 := by
  let a₂ : cuspSubmonoid := ⟨2, by simp⟩; let a₃ : cuspSubmonoid := ⟨3, by simp⟩
  let x₆ : cuspSubmonoid := ⟨6, by simp⟩
  have ha₂ : AddIrreducible a₂ :=
    mem_hilbertBasis_iff.mp (by rw [hilbertBasis_cuspSubmonoid]; decide)
  have ha₃ : AddIrreducible a₃ :=
    mem_hilbertBasis_iff.mp (by rw [hilbertBasis_cuspSubmonoid]; decide)
  have hlen3 : 3 ∈ addFactorizationLengths x₆ := by
    rw [show x₆ = a₂ + a₂ + a₂ from Subtype.ext (by decide)]
    exact add_mem_addFactorizationLengths_add
      (add_mem_addFactorizationLengths_add
        (by rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha₂]; exact Set.mem_singleton 1)
        (by rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha₂]; exact Set.mem_singleton 1))
      (by rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha₂]; exact Set.mem_singleton 1)
  have hlen2 : 2 ∈ addFactorizationLengths x₆ := by
    rw [show x₆ = a₃ + a₃ from Subtype.ext (by decide)]
    exact add_mem_addFactorizationLengths_add
      (by rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha₃]; exact Set.mem_singleton 1)
      (by rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha₃]; exact Set.mem_singleton 1)
  exact le_antisymm (addElementElasticity_cuspSubmonoid_le x₆)
    (by simpa using div_le_addElementElasticity hlen3 hlen2)
/-- The numerical cusp submonoid `⟨2, 3⟩ ⊆ ℕ` has monoid elasticity `3 / 2`. -/
theorem addMonoidElasticity_cuspSubmonoid : addMonoidElasticity cuspSubmonoid = 3 / 2 := by
  refine le_antisymm
    (addMonoidElasticity_le_iff.mpr fun x _ ↦ addElementElasticity_cuspSubmonoid_le x) ?_
  have hx₆ : ¬ IsAddUnit (⟨6, by simp⟩ : cuspSubmonoid) := by rw [isAddUnit_iff_eq_zero]; decide
  rw [← addElementElasticity_six_cuspSubmonoid]
  exact addElementElasticity_le_addMonoidElasticity hx₆
/-- The numerical cusp submonoid `⟨2, 3⟩ ⊆ ℕ` has acceptable elasticity (attained at `6`). -/
theorem hasAcceptableAddElasticity_cuspSubmonoid : HasAcceptableAddElasticity cuspSubmonoid :=
  ⟨⟨6, by simp⟩, by rw [isAddUnit_iff_eq_zero]; decide,
    addElementElasticity_six_cuspSubmonoid.trans addMonoidElasticity_cuspSubmonoid.symm⟩
end AffineAddMonoid

/-- The generating pair `![2, 3] : Fin 2 → ℕ` is a strongly reduced presentation. -/
theorem AddCommMonoid.isStronglyReducedPresentation_pair_two_three :
    IsStronglyReducedPresentation (![2, 3] : Fin 2 → ℕ) :=
  isStronglyReducedPresentation_of_pos_weight (AddMonoidHom.id ℕ) fun i ↦ by
    fin_cases i <;> decide
/-- The generating pair `![2, 3] : Fin 2 → ℕ` is a minimal generating family. -/
theorem AddCommMonoid.isMinimalGeneratingFamily_pair_two_three :
    IsMinimalGeneratingFamily (![2, 3] : Fin 2 → ℕ) := by
  refine ⟨fun i j hij ↦ ?_, fun i hmem ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · have hmul : ∀ n ∈ AddSubmonoid.closure ((![2, 3] : Fin 2 → ℕ) '' {j : Fin 2 | j ≠ 0}),
          (3 : ℕ) ∣ n := fun n hn ↦ by
        refine AddSubmonoid.closure_induction (motive := fun m _ ↦ (3 : ℕ) ∣ m) ?_
          (Nat.dvd_zero 3) (fun _ _ _ _ ha hb ↦ Nat.dvd_add ha hb) hn
        rintro _ ⟨j, hj, rfl⟩; fin_cases j
        · exact absurd rfl hj
        · exact dvd_refl 3
      have hdvd : (3 : ℕ) ∣ 2 := hmul 2 hmem; omega
    · have hmul : ∀ n ∈ AddSubmonoid.closure ((![2, 3] : Fin 2 → ℕ) '' {j : Fin 2 | j ≠ 1}),
          (2 : ℕ) ∣ n := fun n hn ↦ by
        refine AddSubmonoid.closure_induction (motive := fun m _ ↦ (2 : ℕ) ∣ m) ?_
          (Nat.dvd_zero 2) (fun _ _ _ _ ha hb ↦ Nat.dvd_add ha hb) hn
        rintro _ ⟨j, hj, rfl⟩; fin_cases j
        · exact dvd_refl 2
        · exact absurd rfl hj
      have hdvd : (2 : ℕ) ∣ 3 := hmul 3 hmem; omega
end CuspBenchmark
