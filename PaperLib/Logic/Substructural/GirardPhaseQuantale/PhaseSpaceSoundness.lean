module

public import PaperLib.Logic.LinearLogic.MALL
public import PaperLib.Logic.LinearLogic.Semantics
public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Closure
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic

/-!
# Commutative Girard Phase Spaces, Phase Quantales, and MELL Soundness–Completeness

This module develops Girard's commutative phase semantics for Classical Multiplicative--Additive--
Exponential Linear Logic ($\mathrm{MELL}$): `GirardPhaseSpace`, biorthogonal closure `perpPerp`,
`PhaseFact` with linear connectives, De Morgan laws, commutative `Quantale`,
`BoundedInvolutionLattice`, and complete ortholattice structure (`ComplementedLattice` under
`IsOrthocomplemented`), `PhaseExpSubmonoid` with the Seely
isomorphism `seely_iso`, one-sided $\mathrm{MELL}$ sequent calculus `SeqProves` with embedding from
`LinearLogic.MALLDeriv`, phase soundness (`girardPhase_sound`) and completeness
(`girardPhase_sequent_soundComplete`, `girardPhase_cmill_sequent_soundComplete`), and explicit
non-vacuity, sharpness, and consistency witnesses.

All results are proved under standard Lean axioms.
-/

public section

namespace Logic.KleeneGirardHenkin

open scoped Pointwise

universe u

/-! ### Commutative Girard phase spaces and biorthogonal closure -/

/-- A commutative Girard phase space `(M, ⊥)` is a commutative monoid `M` with a pole `pole`. -/
@[ext] structure GirardPhaseSpace (M : Type u) [CommMonoid M] where
  /-- The distinguished pole (antiphase / orthogonality target) `⊥ ⊆ M`. -/
  pole : Set M

namespace GirardPhaseSpace

variable {M : Type u} [CommMonoid M] (P : GirardPhaseSpace M)

/-- The orthogonal (linear dual) `X^⊥ = {m ∈ M | ∀ x ∈ X, m * x ∈ P.pole}`. -/
@[expose] def perp (X : Set M) : Set M := {m | ∀ x ∈ X, m * x ∈ P.pole}

/-- Definitional unfolding of `GirardPhaseSpace.perp`. -/
theorem perp_def (X : Set M) : P.perp X = {m | ∀ x ∈ X, m * x ∈ P.pole} := rfl

/-- Membership characterization for `GirardPhaseSpace.perp`. -/
@[simp, grind =] theorem mem_perp_iff {X : Set M} {m : M} :
    m ∈ P.perp X ↔ ∀ x ∈ X, m * x ∈ P.pole := Iff.rfl

/-- The biorthogonal closure `X^{⊥⊥} = (X^⊥)^⊥`. -/
@[expose] def perpPerp (X : Set M) : Set M := P.perp (P.perp X)

/-- Definitional unfolding of `GirardPhaseSpace.perpPerp`. -/
theorem perpPerp_def (X : Set M) : P.perpPerp X = P.perp (P.perp X) := rfl

/-- Membership characterization for `GirardPhaseSpace.perpPerp`. -/
@[simp, grind =] theorem mem_perpPerp_iff {X : Set M} {m : M} :
    m ∈ P.perpPerp X ↔ ∀ y ∈ P.perp X, m * y ∈ P.pole := Iff.rfl

/-- Symmetry of the orthogonality Galois connection: `X ⊆ Y^⊥ ↔ Y ⊆ X^⊥`. -/
theorem subset_perp_comm {X Y : Set M} : X ⊆ P.perp Y ↔ Y ⊆ P.perp X :=
  ⟨fun h _ hy _ hx ↦ by rw [mul_comm]; exact h hx _ hy,
   fun h _ hx _ hy ↦ by rw [mul_comm]; exact h hy _ hx⟩

/-- Orthogonality is antitone with respect to set inclusion. -/
theorem perp_antitone {X Y : Set M} (h : X ⊆ Y) : P.perp Y ⊆ P.perp X :=
  fun _ hm x hx ↦ hm x (h hx)

/-- Every subset is contained in its biorthogonal closure (`X ⊆ X^{⊥⊥}`). -/
theorem subset_perpPerp (X : Set M) : X ⊆ P.perpPerp X :=
  P.subset_perp_comm.mpr (Set.Subset.refl _)

/-- Biorthogonal closure is monotone with respect to set inclusion. -/
theorem perpPerp_monotone {X Y : Set M} (h : X ⊆ Y) : P.perpPerp X ⊆ P.perpPerp Y :=
  P.perp_antitone (P.perp_antitone h)

/-- Triple orthogonality collapses to single orthogonality (`(X^{⊥⊥})^⊥ = X^⊥`). -/
@[simp, grind =] theorem perp_perpPerp_eq (X : Set M) : P.perp (P.perpPerp X) = P.perp X :=
  Set.Subset.antisymm (P.perp_antitone (P.subset_perpPerp X)) (P.subset_perpPerp (P.perp X))

/-- Biorthogonal closure is idempotent (`(X^{⊥⊥})^{⊥⊥} = X^{⊥⊥}`). -/
@[simp, grind =] theorem perpPerp_idem (X : Set M) : P.perpPerp (P.perpPerp X) = P.perpPerp X := by
  change P.perp (P.perp (P.perpPerp X)) = P.perp (P.perp X); rw [P.perp_perpPerp_eq]

/-- Orthogonality coincides with pointwise linear implication into the pole. -/
theorem perp_eq_setLolli (X : Set M) : P.perp X = LinearLogic.setLolli X P.pole := by
  ext m; simp only [mem_perp_iff, LinearLogic.mem_setLolli]
  exact ⟨fun h _ hx ↦ by rw [mul_comm]; exact h _ hx, fun h _ hx ↦ by rw [mul_comm]; exact h _ hx⟩

/-- Orthogonality of the empty set is `Set.univ`. -/
@[simp, grind =] theorem perp_empty : P.perp ∅ = Set.univ := by ext m; simp

/-- Orthogonality of `{1}` is `P.pole`. -/
@[simp, grind =] theorem perp_singleton_one : P.perp ({1} : Set M) = P.pole := by ext m; simp

/-- Biorthogonal closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =] theorem perpPerp_univ : P.perpPerp Set.univ = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _) (P.subset_perpPerp Set.univ)

/-- Orthogonality maps binary unions to intersections. -/
@[simp, grind =] theorem perp_union (X Y : Set M) : P.perp (X ∪ Y) = P.perp X ∩ P.perp Y := by
  ext m; simp only [mem_perp_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (.inl hx), fun y hy ↦ h y (.inr hy)⟩,
         fun ⟨hX, hY⟩ z hz ↦ hz.elim (hX z) (hY z)⟩

/-- Orthogonality of a pointwise product equals linear implication into an orthogonal. -/
theorem perp_mul_eq_setLolli_perp (X Y : Set M) :
    P.perp (X * Y) = LinearLogic.setLolli X (P.perp Y) := by
  ext m; simp only [mem_perp_iff, Set.mem_mul, LinearLogic.mem_setLolli]
  exact ⟨fun h x hx y hy ↦ by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h (x * y) ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, hxy⟩ ↦ by
      subst hxy; simpa [mul_assoc, mul_left_comm, mul_comm] using h x hx y hy⟩

/-- Pointwise multiplication respects biorthogonal closure on the left. -/
theorem perpPerp_mul_subset (X Y : Set M) : P.perpPerp X * Y ⊆ P.perpPerp (X * Y) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩ z hz
  have hbz : b * z ∈ P.perp X := fun x hx ↦ by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hz (x * b) ⟨x, hx, b, hb, rfl⟩
  simpa [mul_assoc, mul_left_comm, mul_comm] using ha (b * z) hbz

/-- Biorthogonal closure of a product absorbs closures of both factors. -/
theorem perpPerp_mul_perpPerp (X Y : Set M) :
    P.perpPerp (P.perpPerp X * P.perpPerp Y) = P.perpPerp (X * Y) := by
  apply Set.Subset.antisymm
  · have hA := P.perpPerp_mul_subset X Y
    have hB := P.perpPerp_mul_subset Y (P.perpPerp X)
    rw [mul_comm (P.perpPerp Y), mul_comm Y] at hB
    exact (P.perpPerp_monotone (hB.trans ((P.perpPerp_monotone hA).trans
      (by rw [P.perpPerp_idem])))).trans (by rw [P.perpPerp_idem])
  · exact P.perpPerp_monotone (Set.mul_subset_mul (P.subset_perpPerp X) (P.subset_perpPerp Y))

/-- Canonical bridge from `GirardPhaseSpace M` to `LinearLogic.IntuitionisticPhaseSpace M`. -/
@[expose] def toIntuitionisticPhaseSpace : LinearLogic.IntuitionisticPhaseSpace M where
  closedSets := {X | P.perpPerp X = X}
  sInter_mem' D' hD' := Set.Subset.antisymm
    (fun _ hm Y hY ↦ by
      have hcl : P.perpPerp Y = Y := hD' hY
      rw [← hcl]; exact P.perpPerp_monotone (Set.sInter_subset_of_mem hY) hm)
    (P.subset_perpPerp (⋂₀ D'))
  setLolli_mem' X Y hY := by
    have hY' : P.perpPerp Y = Y := hY
    have heq : LinearLogic.setLolli X Y = P.perp (X * P.perp Y) := by
      conv_lhs => rw [← hY']
      rw [perpPerp_def, ← P.perp_mul_eq_setLolli_perp]
    change P.perpPerp (LinearLogic.setLolli X Y) = LinearLogic.setLolli X Y
    rw [heq]; exact P.perp_perpPerp_eq (X * P.perp Y)

/-- The intuitionistic phase closure of `P.toIntuitionisticPhaseSpace` agrees with `P.perpPerp`. -/
@[simp, grind =] theorem toIntuitionisticPhaseSpace_closure (X : Set M) :
    P.toIntuitionisticPhaseSpace.closure X = P.perpPerp X :=
  Set.Subset.antisymm
    (P.toIntuitionisticPhaseSpace.closure_minimal (P.subset_perpPerp X) (P.perpPerp_idem X))
    (fun _ hm ↦ P.toIntuitionisticPhaseSpace.mem_closure_iff.mpr fun Y hY hXY ↦ by
      have hcl : P.perpPerp Y = Y := hY
      rw [← hcl]; exact P.perpPerp_monotone hXY hm)

/-- Exact pole condition making `PhaseFact P` a complete ortholattice (`CompleteLattice`,
`BoundedInvolutionLattice`, and `ComplementedLattice` with `IsCompl X Xᶜ`): every self-orthogonal
element (`m * m ∈ P.pole`) annihilates all of `M` (`∀ x, m * x ∈ P.pole`). -/
@[expose] def IsOrthocomplemented : Prop := ∀ m : M, m * m ∈ P.pole → ∀ x : M, m * x ∈ P.pole

/-- Definitional unfolding of `GirardPhaseSpace.IsOrthocomplemented`. -/
theorem isOrthocomplemented_def :
    P.IsOrthocomplemented = (∀ m : M, m * m ∈ P.pole → ∀ x : M, m * x ∈ P.pole) := rfl

/-- Characterization of `GirardPhaseSpace.IsOrthocomplemented`. -/
@[simp, grind =] theorem isOrthocomplemented_iff :
    P.IsOrthocomplemented ↔ ∀ m : M, m * m ∈ P.pole → ∀ x : M, m * x ∈ P.pole := Iff.rfl

end GirardPhaseSpace

/-! ### Phase facts, linear connectives, De Morgan laws, quantale, and ortholattice -/

/-- A phase fact in `P` is a biorthogonally closed subset `X ⊆ M` (`P.perpPerp X = X`). -/
@[ext] structure PhaseFact {M : Type u} [CommMonoid M] (P : GirardPhaseSpace M) where
  /-- The underlying subset of `M`. -/
  carrier : Set M
  /-- Biorthogonal closure condition `carrier^{⊥⊥} = carrier`. -/
  closed : P.perpPerp carrier = carrier

namespace PhaseFact

variable {M : Type u} [CommMonoid M] {P : GirardPhaseSpace M}

instance instSetLike : SetLike (PhaseFact P) M where
  coe X := X.carrier
  coe_injective X Y h := by cases X; cases Y; simpa using h

instance instPartialOrder : PartialOrder (PhaseFact P) :=
  PartialOrder.lift (fun X : PhaseFact P ↦ (X : Set M)) SetLike.coe_injective

/-- Order on `PhaseFact P` is set inclusion. -/
theorem le_def {X Y : PhaseFact P} : X ≤ Y ↔ (X : Set M) ⊆ (Y : Set M) := Iff.rfl

/-- Biorthogonal closure fixes every phase fact. -/
@[simp, grind =] theorem perpPerp_coe (X : PhaseFact P) :
    P.perpPerp (X : Set M) = (X : Set M) := X.closed

/-- Equivalence between `PhaseFact P` and `{X : Set M // P.perpPerp X = X}`. -/
@[expose] def toSubtypeEquiv (P : GirardPhaseSpace M) :
    PhaseFact P ≃ {X : Set M // P.perpPerp X = X} where
  toFun X := ⟨X.carrier, X.closed⟩; invFun X := ⟨X.1, X.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- The phase fact generated by `X ⊆ M` via biorthogonal closure `X^{⊥⊥}`. -/
@[expose] def closure (P : GirardPhaseSpace M) (X : Set M) : PhaseFact P :=
  ⟨P.perpPerp X, P.perpPerp_idem X⟩

/-- Minimal closure property: `closure P S ≤ X ↔ S ⊆ X`. -/
theorem closure_le_iff {S : Set M} {X : PhaseFact P} : closure P S ≤ X ↔ S ⊆ (X : Set M) :=
  ⟨fun h ↦ (P.subset_perpPerp S).trans h, fun h ↦ by
    change P.perpPerp S ⊆ (X : Set M); rw [← X.perpPerp_coe]; exact P.perpPerp_monotone h⟩

/-- Linear negation (orthocomplement) `X^⊥` of a phase fact. -/
@[expose] def perp (X : PhaseFact P) : PhaseFact P :=
  ⟨P.perp (X : Set M), P.perp_perpPerp_eq (X : Set M)⟩

instance instCompl : Compl (PhaseFact P) where compl := perp

/-- Coercion of `X.perp` is `P.perp X`. -/
@[simp, grind =] theorem coe_perp (X : PhaseFact P) :
    ((X.perp : PhaseFact P) : Set M) = P.perp (X : Set M) := rfl

/-- Linear negation `perp` coincides with `Compl.compl`. -/
theorem perp_eq_compl (X : PhaseFact P) : X.perp = Xᶜ := rfl

/-- Linear negation on phase facts is involutive: `(X^⊥)^⊥ = X`. -/
@[simp, grind =] theorem perp_perp (X : PhaseFact P) : X.perp.perp = X :=
  SetLike.coe_injective X.closed

/-- Complement notation form of involutive negation: `Xᶜᶜ = X`. -/
@[simp, grind =] theorem compl_compl (X : PhaseFact P) : Xᶜᶜ = X := perp_perp X

/-- Linear negation is antitone (`X ≤ Y → Y^⊥ ≤ X^⊥`). -/
theorem perp_antitone {X Y : PhaseFact P} (h : X ≤ Y) : Y.perp ≤ X.perp := P.perp_antitone h

/-- Linear negation reverses order bijectively (`Y^⊥ ≤ X^⊥ ↔ X ≤ Y`). -/
@[simp, grind =] theorem compl_le_compl_iff {X Y : PhaseFact P} : Yᶜ ≤ Xᶜ ↔ X ≤ Y :=
  ⟨fun h ↦ by simpa only [perp_eq_compl, compl_compl] using perp_antitone h, perp_antitone⟩

/-- Multiplicative conjunction (tensor) `X ⊗ Y = (X * Y)^{⊥⊥}`. -/
@[expose] def tensor (X Y : PhaseFact P) : PhaseFact P := closure P ((X : Set M) * (Y : Set M))

/-- Multiplicative unit `1 = {1}^{⊥⊥}`. -/
@[expose] def one (P : GirardPhaseSpace M) : PhaseFact P := closure P ({1} : Set M)

/-- Multiplicative falsum `⊥ = {1}^⊥ = P.pole`. -/
@[expose] def bottom (P : GirardPhaseSpace M) : PhaseFact P :=
  ⟨P.perp {1}, P.perp_perpPerp_eq {1}⟩

/-- Multiplicative disjunction (par) `X ⅋ Y = (X^⊥ ⊗ Y^⊥)^⊥`. -/
@[expose] def par (X Y : PhaseFact P) : PhaseFact P := (X.perp.tensor Y.perp).perp

/-- Linear implication `X ⊸ Y = {m | ∀ x ∈ X, m * x ∈ Y}`. -/
@[expose] def lolli (X Y : PhaseFact P) : PhaseFact P :=
  ⟨LinearLogic.setLolli (X : Set M) (Y : Set M),
    P.toIntuitionisticPhaseSpace.setLolli_mem (X : Set M) Y.closed⟩

/-- Additive conjunction `X & Y = X ∩ Y`. -/
@[expose] def withConj (X Y : PhaseFact P) : PhaseFact P :=
  ⟨(X : Set M) ∩ (Y : Set M), P.toIntuitionisticPhaseSpace.inter_mem X.closed Y.closed⟩

/-- Additive disjunction `X ⊕ Y = (X ∪ Y)^{⊥⊥}`. -/
@[expose] def plusDisj (X Y : PhaseFact P) : PhaseFact P := closure P ((X : Set M) ∪ (Y : Set M))

/-- Additive truth `⊤ = Set.univ`. -/
@[expose] def topFact (P : GirardPhaseSpace M) : PhaseFact P := ⟨Set.univ, P.perpPerp_univ⟩

/-- Additive falsum `0 = ∅^{⊥⊥}`. -/
@[expose] def zeroFact (P : GirardPhaseSpace M) : PhaseFact P := closure P ∅

/-- Coercion of `tensor`. -/
@[simp, grind =] theorem coe_tensor (X Y : PhaseFact P) :
    ((X.tensor Y : PhaseFact P) : Set M) = P.perpPerp ((X : Set M) * (Y : Set M)) := rfl

/-- Coercion of `one`. -/
@[simp, grind =] theorem coe_one (P : GirardPhaseSpace M) :
    ((one P : PhaseFact P) : Set M) = P.perpPerp {1} := rfl

/-- Coercion of `bottom` is `P.pole`. -/
@[simp, grind =] theorem coe_bottom (P : GirardPhaseSpace M) :
    ((bottom P : PhaseFact P) : Set M) = P.pole := P.perp_singleton_one

/-- Membership in `bottom P`. -/
@[simp, grind =] theorem mem_bottom_iff {m : M} : m ∈ bottom P ↔ m ∈ P.pole := by
  change m ∈ P.perp {1} ↔ m ∈ P.pole; rw [P.perp_singleton_one]

/-- Coercion of `lolli`. -/
@[simp, grind =] theorem coe_lolli (X Y : PhaseFact P) :
    ((X.lolli Y : PhaseFact P) : Set M) = LinearLogic.setLolli (X : Set M) (Y : Set M) := rfl

/-- Membership in `X ⊸ Y`. -/
@[simp, grind =] theorem mem_lolli_iff {X Y : PhaseFact P} {m : M} :
    m ∈ X.lolli Y ↔ ∀ x ∈ X, m * x ∈ Y := by
  change m ∈ LinearLogic.setLolli (X : Set M) (Y : Set M) ↔ _
  simp only [LinearLogic.mem_setLolli]
  exact ⟨fun h _ hx ↦ by rw [mul_comm]; exact h _ hx, fun h _ hx ↦ by rw [mul_comm]; exact h _ hx⟩

/-- Membership in `zeroFact P`. -/
@[simp, grind =] theorem mem_zeroFact_iff {m : M} : m ∈ zeroFact P ↔ ∀ x : M, m * x ∈ P.pole := by
  change m ∈ P.perpPerp ∅ ↔ _; rw [P.perpPerp_def, P.perp_empty]; simp

/-- `1 ∈ X ↔ one P ≤ X` for every phase fact `X`. -/
theorem one_le_iff_one_mem {X : PhaseFact P} : one P ≤ X ↔ (1 : M) ∈ X := by
  rw [one, closure_le_iff, Set.singleton_subset_iff]; rfl

/-- Residuation adjunction between `tensor` and `lolli`: `X ⊗ Y ≤ Z ↔ X ≤ Y ⊸ Z`. -/
theorem tensor_le_iff_le_lolli (X Y Z : PhaseFact P) : X.tensor Y ≤ Z ↔ X ≤ Y.lolli Z := by
  rw [tensor, closure_le_iff]; exact LinearLogic.mul_subset_iff_subset_setLolli_left

/-- Linear implication into `bottom` is linear negation (`X ⊸ ⊥ = X^⊥`). -/
@[simp, grind =] theorem lolli_bottom (X : PhaseFact P) : X.lolli (bottom P) = X.perp :=
  SetLike.coe_injective (by rw [coe_lolli, coe_bottom, coe_perp, P.perp_eq_setLolli])

/-- Linear implication equals `X^⊥ ⅋ Y`. -/
theorem lolli_eq_par_perp (X Y : PhaseFact P) : X.lolli Y = X.perp.par Y :=
  SetLike.coe_injective (by
    rw [par, coe_perp, coe_tensor, perp_perp, P.perp_perpPerp_eq, P.perp_mul_eq_setLolli_perp,
      coe_lolli, coe_perp, ← P.perpPerp_def, Y.perpPerp_coe])

/-- De Morgan law for tensor: `(X ⊗ Y)^⊥ = X^⊥ ⅋ Y^⊥`. -/
@[simp, grind =] theorem perp_tensor (X Y : PhaseFact P) :
    (X.tensor Y).perp = X.perp.par Y.perp := by rw [par, perp_perp, perp_perp]

/-- De Morgan law for par: `(X ⅋ Y)^⊥ = X^⊥ ⊗ Y^⊥`. -/
@[simp, grind =] theorem perp_par (X Y : PhaseFact P) :
    (X.par Y).perp = X.perp.tensor Y.perp := by rw [par, perp_perp]

/-- De Morgan law for multiplicative unit `1`: `1^⊥ = ⊥`. -/
@[simp, grind =] theorem perp_one (P : GirardPhaseSpace M) : (one P).perp = bottom P :=
  SetLike.coe_injective (by
    rw [coe_perp, coe_one, P.perp_perpPerp_eq, coe_bottom, P.perp_singleton_one])

/-- De Morgan law for multiplicative falsum `⊥`: `⊥^⊥ = 1`. -/
@[simp, grind =] theorem perp_bottom (P : GirardPhaseSpace M) : (bottom P).perp = one P := by
  rw [← perp_one, perp_perp]

/-- De Morgan law for additive disjunction: `(X ⊕ Y)^⊥ = X^⊥ & Y^⊥`. -/
@[simp, grind =] theorem perp_plusDisj (X Y : PhaseFact P) :
    (X.plusDisj Y).perp = X.perp.withConj Y.perp :=
  SetLike.coe_injective (by
    change P.perp (P.perpPerp ((X : Set M) ∪ (Y : Set M))) = P.perp (X : Set M) ∩ P.perp (Y : Set M)
    rw [P.perp_perpPerp_eq, P.perp_union])

/-- De Morgan law for additive conjunction: `(X & Y)^⊥ = X^⊥ ⊕ Y^⊥`. -/
@[simp, grind =] theorem perp_withConj (X Y : PhaseFact P) :
    (X.withConj Y).perp = X.perp.plusDisj Y.perp := by
  have h := perp_plusDisj X.perp Y.perp; rw [perp_perp, perp_perp] at h; rw [← h, perp_perp]

/-- De Morgan law for additive truth: `⊤^⊥ = 0`. -/
@[simp, grind =] theorem perp_topFact (P : GirardPhaseSpace M) : (topFact P).perp = zeroFact P :=
  SetLike.coe_injective (by
    change P.perp Set.univ = P.perp (P.perp ∅); rw [P.perp_empty])

/-- De Morgan law for additive falsum: `0^⊥ = ⊤`. -/
@[simp, grind =] theorem perp_zeroFact (P : GirardPhaseSpace M) :
    (zeroFact P).perp = topFact P := by rw [← perp_topFact, perp_perp]

/-- `tensor` is commutative. -/
theorem tensor_comm (X Y : PhaseFact P) : X.tensor Y = Y.tensor X :=
  SetLike.coe_injective (by simp [mul_comm])

/-- `tensor` is associative. -/
theorem tensor_assoc (X Y Z : PhaseFact P) : (X.tensor Y).tensor Z = X.tensor (Y.tensor Z) := by
  apply SetLike.coe_injective; simp only [coe_tensor]
  have hL : P.perpPerp (P.perpPerp ((X : Set M) * (Y : Set M)) * (Z : Set M)) =
      P.perpPerp (((X : Set M) * (Y : Set M)) * (Z : Set M)) := by
    conv_lhs => rw [← Z.perpPerp_coe]
    rw [P.perpPerp_mul_perpPerp]
  have hR : P.perpPerp ((X : Set M) * P.perpPerp ((Y : Set M) * (Z : Set M))) =
      P.perpPerp ((X : Set M) * ((Y : Set M) * (Z : Set M))) := by
    conv_lhs => rw [← X.perpPerp_coe]
    rw [P.perpPerp_mul_perpPerp]
  rw [hL, hR, mul_assoc]

/-- `one P` is a left unit for `tensor`. -/
theorem one_tensor (X : PhaseFact P) : (one P).tensor X = X := by
  apply SetLike.coe_injective; simp only [coe_tensor, coe_one]
  conv_lhs => rw [← X.perpPerp_coe]
  rw [P.perpPerp_mul_perpPerp, Set.singleton_one, one_mul, X.perpPerp_coe]

/-- `one P` is a right unit for `tensor`. -/
theorem tensor_one (X : PhaseFact P) : X.tensor (one P) = X := by rw [tensor_comm, one_tensor]

instance instCommMonoid : CommMonoid (PhaseFact P) where
  mul := tensor; one := one P
  mul_assoc := tensor_assoc; one_mul := one_tensor; mul_one := tensor_one; mul_comm := tensor_comm

/-- Multiplication in `CommMonoid (PhaseFact P)` is `tensor`. -/
@[simp, grind =] theorem mul_eq_tensor (X Y : PhaseFact P) : X * Y = X.tensor Y := rfl

/-- Unit in `CommMonoid (PhaseFact P)` is `one P`. -/
@[simp, grind =] theorem one_eq_one (P : GirardPhaseSpace M) : (1 : PhaseFact P) = one P := rfl

/-- `PhaseFact P` forms a complete lattice under inclusion. -/
instance instCompleteLattice : CompleteLattice (PhaseFact P) where
  __ := instPartialOrder
  sup := plusDisj; le_sup_left _ _ := (Set.subset_union_left).trans (P.subset_perpPerp _)
  le_sup_right _ _ := (Set.subset_union_right).trans (P.subset_perpPerp _)
  sup_le _ _ _ hXZ hYZ := closure_le_iff.mpr (Set.union_subset hXZ hYZ)
  inf := withConj; inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right; le_inf _ _ _ hZX hZY := Set.subset_inter hZX hZY
  sSup S := closure P (⋃ X ∈ S, (X : Set M))
  isLUB_sSup _ := ⟨fun _ hX ↦ (Set.subset_biUnion_of_mem hX).trans (P.subset_perpPerp _),
    fun _ hZ ↦ closure_le_iff.mpr (Set.iUnion₂_subset fun _ hX ↦ hZ hX)⟩
  sInf S := ⟨⋂ X ∈ S, (X : Set M),
    P.toIntuitionisticPhaseSpace.biInter_mem (s := S) (f := fun X : PhaseFact P ↦ (X : Set M))
      (fun X _ ↦ X.closed)⟩
  isGLB_sInf _ := ⟨fun _ hX ↦ Set.biInter_subset_of_mem hX,
    fun _ hZ ↦ Set.subset_iInter₂ fun _ hX ↦ hZ hX⟩
  top := topFact P; le_top _ := Set.subset_univ _
  bot := zeroFact P; bot_le _ := closure_le_iff.mpr (Set.empty_subset _)

/-- `X ⊓ Y = X.withConj Y`. -/
@[simp, grind =] theorem inf_eq_withConj (X Y : PhaseFact P) : X ⊓ Y = X.withConj Y := rfl

/-- `X ⊔ Y = X.plusDisj Y`. -/
@[simp, grind =] theorem sup_eq_plusDisj (X Y : PhaseFact P) : X ⊔ Y = X.plusDisj Y := rfl

/-- `⊤ = topFact P`. -/
@[simp, grind =] theorem top_eq_topFact (P : GirardPhaseSpace M) : (⊤ : PhaseFact P) = topFact P :=
  rfl

/-- `⊥ = zeroFact P`. -/
@[simp, grind =] theorem bot_eq_zeroFact (P : GirardPhaseSpace M) :
    (⊥ : PhaseFact P) = zeroFact P := rfl

private theorem mul_sSup_eq (X : PhaseFact P) (s : Set (PhaseFact P)) :
    X * sSup s = ⨆ y ∈ s, X * y := by
  apply le_antisymm
  · have hle : sSup s ≤ X.lolli (⨆ y ∈ s, X * y) := sSup_le fun y hy ↦ by
      rw [← tensor_le_iff_le_lolli, tensor_comm]; exact le_biSup (fun z ↦ X * z) hy
    rw [← tensor_le_iff_le_lolli, tensor_comm] at hle; exact hle
  · refine iSup₂_le fun y hy ↦ ?_
    change X.tensor y ≤ X.tensor (sSup s); rw [tensor_comm, tensor_le_iff_le_lolli]
    exact (le_sSup hy).trans ((tensor_le_iff_le_lolli (sSup s) X _).mp (by rw [tensor_comm]))

/-- `PhaseFact P` is a commutative quantale (`IsQuantale`) under tensor multiplication. -/
instance instIsQuantale : IsQuantale (PhaseFact P) where
  mul_sSup_distrib := mul_sSup_eq
  sSup_mul_distrib s y := by rw [mul_comm, mul_sSup_eq]; simp only [mul_comm]

/-- The bundled Mathlib `Quantale` structure on `PhaseFact P`. -/
@[expose] def toQuantale (P : GirardPhaseSpace M) : Quantale (PhaseFact P) := ⟨⟩

/-- Linear implication `lolli` agrees with Mathlib's `Quantale.leftMulResiduation`. -/
theorem lolli_eq_leftMulResiduation (X Y : PhaseFact P) :
    X.lolli Y = Quantale.leftMulResiduation X Y :=
  le_antisymm
    (Quantale.leftMulResiduation_le_iff_mul_le.mpr
      ((tensor_le_iff_le_lolli (X.lolli Y) X Y).mpr le_rfl))
    ((tensor_le_iff_le_lolli _ X Y).mp (Quantale.leftMulResiduation_le_iff_mul_le.mp le_rfl))

/-- Exact characterization of when `PhaseFact P` satisfies `X ⊓ Xᶜ = ⊥` for all phase facts:
precisely when `P.IsOrthocomplemented`. -/
theorem phaseFact_isOrtholattice_iff (P : GirardPhaseSpace M) :
    (∀ X : PhaseFact P, X ⊓ Xᶜ = ⊥) ↔ P.IsOrthocomplemented := by
  constructor
  · intro h m hm x
    let X : PhaseFact P := closure P {m}
    have hmX : m ∈ X := P.subset_perpPerp {m} (Set.mem_singleton m)
    have hmXc : m ∈ Xᶜ := by
      change m ∈ P.perp (P.perpPerp {m}); rw [P.perp_perpPerp_eq]
      intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hm
    have hmBot : m ∈ (⊥ : PhaseFact P) := by rw [← h X, inf_eq_withConj]; exact ⟨hmX, hmXc⟩
    exact (mem_zeroFact_iff.mp hmBot) x
  · intro h X
    exact le_antisymm (fun m ⟨hmX, hmXc⟩ ↦ mem_zeroFact_iff.mpr (h m (hmXc m hmX))) bot_le

/-- Every commutative Girard phase space's fact lattice is a `BoundedInvolutionLattice` with
involution `X ↦ Xᶜ` (`PhaseFact.perp`). -/
instance instBoundedInvolutionLattice (P : GirardPhaseSpace M) :
    BoundedInvolutionLattice (PhaseFact P) where
  inv := PhaseFact.perp
  inv_antitone _ _ h := PhaseFact.perp_antitone h
  inv_inv := PhaseFact.perp_perp

/-- The involution on `PhaseFact P` coincides definitionally with `PhaseFact.perp`. -/
@[simp] theorem inv_eq_perp (X : PhaseFact P) : InvolutionLattice.inv X = X.perp := rfl

end PhaseFact

/-- Genuine `ComplementedLattice` structure on `PhaseFact P` for any orthocomplemented commutative
Girard phase space `P`, with orthocomplement `Xᶜ` (`PhaseFact.perp`). Together with
`PhaseFact.instCompleteLattice` and `PhaseFact.instBoundedInvolutionLattice`, this equips
`PhaseFact P` with a complete ortholattice structure. -/
theorem phaseFactComplementedLattice {M : Type u} [CommMonoid M]
    (P : GirardPhaseSpace M) (h : P.IsOrthocomplemented) : ComplementedLattice (PhaseFact P) :=
  ⟨fun X ↦ ⟨Xᶜ, InvolutionLattice.isCompl_inv_iff_inf_eq_bot.mpr
    ((PhaseFact.phaseFact_isOrtholattice_iff P).mpr h X)⟩⟩

/-- Summary theorem collecting complete ortholattice (`CompleteLattice`,
`BoundedInvolutionLattice`, `ComplementedLattice`, and `IsCompl X Xᶜ`), De Morgan, and quantale
residuation laws for the biorthogonally closed phase facts of an orthocomplemented Girard phase
space. -/
theorem phaseFact_perpPerp_completeOrtholattice {M : Type u} [CommMonoid M]
    (P : GirardPhaseSpace M) (h : P.IsOrthocomplemented) :
    (∀ X : PhaseFact P, X ⊓ Xᶜ = ⊥ ∧ X ⊔ Xᶜ = ⊤ ∧ Xᶜᶜ = X ∧ IsCompl X Xᶜ) ∧
    (∀ X Y : PhaseFact P, (X ⊓ Y)ᶜ = Xᶜ ⊔ Yᶜ ∧ (X ⊔ Y)ᶜ = Xᶜ ⊓ Yᶜ) ∧
    (∀ X Y Z : PhaseFact P, X * Y ≤ Z ↔ X ≤ Y.lolli Z) ∧
    Nonempty (BoundedInvolutionLattice (PhaseFact P)) ∧
    ComplementedLattice (PhaseFact P) ∧
    Nonempty (Quantale (PhaseFact P)) := by
  have hinf : ∀ X : PhaseFact P, X ⊓ Xᶜ = ⊥ := (PhaseFact.phaseFact_isOrtholattice_iff P).mpr h
  refine ⟨fun X ↦ ?_, fun X Y ↦ ⟨PhaseFact.perp_withConj X Y, PhaseFact.perp_plusDisj X Y⟩,
    fun X Y Z ↦ PhaseFact.tensor_le_iff_le_lolli X Y Z,
    ⟨PhaseFact.instBoundedInvolutionLattice P⟩,
    phaseFactComplementedLattice P h, ⟨PhaseFact.toQuantale P⟩⟩
  have hcompl : IsCompl X Xᶜ := InvolutionLattice.isCompl_inv_iff_inf_eq_bot.mpr (hinf X)
  exact ⟨hinf X, codisjoint_iff.mp hcompl.codisjoint, PhaseFact.compl_compl X, hcompl⟩

/-! ### Exponential submonoids, modalities, and the Seely isomorphism -/

/-- A Girard exponential submonoid `J` of `P` is a submonoid contained in `{1}^{⊥⊥}` whose elements
are fact-idempotent (`k ∈ {k * k}^{⊥⊥}`). -/
structure PhaseExpSubmonoid {M : Type u} [CommMonoid M] (P : GirardPhaseSpace M) where
  /-- The underlying submonoid `J ≤ M`. -/
  carrier : Submonoid M
  /-- Weakening condition: `J ⊆ {1}^{⊥⊥}`. -/
  subset_one : (carrier : Set M) ⊆ P.perpPerp {1}
  /-- Contraction condition: every `k ∈ J` satisfies `k ∈ {k * k}^{⊥⊥}`. -/
  idempotent : ∀ k ∈ carrier, k ∈ P.perpPerp {k * k}

namespace PhaseExpSubmonoid

variable {M : Type u} [CommMonoid M] {P : GirardPhaseSpace M}

/-- Construct a `PhaseExpSubmonoid` from a submonoid `J ⊆ {1}^{⊥⊥}` of idempotent elements. -/
@[expose] def ofIdempotent (P : GirardPhaseSpace M) (J : Submonoid M)
    (h1 : (J : Set M) ⊆ P.perpPerp {1}) (hidem : ∀ k ∈ J, k * k = k) : PhaseExpSubmonoid P where
  carrier := J; subset_one := h1
  idempotent k hk := by rw [hidem k hk]; exact P.subset_perpPerp {k} (Set.mem_singleton k)

/-- The trivial exponential submonoid `{1}` exists in every commutative Girard phase space. -/
@[expose] def trivial (P : GirardPhaseSpace M) : PhaseExpSubmonoid P :=
  ofIdempotent P ⊥
    (fun k hk ↦ by have hk1 : k = 1 := hk; subst hk1; exact P.subset_perpPerp {1} rfl)
    (fun k hk ↦ by have hk1 : k = 1 := hk; subst hk1; simp)

/-- Canonical bridge from `(P, E)` to `LinearLogic.PhaseExpSpace M`. -/
@[expose] def toPhaseExpSpace (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P) :
    LinearLogic.PhaseExpSpace M where
  toIntuitionisticPhaseSpace := P.toIntuitionisticPhaseSpace
  bot := P.perpPerp ∅; bot_mem' := P.perpPerp_idem ∅
  bot_subset' Z hZ := by
    have hcl : P.perpPerp Z = Z := hZ; rw [← hcl]; exact P.perpPerp_monotone (Set.empty_subset Z)
  mul_bot_subset' X := by
    have h := P.perpPerp_mul_subset ∅ X; rw [mul_comm, Set.empty_mul] at h; exact h
  expMonoid := E.carrier
  exp_subset_one' := by rw [P.toIntuitionisticPhaseSpace_closure]; exact E.subset_one
  exp_idempotent' k hk := by rw [P.toIntuitionisticPhaseSpace_closure]; exact E.idempotent k hk

/-- The "of course" exponential modality `!X = (X ∩ J)^{⊥⊥}`. -/
@[expose] def bang (E : PhaseExpSubmonoid P) (X : PhaseFact P) : PhaseFact P :=
  PhaseFact.closure P ((X : Set M) ∩ (E.carrier : Set M))

/-- The "why not" exponential modality `?X = (!(X^⊥))^⊥`. -/
@[expose] def whyNot (E : PhaseExpSubmonoid P) (X : PhaseFact P) : PhaseFact P :=
  (E.bang X.perp).perp

/-- Coercion of `bang`. -/
@[simp, grind =] theorem coe_bang (E : PhaseExpSubmonoid P) (X : PhaseFact P) :
    ((E.bang X : PhaseFact P) : Set M) = P.perpPerp ((X : Set M) ∩ (E.carrier : Set M)) := rfl

/-- De Morgan law for `!`: `(!X)^⊥ = ?(X^⊥)`. -/
@[simp, grind =] theorem perp_bang (E : PhaseExpSubmonoid P) (X : PhaseFact P) :
    (E.bang X).perp = E.whyNot X.perp := by rw [whyNot, PhaseFact.perp_perp]

/-- De Morgan law for `?`: `(?X)^⊥ = !(X^⊥)`. -/
@[simp, grind =] theorem perp_whyNot (E : PhaseExpSubmonoid P) (X : PhaseFact P) :
    (E.whyNot X).perp = E.bang X.perp := by rw [whyNot, PhaseFact.perp_perp]

/-- Dereliction: `!X ≤ X`. -/
theorem bang_le (E : PhaseExpSubmonoid P) (X : PhaseFact P) : E.bang X ≤ X :=
  PhaseFact.closure_le_iff.mpr Set.inter_subset_left

/-- Monotonicity of `!`. -/
theorem bang_mono (E : PhaseExpSubmonoid P) {X Y : PhaseFact P} (h : X ≤ Y) :
    E.bang X ≤ E.bang Y :=
  PhaseFact.closure_le_iff.mpr
    ((Set.inter_subset_inter_left (E.carrier : Set M) h).trans (P.subset_perpPerp _))

/-- Digging / idempotence of `!`: `!!X = !X`. -/
@[simp, grind =] theorem bang_bang (E : PhaseExpSubmonoid P) (X : PhaseFact P) :
    E.bang (E.bang X) = E.bang X :=
  le_antisymm (E.bang_le _) (PhaseFact.closure_le_iff.mpr fun _ ⟨hkX, hkJ⟩ ↦
    P.subset_perpPerp _ ⟨P.subset_perpPerp _ ⟨hkX, hkJ⟩, hkJ⟩)

/-- Weakening: `!X ≤ 1`. -/
theorem bang_le_one (E : PhaseExpSubmonoid P) (X : PhaseFact P) : E.bang X ≤ PhaseFact.one P :=
  PhaseFact.closure_le_iff.mpr (Set.inter_subset_right.trans E.subset_one)

/-- Contraction: `!X ≤ !X ⊗ !X`. -/
theorem bang_le_tensor_self (E : PhaseExpSubmonoid P) (X : PhaseFact P) :
    E.bang X ≤ (E.bang X).tensor (E.bang X) :=
  PhaseFact.closure_le_iff.mpr fun k ⟨hkX, hkJ⟩ ↦
    have hk_mem : k ∈ E.bang X := P.subset_perpPerp _ ⟨hkX, hkJ⟩
    have hsub : ({k * k} : Set M) ⊆ (E.bang X : Set M) * (E.bang X : Set M) :=
      Set.singleton_subset_iff.mpr ⟨k, hk_mem, k, hk_mem, rfl⟩
    P.perpPerp_monotone hsub (E.idempotent k hkJ)

/-- Exponential of additive truth is multiplicative unit: `!⊤ = 1`. -/
@[simp, grind =] theorem bang_top (E : PhaseExpSubmonoid P) :
    E.bang (PhaseFact.topFact P) = PhaseFact.one P :=
  le_antisymm (E.bang_le_one _)
    (PhaseFact.closure_le_iff.mpr (Set.singleton_subset_iff.mpr
      (P.subset_perpPerp _ ⟨Set.mem_univ 1, E.carrier.one_mem⟩)))

private theorem mul_mem_of_mem_one {X : PhaseFact P} {a b : M}
    (ha : a ∈ X) (hb : b ∈ P.perpPerp {1}) : a * b ∈ X := by
  have hcl : a * b ∈ X.tensor (PhaseFact.one P) := P.subset_perpPerp _ ⟨a, ha, b, hb, rfl⟩
  rwa [PhaseFact.tensor_one] at hcl

/-- Girard's Seely isomorphism: `!(X & Y) = !X ⊗ !Y` in every commutative Girard phase space
equipped with an exponential submonoid `E`. -/
theorem seely_iso (E : PhaseExpSubmonoid P) (X Y : PhaseFact P) :
    E.bang (X.withConj Y) = (E.bang X).tensor (E.bang Y) := by
  apply le_antisymm
  · refine PhaseFact.closure_le_iff.mpr fun k ⟨⟨hkX, hkY⟩, hkJ⟩ ↦ ?_
    have hk1 : k ∈ E.bang X := P.subset_perpPerp _ ⟨hkX, hkJ⟩
    have hk2 : k ∈ E.bang Y := P.subset_perpPerp _ ⟨hkY, hkJ⟩
    have hsub : ({k * k} : Set M) ⊆ (E.bang X : Set M) * (E.bang Y : Set M) :=
      Set.singleton_subset_iff.mpr ⟨k, hk1, k, hk2, rfl⟩
    exact P.perpPerp_monotone hsub (E.idempotent k hkJ)
  · rw [PhaseFact.le_def, PhaseFact.coe_tensor, coe_bang, coe_bang, P.perpPerp_mul_perpPerp]
    refine PhaseFact.closure_le_iff.mpr ?_
    rintro _ ⟨a, ⟨haX, haJ⟩, b, ⟨hbY, hbJ⟩, rfl⟩
    refine P.subset_perpPerp _ ⟨⟨mul_mem_of_mem_one haX (E.subset_one hbJ), ?_⟩,
      E.carrier.mul_mem haJ hbJ⟩
    change a * b ∈ Y; rw [mul_comm]; exact mul_mem_of_mem_one hbY (E.subset_one haJ)

/-- Iterated Seely promotion lemma for a multiset of phase facts. -/
theorem prod_map_bang_le_bang {ι : Type*} (E : PhaseExpSubmonoid P) (s : Multiset ι)
    (f : ι → PhaseFact P) {A : PhaseFact P}
    (h : (s.map (fun i ↦ E.bang (f i))).prod ≤ A) :
    (s.map (fun i ↦ E.bang (f i))).prod ≤ E.bang A := by
  have hprod_eq : ∃ Z : PhaseFact P, (s.map (fun i ↦ E.bang (f i))).prod = E.bang Z := by
    clear h
    induction s using Multiset.induction_on with
    | empty => exact ⟨PhaseFact.topFact P, by simp [bang_top]⟩
    | cons a s ih =>
      rcases ih with ⟨Z, hZ⟩
      exact ⟨(f a).withConj Z, by
        rw [Multiset.map_cons, Multiset.prod_cons, hZ, PhaseFact.mul_eq_tensor, ← E.seely_iso]⟩
  rcases hprod_eq with ⟨Z, hZ⟩; rw [hZ] at h ⊢
  calc E.bang Z = E.bang (E.bang Z) := (E.bang_bang Z).symm
    _ ≤ E.bang A := E.bang_mono h

end PhaseExpSubmonoid

/-! ### Classical MELL syntax, one-sided sequent calculus, and MALL embedding -/

/-- Formulas of Classical $\mathrm{MELL}$ in negation normal form over atoms `α`. -/
inductive LinearFormula (α : Type u) : Type u
  | posAtom (a : α) | negAtom (a : α) | one | bot | top | zero
  | tensor (A B : LinearFormula α) | par (A B : LinearFormula α)
  | withConj (A B : LinearFormula α) | plusDisj (A B : LinearFormula α)
  | bang (A : LinearFormula α) | whyNot (A : LinearFormula α)
  deriving DecidableEq

namespace LinearFormula

variable {α : Type u}

/-- Involutive De Morgan linear negation `A^⊥` on `LinearFormula α`. -/
@[expose] def neg : LinearFormula α → LinearFormula α
  | .posAtom a => .negAtom a | .negAtom a => .posAtom a
  | .one => .bot | .bot => .one | .top => .zero | .zero => .top
  | .tensor A B => .par A.neg B.neg | .par A B => .tensor A.neg B.neg
  | .withConj A B => .plusDisj A.neg B.neg | .plusDisj A B => .withConj A.neg B.neg
  | .bang A => .whyNot A.neg | .whyNot A => .bang A.neg

/-- Linear negation is strictly involutive: `(A^⊥)^⊥ = A`. -/
@[simp, grind =] theorem neg_neg (A : LinearFormula α) : A.neg.neg = A := by
  induction A with
  | posAtom _ | negAtom _ | one | bot | top | zero => rfl
  | tensor _ _ ihA ihB | par _ _ ihA ihB | withConj _ _ ihA ihB | plusDisj _ _ ihA ihB =>
    simp [neg, ihA, ihB]
  | bang _ ih | whyNot _ ih => simp [neg, ih]

/-- Derived linear implication `A ⊸ B := A^⊥ ⅋ B`. -/
@[expose] def lolli (A B : LinearFormula α) : LinearFormula α := .par A.neg B

end LinearFormula

/-- One-sided Tait-style sequent calculus for Classical $\mathrm{MELL}$ over multiset sequents
(so structural Exchange holds natively by multiset equality). -/
inductive SeqProves {α : Type u} : Multiset (LinearFormula α) → Prop
  | ax (A : LinearFormula α) : SeqProves {A, A.neg}
  | cut {Γ Δ : Multiset (LinearFormula α)} {A : LinearFormula α} :
      SeqProves (A ::ₘ Γ) → SeqProves (A.neg ::ₘ Δ) → SeqProves (Γ + Δ)
  | one : SeqProves {.one}
  | bot {Γ : Multiset (LinearFormula α)} : SeqProves Γ → SeqProves (.bot ::ₘ Γ)
  | tensor {Γ Δ : Multiset (LinearFormula α)} {A B : LinearFormula α} :
      SeqProves (A ::ₘ Γ) → SeqProves (B ::ₘ Δ) → SeqProves (.tensor A B ::ₘ (Γ + Δ))
  | par {Γ : Multiset (LinearFormula α)} {A B : LinearFormula α} :
      SeqProves (A ::ₘ B ::ₘ Γ) → SeqProves (.par A B ::ₘ Γ)
  | top (Γ : Multiset (LinearFormula α)) : SeqProves (.top ::ₘ Γ)
  | withConj {Γ : Multiset (LinearFormula α)} {A B : LinearFormula α} :
      SeqProves (A ::ₘ Γ) → SeqProves (B ::ₘ Γ) → SeqProves (.withConj A B ::ₘ Γ)
  | plusLeft {Γ : Multiset (LinearFormula α)} {A B : LinearFormula α} :
      SeqProves (A ::ₘ Γ) → SeqProves (.plusDisj A B ::ₘ Γ)
  | plusRight {Γ : Multiset (LinearFormula α)} {A B : LinearFormula α} :
      SeqProves (B ::ₘ Γ) → SeqProves (.plusDisj A B ::ₘ Γ)
  | derelict {Γ : Multiset (LinearFormula α)} {A : LinearFormula α} :
      SeqProves (A ::ₘ Γ) → SeqProves (.whyNot A ::ₘ Γ)
  | weaken {Γ : Multiset (LinearFormula α)} (A : LinearFormula α) :
      SeqProves Γ → SeqProves (.whyNot A ::ₘ Γ)
  | contract {Γ : Multiset (LinearFormula α)} {A : LinearFormula α} :
      SeqProves (.whyNot A ::ₘ .whyNot A ::ₘ Γ) → SeqProves (.whyNot A ::ₘ Γ)
  | promote {Δ : Multiset (LinearFormula α)} {A : LinearFormula α} :
      SeqProves (A ::ₘ Δ.map LinearFormula.whyNot) →
      SeqProves (.bang A ::ₘ Δ.map LinearFormula.whyNot)

/-- Structural Exchange on list sequents: permuting a list preserves `SeqProves`. -/
theorem SeqProves.exchange {α : Type u} {l₁ l₂ : List (LinearFormula α)} (hperm : l₁.Perm l₂)
    (h : SeqProves (l₁ : Multiset (LinearFormula α))) :
    SeqProves (l₂ : Multiset (LinearFormula α)) := by rwa [← Multiset.coe_eq_coe.mpr hperm]

/-- Embedding of `LinearLogic.MALLFormula α` into `LinearFormula α`. -/
@[expose] def mallFormulaToLinear {α : Type u} : LinearLogic.MALLFormula α → LinearFormula α
  | .atom a => .posAtom a | .bot => .bot | .one => .one | .top => .top | .zero => .zero
  | .tensor φ ψ => .tensor (mallFormulaToLinear φ) (mallFormulaToLinear ψ)
  | .lolli φ ψ => .par (mallFormulaToLinear φ).neg (mallFormulaToLinear ψ)
  | .parr φ ψ => .par (mallFormulaToLinear φ) (mallFormulaToLinear ψ)
  | .amp φ ψ => .withConj (mallFormulaToLinear φ) (mallFormulaToLinear ψ)
  | .plus φ ψ => .plusDisj (mallFormulaToLinear φ) (mallFormulaToLinear ψ)

private theorem seqProves_ax_symm {α : Type u} (A : LinearFormula α) :
    SeqProves (A.neg ::ₘ {A}) := by
  have h := SeqProves.ax A.neg; rwa [LinearFormula.neg_neg] at h

private theorem seqProves_elim_bot {α : Type u} {Γ : Multiset (LinearFormula α)}
    (h : SeqProves (.bot ::ₘ Γ)) : SeqProves Γ := by
  have h1 : SeqProves ((LinearFormula.bot (α := α)).neg ::ₘ 0) := SeqProves.one
  simpa using SeqProves.cut h h1

private theorem seqProves_elim_tensor_one {α : Type u} {Γ : Multiset (LinearFormula α)}
    {A : LinearFormula α} (h : SeqProves (.tensor A .one ::ₘ Γ)) : SeqProves (A ::ₘ Γ) := by
  have hbot : SeqProves (A.neg ::ₘ .bot ::ₘ {A}) := by
    rw [Multiset.cons_swap]; exact SeqProves.bot (seqProves_ax_symm A)
  have hpar : SeqProves ((LinearFormula.tensor A .one).neg ::ₘ {A}) := SeqProves.par hbot
  have hcut := SeqProves.cut h hpar; rwa [add_comm, Multiset.singleton_add] at hcut

/-- Faithful translation of two-sided `LinearLogic.MALLDeriv Γ φ` derivations into one-sided
`SeqProves` derivations. -/
theorem mallDeriv_to_seqProves {α : Type u} {Γ : Multiset (LinearLogic.MALLFormula α)}
    {φ : LinearLogic.MALLFormula α} (d : LinearLogic.MALLDeriv Γ φ) :
    SeqProves (mallFormulaToLinear φ ::ₘ Γ.map (fun ψ ↦ (mallFormulaToLinear ψ).neg)) := by
  let tr := @mallFormulaToLinear α
  let negMap : Multiset (LinearLogic.MALLFormula α) → Multiset (LinearFormula α) :=
    Multiset.map (fun ψ ↦ (tr ψ).neg)
  change SeqProves (tr φ ::ₘ negMap Γ)
  induction d with
  | ax φ => simpa [negMap] using SeqProves.ax (tr φ)
  | @raa Γ φ _ ih =>
    simp only [negMap, Multiset.map_add, Multiset.map_singleton, tr, mallFormulaToLinear,
      LinearLogic.MALLFormula.neg_def, LinearFormula.neg, LinearFormula.neg_neg] at ih
    exact seqProves_elim_tensor_one (seqProves_elim_bot (by simpa [add_comm] using ih))
  | topI _ => exact SeqProves.top _
  | @zeroE Γ Δ φ _ ih =>
    have htop : SeqProves ((LinearFormula.zero (α := α)).neg ::ₘ (tr φ ::ₘ negMap Δ)) :=
      SeqProves.top _
    simpa [negMap, Multiset.map_add, Multiset.add_cons, add_comm, add_left_comm, add_assoc] using
      SeqProves.cut ih htop
  | @tensorI Γ Δ φ ψ _ _ ih₁ ih₂ =>
    change SeqProves (.tensor (tr φ) (tr ψ) ::ₘ negMap (Γ + Δ))
    simpa [negMap, Multiset.map_add] using SeqProves.tensor ih₁ ih₂
  | @tensorE Γ Δ φ ψ χ _ _ ih₁ ih₂ =>
    have hpar : SeqProves ((LinearFormula.tensor (tr φ) (tr ψ)).neg ::ₘ (tr χ ::ₘ negMap Δ)) :=
      SeqProves.par (by simpa [negMap, Multiset.map_add, Multiset.add_cons, Multiset.cons_swap,
        add_comm, add_left_comm, add_assoc] using ih₂)
    simpa [negMap, Multiset.map_add, Multiset.add_cons, add_comm, add_left_comm, add_assoc] using
      SeqProves.cut ih₁ hpar
  | oneI => change SeqProves {.one}; exact SeqProves.one
  | @oneE Γ Δ φ _ _ ih₁ ih₂ =>
    have hbot : SeqProves ((LinearFormula.one (α := α)).neg ::ₘ (tr φ ::ₘ negMap Γ)) :=
      SeqProves.bot ih₁
    simpa [negMap, Multiset.map_add, Multiset.add_cons, add_comm, add_left_comm, add_assoc] using
      SeqProves.cut ih₂ hbot
  | @lolliI Γ φ ψ _ ih =>
    exact SeqProves.par (by
      simpa [negMap, Multiset.map_add, Multiset.add_cons, Multiset.cons_swap, add_comm] using ih)
  | @lolliE Γ Δ φ ψ _ _ ih₁ ih₂ =>
    have ht : SeqProves (.tensor (tr φ) (tr ψ).neg ::ₘ (negMap Δ + {tr ψ})) :=
      SeqProves.tensor ih₂ (seqProves_ax_symm (tr ψ))
    have hneg : (LinearFormula.par (tr φ).neg (tr ψ)).neg = .tensor (tr φ) (tr ψ).neg := by
      simp [LinearFormula.neg]
    rw [← hneg] at ht
    simpa [negMap, Multiset.map_add, Multiset.add_cons, add_comm, add_left_comm, add_assoc] using
      SeqProves.cut ih₁ ht
  | @parrI Γ φ ψ _ ih =>
    have h0 : SeqProves (.tensor (tr φ) .one ::ₘ .tensor (tr ψ) .one ::ₘ negMap Γ) := by
      apply seqProves_elim_bot
      have hneg' : ∀ η : LinearLogic.MALLFormula α, (tr η.neg).neg = .tensor (tr η) .one :=
        fun η ↦ by
          simp [tr, LinearLogic.MALLFormula.neg_def, mallFormulaToLinear, LinearFormula.neg]
      simpa [negMap, Multiset.map_add, Multiset.add_cons, hneg', tr, mallFormulaToLinear,
        add_comm, add_left_comm, add_assoc] using ih
    have h1 := seqProves_elim_tensor_one h0; rw [Multiset.cons_swap] at h1
    have h2 := seqProves_elim_tensor_one h1; rw [Multiset.cons_swap] at h2
    exact SeqProves.par h2
  | @parrE Γ Δ Θ φ ψ _ _ _ ih₁ ih₂ ih₃ =>
    have h2 := seqProves_elim_bot (by
      simpa [negMap, tr, mallFormulaToLinear, Multiset.map_add, Multiset.add_cons, add_comm]
        using ih₂)
    have h3 := seqProves_elim_bot (by
      simpa [negMap, tr, mallFormulaToLinear, Multiset.map_add, Multiset.add_cons, add_comm]
        using ih₃)
    have ht : SeqProves ((LinearFormula.par (tr φ) (tr ψ)).neg ::ₘ (negMap Δ + negMap Θ)) :=
      SeqProves.tensor h2 h3
    change SeqProves (.bot ::ₘ negMap (Γ + Δ + Θ))
    simpa [negMap, Multiset.map_add, add_assoc] using SeqProves.bot (SeqProves.cut ih₁ ht)
  | @ampI Γ φ ψ _ _ ih₁ ih₂ => exact SeqProves.withConj ih₁ ih₂
  | @ampE₁ Γ φ ψ _ ih =>
    have hp : SeqProves ((LinearFormula.withConj (tr φ) (tr ψ)).neg ::ₘ {tr φ}) :=
      SeqProves.plusLeft (seqProves_ax_symm (tr φ))
    have hcut := SeqProves.cut ih hp; rwa [add_comm, Multiset.singleton_add] at hcut
  | @ampE₂ Γ φ ψ _ ih =>
    have hp : SeqProves ((LinearFormula.withConj (tr φ) (tr ψ)).neg ::ₘ {tr ψ}) :=
      SeqProves.plusRight (seqProves_ax_symm (tr ψ))
    have hcut := SeqProves.cut ih hp; rwa [add_comm, Multiset.singleton_add] at hcut
  | @plusI₁ Γ φ ψ _ ih => exact SeqProves.plusLeft ih
  | @plusI₂ Γ φ ψ _ ih => exact SeqProves.plusRight ih
  | @plusE Γ Δ φ ψ χ _ _ _ ih₁ ih₂ ih₃ =>
    have hw : SeqProves ((LinearFormula.plusDisj (tr φ) (tr ψ)).neg ::ₘ (tr χ ::ₘ negMap Δ)) :=
      SeqProves.withConj
        (by simpa [negMap, Multiset.map_add, Multiset.add_cons, Multiset.cons_swap, add_comm]
          using ih₂)
        (by simpa [negMap, Multiset.map_add, Multiset.add_cons, Multiset.cons_swap, add_comm]
          using ih₃)
    simpa [negMap, Multiset.map_add, Multiset.add_cons, add_comm, add_left_comm, add_assoc] using
      SeqProves.cut ih₁ hw

/-- Bridge from `LinearLogic.MALLProves` to `SeqProves`. -/
theorem mallProves_to_seqProves {α : Type u} {Γ : Multiset (LinearLogic.MALLFormula α)}
    {φ : LinearLogic.MALLFormula α} (h : LinearLogic.MALLProves Γ φ) :
    SeqProves (mallFormulaToLinear φ ::ₘ Γ.map (fun ψ ↦ (mallFormulaToLinear ψ).neg)) :=
  let ⟨d⟩ := h; mallDeriv_to_seqProves d

/-! ### Phase semantics valuation and soundness -/

section Semantics

variable {M : Type u} [CommMonoid M] {α : Type u}

/-- Evaluate a `LinearFormula α` in `(P, E)` under an atomic valuation `v : α → PhaseFact P`. -/
@[expose] noncomputable def evalFormula (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
    (v : α → PhaseFact P) : LinearFormula α → PhaseFact P
  | .posAtom a => v a | .negAtom a => (v a)ᶜ
  | .one => PhaseFact.one P | .bot => PhaseFact.bottom P
  | .top => PhaseFact.topFact P | .zero => PhaseFact.zeroFact P
  | .tensor A B => (evalFormula P E v A).tensor (evalFormula P E v B)
  | .par A B => (evalFormula P E v A).par (evalFormula P E v B)
  | .withConj A B => (evalFormula P E v A).withConj (evalFormula P E v B)
  | .plusDisj A B => (evalFormula P E v A).plusDisj (evalFormula P E v B)
  | .bang A => E.bang (evalFormula P E v A) | .whyNot A => E.whyNot (evalFormula P E v A)

/-- Formula evaluation commutes with involutive linear negation. -/
@[simp, grind =] theorem evalFormula_neg (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
    (v : α → PhaseFact P) (A : LinearFormula α) :
    evalFormula P E v A.neg = (evalFormula P E v A)ᶜ := by
  induction A with
  | posAtom _ => rfl | negAtom _ => simp [evalFormula, LinearFormula.neg]
  | one => exact (PhaseFact.perp_one P).symm | bot => exact (PhaseFact.perp_bottom P).symm
  | top => exact (PhaseFact.perp_topFact P).symm | zero => exact (PhaseFact.perp_zeroFact P).symm
  | tensor _ _ ihA ihB | par _ _ ihA ihB | withConj _ _ ihA ihB | plusDisj _ _ ihA ihB =>
    simp [evalFormula, LinearFormula.neg, ihA, ihB, ← PhaseFact.perp_eq_compl]
  | bang _ ih | whyNot _ ih =>
    simp [evalFormula, LinearFormula.neg, ih, ← PhaseFact.perp_eq_compl]

/-- Evaluate a multiset sequent `Γ` as `⅋ Γ = (⨂_{A ∈ Γ} ⟦A⟧^⊥)^⊥`. -/
@[expose] noncomputable def evalSequent (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
    (v : α → PhaseFact P) (Γ : Multiset (LinearFormula α)) : PhaseFact P :=
  ((Γ.map (fun A ↦ (evalFormula P E v A)ᶜ)).prod)ᶜ

/-- Evaluating the empty sequent yields `⊥`. -/
@[simp, grind =] theorem evalSequent_zero (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
    (v : α → PhaseFact P) : evalSequent P E v 0 = PhaseFact.bottom P := by
  simp [evalSequent, ← PhaseFact.perp_eq_compl]

/-- Evaluating a singleton sequent `{A}` yields `⟦A⟧`. -/
@[simp, grind =] theorem evalSequent_singleton (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
    (v : α → PhaseFact P) (A : LinearFormula α) :
    evalSequent P E v {A} = evalFormula P E v A := by simp [evalSequent]

/-- Dual validity characterization: `1 ≤ ⅋ Γ ↔ (⨂_{A ∈ Γ} ⟦A⟧^⊥) ≤ ⊥`. -/
theorem one_le_evalSequent_iff (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
    (v : α → PhaseFact P) (Γ : Multiset (LinearFormula α)) :
    (1 : PhaseFact P) ≤ evalSequent P E v Γ ↔
      (Γ.map (fun A ↦ (evalFormula P E v A)ᶜ)).prod ≤ PhaseFact.bottom P := by
  rw [evalSequent, ← PhaseFact.compl_le_compl_iff, PhaseFact.compl_compl, PhaseFact.one_eq_one,
    ← PhaseFact.perp_eq_compl, PhaseFact.perp_one]

private theorem compl_mul_le_bottom_iff {P : GirardPhaseSpace M} {X Y : PhaseFact P} :
    Xᶜ * Y ≤ PhaseFact.bottom P ↔ Y ≤ X := by
  rw [mul_comm, PhaseFact.mul_eq_tensor, PhaseFact.tensor_le_iff_le_lolli,
    PhaseFact.lolli_bottom, PhaseFact.perp_eq_compl, PhaseFact.compl_compl]

/-- Girard's Phase Soundness Theorem for Classical $\mathrm{MELL}$: every provable sequent `⊢ Γ`
satisfies `1 ≤ ⅋ Γ` in every commutative Girard phase space `(P, E)` under every valuation `v`. -/
theorem girardPhase_sound (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
    (v : α → PhaseFact P) {Γ : Multiset (LinearFormula α)} (h : SeqProves Γ) :
    (1 : PhaseFact P) ≤ evalSequent P E v Γ := by
  rw [one_le_evalSequent_iff]
  induction h with
  | ax A =>
    change (({A, A.neg} : Multiset _).map (fun B ↦ (evalFormula P E v B)ᶜ)).prod ≤ _
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, evalFormula_neg, PhaseFact.compl_compl]
    exact compl_mul_le_bottom_iff.mpr le_rfl
  | @cut Γ Δ A _ _ ih₁ ih₂ =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ih₁ ih₂
    rw [evalFormula_neg, PhaseFact.compl_compl] at ih₂
    rw [Multiset.map_add, Multiset.prod_add]
    exact (mul_le_mul_left (compl_mul_le_bottom_iff.mp ih₁) _).trans ih₂
  | one =>
    rw [Multiset.map_singleton, Multiset.prod_singleton, evalFormula]
    change (PhaseFact.one P).perp ≤ PhaseFact.bottom P; rw [PhaseFact.perp_one]
  | bot _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, evalFormula]
    change (PhaseFact.bottom P).perp * _ ≤ _
    rw [PhaseFact.perp_bottom, ← PhaseFact.one_eq_one, one_mul]; exact ih
  | @tensor Γ Δ A B _ _ ih₁ ih₂ =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ih₁ ih₂
    rw [Multiset.map_cons, Multiset.map_add, Multiset.prod_cons, Multiset.prod_add, evalFormula]
    exact compl_mul_le_bottom_iff.mpr
      (mul_le_mul' (compl_mul_le_bottom_iff.mp ih₁) (compl_mul_le_bottom_iff.mp ih₂))
  | @par Γ A B _ ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at ih
    rw [Multiset.map_cons, Multiset.prod_cons, evalFormula]
    change (PhaseFact.par (evalFormula P E v A) (evalFormula P E v B)).perp * _ ≤ _
    rw [PhaseFact.perp_par, ← PhaseFact.mul_eq_tensor, mul_assoc]; exact ih
  | top Γ =>
    rw [Multiset.map_cons, Multiset.prod_cons, evalFormula]
    change (PhaseFact.topFact P).perp * _ ≤ _
    rw [PhaseFact.perp_topFact, ← PhaseFact.bot_eq_zeroFact, Quantale.bot_mul]; exact bot_le
  | @withConj Γ A B _ _ ih₁ ih₂ =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ih₁ ih₂ ⊢
    rw [evalFormula, ← PhaseFact.inf_eq_withConj]
    exact compl_mul_le_bottom_iff.mpr
      (le_inf (compl_mul_le_bottom_iff.mp ih₁) (compl_mul_le_bottom_iff.mp ih₂))
  | @plusLeft Γ A B _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [evalFormula, ← PhaseFact.sup_eq_plusDisj]
    exact compl_mul_le_bottom_iff.mpr ((compl_mul_le_bottom_iff.mp ih).trans le_sup_left)
  | @plusRight Γ A B _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [evalFormula, ← PhaseFact.sup_eq_plusDisj]
    exact compl_mul_le_bottom_iff.mpr ((compl_mul_le_bottom_iff.mp ih).trans le_sup_right)
  | @derelict Γ A _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ih ⊢; rw [evalFormula]
    have hle : (E.whyNot (evalFormula P E v A))ᶜ ≤ (evalFormula P E v A)ᶜ := by
      change (E.whyNot _).perp ≤ (evalFormula P E v A).perp; rw [E.perp_whyNot]; exact E.bang_le _
    exact (mul_le_mul_left hle _).trans ih
  | @weaken Γ A _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, evalFormula]
    have hle : (E.whyNot (evalFormula P E v A))ᶜ ≤ 1 := by
      change (E.whyNot _).perp ≤ PhaseFact.one P; rw [E.perp_whyNot]; exact E.bang_le_one _
    exact ((mul_le_mul_left hle _).trans (by rw [one_mul])).trans ih
  | @contract Γ A _ ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at ih
    rw [Multiset.map_cons, Multiset.prod_cons]; rw [evalFormula] at ih ⊢
    have hle : (E.whyNot (evalFormula P E v A))ᶜ ≤
        (E.whyNot (evalFormula P E v A))ᶜ * (E.whyNot (evalFormula P E v A))ᶜ := by
      change (E.whyNot _).perp ≤ ((E.whyNot _).perp).tensor ((E.whyNot _).perp)
      rw [E.perp_whyNot]; exact E.bang_le_tensor_self _
    exact ((mul_le_mul_left hle _).trans (by rw [mul_assoc])).trans ih
  | @promote Δ A _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ih ⊢; rw [evalFormula]
    have hA : ((Δ.map LinearFormula.whyNot).map (fun C ↦ (evalFormula P E v C)ᶜ)).prod ≤
        evalFormula P E v A := compl_mul_le_bottom_iff.mp ih
    rw [Multiset.map_map] at hA ⊢
    have hfn : (fun x ↦ (evalFormula P E v (LinearFormula.whyNot x))ᶜ) =
        (fun x ↦ E.bang (evalFormula P E v x)ᶜ) := funext fun x ↦ E.perp_whyNot _
    have hA' : (Δ.map (fun x ↦ E.bang (evalFormula P E v x)ᶜ)).prod ≤ evalFormula P E v A := by
      simpa [Function.comp_def, hfn] using hA
    refine compl_mul_le_bottom_iff.mpr ?_
    simpa [Function.comp_def, hfn] using E.prod_map_bang_le_bang Δ _ hA'

end Semantics

/-! ### Canonical syntactic Lindenbaum phase space and Girard's completeness theorem -/

section Completeness

variable {α : Type u}

/-- The canonical syntactic Lindenbaum phase space on `Multiplicative (Multiset (LinearFormula α))`
with pole `{Γ | SeqProves (toAdd Γ)}`. -/
@[expose] def syntacticPhaseSpace (α : Type u) :
    GirardPhaseSpace (Multiplicative (Multiset (LinearFormula α))) where
  pole := {m | SeqProves (Multiplicative.toAdd m)}

private theorem seqProves_weaken_whyNot {Δ Θ : Multiset (LinearFormula α)}
    (hΔ : ∀ C ∈ Δ, ∃ B, C = .whyNot B) (hΘ : SeqProves Θ) : SeqProves (Δ + Θ) := by
  induction Δ using Multiset.induction_on with
  | empty => simpa using hΘ
  | cons C Δ ih =>
    rcases hΔ C (Multiset.mem_cons_self C Δ) with ⟨B, rfl⟩; rw [Multiset.cons_add]
    exact SeqProves.weaken B (ih fun D hD ↦ hΔ D (Multiset.mem_cons_of_mem hD))

private theorem seqProves_contract_whyNot {Δ Θ : Multiset (LinearFormula α)}
    (hΔ : ∀ C ∈ Δ, ∃ B, C = .whyNot B) (h : SeqProves (Δ + Δ + Θ)) : SeqProves (Δ + Θ) := by
  induction Δ using Multiset.induction_on generalizing Θ with
  | empty => simpa using h
  | cons C Δ ih =>
    rcases hΔ C (Multiset.mem_cons_self C Δ) with ⟨B, rfl⟩
    have h' : SeqProves (Δ + Δ + (.whyNot B ::ₘ .whyNot B ::ₘ Θ)) := by
      simpa [Multiset.cons_add, Multiset.add_cons, add_comm, add_left_comm, add_assoc] using h
    have hcon : SeqProves (.whyNot B ::ₘ .whyNot B ::ₘ (Δ + Θ)) := by
      simpa [Multiset.add_cons, add_comm, add_left_comm, add_assoc] using
        ih (fun D hD ↦ hΔ D (Multiset.mem_cons_of_mem hD)) h'
    simpa [Multiset.cons_add] using SeqProves.contract hcon

private theorem exists_map_whyNot {Γ : Multiset (LinearFormula α)}
    (hΓ : ∀ C ∈ Γ, ∃ B, C = .whyNot B) :
    ∃ Δ : Multiset (LinearFormula α), Γ = Δ.map LinearFormula.whyNot := by
  induction Γ using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons C Γ ih =>
    rcases hΓ C (Multiset.mem_cons_self C Γ) with ⟨B, rfl⟩
    rcases ih (fun D hD ↦ hΓ D (Multiset.mem_cons_of_mem hD)) with ⟨Δ, hΔ⟩
    exact ⟨B ::ₘ Δ, by simp [hΔ]⟩

/-- The canonical exponential submonoid of `?`-contexts in `syntacticPhaseSpace α`. -/
@[expose] def syntacticExpSubmonoid (α : Type u) : PhaseExpSubmonoid (syntacticPhaseSpace α) where
  carrier :=
    { carrier := {m | ∀ C ∈ Multiplicative.toAdd m, ∃ B, C = .whyNot B}
      one_mem' := fun _ hC ↦ by simp at hC
      mul_mem' := fun ha hb C hC ↦ by
        rw [toAdd_mul, Multiset.mem_add] at hC; exact hC.elim (ha C) (hb C) }
  subset_one := fun m hm y hy ↦ by
    have hy' : SeqProves (Multiplicative.toAdd y) := by
      simpa [syntacticPhaseSpace] using hy 1 (Set.mem_singleton 1)
    change SeqProves (Multiplicative.toAdd (m * y)); rw [toAdd_mul]
    exact seqProves_weaken_whyNot hm hy'
  idempotent := fun k hk y hy ↦ by
    have hy' : SeqProves (Multiplicative.toAdd k + Multiplicative.toAdd k +
        Multiplicative.toAdd y) := by
      simpa [syntacticPhaseSpace, toAdd_mul, add_comm, add_left_comm, add_assoc] using
        hy (k * k) (Set.mem_singleton (k * k))
    change SeqProves (Multiplicative.toAdd (k * y)); rw [toAdd_mul]
    exact seqProves_contract_whyNot hk hy'

/-- The syntactic phase fact `⟦A⟧_syn = {Γ | SeqProves (A ::ₘ Γ)} = {{A}}^⊥`. -/
@[expose] def syntacticFact (A : LinearFormula α) : PhaseFact (syntacticPhaseSpace α) :=
  ⟨(syntacticPhaseSpace α).perp {Multiplicative.ofAdd {A}},
    (syntacticPhaseSpace α).perp_perpPerp_eq _⟩

/-- Membership in `syntacticFact A`: `Γ ∈ syntacticFact A ↔ SeqProves (A ::ₘ Γ)`. -/
@[simp, grind =] theorem mem_syntacticFact_iff {A : LinearFormula α}
    {m : Multiplicative (Multiset (LinearFormula α))} :
    m ∈ syntacticFact A ↔ SeqProves (A ::ₘ Multiplicative.toAdd m) := by
  change m ∈ (syntacticPhaseSpace α).perp {Multiplicative.ofAdd {A}} ↔ _
  simp only [GirardPhaseSpace.mem_perp_iff, Set.mem_singleton_iff, forall_eq]
  change SeqProves (Multiplicative.toAdd (m * Multiplicative.ofAdd {A})) ↔ _
  rw [toAdd_mul, toAdd_ofAdd, add_comm, Multiset.singleton_add]

/-- Duality of syntactic facts: `(syntacticFact A)ᶜ = syntacticFact A.neg`. -/
@[simp, grind =] theorem syntacticFact_compl (A : LinearFormula α) :
    (syntacticFact A)ᶜ = syntacticFact A.neg := by
  refine SetLike.ext fun m ↦ ?_
  change m ∈ (syntacticPhaseSpace α).perp (syntacticFact A : Set _) ↔ _
  rw [GirardPhaseSpace.mem_perp_iff, mem_syntacticFact_iff]
  refine ⟨fun h ↦ ?_, fun hm y hy ↦ ?_⟩
  · have hax : Multiplicative.ofAdd {A.neg} ∈ syntacticFact A := by
      rw [mem_syntacticFact_iff, toAdd_ofAdd]; exact SeqProves.ax A
    have hm : SeqProves (Multiplicative.toAdd (m * Multiplicative.ofAdd {A.neg})) :=
      h (Multiplicative.ofAdd {A.neg}) hax
    rwa [toAdd_mul, toAdd_ofAdd, add_comm, Multiset.singleton_add] at hm
  · change SeqProves (Multiplicative.toAdd (m * y)); rw [toAdd_mul, add_comm]
    exact SeqProves.cut (mem_syntacticFact_iff.mp (SetLike.mem_coe.mp hy)) hm

private theorem syntactic_one_eq : PhaseFact.one (syntacticPhaseSpace α) = syntacticFact .one := by
  apply le_antisymm
  · refine PhaseFact.closure_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
    rw [SetLike.mem_coe, mem_syntacticFact_iff, toAdd_one]; exact SeqProves.one
  · rw [PhaseFact.le_def]; intro m hm y hy
    have hy' : SeqProves (Multiplicative.toAdd y) := by
      simpa [syntacticPhaseSpace] using hy 1 (Set.mem_singleton 1)
    change SeqProves (Multiplicative.toAdd (m * y)); rw [toAdd_mul]
    exact SeqProves.cut (mem_syntacticFact_iff.mp (SetLike.mem_coe.mp hm)) (SeqProves.bot hy')

private theorem syntactic_top_eq :
    PhaseFact.topFact (syntacticPhaseSpace α) = syntacticFact .top :=
  SetLike.ext fun m ↦ by
    rw [mem_syntacticFact_iff]; exact ⟨fun _ ↦ SeqProves.top _, fun _ ↦ Set.mem_univ m⟩

private theorem syntactic_tensor_eq (A B : LinearFormula α) :
    (syntacticFact A).tensor (syntacticFact B) = syntacticFact (.tensor A B) := by
  apply le_antisymm
  · refine PhaseFact.closure_le_iff.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, mem_syntacticFact_iff, toAdd_mul]
    exact SeqProves.tensor (mem_syntacticFact_iff.mp ha) (mem_syntacticFact_iff.mp hb)
  · rw [PhaseFact.le_def]; intro m hm y hy
    have ha : Multiplicative.ofAdd {A.neg} ∈ syntacticFact A := by
      rw [mem_syntacticFact_iff, toAdd_ofAdd]; exact SeqProves.ax A
    have hb : Multiplicative.ofAdd {B.neg} ∈ syntacticFact B := by
      rw [mem_syntacticFact_iff, toAdd_ofAdd]; exact SeqProves.ax B
    have hyab : SeqProves (A.neg ::ₘ B.neg ::ₘ Multiplicative.toAdd y) := by
      have h1 : SeqProves (Multiplicative.toAdd
          (y * (Multiplicative.ofAdd {A.neg} * Multiplicative.ofAdd {B.neg}))) :=
        hy _ ⟨_, ha, _, hb, rfl⟩
      simpa [toAdd_mul, toAdd_ofAdd, Multiset.singleton_add, add_comm,
        add_left_comm, add_assoc] using h1
    change SeqProves (Multiplicative.toAdd (m * y)); rw [toAdd_mul]
    exact SeqProves.cut (mem_syntacticFact_iff.mp (SetLike.mem_coe.mp hm)) (SeqProves.par hyab)

private theorem syntactic_withConj_eq (A B : LinearFormula α) :
    (syntacticFact A).withConj (syntacticFact B) = syntacticFact (.withConj A B) := by
  refine SetLike.ext fun m ↦ ?_
  change m ∈ syntacticFact A ∧ m ∈ syntacticFact B ↔ m ∈ syntacticFact (.withConj A B)
  simp only [mem_syntacticFact_iff]
  refine ⟨fun ⟨hA, hB⟩ ↦ SeqProves.withConj hA hB, fun hAB ↦ ⟨?_, ?_⟩⟩
  · have hp : SeqProves ((LinearFormula.withConj A B).neg ::ₘ {A}) :=
      SeqProves.plusLeft (seqProves_ax_symm A)
    have hcut := SeqProves.cut hAB hp; rwa [add_comm, Multiset.singleton_add] at hcut
  · have hp : SeqProves ((LinearFormula.withConj A B).neg ::ₘ {B}) :=
      SeqProves.plusRight (seqProves_ax_symm B)
    have hcut := SeqProves.cut hAB hp; rwa [add_comm, Multiset.singleton_add] at hcut

private theorem syntactic_bang_eq (A : LinearFormula α) :
    (syntacticExpSubmonoid α).bang (syntacticFact A) = syntacticFact (.bang A) := by
  apply le_antisymm
  · refine PhaseFact.closure_le_iff.mpr fun m ⟨hmA, hmJ⟩ ↦ ?_
    rw [SetLike.mem_coe, mem_syntacticFact_iff]
    have hmA' := mem_syntacticFact_iff.mp hmA
    rcases exists_map_whyNot hmJ with ⟨Δ, hΔ⟩; rw [hΔ] at hmA' ⊢; exact SeqProves.promote hmA'
  · rw [PhaseFact.le_def]; intro m hm y hy
    have hwn_mem : Multiplicative.ofAdd ({LinearFormula.whyNot A.neg} :
        Multiset (LinearFormula α)) ∈
        (syntacticFact A : Set (Multiplicative (Multiset (LinearFormula α)))) ∩
          ((syntacticExpSubmonoid α).carrier : Set _) := by
      refine ⟨?_, fun C hC ↦ ?_⟩
      · rw [SetLike.mem_coe, mem_syntacticFact_iff, toAdd_ofAdd]
        have hd : SeqProves (A.neg.whyNot ::ₘ A ::ₘ 0) := SeqProves.derelict (seqProves_ax_symm A)
        rwa [Multiset.cons_swap] at hd
      · rw [toAdd_ofAdd, Multiset.mem_singleton] at hC; exact ⟨A.neg, hC⟩
    have hy' : SeqProves ((LinearFormula.bang A).neg ::ₘ Multiplicative.toAdd y) := by
      have h1 : SeqProves (Multiplicative.toAdd (y * Multiplicative.ofAdd
          ({LinearFormula.whyNot A.neg} : Multiset (LinearFormula α)))) := hy _ hwn_mem
      simpa [toAdd_mul, toAdd_ofAdd, add_comm, Multiset.singleton_add, LinearFormula.neg] using h1
    change SeqProves (Multiplicative.toAdd (m * y)); rw [toAdd_mul]
    exact SeqProves.cut (mem_syntacticFact_iff.mp (SetLike.mem_coe.mp hm)) hy'

/-- Girard's Truth / Valuation Lemma: under `a ↦ syntacticFact (.posAtom a)`, every formula `A`
evaluates to `syntacticFact A`. -/
theorem syntactic_truth_lemma (A : LinearFormula α) :
    evalFormula (syntacticPhaseSpace α) (syntacticExpSubmonoid α)
      (fun a ↦ syntacticFact (.posAtom a)) A = syntacticFact A := by
  induction A with
  | posAtom _ => rfl | negAtom a => exact syntacticFact_compl (.posAtom a)
  | one => exact syntactic_one_eq
  | bot =>
    change PhaseFact.bottom (syntacticPhaseSpace α) = syntacticFact .bot
    rw [← PhaseFact.perp_one, PhaseFact.perp_eq_compl, syntactic_one_eq, syntacticFact_compl]; rfl
  | top => exact syntactic_top_eq
  | zero =>
    change PhaseFact.zeroFact (syntacticPhaseSpace α) = syntacticFact .zero
    rw [← PhaseFact.perp_topFact, PhaseFact.perp_eq_compl, syntactic_top_eq, syntacticFact_compl]
    rfl
  | tensor A B ihA ihB => rw [evalFormula, ihA, ihB, syntactic_tensor_eq]
  | par A B ihA ihB =>
    rw [evalFormula, ihA, ihB, PhaseFact.par, PhaseFact.perp_eq_compl, PhaseFact.perp_eq_compl,
      PhaseFact.perp_eq_compl, syntacticFact_compl, syntacticFact_compl, syntactic_tensor_eq,
      syntacticFact_compl]; simp [LinearFormula.neg]
  | withConj A B ihA ihB => rw [evalFormula, ihA, ihB, syntactic_withConj_eq]
  | plusDisj A B ihA ihB =>
    rw [evalFormula, ihA, ihB]
    have hcomp : ((syntacticFact A).plusDisj (syntacticFact B))ᶜ =
        (syntacticFact (.plusDisj A B))ᶜ := by
      change ((syntacticFact A).plusDisj (syntacticFact B)).perp = _
      rw [PhaseFact.perp_plusDisj, PhaseFact.perp_eq_compl, PhaseFact.perp_eq_compl,
        syntacticFact_compl, syntacticFact_compl, syntacticFact_compl, syntactic_withConj_eq]; rfl
    calc (syntacticFact A).plusDisj (syntacticFact B)
        = ((syntacticFact A).plusDisj (syntacticFact B))ᶜᶜ := (PhaseFact.compl_compl _).symm
      _ = (syntacticFact (.plusDisj A B))ᶜᶜ := by rw [hcomp]
      _ = syntacticFact (.plusDisj A B) := PhaseFact.compl_compl _
  | bang A ih => rw [evalFormula, ih, syntactic_bang_eq]
  | whyNot A ih =>
    rw [evalFormula, ih, PhaseExpSubmonoid.whyNot, PhaseFact.perp_eq_compl,
      PhaseFact.perp_eq_compl, syntacticFact_compl, syntactic_bang_eq, syntacticFact_compl]
    simp [LinearFormula.neg]

private theorem ofAdd_mem_prod_syntactic (Γ : Multiset (LinearFormula α)) :
    Multiplicative.ofAdd Γ ∈
      ((Γ.map (fun A ↦ (evalFormula (syntacticPhaseSpace α) (syntacticExpSubmonoid α)
          (fun a ↦ syntacticFact (.posAtom a)) A)ᶜ)).prod :
        PhaseFact (syntacticPhaseSpace α)) := by
  induction Γ using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, PhaseFact.one_eq_one, PhaseFact.one]
    exact (syntacticPhaseSpace α).subset_perpPerp {1} (Set.mem_singleton 1)
  | cons A Γ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, PhaseFact.mul_eq_tensor]
    have hA : Multiplicative.ofAdd {A} ∈
        (evalFormula (syntacticPhaseSpace α) (syntacticExpSubmonoid α)
          (fun a ↦ syntacticFact (.posAtom a)) A)ᶜ := by
      rw [syntactic_truth_lemma, syntacticFact_compl, mem_syntacticFact_iff, toAdd_ofAdd]
      exact seqProves_ax_symm A
    have hmul : Multiplicative.ofAdd {A} * Multiplicative.ofAdd Γ =
        Multiplicative.ofAdd (A ::ₘ Γ) := by rw [← ofAdd_add, Multiset.singleton_add]
    rw [← hmul]; exact (syntacticPhaseSpace α).subset_perpPerp _ ⟨_, hA, _, ih, rfl⟩

/-- Girard's Phase Soundness and Completeness Theorem for one-sided $\mathrm{MELL}$ sequents. -/
theorem girardPhase_sequent_soundComplete (Γ : Multiset (LinearFormula α)) :
    SeqProves Γ ↔
      ∀ (M : Type u) [CommMonoid M] (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
        (v : α → PhaseFact P), (1 : PhaseFact P) ≤ evalSequent P E v Γ := by
  refine ⟨fun h M _ P E v ↦ girardPhase_sound P E v h, fun h ↦ ?_⟩
  have hsyn := (one_le_evalSequent_iff _ _ _ _).mp
    (h (Multiplicative (Multiset (LinearFormula α))) (syntacticPhaseSpace α)
      (syntacticExpSubmonoid α) (fun a ↦ syntacticFact (.posAtom a)))
  have hmem : Multiplicative.ofAdd Γ ∈ PhaseFact.bottom (syntacticPhaseSpace α) :=
    PhaseFact.le_def.mp hsyn (ofAdd_mem_prod_syntactic Γ)
  simpa [syntacticPhaseSpace] using PhaseFact.mem_bottom_iff.mp hmem

/-- Girard's Phase Soundness and Completeness Theorem for single-formula theorems `⊢ A`. -/
theorem girardPhase_cmill_sequent_soundComplete (A : LinearFormula α) :
    SeqProves {A} ↔
      ∀ (M : Type u) [CommMonoid M] (P : GirardPhaseSpace M) (E : PhaseExpSubmonoid P)
        (v : α → PhaseFact P), (1 : PhaseFact P) ≤ evalFormula P E v A := by
  simpa [evalSequent_singleton] using girardPhase_sequent_soundComplete ({A} : Multiset _)

end Completeness

/-! ### Non-vacuity, sharpness, and consistency witnesses -/

/-- Non-vacuity witness on `ZMod 2` with pole `{0}`: an orthocomplemented commutative Girard phase
space with `1 ∉ pole` whose facts form a nontrivial complete ortholattice. -/
theorem boolPhaseSpace_witness :
    ∃ (M : Type) (_ : CommMonoid M) (P : GirardPhaseSpace M),
      P.IsOrthocomplemented ∧ Nontrivial (PhaseFact P) ∧ (1 : M) ∉ P.pole := by
  let P : GirardPhaseSpace (ZMod 2) := ⟨{0}⟩
  refine ⟨ZMod 2, inferInstance, P, ?_, ?_, ?_⟩
  · intro m hm x; fin_cases m
    · change (0 : ZMod 2) * x ∈ ({0} : Set (ZMod 2)); simp
    · change (1 : ZMod 2) * 1 ∈ ({0} : Set (ZMod 2)) at hm; simp at hm
  · refine ⟨⟨PhaseFact.zeroFact P, PhaseFact.topFact P, fun heq ↦ ?_⟩⟩
    have h1 : (1 : ZMod 2) ∈ PhaseFact.zeroFact P := by rw [heq]; exact Set.mem_univ 1
    have h11 : (1 : ZMod 2) * 1 ∈ ({0} : Set (ZMod 2)) := (PhaseFact.mem_zeroFact_iff.mp h1) 1
    simp at h11
  · change (1 : ZMod 2) ∉ ({0} : Set (ZMod 2)); simp

/-- Sharpness witness on the free commutative monoid `Multiplicative (PUnit →₀ ℕ)` with pole
`{ofAdd (Finsupp.single () 2)}`: all four units `0, ⊥, 1, ⊤` are pairwise distinct and
`IsOrthocomplemented` fails. -/
theorem freeCommMonoid_phaseSpace_witness :
    ∃ (M : Type) (_ : CommMonoid M) (P : GirardPhaseSpace M),
      ¬ P.IsOrthocomplemented ∧
      PhaseFact.zeroFact P ≠ PhaseFact.bottom P ∧ PhaseFact.bottom P ≠ PhaseFact.one P ∧
      PhaseFact.one P ≠ PhaseFact.topFact P ∧ PhaseFact.zeroFact P ≠ PhaseFact.one P ∧
      PhaseFact.bottom P ≠ PhaseFact.topFact P := by
  let e : ℕ → Multiplicative (PUnit →₀ ℕ) := fun n ↦ Multiplicative.ofAdd (Finsupp.single () n)
  let P : GirardPhaseSpace (Multiplicative (PUnit →₀ ℕ)) := ⟨{e 2}⟩
  have he_add : ∀ a b, e a * e b = e (a + b) := fun a b ↦ by
    simp [e, ← ofAdd_add, Finsupp.single_add]
  have he_inj : ∀ a b, e a = e b → a = b := fun a b h ↦ by
    simpa using congrArg (fun f : PUnit →₀ ℕ ↦ f ()) (Multiplicative.ofAdd.injective h)
  have he0_nb : e 0 ∉ PhaseFact.bottom P := fun h ↦ by
    have := he_inj 0 2 (PhaseFact.mem_bottom_iff.mp h); omega
  have he0_one : e 0 ∈ PhaseFact.one P := by
    have h1 : (1 : Multiplicative (PUnit →₀ ℕ)) = e 0 := by simp [e]
    rw [← h1]; exact P.subset_perpPerp {1} (Set.mem_singleton 1)
  refine ⟨Multiplicative (PUnit →₀ ℕ), inferInstance, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hortho
    have h10 := hortho (e 1) (by rw [he_add]; rfl) (e 0); rw [he_add] at h10
    have := he_inj 1 2 h10; omega
  · intro h
    have h3 : e 2 * e 1 ∈ P.pole :=
      (PhaseFact.mem_zeroFact_iff.mp (h ▸ PhaseFact.mem_bottom_iff.mpr rfl)) (e 1)
    rw [he_add] at h3; have := he_inj 3 2 h3; omega
  · exact fun h ↦ he0_nb (h ▸ he0_one)
  · intro h
    have h1 : e 1 ∈ PhaseFact.one P := h ▸ Set.mem_univ (e 1)
    have h3 : e 1 * e 2 ∈ P.pole := h1 (e 2) (by rw [P.perp_singleton_one]; rfl)
    rw [he_add] at h3; have := he_inj 3 2 h3; omega
  · intro h
    have h0 : e 0 * e 0 ∈ P.pole := (PhaseFact.mem_zeroFact_iff.mp (h ▸ he0_one)) (e 0)
    rw [he_add] at h0; have := he_inj 0 2 h0; omega
  · exact fun h ↦ he0_nb (h ▸ Set.mem_univ (e 0))

/-- Non-vacuity witness: there exists a commutative Girard phase space `P` whose facts form a
nontrivial complete ortholattice (`CompleteLattice`, `BoundedInvolutionLattice`,
`ComplementedLattice`) and a nontrivial commutative `Quantale`. -/
theorem phaseFact_nontrivial_witness :
    ∃ (M : Type) (_ : CommMonoid M) (P : GirardPhaseSpace M),
      Nontrivial (PhaseFact P) ∧ Nonempty (BoundedInvolutionLattice (PhaseFact P)) ∧
      ComplementedLattice (PhaseFact P) ∧ Nonempty (Quantale (PhaseFact P)) :=
  let ⟨M, _, P, hortho, hnt, _⟩ := boolPhaseSpace_witness
  ⟨M, inferInstance, P, hnt, ⟨PhaseFact.instBoundedInvolutionLattice P⟩,
    phaseFactComplementedLattice P hortho, ⟨PhaseFact.toQuantale P⟩⟩

/-- Consistency witness for Classical $\mathrm{MELL}$: neither `⊢ ⊥`, nor `⊢`, nor `⊢ 0` is
provable in `SeqProves`. -/
theorem cmill_cutFree_consistency_witness (α : Type u) :
    ¬ SeqProves (α := α) {.bot} ∧ ¬ SeqProves (α := α) 0 ∧ ¬ SeqProves (α := α) {.zero} := by
  let P : GirardPhaseSpace PUnit.{u + 1} := ⟨∅⟩
  let E : PhaseExpSubmonoid P := PhaseExpSubmonoid.trivial P
  let v : α → PhaseFact P := fun _ ↦ PhaseFact.topFact P
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact PhaseFact.mem_bottom_iff.mp (by
      simpa [evalFormula, PhaseFact.one_le_iff_one_mem] using girardPhase_sound P E v h)
  · exact PhaseFact.mem_bottom_iff.mp (by
      simpa [PhaseFact.one_le_iff_one_mem] using girardPhase_sound P E v h)
  · exact (PhaseFact.mem_zeroFact_iff.mp (by
      simpa [evalFormula, PhaseFact.one_le_iff_one_mem] using girardPhase_sound P E v h)) PUnit.unit

end Logic.KleeneGirardHenkin

end
