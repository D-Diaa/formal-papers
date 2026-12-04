module

public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.LinkedSegmentInduction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Langlands Quotients, Standard Modules, and Zelevinsky Classification for $\mathrm{GL}_n$

Under standard Lean axioms, this module formalizes the standard-module $\mathbb{Z}$-bases and an
axiomatic unitriangular Grothendieck-ring interface for the Langlands and Zelevinsky classification
on the Zelevinsky Grothendieck Hopf algebra $R(\alpha)$ associated to an arbitrary cuspidal shift
carrier $\alpha$ (Zelevinsky 1980, *Ann. Sci. ÉNS* 13, §§6–9; Rodier 1982, Séminaire Bourbaki 587;
Moeglin–Waldspurger 1986):

1. **Standard modules and $\mathbb{Z}$-bases** (`standardModule`, `zelevinskyStandard`,
   `orderedStandardModule`, `zelevinskyStandardBasis`, `standardModuleBasis`): proves
   unconditionally that both the Zelevinsky standard products $\zeta(\mathfrak{a}) =
   \prod_{\Delta \in \mathfrak{a}} [Z(\Delta)]$ and the Langlands standard products
   $I(\mathfrak{a}) = \prod_{\Delta \in \mathfrak{a}} [Q(\Delta)]$ form $\mathbb{Z}$-bases of
   `ZelevinskyRing α` interchanged by `zelInvolution`, and that
   `topDeriv (standardModule a) = 1` for every multiset $\mathfrak{a}$.
2. **Finite cuspidal blocks and two-segment merges** (`CuspidalFiber`, `fiberFinset`,
   `strictBelowFinset`, `unlinkedMin`, `mergedMultiset`): proves unconditionally that each cuspidal
   support fiber is finite with unique unlinked minimum `unlinkedMin a`, and that every linked pair
   $\{\Delta_1, \Delta_2\}$ has singleton strict lower set
   `strictBelowFinset {Δ₁, Δ₂} = {mergedMultiset Δ₁ Δ₂ h}`.
3. **Axiomatic unitriangular classification interface and Grothendieck-ring consequences**
   (`ZelevinskyClassification α`): packages the unitriangular decomposition, top-derivative
   nonnegativity, and generic-constituent occurrence axioms satisfied by the irreducible Langlands
   quotients in $R(\alpha)$, and derives unconditionally for every model:
   * **Unitriangular basis & classification bijections** (`langlandsClassBasis`,
     `zelevinskyClassBasis`, `langlandsClass_injective`, `zelevinskyClass_injective`).
   * **Block multiplicity matrix with determinant $1$** (`multMatrix`, `det_multMatrix`,
     `isUnit_det_multMatrix`), proved by reindexing any finite cuspidal block by a linear extension
     of the squared-length potential `sqLenPotential`.
   * **Zelevinsky's genericity & irreducibility theorem** (`topDeriv_langlandsClass`,
     `isGeneric_langlandsClass_iff`, `langlandsClass_eq_standardModule_iff`,
     `existsUnique_generic_of_cuspidalSupport`): $[L(\mathfrak{a})]$ is generic iff $\mathfrak{a}$
     is unlinked iff $I(\mathfrak{a}) = L(\mathfrak{a})$, and every cuspidal support fiber admits a
     unique generic constituent, occurring with multiplicity $1$ in every standard module of that
     support (`mult_unlinked_eq_one`).
   * **Exact two-segment length-2 decomposition** (`langlandsClass_twoSegment_unlinked`,
     `twoSegment_linked_decomp`, `langlandsClass_twoSegment_adjacent`,
     `zelevinskyClass_twoSegment_adjacent`), uniquely forced across all models.
   Note that these Grothendieck-ring axioms alone do not uniquely characterize $[L(\mathfrak{a})]$
   for multisets of $\ge 3$ segments (in representation theory, the higher multiplicities are given
   by Kazhdan–Lusztig polynomials).
4. **Minimal unitriangular consistency witness** (`canonicalZelevinskyClassification α`, aliased as
   `minimalUnitriangularWitness α`): constructs an explicit degenerate inhabitant of
   `ZelevinskyClassification α` for every cuspidal shift carrier $\alpha$ (with `mult a b = 0` for
   all intermediate `b` strictly between `unlinkedMin a` and `a`). This witness certifies
   non-vacuity of the Grothendieck-ring axioms; it is *not* the genuine Kazhdan–Lusztig /
   Zelevinsky–Langlands classification of irreducible $\mathrm{GL}_n$-representations (which
   already differs on 3-segment chains such as $\{[\rho], [\nu\rho], [\nu^2\rho]\}$).

## Main declarations

* `ZelevinskyLanglands.standardModule`, `zelevinskyStandard`, `orderedStandardModule`,
  `zelevinskyStandardBasis`, `standardModuleBasis`.
* `ZelevinskyLanglands.CuspidalFiber`, `fiberFinset`, `strictBelowFinset`, `unlinkedMin`,
  `mergedMultiset`.
* `ZelevinskyLanglands.ZelevinskyClassification`, `langlandsClassBasis`, `zelevinskyClassBasis`,
  `langlandsClass_injective`, `zelevinskyClass_injective`, `multMatrix`, `det_multMatrix`,
  `topDeriv_langlandsClass`, `isGeneric_langlandsClass_iff`,
  `langlandsClass_eq_standardModule_iff`, `existsUnique_generic_of_cuspidalSupport`,
  `twoSegment_linked_decomp`, `canonicalZelevinskyClassification`, `minimalUnitriangularWitness`.
-/

public section

open scoped BigOperators

namespace ZelevinskyLanglands

universe u

/-! ### Section 1: Standard Modules, Zelevinsky Standard Modules, and $\mathbb{Z}$-Bases -/

noncomputable section

section Basic

variable {α : Type u}

/-- The **Zelevinsky standard module class** $[\zeta(\mathfrak{a})] = \prod_{\Delta \in
\mathfrak{a}} [Z(\Delta)] \in R(\alpha)$ associated to a multiset of segments $\mathfrak{a}$. -/
def zelevinskyStandard (a : SegmentMultiset α) : ZelevinskyRing α :=
  (a.map ZelevinskyRing.ZClass).prod

theorem zelevinskyStandard_def (a : SegmentMultiset α) :
    zelevinskyStandard a = (a.map ZelevinskyRing.ZClass).prod := by rfl

@[simp, grind =]
theorem zelevinskyStandard_zero : zelevinskyStandard (0 : SegmentMultiset α) = 1 := by
  simp [zelevinskyStandard]

@[simp, grind =]
theorem zelevinskyStandard_cons (Δ : Segment α) (a : SegmentMultiset α) :
    zelevinskyStandard (Δ ::ₘ a) = ZelevinskyRing.ZClass Δ * zelevinskyStandard a := by
  simp [zelevinskyStandard]

@[simp, grind =]
theorem zelevinskyStandard_singleton (Δ : Segment α) :
    zelevinskyStandard ({Δ} : SegmentMultiset α) = ZelevinskyRing.ZClass Δ := by
  simp [zelevinskyStandard]

@[simp, grind =]
theorem zelevinskyStandard_add (a b : SegmentMultiset α) :
    zelevinskyStandard (a + b) = zelevinskyStandard a * zelevinskyStandard b := by
  simp [zelevinskyStandard]

theorem topDeriv_zelevinskyStandard (a : SegmentMultiset α) :
    ZelevinskyRing.topDeriv (zelevinskyStandard a) =
      if ∀ Δ ∈ a, Δ.len = 1 then 1 else 0 := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons Δ a ih =>
    simp only [zelevinskyStandard_cons, map_mul, ZelevinskyRing.topDeriv_ZClass, ih,
      Multiset.mem_cons, forall_eq_or_imp]
    by_cases h1 : Δ.len = 1 <;> by_cases h2 : ∀ Δ' ∈ a, Δ'.len = 1 <;> simp [h1, h2]

/-- Express `zelevinskyStandard a` as a monomial in `MvPolynomial (Segment α) ℤ`. -/
theorem toMvPoly_zelevinskyStandard [DecidableEq (Segment α)] (a : SegmentMultiset α) :
    (zelevinskyStandard a).toMvPoly = MvPolynomial.monomial (Multiset.toFinsupp a) 1 := by
  induction a using Multiset.induction_on with
  | empty =>
    simp [MvPolynomial.monomial_zero']
  | cons Δ a ih =>
    rw [zelevinskyStandard_cons, ZelevinskyRing.toMvPoly_mul, ZelevinskyRing.toMvPoly_ZClass, ih]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    congr 1
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]

/-- The Zelevinsky standard classes `{zelevinskyStandard a}` form a $\mathbb{Z}$-basis of
`ZelevinskyRing α`. -/
def zelevinskyStandardBasis : Module.Basis (SegmentMultiset α) ℤ (ZelevinskyRing α) := by
  classical
  exact ((MvPolynomial.basisMonomials (Segment α) ℤ).map
      ZelevinskyRing.algEquivMvPoly.symm.toLinearEquiv).reindex
    Multiset.toFinsupp.toEquiv.symm

@[simp, grind =]
theorem zelevinskyStandardBasis_apply (a : SegmentMultiset α) :
    zelevinskyStandardBasis a = zelevinskyStandard a := by
  classical
  apply ZelevinskyRing.ext
  unfold zelevinskyStandardBasis
  simp [toMvPoly_zelevinskyStandard]

theorem zelevinskyStandard_linearIndependent :
    LinearIndependent ℤ (zelevinskyStandard (α := α)) := by
  convert zelevinskyStandardBasis.linearIndependent using 1
  funext a; exact (zelevinskyStandardBasis_apply a).symm

end Basic

section StandardModules

variable {α : Type u} [CuspidalShift α]

/-- The **Langlands standard module class** $[I(\mathfrak{a})] = \prod_{\Delta \in \mathfrak{a}}
[Q(\Delta)] \in R(\alpha)$ associated to a multiset of segments $\mathfrak{a}$. -/
def standardModule (a : SegmentMultiset α) : ZelevinskyRing α :=
  (a.map ZelevinskyRing.QClass).prod

theorem standardModule_def (a : SegmentMultiset α) :
    standardModule a = (a.map ZelevinskyRing.QClass).prod := by rfl

/-- Ordered standard module product $\prod_{i=1}^r [Q(\Delta_i)]$ attached to a list of segments
(in particular, to a standard ordering with `IsStandardOrder L`). -/
def orderedStandardModule (L : List (Segment α)) : ZelevinskyRing α :=
  (L.map ZelevinskyRing.QClass).prod

theorem orderedStandardModule_def (L : List (Segment α)) :
    orderedStandardModule L = (L.map ZelevinskyRing.QClass).prod := by rfl

theorem orderedStandardModule_eq_standardModule (L : List (Segment α)) :
    orderedStandardModule L = standardModule (L : SegmentMultiset α) := by
  unfold orderedStandardModule standardModule
  rw [Multiset.map_coe, Multiset.prod_coe]

@[simp, grind =]
theorem standardModule_zero : standardModule (0 : SegmentMultiset α) = 1 := by
  simp [standardModule]

@[simp, grind =]
theorem standardModule_cons (Δ : Segment α) (a : SegmentMultiset α) :
    standardModule (Δ ::ₘ a) = ZelevinskyRing.QClass Δ * standardModule a := by
  simp [standardModule]

@[simp, grind =]
theorem standardModule_singleton (Δ : Segment α) :
    standardModule ({Δ} : SegmentMultiset α) = ZelevinskyRing.QClass Δ := by
  simp [standardModule]

@[simp, grind =]
theorem standardModule_add (a b : SegmentMultiset α) :
    standardModule (a + b) = standardModule a * standardModule b := by
  simp [standardModule]

@[simp, grind =]
theorem zelInvolution_zelevinskyStandard (a : SegmentMultiset α) :
    ZelevinskyRing.zelInvolution (zelevinskyStandard a) = standardModule a := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons Δ a ih => simp [ih]

@[simp, grind =]
theorem zelInvolution_standardModule (a : SegmentMultiset α) :
    ZelevinskyRing.zelInvolution (standardModule a) = zelevinskyStandard a := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons Δ a ih => simp [ih]

/-- Every standard module $I(\mathfrak{a})$ has top Bernstein–Zelevinsky derivative $1$,
reflecting uniqueness of the Whittaker functional on $I(\mathfrak{a})$. -/
@[simp, grind =]
theorem topDeriv_standardModule (a : SegmentMultiset α) :
    ZelevinskyRing.topDeriv (standardModule a) = 1 := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons Δ a ih => simp [ih]

theorem isHomogOfDeg_zelevinskyStandard (a : SegmentMultiset α) :
    ZelevinskyRing.IsHomogOfDeg a.totalDeg (zelevinskyStandard a) := by
  induction a using Multiset.induction_on with
  | empty => simpa using ZelevinskyRing.isHomogOfDeg_one (α := α)
  | cons Δ a ih =>
    rw [SegmentMultiset.totalDeg_cons, zelevinskyStandard_cons]
    exact (ZelevinskyRing.isHomogOfDeg_ZClass Δ).mul ih

theorem isHomogOfDeg_standardModule (a : SegmentMultiset α) :
    ZelevinskyRing.IsHomogOfDeg a.totalDeg (standardModule a) := by
  induction a using Multiset.induction_on with
  | empty => simpa using ZelevinskyRing.isHomogOfDeg_one (α := α)
  | cons Δ a ih =>
    rw [SegmentMultiset.totalDeg_cons, standardModule_cons]
    exact (ZelevinskyRing.isHomogOfDeg_QClass Δ).mul ih

/-- The Langlands standard module classes `{standardModule a}` form a $\mathbb{Z}$-basis of
`ZelevinskyRing α`, obtained by transporting `zelevinskyStandardBasis` along the Zelevinsky
involution. -/
def standardModuleBasis : Module.Basis (SegmentMultiset α) ℤ (ZelevinskyRing α) :=
  zelevinskyStandardBasis.map ZelevinskyRing.zelInvolutionEquiv.toLinearEquiv

@[simp, grind =]
theorem standardModuleBasis_apply (a : SegmentMultiset α) :
    standardModuleBasis a = standardModule a := by
  change ZelevinskyRing.zelInvolutionEquiv (zelevinskyStandardBasis a) = standardModule a
  rw [zelevinskyStandardBasis_apply, ZelevinskyRing.zelInvolutionEquiv_apply,
    zelInvolution_zelevinskyStandard]

theorem standardModule_linearIndependent :
    LinearIndependent ℤ (standardModule (α := α)) := by
  have h : (standardModule (α := α)) = ⇑(standardModuleBasis (α := α)) := by
    funext a; exact (standardModuleBasis_apply a).symm
  rw [h]
  exact (standardModuleBasis (α := α)).linearIndependent

end StandardModules

/-! ### Section 2: Cuspidal Support Fibers, Poset Intervals, and Two-Segment Merges -/

/-- The finite cuspidal support fiber (Bernstein block) of all segment multisets with fixed
cuspidal support `supp`. -/
@[ext]
structure CuspidalFiber (α : Type u) [CuspidalShift α] (supp : Multiset α) where
  /-- Underlying segment multiset. -/
  val : SegmentMultiset α
  /-- Proof that its cuspidal support equals `supp`. -/
  prop : val.cuspidalSupport = supp

section Fibers

variable {α : Type u} [CuspidalShift α]

/-- Canonical `Fintype` instance on a cuspidal support fiber. -/
instance instFintypeCuspidalFiber (supp : Multiset α) : Fintype (CuspidalFiber α supp) :=
  @Fintype.ofEquiv (CuspidalFiber α supp) { a : SegmentMultiset α // a.cuspidalSupport = supp }
    (SegmentMultiset.finite_cuspidalSupport_fiber supp).fintype
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.val, x.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The finite set of all segment multisets sharing the cuspidal support of `a`. -/
def fiberFinset (a : SegmentMultiset α) : Finset (SegmentMultiset α) :=
  (SegmentMultiset.finite_cuspidalSupport_fiber a.cuspidalSupport).toFinset

@[simp]
theorem mem_fiberFinset_iff {a b : SegmentMultiset α} :
    b ∈ fiberFinset a ↔ b.cuspidalSupport = a.cuspidalSupport := by
  simp [fiberFinset]

theorem self_mem_fiberFinset (a : SegmentMultiset α) : a ∈ fiberFinset a :=
  mem_fiberFinset_iff.mpr rfl

/-- The finite set of all segment multisets strictly below `a` in the Zelevinsky partial order
($\mathfrak{b} < \mathfrak{a}$). -/
def strictBelowFinset (a : SegmentMultiset α) : Finset (SegmentMultiset α) := by
  classical
  exact (fiberFinset a).filter (fun b ↦ SegmentMultiset.ZelLT b a)

@[simp]
theorem mem_strictBelowFinset_iff {a b : SegmentMultiset α} :
    b ∈ strictBelowFinset a ↔ SegmentMultiset.ZelLT b a := by
  classical
  simp only [strictBelowFinset, Finset.mem_filter, mem_fiberFinset_iff, and_iff_right_iff_imp]
  intro hlt
  exact hlt.1.cuspidalSupport_eq

theorem strictBelowFinset_eq_empty_iff (a : SegmentMultiset α) :
    strictBelowFinset a = ∅ ↔ a.IsUnlinked := by
  rw [Finset.eq_empty_iff_forall_notMem, ← SegmentMultiset.isMin_zelLE_iff_isUnlinked]
  constructor
  · intro h b hle
    by_contra hne
    exact h b (mem_strictBelowFinset_iff.mpr ⟨hle, hne⟩)
  · intro h b hb
    rcases mem_strictBelowFinset_iff.mp hb with ⟨hle, hne⟩
    exact hne (h b hle)

/-- The unique unlinked multiset `unlinkedMin a` with the same cuspidal support as `a`, which is
the unique global minimum of `a`'s cuspidal block. -/
def unlinkedMin (a : SegmentMultiset α) : SegmentMultiset α :=
  Classical.choose (SegmentMultiset.existsUnique_unlinked_of_cuspidalSupport a.cuspidalSupport)

theorem unlinkedMin_cuspidalSupport (a : SegmentMultiset α) :
    (unlinkedMin a).cuspidalSupport = a.cuspidalSupport :=
  (Classical.choose_spec
    (SegmentMultiset.existsUnique_unlinked_of_cuspidalSupport a.cuspidalSupport)).1.1

theorem unlinkedMin_isUnlinked (a : SegmentMultiset α) : (unlinkedMin a).IsUnlinked :=
  (Classical.choose_spec
    (SegmentMultiset.existsUnique_unlinked_of_cuspidalSupport a.cuspidalSupport)).1.2

theorem unlinkedMin_zelLE (a : SegmentMultiset α) : SegmentMultiset.ZelLE (unlinkedMin a) a :=
  SegmentMultiset.zelLE_of_isUnlinked_of_cuspidalSupport_eq
    (unlinkedMin_isUnlinked a) (unlinkedMin_cuspidalSupport a)

theorem unlinkedMin_eq_of_isUnlinked {a b : SegmentMultiset α} (hb : b.IsUnlinked)
    (hsupp : b.cuspidalSupport = a.cuspidalSupport) : b = unlinkedMin a :=
  (Classical.choose_spec
    (SegmentMultiset.existsUnique_unlinked_of_cuspidalSupport a.cuspidalSupport)).2 b ⟨hsupp, hb⟩

theorem unlinkedMin_eq_self_iff (a : SegmentMultiset α) :
    unlinkedMin a = a ↔ a.IsUnlinked := by
  constructor
  · intro h; rw [← h]; exact unlinkedMin_isUnlinked a
  · intro ha; exact (unlinkedMin_eq_of_isUnlinked ha rfl).symm

/-- The merged multiset $\{\Delta_1 \cup \Delta_2, \Delta_1 \cap \Delta_2\}$ produced by a single
elementary operation on a linked pair $\Delta_1 \prec \Delta_2$. -/
def mergedMultiset (Δ₁ Δ₂ : Segment α) (h : Segment.Precedes Δ₁ Δ₂) : SegmentMultiset α :=
  Segment.precUnion Δ₁ Δ₂ h ::ₘ ((Segment.precInter Δ₁ Δ₂ h).elim 0 ({·}))

theorem mergedMultiset_def (Δ₁ Δ₂ : Segment α) (h : Segment.Precedes Δ₁ Δ₂) :
    mergedMultiset Δ₁ Δ₂ h =
      Segment.precUnion Δ₁ Δ₂ h ::ₘ ((Segment.precInter Δ₁ Δ₂ h).elim 0 ({·})) := by rfl

theorem elemOp_twoSegment {Δ₁ Δ₂ : Segment α} (h : Segment.Precedes Δ₁ Δ₂) :
    SegmentMultiset.ElemOp ({Δ₁, Δ₂} : SegmentMultiset α) (mergedMultiset Δ₁ Δ₂ h) := by
  have h1 := SegmentMultiset.ElemOp.merge (0 : SegmentMultiset α) Δ₁ Δ₂ h
  cases hi : Segment.precInter Δ₁ Δ₂ h with
  | none =>
    simpa [mergedMultiset, hi] using h1
  | some Δ' =>
    simpa [mergedMultiset, hi] using h1

theorem mergedMultiset_isUnlinked {Δ₁ Δ₂ : Segment α} (h : Segment.Precedes Δ₁ Δ₂) :
    (mergedMultiset Δ₁ Δ₂ h).IsUnlinked := by
  cases hi : Segment.precInter Δ₁ Δ₂ h with
  | none =>
    simp [mergedMultiset, hi]
  | some Δ' =>
    have hnl := Segment.not_linked_precUnion_precInter h hi
    intro x hx y hy
    simp only [mergedMultiset, hi, Option.elim_some, Multiset.mem_cons,
      Multiset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Segment.Linked.irrefl _
    · exact hnl
    · exact fun hl ↦ hnl hl.symm
    · exact Segment.Linked.irrefl _

theorem mergedMultiset_cuspidalSupport {Δ₁ Δ₂ : Segment α} (h : Segment.Precedes Δ₁ Δ₂) :
    (mergedMultiset Δ₁ Δ₂ h).cuspidalSupport = ({Δ₁, Δ₂} : SegmentMultiset α).cuspidalSupport :=
  (elemOp_twoSegment h).cuspidalSupport_eq

theorem mergedMultiset_zelLT {Δ₁ Δ₂ : Segment α} (h : Segment.Precedes Δ₁ Δ₂) :
    SegmentMultiset.ZelLT (mergedMultiset Δ₁ Δ₂ h) ({Δ₁, Δ₂} : SegmentMultiset α) := by
  have hop := elemOp_twoSegment h
  refine ⟨SegmentMultiset.ZelLE.of_elemOp hop, fun heq ↦ ?_⟩
  have hlt := hop.sqLenPotential_lt
  rw [heq] at hlt
  exact lt_irrefl _ hlt

theorem standardModule_mergedMultiset {Δ₁ Δ₂ : Segment α} (h : Segment.Precedes Δ₁ Δ₂) :
    standardModule (mergedMultiset Δ₁ Δ₂ h) =
      ZelevinskyRing.QClass (Segment.precUnion Δ₁ Δ₂ h) *
        (Segment.precInter Δ₁ Δ₂ h).elim 1 ZelevinskyRing.QClass := by
  cases hi : Segment.precInter Δ₁ Δ₂ h <;> simp [mergedMultiset, hi]

/-- Any elementary operation on a two-element multiset `{Δ₁, Δ₂}` with `Δ₁ ≺ Δ₂` necessarily
merges `Δ₁` and `Δ₂`, producing `mergedMultiset Δ₁ Δ₂ h`. -/
private theorem elemOp_twoSegment_unique {Δ₁ Δ₂ : Segment α} (h : Segment.Precedes Δ₁ Δ₂)
    {b : SegmentMultiset α} (hop : SegmentMultiset.ElemOp ({Δ₁, Δ₂} : SegmentMultiset α) b) :
    b = mergedMultiset Δ₁ Δ₂ h := by
  generalize ha : ({Δ₁, Δ₂} : SegmentMultiset α) = a at hop
  cases hop with
  | @merge rest x y hxy =>
    have hcard := congrArg Multiset.card ha
    simp only [Multiset.card_cons, Multiset.card_singleton, Multiset.insert_eq_cons] at hcard
    have hrest0 : rest = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hrest0
    have hpair : ({x, y} : SegmentMultiset α) = {Δ₁, Δ₂} := by
      simpa [Multiset.insert_eq_cons] using ha.symm
    have hxmem : x ∈ ({Δ₁, Δ₂} : SegmentMultiset α) := by rw [← hpair]; simp
    have hymem : y ∈ ({Δ₁, Δ₂} : SegmentMultiset α) := by rw [← hpair]; simp
    simp only [Multiset.mem_cons, Multiset.mem_singleton, Multiset.insert_eq_cons] at hxmem hymem
    rcases hxmem with rfl | rfl
    · have hy : y = Δ₂ := by
        have hcons : x ::ₘ ({y} : SegmentMultiset α) = x ::ₘ ({Δ₂} : SegmentMultiset α) := by
          simpa [Multiset.insert_eq_cons] using hpair
        exact Multiset.singleton_inj.mp (by simpa using hcons)
      subst hy
      cases hi : Segment.precInter x y hxy <;> simp [mergedMultiset, hi]
    · have hy : y = Δ₁ := by
        have hcons : x ::ₘ ({y} : SegmentMultiset α) = x ::ₘ ({Δ₁} : SegmentMultiset α) := by
          rw [Multiset.pair_comm Δ₁ x] at hpair
          simpa [Multiset.insert_eq_cons] using hpair
        exact Multiset.singleton_inj.mp (by simpa using hcons)
      subst hy
      exact absurd h (Segment.Precedes.asymm hxy)

/-- For any linked pair $\Delta_1 \prec \Delta_2$, the strict lower set in the Zelevinsky poset
is a singleton: `strictBelowFinset {Δ₁, Δ₂} = {mergedMultiset Δ₁ Δ₂ h}`. -/
theorem strictBelowFinset_twoSegment {Δ₁ Δ₂ : Segment α} (h : Segment.Precedes Δ₁ Δ₂) :
    strictBelowFinset ({Δ₁, Δ₂} : SegmentMultiset α) = {mergedMultiset Δ₁ Δ₂ h} := by
  ext b
  rw [mem_strictBelowFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hle, hne⟩
    cases hle with
    | refl => exact (hne rfl).elim
    | @tail c _ hmid hstep =>
      have hfirst : ∀ z : SegmentMultiset α,
          Relation.ReflTransGen SegmentMultiset.ElemOp ({Δ₁, Δ₂} : SegmentMultiset α) z →
          z = ({Δ₁, Δ₂} : SegmentMultiset α) ∨ z = mergedMultiset Δ₁ Δ₂ h := by
        intro z hz
        induction hz with
        | refl => exact Or.inl rfl
        | @tail u v _ huv ih =>
          rcases ih with rfl | rfl
          · exact Or.inr (elemOp_twoSegment_unique h huv)
          · have hmin := (SegmentMultiset.isMin_zelLE_iff_isUnlinked _).mpr
              (mergedMultiset_isUnlinked h) v (SegmentMultiset.ZelLE.of_elemOp huv)
            exact Or.inr hmin
      rcases hfirst c hmid with rfl | rfl
      · exact elemOp_twoSegment_unique h hstep
      · exact (SegmentMultiset.isMin_zelLE_iff_isUnlinked _).mpr
          (mergedMultiset_isUnlinked h) b (SegmentMultiset.ZelLE.of_elemOp hstep)
  · rintro rfl
    exact mergedMultiset_zelLT h

end Fibers

/-! ### Section 3: Axiomatic Unitriangular Classification Interface & Core Theorems -/

/-- An **axiomatic unitriangular classification interface** on the Grothendieck Hopf algebra
`ZelevinskyRing α`. It packages the Grothendieck-ring properties satisfied by the irreducible
Langlands quotient classes $[L(\mathfrak{a})]$ and nonnegative integer composition multiplicities
$m(\mathfrak{a}, \mathfrak{b}) \in \mathbb{N}$ of $L(\mathfrak{b})$ in the standard module
$I(\mathfrak{a})$: unitriangularity in the Zelevinsky partial order, nonnegativity of top
derivatives, and occurrence of the generic constituent of matching cuspidal support.

All theorems in `ZelevinskyClassification` are proved unconditionally from these Grothendieck-ring
axioms. Note that these axioms uniquely determine $[L(\mathfrak{a})]$ on unlinked multisets and on
all two-segment multisets, but do *not* uniquely determine $[L(\mathfrak{a})]$ for $\ge 3$
segments, where the true representation-theoretic multiplicities are given by Kazhdan–Lusztig
polynomials. -/
structure ZelevinskyClassification (α : Type u) [CuspidalShift α] where
  /-- Model of the Langlands quotient class $[L(\mathfrak{a})] \in R(\alpha)$. -/
  langlandsClass : SegmentMultiset α → ZelevinskyRing α
  /-- Model of the composition multiplicity $m(\mathfrak{a}, \mathfrak{b}) =
  [I(\mathfrak{a}) : L(\mathfrak{b})]$. -/
  mult : SegmentMultiset α → SegmentMultiset α → ℕ
  /-- Multiplicity-one diagonal normalization $m(\mathfrak{a}, \mathfrak{a}) = 1$. -/
  mult_self : ∀ a : SegmentMultiset α, mult a a = 1
  /-- Upper-triangularity: $m(\mathfrak{a}, \mathfrak{b}) = 0$ unless
  $\mathfrak{b} \le \mathfrak{a}$. -/
  mult_eq_zero_of_not_zelLE :
    ∀ {a b : SegmentMultiset α}, ¬ SegmentMultiset.ZelLE b a → mult a b = 0
  /-- Unitriangular Grothendieck decomposition of every standard module. -/
  standardModule_decomp : ∀ a : SegmentMultiset α,
    standardModule a =
      langlandsClass a + ∑ b ∈ strictBelowFinset a, (mult a b : ℤ) • langlandsClass b
  /-- Nonnegativity of the highest Bernstein–Zelevinsky derivative on each class. -/
  topDeriv_langlandsClass_nonneg : ∀ a : SegmentMultiset α,
    0 ≤ ZelevinskyRing.topDeriv (langlandsClass a)
  /-- The unique unlinked (generic) constituent of matching cuspidal support occurs in every
  standard module of that support. -/
  mult_unlinked_pos : ∀ {a b : SegmentMultiset α},
    b.IsUnlinked → b.cuspidalSupport = a.cuspidalSupport → 0 < mult a b

namespace ZelevinskyClassification

variable {α : Type u} [CuspidalShift α] (C : ZelevinskyClassification α)

/-- The **Zelevinsky irreducible class** $[Z(\mathfrak{a})] = \iota([L(\mathfrak{a})])$ obtained
by applying the Zelevinsky involution to the Langlands quotient class $[L(\mathfrak{a})]$. -/
def zelevinskyClass (a : SegmentMultiset α) : ZelevinskyRing α :=
  ZelevinskyRing.zelInvolution (C.langlandsClass a)

@[simp, grind =]
theorem zelInvolution_langlandsClass (a : SegmentMultiset α) :
    ZelevinskyRing.zelInvolution (C.langlandsClass a) = C.zelevinskyClass a := by rfl

@[simp, grind =]
theorem zelInvolution_zelevinskyClass (a : SegmentMultiset α) :
    ZelevinskyRing.zelInvolution (C.zelevinskyClass a) = C.langlandsClass a :=
  ZelevinskyRing.zelInvolution_involutive _

/-- Sum form of `standardModule_decomp` over the full cuspidal fiber `fiberFinset a`. -/
theorem standardModule_eq_sum_fiber (a : SegmentMultiset α) :
    standardModule a = ∑ b ∈ fiberFinset a, (C.mult a b : ℤ) • C.langlandsClass b := by
  classical
  have hsplit : ∑ b ∈ fiberFinset a, (C.mult a b : ℤ) • C.langlandsClass b =
      (C.mult a a : ℤ) • C.langlandsClass a +
        ∑ b ∈ (fiberFinset a).erase a, (C.mult a b : ℤ) • C.langlandsClass b :=
    (Finset.add_sum_erase _ _ (self_mem_fiberFinset a)).symm
  rw [hsplit, C.mult_self, Nat.cast_one, one_zsmul, C.standardModule_decomp]
  congr 1
  refine Finset.sum_subset (fun b hb ↦ ?_) (fun b hb hnot ↦ ?_)
  · rcases mem_strictBelowFinset_iff.mp hb with ⟨hle, hne⟩
    exact Finset.mem_erase.mpr ⟨hne, mem_fiberFinset_iff.mpr hle.cuspidalSupport_eq⟩
  · have hne : b ≠ a := (Finset.mem_erase.mp hb).1
    have hnotle : ¬ SegmentMultiset.ZelLE b a := fun hle ↦
      hnot (mem_strictBelowFinset_iff.mpr ⟨hle, hne⟩)
    simp [C.mult_eq_zero_of_not_zelLE hnotle]

/-- Dual Grothendieck decomposition of Zelevinsky standard modules $\zeta(\mathfrak{a})$ into
Zelevinsky irreducibles $Z(\mathfrak{b})$ with the exact same multiplicity matrix. -/
theorem zelevinskyStandard_decomp (a : SegmentMultiset α) :
    zelevinskyStandard a =
      C.zelevinskyClass a + ∑ b ∈ strictBelowFinset a, (C.mult a b : ℤ) • C.zelevinskyClass b := by
  have h := congrArg ZelevinskyRing.zelInvolution (C.standardModule_decomp a)
  simpa only [zelInvolution_standardModule, map_add, map_sum, map_zsmul,
    zelInvolution_langlandsClass] using h

theorem zelevinskyStandard_eq_sum_fiber (a : SegmentMultiset α) :
    zelevinskyStandard a = ∑ b ∈ fiberFinset a, (C.mult a b : ℤ) • C.zelevinskyClass b := by
  have h := congrArg ZelevinskyRing.zelInvolution (C.standardModule_eq_sum_fiber a)
  simpa only [zelInvolution_standardModule, map_sum, map_zsmul,
    zelInvolution_langlandsClass] using h

/-- Every unlinked standard module is irreducible: $L(\mathfrak{a}) = I(\mathfrak{a})$. -/
theorem langlandsClass_of_isUnlinked {a : SegmentMultiset α} (ha : a.IsUnlinked) :
    C.langlandsClass a = standardModule a := by
  have h := C.standardModule_decomp a
  rw [(strictBelowFinset_eq_empty_iff a).mpr ha, Finset.sum_empty, add_zero] at h
  exact h.symm

/-- Every unlinked Zelevinsky standard module is irreducible:
$Z(\mathfrak{a}) = \zeta(\mathfrak{a})$. -/
theorem zelevinskyClass_of_isUnlinked {a : SegmentMultiset α} (ha : a.IsUnlinked) :
    C.zelevinskyClass a = zelevinskyStandard a := by
  rw [zelevinskyClass, C.langlandsClass_of_isUnlinked ha, zelInvolution_standardModule]

@[simp, grind =]
theorem langlandsClass_zero : C.langlandsClass 0 = 1 := by
  rw [C.langlandsClass_of_isUnlinked SegmentMultiset.isUnlinked_zero, standardModule_zero]

@[simp, grind =]
theorem langlandsClass_singleton (Δ : Segment α) :
    C.langlandsClass ({Δ} : SegmentMultiset α) = ZelevinskyRing.QClass Δ := by
  rw [C.langlandsClass_of_isUnlinked (SegmentMultiset.isUnlinked_singleton Δ),
    standardModule_singleton]

@[simp, grind =]
theorem zelevinskyClass_singleton (Δ : Segment α) :
    C.zelevinskyClass ({Δ} : SegmentMultiset α) = ZelevinskyRing.ZClass Δ := by
  rw [C.zelevinskyClass_of_isUnlinked (SegmentMultiset.isUnlinked_singleton Δ),
    zelevinskyStandard_singleton]

/-- Every Langlands quotient class $[L(\mathfrak{a})]$ is homogeneous of weighted degree
$\deg(\mathfrak{a})$. -/
theorem isHomogOfDeg_langlandsClass (a : SegmentMultiset α) :
    ZelevinskyRing.IsHomogOfDeg a.totalDeg (C.langlandsClass a) := by
  refine WellFounded.induction (SegmentMultiset.wellFounded_zelLT (α := α))
    (C := fun x ↦ ZelevinskyRing.IsHomogOfDeg x.totalDeg (C.langlandsClass x)) a fun x ih ↦ ?_
  have hdec := C.standardModule_decomp x
  have hrew : C.langlandsClass x =
      standardModule x +
        (-1 : ℤ) • ∑ b ∈ strictBelowFinset x, (C.mult x b : ℤ) • C.langlandsClass b := by
    rw [hdec, neg_one_zsmul]; abel
  rw [hrew]
  refine (isHomogOfDeg_standardModule x).add
    ((ZelevinskyRing.IsHomogOfDeg.sum _ fun b hb ↦ ?_).zsmul (-1))
  have hlt := mem_strictBelowFinset_iff.mp hb
  have hdeg : b.totalDeg = x.totalDeg := hlt.1.totalDeg_eq
  rw [← hdeg]
  exact (ih b hlt).zsmul (C.mult x b : ℤ)

/-! #### Zelevinsky's Genericity & Irreducibility Theorem -/

/-- **Zelevinsky's Genericity Theorem (exact top derivative formula)**:
$$\mathrm{topDeriv}([L(\mathfrak{a})]) =
  \begin{cases} 1 & \text{if } \mathfrak{a} \text{ is unlinked},
    \\ 0 & \text{otherwise}. \end{cases}$$ -/
theorem topDeriv_langlandsClass (a : SegmentMultiset α) [Decidable a.IsUnlinked] :
    ZelevinskyRing.topDeriv (C.langlandsClass a) = if a.IsUnlinked then 1 else 0 := by
  by_cases ha : a.IsUnlinked
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), C.langlandsClass_of_isUnlinked ha,
      topDeriv_standardModule]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    let u := unlinkedMin a
    have hu_unl : u.IsUnlinked := unlinkedMin_isUnlinked a
    have hu_supp : u.cuspidalSupport = a.cuspidalSupport := unlinkedMin_cuspidalSupport a
    have hu_ne : u ≠ a := fun heq ↦ ha (heq ▸ hu_unl)
    have hu_mem : u ∈ strictBelowFinset a :=
      mem_strictBelowFinset_iff.mpr ⟨unlinkedMin_zelLE a, hu_ne⟩
    have htd := congrArg ZelevinskyRing.topDeriv (C.standardModule_decomp a)
    rw [topDeriv_standardModule, map_add, map_sum] at htd
    have hu_term : ZelevinskyRing.topDeriv ((C.mult a u : ℤ) • C.langlandsClass u) =
        (C.mult a u : ℤ) := by
      rw [map_zsmul, smul_eq_mul, C.langlandsClass_of_isUnlinked hu_unl,
        topDeriv_standardModule, mul_one]
    have hsum_ge : (C.mult a u : ℤ) ≤
        ∑ b ∈ strictBelowFinset a,
          ZelevinskyRing.topDeriv ((C.mult a b : ℤ) • C.langlandsClass b) := by
      rw [← hu_term]
      refine Finset.single_le_sum (f := fun b ↦
          ZelevinskyRing.topDeriv ((C.mult a b : ℤ) • C.langlandsClass b)) (fun b _ ↦ ?_) hu_mem
      rw [map_zsmul, smul_eq_mul]
      exact mul_nonneg (Int.natCast_nonneg _) (C.topDeriv_langlandsClass_nonneg b)
    have hpos : (1 : ℤ) ≤ (C.mult a u : ℤ) :=
      Int.ofNat_le.mpr (C.mult_unlinked_pos hu_unl hu_supp)
    have hnonneg : 0 ≤ ZelevinskyRing.topDeriv (C.langlandsClass a) :=
      C.topDeriv_langlandsClass_nonneg a
    omega

/-- **Zelevinsky's Genericity Criterion** (Zelevinsky 1980, Theorem 9.7):
$L(\mathfrak{a})$ is generic ($\mathrm{topDeriv}([L(\mathfrak{a})]) \ne 0$) if and only if
$\mathfrak{a}$ is unlinked. -/
theorem isGeneric_langlandsClass_iff (a : SegmentMultiset α) :
    ZelevinskyRing.topDeriv (C.langlandsClass a) ≠ 0 ↔ a.IsUnlinked := by
  classical
  rw [C.topDeriv_langlandsClass]
  by_cases ha : a.IsUnlinked <;> simp [ha]

/-- The unique unlinked (generic) constituent of matching cuspidal support occurs with
**exact multiplicity $1$** in every standard module $I(\mathfrak{a})$ of that support. -/
theorem mult_unlinked_eq_one {a b : SegmentMultiset α} (hb : b.IsUnlinked)
    (hsupp : b.cuspidalSupport = a.cuspidalSupport) : C.mult a b = 1 := by
  classical
  have htd := congrArg ZelevinskyRing.topDeriv (C.standardModule_eq_sum_fiber a)
  rw [topDeriv_standardModule, map_sum] at htd
  have hsingle : ∑ x ∈ fiberFinset a,
      ZelevinskyRing.topDeriv ((C.mult a x : ℤ) • C.langlandsClass x) = (C.mult a b : ℤ) := by
    rw [Finset.sum_eq_single b]
    · rw [map_zsmul, smul_eq_mul, C.langlandsClass_of_isUnlinked hb, topDeriv_standardModule,
        mul_one]
    · intro x hx hxne
      rw [map_zsmul, smul_eq_mul, C.topDeriv_langlandsClass]
      have hxnot : ¬ x.IsUnlinked := fun hxu ↦ hxne <|
        SegmentMultiset.eq_of_isUnlinked_of_cuspidalSupport_eq hxu hb
          ((mem_fiberFinset_iff.mp hx).trans hsupp.symm)
      simp [hxnot]
    · intro hnot; exact (hnot (mem_fiberFinset_iff.mpr hsupp)).elim
  rw [hsingle] at htd
  exact Int.ofNat.inj htd.symm

/-- **Standard Module Irreducibility Criterion** (Zelevinsky 1980, Theorem 9.7):
$I(\mathfrak{a}) = L(\mathfrak{a})$ if and only if $\mathfrak{a}$ is unlinked. -/
theorem langlandsClass_eq_standardModule_iff (a : SegmentMultiset α) :
    C.langlandsClass a = standardModule a ↔ a.IsUnlinked := by
  classical
  constructor
  · intro heq
    have htd := congrArg ZelevinskyRing.topDeriv heq
    rw [topDeriv_standardModule, C.topDeriv_langlandsClass] at htd
    by_contra hnot
    simp [hnot] at htd
  · exact C.langlandsClass_of_isUnlinked

/-- **Existence and Uniqueness of the Generic Constituent in Every Cuspidal Block**:
for every cuspidal support `supp`, there exists a unique multiset `a` with support `supp` whose
Langlands quotient $L(\mathfrak{a})$ is generic. -/
theorem existsUnique_generic_of_cuspidalSupport (supp : Multiset α) :
    ∃! a : SegmentMultiset α,
      a.cuspidalSupport = supp ∧ ZelevinskyRing.topDeriv (C.langlandsClass a) ≠ 0 := by
  simpa only [C.isGeneric_langlandsClass_iff] using
    SegmentMultiset.existsUnique_unlinked_of_cuspidalSupport supp

/-! #### Langlands & Zelevinsky Classification Bijections and $\mathbb{Z}$-Bases -/

/-- Forward change-of-basis map `ZelevinskyRing α →ₗ[ℤ] ZelevinskyRing α` sending
`standardModule a ↦ C.langlandsClass a`. -/
def stdToIrrHom : ZelevinskyRing α →ₗ[ℤ] ZelevinskyRing α :=
  standardModuleBasis.constr ℤ C.langlandsClass

/-- Inverse change-of-basis map `ZelevinskyRing α →ₗ[ℤ] ZelevinskyRing α` sending
`standardModule a ↦ ∑ b ∈ fiberFinset a, (C.mult a b : ℤ) • standardModule b`. -/
def irrToStdHom : ZelevinskyRing α →ₗ[ℤ] ZelevinskyRing α :=
  standardModuleBasis.constr ℤ fun a ↦
    ∑ b ∈ fiberFinset a, (C.mult a b : ℤ) • standardModule b

@[simp]
theorem stdToIrrHom_standardModule (a : SegmentMultiset α) :
    C.stdToIrrHom (standardModule a) = C.langlandsClass a := by
  rw [← standardModuleBasis_apply a, stdToIrrHom, Module.Basis.constr_basis]

theorem irrToStdHom_standardModule (a : SegmentMultiset α) :
    C.irrToStdHom (standardModule a) =
      ∑ b ∈ fiberFinset a, (C.mult a b : ℤ) • standardModule b := by
  rw [← standardModuleBasis_apply a, irrToStdHom, Module.Basis.constr_basis]

theorem stdToIrrHom_comp_irrToStdHom :
    C.stdToIrrHom.comp C.irrToStdHom = LinearMap.id := by
  apply standardModuleBasis.ext
  intro a
  simp only [LinearMap.comp_apply, LinearMap.id_apply, standardModuleBasis_apply,
    C.irrToStdHom_standardModule, map_sum, map_zsmul, C.stdToIrrHom_standardModule]
  exact (C.standardModule_eq_sum_fiber a).symm

@[simp]
theorem irrToStdHom_langlandsClass (a : SegmentMultiset α) :
    C.irrToStdHom (C.langlandsClass a) = standardModule a := by
  classical
  refine WellFounded.induction (SegmentMultiset.wellFounded_zelLT (α := α))
    (C := fun x ↦ C.irrToStdHom (C.langlandsClass x) = standardModule x) a fun x ih ↦ ?_
  have h1 := congrArg C.irrToStdHom (C.standardModule_decomp x)
  rw [map_add, map_sum] at h1
  have hsum : ∑ b ∈ strictBelowFinset x, C.irrToStdHom ((C.mult x b : ℤ) • C.langlandsClass b) =
      ∑ b ∈ strictBelowFinset x, (C.mult x b : ℤ) • standardModule b := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [map_zsmul, ih b (mem_strictBelowFinset_iff.mp hb)]
  rw [hsum] at h1
  have h2 : C.irrToStdHom (standardModule x) =
      standardModule x + ∑ b ∈ strictBelowFinset x, (C.mult x b : ℤ) • standardModule b := by
    rw [C.irrToStdHom_standardModule]
    have hsplit : ∑ b ∈ fiberFinset x, (C.mult x b : ℤ) • standardModule b =
        (C.mult x x : ℤ) • standardModule x +
          ∑ b ∈ (fiberFinset x).erase x, (C.mult x b : ℤ) • standardModule b :=
      (Finset.add_sum_erase _ _ (self_mem_fiberFinset x)).symm
    rw [hsplit, C.mult_self, Nat.cast_one, one_zsmul]
    congr 1
    symm
    refine Finset.sum_subset (fun b hb ↦ ?_) (fun b hb hnot ↦ ?_)
    · rcases mem_strictBelowFinset_iff.mp hb with ⟨hle, hne⟩
      exact Finset.mem_erase.mpr ⟨hne, mem_fiberFinset_iff.mpr hle.cuspidalSupport_eq⟩
    · have hne : b ≠ x := (Finset.mem_erase.mp hb).1
      have hnotle : ¬ SegmentMultiset.ZelLE b x := fun hle ↦
        hnot (mem_strictBelowFinset_iff.mpr ⟨hle, hne⟩)
      simp [C.mult_eq_zero_of_not_zelLE hnotle]
  rw [h2] at h1
  exact (add_right_cancel h1).symm

theorem irrToStdHom_comp_stdToIrrHom :
    C.irrToStdHom.comp C.stdToIrrHom = LinearMap.id := by
  apply standardModuleBasis.ext
  intro a
  simp only [LinearMap.comp_apply, LinearMap.id_apply, standardModuleBasis_apply,
    C.stdToIrrHom_standardModule, C.irrToStdHom_langlandsClass]

/-- Unitriangular $\mathbb{Z}$-linear automorphism `ZelevinskyRing α ≃ₗ[ℤ] ZelevinskyRing α`
mapping `standardModule a ↦ C.langlandsClass a`. -/
def stdToIrrEquiv : ZelevinskyRing α ≃ₗ[ℤ] ZelevinskyRing α :=
  LinearEquiv.ofLinearMap C.stdToIrrHom C.irrToStdHom
    C.stdToIrrHom_comp_irrToStdHom C.irrToStdHom_comp_stdToIrrHom

@[simp, grind =]
theorem stdToIrrEquiv_apply (x : ZelevinskyRing α) :
    C.stdToIrrEquiv x = C.stdToIrrHom x := by rfl

@[simp, grind =]
theorem stdToIrrEquiv_symm_apply (x : ZelevinskyRing α) :
    C.stdToIrrEquiv.symm x = C.irrToStdHom x := by rfl

theorem stdToIrrEquiv_standardModule (a : SegmentMultiset α) :
    C.stdToIrrEquiv (standardModule a) = C.langlandsClass a :=
  C.stdToIrrHom_standardModule a

theorem stdToIrrEquiv_symm_langlandsClass (a : SegmentMultiset α) :
    C.stdToIrrEquiv.symm (C.langlandsClass a) = standardModule a :=
  C.irrToStdHom_langlandsClass a

/-- **Langlands Quotient Basis Theorem**: the irreducible Langlands quotient classes
`{C.langlandsClass a}` form a $\mathbb{Z}$-basis of `ZelevinskyRing α`. -/
def langlandsClassBasis : Module.Basis (SegmentMultiset α) ℤ (ZelevinskyRing α) :=
  standardModuleBasis.map C.stdToIrrEquiv

@[simp, grind =]
theorem langlandsClassBasis_apply (a : SegmentMultiset α) :
    C.langlandsClassBasis a = C.langlandsClass a := by
  change C.stdToIrrHom (standardModuleBasis a) = C.langlandsClass a
  rw [standardModuleBasis_apply, C.stdToIrrHom_standardModule]

/-- **Zelevinsky Irreducible Basis Theorem**: the irreducible Zelevinsky classes
`{C.zelevinskyClass a}` form a $\mathbb{Z}$-basis of `ZelevinskyRing α`. -/
def zelevinskyClassBasis : Module.Basis (SegmentMultiset α) ℤ (ZelevinskyRing α) :=
  C.langlandsClassBasis.map ZelevinskyRing.zelInvolutionEquiv.toLinearEquiv

@[simp, grind =]
theorem zelevinskyClassBasis_apply (a : SegmentMultiset α) :
    C.zelevinskyClassBasis a = C.zelevinskyClass a := by
  change ZelevinskyRing.zelInvolutionEquiv (C.langlandsClassBasis a) = C.zelevinskyClass a
  rw [C.langlandsClassBasis_apply, ZelevinskyRing.zelInvolutionEquiv_apply,
    C.zelInvolution_langlandsClass]

/-- **Langlands Classification Injectivity**: distinct multisets of segments yield distinct
Langlands quotient classes in `ZelevinskyRing α`. -/
theorem langlandsClass_injective : Function.Injective C.langlandsClass := by
  intro a b h
  have h1 : C.langlandsClassBasis a = C.langlandsClassBasis b := by
    rwa [C.langlandsClassBasis_apply, C.langlandsClassBasis_apply]
  exact C.langlandsClassBasis.injective h1

/-- **Zelevinsky Classification Injectivity**: distinct multisets of segments yield distinct
Zelevinsky irreducible classes in `ZelevinskyRing α`. -/
theorem zelevinskyClass_injective : Function.Injective C.zelevinskyClass := by
  intro a b h
  have h1 : C.zelevinskyClassBasis a = C.zelevinskyClassBasis b := by
    rwa [C.zelevinskyClassBasis_apply, C.zelevinskyClassBasis_apply]
  exact C.zelevinskyClassBasis.injective h1

/-! #### Block Multiplicity Matrix and Unimodularity ($\det = 1$) -/

/-- The finite multiplicity matrix $M_{\mathfrak{s}}(a, b) = m(a, b) \in \mathbb{Z}$ on the
cuspidal block `CuspidalFiber α supp`. -/
def multMatrix (supp : Multiset α) :
    Matrix (CuspidalFiber α supp) (CuspidalFiber α supp) ℤ :=
  fun a b ↦ (C.mult a.val b.val : ℤ)

@[simp, grind =]
theorem multMatrix_apply (supp : Multiset α) (a b : CuspidalFiber α supp) :
    C.multMatrix supp a b = (C.mult a.val b.val : ℤ) := by rfl

/-- **Unimodularity of the Zelevinsky–Langlands multiplicity matrix**: on every cuspidal support
block `supp`, the multiplicity matrix has determinant $1$ over $\mathbb{Z}$. -/
theorem det_multMatrix (supp : Multiset α) [DecidableEq (CuspidalFiber α supp)] :
    (C.multMatrix supp).det = 1 := by
  let L0 : List (CuspidalFiber α supp) := Finset.univ.toList
  let le : CuspidalFiber α supp → CuspidalFiber α supp → Bool :=
    fun x y ↦ decide (x.val.sqLenPotential ≤ y.val.sqLenPotential)
  let L : List (CuspidalFiber α supp) := L0.mergeSort le
  have hperm : L.Perm L0 := List.mergeSort_perm L0 le
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList Finset.univ)
  have hmem : ∀ x : CuspidalFiber α supp, x ∈ L := fun x ↦
    hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x))
  have hpw : L.Pairwise (fun x y ↦ x.val.sqLenPotential ≤ y.val.sqLenPotential) :=
    (List.pairwise_mergeSort
      (fun a b c hab hbc ↦ by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (fun a b ↦ by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total a.val.sqLenPotential b.val.sqLenPotential)
      L0).imp (fun h ↦ by simpa [le] using h)
  let f : Fin L.length → CuspidalFiber α supp := fun i ↦ L.get i
  have hf_bij : Function.Bijective f := by
    constructor
    · intro i j hij
      exact (List.Nodup.get_inj_iff hnodup).mp hij
    · intro x
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hmem x)
      exact ⟨i, hi⟩
  let e : CuspidalFiber α supp ≃ Fin L.length := (Equiv.ofBijective f hf_bij).symm
  have he_symm : ∀ i : Fin L.length, e.symm i = L.get i := fun _ ↦ rfl
  rw [← Matrix.det_reindex_self e (C.multMatrix supp)]
  have hut : (Matrix.reindex e e (C.multMatrix supp)).IsUpperTriangular := by
    intro i j hij
    change (C.mult (e.symm i).val (e.symm j).val : ℤ) = 0
    rw [he_symm i, he_symm j]
    have hpot : (L.get j).val.sqLenPotential ≤ (L.get i).val.sqLenPotential :=
      List.pairwise_iff_get.mp hpw j i hij
    have hne : L.get j ≠ L.get i := fun heq ↦
      ne_of_lt hij ((List.Nodup.get_inj_iff hnodup).mp heq)
    have hnotle : ¬ SegmentMultiset.ZelLE (L.get j).val (L.get i).val := by
      intro hle
      have hne' : (L.get j).val ≠ (L.get i).val := fun hval ↦ hne (CuspidalFiber.ext hval)
      have hlt := SegmentMultiset.ZelLT.sqLenPotential_lt ⟨hle, hne'⟩
      omega
    rw [C.mult_eq_zero_of_not_zelLE hnotle, Nat.cast_zero]
  rw [Matrix.det_of_isUpperTriangular hut]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  change (C.mult (e.symm i).val (e.symm i).val : ℤ) = 1
  simp [C.mult_self]

theorem isUnit_det_multMatrix (supp : Multiset α) [DecidableEq (CuspidalFiber α supp)] :
    IsUnit (C.multMatrix supp).det := by
  rw [C.det_multMatrix supp]
  exact isUnit_one

/-! #### Exact Two-Segment Classification Theorems -/

/-- For any unlinked pair of segments, $L(\{\Delta_1, \Delta_2\}) = Q(\Delta_1) \times Q(\Delta_2)$
is irreducible and commutative. -/
theorem langlandsClass_twoSegment_unlinked {Δ₁ Δ₂ : Segment α} (h : ¬ Segment.Linked Δ₁ Δ₂) :
    C.langlandsClass ({Δ₁, Δ₂} : SegmentMultiset α) =
      ZelevinskyRing.QClass Δ₁ * ZelevinskyRing.QClass Δ₂ := by
  have hunl : ({Δ₁, Δ₂} : SegmentMultiset α).IsUnlinked := by
    intro x hx y hy
    simp only [Multiset.mem_cons, Multiset.mem_singleton, Multiset.insert_eq_cons] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Segment.Linked.irrefl _
    · exact h
    · exact fun hl ↦ h hl.symm
    · exact Segment.Linked.irrefl _
  rw [C.langlandsClass_of_isUnlinked hunl]
  simp [standardModule, Multiset.insert_eq_cons]

/-- **Exact Length-$2$ Decomposition for Every Linked Pair of Segments** (Zelevinsky 1980,
Theorem 4.2 / Proposition 4.6): whenever $\Delta_1 \prec \Delta_2$,
$$[Q(\Delta_1)] \cdot [Q(\Delta_2)] = [L(\{\Delta_1, \Delta_2\})] +
  [Q(\Delta_1 \cup \Delta_2)] \cdot [Q(\Delta_1 \cap \Delta_2)].$$ -/
theorem twoSegment_linked_decomp {Δ₁ Δ₂ : Segment α} (h : Segment.Precedes Δ₁ Δ₂) :
    ZelevinskyRing.QClass Δ₁ * ZelevinskyRing.QClass Δ₂ =
      C.langlandsClass ({Δ₁, Δ₂} : SegmentMultiset α) +
        ZelevinskyRing.QClass (Segment.precUnion Δ₁ Δ₂ h) *
          (Segment.precInter Δ₁ Δ₂ h).elim 1 ZelevinskyRing.QClass := by
  have hdec := C.standardModule_decomp ({Δ₁, Δ₂} : SegmentMultiset α)
  rw [strictBelowFinset_twoSegment h, Finset.sum_singleton] at hdec
  have hmult : C.mult ({Δ₁, Δ₂} : SegmentMultiset α) (mergedMultiset Δ₁ Δ₂ h) = 1 :=
    C.mult_unlinked_eq_one (mergedMultiset_isUnlinked h) (mergedMultiset_cuspidalSupport h)
  rw [hmult, Nat.cast_one, one_zsmul,
    C.langlandsClass_of_isUnlinked (mergedMultiset_isUnlinked h),
    standardModule_mergedMultiset h] at hdec
  simpa [standardModule, Multiset.insert_eq_cons] using hdec

/-- Dual exact length-$2$ decomposition for Zelevinsky standard products of a linked pair. -/
theorem twoSegment_linked_zelevinsky_decomp {Δ₁ Δ₂ : Segment α} (h : Segment.Precedes Δ₁ Δ₂) :
    ZelevinskyRing.ZClass Δ₁ * ZelevinskyRing.ZClass Δ₂ =
      C.zelevinskyClass ({Δ₁, Δ₂} : SegmentMultiset α) +
        ZelevinskyRing.ZClass (Segment.precUnion Δ₁ Δ₂ h) *
          (Segment.precInter Δ₁ Δ₂ h).elim 1 ZelevinskyRing.ZClass := by
  have h1 := congrArg ZelevinskyRing.zelInvolution (C.twoSegment_linked_decomp h)
  cases hi : Segment.precInter Δ₁ Δ₂ h <;>
    simpa [hi, map_mul, map_add, ZelevinskyRing.zelInvolution_QClass,
      C.zelInvolution_langlandsClass] using h1

/-- For adjacent singletons $[\rho] \prec [\nu\rho]$, the Langlands quotient class is forced
uniquely to be $[Z([\rho, \nu\rho])]$ (the $1$-dimensional trivial/determinant constituent). -/
theorem langlandsClass_twoSegment_adjacent (ρ : α) :
    C.langlandsClass ({Segment.singleton ρ,
        Segment.singleton (CuspidalShift.shift 1 ρ)} : SegmentMultiset α) =
      ZelevinskyRing.ZClass ⟨ρ, 2, by omega⟩ := by
  have hprec : Segment.Precedes (Segment.singleton ρ)
      (Segment.singleton (CuspidalShift.shift 1 ρ)) :=
    ⟨1, by omega, by simp, by simp, by simp⟩
  have hdec := C.twoSegment_linked_decomp hprec
  have hgap : Segment.shiftGap hprec = 1 := by
    have hb := Segment.base_eq_shift_shiftGap hprec
    simp only [Segment.singleton_base] at hb
    have h1 : (Segment.shiftGap hprec : ℤ) = 1 :=
      (CuspidalShift.shift_left_injective ρ hb).symm
    omega
  have hunion : Segment.precUnion (Segment.singleton ρ)
      (Segment.singleton (CuspidalShift.shift 1 ρ)) hprec = ⟨ρ, 2, by omega⟩ := by
    apply Segment.ext
    · simp
    · simp [hgap]
  have hinter : Segment.precInter (Segment.singleton ρ)
      (Segment.singleton (CuspidalShift.shift 1 ρ)) hprec = none := by
    cases hi : Segment.precInter (Segment.singleton ρ)
        (Segment.singleton (CuspidalShift.shift 1 ρ)) hprec with
    | none => rfl
    | some Δ' =>
      exfalso
      have hmem := (Segment.mem_precInter_iff hprec Δ'.base).mp ⟨Δ', hi, Δ'.base_mem⟩
      rcases hmem with ⟨⟨j₁, hj₁, heq₁⟩, ⟨j₂, hj₂, heq₂⟩⟩
      simp only [Segment.singleton_len, Segment.singleton_base] at hj₁ hj₂ heq₁ heq₂
      have hj10 : j₁ = 0 := by omega
      have hj20 : j₂ = 0 := by omega
      subst hj10 hj20
      simp only [Nat.cast_zero, CuspidalShift.shift_zero] at heq₁ heq₂
      have hEq : CuspidalShift.shift 0 ρ = CuspidalShift.shift 1 ρ :=
        (CuspidalShift.shift_zero ρ).trans (heq₁.symm.trans heq₂)
      have h01 := CuspidalShift.shift_left_injective ρ hEq
      omega
  rw [hunion, hinter, Option.elim_none, mul_one, ZelevinskyRing.twoSegment_adjacent_decomp] at hdec
  have hsub := congrArg (· - ZelevinskyRing.QClass ⟨ρ, 2, by omega⟩) hdec
  simpa using hsub.symm

/-- Dual adjacent-singleton identity: the Zelevinsky irreducible for $\{[\rho], [\nu\rho]\}$ is
uniquely forced to be the Steinberg class $[Q([\rho, \nu\rho])]$. -/
theorem zelevinskyClass_twoSegment_adjacent (ρ : α) :
    C.zelevinskyClass ({Segment.singleton ρ,
        Segment.singleton (CuspidalShift.shift 1 ρ)} : SegmentMultiset α) =
      ZelevinskyRing.QClass ⟨ρ, 2, by omega⟩ := by
  rw [zelevinskyClass, C.langlandsClass_twoSegment_adjacent ρ, ZelevinskyRing.zelInvolution_ZClass]

end ZelevinskyClassification

/-! ### Section 4: Minimal Unitriangular Consistency Witness -/

/-- **Minimal unitriangular consistency witness**: constructs an explicit degenerate inhabitant of
`ZelevinskyClassification α` for every cuspidal shift carrier $\alpha$ under standard Lean axioms,
setting `langlandsClass a = standardModule a` for unlinked `a`,
`langlandsClass a = standardModule a - standardModule (unlinkedMin a)` for linked `a`, and
`mult a b = 0` for all intermediate `b` strictly between `unlinkedMin a` and `a`.

**Important caveat**: this declaration is only a consistency witness proving that the axiomatic
Grothendieck-ring interface `ZelevinskyClassification α` is non-vacuous. It is *not* the genuine
Kazhdan–Lusztig / Zelevinsky–Langlands classification of irreducible
$\mathrm{GL}_n$-representations (which already differs on $3$-segment chains such as
$\{[\rho], [\nu\rho], [\nu^2\rho]\}$). The name `canonicalZelevinskyClassification` is retained
for backwards compatibility; see also the alias `minimalUnitriangularWitness`. -/
def canonicalZelevinskyClassification (α : Type u) [CuspidalShift α] :
    ZelevinskyClassification α := by
  classical
  exact
    { langlandsClass := fun a ↦
        if a.IsUnlinked then standardModule a else standardModule a - standardModule (unlinkedMin a)
      mult := fun a b ↦
        if SegmentMultiset.ZelLE b a then
          if b.IsUnlinked then 1 else if b = a then 1 else 0
        else 0
      mult_self := fun a ↦ by simp [SegmentMultiset.ZelLE.refl]
      mult_eq_zero_of_not_zelLE := fun h ↦ by simp [h]
      standardModule_decomp := fun a ↦ by
        by_cases ha : a.IsUnlinked
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
            (strictBelowFinset_eq_empty_iff a).mpr ha, Finset.sum_empty, add_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
          let u := unlinkedMin a
          have hu_unl : u.IsUnlinked := unlinkedMin_isUnlinked a
          have hule : SegmentMultiset.ZelLE u a := unlinkedMin_zelLE a
          have hu_ne : u ≠ a := fun heq ↦ ha (heq ▸ hu_unl)
          have hu_mem : u ∈ strictBelowFinset a := mem_strictBelowFinset_iff.mpr ⟨hule, hu_ne⟩
          have hsum : ∑ b ∈ strictBelowFinset a,
              ((if SegmentMultiset.ZelLE b a then
                  if b.IsUnlinked then 1 else if b = a then 1 else 0
                else 0 : ℕ) : ℤ) •
                (if b.IsUnlinked then standardModule b else standardModule b -
                  standardModule (unlinkedMin b)) =
              standardModule u := by
            rw [Finset.sum_eq_single u]
            · simp [hule, hu_unl]
            · intro b hb hbne
              rcases mem_strictBelowFinset_iff.mp hb with ⟨hle, hne⟩
              have hbnot : ¬ b.IsUnlinked := fun hbu ↦
                hbne (unlinkedMin_eq_of_isUnlinked hbu hle.cuspidalSupport_eq)
              simp [hle, hbnot, hne]
            · intro hnot; exact (hnot hu_mem).elim
          rw [hsum]
          abel
      topDeriv_langlandsClass_nonneg := fun a ↦ by
        by_cases ha : a.IsUnlinked <;> simp [ha]
      mult_unlinked_pos := fun hb hsupp ↦ by
        have hle := SegmentMultiset.zelLE_of_isUnlinked_of_cuspidalSupport_eq hb hsupp
        simp [hle, hb] }

/-- Explicit formula for the Langlands quotient classes of `canonicalZelevinskyClassification α`. -/
theorem canonicalZelevinskyClassification_langlandsClass {α : Type u} [CuspidalShift α]
    (a : SegmentMultiset α) [Decidable a.IsUnlinked] :
    (canonicalZelevinskyClassification α).langlandsClass a =
      if a.IsUnlinked then standardModule a
      else standardModule a - standardModule (unlinkedMin a) := by
  classical
  dsimp only [canonicalZelevinskyClassification]
  by_cases ha : a.IsUnlinked <;> simp [ha]

/-- Explicit formula for the composition multiplicities of
`canonicalZelevinskyClassification α`. -/
theorem canonicalZelevinskyClassification_mult {α : Type u} [CuspidalShift α]
    (a b : SegmentMultiset α) [Decidable (SegmentMultiset.ZelLE b a)]
    [Decidable b.IsUnlinked] [Decidable (b = a)] :
    (canonicalZelevinskyClassification α).mult a b =
      if SegmentMultiset.ZelLE b a then
        if b.IsUnlinked then 1 else if b = a then 1 else 0
      else 0 := by
  classical
  dsimp only [canonicalZelevinskyClassification]
  by_cases hle : SegmentMultiset.ZelLE b a <;>
    by_cases hu : b.IsUnlinked <;>
    by_cases heq : b = a <;>
    simp [hle, hu, heq]

end

end ZelevinskyLanglands
