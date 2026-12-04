/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.MatrixCoeffPosDefGNS.PositiveDefiniteGNS
public import PaperLib.RepresentationTheory.Action.FellWeakContainmentDual.WeakContainmentOps

import PaperLib.Analysis.CStarAlgebra.MatrixCoeffPosDefGNS.RaikovTopology
import PaperLib.Analysis.CStarAlgebra.MatrixCoeffPosDefGNS.WeakStarRaikov
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Basic

/-!
# The Unitary Dual and Fell Topology of a Topological Group

This module constructs the unitary dual `UnitaryDual G` of a topological group $G$ as the quotient
of pure normalized continuous positive-definite states by unitary equivalence of their GNS
representations, equips it with the compact-open Fell topology `fellTopology G`, proves that the
Fell basic sets form a topological basis, establishes the exact Fell closure characterization via
weak containment on locally compact Hausdorff groups, and constructs the $T_0$ weak-equivalence
quotient `WeakEquivDual G`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.FellUnitaryDualTop.PurePosDefState`: pure normalized continuous
  positive-definite states on a topological group $G$.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.UnitaryDual`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.UnitaryDual.mkRep`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.UnitaryDual.trivial`: the unitary dual
  $\widehat{G}$, class constructor for irreducible strongly continuous unitary representations,
  and the trivial representation class.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.WeaklyContainedSet`: weak containment of a
  continuous representation in a subset $S \subseteq \widehat{G}$.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.fellBasicSet`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.fellBasisSets`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.fellTopology`: Fell compact-open basic sets
  and the Fell topology on $\widehat{G}$.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.WeaklyEquiv`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.WeakEquivDual`: weak equivalence of
  representations and the $T_0$ weak-equivalence quotient $\widehat{G}/{\sim}$.

## Main results

* `PaperLib.RepresentationTheory.FellUnitaryDualTop.UnitaryDual.isIrreducible`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.UnitaryDual.isStronglyContinuous`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.UnitaryDual.mkRep_eq_iff`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.UnitaryDual.mkRep_rep`: parametrization of
  $\widehat{G}$ by unitary equivalence classes of irreducible strongly continuous unitary
  representations.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContainedSet_iff_hilbertSum`:
  identification of weak containment in $S \subseteq \widehat{G}$ with weak containment in the
  Hilbert direct sum $\bigoplus_{x \in S} x.\mathrm{rep}$.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.fellTopology_compactOpenBasis_isTopological`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.mem_nhds_fellTopology_iff`: topological basis
  and neighborhood characterization of the Fell topology.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.fellTopology_closure_iff_weaklyContainedSet`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContainedSet_iff_single_of_irreducible`:
  Fell closure characterization via weak containment and single-vector reduction on locally compact
  Hausdorff groups.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.inseparable_fellTopology_iff_weaklyEquiv`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.t0Space_weakEquivDual`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.nonempty_unitaryDual`: topological
  inseparability criterion, $T_0$-separation of `WeakEquivDual G`, and nonemptiness of
  `UnitaryDual G`.

## References

* J. M. G. Fell, *The dual spaces of C\*-algebras*, Trans. Amer. Math. Soc. **94** (1960),
  365–403.
* J. M. G. Fell, *Weak containment and induced representations of groups*, Canad. J. Math. **14**
  (1962), 237–268.
* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs 11, Cambridge University Press, 2008, Appendix F.
* J. Dixmier, *C\*-Algebras*, North-Holland, 1977, Chapter 18.

## Tags

unitary dual, Fell topology, weak containment, weak equivalence, positive-definite state
-/

public section

universe u

open Filter Set Topology
open RepresentationTheory.FellUnitaryDualTop
open scoped ComplexOrder InnerProductSpace

namespace PaperLib.RepresentationTheory.FellUnitaryDualTop

/-! ### Unitary dual `UnitaryDual G` -/

section UnitaryDualDef

/-- Pure normalized continuous positive-definite states on a topological group $G$, i.e., extreme
points of $\mathcal{P}_1(G)$. -/
@[expose] def PurePosDefState (G : Type u) [Group G] [TopologicalSpace G] : Type u :=
  {φ : G → ℂ // φ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ}

/-- Definitional unfolding of `PurePosDefState`. -/
lemma purePosDefState_def (G : Type u) [Group G] [TopologicalSpace G] :
    PurePosDefState G = {φ : G → ℂ // φ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ} := rfl

section PurePosDefStateAPI

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Underlying function of a pure positive-definite state. -/
@[expose] def PurePosDefState.toFun (φ : PurePosDefState G) : G → ℂ := φ.1

/-- A pure positive-definite state is an extreme point of $\mathcal{P}_1(G)$. -/
theorem PurePosDefState.mem_extremePoints (φ : PurePosDefState G) :
    φ.toFun ∈ (NormalizedContinuousPosDef G).extremePoints ℝ := φ.2

/-- A pure positive-definite state lies in $\mathcal{P}_1(G)$. -/
theorem PurePosDefState.mem_normalized (φ : PurePosDefState G) :
    φ.toFun ∈ NormalizedContinuousPosDef G := extremePoints_subset φ.2

/-- A pure positive-definite state is continuous. -/
theorem PurePosDefState.continuous (φ : PurePosDefState G) : Continuous φ.toFun :=
  (mem_normalizedContinuousPosDef_iff.mp φ.mem_normalized).1

/-- A pure positive-definite state is positive-definite on $G$. -/
theorem PurePosDefState.isGroupPosDef (φ : PurePosDefState G) : IsGroupPosDef φ.toFun :=
  (mem_normalizedContinuousPosDef_iff.mp φ.mem_normalized).2.1

/-- A pure positive-definite state is normalized at $1 \in G$. -/
@[simp, grind =]
theorem PurePosDefState.apply_one (φ : PurePosDefState G) : φ.toFun 1 = 1 :=
  (mem_normalizedContinuousPosDef_iff.mp φ.mem_normalized).2.2

end PurePosDefStateAPI

/-- Setoid on pure normalized continuous positive-definite states identifying states with
unitarily equivalent GNS representations. -/
@[expose] def purePosDefSetoid (G : Type u) [Group G] [TopologicalSpace G] :
    Setoid (PurePosDefState G) where
  r φ ψ := IsUnitarilyEquivRep (gnsRep φ.isGroupPosDef) (gnsRep ψ.isGroupPosDef)
  iseqv := ⟨fun _ ↦ .refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The unitary dual $\widehat{G}$ of a topological group $G$, defined as the quotient of pure
normalized continuous positive-definite states by unitary equivalence of their GNS
representations. -/
@[expose] def UnitaryDual (G : Type u) [Group G] [TopologicalSpace G] : Type u :=
  Quotient (purePosDefSetoid G)

/-- Definitional unfolding of `UnitaryDual`. -/
lemma unitaryDual_def (G : Type u) [Group G] [TopologicalSpace G] :
    UnitaryDual G = Quotient (purePosDefSetoid G) := rfl

section UnitaryDualAPI

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Equivalence relation characterization for `purePosDefSetoid`. -/
lemma purePosDefSetoid_rel_iff {φ ψ : PurePosDefState G} :
    (purePosDefSetoid G).r φ ψ ↔
      IsUnitarilyEquivRep (gnsRep φ.isGroupPosDef) (gnsRep ψ.isGroupPosDef) := Iff.rfl

/-- Canonical quotient map from pure positive-definite states to the unitary dual $\widehat{G}$. -/
def UnitaryDual.ofPureState (φ : PurePosDefState G) : UnitaryDual G :=
  Quotient.mk (purePosDefSetoid G) φ

/-- Definitional unfolding of `UnitaryDual.ofPureState`. -/
lemma UnitaryDual.ofPureState_def (φ : PurePosDefState G) :
    UnitaryDual.ofPureState φ = Quotient.mk (purePosDefSetoid G) φ := by rfl

/-- Two pure states represent the same element of $\widehat{G}$ if and only if their GNS
representations are unitarily equivalent. -/
@[simp, grind =]
theorem UnitaryDual.ofPureState_eq_iff {φ ψ : PurePosDefState G} :
    UnitaryDual.ofPureState φ = UnitaryDual.ofPureState ψ ↔
      IsUnitarilyEquivRep (gnsRep φ.isGroupPosDef) (gnsRep ψ.isGroupPosDef) :=
  Quotient.eq'

/-- Representative GNS Hilbert space of a class $x \in \widehat{G}$. -/
noncomputable abbrev UnitaryDual.repSpace (x : UnitaryDual G) : Type u :=
  gnsHilbertSpace (Quotient.out x).isGroupPosDef

/-- Representative unitary GNS representation of a class $x \in \widehat{G}$. -/
noncomputable def UnitaryDual.rep (x : UnitaryDual G) : ContRepresentation ℂ G x.repSpace :=
  gnsRep (Quotient.out x).isGroupPosDef

/-- Definitional unfolding of `UnitaryDual.rep`. -/
lemma UnitaryDual.rep_def (x : UnitaryDual G) :
    x.rep = gnsRep (Quotient.out x).isGroupPosDef := by rfl

/-- The representative representation of every $x \in \widehat{G}$ is unitary. -/
theorem UnitaryDual.isUnitary (x : UnitaryDual G) : x.rep.IsUnitary :=
  isUnitary_gnsRep (Quotient.out x).isGroupPosDef

/-- The representative Hilbert space of every $x \in \widehat{G}$ is complete. -/
theorem UnitaryDual.completeSpace (x : UnitaryDual G) : CompleteSpace x.repSpace :=
  inferInstance

/-- The representative representation of `UnitaryDual.ofPureState φ` is unitarily equivalent to
the GNS representation of `φ`. -/
theorem UnitaryDual.isUnitarilyEquivRep_ofPureState (φ : PurePosDefState G) :
    IsUnitarilyEquivRep (UnitaryDual.ofPureState φ).rep (gnsRep φ.isGroupPosDef) := by
  have h : Quotient.mk (purePosDefSetoid G) (Quotient.out (UnitaryDual.ofPureState φ)) =
      Quotient.mk (purePosDefSetoid G) φ := Quotient.out_eq (UnitaryDual.ofPureState φ)
  exact Quotient.exact h

/-- Two elements of $\widehat{G}$ are equal if and only if their representative representations
are unitarily equivalent. -/
theorem UnitaryDual.eq_iff_isUnitarilyEquivRep {x y : UnitaryDual G} :
    x = y ↔ IsUnitarilyEquivRep x.rep y.rep := by
  constructor
  · rintro rfl; exact .refl _
  · intro h
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact Quotient.sound h

/-- The representative representation of every $x \in \widehat{G}$ is irreducible on a topological
group. -/
theorem UnitaryDual.isIrreducible [IsTopologicalGroup G] (x : UnitaryDual G) :
    IsIrreducibleUnitaryRep x.rep :=
  (pureNormalizedPosDef_iff_gnsIrreducible (Quotient.out x).mem_normalized).mp
    (Quotient.out x).mem_extremePoints

/-- The representative representation of every $x \in \widehat{G}$ is strongly continuous on a
topological group. -/
theorem UnitaryDual.isStronglyContinuous [IsTopologicalGroup G] (x : UnitaryDual G) :
    IsStronglyContinuousRep x.rep :=
  isStronglyContinuousRep_gnsRep (Quotient.out x).isGroupPosDef
    (Quotient.out x).continuous.continuousAt

private lemma exists_unit_vec_of_nontrivial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (h : Nontrivial H) : ∃ ξ : H, ‖ξ‖ = 1 := by
  obtain ⟨a, b, hab⟩ := h.exists_pair_ne
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hne
  refine ⟨(‖a - b‖⁻¹ : ℝ) • (a - b), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Class in the unitary dual $\widehat{G}$ represented by an irreducible strongly continuous
unitary representation $\pi$ on a Hilbert space $H$. -/
noncomputable def UnitaryDual.mkRep [IsTopologicalGroup G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : ContRepresentation ℂ G H)
    (hirr : IsIrreducibleUnitaryRep π) (hc : IsStronglyContinuousRep π) : UnitaryDual G :=
  let hnt : Nontrivial H := ((isIrreducibleUnitaryRep_iff π).mp hirr).1
  let ξ := (exists_unit_vec_of_nontrivial hnt).choose
  let hξ : ‖ξ‖ = 1 := (exists_unit_vec_of_nontrivial hnt).choose_spec
  UnitaryDual.ofPureState
    ⟨diagMatrixCoeff π ξ, (diagMatrixCoeff_mem_extremePoints_of_isIrreducibleUnitary hirr hc hξ).1⟩

/-- The representative representation of `UnitaryDual.mkRep π hirr hc` is unitarily equivalent
to $\pi$. -/
theorem UnitaryDual.isUnitarilyEquivRep_mkRep [IsTopologicalGroup G] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hirr : IsIrreducibleUnitaryRep π)
    (hc : IsStronglyContinuousRep π) :
    IsUnitarilyEquivRep (UnitaryDual.mkRep π hirr hc).rep π := by
  let hnt : Nontrivial H := ((isIrreducibleUnitaryRep_iff π).mp hirr).1
  let ξ := (exists_unit_vec_of_nontrivial hnt).choose
  let hξ : ‖ξ‖ = 1 := (exists_unit_vec_of_nontrivial hnt).choose_spec
  have hmem := diagMatrixCoeff_mem_extremePoints_of_isIrreducibleUnitary hirr hc hξ
  let φ : PurePosDefState G := ⟨diagMatrixCoeff π ξ, hmem.1⟩
  exact (UnitaryDual.isUnitarilyEquivRep_ofPureState φ).trans hmem.2

/-- Two irreducible strongly continuous unitary representations define the same point of
$\widehat{G}$ if and only if they are unitarily equivalent. -/
theorem UnitaryDual.mkRep_eq_iff [IsTopologicalGroup G] {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : ContRepresentation ℂ G H₁) (hirr₁ : IsIrreducibleUnitaryRep π₁)
    (hc₁ : IsStronglyContinuousRep π₁) (π₂ : ContRepresentation ℂ G H₂)
    (hirr₂ : IsIrreducibleUnitaryRep π₂) (hc₂ : IsStronglyContinuousRep π₂) :
    UnitaryDual.mkRep π₁ hirr₁ hc₁ = UnitaryDual.mkRep π₂ hirr₂ hc₂ ↔
      IsUnitarilyEquivRep π₁ π₂ := by
  rw [UnitaryDual.eq_iff_isUnitarilyEquivRep]
  have h₁ := UnitaryDual.isUnitarilyEquivRep_mkRep π₁ hirr₁ hc₁
  have h₂ := UnitaryDual.isUnitarilyEquivRep_mkRep π₂ hirr₂ hc₂
  exact ⟨fun h ↦ h₁.symm.trans (h.trans h₂), fun h ↦ h₁.trans (h.trans h₂.symm)⟩

/-- Forming the class of the representative representation of $x \in \widehat{G}$ recovers $x$. -/
@[simp, grind =]
theorem UnitaryDual.mkRep_rep [IsTopologicalGroup G] (x : UnitaryDual G) :
    UnitaryDual.mkRep x.rep x.isIrreducible x.isStronglyContinuous = x :=
  UnitaryDual.eq_iff_isUnitarilyEquivRep.mpr
    (UnitaryDual.isUnitarilyEquivRep_mkRep x.rep x.isIrreducible x.isStronglyContinuous)

end UnitaryDualAPI

/-- The trivial representation class $1_G \in \widehat{G}$. -/
noncomputable def UnitaryDual.trivial (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : UnitaryDual G :=
  UnitaryDual.mkRep (ContRepresentation.trivial ℂ G ℂ) isIrreducibleUnitaryRep_trivial_complex
    isStronglyContinuousRep_trivial

/-- The representative of `UnitaryDual.trivial G` is unitarily equivalent to the trivial
representation on $\mathbb{C}$. -/
theorem UnitaryDual.isUnitarilyEquivRep_trivial (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsUnitarilyEquivRep (UnitaryDual.trivial G).rep (ContRepresentation.trivial ℂ G ℂ) :=
  UnitaryDual.isUnitarilyEquivRep_mkRep _ _ _

end UnitaryDualDef

/-! ### Weak containment in a subset of $\widehat{G}$ -/

section WeaklyContainedSetSection

variable {G : Type u} [Group G] [TopologicalSpace G]

private lemma diagMatrixCoeff_rep_cast {x y : UnitaryDual G} (h : y = x)
    (v : y.repSpace) (g : G) :
    diagMatrixCoeff x.rep (h ▸ v) g = diagMatrixCoeff y.rep v g := by
  subst h; rfl

/-- Weak containment of a representation $\pi$ in a subset $S \subseteq \widehat{G}$: every
diagonal matrix coefficient of $\pi$ can be approximated uniformly on every compact subset
$K \subseteq G$ by finite sums of diagonal matrix coefficients of elements of $S$. -/
def WeaklyContainedSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (S : Set (UnitaryDual G)) : Prop :=
  ∀ (ξ : H) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (x : Fin n → UnitaryDual G), (∀ i, x i ∈ S) ∧
      ∃ (η : ∀ i, (x i).repSpace), ∀ g ∈ K,
        ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff (x i).rep (η i) g‖ < ε

/-- Definitional unfolding of `WeaklyContainedSet`. -/
lemma weaklyContainedSet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (S : Set (UnitaryDual G)) :
    WeaklyContainedSet π S =
      ∀ (ξ : H) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (x : Fin n → UnitaryDual G), (∀ i, x i ∈ S) ∧
          ∃ (η : ∀ i, (x i).repSpace), ∀ g ∈ K,
            ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff (x i).rep (η i) g‖ < ε := by rfl

/-- Characterization of `WeaklyContainedSet`. -/
@[grind =]
theorem weaklyContainedSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (S : Set (UnitaryDual G)) :
    WeaklyContainedSet π S ↔
      ∀ (ξ : H) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (x : Fin n → UnitaryDual G), (∀ i, x i ∈ S) ∧
          ∃ (η : ∀ i, (x i).repSpace), ∀ g ∈ K,
            ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff (x i).rep (η i) g‖ < ε := by rfl

/-- Every element $x \in S$ has representative representation weakly contained in $S$. -/
theorem WeaklyContainedSet.of_mem {x : UnitaryDual G} {S : Set (UnitaryDual G)} (hx : x ∈ S) :
    WeaklyContainedSet x.rep S := fun ξ _ _ _ hε ↦
  ⟨1, fun _ ↦ x, fun _ ↦ hx, fun _ ↦ ξ, fun _ _ ↦ by simpa using hε⟩

/-- Weak containment in a subset of $\widehat{G}$ is monotone under set inclusion. -/
theorem WeaklyContainedSet.mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} {S T : Set (UnitaryDual G)}
    (h : WeaklyContainedSet π S) (hST : S ⊆ T) : WeaklyContainedSet π T :=
  fun ξ K hK ε hε ↦ by
    obtain ⟨n, x, hx, η, hbd⟩ := h ξ K hK ε hε
    exact ⟨n, x, fun i ↦ hST (hx i), η, hbd⟩

/-- Weak containment in a subset $S \subseteq \widehat{G}$ coincides with weak containment in
the Hilbert direct sum $\bigoplus_{x \in S} x.\mathrm{rep}$. -/
theorem weaklyContainedSet_iff_hilbertSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) (S : Set (UnitaryDual G)) :
    WeaklyContainedSet π S ↔
      WeaklyContained π
        (ContRepresentation.hilbertSum (fun x : S ↦ x.1.rep) (fun x : S ↦ x.1.isUnitary)) := by
  classical
  rw [weaklyContained_iff]
  constructor
  · intro h ξ K hK ε hε
    obtain ⟨n, x, hx, η, hbd⟩ := h ξ K hK ε hε
    refine ⟨n, fun i ↦ lp.single 2 (⟨x i, hx i⟩ : S) (η i), fun g hg ↦ ?_⟩
    simpa [diagMatrixCoeff_hilbertSum_single] using hbd g hg
  · intro h ξ K hK ε hε
    obtain ⟨n, ζ, hζ⟩ := h ξ K hK (ε / 2) (by positivity)
    choose F hF using fun i : Fin n ↦
      exists_finset_hilbertSum_diag_sub_lt (fun x : S ↦ x.1.rep) (fun x : S ↦ x.1.isUnitary)
        (ζ i) (ε := ε / (2 * (n + 1))) (by positivity)
    let ι := Σ i : Fin n, F i
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun k ↦ (e.symm k).2.1.1, fun k ↦ (e.symm k).2.1.2,
      fun k ↦ ζ (e.symm k).1 (e.symm k).2.1, fun g hg ↦ ?_⟩
    have hsum_eq : (∑ k : Fin (Fintype.card ι),
        diagMatrixCoeff (e.symm k).2.1.1.rep (ζ (e.symm k).1 (e.symm k).2.1) g) =
        ∑ i : Fin n, ∑ s ∈ F i, diagMatrixCoeff s.1.rep (ζ i s) g := by
      have h1 : (∑ k : Fin (Fintype.card ι),
          diagMatrixCoeff (e.symm k).2.1.1.rep (ζ (e.symm k).1 (e.symm k).2.1) g) =
          ∑ p : ι, diagMatrixCoeff p.2.1.1.rep (ζ p.1 p.2.1) g :=
        (Fintype.sum_equiv e (fun p : ι ↦ diagMatrixCoeff p.2.1.1.rep (ζ p.1 p.2.1) g)
          (fun k ↦ diagMatrixCoeff (e.symm k).2.1.1.rep (ζ (e.symm k).1 (e.symm k).2.1) g)
          (fun p ↦ by rw [e.symm_apply_apply])).symm
      rw [h1, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.sum_coe_sort (F i) (fun s : S ↦ diagMatrixCoeff s.1.rep (ζ i s) g)
    rw [hsum_eq]
    calc ‖diagMatrixCoeff π ξ g -
            ∑ i : Fin n, ∑ s ∈ F i, diagMatrixCoeff s.1.rep (ζ i s) g‖
        = ‖(diagMatrixCoeff π ξ g -
              ∑ i : Fin n, diagMatrixCoeff
                (ContRepresentation.hilbertSum (fun x : S ↦ x.1.rep) (fun x : S ↦ x.1.isUnitary))
                (ζ i) g) +
            ∑ i : Fin n, (diagMatrixCoeff
                (ContRepresentation.hilbertSum (fun x : S ↦ x.1.rep) (fun x : S ↦ x.1.isUnitary))
                (ζ i) g -
              ∑ s ∈ F i, diagMatrixCoeff s.1.rep (ζ i s) g)‖ := by
          congr 1; simp [Finset.sum_sub_distrib]
      _ ≤ ‖diagMatrixCoeff π ξ g -
              ∑ i : Fin n, diagMatrixCoeff
                (ContRepresentation.hilbertSum (fun x : S ↦ x.1.rep) (fun x : S ↦ x.1.isUnitary))
                (ζ i) g‖ +
            ∑ i : Fin n, ‖diagMatrixCoeff
                (ContRepresentation.hilbertSum (fun x : S ↦ x.1.rep) (fun x : S ↦ x.1.isUnitary))
                (ζ i) g -
              ∑ s ∈ F i, diagMatrixCoeff s.1.rep (ζ i s) g‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ < ε / 2 + ∑ _i : Fin n, (ε / (2 * (n + 1))) :=
          add_lt_add_of_lt_of_le (hζ g hg) (Finset.sum_le_sum fun i _ ↦ (hF i g).le)
      _ ≤ ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
          have hle : (n : ℝ) * (ε / (2 * ((n : ℝ) + 1))) ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]; nlinarith
          linarith

/-- Weak containment in $S \subseteq \widehat{G}$ is transitive under weak containment of
representations on the left. -/
theorem WeaklyContainedSet.of_weaklyContained {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    {S : Set (UnitaryDual G)} (h1 : WeaklyContained π σ) (h2 : WeaklyContainedSet σ S) :
    WeaklyContainedSet π S :=
  (weaklyContainedSet_iff_hilbertSum π S).mpr
    (h1.trans ((weaklyContainedSet_iff_hilbertSum σ S).mp h2))

/-- Weak containment in a subset of $\widehat{G}$ is invariant under unitary equivalence. -/
theorem IsUnitarilyEquivRep.weaklyContainedSet_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h : IsUnitarilyEquivRep π₁ π₂) (S : Set (UnitaryDual G)) :
    WeaklyContainedSet π₁ S ↔ WeaklyContainedSet π₂ S := by
  rw [weaklyContainedSet_iff_hilbertSum, weaklyContainedSet_iff_hilbertSum]
  exact IsUnitarilyEquivRep.weaklyContained_left_iff h

/-- Weak containment in a singleton $\{x\} \subseteq \widehat{G}$ coincides with weak containment
in $x.\mathrm{rep}$. -/
theorem weaklyContainedSet_singleton_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) (x : UnitaryDual G) :
    WeaklyContainedSet π {x} ↔ WeaklyContained π x.rep := by
  rw [weaklyContained_iff]
  constructor
  · intro h ξ K hK ε hε
    obtain ⟨n, y, hy, η, hbd⟩ := h ξ K hK ε hε
    refine ⟨n, fun i ↦ (hy i : y i = x) ▸ η i, fun g hg ↦ ?_⟩
    have hsum : (∑ i : Fin n, diagMatrixCoeff x.rep ((hy i : y i = x) ▸ η i) g) =
        ∑ i : Fin n, diagMatrixCoeff (y i).rep (η i) g :=
      Finset.sum_congr rfl fun i _ ↦ diagMatrixCoeff_rep_cast (hy i) (η i) g
    rw [hsum]; exact hbd g hg
  · intro h ξ K hK ε hε
    obtain ⟨n, η, hbd⟩ := h ξ K hK ε hε
    exact ⟨n, fun _ ↦ x, fun _ ↦ Set.mem_singleton x, η, hbd⟩

/-- A representation is weakly contained in $\emptyset$ if and only if its space is trivial. -/
theorem weaklyContainedSet_empty_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) :
    WeaklyContainedSet π ∅ ↔ ∀ ξ : H, ξ = 0 := by
  constructor
  · intro h ξ
    by_contra hξ
    have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    obtain ⟨n, x, hx, η, hbd⟩ := h ξ {1} isCompact_singleton (‖ξ‖ ^ 2) hpos
    have hsum : (∑ i : Fin n, diagMatrixCoeff (x i).rep (η i) 1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (hx i).elim
    have hlt := hbd 1 (Set.mem_singleton 1)
    rw [hsum, sub_zero, diagMatrixCoeff_one, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ‖ξ‖)] at hlt
    exact lt_irrefl _ hlt
  · intro h0 ξ _ _ ε hε
    refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun g _ ↦ ?_⟩
    rw [h0 ξ, diagMatrixCoeff_zero]; simpa using hε

/-- No point of the unitary dual has representative representation weakly contained in
$\emptyset$. -/
theorem not_weaklyContainedSet_empty [IsTopologicalGroup G] (x : UnitaryDual G) :
    ¬ WeaklyContainedSet x.rep ∅ := by
  rw [weaklyContainedSet_empty_iff]
  intro h0
  obtain ⟨a, b, hab⟩ := ((isIrreducibleUnitaryRep_iff x.rep).mp x.isIrreducible).1.exists_pair_ne
  exact hab ((h0 a).trans (h0 b).symm)

end WeaklyContainedSetSection

/-! ### Fell compact-open basis and topology on $\widehat{G}$ -/

section FellTopologySection

section FellBasicSetAPI

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Basic Fell compact-open neighborhood centered at $x \in \widehat{G}$ determined by a subset
$K \subseteq G$, tolerance $\varepsilon > 0$, and finite tuple $\xi : \mathrm{Fin}\,m \to H_x$. -/
def fellBasicSet (x : UnitaryDual G) (K : Set G) (ε : ℝ) {m : ℕ}
    (ξ : Fin m → x.repSpace) : Set (UnitaryDual G) :=
  {y : UnitaryDual G | ∀ i : Fin m, ∃ η : y.repSpace, ∀ g ∈ K,
    ‖diagMatrixCoeff x.rep (ξ i) g - diagMatrixCoeff y.rep η g‖ < ε}

/-- Definitional unfolding of `fellBasicSet`. -/
lemma fellBasicSet_def (x : UnitaryDual G) (K : Set G) (ε : ℝ) {m : ℕ}
    (ξ : Fin m → x.repSpace) :
    fellBasicSet x K ε ξ =
      {y : UnitaryDual G | ∀ i : Fin m, ∃ η : y.repSpace, ∀ g ∈ K,
        ‖diagMatrixCoeff x.rep (ξ i) g - diagMatrixCoeff y.rep η g‖ < ε} := by rfl

/-- Membership characterization for `fellBasicSet`. -/
@[grind =]
theorem mem_fellBasicSet_iff {x y : UnitaryDual G} {K : Set G} {ε : ℝ} {m : ℕ}
    {ξ : Fin m → x.repSpace} :
    y ∈ fellBasicSet x K ε ξ ↔
      ∀ i : Fin m, ∃ η : y.repSpace, ∀ g ∈ K,
        ‖diagMatrixCoeff x.rep (ξ i) g - diagMatrixCoeff y.rep η g‖ < ε := by rfl

/-- Every point $x \in \widehat{G}$ lies in every Fell basic set centered at $x$ with
$\varepsilon > 0$. -/
theorem self_mem_fellBasicSet {x : UnitaryDual G} {K : Set G} {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (ξ : Fin m → x.repSpace) : x ∈ fellBasicSet x K ε ξ := fun i ↦
  ⟨ξ i, fun _ _ ↦ by simpa using hε⟩

end FellBasicSetAPI

/-- The family of Fell compact-open basic sets on $\widehat{G}$. -/
def fellBasisSets (G : Type u) [Group G] [TopologicalSpace G] : Set (Set (UnitaryDual G)) :=
  {U | ∃ (x : UnitaryDual G) (K : Set G) (_ : IsCompact K) (ε : ℝ) (_ : 0 < ε)
    (m : ℕ) (ξ : Fin m → x.repSpace), U = fellBasicSet x K ε ξ}

/-- Definitional unfolding of `fellBasisSets`. -/
lemma fellBasisSets_def (G : Type u) [Group G] [TopologicalSpace G] :
    fellBasisSets G =
      {U | ∃ (x : UnitaryDual G) (K : Set G) (_ : IsCompact K) (ε : ℝ) (_ : 0 < ε)
        (m : ℕ) (ξ : Fin m → x.repSpace), U = fellBasicSet x K ε ξ} := by rfl

/-- The Fell topology on the unitary dual $\widehat{G}$, generated by the compact-open basic
sets `fellBasisSets G`. -/
@[instance_reducible]
def fellTopology (G : Type u) [Group G] [TopologicalSpace G] : TopologicalSpace (UnitaryDual G) :=
  TopologicalSpace.generateFrom (fellBasisSets G)

/-- Definitional unfolding of `fellTopology`. -/
lemma fellTopology_def (G : Type u) [Group G] [TopologicalSpace G] :
    fellTopology G = TopologicalSpace.generateFrom (fellBasisSets G) := by rfl

section FellTopologyAPI

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Canonical Fell topology instance on `UnitaryDual G`. -/
instance : TopologicalSpace (UnitaryDual G) := fellTopology G

/-- Every Fell basic set associated with a compact subset and positive tolerance is open. -/
theorem isOpen_fellBasicSet {x : UnitaryDual G} {K : Set G} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (ξ : Fin m → x.repSpace) :
    IsOpen (fellBasicSet x K ε ξ) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, K, hK, ε, hε, m, ξ, rfl⟩

/-- Every Fell basic set centered at $x$ with compact $K$ and $\varepsilon > 0$ is a neighborhood
of $x$. -/
theorem fellBasicSet_mem_nhds {x : UnitaryDual G} {K : Set G} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (ξ : Fin m → x.repSpace) :
    fellBasicSet x K ε ξ ∈ 𝓝 x :=
  (isOpen_fellBasicSet hK hε ξ).mem_nhds (self_mem_fellBasicSet hε ξ)

omit [Group G] in
private lemma exists_pos_margin_of_compact_lt {K : Set G} (hK : IsCompact K)
    {f : G → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) (h : ∀ g ∈ K, f g < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ K, f g + δ ≤ ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨ε, hε, fun _ hg ↦ hg.elim⟩
  · obtain ⟨g₀, hg₀K, hmax⟩ := hK.exists_isMaxOn hKne hf.continuousOn
    refine ⟨ε - f g₀, sub_pos.mpr (h g₀ hg₀K), fun g hg ↦ ?_⟩
    have hle : f g ≤ f g₀ := hmax hg
    linarith

private lemma exists_pos_le_fin {m : ℕ} (δ : Fin m → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ δ i := by
  induction m with
  | zero => exact ⟨1, zero_lt_one, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨d, hd, hle⟩ := ih (fun i ↦ δ i.succ) (fun i ↦ hδ i.succ)
    exact ⟨min d (δ 0), lt_min hd (hδ 0),
      Fin.cases (min_le_right _ _) (fun i ↦ (min_le_left _ _).trans (hle i))⟩

private lemma exists_fellBasicSet_subset_of_mem [IsTopologicalGroup G]
    {x z : UnitaryDual G} {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} {ξ : Fin m → x.repSpace} (hz : z ∈ fellBasicSet x K ε ξ) :
    ∃ (δ : ℝ) (_ : 0 < δ) (η : Fin m → z.repSpace),
      fellBasicSet z K δ η ⊆ fellBasicSet x K ε ξ := by
  choose η hη using hz
  have hmargin : ∀ i : Fin m, ∃ d : ℝ, 0 < d ∧
      ∀ g ∈ K, ‖diagMatrixCoeff x.rep (ξ i) g - diagMatrixCoeff z.rep (η i) g‖ + d ≤ ε := by
    intro i
    have hcont : Continuous fun g : G ↦
        ‖diagMatrixCoeff x.rep (ξ i) g - diagMatrixCoeff z.rep (η i) g‖ :=
      ((continuous_diagMatrixCoeff x.isStronglyContinuous (ξ i)).sub
        (continuous_diagMatrixCoeff z.isStronglyContinuous (η i))).norm
    exact exists_pos_margin_of_compact_lt hK hcont hε (hη i)
  choose d hd_pos hd_le using hmargin
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_le_fin d hd_pos
  refine ⟨δ, hδ_pos, η, fun y hy i ↦ ?_⟩
  obtain ⟨w, hw⟩ := hy i
  refine ⟨w, fun g hg ↦ ?_⟩
  have htri : ‖diagMatrixCoeff x.rep (ξ i) g - diagMatrixCoeff y.rep w g‖ ≤
      ‖diagMatrixCoeff x.rep (ξ i) g - diagMatrixCoeff z.rep (η i) g‖ +
        ‖diagMatrixCoeff z.rep (η i) g - diagMatrixCoeff y.rep w g‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (diagMatrixCoeff x.rep (ξ i) g - diagMatrixCoeff z.rep (η i) g)
        (diagMatrixCoeff z.rep (η i) g - diagMatrixCoeff y.rep w g)
  linarith [hd_le i g hg, hδ_le i, hw g hg]

/-- **Headline Theorem 1**: On any topological group $G$, the Fell compact-open sets
`fellBasisSets G` form a topological basis for `fellTopology G`. -/
theorem fellTopology_compactOpenBasis_isTopological [IsTopologicalGroup G] :
    @TopologicalSpace.IsTopologicalBasis (UnitaryDual G) (fellTopology G) (fellBasisSets G) := by
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨x₁, K₁, hK₁, ε₁, hε₁, m₁, ξ₁, rfl⟩ _ ⟨x₂, K₂, hK₂, ε₂, hε₂, m₂, ξ₂, rfl⟩
      z ⟨hz₁, hz₂⟩
    obtain ⟨δ₁, hδ₁, η₁, hsub₁⟩ := exists_fellBasicSet_subset_of_mem hK₁ hε₁ hz₁
    obtain ⟨δ₂, hδ₂, η₂, hsub₂⟩ := exists_fellBasicSet_subset_of_mem hK₂ hε₂ hz₂
    let K : Set G := K₁ ∪ K₂
    let δ : ℝ := min δ₁ δ₂
    let η : Fin (m₁ + m₂) → z.repSpace := Fin.append η₁ η₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine ⟨fellBasicSet z K δ η, ⟨z, K, hK₁.union hK₂, δ, hδ, m₁ + m₂, η, rfl⟩,
      self_mem_fellBasicSet hδ η, fun y hy ↦ ⟨hsub₁ fun i ↦ ?_, hsub₂ fun j ↦ ?_⟩⟩
    · obtain ⟨w, hw⟩ := hy (Fin.castAdd m₂ i)
      refine ⟨w, fun g hg ↦ ?_⟩
      simpa [η, Fin.append_left] using (hw g (Set.mem_union_left K₂ hg)).trans_le (min_le_left _ _)
    · obtain ⟨w, hw⟩ := hy (Fin.natAdd m₁ j)
      refine ⟨w, fun g hg ↦ ?_⟩
      simpa [η, Fin.append_right] using
        (hw g (Set.mem_union_right K₁ hg)).trans_le (min_le_right _ _)
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨fellBasicSet x ∅ 1 Fin.elim0,
      ⟨x, ∅, isCompact_empty, 1, zero_lt_one, 0, Fin.elim0, rfl⟩,
      self_mem_fellBasicSet zero_lt_one Fin.elim0⟩

/-- Neighborhood characterization in the Fell topology: $U \in \mathcal{N}(x)$ if and only if $U$
contains a Fell basic neighborhood centered at $x$. -/
theorem mem_nhds_fellTopology_iff [IsTopologicalGroup G] {x : UnitaryDual G}
    {U : Set (UnitaryDual G)} :
    U ∈ 𝓝 x ↔
      ∃ (K : Set G) (_ : IsCompact K) (ε : ℝ) (_ : 0 < ε) (m : ℕ) (ξ : Fin m → x.repSpace),
        fellBasicSet x K ε ξ ⊆ U := by
  constructor
  · intro hU
    obtain ⟨V, ⟨y, K, hK, ε, hε, m, ξ, rfl⟩, hxV, hVU⟩ :=
      fellTopology_compactOpenBasis_isTopological.mem_nhds_iff.mp hU
    obtain ⟨δ, hδ, η, hsub⟩ := exists_fellBasicSet_subset_of_mem hK hε hxV
    exact ⟨K, hK, δ, hδ, m, η, hsub.trans hVU⟩
  · rintro ⟨K, hK, ε, hε, m, ξ, hsub⟩
    exact Filter.mem_of_superset (fellBasicSet_mem_nhds hK hε ξ) hsub

end FellTopologyAPI

end FellTopologySection

/-! ### Fell closure theorem via Milman--Raikov approximation -/

section FellClosureSection

variable {G : Type u} [Group G] [TopologicalSpace G]

private lemma approx_fin_tuple_of_cyclic_single [IsTopologicalGroup G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (ξ₀ : H) (hcyc : (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ₀)).topologicalClosure = ⊤)
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (ξ : Fin m → H) :
    ∃ (K' : Set G) (_ : IsCompact K') (δ : ℝ) (_ : 0 < δ),
      ∀ {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
        (σ : ContRepresentation ℂ G H₂) (_ : σ.IsUnitary) (u : H₂),
        (∀ g' ∈ K', ‖diagMatrixCoeff σ u g' - diagMatrixCoeff π ξ₀ g'‖ < δ) →
        ∀ i : Fin m, ∃ η : H₂, ∀ g ∈ K,
          ‖diagMatrixCoeff π (ξ i) g - diagMatrixCoeff σ η g‖ < ε := by
  classical
  let M : ℝ := (∑ i : Fin m, ‖ξ i‖) + 1
  have hM_ge : ∀ i : Fin m, ‖ξ i‖ ≤ M := fun i ↦ by
    have := Finset.single_le_sum (f := fun j : Fin m ↦ ‖ξ j‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    linarith
  let α : ℝ := min 1 (ε / (6 * (M + 1)))
  have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_le2 : α ≤ ε / (6 * (M + 1)) := min_le_right _ _
  have hex : ∀ i : Fin m, ∃ f : G →₀ ℂ,
      ‖ξ i - Finsupp.linearCombination ℂ (fun h : G ↦ π h ξ₀) f‖ < α := fun i ↦ by
    have hcl : ξ i ∈ closure (Submodule.span ℂ (Set.range fun h : G ↦ π h ξ₀) : Set H) := by
      rw [← Submodule.topologicalClosure_coe, hcyc]; trivial
    obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp hcl α hα_pos
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hv_mem
    obtain ⟨f, rfl⟩ := hv_mem
    refine ⟨f, ?_⟩
    simpa [dist_eq_norm, Finsupp.linearCombination_apply] using hv_dist
  choose f hf using hex
  let b : Fin m → H := fun i ↦ Finsupp.linearCombination ℂ (fun h : G ↦ π h ξ₀) (f i)
  have hb_norm : ∀ i : Fin m, ‖b i‖ ≤ M + 1 := fun i ↦ by
    have := norm_sub_norm_le (b i) (ξ i)
    rw [norm_sub_rev] at this
    linarith [hM_ge i, hf i, hα_le1]
  let F : Finset G := Finset.univ.biUnion fun i : Fin m ↦ (f i).support
  let K' : Set G := ⋃ p ∈ F, ⋃ q ∈ F, (fun g : G ↦ q⁻¹ * g * p) '' K
  have hK' : IsCompact K' :=
    F.isCompact_biUnion fun p _ ↦ F.isCompact_biUnion fun q _ ↦
      hK.image ((continuous_const.mul continuous_id).mul continuous_const)
  let C : ℝ := (∑ i : Fin m, ∑ p ∈ (f i).support, ‖f i p‖) + 1
  have hC_pos : 0 < C := by positivity
  have hC_lt : ∀ i : Fin m, ∑ p ∈ (f i).support, ‖f i p‖ < C := fun i ↦ by
    have := Finset.single_le_sum (f := fun j : Fin m ↦ ∑ p ∈ (f j).support, ‖f j p‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    linarith
  refine ⟨K', hK', ε / (2 * C ^ 2), by positivity, fun {H₂} _ _ σ hσ u hu i ↦ ?_⟩
  let η : H₂ := Finsupp.linearCombination ℂ (fun h : G ↦ σ h u) (f i)
  refine ⟨η, fun g hg ↦ ?_⟩
  have h1 : ‖diagMatrixCoeff π (ξ i) g - diagMatrixCoeff π (b i) g‖ < ε / 2 := by
    have hsp : diagMatrixCoeff π (ξ i) g - diagMatrixCoeff π (b i) g =
        ⟪π g (ξ i - b i), ξ i⟫_ℂ + ⟪π g (b i), ξ i - b i⟫_ℂ := by
      simp only [diagMatrixCoeff_apply, map_sub, inner_sub_left, inner_sub_right]; ring
    rw [hsp]
    have hle : ‖⟪π g (ξ i - b i), ξ i⟫_ℂ + ⟪π g (b i), ξ i - b i⟫_ℂ‖ ≤
        ‖ξ i - b i‖ * ‖ξ i‖ + ‖b i‖ * ‖ξ i - b i‖ := by
      calc _ ≤ ‖π g (ξ i - b i)‖ * ‖ξ i‖ + ‖π g (b i)‖ * ‖ξ i - b i‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        _ = _ := by rw [hπ.norm_map, hπ.norm_map]
    have h1a : ‖ξ i - b i‖ * ‖ξ i‖ < α * M := by
      calc ‖ξ i - b i‖ * ‖ξ i‖ ≤ ‖ξ i - b i‖ * M := by gcongr; exact hM_ge i
        _ < α * M := by gcongr; exact hf i
    have h1b : ‖b i‖ * ‖ξ i - b i‖ < (M + 1) * α := by
      calc ‖b i‖ * ‖ξ i - b i‖ ≤ (M + 1) * ‖ξ i - b i‖ := by gcongr; exact hb_norm i
        _ < (M + 1) * α := by gcongr; exact hf i
    have hterm : α * M + (M + 1) * α ≤ ε / 2 := by
      have hmul : α * (6 * (M + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hα_le2
      nlinarith
    linarith
  have h2 : ‖diagMatrixCoeff π (b i) g - diagMatrixCoeff σ η g‖ < ε / 2 := by
    have hbl : diagMatrixCoeff π (b i) g = ∑ p ∈ (f i).support, ∑ q ∈ (f i).support,
        starRingEnd ℂ (f i p) * f i q * diagMatrixCoeff π ξ₀ (q⁻¹ * g * p) := by
      rw [diagMatrixCoeff_apply]
      simp only [b, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
        map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hinner : ⟪π g (π p ξ₀), π q ξ₀⟫_ℂ = diagMatrixCoeff π ξ₀ (q⁻¹ * g * p) := by
        rw [hπ.inner_map_right]
        have hm1 : π g (π p ξ₀) = π (g * p) ξ₀ := by rw [map_mul]; rfl
        have hm2 : π q⁻¹ (π (g * p) ξ₀) = π (q⁻¹ * g * p) ξ₀ := by
          rw [mul_assoc, map_mul π q⁻¹ (g * p)]; rfl
        rw [hm1, hm2, diagMatrixCoeff_apply]
      rw [hinner]; ring
    have hcl : diagMatrixCoeff σ η g = ∑ p ∈ (f i).support, ∑ q ∈ (f i).support,
        starRingEnd ℂ (f i p) * f i q * diagMatrixCoeff σ u (q⁻¹ * g * p) := by
      rw [diagMatrixCoeff_apply]
      simp only [η, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
        map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hinner : ⟪σ g (σ p u), σ q u⟫_ℂ = diagMatrixCoeff σ u (q⁻¹ * g * p) := by
        rw [hσ.inner_map_right]
        have hm1 : σ g (σ p u) = σ (g * p) u := by rw [map_mul]; rfl
        have hm2 : σ q⁻¹ (σ (g * p) u) = σ (q⁻¹ * g * p) u := by
          rw [mul_assoc, map_mul σ q⁻¹ (g * p)]; rfl
        rw [hm1, hm2, diagMatrixCoeff_apply]
      rw [hinner]; ring
    rw [hbl, hcl, ← Finset.sum_sub_distrib]
    have hsub : ∀ p ∈ (f i).support,
        (∑ q ∈ (f i).support, starRingEnd ℂ (f i p) * f i q * diagMatrixCoeff π ξ₀ (q⁻¹ * g * p)) -
        (∑ q ∈ (f i).support, starRingEnd ℂ (f i p) * f i q * diagMatrixCoeff σ u (q⁻¹ * g * p)) =
        ∑ q ∈ (f i).support, starRingEnd ℂ (f i p) * f i q *
          (diagMatrixCoeff π ξ₀ (q⁻¹ * g * p) - diagMatrixCoeff σ u (q⁻¹ * g * p)) := fun p _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    calc ‖∑ p ∈ (f i).support, ((∑ q ∈ (f i).support,
              starRingEnd ℂ (f i p) * f i q * diagMatrixCoeff π ξ₀ (q⁻¹ * g * p)) -
            (∑ q ∈ (f i).support,
              starRingEnd ℂ (f i p) * f i q * diagMatrixCoeff σ u (q⁻¹ * g * p)))‖
        ≤ ∑ p ∈ (f i).support, ∑ q ∈ (f i).support,
            ‖f i p‖ * ‖f i q‖ *
              ‖diagMatrixCoeff σ u (q⁻¹ * g * p) - diagMatrixCoeff π ξ₀ (q⁻¹ * g * p)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
          rw [hsub p hp]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
          rw [norm_sub_rev]
          simp only [norm_mul, Complex.norm_conj]; rfl
      _ ≤ ∑ p ∈ (f i).support, ∑ q ∈ (f i).support, ‖f i p‖ * ‖f i q‖ * (ε / (2 * C ^ 2)) := by
          refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
          have hmem : q⁻¹ * g * p ∈ K' :=
            Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩)
              (Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩) ⟨g, hg, rfl⟩)
          exact mul_le_mul_of_nonneg_left (hu (q⁻¹ * g * p) hmem).le (by positivity)
      _ = (∑ p ∈ (f i).support, ‖f i p‖) * (∑ q ∈ (f i).support, ‖f i q‖) *
            (ε / (2 * C ^ 2)) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ < C * C * (ε / (2 * C ^ 2)) := by
          have hi_lt : ∑ p ∈ (f i).support, ‖f i p‖ < C := hC_lt i
          have hmul_lt :
              (∑ p ∈ (f i).support, ‖f i p‖) * (∑ q ∈ (f i).support, ‖f i q‖) < C * C := by
            calc (∑ p ∈ (f i).support, ‖f i p‖) * (∑ q ∈ (f i).support, ‖f i q‖)
                ≤ (∑ p ∈ (f i).support, ‖f i p‖) * C :=
                  mul_le_mul_of_nonneg_left hi_lt.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              _ < C * C := mul_lt_mul_of_pos_right hi_lt hC_pos
          exact mul_lt_mul_of_pos_right hmul_lt (by positivity)
      _ = ε / 2 := by field_simp [hC_pos.ne']
  have htri := norm_add_le (diagMatrixCoeff π (ξ i) g - diagMatrixCoeff π (b i) g)
    (diagMatrixCoeff π (b i) g - diagMatrixCoeff σ η g)
  rw [sub_add_sub_cancel] at htri
  linarith

private lemma convexHull_approx_of_weaklyContainedSet
    {S : Set (UnitaryDual G)} {x : UnitaryDual G} (hwc : WeaklyContainedSet x.rep S)
    {ξ₀ : x.repSpace} (hξ₀ : ‖ξ₀‖ = 1) {K : Set G} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ convexHull ℝ
      {ψ : G → ℂ | ∃ y ∈ S, ∃ u : y.repSpace, ‖u‖ = 1 ∧ ψ = diagMatrixCoeff y.rep u},
      ∀ g ∈ K, ‖ψ g - diagMatrixCoeff x.rep ξ₀ g‖ < ε := by
  classical
  let D_fun : Set (G → ℂ) :=
    {ψ : G → ℂ | ∃ y ∈ S, ∃ u : y.repSpace, ‖u‖ = 1 ∧ ψ = diagMatrixCoeff y.rep u}
  let η₀ : ℝ := min (1 / 2) (ε / 3)
  have hη₀ : 0 < η₀ := lt_min (by norm_num) (by positivity)
  obtain ⟨n, y, hy, v, hv⟩ := hwc ξ₀ (insert 1 K) (hK.insert 1) η₀ hη₀
  let Φ : G → ℂ := fun g ↦ ∑ i : Fin n, diagMatrixCoeff (y i).rep (v i) g
  let T : ℝ := ∑ i : Fin n, ‖v i‖ ^ 2
  have hΦ1 : Φ 1 = (T : ℂ) := by
    simp [Φ, T, diagMatrixCoeff_one, Complex.ofReal_sum]
  have hφ₀1 : diagMatrixCoeff x.rep ξ₀ 1 = 1 := by simp [diagMatrixCoeff_one, hξ₀]
  have h1_lt : |1 - T| < η₀ := by
    have h := hv 1 (Set.mem_insert 1 K)
    rw [hφ₀1] at h
    change ‖(1 : ℂ) - Φ 1‖ < η₀ at h
    rw [hΦ1, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at h
    simpa [Real.norm_eq_abs] using h
  have hT_pos : 0 < T := by
    have hab := abs_lt.mp h1_lt
    linarith [min_le_left (1 / 2) (ε / 3)]
  let s_nz : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0
  have hT_eq : ∑ i ∈ s_nz, ‖v i‖ ^ 2 = T := by
    refine Finset.sum_subset (Finset.filter_subset (fun i : Fin n ↦ v i ≠ 0) Finset.univ) ?_
    intro i _ hi
    simp only [s_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  let w : Fin n → ℝ := fun i ↦ ‖v i‖ ^ 2 / T
  let u : ∀ i : Fin n, (y i).repSpace := fun i ↦ ((‖v i‖⁻¹ : ℝ) : ℂ) • v i
  let ψ : G → ℂ := ∑ i ∈ s_nz, w i • diagMatrixCoeff (y i).rep (u i)
  have hψ_mem : ψ ∈ convexHull ℝ D_fun := by
    refine (convex_convexHull ℝ D_fun).sum_mem (fun i _ ↦ div_nonneg (sq_nonneg _) hT_pos.le) ?_ ?_
    · rw [← Finset.sum_div, hT_eq, div_self hT_pos.ne']
    · intro i hi
      have hne : v i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < ‖v i‖ := norm_pos_iff.mpr hne
      have hu_norm : ‖u i‖ = 1 := by
        simp only [u, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      exact subset_convexHull ℝ D_fun ⟨y i, hy i, u i, hu_norm, rfl⟩
  have hψ_eq : ∀ g : G, ψ g = ((T⁻¹ : ℝ) : ℂ) * Φ g := fun g ↦ by
    have hterm : ∀ i ∈ s_nz,
        (w i • diagMatrixCoeff (y i).rep (u i)) g =
          ((T⁻¹ : ℝ) : ℂ) * diagMatrixCoeff (y i).rep (v i) g := fun i hi ↦ by
      have hne : v i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < ‖v i‖ := norm_pos_iff.mpr hne
      simp only [Pi.smul_apply, Complex.real_smul, w, u, diagMatrixCoeff_apply,
        map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((‖v i‖ ^ 2 / T : ℝ) : ℂ) * (((‖v i‖⁻¹ : ℝ) : ℂ) * ((‖v i‖⁻¹ : ℝ) : ℂ)) =
          ((T⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1; field_simp [hpos.ne', hT_pos.ne']
      calc ((‖v i‖ ^ 2 / T : ℝ) : ℂ) *
              (((‖v i‖⁻¹ : ℝ) : ℂ) * (((‖v i‖⁻¹ : ℝ) : ℂ) * ⟪(y i).rep g (v i), v i⟫_ℂ))
          = ((‖v i‖ ^ 2 / T : ℝ) : ℂ) * (((‖v i‖⁻¹ : ℝ) : ℂ) * ((‖v i‖⁻¹ : ℝ) : ℂ)) *
              ⟪(y i).rep g (v i), v i⟫_ℂ := by ring
        _ = ((T⁻¹ : ℝ) : ℂ) * ⟪(y i).rep g (v i), v i⟫_ℂ := by rw [hsq]
    have hsum_nz : ∑ i ∈ s_nz, diagMatrixCoeff (y i).rep (v i) g = Φ g := by
      refine Finset.sum_subset (Finset.filter_subset (fun i : Fin n ↦ v i ≠ 0) Finset.univ) ?_
      intro i _ hi
      simp only [s_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi, diagMatrixCoeff_apply]
    simp only [ψ, Finset.sum_apply]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_nz]
  refine ⟨ψ, hψ_mem, fun g hg ↦ ?_⟩
  have hΦ_le : ‖Φ g‖ ≤ T := by
    calc ‖Φ g‖ ≤ ∑ i : Fin n, ‖diagMatrixCoeff (y i).rep (v i) g‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [diagMatrixCoeff_apply]
          calc ‖⟪(y i).rep g (v i), v i⟫_ℂ‖
              ≤ ‖(y i).rep g (v i)‖ * ‖v i‖ := norm_inner_le_norm _ _
            _ = ‖v i‖ ^ 2 := by rw [(y i).isUnitary.norm_map, sq]
  have hdiff1 : ‖ψ g - Φ g‖ < η₀ := by
    rw [hψ_eq g, show ((T⁻¹ : ℝ) : ℂ) * Φ g - Φ g = (((T⁻¹ - 1 : ℝ) : ℂ)) * Φ g by
      push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |T⁻¹ - 1| * ‖Φ g‖ ≤ |T⁻¹ - 1| * T :=
          mul_le_mul_of_nonneg_left hΦ_le (abs_nonneg _)
      _ = |(T⁻¹ - 1) * T| := by rw [abs_mul, abs_of_pos hT_pos]
      _ = |1 - T| := by
          rw [sub_mul, inv_mul_cancel₀ hT_pos.ne', one_mul]
      _ < η₀ := h1_lt
  have hdiff2 : ‖Φ g - diagMatrixCoeff x.rep ξ₀ g‖ < η₀ := by
    rw [norm_sub_rev]; exact hv g (Set.mem_insert_of_mem 1 hg)
  have htri : ‖ψ g - diagMatrixCoeff x.rep ξ₀ g‖ ≤
      ‖ψ g - Φ g‖ + ‖Φ g - diagMatrixCoeff x.rep ξ₀ g‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (ψ g - Φ g) (Φ g - diagMatrixCoeff x.rep ξ₀ g)
  linarith [min_le_right (1 / 2) (ε / 3)]

/-- **Headline Theorem 2 (Fell Closure Characterization)**: On a locally compact Hausdorff
topological group $G$, an irreducible representation class $x \in \widehat{G}$ belongs to the
Fell closure of a subset $S \subseteq \widehat{G}$ if and only if $x.\mathrm{rep}$ is weakly
contained in $S$. -/
theorem fellTopology_closure_iff_weaklyContainedSet
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (S : Set (UnitaryDual G)) (x : UnitaryDual G) :
    x ∈ @closure (UnitaryDual G) (fellTopology G) S ↔ WeaklyContainedSet x.rep S := by
  constructor
  · intro hx ξ K hK ε hε
    obtain ⟨y, hyU, hyS⟩ := mem_closure_iff_nhds.mp hx
      (fellBasicSet x K ε (fun _ : Fin 1 ↦ ξ)) (fellBasicSet_mem_nhds hK hε _)
    obtain ⟨η, hη⟩ := hyU 0
    exact ⟨1, fun _ ↦ y, fun _ ↦ hyS, fun _ ↦ η, fun g hg ↦ by simpa using hη g hg⟩
  · intro hwc
    let _ : MeasurableSpace G := borel G
    have _ : BorelSpace G := ⟨rfl⟩
    let μ : MeasureTheory.Measure G := MeasureTheory.Measure.haar
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨K, hK, ε, hε, m, ξ, hsub⟩ := mem_nhds_fellTopology_iff.mp hU
    obtain ⟨ξ₀, hξ₀⟩ := exists_unit_vec_of_nontrivial
      ((isIrreducibleUnitaryRep_iff x.rep).mp x.isIrreducible).1
    have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ₀; norm_num at hξ₀
    have hcyc := x.isIrreducible.cyclic_of_ne_zero hξ₀_ne
    obtain ⟨K', hK', δ, hδ, hlift⟩ :=
      approx_fin_tuple_of_cyclic_single x.isUnitary ξ₀ hcyc hK hε ξ
    let D_fun : Set (G → ℂ) :=
      {ψ : G → ℂ | ∃ y ∈ S, ∃ u : y.repSpace, ‖u‖ = 1 ∧ ψ = diagMatrixCoeff y.rep u}
    have hD_sub : D_fun ⊆ ContinuousPosDefLeOne G := by
      rintro ψ ⟨y, _, u, hu, rfl⟩
      refine mem_continuousPosDefLeOne_iff.mpr
        ⟨continuous_diagMatrixCoeff y.isStronglyContinuous u,
          isGroupPosDef_diagMatrixCoeff y.isUnitary u, ?_⟩
      simp [diagMatrixCoeff_one, hu]
    let D_weak : Set (WeakDual ℂ (MeasureTheory.Lp ℂ 1 μ)) :=
      {L | ∃ (ψ : G → ℂ) (_ : ψ ∈ D_fun) (hψ : ψ ∈ ContinuousPosDefLeOne G),
        posDefToWeakDual μ ψ hψ = L}
    have hφ₀_extr : diagMatrixCoeff x.rep ξ₀ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ :=
      (diagMatrixCoeff_mem_extremePoints_of_isIrreducibleUnitary x.isIrreducible
        x.isStronglyContinuous hξ₀).1
    have hconv_sub : convexHull ℝ D_fun ⊆ ContinuousPosDefLeOne G :=
      convexHull_min hD_sub convex_continuousPosDefLeOne
    have hconv_img : ∀ (ψ : G → ℂ) (hψ : ψ ∈ convexHull ℝ D_fun),
        posDefToWeakDual μ ψ (hconv_sub hψ) ∈ convexHull ℝ D_weak := by
      let A : Set (G → ℂ) :=
        {ψ | ∃ hψ : ψ ∈ ContinuousPosDefLeOne G, posDefToWeakDual μ ψ hψ ∈ convexHull ℝ D_weak}
      have hA_conv : Convex ℝ A := by
        rintro ψ₁ ⟨h₁, hm₁⟩ ψ₂ ⟨h₂, hm₂⟩ a b ha hb hab
        refine ⟨convex_continuousPosDefLeOne h₁ h₂ ha hb hab, ?_⟩
        rw [posDefToWeakDual_convex_combo μ h₁ h₂ ha hb hab]
        exact (convex_convexHull ℝ D_weak) hm₁ hm₂ ha hb hab
      have hsub_A : convexHull ℝ D_fun ⊆ A :=
        convexHull_min (fun ψ hψ ↦ ⟨hD_sub hψ, subset_convexHull ℝ D_weak ⟨ψ, hψ, hD_sub hψ, rfl⟩⟩)
          hA_conv
      intro ψ hψ
      obtain ⟨_, hm⟩ := hsub_A hψ
      exact hm
    have hmem_cl : posDefToWeakDual μ (diagMatrixCoeff x.rep ξ₀)
        (mem_continuousPosDefLeOne_of_mem_normalized hφ₀_extr.1) ∈
        closure (convexHull ℝ D_weak) := by
      have hcl_conv := mem_closure_posDefToWeakDual_of_compactUniform μ hconv_sub
        (mem_continuousPosDefLeOne_of_mem_normalized hφ₀_extr.1)
        (fun K₁ hK₁ ε₁ hε₁ ↦ convexHull_approx_of_weaklyContainedSet hwc hξ₀ hK₁ hε₁)
      refine closure_mono ?_ hcl_conv
      rintro L ⟨ψ, hψ_conv, hψ_le1, rfl⟩
      exact hconv_img ψ hψ_conv
    obtain ⟨ψ, ⟨y, hyS, u, _, rfl⟩, hψ_bd⟩ :=
      purePosDef_compactUniform_of_mem_closure_convexHull μ hφ₀_extr hmem_cl hK' hδ
    exact ⟨y, hsub (hlift y.rep y.isUnitary u hψ_bd), hyS⟩

/-- Single-vector characterization of weak containment for irreducible representations on a
locally compact Hausdorff group: convex combinations are unnecessary. -/
theorem weaklyContainedSet_iff_single_of_irreducible
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hirr : IsIrreducibleUnitaryRep π)
    (hc : IsStronglyContinuousRep π) (S : Set (UnitaryDual G)) :
    WeaklyContainedSet π S ↔
      ∀ (ξ : H) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ y ∈ S, ∃ η : y.repSpace, ∀ g ∈ K,
          ‖diagMatrixCoeff π ξ g - diagMatrixCoeff y.rep η g‖ < ε := by
  constructor
  · intro h ξ K hK ε hε
    let x := UnitaryDual.mkRep π hirr hc
    have heq : IsUnitarilyEquivRep x.rep π := UnitaryDual.isUnitarilyEquivRep_mkRep π hirr hc
    have hx_cl : x ∈ @closure (UnitaryDual G) (fellTopology G) S :=
      (fellTopology_closure_iff_weaklyContainedSet S x).mpr
        ((IsUnitarilyEquivRep.weaklyContainedSet_iff heq S).mpr h)
    rcases (isUnitarilyEquivRep_iff x.rep π).mp heq with ⟨U, hU⟩
    obtain ⟨y, hyU, hyS⟩ := mem_closure_iff_nhds.mp hx_cl
      (fellBasicSet x K ε (fun _ : Fin 1 ↦ U.symm ξ)) (fellBasicSet_mem_nhds hK hε _)
    obtain ⟨η, hη⟩ := hyU 0
    refine ⟨y, hyS, η, fun g hg ↦ ?_⟩
    have hcoef : diagMatrixCoeff x.rep (U.symm ξ) g = diagMatrixCoeff π ξ g := by
      simp only [diagMatrixCoeff_apply]
      rw [← U.inner_map_map, hU g (U.symm ξ), U.apply_symm_apply]
    simpa [hcoef] using hη g hg
  · intro h ξ K hK ε hε
    obtain ⟨y, hyS, η, hη⟩ := h ξ K hK ε hε
    exact ⟨1, fun _ ↦ y, fun _ ↦ hyS, fun _ ↦ η, fun g hg ↦ by simpa using hη g hg⟩

end FellClosureSection

/-! ### Weak equivalence and $T_0$-separation of `WeakEquivDual G` -/

section WeaklyEquivAPI

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Weak equivalence $\pi \sim \sigma$ of two continuous representations: mutual weak containment
$\pi \prec \sigma$ and $\sigma \prec \pi$. -/
def WeaklyEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (π : ContRepresentation ℂ G H₁) (σ : ContRepresentation ℂ G H₂) : Prop :=
  WeaklyContained π σ ∧ WeaklyContained σ π

/-- Definitional unfolding of `WeaklyEquiv`. -/
lemma weaklyEquiv_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (π : ContRepresentation ℂ G H₁) (σ : ContRepresentation ℂ G H₂) :
    WeaklyEquiv π σ = (WeaklyContained π σ ∧ WeaklyContained σ π) := by rfl

/-- Characterization of `WeaklyEquiv`. -/
@[grind =]
theorem weaklyEquiv_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (π : ContRepresentation ℂ G H₁) (σ : ContRepresentation ℂ G H₂) :
    WeaklyEquiv π σ ↔ WeaklyContained π σ ∧ WeaklyContained σ π := by rfl

/-- Weak equivalence is reflexive. -/
theorem WeaklyEquiv.refl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) : WeaklyEquiv π π :=
  ⟨.refl π, .refl π⟩

/-- Weak equivalence is symmetric. -/
theorem WeaklyEquiv.symm {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (h : WeaklyEquiv π σ) : WeaklyEquiv σ π :=
  ⟨h.2, h.1⟩

/-- Weak equivalence is transitive. -/
theorem WeaklyEquiv.trans {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    {τ : ContRepresentation ℂ G H₃}
    (h₁ : WeaklyEquiv π σ) (h₂ : WeaklyEquiv σ τ) : WeaklyEquiv π τ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Unitarily equivalent representations are weakly equivalent. -/
theorem IsUnitarilyEquivRep.weaklyEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h : IsUnitarilyEquivRep π₁ π₂) : WeaklyEquiv π₁ π₂ :=
  ⟨weaklyContained_of_isUnitarilyEquivRep h, weaklyContained_of_isUnitarilyEquivRep h.symm⟩

end WeaklyEquivAPI

/-- Setoid on $\widehat{G}$ identifying weakly equivalent irreducible representations. -/
@[expose] def weaklyEquivDualSetoid (G : Type u) [Group G] [TopologicalSpace G] :
    Setoid (UnitaryDual G) where
  r x y := WeaklyEquiv x.rep y.rep
  iseqv := ⟨fun _ ↦ .refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The weak-equivalence quotient $\widehat{G} / {\sim}$ of the unitary dual. -/
@[expose] def WeakEquivDual (G : Type u) [Group G] [TopologicalSpace G] : Type u :=
  Quotient (weaklyEquivDualSetoid G)

/-- Definitional unfolding of `WeakEquivDual`. -/
lemma weakEquivDual_def (G : Type u) [Group G] [TopologicalSpace G] :
    WeakEquivDual G = Quotient (weaklyEquivDualSetoid G) := rfl

section WeakEquivDualAPI

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Equivalence relation characterization for `weaklyEquivDualSetoid`. -/
lemma weaklyEquivDualSetoid_rel_iff {x y : UnitaryDual G} :
    (weaklyEquivDualSetoid G).r x y ↔ WeaklyEquiv x.rep y.rep := Iff.rfl

/-- Canonical quotient topology instance on `WeakEquivDual G`. -/
instance : TopologicalSpace (WeakEquivDual G) := instTopologicalSpaceQuotient

/-- On a locally compact Hausdorff group $G$, two points of $\widehat{G}$ are topologically
inseparable in the Fell topology if and only if they are weakly equivalent. -/
theorem inseparable_fellTopology_iff_weaklyEquiv
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (x y : UnitaryDual G) :
    Inseparable x y ↔ WeaklyEquiv x.rep y.rep := by
  have hcl : Inseparable x y ↔
      x ∈ @closure (UnitaryDual G) (fellTopology G) {y} ∧
        y ∈ @closure (UnitaryDual G) (fellTopology G) {x} := by
    rw [inseparable_iff_closure_eq]
    constructor
    · intro h
      exact ⟨h ▸ subset_closure (Set.mem_singleton x),
        h.symm ▸ subset_closure (Set.mem_singleton y)⟩
    · rintro ⟨hx, hy⟩
      exact subset_antisymm
        (closure_minimal (Set.singleton_subset_iff.mpr hx) isClosed_closure)
        (closure_minimal (Set.singleton_subset_iff.mpr hy) isClosed_closure)
  rw [hcl, fellTopology_closure_iff_weaklyContainedSet,
    fellTopology_closure_iff_weaklyContainedSet,
    weaklyContainedSet_singleton_iff, weaklyContainedSet_singleton_iff,
    weaklyEquiv_iff]

/-- The weak-equivalence quotient `WeakEquivDual G` of the unitary dual of a locally compact
Hausdorff group is a $T_0$ topological space. -/
theorem t0Space_weakEquivDual
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    T0Space (WeakEquivDual G) := by
  rw [t0Space_iff_inseparable]
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦ ?_) hq
  apply Quotient.sound
  change WeaklyEquiv x.rep y.rep
  rw [← inseparable_fellTopology_iff_weaklyEquiv, inseparable_iff_forall_isOpen]
  intro U hU
  let π : UnitaryDual G → WeakEquivDual G := Quotient.mk (weaklyEquivDualSetoid G)
  have hsat : π ⁻¹' (π '' U) = U := by
    ext z
    constructor
    · rintro ⟨w, hwU, hzw⟩
      have hinsep : Inseparable w z :=
        (inseparable_fellTopology_iff_weaklyEquiv w z).mpr (Quotient.exact hzw)
      exact (inseparable_iff_forall_isOpen.mp hinsep U hU).mp hwU
    · intro hzU
      exact ⟨z, hzU, rfl⟩
  have hV_open : IsOpen (π '' U) := by
    change IsOpen (π ⁻¹' (π '' U))
    rw [hsat]; exact hU
  have hiff := inseparable_iff_forall_isOpen.mp h (π '' U) hV_open
  constructor
  · intro hxU
    have hy : π y ∈ π '' U := hiff.mp ⟨x, hxU, rfl⟩
    exact hsat ▸ hy
  · intro hyU
    have hx : π x ∈ π '' U := hiff.mpr ⟨y, hyU, rfl⟩
    exact hsat ▸ hx

end WeakEquivDualAPI

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: the unitary dual of any topological group is nonempty, inhabited by
`UnitaryDual.trivial G`. -/
theorem nonempty_unitaryDual (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Nonempty (UnitaryDual G) :=
  ⟨UnitaryDual.trivial G⟩

/-- Separation witness on $\mathbb{Z}/2\mathbb{Z}$: the trivial representation and the sign
character yield two distinct classes in $\widehat{\mathbb{Z}/2\mathbb{Z}}$ that are neither
weakly equivalent nor topologically inseparable, separated by explicit Fell basic open
neighborhoods. -/
private theorem zmodTwo_fell_separation_witness :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : IsTopologicalGroup G :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    ∃ (x₀ x₁ : UnitaryDual G),
      x₀ = UnitaryDual.trivial G ∧
      x₀ ≠ x₁ ∧
      ¬ WeaklyEquiv x₀.rep x₁.rep ∧
      (∃ U₀ ∈ fellBasisSets G, x₀ ∈ U₀ ∧ x₁ ∉ U₀) ∧
      (∃ U₁ ∈ fellBasisSets G, x₁ ∈ U₁ ∧ x₀ ∉ U₁) := by
  intro G _ _ _
  let χ : G → ℂ := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
  have hχ_mul : ∀ g h : G, χ (g * h) = χ g * χ h := fun g h ↦ by
    change (if Multiplicative.toAdd g + Multiplicative.toAdd h = 0 then (1 : ℂ) else -1) =
      (if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1) *
      (if Multiplicative.toAdd h = 0 then (1 : ℂ) else -1)
    have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hval (Multiplicative.toAdd g) with ha | ha <;>
      rcases hval (Multiplicative.toAdd h) with hb | hb <;> simp [ha, hb, h10, h11]
  have hχ_norm : ∀ g : G, ‖χ g‖ = 1 := fun g ↦ by dsimp [χ]; split_ifs <;> simp
  let ρ : ContRepresentation ℂ G ℂ := ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ χ g • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp [χ]
      map_mul' := fun g h ↦ by
        ext; change χ (g * h) * 1 = χ g * (χ h * 1); rw [hχ_mul]; ring }
  have hρ_unit : ρ.IsUnitary := ContRepresentation.isUnitary_iff_norm_map _ |>.mpr fun g z ↦ by
    change ‖χ g • z‖ = ‖z‖; rw [norm_smul, hχ_norm, one_mul]
  let x₀ : UnitaryDual G := UnitaryDual.trivial G
  let x₁ : UnitaryDual G := UnitaryDual.mkRep ρ (isIrreducibleUnitaryRep_complex hρ_unit)
    ((isStronglyContinuousRep_iff ρ).mpr fun _ ↦ continuous_of_discreteTopology)
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hχ_g₁ : χ g₁ = -1 := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [χ, g₁, h10]
  obtain ⟨U₀, hU₀⟩ := (isUnitarilyEquivRep_iff x₀.rep (ContRepresentation.trivial ℂ G ℂ)).mp
    (UnitaryDual.isUnitarilyEquivRep_trivial G)
  obtain ⟨U₁, hU₁⟩ := (isUnitarilyEquivRep_iff x₁.rep ρ).mp
    (UnitaryDual.isUnitarilyEquivRep_mkRep ρ _ _)
  have hx₀_coef : ∀ v : x₀.repSpace, diagMatrixCoeff x₀.rep v g₁ = ((‖v‖ ^ 2 : ℝ) : ℂ) :=
    fun v ↦ by
      rw [diagMatrixCoeff_apply, ← U₀.inner_map_map, hU₀ g₁ v]
      change ⟪U₀ v, U₀ v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ)
      rw [inner_self_eq_norm_sq_to_K, U₀.norm_map, Complex.ofReal_pow]
      rfl
  have hx₁_coef : ∀ v : x₁.repSpace, diagMatrixCoeff x₁.rep v g₁ = -((‖v‖ ^ 2 : ℝ) : ℂ) :=
    fun v ↦ by
      rw [diagMatrixCoeff_apply, ← U₁.inner_map_map, hU₁ g₁ v]
      change ⟪χ g₁ • U₁ v, U₁ v⟫_ℂ = -((‖v‖ ^ 2 : ℝ) : ℂ)
      rw [hχ_g₁, neg_smul, one_smul, inner_neg_left, inner_self_eq_norm_sq_to_K, U₁.norm_map,
        Complex.ofReal_pow]
      rfl
  let u₀ : x₀.repSpace := U₀.symm 1
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  let u₁ : x₁.repSpace := U₁.symm 1
  have hu₁_norm : ‖u₁‖ = 1 := by simp [u₁]
  have hnot_wc : ¬ WeaklyContained x₀.rep x₁.rep := fun h ↦ by
    obtain ⟨n, η, hη⟩ := (weaklyContained_iff x₀.rep x₁.rep).mp h u₀ {g₁} isCompact_singleton 1
      zero_lt_one
    have hlt := hη g₁ (Set.mem_singleton g₁)
    rw [hx₀_coef u₀, hu₀_norm, one_pow, Complex.ofReal_one] at hlt
    have hsum : (∑ i : Fin n, diagMatrixCoeff x₁.rep (η i) g₁) =
        -((∑ i : Fin n, ‖η i‖ ^ 2 : ℝ) : ℂ) := by
      simp [hx₁_coef, Complex.ofReal_sum]
    rw [hsum, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hlt
    have hnn : 0 ≤ ∑ i : Fin n, ‖η i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hne : x₀ ≠ x₁ := fun heq ↦ hnot_wc (heq ▸ WeaklyContained.refl x₀.rep)
  refine ⟨x₀, x₁, rfl, hne, fun hwe ↦ hnot_wc hwe.1, ?_, ?_⟩
  · refine ⟨fellBasicSet x₀ {g₁} 1 (fun _ : Fin 1 ↦ u₀),
      ⟨x₀, {g₁}, isCompact_singleton, 1, zero_lt_one, 1, fun _ ↦ u₀, rfl⟩,
      self_mem_fellBasicSet zero_lt_one _, fun hx₁ ↦ ?_⟩
    obtain ⟨η, hη⟩ := hx₁ 0
    have hlt := hη g₁ (Set.mem_singleton g₁)
    rw [hx₀_coef u₀, hu₀_norm, one_pow, Complex.ofReal_one, hx₁_coef η, sub_neg_eq_add,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hlt
    linarith [sq_nonneg ‖η‖]
  · refine ⟨fellBasicSet x₁ {g₁} 1 (fun _ : Fin 1 ↦ u₁),
      ⟨x₁, {g₁}, isCompact_singleton, 1, zero_lt_one, 1, fun _ ↦ u₁, rfl⟩,
      self_mem_fellBasicSet zero_lt_one _, fun hx₀ ↦ ?_⟩
    obtain ⟨η, hη⟩ := hx₀ 0
    have hlt := hη g₁ (Set.mem_singleton g₁)
    rw [hx₁_coef u₁, hu₁_norm, one_pow, Complex.ofReal_one, hx₀_coef η,
      show (-1 : ℂ) - ((‖η‖ ^ 2 : ℝ) : ℂ) = -(((1 + ‖η‖ ^ 2 : ℝ) : ℂ)) by push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hlt
    linarith [sq_nonneg ‖η‖]

end Witnesses

end PaperLib.RepresentationTheory.FellUnitaryDualTop
