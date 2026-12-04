module

public import PaperLib.Topology.Category.InverseLimit
public import PaperLib.Topology.FixedPoint.EquivariantRetract.CompactLieQuotient
public import PaperLib.Topology.FixedPoint.EquivariantRetract.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.CompactSequentialApprox

import PaperLib.Topology.FixedPoint.EquivariantRetract.Extension
import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Equivariant Resolutions, Alexandroff Ambient Spaces, and Associated Inverse Systems

This module establishes Morita's associated-inverse-system resolution theorems in the equivariant
homotopy category `PaperLib.CategoryTheory.EquivariantHomotopyCat` for compact topological groups:

1. **Topological and equivariant inverse sequences and the Alexandroff-tower ambient space**
   (`PaperLib.TopInverseSeq`, `PaperLib.EquivariantTopInverseSeq`,
   `PaperLib.InverseSeqAmbient`):
   Alexandroff-style ambient topology on $(\varprojlim C) \sqcup \bigsqcup_n C_n$,
   closed embedding of the limit, open stage slices, tail-absorption of open neighborhoods of the
   limit, compactness, Hausdorffness, second-countability, metrizability, and continuous
   `G`-actions.
2. **Compact inverse-limit and Lie-quotient-tower resolutions**
   (`PaperLib.CategoryTheory.IsAssociatedInverseSystem.of_compact_inverseSeq`,
   `PaperLib.CategoryTheory.IsAssociatedInverseSystem.of_lieQuotientTower`,
   `PaperLib.CategoryTheory.IsAssociatedInverseSystem.of_lieQuotientTowerBot`):
   every compact `G`-space homeomorphically presented as the inverse limit of compact `G`-ANRs
   admits an associated inverse `G`-ANR system, specializing to Lie quotient towers
   `G ⧸ N_n` converging to `G ⧸ H` or `G`.
3. **Canonical `RightShiftSpace` $G$-ANR sequence for compact metrizable $G$-spaces**
   (`PaperLib.CategoryTheory.metricShiftDiagram`, `PaperLib.CategoryTheory.metricShiftProj`,
   `PaperLib.CategoryTheory.IsAssociatedInverseSystem.of_compact_metrizable`):
   nested open `1/(n+1)`-neighborhood sequence in `PaperLib.MulAction.RightShiftSpace` (with
   `PEmpty` in the empty case) yielding an associated inverse `G`-ANR sequence for every compact
   metrizable `G`-space.
4. **Domain-authentic witnesses**
   (`PaperLib.CategoryTheory.exists_associated_isLieQuotientKernel_seq_cantorGroup`,
   `PaperLib.CategoryTheory.isAssociatedInverseSystem_circle_metricShift`):
   explicit finite-quotient `CantorGroup`-ANR sequence for `CantorGroup` and metric-shift
   `Circle`-ANR sequence for `Circle`.

## References

* S. A. Antonian and S. Mardešić, *Equivariant shape*, Fund. Math. 127 (1987), 213–224.
* K. Morita, *On shapes of topological spaces*, Fund. Math. 86 (1975), 251–259.
* S. Mardešić and J. Segal, *Shape Theory*, North-Holland, Amsterdam, 1982.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

open CategoryTheory Opposite Set Topology

universe u v w

/-! ### 1. Topological Inverse Sequences and Alexandroff-Tower Ambient Space -/

namespace PaperLib.Topology
open _root_.Topology

/-- A countable inverse sequence equipped with topologies on each level and continuous
single-step bonding maps. -/
structure TopInverseSeq : Type (u + 1) extends InverseSeq.{u} where
  /-- Topology on each level space `obj n`. -/
  top : ∀ n : ℕ, TopologicalSpace (obj n)
  /-- Continuity of each single-step bonding map `bond n`. -/
  continuousBond : ∀ n : ℕ, @Continuous _ _ (top (n + 1)) (top n) (bond n)

namespace TopInverseSeq

instance instTopologicalSpaceObj (C : TopInverseSeq.{u}) (n : ℕ) :
    TopologicalSpace (C.obj n) := C.top n

/-- Continuity of the single-step bonding map `C.bond n`. -/
@[fun_prop] theorem continuous_bond (C : TopInverseSeq.{u}) (n : ℕ) : Continuous (C.bond n) :=
  C.continuousBond n

/-- Continuity of every multi-step bonding map `C.toInverseSeq.bondingMap n m h`. -/
@[fun_prop] theorem continuous_bondingMap (C : TopInverseSeq.{u}) {n m : ℕ} (h : n ≤ m) :
    Continuous (C.toInverseSeq.bondingMap n m h) :=
  C.toInverseSeq.continuous_bondingMap C.continuous_bond h

/-- Index-shifted truncation of a topological inverse sequence at offset `p`. -/
@[expose] def truncate (C : TopInverseSeq.{u}) (p : ℕ) : TopInverseSeq.{u} where
  toInverseSeq := C.toInverseSeq.truncate p
  top k := C.top (p + k)
  continuousBond k := C.continuous_bond (p + k)

theorem truncate_toInverseSeq (C : TopInverseSeq.{u}) (p : ℕ) :
    (C.truncate p).toInverseSeq = C.toInverseSeq.truncate p := (rfl)

end TopInverseSeq

namespace InverseSeq

/-- Mixin predicate asserting that a countable inverse sequence carries equivariant bonding maps
for levelwise `G`-actions. -/
class IsEquivariant (G : Type v) [Monoid G] (C : _root_.Topology.InverseSeq.{u})
    [∀ n, MulAction G (C.obj n)] : Prop where
  /-- Every single-step bonding map commutes with the `G`-action. -/
  bond_smul : ∀ (n : ℕ) (g : G) (x : C.obj (n + 1)), C.bond n (g • x) = g • C.bond n x

theorem IsEquivariant.bondingMap_smul {G : Type v} [Monoid G] (C : _root_.Topology.InverseSeq.{u})
    [∀ n, MulAction G (C.obj n)] [IsEquivariant G C] {n m : ℕ} (h : n ≤ m) (g : G)
    (x : C.obj m) : C.bondingMap n m h (g • x) = g • C.bondingMap n m h x := by
  induction h with
  | refl => simp
  | @step l hnl ih =>
    rw [C.bondingMap_succ_right hnl, IsEquivariant.bond_smul, ih, C.bondingMap_succ_right hnl]

end InverseSeq

/-- A topological inverse sequence equipped with jointly continuous `G`-actions at every level
and `G`-equivariant bonding maps. -/
structure EquivariantTopInverseSeq (G : Type v) [Monoid G] [TopologicalSpace G] :
    Type (max u v + 1) extends TopInverseSeq.{u} where
  /-- Left `G`-action on each level space. -/
  action : ∀ n : ℕ, MulAction G (obj n)
  /-- Joint continuity of the `G`-action at each level. -/
  continuousSMul : ∀ n : ℕ, @ContinuousSMul G (obj n) (action n).toSMul _ (top n)
  /-- Equivariance of each single-step bonding map. -/
  bondSMul : ∀ (n : ℕ) (g : G) (x : obj (n + 1)),
    let _ := action n; let _ := action (n + 1); bond n (g • x) = g • bond n x

namespace EquivariantTopInverseSeq

variable {G : Type v} [Monoid G] [TopologicalSpace G]

instance instMulActionObj (C : EquivariantTopInverseSeq.{u, v} G) (n : ℕ) :
    MulAction G (C.obj n) := C.action n

instance instContinuousSMulObj (C : EquivariantTopInverseSeq.{u, v} G) (n : ℕ) :
    ContinuousSMul G (C.obj n) := C.continuousSMul n

instance instIsEquivariant (C : EquivariantTopInverseSeq.{u, v} G) :
    PaperLib.Topology.InverseSeq.IsEquivariant G C.toInverseSeq := ⟨C.bondSMul⟩

/-- Equivariance of the single-step bonding map `C.bond n`. -/
theorem bond_smul (C : EquivariantTopInverseSeq.{u, v} G) (n : ℕ) (g : G) (x : C.obj (n + 1)) :
    C.bond n (g • x) = g • C.bond n x := C.bondSMul n g x

/-- Equivariance of every multi-step bonding map `C.toInverseSeq.bondingMap n m h`. -/
theorem bondingMap_smul (C : EquivariantTopInverseSeq.{u, v} G) {n m : ℕ} (h : n ≤ m)
    (g : G) (x : C.obj m) :
    C.toInverseSeq.bondingMap n m h (g • x) = g • C.toInverseSeq.bondingMap n m h x :=
  PaperLib.Topology.InverseSeq.IsEquivariant.bondingMap_smul C.toInverseSeq h g x

/-- Bundled continuous `G`-equivariant single-step bonding map `C.obj (n + 1) → C.obj n`. -/
def equivariantBond (C : EquivariantTopInverseSeq.{u, v} G) (n : ℕ) :
    EquivariantMap G (C.obj (n + 1)) (C.obj n) :=
  ⟨⟨C.bond n, C.continuous_bond n⟩, C.bond_smul n⟩

@[simp, grind =] theorem equivariantBond_apply (C : EquivariantTopInverseSeq.{u, v} G) (n : ℕ)
    (x : C.obj (n + 1)) : C.equivariantBond n x = C.bond n x := (rfl)

/-- Bundled continuous `G`-equivariant multi-step bonding map `C.obj m → C.obj n`. -/
def equivariantBondingMap (C : EquivariantTopInverseSeq.{u, v} G) {n m : ℕ} (h : n ≤ m) :
    EquivariantMap G (C.obj m) (C.obj n) :=
  ⟨⟨C.toInverseSeq.bondingMap n m h, C.continuous_bondingMap h⟩, C.bondingMap_smul h⟩

@[simp, grind =] theorem equivariantBondingMap_apply (C : EquivariantTopInverseSeq.{u, v} G)
    {n m : ℕ} (h : n ≤ m) (x : C.obj m) :
    C.equivariantBondingMap h x = C.toInverseSeq.bondingMap n m h x := (rfl)

/-- Index-shifted truncation of an equivariant topological inverse sequence at offset `p`. -/
@[expose] def truncate (C : EquivariantTopInverseSeq.{u, v} G) (p : ℕ) :
    EquivariantTopInverseSeq.{u, v} G where
  toTopInverseSeq := C.toTopInverseSeq.truncate p
  action k := C.action (p + k)
  continuousSMul k := C.continuousSMul (p + k)
  bondSMul k := C.bondSMul (p + k)

theorem truncate_toTopInverseSeq (C : EquivariantTopInverseSeq.{u, v} G) (p : ℕ) :
    (C.truncate p).toTopInverseSeq = C.toTopInverseSeq.truncate p := (rfl)

end EquivariantTopInverseSeq

/-- The Alexandroff-tower ambient space
$M^* = (\varprojlim C) \sqcup \bigsqcup_{n \in \mathbb{N}} C_n$ associated to a topological
inverse sequence `C`. -/
inductive InverseSeqAmbient (C : TopInverseSeq.{u}) : Type u
  | limit (toLimit : InverseLimit C.toInverseSeq) : InverseSeqAmbient C
  | stage (level : ℕ) (toStage : C.obj level) : InverseSeqAmbient C

namespace InverseSeqAmbient

section Sets

private lemma limit_injective {C : TopInverseSeq.{u}} : Function.Injective (limit (C := C)) :=
  fun _ _ h ↦ limit.inj h

private lemma stage_injective {C : TopInverseSeq.{u}} (n : ℕ) :
    Function.Injective (stage (C := C) n) :=
  fun _ _ h ↦ (stage.inj h).2 |> eq_of_heq

/-- Basic tail cone above `U ⊆ C.obj n` in `InverseSeqAmbient C`, containing limit threads with
`x n ∈ U` and stage points at levels `k ≥ n` projecting into `U`. -/
def basicOpen (C : TopInverseSeq.{u}) (n : ℕ) (U : Set (C.obj n)) :
    Set (InverseSeqAmbient C) :=
  { z | match z with
    | limit x => x n ∈ U
    | stage k y => ∃ h : n ≤ k, C.toInverseSeq.bondingMap n k h y ∈ U }

theorem basicOpen_def (C : TopInverseSeq.{u}) (n : ℕ) (U : Set (C.obj n)) :
    basicOpen C n U =
      { z | match z with
        | limit x => x n ∈ U
        | stage k y => ∃ h : n ≤ k, C.toInverseSeq.bondingMap n k h y ∈ U } := (rfl)

@[simp, grind =] theorem mem_basicOpen_limit {C : TopInverseSeq.{u}} {n : ℕ}
    {U : Set (C.obj n)} {x : InverseLimit C.toInverseSeq} :
    limit x ∈ basicOpen C n U ↔ x n ∈ U := Iff.rfl

@[simp, grind =] theorem mem_basicOpen_stage {C : TopInverseSeq.{u}} {n k : ℕ}
    {U : Set (C.obj n)} {y : C.obj k} :
    stage k y ∈ basicOpen C n U ↔ ∃ h : n ≤ k, C.toInverseSeq.bondingMap n k h y ∈ U := Iff.rfl

private lemma basicOpen_mono {C : TopInverseSeq.{u}} {n : ℕ} {U V : Set (C.obj n)}
    (hUV : U ⊆ V) : basicOpen C n U ⊆ basicOpen C n V := by
  rintro (x | ⟨k, y⟩) hz; exacts [hUV hz, ⟨hz.1, hUV hz.2⟩]

private lemma basicOpen_pullback_subset {C : TopInverseSeq.{u}} {n m : ℕ} (hnm : n ≤ m)
    (U : Set (C.obj n)) :
    basicOpen C m (C.toInverseSeq.bondingMap n m hnm ⁻¹' U) ⊆ basicOpen C n U := by
  rintro (x | ⟨k, y⟩) hz
  · simpa [InverseLimit.bondingMap_proj x hnm] using hz
  · exact ⟨hnm.trans hz.1, by rw [← C.toInverseSeq.bondingMap_comp hnm hz.1 y]; exact hz.2⟩

/-- Stage-`n` slice inside `InverseSeqAmbient C` determined by `U ⊆ C.obj n`. -/
def stageSet (C : TopInverseSeq.{u}) (n : ℕ) (U : Set (C.obj n)) : Set (InverseSeqAmbient C) :=
  stage n '' U

theorem stageSet_def (C : TopInverseSeq.{u}) (n : ℕ) (U : Set (C.obj n)) :
    stageSet C n U = stage n '' U := (rfl)

@[simp] theorem notMem_stageSet_limit {C : TopInverseSeq.{u}} {n : ℕ} {U : Set (C.obj n)}
    {x : InverseLimit C.toInverseSeq} : limit x ∉ stageSet C n U := by
  rw [stageSet_def]; rintro ⟨_, _, h⟩; cases h

@[simp, grind =] theorem mem_stageSet_stage {C : TopInverseSeq.{u}} {n : ℕ} {U : Set (C.obj n)}
    {y : C.obj n} : stage n y ∈ stageSet C n U ↔ y ∈ U :=
  stageSet_def C n U ▸ (stage_injective n).mem_set_image

private lemma level_eq_of_stage_mem_stageSet {C : TopInverseSeq.{u}} {n k : ℕ}
    {U : Set (C.obj n)} {y : C.obj k} (hy : stage k y ∈ stageSet C n U) : k = n := by
  rw [stageSet_def] at hy; obtain ⟨_, _, hu⟩ := hy; exact (stage.inj hu).1.symm

end Sets

section Topology

instance instTopologicalSpace (C : TopInverseSeq.{u}) :
    TopologicalSpace (InverseSeqAmbient C) where
  IsOpen W := (∀ n : ℕ, IsOpen (stage n ⁻¹' W)) ∧
    (∀ x : InverseLimit C.toInverseSeq, limit x ∈ W →
      ∃ (n : ℕ) (U : Set (C.obj n)), IsOpen U ∧ x n ∈ U ∧ basicOpen C n U ⊆ W)
  isOpen_univ := ⟨fun _ ↦ isOpen_univ,
    fun _ _ ↦ ⟨0, Set.univ, isOpen_univ, Set.mem_univ _, Set.subset_univ _⟩⟩
  isOpen_inter s t hs ht := ⟨fun n ↦ (hs.1 n).inter (ht.1 n), fun x ⟨hxs, hxt⟩ ↦ by
    obtain ⟨n₁, U₁, hU₁, hx₁, hsub₁⟩ := hs.2 x hxs
    obtain ⟨n₂, U₂, hU₂, hx₂, hsub₂⟩ := ht.2 x hxt
    let m := max n₁ n₂
    let f₁ := C.toInverseSeq.bondingMap n₁ m (le_max_left n₁ n₂)
    let f₂ := C.toInverseSeq.bondingMap n₂ m (le_max_right n₁ n₂)
    refine ⟨m, (f₁ ⁻¹' U₁) ∩ (f₂ ⁻¹' U₂),
      (hU₁.preimage (C.continuous_bondingMap _)).inter (hU₂.preimage (C.continuous_bondingMap _)),
      ⟨by simpa [f₁, InverseLimit.bondingMap_proj x (le_max_left n₁ n₂)] using hx₁,
       by simpa [f₂, InverseLimit.bondingMap_proj x (le_max_right n₁ n₂)] using hx₂⟩,
      fun z hz ↦ ⟨hsub₁ (basicOpen_pullback_subset (le_max_left n₁ n₂) U₁
          (basicOpen_mono inter_subset_left hz)),
        hsub₂ (basicOpen_pullback_subset (le_max_right n₁ n₂) U₂
          (basicOpen_mono inter_subset_right hz))⟩⟩⟩
  isOpen_sUnion S hS := ⟨fun n ↦ Set.preimage_sUnion ▸ isOpen_biUnion fun s hs ↦ (hS s hs).1 n,
    fun x hx ↦ by
      obtain ⟨s, hsS, hxs⟩ := Set.mem_sUnion.mp hx
      obtain ⟨n, U, hU, hxU, hsub⟩ := (hS s hsS).2 x hxs
      exact ⟨n, U, hU, hxU, hsub.trans (Set.subset_sUnion_of_mem hsS)⟩⟩

@[grind =]
theorem isOpen_iff {C : TopInverseSeq.{u}} {W : Set (InverseSeqAmbient C)} :
    IsOpen W ↔ (∀ n : ℕ, IsOpen (stage n ⁻¹' W)) ∧
      (∀ x : InverseLimit C.toInverseSeq, limit x ∈ W →
        ∃ (n : ℕ) (U : Set (C.obj n)), IsOpen U ∧ x n ∈ U ∧ basicOpen C n U ⊆ W) := Iff.rfl

/-- Every basic tail cone `basicOpen C n U` over an open `U ⊆ C.obj n` is open. -/
theorem isOpen_basicOpen (C : TopInverseSeq.{u}) {n : ℕ} {U : Set (C.obj n)}
    (hU : IsOpen U) : IsOpen (basicOpen C n U) := by
  refine isOpen_iff.mpr ⟨fun k ↦ ?_, fun x hx ↦ ⟨n, U, hU, hx, Subset.rfl⟩⟩
  by_cases hnk : n ≤ k
  · convert hU.preimage (C.continuous_bondingMap hnk) using 1
    ext y; exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hnk, hy⟩⟩
  · convert isOpen_empty using 1
    exact Set.eq_empty_of_forall_notMem fun _ ⟨h, _⟩ ↦ hnk h

/-- Every stage slice `stageSet C n U` over an open `U ⊆ C.obj n` is open. -/
theorem isOpen_stageSet (C : TopInverseSeq.{u}) {n : ℕ} {U : Set (C.obj n)}
    (hU : IsOpen U) : IsOpen (stageSet C n U) := by
  refine isOpen_iff.mpr ⟨fun k ↦ ?_, fun _ hx ↦ False.elim (notMem_stageSet_limit hx)⟩
  by_cases hkn : k = n
  · subst hkn; convert hU using 1; ext y; simp
  · convert isOpen_empty using 1
    exact Set.eq_empty_of_forall_notMem fun _ hy ↦ hkn (level_eq_of_stage_mem_stageSet hy)

/-- Every stage injection `stage n : C.obj n → InverseSeqAmbient C` is an open embedding. -/
theorem isOpenEmbedding_stage (C : TopInverseSeq.{u}) (n : ℕ) :
    IsOpenEmbedding (stage (C := C) n) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_def.mpr fun _ hW ↦ (isOpen_iff.mp hW).1 n)
    (stage_injective n) (fun _ hU ↦ isOpen_stageSet C hU)

/-- The limit injection `limit : InverseLimit C.toInverseSeq → InverseSeqAmbient C` is a closed
topological embedding. -/
theorem isClosedEmbedding_limit (C : TopInverseSeq.{u}) : IsClosedEmbedding (limit (C := C)) := by
  have hcont : Continuous (limit (C := C)) := continuous_def.mpr fun W hW ↦
    isOpen_iff_forall_mem_open.mpr fun x hx ↦
      let ⟨n, U, hU, hxn, hsub⟩ := (isOpen_iff.mp hW).2 x hx
      ⟨InverseLimit.proj C.toInverseSeq n ⁻¹' U, fun _ hy ↦ hsub hy,
        hU.preimage (InverseLimit.continuous_proj n), hxn⟩
  have hind : IsInducing (limit (C := C)) := by
    rw [isInducing_iff]
    refine le_antisymm (continuous_iff_le_induced.mp hcont) fun V hV ↦ ?_
    have hloc : ∀ x : V, ∃ (N : ℕ) (U : Set (C.obj N)),
        IsOpen U ∧ x.1 N ∈ U ∧ limit ⁻¹' basicOpen C N U ⊆ V := by
      rintro ⟨x, hxV⟩
      obtain ⟨O, hO_open, hOx⟩ := isOpen_induced_iff.mp hV
      have hxO : (x.1 : ∀ n, C.obj n) ∈ O := by rw [← hOx] at hxV; exact hxV
      obtain ⟨I, U, hU, hOV⟩ := isOpen_pi_iff.mp hO_open x.1 hxO
      let N := I.sup id
      refine ⟨N, ⋂ i : I, C.toInverseSeq.bondingMap i.1 N (Finset.le_sup (f := id) i.2) ⁻¹' U i.1,
        isOpen_iInter_of_finite fun i : I ↦ (hU i.1 i.2).1.preimage (C.continuous_bondingMap _),
        Set.mem_iInter.mpr fun i ↦ by
          simpa [InverseLimit.bondingMap_proj x (Finset.le_sup (f := id) i.2)] using
            (hU i.1 i.2).2,
        fun y hy ↦ hOx ▸ show y.1 ∈ O from hOV fun i hi ↦ by
          simpa [InverseLimit.bondingMap_proj y (Finset.le_sup (f := id) hi)] using
            Set.mem_iInter.mp hy ⟨i, hi⟩⟩
    choose N U hU hxU hsub using hloc
    refine isOpen_induced_iff.mpr
      ⟨(⋃ n : ℕ, stageSet C n Set.univ) ∪ ⋃ x : V, basicOpen C (N x) (U x),
      (isOpen_iUnion fun _ ↦ isOpen_stageSet C isOpen_univ).union
        (isOpen_iUnion fun x ↦ isOpen_basicOpen C (hU x)), ?_⟩
    ext y; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion]
    exact ⟨by rintro (⟨_, hy⟩ | ⟨x, hx⟩); exacts [(notMem_stageSet_limit hy).elim, hsub x hx],
      fun hy ↦ Or.inr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩⟩
  have hcl : IsClosed (Set.range (limit (C := C))) := by
    rw [← isOpen_compl_iff]
    have heq : (Set.range (limit (C := C)))ᶜ = ⋃ n : ℕ, stageSet C n Set.univ := by
      ext (x | ⟨n, y⟩)
      · simp
      · simp only [Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_iUnion]
        exact ⟨fun _ ↦ ⟨n, mem_stageSet_stage.mpr (Set.mem_univ y)⟩, fun _ _ h ↦ by cases h⟩
    exact heq ▸ isOpen_iUnion fun _ ↦ isOpen_stageSet C isOpen_univ
  exact ⟨⟨hind, limit_injective⟩, hcl⟩

/-- **Tail-stage absorption**: in a compact Hausdorff inverse sequence, any open neighborhood of
`Set.range limit` contains every stage `stage k '' univ` for all sufficiently large `k`. -/
theorem exists_stage_subset_of_isOpen (C : TopInverseSeq.{u}) [∀ n, CompactSpace (C.obj n)]
    [∀ n, T2Space (C.obj n)] {W : Set (InverseSeqAmbient C)} (hW : IsOpen W)
    (hlim : Set.range (limit (C := C)) ⊆ W) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ y : C.obj k, stage k y ∈ W := by
  by_cases hemp : ∃ k₀ : ℕ, IsEmpty (C.obj k₀)
  · obtain ⟨k₀, hk₀⟩ := hemp
    exact ⟨k₀, fun k hkm y ↦ False.elim (hk₀.false (C.toInverseSeq.bondingMap k₀ k hkm y))⟩
  · push Not at hemp
    have _ : ∀ n, Nonempty (C.obj n) := hemp
    have _ : CompactSpace (InverseLimit C.toInverseSeq) :=
      InverseLimit.compactSpace_of_compact_t2 C.continuous_bond
    choose n U hU hxU hUW using fun x ↦ (isOpen_iff.mp hW).2 x (hlim ⟨x, rfl⟩)
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun x ↦ limit ⁻¹' basicOpen C (n x) (U x))
      (fun x ↦ (isOpen_basicOpen C (hU x)).preimage (isClosedEmbedding_limit C).continuous)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
    let N := s.sup n
    let O : Set (InverseSeqAmbient C) := ⋃ x ∈ s, basicOpen C (n x) (U x)
    have hO_open : IsOpen O := isOpen_biUnion fun x _ ↦ isOpen_basicOpen C (hU x)
    have hO_sub : O ⊆ W := Set.iUnion₂_subset fun x _ ↦ hUW x
    by_contra! hnot
    let F : ∀ m : ℕ, Set (C.obj (N + m)) :=
      fun m ↦ { y : C.obj (N + m) | stage (C := C) (N + m) y ∉ O }
    have hF_bond : ∀ m (y : F (m + 1)), C.bond (N + m) y.1 ∈ F m := fun m y hy ↦ by
      obtain ⟨x, hxs, hnk, hyx⟩ := Set.mem_iUnion₂.mp hy
      apply y.2; refine Set.mem_biUnion hxs ⟨Nat.le_succ_of_le hnk, ?_⟩
      change C.toInverseSeq.bondingMap (n x) ((N + m) + 1) (Nat.le_succ_of_le hnk) y.1 ∈ U x
      rw [C.toInverseSeq.bondingMap_succ_right hnk]; exact hyx
    have hF_ne : ∀ m : ℕ, Nonempty (F m) := fun m ↦ by
      obtain ⟨k, hmk, z, hzW⟩ := hnot (N + m)
      refine ⟨⟨C.toInverseSeq.bondingMap (N + m) k hmk z, fun hy ↦ hzW (hO_sub ?_)⟩⟩
      obtain ⟨x, hxs, hnx, hyx⟩ := Set.mem_iUnion₂.mp hy
      exact Set.mem_biUnion hxs ⟨hnx.trans hmk, by
        rwa [← C.toInverseSeq.bondingMap_comp hnx hmk z]⟩
    let D : InverseSeq.{u} :=
      { obj := fun m ↦ F m, bond := fun m y ↦ ⟨C.bond (N + m) y.1, hF_bond m y⟩ }
    have _ : ∀ m, CompactSpace (D.obj m) := fun m ↦ isCompact_iff_compactSpace.mp
      (hO_open.preimage (isOpenEmbedding_stage C (N + m)).continuous).isClosed_compl.isCompact
    obtain ⟨t⟩ := InverseLimit.nonempty_of_compact_t2 (C := D)
      fun m ↦ ((C.continuous_bond (N + m)).comp continuous_subtype_val).subtype_mk _
    let zfun : ∀ k : ℕ, C.obj k :=
      fun k ↦ C.toInverseSeq.bondingMap k (N + k) (Nat.le_add_left k N) (t k).1
    let z : InverseLimit C.toInverseSeq := ⟨zfun, fun k ↦ by
      change C.bond k (C.toInverseSeq.bondingMap (k + 1) (N + k + 1) (by omega) (t (k + 1)).1) = _
      rw [C.toInverseSeq.bondingMap_succ_left (by omega : k + 1 ≤ N + k + 1),
        C.toInverseSeq.bondingMap_succ_right (Nat.le_add_left k N)]
      exact congrArg (C.toInverseSeq.bondingMap k (N + k) (Nat.le_add_left k N))
        (congrArg Subtype.val (t.bond_proj k))⟩
    have hD_proj : ∀ m (w : D.obj m), (D.bondingMap 0 m (Nat.zero_le m) w).1 =
        C.toInverseSeq.bondingMap N (N + m) (Nat.le_add_right N m) w.1 := by
      intro m w; induction m with
      | zero => simp [D]
      | succ m ih =>
        rw [D.bondingMap_succ_right (Nat.zero_le m), ih]
        exact (C.toInverseSeq.bondingMap_succ_right (Nat.le_add_right N m) w.1).symm
    have hzN : z N = (t 0).1 := by
      have hproj := congrArg Subtype.val (InverseLimit.bondingMap_proj t (Nat.zero_le N))
      rwa [hD_proj N (t N)] at hproj
    obtain ⟨x, hxs, hxmem⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
    apply (t 0).2; refine Set.mem_biUnion hxs ⟨Finset.le_sup hxs, ?_⟩
    have hzx : C.toInverseSeq.bondingMap (n x) N (Finset.le_sup hxs) (t 0).1 = z (n x) := by
      rw [← hzN]; exact InverseLimit.bondingMap_proj z (Finset.le_sup hxs)
    change C.toInverseSeq.bondingMap (n x) N (Finset.le_sup hxs) (t 0).1 ∈ U x; rwa [hzx]

/-- Compactness of `InverseSeqAmbient C` when all level spaces are compact Hausdorff. -/
instance instCompactSpace (C : TopInverseSeq.{u}) [∀ n, CompactSpace (C.obj n)]
    [∀ n, T2Space (C.obj n)] : CompactSpace (InverseSeqAmbient C) := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have _ : CompactSpace (InverseLimit C.toInverseSeq) :=
    InverseLimit.compactSpace_of_compact_t2 C.continuous_bond
  obtain ⟨s, hs⟩ := (isCompact_range (isClosedEmbedding_limit C).continuous).elim_finite_subcover
    U hU fun z _ ↦ hcov (Set.mem_univ z)
  have hW_lim : Set.range (limit (C := C)) ⊆ ⋃ i ∈ s, U i := fun z hz ↦
    let ⟨i, his, hzi⟩ := Set.mem_iUnion₂.mp (hs hz); Set.mem_biUnion his hzi
  obtain ⟨K, hK⟩ := exists_stage_subset_of_isOpen C (isOpen_biUnion fun i _ ↦ hU i) hW_lim
  choose t ht using fun k : ℕ ↦
    (isCompact_range (isOpenEmbedding_stage C k).continuous).elim_finite_subcover
      U hU fun z _ ↦ hcov (Set.mem_univ z)
  classical
  refine ⟨s ∪ (Finset.range K).biUnion t, fun z _ ↦ ?_⟩
  rcases z with x | ⟨k, y⟩
  · obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hW_lim ⟨x, rfl⟩)
    exact Set.mem_biUnion (Finset.mem_union_left _ his) hxi
  · by_cases hk : k < K
    · obtain ⟨i, hit, hyi⟩ := Set.mem_iUnion₂.mp (ht k ⟨y, rfl⟩)
      exact Set.mem_biUnion (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, hit⟩)) hyi
    · obtain ⟨i, his, hyi⟩ := Set.mem_iUnion₂.mp (hK k (Nat.le_of_not_lt hk) y)
      exact Set.mem_biUnion (Finset.mem_union_left _ his) hyi

private lemma disjoint_limit_stage {C : TopInverseSeq.{u}} (k : ℕ) :
    Disjoint (basicOpen C (k + 1) Set.univ) (stageSet C k Set.univ) :=
  Set.disjoint_left.mpr <| by
    rintro (_ | ⟨m, z⟩) h₁ h₂
    · exact notMem_stageSet_limit h₂
    · obtain rfl := level_eq_of_stage_mem_stageSet h₂; exact Nat.not_succ_le_self _ h₁.1

/-- Hausdorff separation on `InverseSeqAmbient C` when all level spaces are Hausdorff. -/
instance instT2Space (C : TopInverseSeq.{u}) [∀ n, T2Space (C.obj n)] :
    T2Space (InverseSeqAmbient C) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  rcases z₁ with x₁ | ⟨k₁, y₁⟩ <;> rcases z₂ with x₂ | ⟨k₂, y₂⟩
  · obtain ⟨n, hxn⟩ : ∃ n, x₁ n ≠ x₂ n := by
      by_contra! hall; exact hne (congrArg limit (InverseLimit.ext hall))
    obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation hxn
    refine ⟨basicOpen C n U₁, basicOpen C n U₂, isOpen_basicOpen C hU₁, isOpen_basicOpen C hU₂,
      hx₁, hx₂, Set.disjoint_left.mpr ?_⟩
    rintro (y | ⟨k, y⟩) hy₁ hy₂
    exacts [Set.disjoint_left.mp hdisj hy₁ hy₂, Set.disjoint_left.mp hdisj hy₁.2 hy₂.2]
  · exact ⟨basicOpen C (k₂ + 1) Set.univ, stageSet C k₂ Set.univ, isOpen_basicOpen C isOpen_univ,
      isOpen_stageSet C isOpen_univ, Set.mem_univ (x₁ (k₂ + 1)),
      mem_stageSet_stage.mpr (Set.mem_univ _), disjoint_limit_stage k₂⟩
  · exact ⟨stageSet C k₁ Set.univ, basicOpen C (k₁ + 1) Set.univ, isOpen_stageSet C isOpen_univ,
      isOpen_basicOpen C isOpen_univ, mem_stageSet_stage.mpr (Set.mem_univ _),
      Set.mem_univ (x₂ (k₁ + 1)), (disjoint_limit_stage k₁).symm⟩
  · by_cases hk : k₁ = k₂
    · subst hk
      obtain ⟨U₁, U₂, hU₁, hU₂, hy₁, hy₂, hdisj⟩ :=
        t2_separation fun h ↦ hne (congrArg (stage k₁) h)
      refine ⟨stageSet C k₁ U₁, stageSet C k₁ U₂, isOpen_stageSet C hU₁, isOpen_stageSet C hU₂,
        mem_stageSet_stage.mpr hy₁, mem_stageSet_stage.mpr hy₂, Set.disjoint_left.mpr ?_⟩
      rintro (_ | ⟨_, _⟩) h₁ h₂
      · exact notMem_stageSet_limit h₁
      · obtain rfl := level_eq_of_stage_mem_stageSet h₁
        exact Set.disjoint_left.mp hdisj (mem_stageSet_stage.mp h₁) (mem_stageSet_stage.mp h₂)
    · refine ⟨stageSet C k₁ Set.univ, stageSet C k₂ Set.univ, isOpen_stageSet C isOpen_univ,
        isOpen_stageSet C isOpen_univ, mem_stageSet_stage.mpr (Set.mem_univ _),
        mem_stageSet_stage.mpr (Set.mem_univ _), Set.disjoint_left.mpr ?_⟩
      rintro (_ | ⟨_, _⟩) h₁ h₂
      · exact notMem_stageSet_limit h₁
      · exact hk ((level_eq_of_stage_mem_stageSet h₁).symm.trans
          (level_eq_of_stage_mem_stageSet h₂))

/-- Second-countability of `InverseSeqAmbient C` when all level spaces are second-countable. -/
instance instSecondCountableTopology (C : TopInverseSeq.{u})
    [∀ n, SecondCountableTopology (C.obj n)] : SecondCountableTopology (InverseSeqAmbient C) := by
  choose B hB_cnt _ hB_basis using fun n : ℕ ↦ TopologicalSpace.exists_countable_basis (C.obj n)
  let ℬ : Set (Set (InverseSeqAmbient C)) :=
    (⋃ n : ℕ, stageSet C n '' B n) ∪ (⋃ n : ℕ, basicOpen C n '' B n)
  have hℬ_top : TopologicalSpace.IsTopologicalBasis ℬ :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro V (⟨_, ⟨n, rfl⟩, U, hUB, rfl⟩ | ⟨_, ⟨n, rfl⟩, U, hUB, rfl⟩)
          exacts [isOpen_stageSet C ((hB_basis n).isOpen hUB),
            isOpen_basicOpen C ((hB_basis n).isOpen hUB)])
      fun z W hzW hW ↦ by
        rcases z with x | ⟨n, y⟩
        · obtain ⟨n, U₀, hU₀, hxU₀, hsub⟩ := (isOpen_iff.mp hW).2 x hzW
          obtain ⟨U, hUB, hxU, hUU₀⟩ := (hB_basis n).exists_subset_of_mem_open hxU₀ hU₀
          exact ⟨basicOpen C n U, Or.inr (Set.mem_iUnion.mpr ⟨n, U, hUB, rfl⟩), hxU,
            (basicOpen_mono hUU₀).trans hsub⟩
        · obtain ⟨U, hUB, hyU, hsub⟩ :=
            (hB_basis n).exists_subset_of_mem_open hzW ((isOpen_iff.mp hW).1 n)
          exact ⟨stageSet C n U, Or.inl (Set.mem_iUnion.mpr ⟨n, U, hUB, rfl⟩),
            mem_stageSet_stage.mpr hyU, by rintro _ ⟨u, hu, rfl⟩; exact hsub hu⟩
  exact ⟨⟨ℬ, (countable_iUnion fun n ↦ (hB_cnt n).image _).union
    (countable_iUnion fun n ↦ (hB_cnt n).image _), hℬ_top.eq_generateFrom⟩⟩

/-- Metrizability of `InverseSeqAmbient C` when every level space is compact, Hausdorff, and
second-countable. -/
theorem metrizableSpace (C : TopInverseSeq.{u}) [∀ n, CompactSpace (C.obj n)]
    [∀ n, T2Space (C.obj n)] [∀ n, SecondCountableTopology (C.obj n)] :
    TopologicalSpace.MetrizableSpace (InverseSeqAmbient C) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable (InverseSeqAmbient C)

end Topology

section Action
open PaperLib.Topology.InverseSeq (IsEquivariant)

instance instMulAction {G : Type v} [Monoid G] (C : TopInverseSeq.{u})
    [∀ n, MulAction G (C.obj n)] [IsEquivariant G C.toInverseSeq] :
    MulAction G (InverseSeqAmbient C) where
  smul g
    | limit x => limit ⟨fun n ↦ g • x n, fun n ↦ by
        rw [IsEquivariant.bond_smul, x.bond_proj n]⟩
    | stage n y => stage n (g • y)
  one_smul
    | limit x => congrArg limit (InverseLimit.ext fun n ↦ one_smul G (x n))
    | stage n y => congrArg (stage n) (one_smul G y)
  mul_smul g₁ g₂
    | limit x => congrArg limit (InverseLimit.ext fun n ↦ mul_smul g₁ g₂ (x n))
    | stage n y => congrArg (stage n) (mul_smul g₁ g₂ y)

@[simp, grind =]
theorem smul_limit {G : Type v} [Monoid G] {C : TopInverseSeq.{u}}
    [∀ n, MulAction G (C.obj n)] [IsEquivariant G C.toInverseSeq] (g : G)
    (x : InverseLimit C.toInverseSeq) :
    g • limit x = limit ⟨fun n ↦ g • x n, fun n ↦ by
      rw [IsEquivariant.bond_smul, x.bond_proj n]⟩ := (rfl)

@[simp, grind =]
theorem smul_stage {G : Type v} [Monoid G] {C : TopInverseSeq.{u}}
    [∀ n, MulAction G (C.obj n)] [IsEquivariant G C.toInverseSeq] (g : G) (n : ℕ)
    (y : C.obj n) : g • stage (C := C) n y = stage n (g • y) := (rfl)

instance instContinuousSMul {G : Type v} [Monoid G] [TopologicalSpace G]
    (C : TopInverseSeq.{u}) [∀ n, MulAction G (C.obj n)] [∀ n, ContinuousSMul G (C.obj n)]
    [IsEquivariant G C.toInverseSeq] : ContinuousSMul G (InverseSeqAmbient C) where
  continuous_smul := by
    rw [continuous_def]; intro W hW; rw [isOpen_prod_iff]; rintro g₀ (x₀ | ⟨n, y₀⟩) hmem
    · obtain ⟨n, U, hU, hxn, hsub⟩ := (isOpen_iff.mp hW).2 _ hmem
      obtain ⟨V_G, V_n, hVG, hVn, hg₀, _, hprod⟩ := isOpen_prod_iff.mp
        (hU.preimage (continuous_smul : Continuous fun p : G × C.obj n ↦ p.1 • p.2))
        g₀ (x₀ n) hxn
      refine ⟨V_G, basicOpen C n V_n, hVG, isOpen_basicOpen C hVn, hg₀, ‹_›, ?_⟩
      rintro ⟨g, (x | ⟨k, y⟩)⟩ ⟨hg, hz⟩
      · exact hsub (@hprod (g, x n) ⟨hg, hz⟩)
      · refine hsub ⟨hz.1, ?_⟩
        rw [IsEquivariant.bondingMap_smul (G := G) C.toInverseSeq hz.1 g y]
        exact @hprod (g, C.toInverseSeq.bondingMap n k hz.1 y) ⟨hg, hz.2⟩
    · obtain ⟨V_G, V_n, hVG, hVn, hg₀, hy₀, hprod⟩ := isOpen_prod_iff.mp
        (((isOpen_iff.mp hW).1 n).preimage
          (continuous_smul : Continuous fun p : G × C.obj n ↦ p.1 • p.2)) g₀ y₀ hmem
      refine ⟨V_G, stageSet C n V_n, hVG, isOpen_stageSet C hVn, hg₀,
        mem_stageSet_stage.mpr hy₀, ?_⟩
      rintro ⟨g, _⟩ ⟨hg, y, hy, rfl⟩; exact @hprod (g, y) ⟨hg, hy⟩

/-- The closed `G`-invariant limit subspace `Set.range limit ⊆ InverseSeqAmbient C`. -/
def limitSubMulAction (G : Type v) [Monoid G] (C : TopInverseSeq.{u})
    [∀ n, MulAction G (C.obj n)] [IsEquivariant G C.toInverseSeq] :
    SubMulAction G (InverseSeqAmbient C) where
  carrier := Set.range (limit (C := C))
  smul_mem' _ _ := by rintro ⟨_, rfl⟩; exact ⟨_, rfl⟩

@[simp, grind =]
theorem mem_limitSubMulAction_iff {G : Type v} [Monoid G] (C : TopInverseSeq.{u})
    [∀ n, MulAction G (C.obj n)] [IsEquivariant G C.toInverseSeq] (z : InverseSeqAmbient C) :
    z ∈ limitSubMulAction G C ↔ z ∈ Set.range (limit (C := C)) := Iff.rfl

/-- The equivariant stage inclusion `C.obj n → InverseSeqAmbient C`. -/
def equivariantStage (G : Type v) [Monoid G] (C : TopInverseSeq.{u})
    [∀ n, MulAction G (C.obj n)] [IsEquivariant G C.toInverseSeq] (n : ℕ) :
    EquivariantMap G (C.obj n) (InverseSeqAmbient C) where
  toContinuousMap := ⟨stage n, (isOpenEmbedding_stage C n).continuous⟩
  map_smul' _ _ := rfl

@[simp, grind =]
theorem equivariantStage_apply (G : Type v) [Monoid G] (C : TopInverseSeq.{u})
    [∀ n, MulAction G (C.obj n)] [IsEquivariant G C.toInverseSeq] (n : ℕ) (y : C.obj n) :
    equivariantStage G C n y = stage n y := (rfl)

end Action

end InverseSeqAmbient

namespace EquivariantTopInverseSeq

/-- The cofiltered diagram `ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G` associated to
an equivariant topological inverse sequence `C` of `G`-ANR spaces. -/
@[expose] def diagram {G : Type v} [Group G] [TopologicalSpace G]
    (C : EquivariantTopInverseSeq.{max u v, v} G)
    (hANR : ∀ n : ℕ, PaperLib.TopologicalSpace.IsEquivariantANR G (C.obj n)) :
    ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G where
  obj k := ⟨⟨PaperLib.MulAction.TopGSpace.of G (C.obj k.unop)⟩, hANR k.unop⟩
  map {i j} φ := ObjectProperty.homMk
    (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
      (C.equivariantBondingMap (leOfHom φ.unop)))
  map_id i := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.id_hom]
    have heq : C.equivariantBondingMap (le_refl i.unop) = EquivariantMap.id G (C.obj i.unop) := by
      ext x; simp
    change PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
      (X := ⟨PaperLib.MulAction.TopGSpace.of G (C.obj i.unop)⟩)
      (Y := ⟨PaperLib.MulAction.TopGSpace.of G (C.obj i.unop)⟩)
      (C.equivariantBondingMap (le_refl i.unop)) = _
    rw [heq, PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_id]
  map_comp {i j k} φ ψ := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom]
    rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp
      (X := ⟨PaperLib.MulAction.TopGSpace.of G (C.obj i.unop)⟩)
      (Y := ⟨PaperLib.MulAction.TopGSpace.of G (C.obj j.unop)⟩)
      (Z := ⟨PaperLib.MulAction.TopGSpace.of G (C.obj k.unop)⟩)]
    congr 1; ext x; simp

@[simp, grind =]
theorem diagram_obj {G : Type v} [Group G] [TopologicalSpace G]
    (C : EquivariantTopInverseSeq.{max u v, v} G)
    (hANR : ∀ n : ℕ, PaperLib.TopologicalSpace.IsEquivariantANR G (C.obj n)) (k : ℕᵒᵖ) :
    (C.diagram hANR).obj k =
      ⟨⟨PaperLib.MulAction.TopGSpace.of G (C.obj k.unop)⟩, hANR k.unop⟩ := (rfl)

@[simp, grind =]
theorem diagram_map {G : Type v} [Group G] [TopologicalSpace G]
    (C : EquivariantTopInverseSeq.{max u v, v} G)
    (hANR : ∀ n : ℕ, PaperLib.TopologicalSpace.IsEquivariantANR G (C.obj n))
    {i j : ℕᵒᵖ} (φ : i ⟶ j) :
    (C.diagram hANR).map φ =
      ObjectProperty.homMk
        (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
          (C.equivariantBondingMap (leOfHom φ.unop))) := (rfl)

end EquivariantTopInverseSeq

end PaperLib.Topology

open PaperLib.Topology (TopInverseSeq EquivariantTopInverseSeq InverseSeqAmbient)

private lemma homMk_comp_eq_of_equivariantHomotopic {G : Type v} [Group G] [TopologicalSpace G]
    {X Y Z : PaperLib.MulAction.TopGSpace.{max u v, v} G}
    (f : EquivariantMap G X Y) (g₀ g₁ : EquivariantMap G Y Z)
    (h : EquivariantHomotopic (g₀.comp f) (g₁.comp f)) :
    PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f ≫
        PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨Y⟩) (Y := ⟨Z⟩) g₀ =
      PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f ≫
        PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨Y⟩) (Y := ⟨Z⟩) g₁ := by
  rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp,
    ← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp,
    PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_eq_iff]
  exact h

private lemma equivariantHomotopic_comp_of_homMk_eq {G : Type v} [Group G] [TopologicalSpace G]
    {X Y Z : PaperLib.MulAction.TopGSpace.{max u v, v} G}
    (f : EquivariantMap G X Y) (g₀ g₁ : EquivariantMap G Y Z)
    (h : PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f ≫
        PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨Y⟩) (Y := ⟨Z⟩) g₀ =
      PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f ≫
        PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨Y⟩) (Y := ⟨Z⟩) g₁) :
    EquivariantHomotopic (g₀.comp f) (g₁.comp f) := by
  rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp,
    ← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp,
    PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_eq_iff] at h
  exact h

/-! ### 2. Morita's Compact Inverse-Limit Theorem and Lie Quotient Towers -/

section MoritaResolutions

private structure RightShiftModel (G : Type v) (Y : Type (max u v))
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] where
  carrier : Type (max u v)
  normed : NormedAddCommGroup carrier
  normedSpace : NormedSpace ℝ carrier
  distrib : DistribMulAction G carrier
  comm : SMulCommClass G ℝ carrier
  isom : IsIsometricSMul G carrier
  cont : ContinuousSMul G carrier
  embed : EquivariantMap G Y carrier
  isClosedEmbedding : IsClosedEmbedding embed
  isEquivariantAR : PaperLib.TopologicalSpace.IsEquivariantAR G carrier

private noncomputable def RightShiftModel.of (G : Type v) {Y : Type (max u v)}
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] (y₀ : Y) : RightShiftModel.{u, v} G Y :=
  let mY₀ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let mY : MetricSpace Y := @PaperLib.MulAction.supDistMetricSpace G Y _ _ _ mY₀ _ ‹_›
  let mFB : MetricSpace (PaperLib.TopologicalSpace.FixedBasepoint Y) :=
    @PaperLib.TopologicalSpace.FixedBasepoint.orbitMetricSpace Y mY G _ _ _ _ ‹_› y₀
  have hOfIso :=
    @PaperLib.TopologicalSpace.FixedBasepoint.isometry_of_orbitMetricSpace Y mY G _ _ _ _ ‹_› y₀
  have hOfCont :=
    @Isometry.continuous _ _ mY.toPseudoEMetricSpace mFB.toPseudoEMetricSpace _ hOfIso
  let E := PaperLib.MulAction.RightShiftSpace G
    (OptimalTransport.ZeroMassSignedMeasure (PaperLib.TopologicalSpace.FixedBasepoint Y))
  let emb : Y → E := @PaperLib.MulAction.RightShiftSpace.embed G Y _ _ mY _ ‹_› mFB hOfCont
  have hemb_cl : IsClosedEmbedding emb :=
    @PaperLib.MulAction.RightShiftSpace.isClosedEmbedding_embed G Y _ _ _ mY _ ‹_›
      (@PaperLib.MulAction.isIsometricSMul_supDist G Y _ _ _ mY₀.toPseudoMetricSpace _ ‹_›)
      mFB hOfIso
      (@PaperLib.TopologicalSpace.FixedBasepoint.isClosed_range_of_orbitMetricSpace
        Y mY G _ _ _ _ ‹_› y₀)
  { carrier := E, normed := inferInstance, normedSpace := inferInstance, distrib := inferInstance,
    comm := inferInstance, isom := inferInstance, cont := inferInstance,
    embed := ⟨⟨emb, hemb_cl.continuous⟩,
      @PaperLib.MulAction.RightShiftSpace.embed_smul G Y _ _ _ mY _ ‹_› mFB hOfCont⟩,
    isClosedEmbedding := hemb_cl,
    isEquivariantAR := PaperLib.TopologicalSpace.isEquivariantAR_rightShiftSpace }

private def glueTruncateMap {G : Type v} [Monoid G] [TopologicalSpace G]
    (C : EquivariantTopInverseSeq.{u, v} G) (k : ℕ)
    {Q : Type w} [TopologicalSpace Q] [MulAction G Q] (α : EquivariantMap G (C.obj k) Q) :
    EquivariantMap G (InverseSeqAmbient (C.truncate k).toTopInverseSeq) Q where
  toContinuousMap :=
    { toFun := fun
        | .limit y => α (y 0)
        | .stage m z => α (C.toInverseSeq.bondingMap k (k + m) (Nat.le_add_right k m) z)
      continuous_toFun := continuous_def.mpr fun W hW ↦
        InverseSeqAmbient.isOpen_iff.mpr
          ⟨fun m ↦ hW.preimage
            (α.continuous.comp (C.continuous_bondingMap (Nat.le_add_right k m))),
          fun _ hy ↦ ⟨0, α ⁻¹' W, hW.preimage α.continuous, hy, by
            rintro (z | ⟨m, w⟩) hz
            · exact hz
            · obtain ⟨hm, hw⟩ := hz
              have htr := C.toInverseSeq.truncate_bondingMap k hm w
              change α (C.toInverseSeq.bondingMap k (k + m) (Nat.le_add_right k m) w) ∈ W
              have h0 : C.toInverseSeq.bondingMap (k + 0) (k + m) (Nat.add_le_add_left hm k) w =
                  C.toInverseSeq.bondingMap k (k + m) (Nat.le_add_right k m) w := rfl
              rw [← h0, ← htr]; exact hw⟩⟩ }
  map_smul' g := by
    rintro (y | ⟨m, z⟩)
    · exact α.map_smul g (y 0)
    · exact (congrArg α (C.bondingMap_smul (Nat.le_add_right k m) g z)).trans (α.map_smul g _)

private def truncateLift {C : TopInverseSeq.{u}} (k : ℕ)
    (y : Topology.InverseLimit (C.truncate k).toInverseSeq) :
    Topology.InverseLimit C.toInverseSeq :=
  ⟨fun n ↦ C.toInverseSeq.bondingMap n (k + n) (Nat.le_add_left n k) (y n), fun n ↦ by
    calc C.bond n (C.toInverseSeq.bondingMap (n + 1) (k + (n + 1)) _ (y (n + 1)))
        = C.toInverseSeq.bondingMap n ((k + n) + 1) (by omega) (y (n + 1)) :=
          C.toInverseSeq.bondingMap_succ_left (by omega) (y (n + 1))
      _ = C.toInverseSeq.bondingMap n (k + n) (Nat.le_add_left n k)
            (C.bond (k + n) (y (n + 1))) :=
          C.toInverseSeq.bondingMap_succ_right (Nat.le_add_left n k) (y (n + 1))
      _ = C.toInverseSeq.bondingMap n (k + n) (Nat.le_add_left n k) (y n) :=
          congrArg _ (y.bond_proj n)⟩

private lemma truncateLift_k {C : TopInverseSeq.{u}} (k : ℕ)
    (y : Topology.InverseLimit (C.truncate k).toInverseSeq) : truncateLift k y k = y 0 := by
  change C.toInverseSeq.bondingMap (k + 0) (k + k) (Nat.add_le_add_left (Nat.zero_le k) k) (y k) =
    y 0
  rw [← C.toInverseSeq.truncate_bondingMap k (Nat.zero_le k) (y k)]
  exact Topology.InverseLimit.bondingMap_proj y (Nat.zero_le k)

private noncomputable def limitHomeo (C : TopInverseSeq.{u}) :
    Topology.InverseLimit C.toInverseSeq ≃ₜ
      ↥(Set.range (InverseSeqAmbient.limit (C := C))) :=
  (InverseSeqAmbient.isClosedEmbedding_limit C).isEmbedding.toHomeomorph

private noncomputable def extendTruncateLimit {G : Type v} [Monoid G] [TopologicalSpace G]
    (C : EquivariantTopInverseSeq.{u, v} G) (k : ℕ) :
    EquivariantMap G
      (InverseSeqAmbient.limitSubMulAction G (C.truncate k).toTopInverseSeq)
      (InverseSeqAmbient.limitSubMulAction G C.toTopInverseSeq) :=
  let hA' := limitHomeo (C.truncate k).toTopInverseSeq
  have hext_cont : Continuous (truncateLift (C := C.toTopInverseSeq) k) :=
    Topology.InverseLimit.continuous_lift _ (fun n y ↦ (truncateLift k y).bond_proj n)
      fun n ↦ (C.continuous_bondingMap (Nat.le_add_left n k)).comp
        (Topology.InverseLimit.continuous_proj n)
  { toContinuousMap :=
      { toFun := fun a ↦
          ⟨InverseSeqAmbient.limit (truncateLift k (hA'.symm a)), ⟨_, rfl⟩⟩
        continuous_toFun := ((InverseSeqAmbient.isClosedEmbedding_limit
          C.toTopInverseSeq).continuous.comp (hext_cont.comp hA'.symm.continuous)).subtype_mk _ }
    map_smul' := fun g a ↦ Subtype.ext <| by
      let y := hA'.symm a
      let gy : Topology.InverseLimit (C.truncate k).toInverseSeq :=
        ⟨fun m ↦ g • y m, fun m ↦ by
          rw [PaperLib.Topology.InverseSeq.IsEquivariant.bond_smul, y.bond_proj m]⟩
      have hsymm : hA'.symm (g • a) = gy := by
        rw [show g • a = hA' gy from Subtype.ext (by
          change g • a.1 = InverseSeqAmbient.limit gy
          rw [show a = hA' y from (hA'.apply_symm_apply a).symm]; rfl), hA'.symm_apply_apply]
      change InverseSeqAmbient.limit (truncateLift k (hA'.symm (g • a))) =
        g • InverseSeqAmbient.limit (truncateLift k y)
      rw [hsymm, InverseSeqAmbient.smul_limit]
      congr 1; apply Topology.InverseLimit.ext; intro n
      exact C.bondingMap_smul (Nat.le_add_left n k) g (y n) }

private lemma extendTruncateLimit_limit {G : Type v} [Monoid G] [TopologicalSpace G]
    (C : EquivariantTopInverseSeq.{u, v} G) (k : ℕ)
    (y : Topology.InverseLimit (C.truncate k).toInverseSeq) :
    (extendTruncateLimit C k ⟨InverseSeqAmbient.limit y, ⟨y, rfl⟩⟩).1 =
      InverseSeqAmbient.limit (truncateLift k y) := by
  change InverseSeqAmbient.limit (truncateLift k
    ((limitHomeo (C.truncate k).toTopInverseSeq).symm
      (limitHomeo (C.truncate k).toTopInverseSeq y))) = _
  rw [(limitHomeo (C.truncate k).toTopInverseSeq).symm_apply_apply]

private lemma compactInverseSeq_factor {G : Type v} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G]
    (C : EquivariantTopInverseSeq.{max u v, v} G) [∀ n, CompactSpace (C.obj n)]
    (hANR : ∀ n : ℕ, PaperLib.TopologicalSpace.IsEquivariantANR G (C.obj n))
    {X : Type (max u v)} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (p : ∀ n : ℕ, EquivariantMap G X (C.obj n))
    (ℓ : X → Topology.InverseLimit C.toInverseSeq)
    (hℓ : ∀ n x, ℓ x n = p n x) (hℓ_bij : Function.Bijective ℓ)
    (e : EquivariantHomeomorph G X
      (InverseSeqAmbient.limitSubMulAction G C.toTopInverseSeq))
    (he : ∀ x, (e x).1 = InverseSeqAmbient.limit (ℓ x))
    (Q : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)
    (f : EquivariantMap G X Q.obj.toTopGSpace) :
    ∃ (k : ℕ) (fk : EquivariantMap G (C.obj k) Q.obj.toTopGSpace),
      PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
            (X := ⟨PaperLib.MulAction.TopGSpace.of G X⟩)
            (Y := ⟨PaperLib.MulAction.TopGSpace.of G (C.obj k)⟩) (p k) ≫
          PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
            (X := ⟨PaperLib.MulAction.TopGSpace.of G (C.obj k)⟩)
            (Y := Q.obj) fk =
        PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
          (X := ⟨PaperLib.MulAction.TopGSpace.of G X⟩) (Y := Q.obj) f := by
  have _ : ∀ n, TopologicalSpace.MetrizableSpace (C.obj n) := fun n ↦ (hANR n).metrizableSpace
  have _ : TopologicalSpace.MetrizableSpace (InverseSeqAmbient C.toTopInverseSeq) :=
    InverseSeqAmbient.metrizableSpace C.toTopInverseSeq
  have _ : CompactSpace (Topology.InverseLimit C.toInverseSeq) :=
    Topology.InverseLimit.compactSpace_of_compact_t2 C.toTopInverseSeq.continuous_bond
  rcases isEmpty_or_nonempty X with hX_emp | ⟨⟨x₀⟩⟩
  · obtain ⟨k, _⟩ : ∃ k : ℕ, IsEmpty (C.obj k) := by
      by_contra! hall
      obtain ⟨y⟩ := Topology.InverseLimit.nonempty_of_compact_t2 C.toTopInverseSeq.continuous_bond
      exact hX_emp.false (hℓ_bij.2 y).choose
    exact ⟨k, EquivariantMap.ofIsEmpty G (C.obj k) Q.obj.toTopGSpace, by
      rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp]
      congr 1; exact EquivariantMap.ext fun x ↦ isEmptyElim x⟩
  · have _ := Q.property.continuousSMul; have _ := Q.property.metrizableSpace
    let M := RightShiftModel.of G (f x₀)
    let _ := M.normed; let _ := M.normedSpace; let _ := M.distrib
    let _ := M.comm; let _ := M.cont
    obtain ⟨N_Q, hNQ_open, hNQ_sub, r_Q, hr_Q⟩ :=
      Q.property.2.2 (Z := M.carrier) M.isClosedEmbedding
    obtain ⟨U, hU_open, hAU, F, hF⟩ := Q.property.exists_extension
      (InverseSeqAmbient.isClosedEmbedding_limit C.toTopInverseSeq).isClosed_range
      (f.comp e.symm.toEquivariantMap)
    have hloc : ∀ y : Topology.InverseLimit C.toInverseSeq,
        ∃ (n : ℕ) (O : Set (C.obj n)) (ε : ℝ), IsOpen O ∧ y n ∈ O ∧ 0 < ε ∧
          ∀ z ∈ InverseSeqAmbient.basicOpen C.toTopInverseSeq n O,
            ∀ (hzU : z ∈ (U : Set _)),
            M.embed (F ⟨z, hzU⟩) ∈ Metric.ball
              (M.embed (F ⟨InverseSeqAmbient.limit y, hAU ⟨y, rfl⟩⟩)) ε ∧
            Metric.ball (M.embed (F ⟨InverseSeqAmbient.limit y, hAU ⟨y, rfl⟩⟩)) ε ⊆
              (N_Q : Set M.carrier) := fun y ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hNQ_open
        (M.embed (F ⟨InverseSeqAmbient.limit y, hAU ⟨y, rfl⟩⟩)) (hNQ_sub ⟨_, rfl⟩)
      have hW₀_open : IsOpen (Subtype.val '' ((M.embed.comp F) ⁻¹'
          Metric.ball (M.embed (F ⟨InverseSeqAmbient.limit y, hAU ⟨y, rfl⟩⟩)) ε)) :=
        hU_open.isOpenMap_subtype_val _
          (Metric.isOpen_ball.preimage (M.embed.continuous.comp F.continuous))
      obtain ⟨n, O, _, hyO, hsub⟩ := (InverseSeqAmbient.isOpen_iff.mp hW₀_open).2 y
        ⟨⟨InverseSeqAmbient.limit y, hAU ⟨y, rfl⟩⟩, Metric.mem_ball_self hε, rfl⟩
      refine ⟨n, O, ε, ‹_›, hyO, hε, fun z hz hzU ↦ ⟨?_, hball⟩⟩
      obtain ⟨u, hu, heq⟩ := hsub hz; exact (Subtype.ext heq : u = ⟨z, hzU⟩) ▸ hu
    choose n O ε hO hyO _ hball using hloc
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun y ↦ InverseSeqAmbient.limit ⁻¹'
        InverseSeqAmbient.basicOpen C.toTopInverseSeq (n y) (O y))
      (fun y ↦ (InverseSeqAmbient.isOpen_basicOpen C.toTopInverseSeq (hO y)).preimage
        (InverseSeqAmbient.isClosedEmbedding_limit C.toTopInverseSeq).continuous)
      (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyO y⟩)
    obtain ⟨K₀, hK₀⟩ :=
      InverseSeqAmbient.exists_stage_subset_of_isOpen C.toTopInverseSeq hU_open hAU
    let k := max K₀ (s.sup n)
    have hUk : ∀ z : C.obj k, InverseSeqAmbient.stage k z ∈ (U : Set _) :=
      fun z ↦ hK₀ k (le_max_left _ _) z
    let fk : EquivariantMap G (C.obj k) Q.obj.toTopGSpace := F.comp
      ⟨⟨fun z ↦ ⟨InverseSeqAmbient.stage k z, hUk z⟩,
        ((InverseSeqAmbient.isOpenEmbedding_stage
          C.toTopInverseSeq k).continuous).subtype_mk _⟩, fun _ _ ↦ Subtype.ext rfl⟩
    let H_E : unitInterval × X → M.carrier := fun ⟨t, x⟩ ↦
      (1 - (t : ℝ)) • M.embed (fk (p k x)) + (t : ℝ) • M.embed (f x)
    have hH_E_cont : Continuous H_E :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (M.embed.continuous.comp (fk.continuous.comp ((p k).continuous.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (M.embed.continuous.comp (f.continuous.comp continuous_snd)))
    have hH_mem : ∀ (t : unitInterval) (x : X), H_E (t, x) ∈ (N_Q : Set M.carrier) := fun t x ↦ by
      let y := ℓ x
      obtain ⟨y₀, hy₀s, hy_mem⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
      have hnk : n y₀ ≤ k := (Finset.le_sup hy₀s).trans (le_max_right _ _)
      have hstage_mem : InverseSeqAmbient.stage k (p k x) ∈
          InverseSeqAmbient.basicOpen C.toTopInverseSeq (n y₀) (O y₀) := by
        refine ⟨hnk, ?_⟩; rw [← hℓ k x]
        change C.toInverseSeq.bondingMap (n y₀) k hnk (y k) ∈ O y₀
        rw [Topology.InverseLimit.bondingMap_proj y hnk]; exact hy_mem
      have hfx : F ⟨InverseSeqAmbient.limit y, hAU ⟨y, rfl⟩⟩ = f x := by
        rw [hF ⟨InverseSeqAmbient.limit y, ⟨y, rfl⟩⟩,
          show (⟨InverseSeqAmbient.limit y, ⟨y, rfl⟩⟩ :
            InverseSeqAmbient.limitSubMulAction G C.toTopInverseSeq) = e x from
            Subtype.ext (he x).symm]
        exact congrArg f (e.symm_apply_apply x)
      exact (hball y₀ _ hy_mem (hAU ⟨y, rfl⟩)).2 <|
        (convex_ball _ (ε y₀)) (hball y₀ _ hstage_mem (hUk (p k x))).1
          (hfx ▸ (hball y₀ _ hy_mem (hAU ⟨y, rfl⟩)).1)
          (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
    let H : EquivariantHomotopy (fk.comp (p k)) f :=
      { toFun := fun q ↦ r_Q ⟨H_E q, hH_mem q.1 q.2⟩
        continuous_toFun := r_Q.continuous.comp (hH_E_cont.subtype_mk _)
        map_zero_left := fun x ↦ (congrArg r_Q (Subtype.ext (by simp [H_E]) :
          (⟨H_E (0, x), hH_mem 0 x⟩ : N_Q) = ⟨M.embed (fk (p k x)), hNQ_sub ⟨_, rfl⟩⟩)).trans
            (hr_Q _)
        map_one_left := fun x ↦ (congrArg r_Q (Subtype.ext (by simp [H_E]) :
          (⟨H_E (1, x), hH_mem 1 x⟩ : N_Q) = ⟨M.embed (f x), hNQ_sub ⟨_, rfl⟩⟩)).trans (hr_Q _)
        prop' := fun t g x ↦ by
          have hsmul : H_E (t, g • x) = g • H_E (t, x) := by
            dsimp only [H_E]
            rw [(p k).map_smul, fk.map_smul, f.map_smul, M.embed.map_smul, M.embed.map_smul,
              smul_add, smul_comm g (1 - (t : ℝ)), smul_comm g (t : ℝ)]
          exact (congrArg r_Q (Subtype.ext hsmul : (⟨H_E (t, g • x), hH_mem t (g • x)⟩ : N_Q) =
            g • ⟨H_E (t, x), hH_mem t x⟩)).trans (r_Q.map_smul g _) }
    exact ⟨k, fk, by
      rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp,
        PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_eq_iff]; exact ⟨H⟩⟩

private lemma compactInverseSeq_equalize {G : Type v} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G]
    (C : EquivariantTopInverseSeq.{max u v, v} G) [∀ n, CompactSpace (C.obj n)]
    (hANR : ∀ n : ℕ, PaperLib.TopologicalSpace.IsEquivariantANR G (C.obj n))
    {X : Type (max u v)} [TopologicalSpace X] [MulAction G X]
    (p : ∀ n : ℕ, EquivariantMap G X (C.obj n)) (ℓ : X → Topology.InverseLimit C.toInverseSeq)
    (hℓ : ∀ n x, ℓ x n = p n x)
    (e : EquivariantHomeomorph G X
      (InverseSeqAmbient.limitSubMulAction G C.toTopInverseSeq))
    (he : ∀ x, (e x).1 = InverseSeqAmbient.limit (ℓ x))
    (k : ℕ) (Q : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)
    (φ ψ : EquivariantMap G (C.obj k) Q.obj.toTopGSpace)
    (hH : EquivariantHomotopic (φ.comp (p k)) (ψ.comp (p k))) :
    ∃ (k' : ℕ) (h : k ≤ k'),
      EquivariantHomotopic (φ.comp (C.equivariantBondingMap h))
        (ψ.comp (C.equivariantBondingMap h)) := by
  obtain ⟨H⟩ := hH
  let C' := C.truncate k
  have _ : ∀ m, TopologicalSpace.MetrizableSpace (C'.obj m) :=
    fun m ↦ (hANR (k + m)).metrizableSpace
  have _ : ∀ m, CompactSpace (C'.obj m) := fun m ↦ ‹∀ n, CompactSpace (C.obj n)› (k + m)
  have _ : TopologicalSpace.MetrizableSpace (InverseSeqAmbient C'.toTopInverseSeq) :=
    InverseSeqAmbient.metrizableSpace C'.toTopInverseSeq
  let A' := InverseSeqAmbient.limitSubMulAction G C'.toTopInverseSeq
  let toX : EquivariantMap G A' X := e.symm.toEquivariantMap.comp (extendTruncateLimit C k)
  have hpk_toX : ∀ a : A',
      (glueTruncateMap C k φ).comp (PaperLib.EquivariantMap.subtypeVal G A') a =
        (φ.comp (p k)).comp toX a ∧
      (glueTruncateMap C k ψ).comp (PaperLib.EquivariantMap.subtypeVal G A') a =
        (ψ.comp (p k)).comp toX a := by
    rintro ⟨_, ⟨y, rfl⟩⟩
    have htoX : ℓ (toX ⟨InverseSeqAmbient.limit y, ⟨y, rfl⟩⟩) = truncateLift k y := by
      have h1 := (congrArg Subtype.val (e.apply_symm_apply
        (extendTruncateLimit C k ⟨InverseSeqAmbient.limit y, ⟨y, rfl⟩⟩))).trans
        (extendTruncateLimit_limit C k y)
      exact (InverseSeqAmbient.limit.inj (h1.symm.trans (he _))).symm
    have hp_eq : p k (toX ⟨InverseSeqAmbient.limit y, ⟨y, rfl⟩⟩) = y 0 := by
      rw [← hℓ k _, htoX]; exact truncateLift_k k y
    exact ⟨congrArg φ hp_eq.symm, congrArg ψ hp_eq.symm⟩
  let H' : EquivariantHomotopy
      ((glueTruncateMap C k φ).comp (PaperLib.EquivariantMap.subtypeVal G A'))
      ((glueTruncateMap C k ψ).comp (PaperLib.EquivariantMap.subtypeVal G A')) :=
    { toHomotopy := (H.compRight toX).toHomotopy.cast
        (ContinuousMap.ext fun a ↦ (hpk_toX a).1.symm)
        (ContinuousMap.ext fun a ↦ (hpk_toX a).2.symm)
      prop' := fun t g a ↦ (H.compRight toX).map_smul t g a }
  obtain ⟨V, hV_open, hA'V, Htilde, _⟩ := Q.property.exists_equivariantHomotopy_restrict
    (InverseSeqAmbient.isClosedEmbedding_limit C'.toTopInverseSeq).isClosed_range
    (glueTruncateMap C k φ) (glueTruncateMap C k ψ) H'
  obtain ⟨m, hm⟩ :=
    InverseSeqAmbient.exists_stage_subset_of_isOpen C'.toTopInverseSeq hV_open hA'V
  let inc : EquivariantMap G (C.obj (k + m)) V :=
    ⟨⟨fun z ↦ ⟨InverseSeqAmbient.stage m z, hm m le_rfl z⟩,
      ((InverseSeqAmbient.isOpenEmbedding_stage
        C'.toTopInverseSeq m).continuous).subtype_mk _⟩, fun _ _ ↦ Subtype.ext rfl⟩
  exact ⟨k + m, Nat.le_add_right k m,
    ⟨{ toHomotopy := (Htilde.compRight inc).toHomotopy.cast rfl rfl
       prop' := fun t g z ↦ (Htilde.compRight inc).map_smul t g z }⟩⟩

private def lieQuotientSeq {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N) :
    EquivariantTopInverseSeq.{v, v} G where
  toInverseSeq := Topology.lieQuotientInverseSeq N hanti
  top _ := inferInstance
  continuousBond := Topology.continuous_lieQuotientInverseSeq_bond N hanti
  action _ := inferInstance
  continuousSMul _ := inferInstance
  bondSMul _ _ q := Quotient.inductionOn' q fun _ ↦ rfl

private def lieQuotientProjMap {G : Type v} [Group G] [TopologicalSpace G]
    (H : Subgroup G) [H.Normal] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hHN : ∀ n : ℕ, H ≤ N n) (n : ℕ) :
    EquivariantMap G (G ⧸ H) (G ⧸ N n) where
  toContinuousMap :=
    ⟨QuotientGroup.map H (N n) (MonoidHom.id G) ((Subgroup.comap_id (N n)).symm ▸ hHN n),
      (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr QuotientGroup.continuous_mk⟩
  map_smul' _ q := Quotient.inductionOn' q fun _ ↦ rfl

private def lieQuotientBotProjMap {G : Type v} [Group G] [TopologicalSpace G]
    (N : ℕ → Subgroup G) (n : ℕ) :
    EquivariantMap G G (G ⧸ N n) :=
  ⟨⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩, fun _ _ ↦ rfl⟩

namespace PaperLib.CategoryTheory

/-- **Morita's compact inverse-limit resolution theorem**: if a compact topological `G`-space `X`
admits a compatible sequence of equivariant projections onto a compact inverse sequence `C` of
`G`-ANR spaces whose limit lift `X → InverseLimit C` is bijective, then `C.diagram hANR` is an
associated inverse `G`-ANR system for `X`. -/
theorem IsAssociatedInverseSystem.of_compact_inverseSeq {G : Type v} [Group G]
    [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    (C : EquivariantTopInverseSeq.{max u v, v} G) [∀ n, CompactSpace (C.obj n)]
    (hANR : ∀ n : ℕ, PaperLib.TopologicalSpace.IsEquivariantANR G (C.obj n))
    {X : Type (max u v)} [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] (p : ∀ n : ℕ, EquivariantMap G X (C.obj n))
    (hp : ∀ (n : ℕ) (x : X), C.bond n (p (n + 1) x) = p n x)
    (hbij : Function.Bijective (Topology.InverseLimit.lift C.toInverseSeq (fun n ↦ p n) hp)) :
    IsAssociatedInverseSystem (isEquivariantANRObjectProperty.{u, v} G)
      ⟨PaperLib.MulAction.TopGSpace.of G X⟩ (C.diagram hANR)
      (fun n ↦ EquivariantHomotopyCat.homMk (p n)) := by
  have _ : ∀ n, T2Space (C.obj n) := fun n ↦ have _ := (hANR n).metrizableSpace; inferInstance
  let ℓ := Topology.InverseLimit.lift C.toInverseSeq (fun n ↦ p n) hp
  let A := InverseSeqAmbient.limitSubMulAction G C.toTopInverseSeq
  let eFun : X → A := fun x ↦ ⟨InverseSeqAmbient.limit (ℓ x), ⟨ℓ x, rfl⟩⟩
  have he_cont : Continuous eFun :=
    ((InverseSeqAmbient.isClosedEmbedding_limit C.toTopInverseSeq).continuous.comp
      (Topology.InverseLimit.continuous_lift (fun n x ↦ p n x) hp
        fun n ↦ (p n).continuous)).subtype_mk _
  have he_bij : Function.Bijective eFun :=
    ⟨fun _ _ h ↦ hbij.1 (InverseSeqAmbient.limit.inj (congrArg Subtype.val h)),
      fun ⟨_, z, hz⟩ ↦ let ⟨x, hx⟩ := hbij.2 z; ⟨x, Subtype.ext (hx ▸ hz)⟩⟩
  let e : EquivariantHomeomorph G X A :=
    { toHomeomorph := he_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eFun he_bij)
      map_smul' := fun g x ↦ Subtype.ext <| by
        change InverseSeqAmbient.limit (ℓ (g • x)) =
          g • InverseSeqAmbient.limit (ℓ x)
        rw [InverseSeqAmbient.smul_limit]
        congr 1; apply Topology.InverseLimit.ext; intro n; exact (p n).map_smul g x }
  refine ⟨fun k₁ k₂ h ↦ ?_, fun Q f_hom ↦ ?_, fun k Q fk gk hfg ↦ ?_⟩
  · dsimp only [EquivariantTopInverseSeq.diagram, ObjectProperty.ι_map]
    simp only [ObjectProperty.homMk_hom]
    rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp]
    congr 1; apply EquivariantMap.ext; intro x
    change C.toInverseSeq.bondingMap k₁ k₂ h (p k₂ x) = p k₁ x
    induction h with
    | refl => simp
    | @step m hkm ih => rw [C.toInverseSeq.bondingMap_succ_right hkm, hp, ih]
  · induction f_hom using PaperLib.CategoryTheory.EquivariantHomotopyCat.hom_ind with | h f =>
    obtain ⟨k, fk, hfac⟩ :=
      compactInverseSeq_factor C hANR p ℓ (fun _ _ ↦ rfl) hbij e (fun _ ↦ rfl) Q f
    exact ⟨k, ObjectProperty.homMk (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk fk), hfac⟩
  · obtain ⟨φ_hom, rfl⟩ := ObjectProperty.homMk_surjective fk
    obtain ⟨ψ_hom, rfl⟩ := ObjectProperty.homMk_surjective gk
    induction φ_hom using PaperLib.CategoryTheory.EquivariantHomotopyCat.hom_ind with | h φ =>
    induction ψ_hom using PaperLib.CategoryTheory.EquivariantHomotopyCat.hom_ind with | h ψ =>
    let φ' : EquivariantMap G (C.obj k) Q.obj.toTopGSpace := φ
    let ψ' : EquivariantMap G (C.obj k) Q.obj.toTopGSpace := ψ
    have hH := equivariantHomotopic_comp_of_homMk_eq
      (X := PaperLib.MulAction.TopGSpace.of G X)
      (Y := PaperLib.MulAction.TopGSpace.of G (C.obj k)) (Z := Q.obj.toTopGSpace) (p k) φ' ψ' hfg
    obtain ⟨k', h, heq⟩ := compactInverseSeq_equalize C hANR p ℓ (fun _ _ ↦ rfl) e (fun _ ↦ rfl)
      k Q φ' ψ' hH
    exact ⟨k', h, ObjectProperty.hom_ext _ (homMk_comp_eq_of_equivariantHomotopic
      (X := PaperLib.MulAction.TopGSpace.of G (C.obj k'))
      (Y := PaperLib.MulAction.TopGSpace.of G (C.obj k))
      (Z := Q.obj.toTopGSpace) (C.equivariantBondingMap h) φ' ψ' heq)⟩

/-- The cofiltered diagram `ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{0, v} G` formed by
Lie quotients `G ⧸ N n` along an antitone tower of Lie quotient kernels. -/
@[expose] def lieQuotientDiagram {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal]
    (hanti : Antitone N) (hker : ∀ n : ℕ, (N n).IsLieQuotientKernel) :
    ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{0, v} G :=
  EquivariantTopInverseSeq.diagram
    { toInverseSeq := Topology.lieQuotientInverseSeq N hanti
      top := fun _ ↦ inferInstance
      continuousBond := Topology.continuous_lieQuotientInverseSeq_bond N hanti
      action := fun _ ↦ inferInstance, continuousSMul := fun _ ↦ inferInstance
      bondSMul := fun _ _ q ↦ Quotient.inductionOn' q fun _ ↦ rfl }
    fun n ↦ PaperLib.TopologicalSpace.IsEquivariantANR.of_isLieQuotientKernel (hker n)

/-- Canonical `G`-equivariant homotopy-category projection `G ⧸ H ⟶ G ⧸ N n` when `H ≤ N n`. -/
def lieQuotientProj {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [H.Normal] (N : ℕ → Subgroup G) [∀ n, (N n).Normal]
    (hanti : Antitone N) (hker : ∀ n : ℕ, (N n).IsLieQuotientKernel)
    (hHN : ∀ n : ℕ, H ≤ N n) (n : ℕ) :
    ⟨PaperLib.MulAction.TopGSpace.of G (G ⧸ H)⟩ ⟶
      ((lieQuotientDiagram N hanti hker).obj (op n)).obj :=
  PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (lieQuotientProjMap H N hHN n)

/-- Canonical `G`-equivariant homotopy-category projection `G ⟶ G ⧸ N n`. -/
def lieQuotientBotProj {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal]
    (hanti : Antitone N) (hker : ∀ n : ℕ, (N n).IsLieQuotientKernel) (n : ℕ) :
    ⟨PaperLib.MulAction.TopGSpace.of G G⟩ ⟶ ((lieQuotientDiagram N hanti hker).obj (op n)).obj :=
  PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (lieQuotientBotProjMap N n)

/-- **Lie quotient tower resolution**: for a compact topological group `G` and an antitone tower
`N : ℕ → Subgroup G` of Lie quotient kernels with `H ≤ N n` and `⨅ n, N n = H`, `G ⧸ H` admits
`(lieQuotientDiagram N hanti hker, lieQuotientProj H N hanti hker hHN)` as an associated inverse
`G`-ANR system. -/
theorem IsAssociatedInverseSystem.of_lieQuotientTower {G : Type v} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.Normal]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hker : ∀ n : ℕ, (N n).IsLieQuotientKernel) (hHN : ∀ n : ℕ, H ≤ N n)
    (hiInf : (⨅ n : ℕ, N n) = H) :
    IsAssociatedInverseSystem (isEquivariantANRObjectProperty.{0, v} G)
      ⟨PaperLib.MulAction.TopGSpace.of G (G ⧸ H)⟩
      (lieQuotientDiagram N hanti hker) (lieQuotientProj H N hanti hker hHN) := by
  let C := lieQuotientSeq N hanti
  have _ : ∀ n, CompactSpace (C.obj n) := fun _ ↦ Quotient.compactSpace
  have _ : ∀ n, T2Space (G ⧸ N n) := fun n ↦ (hker n).isFiniteDimRealLieGroup.t2Space
  let p := lieQuotientProjMap H N hHN
  have hp : ∀ (n : ℕ) (q : G ⧸ H), C.bond n (p (n + 1) q) = p n q :=
    fun _ q ↦ Quotient.inductionOn' q fun _ ↦ rfl
  let e := Topology.homeomorphQuotientLieQuotientInverseLimit H N hanti hHN
    (fun n ↦ (hker n).compactSpace) hiInf
  have hbij :
      Function.Bijective (Topology.InverseLimit.lift C.toInverseSeq (fun n ↦ p n) hp) := by
    rw [show Topology.InverseLimit.lift C.toInverseSeq (fun n ↦ p n) hp = ⇑e from by
      ext q n; refine Quotient.inductionOn' q fun g ↦ ?_
      change QuotientGroup.mk g = e (QuotientGroup.mk g) n
      rw [Topology.homeomorphQuotientLieQuotientInverseLimit_apply_coe]]
    exact e.bijective
  exact IsAssociatedInverseSystem.of_compact_inverseSeq.{0, v} C
    (fun n ↦ PaperLib.TopologicalSpace.IsEquivariantANR.of_isLieQuotientKernel (hker n)) p hp hbij

/-- **Lie quotient tower resolution for `G`**: when `⨅ n, N n = ⊥`, the compact group `G` itself
admits `(lieQuotientDiagram N hanti hker, lieQuotientBotProj N hanti hker)` as an associated
inverse `G`-ANR system. -/
theorem IsAssociatedInverseSystem.of_lieQuotientTowerBot {G : Type v} [Group G]
    [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hker : ∀ n : ℕ, (N n).IsLieQuotientKernel) (hiInf : (⨅ n : ℕ, N n) = ⊥) :
    IsAssociatedInverseSystem (isEquivariantANRObjectProperty.{0, v} G)
      ⟨PaperLib.MulAction.TopGSpace.of G G⟩
      (lieQuotientDiagram N hanti hker) (lieQuotientBotProj N hanti hker) := by
  let C := lieQuotientSeq N hanti
  have _ : ∀ n, CompactSpace (C.obj n) := fun _ ↦ Quotient.compactSpace
  have _ : ∀ n, T2Space (G ⧸ N n) := fun n ↦ (hker n).isFiniteDimRealLieGroup.t2Space
  have _ : T2Space G := Subgroup.t2Space_of_iInf_eq_bot N (fun _ ↦ inferInstance) hiInf
  have hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ n : ℕ, (N n : Set G) ⊆ U := fun _ hU ↦
    Subgroup.exists_subset_nhds_of_iInf_eq_bot N (fun n ↦ (hker n).compactSpace) hanti hiInf hU
  let p := lieQuotientBotProjMap N
  have hp : ∀ (n : ℕ) (g : G), C.bond n (p (n + 1) g) = p n g := fun _ _ ↦ rfl
  let e := Topology.homeomorphLieQuotientInverseLimit N hanti (fun n ↦ (hker n).compactSpace)
    hiInf hnhds
  have hbij :
      Function.Bijective (Topology.InverseLimit.lift C.toInverseSeq (fun n ↦ p n) hp) := by
    rw [show Topology.InverseLimit.lift C.toInverseSeq (fun n ↦ p n) hp = ⇑e from by
      ext g n; change QuotientGroup.mk g = e g n
      rw [Topology.homeomorphLieQuotientInverseLimit_apply_coe]]
    exact e.bijective
  exact IsAssociatedInverseSystem.of_compact_inverseSeq.{0, v} C
    (fun n ↦ PaperLib.TopologicalSpace.IsEquivariantANR.of_isLieQuotientKernel (hker n)) p hp hbij

end PaperLib.CategoryTheory

end MoritaResolutions

/-! ### 3. Canonical `RightShiftSpace` $G$-ANR Sequence for Compact Metrizable $G$-Spaces -/

section MetricShift

private lemma exists_nat_ballUnion_subset_of_isOpen {X E : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [MetricSpace E] {emb : X → E} (hemb : Continuous emb)
    {U : Set E} (hU : IsOpen U) (hsub : Set.range emb ⊆ U) :
    ∃ n : ℕ, (⋃ x : X, Metric.ball (emb x) (1 / ((n : ℝ) + 1))) ⊆ U := by
  have hex : ∀ x : X, ∃ r : ℝ, 0 < r ∧ Metric.ball (emb x) (2 * r) ⊆ U := fun x ↦ by
    obtain ⟨r₀, hr₀, hU₀⟩ := Metric.isOpen_iff.mp hU (emb x) (hsub ⟨x, rfl⟩)
    exact ⟨r₀ / 2, half_pos hr₀, (Metric.ball_subset_ball (by linarith)).trans hU₀⟩
  choose r hr hball using hex
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ emb ⁻¹' Metric.ball (emb x) (r x)) (fun x ↦ Metric.isOpen_ball.preimage hemb)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩)
  have hs_ne : s.Nonempty :=
    let ⟨x, hxs, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (Classical.arbitrary X)))
    ⟨x, hxs⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hr x)
  refine ⟨n, Set.iUnion_subset fun y z hz ↦ ?_⟩
  obtain ⟨x, hxs, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  have hδx : s.inf' hs_ne r ≤ r x := Finset.inf'_le r hxs
  exact hball x <| (dist_triangle z (emb y) (emb x)).trans_lt <|
    by have : dist z (emb y) < 1 / ((n : ℝ) + 1) := hz; have : dist (emb y) (emb x) < r x := hxy
       linarith

private abbrev emptyTopGSpace (G : Type v) [Monoid G] [TopologicalSpace G] :
    PaperLib.MulAction.TopGSpace.{max u v, v} G :=
  let top : TopologicalSpace PEmpty.{max u v + 1} := ⊥
  let act : MulAction G PEmpty.{max u v + 1} :=
    { smul := fun _ x ↦ x.elim, one_smul := fun x ↦ x.elim, mul_smul := fun _ _ x ↦ x.elim }
  ⟨PEmpty.{max u v + 1}, top, act,
    let _ := top; let _ := act; have _ : DiscreteTopology PEmpty.{max u v + 1} := ⟨rfl⟩
    ⟨continuous_of_discreteTopology⟩⟩

private structure MetricShiftCore (G : Type v) (X : Type (max u v))
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousSMul G X] where
  diagram : ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G
  proj : ∀ n : ℕ, ⟨PaperLib.MulAction.TopGSpace.of G X⟩ ⟶ (diagram.obj (op n)).obj
  isAssoc : PaperLib.CategoryTheory.IsAssociatedInverseSystem
    (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G)
    ⟨PaperLib.MulAction.TopGSpace.of G X⟩ diagram proj

private lemma emptyHomMkEq {G : Type v} [Group G] [TopologicalSpace G]
    {A B : PaperLib.MulAction.TopGSpace.{max u v, v} G} [IsEmpty A.carrier]
    (f g : EquivariantMap G A B) :
    PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨A⟩) (Y := ⟨B⟩) f =
      PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨A⟩) (Y := ⟨B⟩) g :=
  congrArg (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk (X := ⟨A⟩) (Y := ⟨B⟩))
    (EquivariantMap.ext fun x ↦ isEmptyElim x)

private def antitoneANRDiagram {G : Type v} [Group G] [TopologicalSpace G]
    (C : ℕ → PaperLib.MulAction.TopGSpace.{max u v, v} G)
    (hANR : ∀ n : ℕ, PaperLib.TopologicalSpace.IsEquivariantANR G (C n))
    (inc : ∀ {n m : ℕ}, n ≤ m → EquivariantMap G (C m) (C n))
    (h_id : ∀ n, inc (le_refl n) = EquivariantMap.id G (C n))
    (h_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k),
      (inc hij).comp (inc hjk) = inc (hij.trans hjk)) :
    ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G where
  obj k := ⟨⟨C k.unop⟩, hANR k.unop⟩
  map {i j} φ := ObjectProperty.homMk
    (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
      (X := ⟨C i.unop⟩) (Y := ⟨C j.unop⟩) (inc (leOfHom φ.unop)))
  map_id i := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.id_hom, h_id i.unop]
    exact PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_id (X := ⟨C i.unop⟩)
  map_comp {i j k} φ ψ := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom]
    rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp
      (X := ⟨C i.unop⟩) (Y := ⟨C j.unop⟩) (Z := ⟨C k.unop⟩), h_comp]

private def emptyMetricShiftCore (G : Type v) (X : Type (max u v))
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousSMul G X] (hX : IsEmpty X) : MetricShiftCore.{u, v} G X := by
  let P₀ := emptyTopGSpace.{u, v} G
  let _ := P₀.str; let _ := P₀.action; let _ := P₀.cont
  have _ : IsEmpty P₀.carrier := inferInstanceAs (IsEmpty PEmpty)
  let F := antitoneANRDiagram (fun _ ↦ P₀)
    (fun _ ↦ PaperLib.TopologicalSpace.isEquivariantANR_of_isEmpty)
    (fun _ ↦ EquivariantMap.ofIsEmpty G P₀ P₀) (fun _ ↦ EquivariantMap.ext fun x ↦ isEmptyElim x)
    (fun _ _ ↦ EquivariantMap.ext fun x ↦ isEmptyElim x)
  let p_hom : ∀ n : ℕ, ⟨PaperLib.MulAction.TopGSpace.of G X⟩ ⟶ (F.obj (op n)).obj := fun _ ↦
    PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
      (X := ⟨PaperLib.MulAction.TopGSpace.of G X⟩) (Y := ⟨P₀⟩)
      (EquivariantMap.ofIsEmpty G X P₀)
  refine ⟨F, p_hom, ⟨fun _ _ _ ↦ ?_, fun Q f_hom ↦ ?_, fun n Q fn gn _ ↦ ?_⟩⟩
  · dsimp only [F, antitoneANRDiagram, p_hom, ObjectProperty.ι_map]
    simp only [ObjectProperty.homMk_hom]
    rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp]
    exact emptyHomMkEq _ _
  · induction f_hom using PaperLib.CategoryTheory.EquivariantHomotopyCat.hom_ind with | h f =>
    refine ⟨0, ObjectProperty.homMk (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
      (X := ⟨P₀⟩) (Y := Q.obj) (EquivariantMap.ofIsEmpty G P₀ Q.obj.toTopGSpace)), ?_⟩
    dsimp only [F, antitoneANRDiagram, p_hom, ObjectProperty.ι_map]
    simp only [ObjectProperty.homMk_hom]
    rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp]
    exact emptyHomMkEq _ _
  · obtain ⟨φ_hom, rfl⟩ := ObjectProperty.homMk_surjective fn
    obtain ⟨ψ_hom, rfl⟩ := ObjectProperty.homMk_surjective gn
    induction φ_hom using PaperLib.CategoryTheory.EquivariantHomotopyCat.hom_ind with | h φ =>
    induction ψ_hom using PaperLib.CategoryTheory.EquivariantHomotopyCat.hom_ind with | h ψ =>
    let φ' : EquivariantMap G P₀ Q.obj.toTopGSpace := φ
    let ψ' : EquivariantMap G P₀ Q.obj.toTopGSpace := ψ
    have heq : EquivariantHomotopic (φ'.comp (EquivariantMap.ofIsEmpty G P₀ P₀))
        (ψ'.comp (EquivariantMap.ofIsEmpty G P₀ P₀)) :=
      (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_eq_iff _ _).mp (emptyHomMkEq _ _)
    exact ⟨n, le_rfl, ObjectProperty.hom_ext _ (homMk_comp_eq_of_equivariantHomotopic
      (X := P₀) (Y := P₀) (Z := Q.obj.toTopGSpace) (EquivariantMap.ofIsEmpty G P₀ P₀) φ' ψ' heq)⟩

private noncomputable def nonemptyMetricShiftCore (G : Type v) (X : Type (max u v))
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousSMul G X] (hX : Nonempty X) : MetricShiftCore.{u, v} G X := by
  classical
  let M := RightShiftModel.of G (Classical.choice hX)
  let _ := M.normed; let _ := M.normedSpace; let _ := M.distrib
  let _ := M.isom; let _ := M.cont
  let W : ℕ → SubMulAction G M.carrier := fun n ↦
    { carrier := ⋃ x : X, Metric.ball (M.embed x) (1 / ((n : ℝ) + 1))
      smul_mem' := fun g z hz ↦ by
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz; refine Set.mem_iUnion.mpr ⟨g • x, ?_⟩
        rw [Metric.mem_ball, M.embed.map_smul, dist_smul]; exact hx }
  have hW_open : ∀ n : ℕ, IsOpen (W n : Set M.carrier) :=
    fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hW_ANR : ∀ n : ℕ, PaperLib.TopologicalSpace.IsEquivariantANR G (W n) := fun n ↦
    PaperLib.TopologicalSpace.IsOpen.isEquivariantANR_subMulAction
      M.isEquivariantAR.isEquivariantANR (hW_open n)
  have hW_anti : ∀ {n m : ℕ}, n ≤ m → (W m : Set M.carrier) ⊆ (W n : Set M.carrier) :=
    fun hnm ↦ Set.iUnion_mono fun _ ↦ Metric.ball_subset_ball <| by gcongr
  let inc : ∀ {n m : ℕ}, n ≤ m → EquivariantMap G (W m) (W n) := fun h ↦
    ⟨⟨fun w ↦ ⟨w.1, hW_anti h w.2⟩, continuous_subtype_val.subtype_mk _⟩,
      fun _ _ ↦ Subtype.ext rfl⟩
  let F := antitoneANRDiagram (fun n ↦ PaperLib.MulAction.TopGSpace.of G (W n)) hW_ANR inc
    (fun _ ↦ EquivariantMap.ext fun _ ↦ rfl) (fun _ _ ↦ EquivariantMap.ext fun _ ↦ rfl)
  let p : ∀ n : ℕ, EquivariantMap G X (W n) := fun n ↦
    ⟨⟨fun x ↦ ⟨M.embed x, Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩⟩,
      M.embed.continuous.subtype_mk _⟩, fun g x ↦ Subtype.ext (M.embed.map_smul g x)⟩
  let p_hom : ∀ n : ℕ, ⟨PaperLib.MulAction.TopGSpace.of G X⟩ ⟶ (F.obj (op n)).obj := fun n ↦
    PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
      (X := ⟨PaperLib.MulAction.TopGSpace.of G X⟩)
      (Y := ⟨PaperLib.MulAction.TopGSpace.of G (W n)⟩) (p n)
  refine ⟨F, p_hom, ⟨fun k₁ k₂ h ↦ ?_, fun Q f_hom ↦ ?_, fun n Q fn gn hfg ↦ ?_⟩⟩
  · dsimp only [F, antitoneANRDiagram, p_hom, ObjectProperty.ι_map]
    simp only [ObjectProperty.homMk_hom]
    rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp]; rfl
  · induction f_hom using PaperLib.CategoryTheory.EquivariantHomotopyCat.hom_ind with | h f =>
    let A : SubMulAction G M.carrier :=
      ⟨Set.range M.embed, fun g _ ⟨x, hx⟩ ↦ ⟨g • x, hx ▸ M.embed.map_smul g x⟩⟩
    let eA : EquivariantHomeomorph G X A :=
      { toHomeomorph := M.isClosedEmbedding.isEmbedding.toHomeomorph
        map_smul' := fun g x ↦ Subtype.ext (M.embed.map_smul g x) }
    obtain ⟨U, hU_open, hAU, Fext, hFext⟩ := Q.property.exists_extension
      M.isClosedEmbedding.isClosed_range (f.comp eA.symm.toEquivariantMap)
    obtain ⟨n, hn⟩ := exists_nat_ballUnion_subset_of_isOpen M.embed.continuous hU_open hAU
    let fn_map : EquivariantMap G (W n) Q.obj.toTopGSpace := Fext.comp
      ⟨⟨fun w ↦ ⟨w.1, hn w.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ _ ↦ Subtype.ext rfl⟩
    refine ⟨n, ObjectProperty.homMk (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk
      (X := ⟨PaperLib.MulAction.TopGSpace.of G (W n)⟩) (Y := Q.obj) fn_map), ?_⟩
    dsimp only [F, antitoneANRDiagram, p_hom, ObjectProperty.ι_map]
    simp only [ObjectProperty.homMk_hom]
    rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp]
    congr 1; apply EquivariantMap.ext; intro x; change Fext ⟨M.embed x, _⟩ = f x
    rw [hFext ⟨M.embed x, ⟨x, rfl⟩⟩, show (⟨M.embed x, ⟨x, rfl⟩⟩ : A) = eA x from rfl]
    simp [eA.symm_apply_apply]
  · obtain ⟨φ_hom, rfl⟩ := ObjectProperty.homMk_surjective fn
    obtain ⟨ψ_hom, rfl⟩ := ObjectProperty.homMk_surjective gn
    induction φ_hom using PaperLib.CategoryTheory.EquivariantHomotopyCat.hom_ind with | h φ =>
    induction ψ_hom using PaperLib.CategoryTheory.EquivariantHomotopyCat.hom_ind with | h ψ =>
    let φ' : EquivariantMap G (W n) Q.obj.toTopGSpace := φ
    let ψ' : EquivariantMap G (W n) Q.obj.toTopGSpace := ψ
    obtain ⟨H⟩ := equivariantHomotopic_comp_of_homMk_eq
      (X := PaperLib.MulAction.TopGSpace.of G X)
      (Y := PaperLib.MulAction.TopGSpace.of G (W n)) (Z := Q.obj.toTopGSpace) (p n) φ' ψ' hfg
    have _ : TopologicalSpace.MetrizableSpace (W n) := (hW_ANR n).metrizableSpace
    let A_n : SubMulAction G (W n) :=
      ⟨Set.range (p n), fun g _ ⟨x, hx⟩ ↦ ⟨g • x, hx ▸ (p n).map_smul g x⟩⟩
    have hAn_closed : IsClosed (A_n : Set (W n)) := by
      rw [show (A_n : Set (W n)) = (Subtype.val : W n → M.carrier) ⁻¹' Set.range M.embed from
        Set.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩,
          fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩]
      exact M.isClosedEmbedding.isClosed_range.preimage continuous_subtype_val
    let eAn : EquivariantHomeomorph G X A_n :=
      { toHomeomorph := (IsEmbedding.of_comp (p n).continuous continuous_subtype_val
          M.isClosedEmbedding.isEmbedding).toHomeomorph
        map_smul' := fun g x ↦ Subtype.ext ((p n).map_smul g x) }
    have h_eq : ∀ α : EquivariantMap G (W n) Q.obj.toTopGSpace,
        α.comp (PaperLib.EquivariantMap.subtypeVal G A_n) =
          (α.comp (p n)).comp eAn.symm.toEquivariantMap := fun α ↦ by
      ext ⟨_, ⟨x, rfl⟩⟩; change α (p n x) = α (p n (eAn.symm (eAn x))); rw [eAn.symm_apply_apply]
    obtain ⟨V, hV_open, hAnV, Htilde, _⟩ := Q.property.exists_equivariantHomotopy_restrict
      hAn_closed φ' ψ'
      { toHomotopy := (H.compRight eAn.symm.toEquivariantMap).toHomotopy.cast
          (congrArg EquivariantMap.toContinuousMap (h_eq φ').symm)
          (congrArg EquivariantMap.toContinuousMap (h_eq ψ').symm)
        prop' := fun t g a ↦ (H.compRight eAn.symm.toEquivariantMap).map_smul t g a }
    obtain ⟨m₀, hm₀⟩ := exists_nat_ballUnion_subset_of_isOpen M.embed.continuous
      ((hW_open n).isOpenMap_subtype_val _ hV_open) fun _ ⟨x, hx⟩ ↦ ⟨p n x, hAnV ⟨x, rfl⟩, hx⟩
    let m := max n m₀
    let incV : EquivariantMap G (W m) V :=
      ⟨⟨fun w ↦ ⟨⟨w.1, hW_anti (le_max_left n m₀) w.2⟩,
        let ⟨v, hv, hv_eq⟩ := hm₀ (hW_anti (le_max_right n m₀) w.2)
        (Subtype.ext hv_eq : v = ⟨w.1, hW_anti (le_max_left n m₀) w.2⟩) ▸ hv⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,
        fun _ _ ↦ Subtype.ext (Subtype.ext rfl)⟩
    exact ⟨m, le_max_left n m₀, ObjectProperty.hom_ext _ (homMk_comp_eq_of_equivariantHomotopic
      (X := PaperLib.MulAction.TopGSpace.of G (W m))
      (Y := PaperLib.MulAction.TopGSpace.of G (W n))
      (Z := Q.obj.toTopGSpace) (inc (le_max_left n m₀)) φ' ψ'
      ⟨{ toHomotopy := (Htilde.compRight incV).toHomotopy.cast rfl rfl
         prop' := fun t g w ↦ (Htilde.compRight incV).map_smul t g w }⟩)⟩

private noncomputable def buildMetricShiftCore (G : Type v) (X : Type (max u v))
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousSMul G X] : MetricShiftCore.{u, v} G X := by
  classical exact if hX : Nonempty X then nonemptyMetricShiftCore G X hX
    else emptyMetricShiftCore G X (not_nonempty_iff.mp hX)

namespace PaperLib.CategoryTheory

/-- Canonical cofiltered `G`-ANR diagram associated to a compact metrizable `G`-space `X`,
built from nested `1/(n+1)`-open neighborhoods of `PaperLib.MulAction.RightShiftSpace.embed X`
(and `PEmpty` when `X` is empty). -/
noncomputable def metricShiftDiagram (G : Type v) (X : Type (max u v))
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousSMul G X] :
    ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G :=
  (buildMetricShiftCore G X).diagram

/-- Canonical equivariant homotopy-category projections from `X` into `metricShiftDiagram G X`. -/
noncomputable def metricShiftProj (G : Type v) (X : Type (max u v))
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousSMul G X] (n : ℕ) :
    ⟨PaperLib.MulAction.TopGSpace.of G X⟩ ⟶ ((metricShiftDiagram G X).obj (op n)).obj :=
  (buildMetricShiftCore G X).proj n

/-- **Canonical metric-shift resolution**: every compact metrizable `G`-space `X` admits
`(metricShiftDiagram G X, metricShiftProj G X)` as an associated inverse `G`-ANR system. -/
theorem IsAssociatedInverseSystem.of_compact_metrizable {G : Type v} {X : Type (max u v)}
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousSMul G X] :
    IsAssociatedInverseSystem (isEquivariantANRObjectProperty.{u, v} G)
      ⟨PaperLib.MulAction.TopGSpace.of G X⟩ (metricShiftDiagram G X) (metricShiftProj G X) :=
  (buildMetricShiftCore G X).isAssoc

end PaperLib.CategoryTheory

end MetricShift

/-! ### 4. Domain-Authentic Witnesses -/

section Witnesses

namespace PaperLib.CategoryTheory

/-- Positive witness: `TopologicalGroup.CantorGroup` admits an explicit associated inverse
`CantorGroup`-ANR sequence of finite discrete quotients `CantorGroup ⧸ N n`. -/
theorem exists_associated_isLieQuotientKernel_seq_cantorGroup :
    ∃ (N : ℕ → Subgroup TopologicalGroup.CantorGroup) (_ : ∀ n, (N n).Normal)
      (hanti : Antitone N) (hker : ∀ n, (N n).IsLieQuotientKernel),
      (∀ n : ℕ, Finite (TopologicalGroup.CantorGroup ⧸ N n)) ∧
        IsAssociatedInverseSystem
          (isEquivariantANRObjectProperty.{0, 0} TopologicalGroup.CantorGroup)
          ⟨PaperLib.MulAction.TopGSpace.of TopologicalGroup.CantorGroup
            TopologicalGroup.CantorGroup⟩
          (lieQuotientDiagram N hanti hker) (lieQuotientBotProj N hanti hker) := by
  let N_open : ℕ → OpenNormalSubgroup TopologicalGroup.CantorGroup := fun n ↦
    { carrier := { f : TopologicalGroup.CantorGroup | ∀ i < n, f i = 1 }
      mul_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      one_mem' := fun _ _ ↦ rfl, inv_mem' := fun ha i hi ↦ by simp [ha i hi]
      isOpen' := by
        rw [show { f : TopologicalGroup.CantorGroup | ∀ i < n, f i = 1 } =
          ⋂ i : Finset.range n, (fun f : TopologicalGroup.CantorGroup ↦ f i.1) ⁻¹' {1} by
            ext f; simp]
        exact isOpen_iInter_of_finite fun i ↦
          (isOpen_discrete _).preimage (continuous_apply i.1) }
  let N : ℕ → Subgroup TopologicalGroup.CantorGroup := fun n ↦ (N_open n).toSubgroup
  have hfin : ∀ n : ℕ, Finite (TopologicalGroup.CantorGroup ⧸ N n) := fun n ↦
    have _ : CompactSpace (TopologicalGroup.CantorGroup ⧸ N n) := Quotient.compactSpace
    have _ : DiscreteTopology (TopologicalGroup.CantorGroup ⧸ N n) :=
      TopologicalGroup.discreteTopology_quotient_openNormalSubgroup (N_open n)
    finite_of_compact_of_discrete
  exact ⟨N, fun n ↦ (N_open n).isNormal', fun _ _ hmn _ hf i hi ↦ hf i (lt_of_lt_of_le hi hmn),
    fun n ↦ TopologicalGroup.isLieQuotientKernel_openNormalSubgroup (N_open n), hfin,
    IsAssociatedInverseSystem.of_lieQuotientTowerBot N _ _ (eq_bot_iff.mpr fun _ hf ↦ funext
      fun i ↦ (Subgroup.mem_iInf.mp hf (i + 1)) i (Nat.lt_succ_self i))⟩

/-- Positive witness: `Circle` admits an explicit associated inverse `Circle`-ANR sequence via
`IsAssociatedInverseSystem.of_compact_metrizable`. -/
theorem isAssociatedInverseSystem_circle_metricShift :
    IsAssociatedInverseSystem (isEquivariantANRObjectProperty.{0, 0} Circle)
      ⟨PaperLib.MulAction.TopGSpace.of Circle Circle⟩
      (metricShiftDiagram Circle Circle) (metricShiftProj Circle Circle) :=
  IsAssociatedInverseSystem.of_compact_metrizable

end PaperLib.CategoryTheory

end Witnesses
