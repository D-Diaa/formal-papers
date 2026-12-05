module

public import PaperLib.Topology.Homotopy.CWTopologicalComplexity
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Basic

import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order
import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk
import TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.CWComplex.Classical.Product
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
import TauCeti.Topology.CWComplex.Classical.Skeleton.Homotopy
import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# Connectedness and Homotopic CW-Dimension Upper Bounds for LS Category and TC

This module defines $q$-connectedness (`TopologicalComplexity.IsQConnected`), the cellular dimension
of a CW complex (`TopologicalComplexity.cwComplexDim`), and the homotopic CW-dimension of a
topological space (`TopologicalComplexity.homotopicDim`), and proves the classical cellular
compression and dimensional upper bounds for Lusternik--Schnirelmann category and Farber
topological complexity:

- For a $q$-connected CW complex $C$, the inclusion of its $r$-skeleton
  $\mathrm{skeletonLT}\,C\,r \hookrightarrow C$ is nullhomotopic whenever $r \le q + 1$
  (`TopologicalComplexity.nullhomotopic_inclusion_skeletonLT_of_isQConnected`).
- Consequently, $\mathrm{cat}_0(C) \le \lfloor \dim C / (q + 1) \rfloor + 1$ and
  $\mathrm{cat}(Y) \le \lfloor \mathrm{hdim}(Y) / (q + 1) \rfloor$ for every $q$-connected space
  $Y$ (`TopologicalComplexity.lsCategoryCount_le_of_isQConnected_of_cwComplex`,
  `TopologicalComplexity.lsCategoryCount_le_of_isQConnected`,
  `TopologicalComplexity.normalizedLSCategory_le_of_isQConnected`).
- Combining the Lusternik--Schnirelmann dimensional bound with Farber's product bound yields
  $\mathrm{TC}_0(Y) \le \lfloor 2\,\mathrm{hdim}(Y) / (q + 1) \rfloor + 1$ and
  $\mathrm{TC}(Y) \le \lfloor 2\,\mathrm{hdim}(Y) / (q + 1) \rfloor$
  (`TopologicalComplexity.topologicalComplexityCount_le_of_isQConnected_of_cwComplex`,
  `TopologicalComplexity.topologicalComplexity_le_of_isQConnected_of_cwComplex`), specializing on
  every positive-dimensional sphere $S^d$ ($d \ge 1$) to $\mathrm{TC}_0(S^d) \le 3$ and
  $\mathrm{TC}(S^d) \le 2$ (`TopologicalComplexity.topologicalComplexityCount_sphere_le`,
  `TopologicalComplexity.topologicalComplexity_sphere_le`).

## Main declarations

- `TopologicalComplexity.IsQConnected`, `TopologicalComplexity.isQConnected_def`,
  `TopologicalComplexity.isQConnected_iff`, `TopologicalComplexity.IsQConnected.nonempty`,
  `TopologicalComplexity.IsQConnected.subsingleton_homotopyGroup`,
  `TopologicalComplexity.IsQConnected.mono`,
  `TopologicalComplexity.IsQConnected.pathConnectedSpace`,
  `ContinuousMap.HomotopyEquiv.isQConnected_iff`, `TopologicalComplexity.IsQConnected.prod`,
  `TopologicalComplexity.isQConnected_sphere`: $q$-connected topological spaces and invariance
  properties.
- `TopologicalComplexity.cwComplexDim`, `TopologicalComplexity.cwComplexDim_def`,
  `TopologicalComplexity.cwComplexDim_le_iff`, `TopologicalComplexity.cwComplexDim_sphere`,
  `TopologicalComplexity.cwComplexDim_prod_le`, `TopologicalComplexity.homotopicDim`,
  `TopologicalComplexity.homotopicDim_def`,
  `TopologicalComplexity.homotopicDim_le_of_homotopyEquiv`,
  `ContinuousMap.HomotopyEquiv.homotopicDim_eq`, `TopologicalComplexity.homotopicDim_sphere_le`:
  cellular dimension and homotopic CW-dimension.
- `TopologicalComplexity.nullhomotopic_inclusion_skeletonLT_of_isQConnected`,
  `TopologicalComplexity.lsCategoryCount_skeletonLT_le_of_isQConnected`,
  `TopologicalComplexity.lsCategoryCount_le_of_isQConnected_of_cwComplex`,
  `TopologicalComplexity.lsCategoryCount_le_of_isQConnected`,
  `TopologicalComplexity.normalizedLSCategory_le_of_isQConnected`,
  `TopologicalComplexity.topologicalComplexityCount_le_of_isQConnected_of_cwComplex`,
  `TopologicalComplexity.topologicalComplexity_le_of_isQConnected_of_cwComplex`,
  `TopologicalComplexity.topologicalComplexityCount_sphere_le`,
  `TopologicalComplexity.topologicalComplexity_sphere_le`: cellular compression and dimensional
  upper bounds for Lusternik--Schnirelmann category and Farber topological complexity.
-/

@[expose] public section

noncomputable section

open Metric Set ContinuousMap TopologicalSpace Topology Topology.RelCWComplex TauCeti
open scoped unitInterval Topology Topology.Homotopy

namespace TopologicalComplexity

/-! ### 1. $q$-Connected Topological Spaces -/

section QConnected

/-- A topological space `X` is **$q$-connected** (`q : ℕ`) if it is nonempty and all homotopy
sets `HomotopyGroup (Fin n) X x` for `n ≤ q` and `x : X` are subsingletons (in particular `X` is
path-connected). -/
def IsQConnected (q : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ (n : ℕ), n ≤ q → ∀ x : X, Subsingleton (HomotopyGroup (Fin n) X x)

/-- Definitional unfolding of `IsQConnected q X`. -/
theorem isQConnected_def (q : ℕ) (X : Type*) [TopologicalSpace X] :
    IsQConnected q X ↔
      Nonempty X ∧ ∀ (n : ℕ), n ≤ q → ∀ x : X, Subsingleton (HomotopyGroup (Fin n) X x) := Iff.rfl

/-- Characterization of `IsQConnected q X`. -/
@[simp, grind =] theorem isQConnected_iff (q : ℕ) (X : Type*) [TopologicalSpace X] :
    IsQConnected q X ↔
      Nonempty X ∧ ∀ (n : ℕ), n ≤ q → ∀ x : X, Subsingleton (HomotopyGroup (Fin n) X x) := Iff.rfl

/-- A $q$-connected space is nonempty. -/
theorem IsQConnected.nonempty {q : ℕ} {X : Type*} [TopologicalSpace X]
    (h : IsQConnected q X) : Nonempty X := h.1

/-- In a $q$-connected space, every homotopy group `π_n(X, x)` with `n ≤ q` is a subsingleton. -/
theorem IsQConnected.subsingleton_homotopyGroup {q : ℕ} {X : Type*} [TopologicalSpace X]
    (h : IsQConnected q X) {n : ℕ} (hn : n ≤ q) (x : X) :
    Subsingleton (HomotopyGroup (Fin n) X x) := h.2 n hn x

/-- Monotonicity of $q$-connectedness: if `p ≤ q`, every $q$-connected space is $p$-connected. -/
theorem IsQConnected.mono {p q : ℕ} (hpq : p ≤ q) {X : Type*} [TopologicalSpace X]
    (h : IsQConnected q X) : IsQConnected p X :=
  ⟨h.1, fun n hn x ↦ h.2 n (hn.trans hpq) x⟩

/-- Every $q$-connected space (`q : ℕ`) is path-connected, from `n = 0`. -/
theorem IsQConnected.pathConnectedSpace {q : ℕ} {X : Type*} [TopologicalSpace X]
    (h : IsQConnected q X) : PathConnectedSpace X := by
  obtain ⟨x₀⟩ := h.1
  exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).mpr (h.2 0 (Nat.zero_le q) x₀)

end QConnected
end TopologicalComplexity

namespace ContinuousMap.HomotopyEquiv

/-- Homotopy equivalences preserve $q$-connectedness. -/
theorem isQConnected_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (q : ℕ) :
    TopologicalComplexity.IsQConnected q X ↔ TopologicalComplexity.IsQConnected q Y := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · refine ⟨⟨e.toFun hX.1.some⟩, fun n hn b ↦ ?_⟩
    exact ((HomotopyGroup.equivOfHomotopyEquiv (N := Fin n) e (e.invFun b)).trans
      (homotopyGroupEquivOfPath (N := Fin n) (e.right_inv.some.evalAt b))).subsingleton_congr.mp
      (hX.2 n hn (e.invFun b))
  · refine ⟨⟨e.invFun hY.1.some⟩, fun n hn a ↦ ?_⟩
    exact ((HomotopyGroup.equivOfHomotopyEquiv (N := Fin n) e.symm (e.toFun a)).trans
      (homotopyGroupEquivOfPath (N := Fin n)
        (e.symm.right_inv.some.evalAt a))).subsingleton_congr.mp (hY.2 n hn (e.toFun a))

end ContinuousMap.HomotopyEquiv

namespace TopologicalComplexity
section QConnected

/-- A binary product of $q$-connected spaces is $q$-connected. -/
theorem IsQConnected.prod {q : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsQConnected q X) (hY : IsQConnected q Y) : IsQConnected q (X × Y) := by
  refine ⟨⟨hX.1.some, hY.1.some⟩, fun n hn p ↦ ?_⟩
  have := hX.2 n hn p.1; have := hY.2 n hn p.2
  exact (HomotopyGroup.prodEquiv (N := Fin n) p.1 p.2).subsingleton_congr.mpr inferInstance

/-- The Euclidean unit sphere $S^d \subset \mathbb{R}^{d+1}$ ($d \ge 1$) is
$(d - 1)$-connected. -/
theorem isQConnected_sphere (d : ℕ) (hd : 1 ≤ d) :
    IsQConnected (d - 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  refine ⟨(NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype, fun n hn x ↦ ?_⟩
  exact subsingleton_homotopyGroup_sphere_of_lt
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1)
    (by simpa using (by omega : n < d)) x

end QConnected

/-! ### 2. CW Dimension and Homotopic CW Dimension -/

section CWDimension

/-- The cellular dimension `cwComplexDim C ∈ ℕ∞` of a CW complex `C : Set X`: the least `d : ℕ`
such that `C` has no cells in dimensions strictly above `d`, or `⊤` if `C` is
infinite-dimensional. -/
noncomputable def cwComplexDim {X : Type*} [TopologicalSpace X]
    (C : Set X) [CWComplex C] : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∀ n : ℕ, d < n → IsEmpty (RelCWComplex.cell C n)), (d : ℕ∞)

/-- Definitional unfolding of `cwComplexDim C`. -/
theorem cwComplexDim_def {X : Type*} [TopologicalSpace X]
    (C : Set X) [CWComplex C] :
    cwComplexDim C =
      ⨅ (d : ℕ) (_ : ∀ n : ℕ, d < n → IsEmpty (RelCWComplex.cell C n)), (d : ℕ∞) := rfl

/-- `cwComplexDim C ≤ d` holds if and only if `C` has no cells in any dimension `n > d`. -/
@[simp, grind =] theorem cwComplexDim_le_iff {X : Type*} [TopologicalSpace X]
    (C : Set X) [CWComplex C] (d : ℕ) :
    cwComplexDim C ≤ d ↔ ∀ n : ℕ, d < n → IsEmpty (RelCWComplex.cell C n) := by
  refine ⟨fun h n hdn ↦ ?_, fun h ↦ iInf₂_le d h⟩
  by_contra hne; obtain ⟨c⟩ := not_isEmpty_iff.mp hne
  have hge : ((d + 1 : ℕ) : ℕ∞) ≤ cwComplexDim C := by
    refine le_iInf₂ fun k hk ↦ ?_
    have hkd : d + 1 ≤ k := by by_contra hle; exact (hk n (by omega)).false c
    exact_mod_cast hkd
  exact not_lt_of_ge (hge.trans h) (Nat.cast_lt.mpr (lt_add_one d))

/-- With its standard CW structure (`TauCeti.sphereCWComplex`), the unit sphere $S^d$ ($d \ge 1$)
has cellular dimension at most $d$. -/
theorem cwComplexDim_sphere (d : ℕ) (_hd : 1 ≤ d) :
    let _ := sphereCWComplex (by simp : Fintype.card (Fin (d + 1)) = d + 1)
    cwComplexDim (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≤ d := by
  let h : Fintype.card (Fin (d + 1)) = d + 1 := by simp
  let _ := sphereCWComplex h
  rw [cwComplexDim_le_iff]
  exact fun n hn ↦ isEmpty_cell_sphereCWComplex h (by omega)

/-- The product of two finite CW complexes of dimensions at most `d₁` and `d₂` has cellular
dimension at most `d₁ + d₂`. -/
theorem cwComplexDim_prod_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (C : Set X) (D : Set Y) [CWComplex C] [CWComplex D]
    [RelCWComplex.Finite C] [RelCWComplex.Finite D] {d₁ d₂ : ℕ}
    (hC : cwComplexDim C ≤ d₁) (hD : cwComplexDim D ≤ d₂) :
    cwComplexDim (C ×ˢ D) ≤ d₁ + d₂ := by
  rw [cwComplexDim_le_iff] at hC hD
  rw [← Nat.cast_add, cwComplexDim_le_iff]
  refine fun n hn ↦ ⟨fun c ↦ ?_⟩
  obtain ⟨⟨⟨p, r⟩, hpr⟩, i, j⟩ := (cellProdEquiv n) c
  rw [Finset.mem_antidiagonal] at hpr
  rcases lt_or_ge d₁ p with hp | hp
  · exact (hC p hp).false i
  · exact (hD r (by omega)).false j

universe u

/-- The **homotopic CW-dimension** `homotopicDim Y ∈ ℕ∞` of a topological space `Y`: the
infimum of `cwComplexDim C` over all CW complexes `C` homotopy equivalent to `Y` in the same
universe, or `⊤` if `Y` does not have CW type. -/
noncomputable def homotopicDim (Y : Type u) [TopologicalSpace Y] : ℕ∞ :=
  ⨅ (U : Type u) (_ : TopologicalSpace U) (_ : T2Space U) (C : Set U) (_ : CWComplex C)
    (_ : Nonempty (Y ≃ₕ C)), cwComplexDim C

/-- Definitional unfolding of `homotopicDim Y`. -/
theorem homotopicDim_def (Y : Type u) [TopologicalSpace Y] :
    homotopicDim Y =
      ⨅ (U : Type u) (_ : TopologicalSpace U) (_ : T2Space U) (C : Set U) (_ : CWComplex C)
        (_ : Nonempty (Y ≃ₕ C)), cwComplexDim C := rfl

/-- Any homotopy equivalence `Y ≃ₕ C` with a CW complex `C` bounds `homotopicDim Y` by
`cwComplexDim C`. -/
theorem homotopicDim_le_of_homotopyEquiv {Y U : Type u} [TopologicalSpace Y]
    [TopologicalSpace U] [T2Space U] (C : Set U) [CWComplex C] (e : Y ≃ₕ C) :
    homotopicDim Y ≤ cwComplexDim C :=
  iInf₂_le_of_le U ‹_› <| iInf₂_le_of_le ‹_› C <| iInf₂_le_of_le ‹_› ⟨e⟩ le_rfl

end CWDimension
end TopologicalComplexity

namespace ContinuousMap.HomotopyEquiv

universe u

/-- Homotopy equivalences preserve `homotopicDim`. -/
theorem homotopicDim_eq {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₕ Z) :
    TopologicalComplexity.homotopicDim Y = TopologicalComplexity.homotopicDim Z := by
  have le_of (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] (f : A ≃ₕ B) :
      TopologicalComplexity.homotopicDim A ≤ TopologicalComplexity.homotopicDim B := by
    refine le_iInf₂ fun U _ ↦ le_iInf₂ fun _ C ↦ le_iInf₂ fun _ ⟨g⟩ ↦ ?_
    exact TopologicalComplexity.homotopicDim_le_of_homotopyEquiv C (f.trans g)
  exact le_antisymm (le_of Y Z e) (le_of Z Y e.symm)

end ContinuousMap.HomotopyEquiv

namespace TopologicalComplexity
section CWDimension

/-- The homotopic CW-dimension of the Euclidean unit sphere $S^d$ ($d \ge 1$) is at most $d$. -/
theorem homotopicDim_sphere_le (d : ℕ) (hd : 1 ≤ d) :
    homotopicDim (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≤ d := by
  let h : Fintype.card (Fin (d + 1)) = d + 1 := by simp
  let _ := sphereCWComplex h
  exact (homotopicDim_le_of_homotopyEquiv _ (ContinuousMap.HomotopyEquiv.refl _)).trans
    (cwComplexDim_sphere d hd)

end CWDimension

/-! ### 3. Cellular Compression and Dimensional Bounds for LS Category and TC -/

section CompressionAndBounds

universe u

/-- **Cellular compression of low-dimensional skeleta**: if `C : Set X` is a $q$-connected CW
complex, then for every `r ≤ q + 1`, the inclusion `skeletonLT C r ↪ C` is nullhomotopic. -/
theorem nullhomotopic_inclusion_skeletonLT_of_isQConnected {X : Type*}
    [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] {q r : ℕ}
    (hq : IsQConnected q C) (hr : r ≤ q + 1) :
    (ContinuousMap.inclusion (skeletonLT C (r : ℕ∞)).subset_complex).Nullhomotopic := by
  obtain ⟨c₀⟩ := hq.nonempty; have : PathConnectedSpace C := hq.pathConnectedSpace
  let S : Subcomplex C := skeletonLT C (r : ℕ∞)
  let incl : C(S, C) := ContinuousMap.inclusion S.subset_complex
  obtain ⟨g, hfg, hgrange⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (C := (S : Set X)) (D := ∅) (Y := TopCat.of C) (B := ({c₀} : Set C))
    (fun _ y ↦ ⟨c₀, mem_singleton c₀, PathConnectedSpace.joined y c₀⟩)
    (fun n hn b ↦ by
      obtain ⟨⟨j, hj⟩⟩ := hn
      have hnr : n + 1 < r := by
        rw [RelCWComplex.skeletonLT_I, Set.mem_ofPred_eq] at hj; exact Nat.cast_lt.mp hj
      let P := TopPair.ofSubset (X := TopCat.of C) ({c₀} : Set C)
      have : ContractibleSpace P.snd := inferInstanceAs (ContractibleSpace ({c₀} : Set C))
      let e : Option (Fin n) ≃ Fin (n + 1) :=
        Fintype.equivFinOfCardEq (by simp : Fintype.card (Option (Fin n)) = n + 1)
      exact RelHomotopyGroup.subsingleton_of_subsingleton_homotopyGroup
        HomotopyGroup.subsingleton_of_contractibleSpace
        ((HomotopyGroup.congrEquiv e).subsingleton_congr.mpr
          (hq.subsingleton_homotopyGroup (by omega) _)))
    incl (fun x hx ↦ absurd hx (notMem_empty _))
  refine ⟨c₀, hfg.homotopic.trans ?_⟩
  have hgeq : g = ContinuousMap.const S c₀ :=
    ContinuousMap.ext fun s ↦ mem_singleton_iff.mp (hgrange (mem_range_self s))
  rw [hgeq]; exact ContinuousMap.Homotopic.refl _

/-- **Cellular approximation**: every continuous map `f : C(C, D)` between CW complexes is
homotopic to a cellular map sending `skeletonLT C m` into `skeletonLT D m` for all `m : ℕ`. -/
private theorem exists_cellular_homotopic {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] (C : Set X) [CWComplex C] (D : Set Y) [CWComplex D]
    (f : C(C, D)) :
    ∃ g : C(C, D), f.Homotopic g ∧
      ∀ m : ℕ, MapsTo g {x : C | (x : X) ∈ skeletonLT C (m : ℕ∞)}
        {y : D | (y : Y) ∈ skeletonLT D (m : ℕ∞)} := by
  let S (m : ℕ) : Set D := {y : D | (y : Y) ∈ skeletonLT D (m : ℕ∞)}
  obtain ⟨g, hmaps, hrel⟩ := exists_homotopicRel_forall_mapsTo_skeletonLT S
    (fun m g hg ↦ by
      choose ψ hψ_rel hψ_mem using fun j : cell C m ↦
        exists_homotopicRel_skeletonLT_finrank (C := D) (E := Fin m → ℝ)
          (K := closedBall (0 : Fin m → ℝ) 1) (n := m)
          (isCompact_closedBall (0 : Fin m → ℝ) 1) (by simp) (g.comp (cellMap j))
      obtain ⟨g', hgg', hg'_cell⟩ := exists_homotopicRel_cellMap m g ψ fun j ↦
        (hψ_rel j).mono fun y hy ↦ by
          rw [mem_ofPred_eq, ContinuousMap.comp_apply]
          exact skeletonLT_mono (by exact_mod_cast m.le_succ)
            (hg (cellFrontier_subset_skeletonLT m j ⟨y, hy, by simp [cellMap_apply]⟩))
      refine ⟨g', hgg', fun x hx ↦ ?_⟩
      obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_or_exists_map hx
      · rw [mem_ofPred_eq, ← hgg'.fst_eq_snd hx']
        exact skeletonLT_mono (by exact_mod_cast m.le_succ) (hg hx')
      · have hxeq : x = cellMap j ⟨y, mem_closedBall_zero_iff.2 hy.le⟩ := by
          ext; rw [cellMap_apply]; exact hxy.symm
        rw [mem_ofPred_eq, hxeq, hg'_cell]
        exact hψ_mem j _)
    f (fun x hx ↦ absurd hx (notMem_empty _))
  exact ⟨g, hrel.homotopic, hmaps⟩

section Thickening

private noncomputable def skelStepRetract {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (m : ℕ) :
    C({y : skeletonLT C ((m + 1 : ℕ) : ℕ∞) |
        y ∈ interior (Subtype.val ⁻¹' skeletonNeighborhood C m :
          Set (skeletonLT C ((m + 1 : ℕ) : ℕ∞)))},
      skeletonLT C (m : ℕ∞)) :=
  { toFun := fun y ↦ ⟨(skeletonNeighborhoodEndpoint C m y.1 : X),
      skeletonNeighborhoodEndpoint_mem y.1
        (@interior_subset (skeletonLT C ((m + 1 : ℕ) : ℕ∞)) _
          (Subtype.val ⁻¹' skeletonNeighborhood C m) y.1 y.2)⟩
    continuous_toFun := by
      have hc : Continuous (fun y : {y : skeletonLT C ((m + 1 : ℕ) : ℕ∞) |
          y ∈ interior (Subtype.val ⁻¹' skeletonNeighborhood C m :
            Set (skeletonLT C ((m + 1 : ℕ) : ℕ∞)))} ↦
          (skeletonNeighborhoodEndpoint C m y.1 : X)) :=
        continuous_subtype_val.comp
          ((skeletonNeighborhoodEndpoint C m).continuous.comp continuous_subtype_val)
      exact hc.subtype_mk _ }

private noncomputable def thickenOpenSeq {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞))) :
    (j : ℕ) → Opens (skeletonLT C ((b + j : ℕ) : ℕ∞))
  | 0 => ⟨(U : Set _), U.isOpen⟩
  | j + 1 =>
    let N : Opens (skeletonLT C ((b + j + 1 : ℕ) : ℕ∞)) :=
      ⟨interior (Subtype.val ⁻¹' skeletonNeighborhood C (b + j)), isOpen_interior⟩
    ⟨Subtype.val '' ((Opens.comap (skelStepRetract C (b + j)) (thickenOpenSeq C b U j) :
        Opens N) : Set N),
      N.isOpen.isOpenMap_subtype_val _
        (Opens.comap (skelStepRetract C (b + j)) (thickenOpenSeq C b U j)).isOpen⟩

private lemma mem_thickenOpenSeq_succ_of_mem {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b j : ℕ) (U : Opens (skeletonLT C (b : ℕ∞)))
    (x : X) (hx : x ∈ (skeletonLT C ((b + j : ℕ) : ℕ∞) : Set X)) :
    (⟨x, skeletonLT_mono (by exact_mod_cast (b + j).le_succ) hx⟩ :
        skeletonLT C ((b + j + 1 : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U (j + 1) ↔
      (⟨x, hx⟩ : skeletonLT C ((b + j : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U j := by
  let x' : skeletonLT C ((b + j + 1 : ℕ) : ℕ∞) :=
    ⟨x, skeletonLT_mono (by exact_mod_cast (b + j).le_succ) hx⟩
  have hxN : x' ∈ interior (Subtype.val ⁻¹' skeletonNeighborhood C (b + j) :
      Set (skeletonLT C ((b + j + 1 : ℕ) : ℕ∞))) :=
    skeletonLT_subset_interior_skeletonNeighborhood C (b + j) hx
  have hret : skelStepRetract C (b + j) ⟨x', hxN⟩ = ⟨x, hx⟩ :=
    Subtype.ext (congrArg (Subtype.val : skeletonLT C ((b + j + 1 : ℕ) : ℕ∞) → X)
      (skeletonNeighborhoodEndpoint_apply_of_mem x' hx))
  refine ⟨?_, fun h ↦ ⟨⟨x', hxN⟩, by simpa [Opens.mem_comap, hret] using h, rfl⟩⟩
  rintro ⟨⟨y, hyN⟩, hyW, hyx⟩
  have hyx' : y = x' := Subtype.ext (congrArg Subtype.val hyx)
  subst hyx'
  simpa [Opens.mem_comap, hret] using hyW

private lemma mem_thickenOpenSeq_add_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞)))
    (j k : ℕ) (x : X) (hx : x ∈ (skeletonLT C ((b + j : ℕ) : ℕ∞) : Set X)) :
    (⟨x, skeletonLT_mono (by exact_mod_cast Nat.add_le_add_left (Nat.le_add_right j k) b) hx⟩ :
        skeletonLT C ((b + (j + k) : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U (j + k) ↔
      (⟨x, hx⟩ : skeletonLT C ((b + j : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hx' : x ∈ (skeletonLT C ((b + (j + k) : ℕ) : ℕ∞) : Set X) :=
      skeletonLT_mono (by exact_mod_cast Nat.add_le_add_left (Nat.le_add_right j k) b) hx
    have hstep := mem_thickenOpenSeq_succ_of_mem C b (j + k) U x hx'
    exact hstep.trans ih

private noncomputable def thickenSet {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞))) : Set C :=
  {c : C | ∃ (j : ℕ) (hj : (c : X) ∈ (skeletonLT C ((b + j : ℕ) : ℕ∞) : Set X)),
    (⟨c.1, hj⟩ : skeletonLT C ((b + j : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U j}

private lemma isOpen_thickenSet {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞))) :
    IsOpen (thickenSet C b U) := by
  rw [← isClosed_compl_iff]
  have hclosed : IsClosed (Subtype.val '' (thickenSet C b U)ᶜ : Set X) := by
    refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := C)
      (image_subset_iff.mpr fun c _ ↦ c.2) (by simp) fun n _ j ↦ Or.inr ?_
    have hcell_sub : closedCell (C := C) n j ⊆ (skeletonLT C ((b + (n + 1) : ℕ) : ℕ∞) : Set X) :=
      (closedCell_subset_skeletonLT n j).trans
        (skeletonLT_mono (by exact_mod_cast (by omega : n + 1 ≤ b + (n + 1))))
    let inclCell : C(closedCell (C := C) n j, skeletonLT C ((b + (n + 1) : ℕ) : ℕ∞)) :=
      ⟨fun x ↦ ⟨x.1, hcell_sub x.2⟩, continuous_subtype_val.subtype_mk _⟩
    have heq : Subtype.val '' (thickenSet C b U)ᶜ ∩ closedCell (C := C) n j =
        Subtype.val '' ((inclCell ⁻¹' (thickenOpenSeq C b U (n + 1) : Set _))ᶜ) := by
      ext x
      simp only [mem_inter_iff, mem_image, mem_compl_iff, thickenSet, mem_ofPred_eq,
        mem_preimage, inclCell, ContinuousMap.coe_mk]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨c, hcW, rfl⟩, hxcell⟩
        refine ⟨⟨c.1, hxcell⟩, fun hmem ↦ hcW ⟨n + 1, hcell_sub hxcell, hmem⟩, rfl⟩
      · rintro ⟨⟨x, hxcell⟩, hnot, rfl⟩
        refine ⟨⟨⟨x, closedCell_subset_complex n j hxcell⟩, fun ⟨k, hk, hmem⟩ ↦ hnot ?_, rfl⟩,
          hxcell⟩
        rcases le_total k (n + 1) with hle | hle
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
          have h1 := (mem_thickenOpenSeq_add_iff C b U k d x hk).mpr hmem
          have h2 : ∀ (m : ℕ) (_ : k + d = m)
              (hx' : x ∈ (skeletonLT C ((b + m : ℕ) : ℕ∞) : Set X)),
              (⟨x, hx'⟩ : skeletonLT C ((b + m : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U m := by
            rintro m rfl hx'; exact h1
          exact h2 (n + 1) hd.symm (hcell_sub hxcell)
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          exact (mem_thickenOpenSeq_add_iff C b U (n + 1) d x (hcell_sub hxcell)).mp hmem
    rw [heq]
    have : CompactSpace (closedCell (C := C) n j) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Fin n → ℝ) 1 |>.image_of_continuousOn
        (continuousOn n j))
    exact (((thickenOpenSeq C b U (n + 1)).isOpen.preimage inclCell.continuous).isClosed_compl
      |>.isCompact.image continuous_subtype_val).isClosed
  have hpre : (Subtype.val : C → X) ⁻¹' (Subtype.val '' (thickenSet C b U)ᶜ) =
      (thickenSet C b U)ᶜ :=
    preimage_image_eq _ Subtype.val_injective
  rw [← hpre]
  exact hclosed.preimage continuous_subtype_val

private lemma subset_thickenSet {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞))) :
    Subtype.val ⁻¹' (Subtype.val '' (U : Set (skeletonLT C (b : ℕ∞)))) ⊆ thickenSet C b U := by
  rintro c ⟨u, huU, huc⟩
  have hcb : (c : X) ∈ (skeletonLT C ((b + 0 : ℕ) : ℕ∞) : Set X) := by
    simp [← huc]
  refine ⟨0, hcb, ?_⟩
  have hueq : (⟨c.1, hcb⟩ : skeletonLT C ((b + 0 : ℕ) : ℕ∞)) = u := Subtype.ext huc.symm
  rw [hueq]
  exact huU

private def backParam (j : ℕ) : C(I, I) :=
  ⟨fun t ↦ projIcc 0 1 zero_le_one ((2 : ℝ) ^ (j + 2) * (t : ℝ) - 1),
    continuous_projIcc.comp (by fun_prop)⟩

private lemma backParam_zero_of_le {j : ℕ} {t : I} (ht : (t : ℝ) ≤ (2⁻¹ : ℝ) ^ (j + 2)) :
    backParam j t = 0 := by
  refine projIcc_of_le_left zero_le_one ?_
  have h : (2 : ℝ) ^ (j + 2) * (2⁻¹ : ℝ) ^ (j + 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hmul : (2 : ℝ) ^ (j + 2) * (t : ℝ) ≤ 1 := by
    calc (2 : ℝ) ^ (j + 2) * (t : ℝ) ≤ (2 : ℝ) ^ (j + 2) * (2⁻¹ : ℝ) ^ (j + 2) := by gcongr
      _ = 1 := h
  linarith

private lemma backParam_one_of_ge {j : ℕ} {t : I} (ht : (2⁻¹ : ℝ) ^ (j + 1) ≤ (t : ℝ)) :
    backParam j t = 1 := by
  refine projIcc_of_right_le zero_le_one ?_
  have h : (2 : ℝ) ^ (j + 2) * (2⁻¹ : ℝ) ^ (j + 1) = 2 := by
    rw [pow_succ', mul_assoc, ← mul_pow]
    norm_num
  have hmul : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 2) * (t : ℝ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (j + 2) * (2⁻¹ : ℝ) ^ (j + 1) := h.symm
      _ ≤ (2 : ℝ) ^ (j + 2) * (t : ℝ) := by gcongr
  linarith

private lemma thickenOpenSeq_succ_choose {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b j : ℕ) (U : Opens (skeletonLT C (b : ℕ∞)))
    (y : (thickenOpenSeq C b U (j + 1) : Set _)) :
    ∃ hyN : y.1 ∈ interior (Subtype.val ⁻¹' skeletonNeighborhood C (b + j) :
        Set (skeletonLT C ((b + j + 1 : ℕ) : ℕ∞))),
      skelStepRetract C (b + j) ⟨y.1, hyN⟩ ∈ thickenOpenSeq C b U j := by
  obtain ⟨⟨z, hzN⟩, hzW, hzy⟩ := y.2
  have hzy' : z = y.1 := Subtype.ext (congrArg Subtype.val hzy)
  subst hzy'
  exact ⟨hzN, hzW⟩

private noncomputable def thickenHomotopySeqFun {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞))) :
    (j : ℕ) → I × (thickenOpenSeq C b U j : Set (skeletonLT C ((b + j : ℕ) : ℕ∞))) → C
  | 0, p => ⟨p.2.1.1, (skeletonLT C (b : ℕ∞)).subset_complex p.2.1.2⟩
  | j + 1, p =>
    if (p.1 : ℝ) ≤ (2⁻¹ : ℝ) ^ (j + 1) then
      ⟨(skeletonNeighborhoodHomotopy C (b + j) (backParam j p.1, p.2.1) : X),
        (skeletonLT C (((b + j) + 1 : ℕ) : ℕ∞)).subset_complex
          (skeletonNeighborhoodHomotopy C (b + j) (backParam j p.1, p.2.1)).2⟩
    else
      thickenHomotopySeqFun C b U j (p.1, ⟨skelStepRetract C (b + j)
        ⟨p.2.1, (thickenOpenSeq_succ_choose C b j U p.2).choose⟩,
        (thickenOpenSeq_succ_choose C b j U p.2).choose_spec⟩)

private lemma thickenHomotopySeqFun_apply_of_le {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞)))
    (j : ℕ) (z : (thickenOpenSeq C b U j : Set (skeletonLT C ((b + j : ℕ) : ℕ∞))))
    (t : I) (ht : (t : ℝ) ≤ (2⁻¹ : ℝ) ^ (j + 1)) :
    thickenHomotopySeqFun C b U j (t, z) = ⟨z.1.1, (skeletonLT C _).subset_complex z.1.2⟩ := by
  cases j with
  | zero => rfl
  | succ j =>
    dsimp only [thickenHomotopySeqFun]
    split_ifs with hle
    · rw [Subtype.ext_iff]
      dsimp only
      rw [backParam_zero_of_le ht, (skeletonNeighborhoodHomotopy C (b + j)).apply_zero]
      rfl
    · exact absurd (ht.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) hle

private lemma continuous_thickenHomotopySeqFun {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞))) :
    ∀ j : ℕ, Continuous (thickenHomotopySeqFun C b U j)
  | 0 => by
    dsimp only [thickenHomotopySeqFun]
    fun_prop
  | j + 1 => by
    dsimp only [thickenHomotopySeqFun]
    have hprev_cont := continuous_thickenHomotopySeqFun C b U j
    refine Continuous.if_le (by fun_prop)
      (hprev_cont.comp (continuous_fst.prodMk
        (((skelStepRetract C (b + j)).continuous.comp
          ((continuous_subtype_val.comp continuous_snd).subtype_mk
            fun p ↦ (thickenOpenSeq_succ_choose C b j U p.2).choose)).subtype_mk
              fun p ↦ (thickenOpenSeq_succ_choose C b j U p.2).choose_spec)))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp ↦ ?_
    have hp1 : backParam j p.1 = 1 := backParam_one_of_ge hp.ge
    rw [Subtype.ext_iff]
    dsimp only
    rw [hp1, (skeletonNeighborhoodHomotopy C (b + j)).apply_one,
      thickenHomotopySeqFun_apply_of_le C b U j _ p.1 hp.le]
    dsimp only [skelStepRetract]
    rfl

private noncomputable def thickenHomotopySeq {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞)))
    (j : ℕ) : C(I × (thickenOpenSeq C b U j : Set (skeletonLT C ((b + j : ℕ) : ℕ∞))), C) :=
  ⟨thickenHomotopySeqFun C b U j, continuous_thickenHomotopySeqFun C b U j⟩

private lemma thickenHomotopySeq_apply_of_le {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞)))
    (j : ℕ) (x : X) (hj : x ∈ (skeletonLT C ((b + j : ℕ) : ℕ∞) : Set X))
    (hmem : (⟨x, hj⟩ : skeletonLT C ((b + j : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U j)
    (t : I) (ht : (t : ℝ) ≤ (2⁻¹ : ℝ) ^ (j + 1)) :
    thickenHomotopySeq C b U j (t, ⟨⟨x, hj⟩, hmem⟩) =
      ⟨x, (skeletonLT C _).subset_complex hj⟩ :=
  thickenHomotopySeqFun_apply_of_le C b U j ⟨⟨x, hj⟩, hmem⟩ t ht

private lemma thickenHomotopySeq_apply_one_mem {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞))) :
    ∀ (j : ℕ) (x : X) (hj : x ∈ (skeletonLT C ((b + j : ℕ) : ℕ∞) : Set X))
      (hmem : (⟨x, hj⟩ : skeletonLT C ((b + j : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U j),
      ∃ hu : (thickenHomotopySeq C b U j (1, ⟨⟨x, hj⟩, hmem⟩) : X) ∈
          (skeletonLT C (b : ℕ∞) : Set X),
        (⟨(thickenHomotopySeq C b U j (1, ⟨⟨x, hj⟩, hmem⟩) : X), hu⟩ :
          skeletonLT C (b : ℕ∞)) ∈ U
  | 0, x, hj, hmem => by
    simp only [thickenHomotopySeq, thickenHomotopySeqFun, thickenOpenSeq] at hmem ⊢
    exact ⟨hj, hmem⟩
  | j + 1, x, hj, hmem => by
    have hnot : ¬ ((1 : I) : ℝ) ≤ (2⁻¹ : ℝ) ^ (j + 1) := by
      have hlt : (2⁻¹ : ℝ) ^ (j + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have h1 : ((1 : I) : ℝ) = 1 := rfl
      rw [h1]
      linarith
    simp only [thickenHomotopySeq, thickenHomotopySeqFun, ContinuousMap.coe_mk]
    split_ifs with hle
    · exact absurd hle hnot
    · exact thickenHomotopySeq_apply_one_mem C b U j _ _ _

private lemma thickenHomotopySeq_coh {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (b : ℕ) (U : Opens (skeletonLT C (b : ℕ∞))) :
    ∀ (j k : ℕ) (_hk : k ≤ j) (x : X)
      (hjk : x ∈ (skeletonLT C ((b + k : ℕ) : ℕ∞) : Set X))
      (hj : x ∈ (skeletonLT C ((b + j : ℕ) : ℕ∞) : Set X))
      (hmem_k : (⟨x, hjk⟩ : skeletonLT C ((b + k : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U k)
      (hmem_j : (⟨x, hj⟩ : skeletonLT C ((b + j : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U j)
      (t : I),
      thickenHomotopySeq C b U j (t, ⟨⟨x, hj⟩, hmem_j⟩) =
        thickenHomotopySeq C b U k (t, ⟨⟨x, hjk⟩, hmem_k⟩)
  | 0, k, hk, _, _, _, _, _, _ => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rfl
  | j + 1, k, hk, x, hjk, hj, hmem_k, hmem_j, t => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hkj : k ≤ j := Nat.lt_succ_iff.mp hlt
      have hxj : x ∈ (skeletonLT C ((b + j : ℕ) : ℕ∞) : Set X) :=
        skeletonLT_mono (by exact_mod_cast Nat.add_le_add_left hkj b) hjk
      have hmem_prev : (⟨x, hxj⟩ : skeletonLT C ((b + j : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U j :=
        (mem_thickenOpenSeq_succ_of_mem C b j U x hxj).mp hmem_j
      have hstep : thickenHomotopySeq C b U (j + 1) (t, ⟨⟨x, hj⟩, hmem_j⟩) =
          thickenHomotopySeq C b U j (t, ⟨⟨x, hxj⟩, hmem_prev⟩) := by
        simp only [thickenHomotopySeq, thickenHomotopySeqFun, ContinuousMap.coe_mk]
        split_ifs with ht
        · rw [Subtype.ext_iff]
          dsimp only
          rw [skeletonNeighborhoodHomotopy_apply_of_mem _ _ hxj,
            thickenHomotopySeqFun_apply_of_le C b U j ⟨⟨x, hxj⟩, hmem_prev⟩ t ht]
        · have hret_eq : skelStepRetract C (b + j)
              ⟨⟨x, hj⟩, (thickenOpenSeq_succ_choose C b j U ⟨⟨x, hj⟩, hmem_j⟩).choose⟩ =
              ⟨x, hxj⟩ :=
            Subtype.ext (congrArg (Subtype.val : skeletonLT C ((b + j + 1 : ℕ) : ℕ∞) → X)
              (skeletonNeighborhoodEndpoint_apply_of_mem _ hxj))
          congr 1
          exact Prod.ext rfl (Subtype.ext hret_eq)
      exact hstep.trans (thickenHomotopySeq_coh C b U j k hkj x hjk hxj hmem_k hmem_prev t)

private lemma exists_mem_openCell_of_mem {X : Type*} [TopologicalSpace X]
    {C : Set X} [CWComplex C] {x : X} (hx : x ∈ C) :
    ∃ (n : ℕ) (j : cell C n), x ∈ openCell n j := by
  rw [← RelCWComplex.union_iUnion_openCell_eq_complex (C := C), empty_union, mem_iUnion₂] at hx
  exact hx

private lemma exists_isOpen_superset_nullhomotopic_of_skeletonLT {X : Type*}
    [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] (b : ℕ)
    (U : Opens (skeletonLT C (b : ℕ∞)))
    (hU : ((ContinuousMap.inclusion (skeletonLT C (b : ℕ∞)).subset_complex).comp
      (ContinuousMap.subtypeVal (U : Set (skeletonLT C (b : ℕ∞))))).Nullhomotopic) :
    ∃ W : Set C, IsOpen W ∧
      Subtype.val ⁻¹' (Subtype.val '' (U : Set (skeletonLT C (b : ℕ∞)))) ⊆ W ∧
      (ContinuousMap.subtypeVal W).Nullhomotopic := by
  let W := thickenSet C b U
  have hWopen : IsOpen W := isOpen_thickenSet C b U
  let Φ_fun : I × W → C := fun p ↦
    let j := p.2.2.choose
    let hj := p.2.2.choose_spec.choose
    let hmem : (⟨p.2.1.1, hj⟩ : skeletonLT C ((b + j : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U j :=
      p.2.2.choose_spec.choose_spec
    thickenHomotopySeq C b U j (p.1, ⟨⟨p.2.1.1, hj⟩, hmem⟩)
  have hΦ_eq (j : ℕ) (w : W) (hj : (w.1 : X) ∈ (skeletonLT C ((b + j : ℕ) : ℕ∞) : Set X))
      (hmem : (⟨w.1.1, hj⟩ : skeletonLT C ((b + j : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U j) (t : I) :
      Φ_fun (t, w) = thickenHomotopySeq C b U j (t, ⟨⟨w.1.1, hj⟩, hmem⟩) := by
    let k := w.2.choose
    let hk := w.2.choose_spec.choose
    let hmem_k : (⟨w.1.1, hk⟩ : skeletonLT C ((b + k : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U k :=
      w.2.choose_spec.choose_spec
    rcases le_total k j with hle | hle
    · exact (thickenHomotopySeq_coh C b U j k hle w.1.1 hk hj hmem_k hmem t).symm
    · exact thickenHomotopySeq_coh C b U k j hle w.1.1 hj hk hmem hmem_k t
  have hΦ_cont : Continuous Φ_fun := by
    rw [continuous_iff_isClosed]
    intro F hF
    let B : Set (I × C) := (univ ×ˢ Wᶜ) ∪ (Prod.map id Subtype.val) '' (Φ_fun ⁻¹' F)
    have hB : IsClosed B := by
      let f : (Σ (p : Σ n, cell C n), closedCell (C := C) p.1 p.2) → C :=
        fun ⟨⟨n, i⟩, x⟩ ↦ ⟨x.1, closedCell_subset_complex n i x.2⟩
      have hf_quot : Topology.IsQuotientMap f := by
        rw [Topology.isQuotientMap_iff, isCoinducing_iff]
        refine ⟨fun s ↦ ⟨fun hpre ↦ ?_, fun hs ↦ hs.preimage
            (continuous_sigma fun ⟨n, i⟩ ↦ continuous_subtype_val.subtype_mk _)⟩,
          fun c ↦ ?_⟩
        · rw [← isClosed_compl_iff]
          have hcl : IsClosed (Subtype.val '' (sᶜ) : Set X) := by
            refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := C)
              (image_subset_iff.mpr fun c _ ↦ c.2) (by simp) fun n _ i ↦ Or.inr ?_
            let emb : closedCell (C := C) n i →
                Σ (p : Σ m, cell C m), closedCell (C := C) p.1 p.2 :=
              fun x ↦ ⟨⟨n, i⟩, x⟩
            have heq_cell : Subtype.val '' (sᶜ) ∩ closedCell (C := C) n i =
                Subtype.val '' (emb ⁻¹' (f ⁻¹' s)ᶜ) := by
              ext x
              simp only [mem_inter_iff, mem_image, mem_compl_iff, mem_preimage, f, emb]
              exact ⟨fun ⟨⟨c, hcs, hcx⟩, hxcell⟩ ↦ ⟨⟨c.1, hcx ▸ hxcell⟩, hcs, hcx⟩,
                fun ⟨⟨y, hxcell⟩, hcs, hyx⟩ ↦
                  ⟨⟨⟨y, closedCell_subset_complex n i hxcell⟩, hcs, hyx⟩, hyx ▸ hxcell⟩⟩
            rw [heq_cell]
            have : CompactSpace (closedCell (C := C) n i) :=
              isCompact_iff_compactSpace.mp
                (isCompact_closedBall (0 : Fin n → ℝ) 1 |>.image_of_continuousOn (continuousOn n i))
            exact ((hpre.isClosed_compl.preimage
              (continuous_sigmaMk (i := (⟨n, i⟩ : Σ m, cell C m)))).isCompact.image
              continuous_subtype_val).isClosed
          rw [← preimage_image_eq (sᶜ) Subtype.val_injective]
          exact hcl.preimage continuous_subtype_val
        · obtain ⟨n, i, hx⟩ := exists_mem_openCell_of_mem c.2
          exact ⟨⟨⟨n, i⟩, ⟨c.1, openCell_subset_closedCell n i hx⟩⟩, Subtype.ext rfl⟩
      rw [← isOpen_compl_iff, ← continuous_Prop]
      refine hf_quot.continuous_lift_prod_right ?_
      rw [continuous_Prop, isOpen_prod_iff]
      rintro t ⟨⟨n, i⟩, x⟩ hmem
      have hcell_sub : closedCell (C := C) n i ⊆
          (skeletonLT C ((b + (n + 1) : ℕ) : ℕ∞) : Set X) :=
        (closedCell_subset_skeletonLT n i).trans
          (skeletonLT_mono (by exact_mod_cast (by omega : n + 1 ≤ b + (n + 1))))
      let inclCell : C(closedCell (C := C) n i, skeletonLT C ((b + (n + 1) : ℕ) : ℕ∞)) :=
        ⟨fun y ↦ ⟨y.1, hcell_sub y.2⟩, continuous_subtype_val.subtype_mk _⟩
      let S_cell : Set (I × closedCell (C := C) n i) :=
        {p | inclCell p.2 ∈ thickenOpenSeq C b U (n + 1)}
      have hS_open : IsOpen S_cell :=
        (thickenOpenSeq C b U (n + 1)).isOpen.preimage (inclCell.continuous.comp continuous_snd)
      let ψ_cell : C(S_cell, C) :=
        (thickenHomotopySeq C b U (n + 1)).comp
          ⟨fun p ↦ (p.1.1, ⟨inclCell p.1.2, p.2⟩),
            continuous_fst.comp continuous_subtype_val |>.prodMk
              ((inclCell.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
                fun p ↦ p.2)⟩
      let U_cell : Set (I × closedCell (C := C) n i) := {q | (q.1, f ⟨⟨n, i⟩, q.2⟩) ∈ Bᶜ}
      have hU_eq : U_cell = Subtype.val '' (ψ_cell ⁻¹' Fᶜ) := by
        ext ⟨t', y⟩
        simp only [U_cell, B, f, mem_ofPred_eq, mem_compl_iff, mem_union, mem_prod, mem_univ,
          true_and, not_or, not_not, mem_image, mem_preimage, Subtype.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨hcW, hnotF⟩
          have hmem_n : inclCell y ∈ thickenOpenSeq C b U (n + 1) := by
            obtain ⟨k, hk, hmem_k⟩ := hcW
            rcases le_total k (n + 1) with hle | hle
            · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
              have hsubst : ∀ (m : ℕ) (hm : n + 1 = m)
                  (hym : y.1 ∈ (skeletonLT C ((b + m : ℕ) : ℕ∞) : Set X)),
                  (⟨y.1, hym⟩ : skeletonLT C ((b + m : ℕ) : ℕ∞)) ∈ thickenOpenSeq C b U m →
                  inclCell y ∈ thickenOpenSeq C b U (n + 1) := by
                rintro _ rfl _ h; exact h
              exact hsubst (k + d) hd _ ((mem_thickenOpenSeq_add_iff C b U k d y.1 hk).mpr hmem_k)
            · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
              exact (mem_thickenOpenSeq_add_iff C b U (n + 1) d y.1 (hcell_sub y.2)).mp hmem_k
          refine ⟨(t', y), hmem_n, fun hψF ↦ hnotF ⟨(t', ⟨⟨y.1, closedCell_subset_complex n i y.2⟩,
            hcW⟩), ?_, rfl⟩, rfl⟩
          dsimp only [ψ_cell, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hψF
          rwa [hΦ_eq (n + 1) _ (hcell_sub y.2) hmem_n t']
        · rintro ⟨⟨t'', y'⟩, hmem_n, hnotψF, rfl, rfl⟩
          have hmem_n' : inclCell y ∈ thickenOpenSeq C b U (n + 1) := hmem_n
          have hcW : (⟨y.1, closedCell_subset_complex n i y.2⟩ : C) ∈ W :=
            ⟨n + 1, hcell_sub y.2, hmem_n'⟩
          refine ⟨hcW, ?_⟩
          rintro ⟨⟨t''', w⟩, hwF, hpeq⟩
          simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hpeq
          obtain ⟨rfl, hw_eq⟩ := hpeq
          obtain rfl : w = ⟨⟨y.1, closedCell_subset_complex n i y.2⟩, hcW⟩ := Subtype.ext hw_eq
          apply hnotψF
          dsimp only [ψ_cell, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          rw [hΦ_eq (n + 1) ⟨⟨y.1, closedCell_subset_complex n i y.2⟩, hcW⟩
            (hcell_sub y.2) hmem_n' t'''] at hwF
          exact hwF
      have hU_open : IsOpen U_cell := by
        rw [hU_eq]
        exact hS_open.isOpenMap_subtype_val _ (hF.isOpen_compl.preimage ψ_cell.continuous)
      obtain ⟨u, v₀, hu, hv₀, htu, hxv₀, huv₀⟩ := isOpen_prod_iff.mp hU_open t x hmem
      refine ⟨u, Sigma.mk (⟨n, i⟩ : Σ m, cell C m) '' v₀, hu, ?_, htu, ⟨x, hxv₀, rfl⟩, ?_⟩
      · rw [isOpen_sigma_iff]
        intro p'
        by_cases hp : p' = ⟨n, i⟩
        · subst hp
          rw [preimage_image_eq _ sigma_mk_injective]
          exact hv₀
        · have hempty : ((fun z : closedCell (C := C) p'.1 p'.2 ↦
              (⟨p', z⟩ : Σ q : Σ m, cell C m, closedCell (C := C) q.1 q.2)) ⁻¹'
              (Sigma.mk (⟨n, i⟩ : Σ m, cell C m) '' v₀)) = ∅ := by
            ext z
            simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
            exact fun _ _ hsig ↦ hp (Sigma.mk.inj_iff.1 hsig).1.symm
          rw [hempty]
          exact isOpen_empty
      · rintro ⟨t', ⟨⟨n', i'⟩, z'⟩⟩ ⟨ht', y', hy', hp'⟩
        obtain ⟨hp_eq, hy_eq⟩ := Sigma.mk.inj_iff.1 hp'
        obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1 hp_eq
        obtain rfl := eq_of_heq hy_eq
        exact huv₀ (mk_mem_prod ht' hy')
    have hpre : (Prod.map id Subtype.val : I × W → I × C) ⁻¹' B = Φ_fun ⁻¹' F := by
      ext ⟨t, w⟩
      simp only [B, mem_preimage, mem_union, mem_prod, mem_univ, true_and, mem_compl_iff,
        w.2, not_true_eq_false, false_or, mem_image, Prod.map_apply, id_eq]
      exact ⟨fun ⟨⟨t', w'⟩, hwF, hp_eq⟩ ↦ by
        obtain ⟨rfl, hw_eq⟩ := Prod.mk.inj hp_eq
        obtain rfl : w' = w := Subtype.ext hw_eq
        exact hwF, fun h ↦ ⟨(t, w), h, rfl⟩⟩
    rw [← hpre]; exact hB.preimage (continuous_id.prodMap continuous_subtype_val)
  let Φ : C(I × W, C) := ⟨Φ_fun, hΦ_cont⟩
  have hΦ_zero (w : W) : Φ (0, w) = ContinuousMap.subtypeVal W w :=
    thickenHomotopySeq_apply_of_le C b U w.2.choose w.1.1 w.2.choose_spec.choose
      w.2.choose_spec.choose_spec 0 (by positivity)
  have hΦ_one_mem (w : W) :
      ∃ hu : (Φ (1, w) : X) ∈ (skeletonLT C (b : ℕ∞) : Set X),
        (⟨(Φ (1, w) : X), hu⟩ : skeletonLT C (b : ℕ∞)) ∈ U :=
    thickenHomotopySeq_apply_one_mem C b U w.2.choose w.1.1 w.2.choose_spec.choose
      w.2.choose_spec.choose_spec
  let π : C(W, U) :=
    ⟨fun w ↦ ⟨⟨(Φ (1, w) : X), (hΦ_one_mem w).choose⟩, (hΦ_one_mem w).choose_spec⟩,
      ((continuous_subtype_val.comp (Φ.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _).subtype_mk _⟩
  let inclU : C(U, C) :=
    (ContinuousMap.inclusion (skeletonLT C (b : ℕ∞)).subset_complex).comp
      (ContinuousMap.subtypeVal (U : Set (skeletonLT C (b : ℕ∞))))
  have hhom : (ContinuousMap.subtypeVal W).Homotopic (inclU.comp π) :=
    ⟨⟨Φ, hΦ_zero, fun _ ↦ rfl⟩⟩
  refine ⟨W, hWopen, subset_thickenSet C b U, ?_⟩
  obtain ⟨c₀, ⟨H₀⟩⟩ := hU
  exact ⟨c₀, hhom.trans ⟨H₀.compContinuousMap π⟩⟩

end Thickening

section FiniteSubcomplexAndIterProd

private noncomputable def cellClosureSet {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] : (n : ℕ) → cell C n → Set (Σ m, cell C m)
  | 0, j => {⟨0, j⟩}
  | n + 1, j =>
    let I₀ := (CWComplex.cellFrontier_subset_finite_closedCell (C := C) (n + 1) j).choose
    insert ⟨n + 1, j⟩ (⋃ (m < n + 1) (i ∈ I₀ m), cellClosureSet C m i)

private lemma self_mem_cellClosureSet {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (n : ℕ) (j : cell C n) :
    ⟨n, j⟩ ∈ cellClosureSet C n j := by
  cases n <;> simp [cellClosureSet]

private lemma finite_cellClosureSet {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] :
    ∀ (n : ℕ) (j : cell C n), (cellClosureSet C n j).Finite := by
  intro n
  refine Nat.strong_induction_on n fun n ih j ↦ ?_
  cases n with
  | zero => simp [cellClosureSet]
  | succ n =>
    let I₀ := (CWComplex.cellFrontier_subset_finite_closedCell (C := C) (n + 1) j).choose
    have hunion : (⋃ (m < n + 1) (i ∈ I₀ m), cellClosureSet C m i).Finite :=
      (Set.finite_lt_nat (n + 1)).biUnion fun m hm ↦
        (I₀ m).finite_toSet.biUnion fun i _ ↦ ih m hm i
    simpa [cellClosureSet] using hunion.insert ⟨n + 1, j⟩

private lemma cellClosureSet_trans {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] :
    ∀ {n m : ℕ} {j : cell C n} {i : cell C m},
      ⟨m, i⟩ ∈ cellClosureSet C n j → cellClosureSet C m i ⊆ cellClosureSet C n j
  | 0, m, j, i, hmem => by
    simp only [cellClosureSet, mem_singleton_iff] at hmem
    obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hmem
    obtain rfl := eq_of_heq hi
    exact Subset.rfl
  | n + 1, m, j, i, hmem => by
    simp only [cellClosureSet, mem_insert_iff, mem_iUnion, exists_prop] at hmem
    rcases hmem with hself | ⟨r, hr, k, hkI, hmem_r⟩
    · obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hself
      obtain rfl := eq_of_heq hi
      exact Subset.rfl
    · refine (cellClosureSet_trans C hmem_r).trans fun a ha ↦ ?_
      simp only [cellClosureSet, mem_insert_iff, mem_iUnion, exists_prop]
      exact Or.inr ⟨r, hr, k, hkI, ha⟩

private lemma cellFrontier_subset_cellClosureSet {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] :
    ∀ {n m : ℕ} {j : cell C n} {i : cell C m},
      ⟨m, i⟩ ∈ cellClosureSet C n j →
      cellFrontier (C := C) m i ⊆
        ⋃ (r < m) (k : cell C r) (_ : ⟨r, k⟩ ∈ cellClosureSet C n j),
          closedCell (C := C) r k
  | 0, m, j, i, hmem => by
    simp only [cellClosureSet, mem_singleton_iff] at hmem
    obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.1 hmem
    intro x hx
    obtain ⟨y, hy, _⟩ := hx
    exact ((sphere_eq_empty_of_subsingleton one_ne_zero).subset hy).elim
  | n + 1, m, j, i, hmem => by
    simp only [cellClosureSet, mem_insert_iff, mem_iUnion, exists_prop] at hmem
    rcases hmem with hself | ⟨r, hr, k, hkI, hmem_r⟩
    · obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hself
      obtain rfl := eq_of_heq hi.symm
      have hfront :=
        (CWComplex.cellFrontier_subset_finite_closedCell (C := C) (n + 1) j).choose_spec
      intro x hx
      obtain ⟨r, hr, h2⟩ := mem_iUnion₂.1 (hfront hx)
      obtain ⟨k, hkI, hxcell⟩ := mem_iUnion₂.1 h2
      have hk_mem : ⟨r, k⟩ ∈ cellClosureSet C (n + 1) j := by
        simp only [cellClosureSet, mem_insert_iff, mem_iUnion, exists_prop]
        exact Or.inr ⟨r, hr, k, hkI, self_mem_cellClosureSet C r k⟩
      exact mem_iUnion₂.2 ⟨r, hr, mem_iUnion₂.2 ⟨k, hk_mem, hxcell⟩⟩
    · have hrk_mem : ⟨r, k⟩ ∈ cellClosureSet C (n + 1) j := by
        simp only [cellClosureSet, mem_insert_iff, mem_iUnion, exists_prop]
        exact Or.inr ⟨r, hr, k, hkI, self_mem_cellClosureSet C r k⟩
      have hsub := cellClosureSet_trans C hrk_mem
      refine (cellFrontier_subset_cellClosureSet C hmem_r).trans fun x hx ↦ ?_
      obtain ⟨a, ha, h2⟩ := mem_iUnion₂.1 hx
      obtain ⟨k', hk_mem, hxcell⟩ := mem_iUnion₂.1 h2
      exact mem_iUnion₂.2 ⟨a, ha, mem_iUnion₂.2 ⟨k', hsub hk_mem, hxcell⟩⟩

private theorem exists_finite_subcomplex_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] {K : Set X} (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ (E : Set X) (_ : CWComplex E),
      RelCWComplex.Finite E ∧
      K ⊆ E ∧ E ⊆ C ∧
      (∀ (n : ℕ) (i : cell E n),
        ∃ c : cell C n, openCell (C := E) n i ⊆ openCell (C := C) n c) ∧
      (∀ (n : ℕ) (i : cell E n),
        ∃ c : cell C n, closedCell (C := E) n i ⊆ closedCell (C := C) n c) := by
  classical
  let F := finite_setOf_nonempty_inter_openCell_of_isCompact (C := C) hK
  let F_cl_set : Set (Σ n, cell C n) :=
    ⋃ a ∈ {a : Σ n, cell C n | (K ∩ openCell a.1 a.2).Nonempty}, cellClosureSet C a.1 a.2
  have hF_cl_fin : F_cl_set.Finite := F.biUnion fun a _ ↦ finite_cellClosureSet C a.1 a.2
  let F_cl : Finset (Σ n, cell C n) := hF_cl_fin.toFinset
  let E : Set X := ⋃ a ∈ F_cl, closedCell (C := C) a.1 a.2
  let ECell (n : ℕ) : Type _ := {j : cell C n // ⟨n, j⟩ ∈ F_cl}
  let eMap (n : ℕ) (j : ECell n) : PartialEquiv (Fin n → ℝ) X := RelCWComplex.map (C := C) n j.1
  have hevent : ∀ᶠ n in Filter.atTop, IsEmpty (ECell n) := by
    rw [Filter.eventually_atTop]
    refine ⟨F_cl.sup Sigma.fst + 1, fun m hm ↦ ⟨fun j ↦ ?_⟩⟩
    have hle : m ≤ F_cl.sup Sigma.fst := Finset.le_sup (f := Sigma.fst) j.2
    omega
  have hfin_n (n : ℕ) : _root_.Finite (ECell n) :=
    Finite.of_injective (fun j : ECell n ↦ (⟨⟨n, j.1⟩, j.2⟩ : F_cl)) fun j₁ j₂ h ↦ by
      have h' : (⟨n, j₁.1⟩ : Σ m, cell C m) = ⟨n, j₂.1⟩ := Subtype.ext_iff.mp h
      obtain ⟨_, hj⟩ := Sigma.mk.inj_iff.1 h'
      exact Subtype.ext (eq_of_heq hj)
  let instCW : CWComplex E := CWComplex.mkFinite E ECell eMap hevent hfin_n
    (fun n j ↦ source_eq (C := C) n j.1)
    (fun n j ↦ continuousOn (C := C) n j.1)
    (fun n j ↦ continuousOn_symm (C := C) n j.1)
    (by
      rintro ⟨n₁, j₁⟩ - ⟨n₂, j₂⟩ - hne
      refine @pairwiseDisjoint' _ _ C ∅ _ ⟨n₁, j₁.1⟩ trivial ⟨n₂, j₂.1⟩ trivial ?_
      intro heq
      apply hne
      obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 heq
      obtain rfl : j₁ = j₂ := Subtype.ext (eq_of_heq hj)
      rfl)
    (fun n j y hy ↦ by
      have hj_set : (⟨n, j.1⟩ : Σ m, cell C m) ∈ F_cl_set := hF_cl_fin.mem_toFinset.mp j.2
      obtain ⟨a, haF, hmem_cl⟩ := mem_iUnion₂.1 hj_set
      have hfront := cellFrontier_subset_cellClosureSet C hmem_cl ⟨y, hy, rfl⟩
      obtain ⟨r, hr, h2⟩ := mem_iUnion₂.1 hfront
      obtain ⟨k, hk_mem, hxcell⟩ := mem_iUnion₂.1 h2
      have hk'_cl : ⟨r, k⟩ ∈ F_cl :=
        hF_cl_fin.mem_toFinset.mpr (mem_iUnion₂.2 ⟨a, haF, hk_mem⟩)
      exact mem_iUnion₂.2 ⟨r, hr, mem_iUnion.2 ⟨⟨k, hk'_cl⟩, hxcell⟩⟩)
    (by
      ext x
      simp only [E, mem_iUnion, exists_prop]
      exact ⟨fun ⟨n, ⟨j, hj⟩, hx⟩ ↦ ⟨⟨n, j⟩, hj, hx⟩,
        fun ⟨⟨n, j⟩, hj, hx⟩ ↦ ⟨n, ⟨j, hj⟩, hx⟩⟩)
  let _ := instCW
  have instFin : RelCWComplex.Finite E :=
    CWComplex.finite_mkFinite E ECell eMap hevent hfin_n _ _ _ _ _ _
  refine ⟨E, instCW, instFin, fun x hxK ↦ ?_, fun x hxE ↦ ?_,
    fun n i ↦ ⟨i.1, Subset.rfl⟩, fun n i ↦ ⟨i.1, Subset.rfl⟩⟩
  · obtain ⟨n, j, hx_open⟩ := exists_mem_openCell_of_mem (hKC hxK)
    have hjF : (⟨n, j⟩ : Σ m, cell C m) ∈
        {a : Σ m, cell C m | (K ∩ openCell a.1 a.2).Nonempty} :=
      ⟨x, hxK, hx_open⟩
    have hj_cl : ⟨n, j⟩ ∈ F_cl :=
      hF_cl_fin.mem_toFinset.mpr (mem_iUnion₂.2 ⟨⟨n, j⟩, hjF, self_mem_cellClosureSet C n j⟩)
    exact mem_iUnion₂.2 ⟨⟨n, j⟩, hj_cl, openCell_subset_closedCell n j hx_open⟩
  · obtain ⟨a, _, hx_cl⟩ := mem_iUnion₂.1 hxE
    exact closedCell_subset_complex a.1 a.2 hx_cl

private abbrev IterProdSpace (X : Type u) : ℕ → Type u
  | 0 => X
  | k + 1 => IterProdSpace X k × X

private abbrev IterProdSet {X : Type u} (C : Set X) : (k : ℕ) → Set (IterProdSpace X k)
  | 0 => C
  | k + 1 => IterProdSet C k ×ˢ C

@[instance_reducible]
private def iterProdTopData (X : Type u) [TopologicalSpace X] :
    (k : ℕ) → TopologicalSpace (IterProdSpace X k)
  | 0 => ‹TopologicalSpace X›
  | k + 1 => @instTopologicalSpaceProd _ _ (iterProdTopData X k) _

private instance instTopologicalSpaceIterProdSpace {X : Type u} [TopologicalSpace X] (k : ℕ) :
    TopologicalSpace (IterProdSpace X k) :=
  iterProdTopData X k

private theorem iterProdT2Data (X : Type u) [TopologicalSpace X] [T2Space X] :
    (k : ℕ) → @T2Space (IterProdSpace X k) (iterProdTopData X k)
  | 0 => ‹T2Space X›
  | k + 1 => by
    change @T2Space (IterProdSpace X k × X) (@instTopologicalSpaceProd _ _ (iterProdTopData X k) _)
    exact @Prod.t2Space (IterProdSpace X k) X
      (iterProdTopData X k) (iterProdT2Data X k)
      ‹TopologicalSpace X› ‹T2Space X›

private instance instT2SpaceIterProdSpace {X : Type u} [TopologicalSpace X] [T2Space X] (k : ℕ) :
    T2Space (IterProdSpace X k) :=
  iterProdT2Data X k

private noncomputable def iterProdCWData {X : Type u} [TopologicalSpace X] [T2Space X]
    (E : Set X) [CWComplex E] [RelCWComplex.Finite E] :
    (k : ℕ) → Σ' (_ : CWComplex (IterProdSet E k)), RelCWComplex.Finite (IterProdSet E k)
  | 0 => ⟨inferInstanceAs (CWComplex E), inferInstanceAs (RelCWComplex.Finite E)⟩
  | k + 1 =>
    let _ := (iterProdCWData E k).1
    let _ := (iterProdCWData E k).2
    ⟨TauCeti.cwComplexProd, TauCeti.finite_cwComplexProd⟩

private noncomputable instance instCWComplexIterProdSet {X : Type u} [TopologicalSpace X]
    [T2Space X] (E : Set X) [CWComplex E] [RelCWComplex.Finite E] (k : ℕ) :
    CWComplex (IterProdSet E k) :=
  (iterProdCWData E k).1

private instance instFiniteIterProdSet {X : Type u} [TopologicalSpace X] [T2Space X]
    (E : Set X) [CWComplex E] [RelCWComplex.Finite E] (k : ℕ) :
    RelCWComplex.Finite (IterProdSet E k) :=
  (iterProdCWData E k).2

private noncomputable def iterProdProj {X : Type u} [TopologicalSpace X] {C : Set X} :
    {k : ℕ} → Fin (k + 1) → C(IterProdSet C k, C)
  | 0, _ => ContinuousMap.id C
  | _ + 1, i =>
    Fin.cases
      ⟨fun p ↦ ⟨p.1.2, p.2.2⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
      (fun j ↦ (iterProdProj j).comp
        ⟨fun p ↦ ⟨p.1.1, p.2.1⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩)
      i

private noncomputable def iterProdDiag {X : Type u} [TopologicalSpace X] (C : Set X) :
    (k : ℕ) → C(C, IterProdSet C k)
  | 0 => ContinuousMap.id C
  | k + 1 =>
    ⟨fun c ↦ ⟨((iterProdDiag C k c).1, c.1), ⟨(iterProdDiag C k c).2, c.2⟩⟩,
      ((continuous_subtype_val.comp (iterProdDiag C k).continuous).prodMk
        continuous_subtype_val).subtype_mk _⟩

private lemma iterProdProj_comp_iterProdDiag {X : Type u} [TopologicalSpace X] (C : Set X)
    (k : ℕ) (i : Fin (k + 1)) :
    (iterProdProj i).comp (iterProdDiag C k) = ContinuousMap.id C := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Fin.cases ?_ ?_ i
    · ext c; rfl
    · intro j
      ext c
      exact Subtype.ext_iff.mp (congrArg (fun f : C(C, C) ↦ f c) (ih j))

private noncomputable def iterProdEmbed {X : Type u} [TopologicalSpace X] {E C : Set X}
    (hEC : E ⊆ C) : (k : ℕ) → C(IterProdSet E k, IterProdSet C k)
  | 0 => ContinuousMap.inclusion hEC
  | k + 1 =>
    let fstProj : C(IterProdSet E (k + 1), IterProdSet E k) :=
      ⟨fun p ↦ ⟨p.1.1, p.2.1⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
    ⟨fun p ↦ ⟨((iterProdEmbed hEC k (fstProj p)).1, p.1.2),
        ⟨(iterProdEmbed hEC k (fstProj p)).2, hEC p.2.2⟩⟩,
      ((continuous_subtype_val.comp
          ((iterProdEmbed hEC k).continuous.comp fstProj.continuous)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

private lemma iterProdProj_comp_iterProdEmbed {X : Type u} [TopologicalSpace X] {E C : Set X}
    (hEC : E ⊆ C) (k : ℕ) (i : Fin (k + 1)) :
    (iterProdProj i).comp (iterProdEmbed hEC k) =
      (ContinuousMap.inclusion hEC).comp (iterProdProj i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Fin.cases ?_ ?_ i
    · ext p
      change ((iterProdProj 0 (iterProdEmbed hEC (k + 1) p) : C) : X) =
        ((ContinuousMap.inclusion hEC (iterProdProj 0 p) : C) : X)
      rfl
    · intro j
      ext p
      exact Subtype.ext_iff.mp (congrArg (fun f : C(IterProdSet E k, C) ↦ f ⟨p.1.1, p.2.1⟩) (ih j))

private lemma isEmbedding_iterProdEmbed {X : Type u} [TopologicalSpace X] {E C : Set X}
    (hEC : E ⊆ C) (k : ℕ) :
    IsEmbedding (iterProdEmbed hEC k) := by
  induction k with
  | zero => exact IsEmbedding.inclusion hEC
  | succ k ih =>
    refine IsEmbedding.of_comp (iterProdEmbed hEC (k + 1)).continuous
      continuous_subtype_val ?_
    have hcomp : (Subtype.val : IterProdSet C (k + 1) → IterProdSpace X (k + 1)) ∘
        (iterProdEmbed hEC (k + 1)) =
        (Prod.map (Subtype.val ∘ iterProdEmbed hEC k) id) ∘
          (fun p : IterProdSet E (k + 1) ↦ (⟨p.1.1, p.2.1⟩, p.1.2)) := rfl
    rw [hcomp]
    refine ((IsEmbedding.subtypeVal.comp ih).prodMap IsEmbedding.id).comp ?_
    exact IsEmbedding.of_comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val))
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).continuous
      (by simp only [Function.comp_def]; exact IsEmbedding.subtypeVal)

private lemma mem_skeletonLT_nat_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] {a : ℕ} {x : X} :
    x ∈ (skeletonLT C (a : ℕ∞) : Set X) ↔ ∃ n < a, ∃ j : cell C n, x ∈ closedCell n j := by
  rw [coe_skeletonLT]
  simp only [mem_union, mem_empty_iff_false, false_or, mem_iUnion]
  exact ⟨fun ⟨n, hna, j, hx⟩ ↦ ⟨n, Nat.cast_lt.mp hna, j, hx⟩,
    fun ⟨n, hna, j, hx⟩ ↦ ⟨n, Nat.cast_lt.mpr hna, j, hx⟩⟩

private lemma mem_skeletonLT_subcomplex_of_mem {X : Type*} [TopologicalSpace X] [T2Space X]
    {C E : Set X} [CWComplex C] [CWComplex E]
    (hopen : ∀ (n : ℕ) (i : cell E n),
      ∃ c : cell C n, openCell (C := E) n i ⊆ openCell (C := C) n c)
    {x : X} (hxE : x ∈ E) {a : ℕ} (hxC : x ∈ (skeletonLT C (a : ℕ∞) : Set X)) :
    x ∈ (skeletonLT E (a : ℕ∞) : Set X) := by
  obtain ⟨p, i, hxpi⟩ := exists_mem_openCell_of_mem hxE
  obtain ⟨c, hsub⟩ := hopen p i
  obtain ⟨n, hna, c', hxn⟩ := mem_skeletonLT_nat_iff.mp hxC
  have hpa : p < a := by
    by_contra hap
    have hnp : n < p := by omega
    have hx_sk : x ∈ (skeletonLT C (p : ℕ∞) : Set X) :=
      skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hnp)
        (closedCell_subset_skeletonLT n c' hxn)
    exact disjoint_left.1 (disjoint_skeletonLT_openCell (le_rfl (a := (p : ℕ∞))))
      hx_sk (hsub hxpi)
  exact mem_skeletonLT_nat_iff.mpr ⟨p, hpa, i, openCell_subset_closedCell p i hxpi⟩

private lemma mem_skeletonLT_iterProd_of_coords {X : Type u} [TopologicalSpace X] [T2Space X]
    (E : Set X) [CWComplex E] [RelCWComplex.Finite E] :
    ∀ {k m : ℕ} (y : IterProdSet E k) (d : Fin (k + 1) → ℕ),
      (∑ i : Fin (k + 1), d i) < m →
      (∀ i : Fin (k + 1), ((iterProdProj i y : E) : X) ∈
        (skeletonLT E ((d i + 1 : ℕ) : ℕ∞) : Set X)) →
      (y.1 : IterProdSpace X k) ∈ (skeletonLT (IterProdSet E k) (m : ℕ∞) : Set _)
  | 0, m, y, d, hsum, hcoords => by
    rw [Fin.sum_univ_one] at hsum
    exact skeletonLT_mono (by exact_mod_cast (by omega : d 0 + 1 ≤ m)) (hcoords 0)
  | k + 1, m, y, d, hsum, hcoords => by
    rw [Fin.sum_univ_succ] at hsum
    have hy1 : (⟨y.1.1, y.2.1⟩ : IterProdSet E k).1 ∈ (skeletonLT (IterProdSet E k)
        (((∑ j : Fin (k + 1), d j.succ) + 1 : ℕ) : ℕ∞) : Set _) :=
      mem_skeletonLT_iterProd_of_coords E ⟨y.1.1, y.2.1⟩ (fun j ↦ d j.succ)
        (lt_add_one _) (fun j ↦ hcoords j.succ)
    have hy2 : (⟨y.1.2, y.2.2⟩ : E).1 ∈ (skeletonLT E ((d 0 + 1 : ℕ) : ℕ∞) : Set X) :=
      hcoords 0
    obtain ⟨p, hp, c₁, hxc₁⟩ := mem_skeletonLT_nat_iff.mp hy1
    obtain ⟨r, hr, c₂, hxc₂⟩ := mem_skeletonLT_nat_iff.mp hy2
    have hp' : p ≤ ∑ j : Fin (k + 1), d j.succ := Nat.lt_succ_iff.mp hp
    have hr' : r ≤ d 0 := Nat.lt_succ_iff.mp hr
    let c : cell (C := IterProdSet E k ×ˢ E) (p + r) :=
      (cellProdEquiv (p + r)).symm ⟨⟨⟨p, r⟩, Finset.mem_antidiagonal.mpr rfl⟩, c₁, c₂⟩
    have hmem_cl : y.1 ∈ closedCell (C := IterProdSet E (k + 1)) (p + r) c := by
      change y.1 ∈ closedCell (C := IterProdSet E k ×ˢ E) (p + r) c
      dsimp only [c]
      rw [closedCell_cellProdEquiv_symm]
      exact ⟨hxc₁, hxc₂⟩
    exact skeletonLT_mono (by exact_mod_cast (by omega : p + r + 1 ≤ m))
      (closedCell_subset_skeletonLT (p + r) c hmem_cl)

private lemma exists_coords_of_mem_skeletonLT_iterProd {X : Type u} [TopologicalSpace X] [T2Space X]
    {E C : Set X} [CWComplex E] [RelCWComplex.Finite E] [CWComplex C] (hEC : E ⊆ C)
    (hclosed : ∀ (n : ℕ) (i : cell E n), ∃ c : cell C n,
      closedCell (C := E) n i ⊆ closedCell (C := C) n c) :
    ∀ {k m : ℕ} (y : IterProdSet E k),
      (y.1 : IterProdSpace X k) ∈ (skeletonLT (IterProdSet E k) (m : ℕ∞) : Set _) →
      ∃ d : Fin (k + 1) → ℕ, (∑ i : Fin (k + 1), d i) < m ∧
        ∀ i : Fin (k + 1), ((iterProdProj i (iterProdEmbed hEC k y) : C) : X) ∈
          (skeletonLT C ((d i + 1 : ℕ) : ℕ∞) : Set X)
  | 0, m, y, hy => by
    obtain ⟨n, hnm, c, hxc_cl⟩ := mem_skeletonLT_nat_iff.mp hy
    obtain ⟨c_top, hc_top⟩ := hclosed n c
    refine ⟨fun _ ↦ n, by simpa using hnm, fun _ ↦ ?_⟩
    exact closedCell_subset_skeletonLT n c_top (hc_top hxc_cl)
  | k + 1, m, y, hy => by
    obtain ⟨n, hnm, c, hxc_cl⟩ := mem_skeletonLT_nat_iff.mp hy
    let c' : cell (C := IterProdSet E k ×ˢ E) n := c
    change y.1 ∈ closedCell (C := IterProdSet E k ×ˢ E) n c' at hxc_cl
    let d_prod := (cellProdEquiv n) c'
    have hcd : (cellProdEquiv n).symm d_prod = c' := (cellProdEquiv n).symm_apply_apply c'
    rw [← hcd, closedCell_cellProdEquiv_symm] at hxc_cl
    obtain ⟨⟨⟨p, r⟩, hpr⟩, i_cell, j_cell⟩ := d_prod
    rw [Finset.mem_antidiagonal] at hpr
    have hy1 : y.1.1 ∈ (skeletonLT (IterProdSet E k) ((p + 1 : ℕ) : ℕ∞) : Set _) :=
      closedCell_subset_skeletonLT p i_cell hxc_cl.1
    obtain ⟨d_init, hd_init_sum, hd_init_coords⟩ :=
      exists_coords_of_mem_skeletonLT_iterProd hEC hclosed ⟨y.1.1, y.2.1⟩ hy1
    obtain ⟨c_top, hc_top⟩ := hclosed r j_cell
    have hy2 : y.1.2 ∈ (skeletonLT C ((r + 1 : ℕ) : ℕ∞) : Set X) :=
      closedCell_subset_skeletonLT r c_top (hc_top hxc_cl.2)
    refine ⟨Fin.cases r d_init, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hd_le : ∑ j : Fin (k + 1), d_init j ≤ p := Nat.lt_succ_iff.mp hd_init_sum
      omega
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hy2
      · intro j
        exact hd_init_coords j

private lemma exists_iterProdEmbed_eq_of_mem {X : Type u} [TopologicalSpace X]
    {E C : Set X} (hEC : E ⊆ C) :
    ∀ {r : ℕ} (y : IterProdSet C r),
      (∀ i : Fin (r + 1), ((iterProdProj i y : C) : X) ∈ E) →
      ∃ yE : IterProdSet E r, iterProdEmbed hEC r yE = y
  | 0, y, hall => ⟨⟨y.1, hall 0⟩, rfl⟩
  | r + 1, ⟨(u, x), ⟨hu, hx⟩⟩, hall => by
    obtain ⟨uE, huE⟩ := exists_iterProdEmbed_eq_of_mem hEC ⟨u, hu⟩ fun i ↦ hall i.succ
    refine ⟨⟨(uE.1, x), ⟨uE.2, hall 0⟩⟩, ?_⟩
    ext
    · exact congrArg (fun z : IterProdSet C r ↦ z.1) huE
    · rfl

/-- **Cellular approximation into a product**: the `(k + 1)`-fold diagonal on
`skeletonLT C ((k + 1) * (q + 1))` deforms into the subspace of `C^(k + 1)` where at least one
coordinate lies in `skeletonLT C (q + 1)`. -/
private theorem exists_homotopic_diag_coord_mem_skeletonLT {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] (q k : ℕ) :
    ∃ g : C(C, IterProdSet C k),
      (iterProdDiag C k).Homotopic g ∧
      ∀ c : C, (c : X) ∈ (skeletonLT C (((k + 1) * (q + 1) : ℕ) : ℕ∞) : Set X) →
        ∃ i : Fin (k + 1), ((iterProdProj i (g c) : C) : X) ∈
          (skeletonLT C ((q + 1 : ℕ) : ℕ∞) : Set X) := by
  let S (m : ℕ) : Set (IterProdSet C k) :=
    {y : IterProdSet C k | ∃ d : Fin (k + 1) → ℕ, (∑ i : Fin (k + 1), d i) < m ∧
      ∀ i : Fin (k + 1), ((iterProdProj i y : C) : X) ∈
        (skeletonLT C ((d i + 1 : ℕ) : ℕ∞) : Set X)}
  obtain ⟨g, hmaps, hrel⟩ := exists_homotopicRel_forall_mapsTo_skeletonLT S
    (fun m g hg ↦ by
      have hcell (j : cell C m) :
          ∃ ψj : C(closedBall (0 : Fin m → ℝ) 1, IterProdSet C k),
            (g.comp (cellMap j)).HomotopicRel ψj {y | (y : Fin m → ℝ) ∈ sphere 0 1} ∧
            ∀ y, ψj y ∈ S (m + 1) := by
        let K_all : Set X := ⋃ i : Fin (k + 1),
          (Subtype.val ∘ (iterProdProj i).comp (g.comp (cellMap j))) ''
            (univ : Set (closedBall (0 : Fin m → ℝ) 1))
        have hK_comp : IsCompact K_all :=
          isCompact_iUnion fun i ↦ isCompact_univ.image
            (continuous_subtype_val.comp ((iterProdProj i).comp (g.comp (cellMap j))).continuous)
        have hK_sub : K_all ⊆ C := iUnion_subset fun i ↦ by
          rintro _ ⟨y, -, rfl⟩
          exact (iterProdProj i (g (cellMap j y))).2
        obtain ⟨E, instCW_E, instFin_E, hKE, hEC, hopen_E, hclosed_E⟩ :=
          exists_finite_subcomplex_of_isCompact C hK_comp hK_sub
        let _ := instCW_E
        let _ := instFin_E
        have hmemE (y : closedBall (0 : Fin m → ℝ) 1) (i : Fin (k + 1)) :
            ((iterProdProj i (g (cellMap j y)) : C) : X) ∈ E :=
          hKE (mem_iUnion.mpr ⟨i, ⟨y, mem_univ y, rfl⟩⟩)
        let fE : C(closedBall (0 : Fin m → ℝ) 1, IterProdSet E k) :=
          ⟨fun y ↦ (exists_iterProdEmbed_eq_of_mem hEC (g (cellMap j y)) (hmemE y)).choose, by
            refine (isEmbedding_iterProdEmbed hEC k).continuous_iff.mpr ?_
            have hcomp_eq : (iterProdEmbed hEC k) ∘
                (fun y ↦ (exists_iterProdEmbed_eq_of_mem hEC (g (cellMap j y)) (hmemE y)).choose) =
                g.comp (cellMap j) := by
              funext y
              exact (exists_iterProdEmbed_eq_of_mem hEC (g (cellMap j y)) (hmemE y)).choose_spec
            rw [hcomp_eq]
            exact (g.comp (cellMap j)).continuous⟩
        obtain ⟨gE, hfgE, hgE_skel⟩ := exists_homotopicRel_skeletonLT_finrank
          (C := IterProdSet E k) (E := Fin m → ℝ) (K := closedBall (0 : Fin m → ℝ) 1)
          (n := m) (isCompact_closedBall (0 : Fin m → ℝ) 1) (by simp) fE
        have hbdry : {y : closedBall (0 : Fin m → ℝ) 1 | (y : Fin m → ℝ) ∈ sphere 0 1} ⊆
            {y | ((fE y).1 : IterProdSpace X k) ∈
              (skeletonLT (IterProdSet E k) ((m + 1 : ℕ) : ℕ∞) : Set _)} := by
          intro y hy
          have hcell_front : (cellMap j y : X) ∈ (skeletonLT C (m : ℕ∞) : Set X) := by
            rw [cellMap_apply]
            exact cellFrontier_subset_skeletonLT m j ⟨y, hy, rfl⟩
          obtain ⟨d, hd_sum, hd_coords⟩ := hg hcell_front
          have hfE_eq : iterProdEmbed hEC k (fE y) = g (cellMap j y) :=
            (exists_iterProdEmbed_eq_of_mem hEC (g (cellMap j y)) (hmemE y)).choose_spec
          refine mem_skeletonLT_iterProd_of_coords E (fE y) d (lt_trans hd_sum (lt_add_one m))
            fun i ↦ ?_
          have hcoord_eq : ((iterProdProj i (fE y) : E) : X) =
              ((iterProdProj i (g (cellMap j y)) : C) : X) := by
            have h' : ((iterProdProj i).comp (iterProdEmbed hEC k)) (fE y) =
                iterProdProj i (g (cellMap j y)) := congrArg (iterProdProj i) hfE_eq
            rw [iterProdProj_comp_iterProdEmbed] at h'
            exact Subtype.ext_iff.mp h'
          rw [hcoord_eq]
          exact mem_skeletonLT_subcomplex_of_mem hopen_E (hmemE y i) (hd_coords i)
        have hrel_C : (g.comp (cellMap j)).HomotopicRel
            ((iterProdEmbed hEC k).comp gE) {y | (y : Fin m → ℝ) ∈ sphere 0 1} := by
          have hcomp_eq : (iterProdEmbed hEC k).comp fE = g.comp (cellMap j) := by
            ext y
            exact congrArg (fun z : IterProdSet C k ↦ z.1)
              ((exists_iterProdEmbed_eq_of_mem hEC (g (cellMap j y)) (hmemE y)).choose_spec)
          rw [← hcomp_eq]
          obtain ⟨H⟩ := hfgE.mono hbdry
          exact ⟨{
            toHomotopy :=
              { toFun := fun p ↦ iterProdEmbed hEC k (H p)
                continuous_toFun := (iterProdEmbed hEC k).continuous.comp H.continuous
                map_zero_left := fun y ↦ congrArg (iterProdEmbed hEC k) (H.map_zero_left y)
                map_one_left := fun y ↦ congrArg (iterProdEmbed hEC k) (H.map_one_left y) }
            prop' := fun t y hy ↦ congrArg (iterProdEmbed hEC k) (H.prop' t y hy) }⟩
        refine ⟨(iterProdEmbed hEC k).comp gE, hrel_C, fun y ↦ ?_⟩
        exact exists_coords_of_mem_skeletonLT_iterProd hEC hclosed_E (gE y) (hgE_skel y)
      choose ψ hψ_rel hψ_mem using hcell
      obtain ⟨g', hgg', hg'_cell⟩ := exists_homotopicRel_cellMap m g ψ hψ_rel
      refine ⟨g', hgg', fun x hx ↦ ?_⟩
      obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_or_exists_map hx
      · rw [mem_ofPred_eq, ← hgg'.fst_eq_snd hx']
        obtain ⟨d, hd_sum, hd_coords⟩ := hg hx'
        exact ⟨d, lt_trans hd_sum (lt_add_one m), hd_coords⟩
      · have hxeq : x = cellMap j ⟨y, mem_closedBall_zero_iff.2 hy.le⟩ := by
          ext; rw [cellMap_apply]; exact hxy.symm
        rw [mem_ofPred_eq, hxeq, hg'_cell]
        exact hψ_mem j _)
    (iterProdDiag C k) (fun x hx ↦ absurd hx (notMem_empty _))
  refine ⟨g, hrel.homotopic, fun c hc ↦ ?_⟩
  obtain ⟨d, hd_sum, hd_coords⟩ := hmaps ((k + 1) * (q + 1)) hc
  have hex_lt : ∃ i : Fin (k + 1), d i < q + 1 := by
    by_contra hall
    push Not at hall
    have hge : (k + 1) * (q + 1) ≤ ∑ i : Fin (k + 1), d i := by
      calc (k + 1) * (q + 1) = ∑ _i : Fin (k + 1), (q + 1) := by simp
        _ ≤ ∑ i : Fin (k + 1), d i := Finset.sum_le_sum fun i _ ↦ hall i
    omega
  obtain ⟨i, hi⟩ := hex_lt
  exact ⟨i, skeletonLT_mono (by exact_mod_cast (by omega : d i + 1 ≤ q + 1)) (hd_coords i)⟩

end FiniteSubcomplexAndIterProd

/-- **Cellular upper bound on the LS category of skeleta**: if `C : Set X` is a $q$-connected CW
complex, then the `(k * (q + 1) - 1)`-skeleton `skeletonLT C (k * (q + 1))` has
Lusternik--Schnirelmann category count in `C` at most `k`. -/
theorem lsCategoryCount_skeletonLT_le_of_isQConnected {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] {q : ℕ}
    (hq : IsQConnected q C) (k : ℕ) :
    lsCategoryCount C (Subtype.val ⁻¹' (skeletonLT C ((k * (q + 1) : ℕ) : ℕ∞) : Set X)) ≤ k := by
  cases k with
  | zero =>
    have hempty :
        (Subtype.val ⁻¹' (skeletonLT C ((0 * (q + 1) : ℕ) : ℕ∞) : Set X) : Set C) = ∅ := by
      ext c; simp [CWComplex.skeletonLT_zero_eq_empty]
    rw [hempty]; exact (lsCategoryCount_empty (X := C)).le
  | succ k =>
    let b := (k + 1) * (q + 1)
    obtain ⟨c₀, ⟨H₀⟩⟩ :=
      nullhomotopic_inclusion_skeletonLT_of_isQConnected C hq (le_rfl (a := q + 1))
    let U_q : Opens (skeletonLT C ((q + 1 : ℕ) : ℕ∞)) := ⊤
    obtain ⟨W_q, hWq_open, hWq_sup, hWq_null⟩ :=
      exists_isOpen_superset_nullhomotopic_of_skeletonLT C (q + 1) U_q
        ⟨c₀, ⟨H₀.compContinuousMap (ContinuousMap.subtypeVal (U_q : Set _))⟩⟩
    obtain ⟨g, hdiag_g, hg_coord⟩ := exists_homotopic_diag_coord_mem_skeletonLT C q k
    let g_i (i : Fin (k + 1)) : C(C, C) := (iterProdProj i).comp g
    have hg_i_hom (i : Fin (k + 1)) : (ContinuousMap.id C).Homotopic (g_i i) := by
      rw [← iterProdProj_comp_iterProdDiag C k i]
      exact (ContinuousMap.Homotopic.refl (iterProdProj i)).comp hdiag_g
    let V (i : Fin (k + 1)) : Set C := g_i i ⁻¹' W_q
    have hV_open (i : Fin (k + 1)) : IsOpen (V i) := hWq_open.preimage (g_i i).continuous
    have hV_null (i : Fin (k + 1)) : (ContinuousMap.subtypeVal (V i)).Nullhomotopic := by
      let r_i : C(V i, W_q) :=
        ⟨fun v ↦ ⟨g_i i v.1, v.2⟩, ((g_i i).continuous.comp continuous_subtype_val).subtype_mk _⟩
      have hcomp : (g_i i).comp (ContinuousMap.subtypeVal (V i)) =
          (ContinuousMap.subtypeVal W_q).comp r_i := by ext v; rfl
      have hhom : (ContinuousMap.subtypeVal (V i)).Homotopic
          ((g_i i).comp (ContinuousMap.subtypeVal (V i))) := by
        simpa using (hg_i_hom i).comp
          (ContinuousMap.Homotopic.refl (ContinuousMap.subtypeVal (V i)))
      rw [hcomp] at hhom
      obtain ⟨w₀, ⟨Hw₀⟩⟩ := hWq_null
      exact ⟨w₀, hhom.trans ⟨Hw₀.compContinuousMap r_i⟩⟩
    have hcov : (Subtype.val ⁻¹' (skeletonLT C (b : ℕ∞) : Set X) : Set C) ⊆
        ⋃ i : Fin (k + 1), V i := by
      intro c hc
      obtain ⟨i, hi⟩ := hg_coord c hc
      exact mem_iUnion.mpr ⟨i, hWq_sup ⟨⟨(g_i i c : X), hi⟩, trivial, rfl⟩⟩
    exact LSCategoricalCover.lsCategoryCount_le
      { opens := fun i ↦ ⟨V i, hV_open i⟩
        subset_iUnion := hcov
        nullhomotopic := hV_null }

/-- **Dimensional upper bound on the LS category count of a $q$-connected CW complex**: if `C`
is a $q$-connected CW complex of cellular dimension `cwComplexDim C ≤ d`, then
$\mathrm{cat}_0(C) \le \lfloor d / (q + 1) \rfloor + 1$. -/
theorem lsCategoryCount_le_of_isQConnected_of_cwComplex {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] {q d : ℕ}
    (hq : IsQConnected q C) (hd : cwComplexDim C ≤ d) :
    lsCategoryCount C univ ≤ ((d / (q + 1) + 1 : ℕ) : ℕ∞) := by
  rw [cwComplexDim_le_iff] at hd
  have hsub : (univ : Set C) ⊆
      Subtype.val ⁻¹' (skeletonLT C (((d / (q + 1) + 1) * (q + 1) : ℕ) : ℕ∞) : Set X) := by
    intro c _
    have hlt : d < (d / (q + 1) + 1) * (q + 1) := by
      nlinarith [Nat.div_add_mod d (q + 1), Nat.mod_lt d (Nat.succ_pos q)]
    obtain ⟨n, j, hncell⟩ := exists_mem_openCell_of_mem c.2
    have hnd : n ≤ d := Nat.le_of_not_gt fun hgt ↦ (hd n hgt).false j
    exact mem_skeletonLT_nat_iff.mpr ⟨n, by omega, j, openCell_subset_closedCell n j hncell⟩
  exact (lsCategoryCount_mono hsub).trans
    (lsCategoryCount_skeletonLT_le_of_isQConnected C hq (d / (q + 1) + 1))

/-- **Homotopic dimensional upper bound on the LS category count**: if `Y` is a $q$-connected
space with `homotopicDim Y ≤ d`, then $\mathrm{cat}_0(Y) \le \lfloor d / (q + 1) \rfloor + 1$. -/
theorem lsCategoryCount_le_of_isQConnected {Y : Type u} [TopologicalSpace Y] {q d : ℕ}
    (hq : IsQConnected q Y) (hd : homotopicDim Y ≤ d) :
    lsCategoryCount Y univ ≤ ((d / (q + 1) + 1 : ℕ) : ℕ∞) := by
  rw [homotopicDim_def] at hd
  have hex : ∃ (U : Type u) (_ : TopologicalSpace U) (_ : T2Space U)
      (C : Set U) (_ : CWComplex C) (_ : Nonempty (Y ≃ₕ C)), cwComplexDim C ≤ d := by
    by_contra hno
    push Not at hno
    have hge : ((d + 1 : ℕ) : ℕ∞) ≤
        ⨅ (U : Type u) (_ : TopologicalSpace U) (_ : T2Space U) (C : Set U) (_ : CWComplex C)
          (_ : Nonempty (Y ≃ₕ C)), cwComplexDim C := by
      refine le_iInf₂ fun U _ ↦ le_iInf₂ fun _ C ↦ le_iInf₂ fun _ e ↦ ?_
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt (hno U ‹_› ‹_› C ‹_› e)
    exact not_lt_of_ge (hge.trans hd) (Nat.cast_lt.mpr (lt_add_one d))
  obtain ⟨U, _, _, C, _, ⟨e⟩, hCd⟩ := hex
  rw [e.lsCategoryCount_univ_eq]
  exact    lsCategoryCount_le_of_isQConnected_of_cwComplex C ((e.isQConnected_iff q).mp hq) hCd

/-- **Normalized Lusternik--Schnirelmann dimensional bound**: if `Y` is a $q$-connected space
with `homotopicDim Y ≤ d`, then $\mathrm{cat}(Y) \le \lfloor d / (q + 1) \rfloor$. -/
theorem normalizedLSCategory_le_of_isQConnected {Y : Type u} [TopologicalSpace Y] {q d : ℕ}
    (hq : IsQConnected q Y) (hd : homotopicDim Y ≤ d) :
    normalizedLSCategory Y ≤ ((d / (q + 1) : ℕ) : ℕ∞) := by
  rw [normalizedLSCategory_def, tsub_le_iff_right]
  exact_mod_cast lsCategoryCount_le_of_isQConnected hq hd

/-- **Connectedness and dimensional upper bound on Farber's topological complexity count**: for a
$q$-connected finite CW complex `C` with `cwComplexDim C ≤ d`,
$\mathrm{TC}_0(C) \le \lfloor 2d / (q + 1) \rfloor + 1$. -/
theorem topologicalComplexityCount_le_of_isQConnected_of_cwComplex {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] [RelCWComplex.Finite C]
    {q d : ℕ} (hq : IsQConnected q C) (hd : cwComplexDim C ≤ d) :
    topologicalComplexityCount C ≤ ((2 * d / (q + 1) + 1 : ℕ) : ℕ∞) := by
  have : PathConnectedSpace C := hq.pathConnectedSpace
  have hd2 : cwComplexDim (C ×ˢ C) ≤ ((d + d : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]; exact cwComplexDim_prod_le C C hd hd
  have hhomeo : (C × C) ≃ₕ (C ×ˢ C : Set (X × X)) := (Homeomorph.Set.prod C C).symm.toHomotopyEquiv
  refine (topologicalComplexityCount_le_lsCategoryCount_prod C).trans ?_
  rw [hhomeo.lsCategoryCount_univ_eq]
  exact lsCategoryCount_le_of_isQConnected_of_cwComplex (C ×ˢ C)
    ((hhomeo.isQConnected_iff q).mp (hq.prod hq)) (by simpa [two_mul] using hd2)

/-- **Connectedness and dimensional upper bound on reduced topological complexity**: for a
$q$-connected finite CW complex `C` with `cwComplexDim C ≤ d`,
$\mathrm{TC}(C) \le \lfloor 2d / (q + 1) \rfloor$. -/
theorem topologicalComplexity_le_of_isQConnected_of_cwComplex {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] [RelCWComplex.Finite C]
    {q d : ℕ} (hq : IsQConnected q C) (hd : cwComplexDim C ≤ d) :
    topologicalComplexity C ≤ ((2 * d / (q + 1) : ℕ) : ℕ∞) := by
  rw [topologicalComplexity_def, sectionalCategory_def, ← topologicalComplexityCount_def,
    tsub_le_iff_right]
  exact_mod_cast topologicalComplexityCount_le_of_isQConnected_of_cwComplex C hq hd

/-- Every Euclidean unit sphere $S^d$ ($d \ge 1$) has Farber topological complexity count
$\mathrm{TC}_0(S^d) \le 3$. -/
theorem topologicalComplexityCount_sphere_le (d : ℕ) (hd : 1 ≤ d) :
    topologicalComplexityCount (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≤ 3 := by
  let h : Fintype.card (Fin (d + 1)) = d + 1 := by simp
  let _ := sphereCWComplex h; have := finite_sphereCWComplex h
  have hdiv : 2 * d / (d - 1 + 1) + 1 = 3 := by
    rw [Nat.sub_add_cancel hd, Nat.mul_div_left 2 (by omega)]
  simpa [hdiv] using topologicalComplexityCount_le_of_isQConnected_of_cwComplex
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (isQConnected_sphere d hd) (cwComplexDim_sphere d hd)

/-- Every Euclidean unit sphere $S^d$ ($d \ge 1$) has reduced topological complexity
$\mathrm{TC}(S^d) \le 2$. -/
theorem topologicalComplexity_sphere_le (d : ℕ) (hd : 1 ≤ d) :
    topologicalComplexity (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≤ 2 := by
  rw [topologicalComplexity_def, sectionalCategory_def, ← topologicalComplexityCount_def,
    tsub_le_iff_right]
  exact topologicalComplexityCount_sphere_le d hd
end CompressionAndBounds
end TopologicalComplexity
