module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Existence
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homotopic
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
public import TauCeti.Topology.CWComplex.Classical.Circle

import PaperLib.AlgebraicTopology.EilenbergMacLane.Delooping
import PaperLib.Topology.Circle.Bruschlinsky
import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.CellAttachment
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane
import TauCeti.Topology.CWComplex.Classical.WedgeCircles
import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

/-!
# Skeletal Compression, CW Existence, and Homotopy Uniqueness of Eilenberg--Mac Lane Spaces

This module develops cellular compression, low-dimensional nullhomotopy, CW existence, the sharp
higher-degree abelian criterion, homomorphism realization, and Hatcher's homotopy uniqueness theorem
for Eilenberg--Mac Lane spaces of type $K(G, n)$ across all positive degrees $n \ge 1$:

1. **Diagonal compression and skeletal homotopy uniqueness
   (`\label{thm:em-diagonal-skeletal-compression}`, `\label{cor:em-above-degree-nullhomotopy}`)**:
   vanishing of $\pi_{k+1}(Y \times Y, \Delta_Y, b)$ for $k \ge d$ when $\pi_{k+1}(Y, y)$ vanishes,
   relative CW compression above dimension $d$ (with pointed nullhomotopy corollary), and
   $d$-skeleton homotopy uniqueness.
2. **Low-dimensional CW nullhomotopy (`\label{thm:em-low-dimensional-nullhomotopy}`)**: relative and
   free nullhomotopy of maps from CW complexes without cells in dimensions $\ge n$ into
   path-connected targets with $\pi_k(Y, y_0) = 1$ for $1 \le k < n$ (in particular $K(G, n)$).
3. **CW replacement, CW existence, and the abelian criterion
   (`\label{thm:em-cw-existence-and-abelian-criterion}`)**: cellular CW replacement of $K(G, n)$
   spaces, Hausdorff CW-type existence of $K(G, 1)$ for all groups $G$ and $K(A, n)$ ($n \ge 1$) for
   all abelian groups $A$, and the necessary and sufficient commutativity criterion for
   $K(G, m + 2)$.
4. **Wedge generation, homomorphism realization, and homotopy uniqueness
   (`\label{lem:em-wedge-sphere-generation}`, `\label{thm:em-homomorphism-realization}`,
   `\label{thm:em-cw-homotopy-uniqueness}`)**: subgroup generation of $\pi_{m+2}(W_\iota, w_0)$ by
   `wedgeSphereLoop`, realization of homomorphisms $\pi_{m+2}(X, x) \to \pi_{m+2}(Y, y)$ out of
   CW-type $K(G, m + 2)$ spaces, and realization of isomorphisms $\pi_n(X, x) \simeq^* \pi_n(Y, y)$
   across all $n \ge 1$ by homotopy equivalences $X \simeq_h Y$, witnessed on `Circle`.

## Main declarations

- `TauCeti.subsingleton_relHomotopyGroup_diagonal_of_le`,
  `TauCeti.homotopicRel_base_of_forall_isEmpty_cell`, `TauCeti.homotopicRel_skeletonLT_of_eq`,
  `TauCeti.homotopicRel_skeletonLT_of_eq_of_cwComplex`,
  `TauCeti.IsEilenbergMacLaneSpace.homotopicRel_const_of_forall_isEmpty_cell_le`
- `TauCeti.homotopicRel_const_of_forall_isEmpty_cell_ge`,
  `TauCeti.homotopic_const_of_forall_isEmpty_cell`, `TauCeti.homotopic_of_forall_isEmpty_cell`
- `TauCeti.IsEilenbergMacLaneSpace.cwApproximation`,
  `TauCeti.IsEilenbergMacLaneSpace.exists_cwType_isWeakHomotopyEquivalence`,
  `TauCeti.exists_cwType_isEilenbergMacLaneSpaceOne`,
  `TauCeti.exists_cwType_isEilenbergMacLaneSpace`,
  `TauCeti.exists_isEilenbergMacLaneSpace_succ_succ_iff_mul_comm`,
  `TauCeti.exists_cwType_isEilenbergMacLaneSpace_succ_succ_iff_mul_comm`
- `TauCeti.EilenbergMacLane.wedgeSphereLoop`,
  `TauCeti.EilenbergMacLane.closure_range_wedgeSphereLoop`,
  `TauCeti.IsEilenbergMacLaneSpace.exists_path_homotopyGroupMulEquivOfPath_map_succ_succ`,
  `TauCeti.IsEilenbergMacLaneSpace.exists_homotopyEquiv`,
  `TauCeti.IsEilenbergMacLaneSpace.nonempty_homotopyEquiv`,
  `TauCeti.isEilenbergMacLaneSpace_circle_one`,
  `TauCeti.IsEilenbergMacLaneSpace.nullhomotopic_circle_and_not_nullhomotopic_id`
-/

public section

noncomputable section

universe u v w

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex
open scoped unitInterval Topology.Homotopy ContinuousMap

namespace TauCeti

/-! ### 1. Higher-degree diagonal compression and skeletal homotopy uniqueness -/

section DiagonalCompression

variable {Y : Type v} [TopologicalSpace Y]

/-- If $\pi_{k+1}(Y, y)$ vanishes for all $k \ge d$ and $y \in Y$, then
$\pi_{k+1}(Y \times Y, \Delta_Y, b)$ vanishes for all $k \ge d$ and $b \in \Delta_Y$. -/
theorem subsingleton_relHomotopyGroup_diagonal_of_le {d k : ℕ}
    (hY : ∀ (y : Y) (k : ℕ), d ≤ k → Subsingleton (π_ (k + 1) Y y)) (hk : d ≤ k) (b : diagonal Y) :
    Subsingleton (RelHomotopyGroup (Fin k)
      ⟨TopPair.ofSubset (X := TopCat.of (Y × Y)) (diagonal Y), b⟩) := by
  let r : C(Y × Y, diagonal Y) := ⟨fun p ↦ ⟨(p.1, p.1), rfl⟩, by fun_prop⟩
  have hr : r (b : Y × Y) = b := Subtype.ext (Prod.ext rfl b.2)
  have hrι : r.comp (ContinuousMap.subtypeVal (diagonal Y)) = ContinuousMap.id _ := by
    ext ⟨p, hp⟩
    · simp [r]
    · simpa [r] using hp
  have hY' (y : Y) : Subsingleton (HomotopyGroup (Option (Fin k)) Y y) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv k)).subsingleton_congr.1 (hY y k hk)
  have hYY : Subsingleton (HomotopyGroup (Option (Fin k)) (Y × Y) (b : Y × Y)) :=
    (HomotopyGroup.prodEquiv (b : Y × Y).1 (b : Y × Y).2).subsingleton_congr.2 inferInstance
  exact RelHomotopyGroup.subsingleton_of_injective_of_surjective
    (Function.LeftInverse.injective (g := HomotopyGroup.map r hr)
      (HomotopyGroup.map_map_of_comp_eq_id r _ rfl hr hrι))
    (@Function.surjective_to_subsingleton _ _ _ hYY _)

private theorem subsingleton_homotopyGroup_succ_of_le {G : Type w} [Group G] {d : ℕ} [NeZero d]
    {y₀ : Y} (hY : IsEilenbergMacLaneSpace G d Y y₀) (y : Y) (k : ℕ) (hk : d ≤ k) :
    Subsingleton (π_ (k + 1) Y y) :=
  (hY.of_basepoint y).subsingleton_homotopyGroup (by omega)

/-- If $(Y, y_0)$ is of type $K(G, d)$ ($d \ge 1$), then the relative homotopy set
$\pi_{k+1}(Y \times Y, \Delta_Y, b)$ vanishes for every $k \ge d$ and $b \in \Delta_Y$. -/
theorem IsEilenbergMacLaneSpace.subsingleton_relHomotopyGroup_diagonal {G : Type w} [Group G]
    {d : ℕ} [NeZero d] {y₀ : Y} (hY : IsEilenbergMacLaneSpace G d Y y₀) {k : ℕ} (hk : d ≤ k)
    (b : diagonal Y) :
    Subsingleton (RelHomotopyGroup (Fin k)
      ⟨TopPair.ofSubset (X := TopCat.of (Y × Y)) (diagonal Y), b⟩) :=
  subsingleton_relHomotopyGroup_diagonal_of_le (subsingleton_homotopyGroup_succ_of_le hY) hk b

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- If $(C, D)$ is a relative CW complex in a Hausdorff space $X$ with no cells of dimension $\le d$
and $\pi_{k+1}(Y, y)$ vanishes for all $k \ge d$ and $y \in Y$, maps $f, g : C \to Y$ agreeing on
$C \cap D$ are homotopic relative to $C \cap D$. -/
theorem homotopicRel_base_of_forall_isEmpty_cell {d : ℕ} (hc : ∀ m ≤ d, IsEmpty (cell C m))
    (hY : ∀ (y : Y) (k : ℕ), d ≤ k → Subsingleton (π_ (k + 1) Y y)) {f g : C(C, Y)}
    (hfg : ∀ x : C, (x : X) ∈ D → f x = g x) :
    f.HomotopicRel g {x : C | (x : X) ∈ D} := by
  obtain ⟨G, hG, hGΔ⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (Y := TopCat.of (Y × Y)) (B := diagonal Y)
    (fun h ↦ ((hc 0 (Nat.zero_le d)).false h.some).elim)
    (fun k hk b ↦ by
      have hdk : d ≤ k := by
        by_contra hlt
        exact (hc (k + 1) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))).false hk.some
      exact subsingleton_relHomotopyGroup_diagonal_of_le hY hdk b)
    (f.prodMk g) fun x hx ↦ hfg x hx
  have hG' : ContinuousMap.fst.comp G = ContinuousMap.snd.comp G :=
    ContinuousMap.ext fun x ↦ hGΔ ⟨x, rfl⟩
  have h₁ := hG.comp_continuousMap ContinuousMap.fst
  have h₂ := hG.comp_continuousMap ContinuousMap.snd
  have hf : ContinuousMap.fst.comp (f.prodMk g) = f := rfl
  have hg : ContinuousMap.snd.comp (f.prodMk g) = g := rfl
  rw [hf, hG'] at h₁
  rw [hg] at h₂
  exact h₁.trans h₂.symm

/-- Maps out of a relative CW complex $(C, D)$ with no cells of dimension $\le d$ into a $K(G, d)$
space agreeing on $C \cap D$ are homotopic relative to $C \cap D$. -/
theorem IsEilenbergMacLaneSpace.homotopicRel_base_of_forall_isEmpty_cell {G : Type w} [Group G]
    {d : ℕ} [NeZero d] {y₀ : Y} (hY : IsEilenbergMacLaneSpace G d Y y₀)
    (hc : ∀ m ≤ d, IsEmpty (cell C m)) {f g : C(C, Y)} (hfg : ∀ x : C, (x : X) ∈ D → f x = g x) :
    f.HomotopicRel g {x : C | (x : X) ∈ D} :=
  TauCeti.homotopicRel_base_of_forall_isEmpty_cell hc
    (subsingleton_homotopyGroup_succ_of_le hY) hfg

/-- Every continuous map from a relative CW complex $(C, D)$ with no cells of dimension $\le d$
into a $K(G, d)$ space $(Y, y_0)$ sending $C \cap D$ to $y_0$ is homotopic rel $C \cap D$ to
`const C y₀`. -/
theorem IsEilenbergMacLaneSpace.homotopicRel_const_of_forall_isEmpty_cell_le {G : Type w} [Group G]
    {d : ℕ} [NeZero d] {y₀ : Y} (hY : IsEilenbergMacLaneSpace G d Y y₀)
    (hc : ∀ m ≤ d, IsEmpty (cell C m)) {f : C(C, Y)} (hf : ∀ x : C, (x : X) ∈ D → f x = y₀) :
    f.HomotopicRel (ContinuousMap.const C y₀) {x : C | (x : X) ∈ D} :=
  hY.homotopicRel_base_of_forall_isEmpty_cell hc hf

/-- If $(C, D)$ is a relative CW complex in a Hausdorff space $X$ and $\pi_{k+1}(Y, y)$ vanishes for
all $k \ge d$ and $y \in Y$, maps $f, g : C \to Y$ agreeing on `skeletonLT C (d + 1)` are homotopic
relative to `skeletonLT C (d + 1)`. -/
theorem homotopicRel_skeletonLT_of_eq {d : ℕ}
    (hY : ∀ (y : Y) (k : ℕ), d ≤ k → Subsingleton (π_ (k + 1) Y y)) {f g : C(C, Y)}
    (hfg : ∀ x : C, (x : X) ∈ skeletonLT C ((d + 1 : ℕ) : ℕ∞) → f x = g x) :
    f.HomotopicRel g {x : C | (x : X) ∈ skeletonLT C ((d + 1 : ℕ) : ℕ∞)} := by
  let E := skeletonLT C ((d + 1 : ℕ) : ℕ∞)
  have hE (m : ℕ) (hm : m ≤ d) : IsEmpty (@cell X _ C E E.relCWComplex m) := by
    refine ⟨fun i ↦ (E.relCWComplexCellEquiv m i).2 ?_⟩
    simp only [E, skeletonLT_I, mem_ofPred_eq]
    exact_mod_cast Nat.lt_succ_of_le hm
  exact @homotopicRel_base_of_forall_isEmpty_cell Y _ X _ _ C E E.relCWComplex d hE hY f g hfg

/-- Maps from a relative CW complex $(C, D)$ into a $K(G, d)$ space agreeing on its $d$-skeleton
`skeletonLT C (d + 1)` are homotopic relative to that $d$-skeleton. -/
theorem IsEilenbergMacLaneSpace.homotopicRel_skeletonLT_of_eq {G : Type w} [Group G]
    {d : ℕ} [NeZero d] {y₀ : Y} (hY : IsEilenbergMacLaneSpace G d Y y₀) {f g : C(C, Y)}
    (hfg : ∀ x : C, (x : X) ∈ skeletonLT C ((d + 1 : ℕ) : ℕ∞) → f x = g x) :
    f.HomotopicRel g {x : C | (x : X) ∈ skeletonLT C ((d + 1 : ℕ) : ℕ∞)} :=
  TauCeti.homotopicRel_skeletonLT_of_eq (subsingleton_homotopyGroup_succ_of_le hY) hfg

end DiagonalCompression

section DiagonalCompressionCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {Y : Type v} [TopologicalSpace Y]

/-- If $X$ is a Hausdorff CW complex and $\pi_{k+1}(Y, y)$ vanishes for all $k \ge d$ and $y \in Y$,
maps $f, g : X \to Y$ agreeing on `skeletonLT (univ : Set X) (d + 1)` are homotopic relative to
that $d$-skeleton. -/
theorem homotopicRel_skeletonLT_of_eq_of_cwComplex {d : ℕ}
    (hY : ∀ (y : Y) (k : ℕ), d ≤ k → Subsingleton (π_ (k + 1) Y y)) {f g : C(X, Y)}
    (hfg : ∀ x ∈ (skeletonLT (univ : Set X) ((d + 1 : ℕ) : ℕ∞) : Set X), f x = g x) :
    f.HomotopicRel g (skeletonLT (univ : Set X) ((d + 1 : ℕ) : ℕ∞) : Set X) := by
  let e : C(↥(univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let e' : C(X, ↥(univ : Set X)) := ⟨fun x ↦ ⟨x, mem_univ x⟩, by fun_prop⟩
  have h := homotopicRel_skeletonLT_of_eq (C := (univ : Set X)) hY
    (f := f.comp e) (g := g.comp e) (fun x hx ↦ hfg x.1 hx)
  have he : e.comp e' = ContinuousMap.id X := rfl
  have hpre : e' ⁻¹' {x : ↥(univ : Set X) |
      (x : X) ∈ skeletonLT (univ : Set X) ((d + 1 : ℕ) : ℕ∞)} =
      (skeletonLT (univ : Set X) ((d + 1 : ℕ) : ℕ∞) : Set X) := by ext x; simp [e']
  simpa only [ContinuousMap.comp_assoc, he, ContinuousMap.comp_id, hpre] using h.precomp e'

/-- Maps from a Hausdorff CW complex $X$ into a $K(G, d)$ space agreeing on the $d$-skeleton
`skeletonLT (univ : Set X) (d + 1)` are homotopic relative to that $d$-skeleton. -/
theorem IsEilenbergMacLaneSpace.homotopicRel_skeletonLT_of_eq_of_cwComplex {G : Type w} [Group G]
    {d : ℕ} [NeZero d] {y₀ : Y} (hY : IsEilenbergMacLaneSpace G d Y y₀) {f g : C(X, Y)}
    (hfg : ∀ x ∈ (skeletonLT (univ : Set X) ((d + 1 : ℕ) : ℕ∞) : Set X), f x = g x) :
    f.HomotopicRel g (skeletonLT (univ : Set X) ((d + 1 : ℕ) : ℕ∞) : Set X) :=
  TauCeti.homotopicRel_skeletonLT_of_eq_of_cwComplex
    (subsingleton_homotopyGroup_succ_of_le hY) hfg

end DiagonalCompressionCWComplex

/-! ### 2. Low-dimensional CW nullhomotopy into `(n - 1)`-connected and `K(G, n)` targets -/

section LowDimensionalNullhomotopy

variable {X : Type u} [TopologicalSpace X] [T2Space X] {Y : Type v} [TopologicalSpace Y]

/-- For $(Y, y_0)$ path-connected with $\pi_k(Y, y_0)$ trivial for $1 \le k < n$ and $(C, D)$ a
relative CW complex in a Hausdorff space $X$ with no cells of dimension $\ge n$, every map
$f : C \to Y$ sending $C \cap D$ to $y_0$ is homotopic rel $C \cap D$ to `const C y₀`. -/
theorem homotopicRel_const_of_forall_isEmpty_cell_ge [PathConnectedSpace Y]
    {C D : Set X} [RelCWComplex C D] {y₀ : Y} {n : ℕ} (hc : ∀ m, n ≤ m → IsEmpty (cell C m))
    (hY : ∀ k, k ≠ 0 → k < n → Subsingleton (π_ k Y y₀)) {f : C(C, Y)}
    (hf : ∀ x : C, (x : X) ∈ D → f x = y₀) :
    f.HomotopicRel (ContinuousMap.const C y₀) {x : C | (x : X) ∈ D} := by
  obtain ⟨g, hfg, hgy⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (Y := TopCat.of Y) (B := ({y₀} : Set Y))
    (fun _ y ↦ ⟨y₀, rfl, PathConnectedSpace.joined y y₀⟩)
    (fun k hk b ↦ by
      have hkn : k + 1 < n := by
        by_contra hge
        exact (hc (k + 1) (Nat.le_of_not_lt hge)).false hk.some
      have hb : ((TopPair.ofSubset (X := TopCat.of Y) ({y₀} : Set Y)).map b : Y) = y₀ := b.2
      have hA : Subsingleton (HomotopyGroup (Fin k) ({y₀} : Set Y) b) := inferInstance
      have hsub : Subsingleton (HomotopyGroup (Option (Fin k)) Y
          ((TopPair.ofSubset (X := TopCat.of Y) ({y₀} : Set Y)).map b)) := by
        rw [hb]
        exact (HomotopyGroup.congrEquiv (finSuccEquiv k)).subsingleton_congr.1
          (hY (k + 1) (Nat.succ_ne_zero k) hkn)
      exact RelHomotopyGroup.subsingleton_of_subsingleton_homotopyGroup hA hsub)
    f (fun x hx ↦ hf x hx)
  have hg : g = ContinuousMap.const C y₀ := ContinuousMap.ext fun x ↦ hgy (mem_range_self x)
  rwa [hg] at hfg

/-- For $X$ a Hausdorff CW complex with no cells of dimension $\ge n$ and $(Y, y_0)$ path-connected
with $\pi_k(Y, y_0)$ trivial for $1 \le k < n$, every map $f : X \to Y$ is homotopic to
`const X y₀`. -/
theorem homotopic_const_of_forall_isEmpty_cell [CWComplex (univ : Set X)] [PathConnectedSpace Y]
    (y₀ : Y) {n : ℕ} (hc : ∀ m, n ≤ m → IsEmpty (cell (univ : Set X) m))
    (hY : ∀ k, k ≠ 0 → k < n → Subsingleton (π_ k Y y₀)) (f : C(X, Y)) :
    f.Homotopic (ContinuousMap.const X y₀) := by
  let e : C(↥(univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let e' : C(X, ↥(univ : Set X)) := ⟨fun x ↦ ⟨x, mem_univ x⟩, by fun_prop⟩
  have h := homotopicRel_const_of_forall_isEmpty_cell_ge (C := (univ : Set X)) (D := ∅)
    hc hY (f := f.comp e) (fun _ hx ↦ hx.elim)
  have he : (f.comp e).comp e' = f := rfl
  exact he ▸ h.homotopic.comp (ContinuousMap.Homotopic.refl e')

/-- Under the hypotheses of `homotopic_const_of_forall_isEmpty_cell`, any two continuous maps
$f, g : X \to Y$ are freely homotopic. -/
theorem homotopic_of_forall_isEmpty_cell [CWComplex (univ : Set X)] [PathConnectedSpace Y]
    {y₀ : Y} {n : ℕ} (hc : ∀ m, n ≤ m → IsEmpty (cell (univ : Set X) m))
    (hY : ∀ k, k ≠ 0 → k < n → Subsingleton (π_ k Y y₀)) (f g : C(X, Y)) :
    f.Homotopic g :=
  (homotopic_const_of_forall_isEmpty_cell y₀ hc hY f).trans
    (homotopic_const_of_forall_isEmpty_cell y₀ hc hY g).symm

/-- Every map from a relative CW complex $(C, D)$ with no cells of dimension $\ge n$ into a
$K(G, n)$ space $(Y, y_0)$ sending $C \cap D$ to $y_0$ is homotopic rel $C \cap D$ to `const C y₀`.
-/
theorem IsEilenbergMacLaneSpace.homotopicRel_const_of_forall_isEmpty_cell_ge {G : Type w} [Group G]
    {n : ℕ} [NeZero n] {C D : Set X} [RelCWComplex C D] {y₀ : Y}
    (hY : IsEilenbergMacLaneSpace G n Y y₀) (hc : ∀ m, n ≤ m → IsEmpty (cell C m)) {f : C(C, Y)}
    (hf : ∀ x : C, (x : X) ∈ D → f x = y₀) :
    f.HomotopicRel (ContinuousMap.const C y₀) {x : C | (x : X) ∈ D} :=
  have := hY.pathConnectedSpace
  TauCeti.homotopicRel_const_of_forall_isEmpty_cell_ge hc
    (fun _ _ hk ↦ hY.subsingleton_homotopyGroup hk.ne) hf

/-- Every map from a Hausdorff CW complex $X$ with no cells of dimension $\ge n$ into a $K(G, n)$
space $(Y, y_0)$ is homotopic to the constant map at $y_0$. -/
theorem IsEilenbergMacLaneSpace.homotopic_const_of_forall_isEmpty_cell [CWComplex (univ : Set X)]
    {G : Type w} [Group G] {n : ℕ} [NeZero n] {y₀ : Y} (hY : IsEilenbergMacLaneSpace G n Y y₀)
    (hc : ∀ m, n ≤ m → IsEmpty (cell (univ : Set X) m)) (f : C(X, Y)) :
    f.Homotopic (ContinuousMap.const X y₀) :=
  have := hY.pathConnectedSpace
  TauCeti.homotopic_const_of_forall_isEmpty_cell y₀ hc
    (fun _ _ hk ↦ hY.subsingleton_homotopyGroup hk.ne) f

/-- Any two continuous maps from a Hausdorff CW complex $X$ with no cells of dimension $\ge n$
into a $K(G, n)$ space $(Y, y_0)$ are freely homotopic. -/
theorem IsEilenbergMacLaneSpace.homotopic_of_forall_isEmpty_cell [CWComplex (univ : Set X)]
    {G : Type w} [Group G] {n : ℕ} [NeZero n] {y₀ : Y} (hY : IsEilenbergMacLaneSpace G n Y y₀)
    (hc : ∀ m, n ≤ m → IsEmpty (cell (univ : Set X) m)) (f g : C(X, Y)) :
    f.Homotopic g :=
  (hY.homotopic_const_of_forall_isEmpty_cell hc f).trans
    (hY.homotopic_const_of_forall_isEmpty_cell hc g).symm

end LowDimensionalNullhomotopy

/-! ### 3. CW replacement, existence of CW-type `K(G, n)` spaces, and the abelian criterion -/

section CWExistence

/-- Cellular CW approximation preserves the $K(G, n)$ property. -/
theorem IsEilenbergMacLaneSpace.cwApproximation {G : Type v} [Group G] {n : ℕ} [NeZero n]
    {Y : Type u} [TopologicalSpace Y] {y : Y} (hY : IsEilenbergMacLaneSpace G n Y y) :
    IsEilenbergMacLaneSpace G n (TauCeti.cwApproximation (TopCat.of Y) y)
      (cwApproximationBasepoint (TopCat.of Y) y) := by
  have : PathConnectedSpace (TopCat.of Y) := hY.pathConnectedSpace
  exact ((isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of Y) y).isEilenbergMacLaneSpace_iff
    (cwApproximationMap_cwApproximationBasepoint (TopCat.of Y) y)).mpr hY

/-- **CW replacement for $K(G, n)$ spaces.** Every $(Y, y)$ of type $K(G, n)$ receives a pointed
weak homotopy equivalence from a Hausdorff CW-type space $(X, x)$ of type $K(G, n)$. -/
theorem IsEilenbergMacLaneSpace.exists_cwType_isWeakHomotopyEquivalence
    {G : Type v} [Group G] {n : ℕ} [NeZero n] {Y : Type u} [TopologicalSpace Y] {y : Y}
    (hY : IsEilenbergMacLaneSpace G n Y y) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (x : X) (w : C(X, Y)),
      T2Space X ∧ CWType X ∧ w x = y ∧ w.IsWeakHomotopyEquivalence ∧
        IsEilenbergMacLaneSpace G n X x := by
  have : PathConnectedSpace (TopCat.of Y) := hY.pathConnectedSpace
  exact ⟨TauCeti.cwApproximation (TopCat.of Y) y, inferInstance,
    cwApproximationBasepoint (TopCat.of Y) y, (cwApproximationMap (TopCat.of Y) y).hom,
    inferInstance, inferInstance, cwApproximationMap_cwApproximationBasepoint (TopCat.of Y) y,
    isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of Y) y, hY.cwApproximation⟩

/-- Every group $G$ admits a Hausdorff CW-type space of type $K(G, 1)$
(`IsEilenbergMacLaneSpaceOne`). -/
theorem exists_cwType_isEilenbergMacLaneSpaceOne (G : Type u) [Group G] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (x : X),
      T2Space X ∧ CWType X ∧ IsEilenbergMacLaneSpaceOne G X x :=
  ⟨classifyingSpace G, inferInstance, classifyingSpaceBasepoint G, inferInstance, inferInstance,
    isEilenbergMacLaneSpaceOne_classifyingSpace G⟩

/-- Every group $G$ admits a Hausdorff CW-type space of type $K(G, 1)$
(`IsEilenbergMacLaneSpace`). -/
theorem exists_cwType_isEilenbergMacLaneSpace_one (G : Type u) [Group G] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (x : X),
      T2Space X ∧ CWType X ∧ IsEilenbergMacLaneSpace G 1 X x :=
  ⟨classifyingSpace G, inferInstance, classifyingSpaceBasepoint G, inferInstance, inferInstance,
    isEilenbergMacLaneSpace_one_iff.2 (isEilenbergMacLaneSpaceOne_classifyingSpace G)⟩

/-- Every abelian group $A$ admits a Hausdorff CW-type space of type $K(A, n)$ in every positive
degree $n \ge 1$. -/
theorem exists_cwType_isEilenbergMacLaneSpace (A : Type) [AddCommGroup A] (n : ℕ) [NeZero n] :
    ∃ (X : Type) (_ : TopologicalSpace X) (x : X),
      T2Space X ∧ CWType X ∧ IsEilenbergMacLaneSpace (Multiplicative A) n X x := by
  rcases n with _ | _ | m
  · exact (NeZero.ne 0 rfl).elim
  · exact exists_cwType_isEilenbergMacLaneSpace_one (Multiplicative A)
  · obtain ⟨Y, _, y, _, hY⟩ := exists_isEilenbergMacLaneSpace A m
    exact ⟨TauCeti.cwApproximation (TopCat.of Y) y, inferInstance,
      cwApproximationBasepoint (TopCat.of Y) y, inferInstance, inferInstance, hY.cwApproximation⟩

/-- For a group $G$ and $m \ge 0$, a based space of type $K(G, m + 2)$ exists if and only if $G$
is commutative. -/
theorem exists_isEilenbergMacLaneSpace_succ_succ_iff_mul_comm (G : Type) [Group G] (m : ℕ) :
    (∃ (X : Type) (_ : TopologicalSpace X) (x : X), IsEilenbergMacLaneSpace G (m + 2) X x) ↔
      ∀ a b : G, a * b = b * a := by
  refine ⟨fun ⟨X, _, x, hX⟩ ↦ hX.mul_comm_of_two_le (Nat.le_add_left 2 m), fun hcomm ↦ ?_⟩
  let cG : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  let aG : AddCommGroup (Additive G) := @Additive.addCommGroup G cG
  obtain ⟨X, htop, x, _, hX⟩ := @exists_isEilenbergMacLaneSpace (Additive G) aG m
  exact ⟨X, htop, x, hX.of_mulEquiv
    { toEquiv := Multiplicative.toAdd.trans Additive.toMul, map_mul' := fun _ _ ↦ rfl }⟩

/-- For a group $G$ and $m \ge 0$, a Hausdorff CW-type based space of type $K(G, m + 2)$ exists if
and only if $G$ is commutative. -/
theorem exists_cwType_isEilenbergMacLaneSpace_succ_succ_iff_mul_comm (G : Type) [Group G] (m : ℕ) :
    (∃ (X : Type) (_ : TopologicalSpace X) (x : X),
      T2Space X ∧ CWType X ∧ IsEilenbergMacLaneSpace G (m + 2) X x) ↔
      ∀ a b : G, a * b = b * a := by
  refine ⟨fun ⟨X, _, x, _, _, hX⟩ ↦ hX.mul_comm_of_two_le (Nat.le_add_left 2 m), fun hcomm ↦ ?_⟩
  let cG : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  let aG : AddCommGroup (Additive G) := @Additive.addCommGroup G cG
  obtain ⟨X, htop, x, hT2, hCW, hX⟩ :=
    @exists_cwType_isEilenbergMacLaneSpace (Additive G) aG (m + 2) inferInstance
  exact ⟨X, htop, x, hT2, hCW, hX.of_mulEquiv
    { toEquiv := Multiplicative.toAdd.trans Additive.toMul, map_mul' := fun _ _ ↦ rfl }⟩

end CWExistence

/-! ### 4. Wedge sphere generation, homomorphism realization, and homotopy uniqueness -/

namespace EilenbergMacLane

/-- The $i$-th characteristic $(m + 2)$-sphere loop of `sphereWedge ι (m + 2)` based at
`sphereWedgeBase ι (m + 2)`, obtained by reading the characteristic disk map
`cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i` on the unit cube through
`(diskHomeomorphCube (m + 2)).symm`. -/
def wedgeSphereLoop (ι : Type) (m : ℕ) (i : ι) :
    Ω^ (Fin (m + 2)) (sphereWedge ι (m + 2)) (sphereWedgeBase ι (m + 2)) :=
  ⟨(cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i).hom.comp
      ((diskHomeomorphCube (m + 2)).symm : C(I^(Fin (m + 2)), TopCat.disk.{0} (m + 2))),
    fun t ht ↦ by
      obtain ⟨s, hs⟩ := (diskHomeomorphCube_mem_boundary_iff _).1
        (((diskHomeomorphCube (m + 2)).apply_symm_apply t).symm ▸ ht)
      have h := ConcreteCategory.congr_hom
        (cellAttachment_boundary (sphereWedgeAttachingMap ι (m + 2)) i) s
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hs] at h
      rw [sphereWedgeBase_def]
      exact h.symm⟩

/-- Underlying continuous map of `wedgeSphereLoop ι m i` via `cellAttachmentCell` and
`(diskHomeomorphCube (m + 2)).symm`. -/
theorem wedgeSphereLoop_def (ι : Type) (m : ℕ) (i : ι) :
    (wedgeSphereLoop ι m i : C(I^(Fin (m + 2)), sphereWedge ι (m + 2))) =
      (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i).hom.comp
        ((diskHomeomorphCube (m + 2)).symm : C(I^(Fin (m + 2)), TopCat.disk.{0} (m + 2))) :=
  (rfl)

/-- Pointwise evaluation of `wedgeSphereLoop ι m i` on the unit cube `I^(Fin (m + 2))`. -/
@[simp, grind =]
theorem wedgeSphereLoop_apply (ι : Type) (m : ℕ) (i : ι) (t : I^(Fin (m + 2))) :
    wedgeSphereLoop ι m i t =
      cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i
        ((diskHomeomorphCube (m + 2)).symm t) :=
  (rfl)

private lemma homotopicRel_wedgeBase_of_cell {ι : Type} {m : ℕ} {Z : TopCat.{0}} {z₀ : Z}
    (j₁ j₂ : sphereWedge ι (m + 2) ⟶ Z)
    (hj₁ : j₁ (sphereWedgeBase ι (m + 2)) = z₀) (hj₂ : j₂ (sphereWedgeBase ι (m + 2)) = z₀)
    (H : ∀ i : ι, ((cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j₁).hom).HomotopyRel
      (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j₂).hom
      (Set.range (TopCat.diskBoundaryInclusion.{0} (m + 2)))) :
    j₁.hom.HomotopicRel j₂.hom {sphereWedgeBase ι (m + 2)} := by
  let constPath : TopCat.of PUnit.{1} ⟶ TopCat.of C(I, Z) :=
    TopCat.ofHom (ContinuousMap.const _ (ContinuousMap.const I z₀))
  let F : ι → (TopCat.disk.{0} (m + 2) ⟶ TopCat.of C(I, Z)) :=
    fun i ↦ TopCat.ofHom ((H i).toContinuousMap.comp ContinuousMap.prodSwap).curry
  have hcompat (i : ι) :
      sphereWedgeAttachingMap ι (m + 2) i ≫ constPath =
        TopCat.diskBoundaryInclusion.{0} (m + 2) ≫ F i := by
    ext s t
    change z₀ = H i (t, TopCat.diskBoundaryInclusion.{0} (m + 2) s)
    have h0 := (H i).prop' t _ ⟨s, rfl⟩
    have hinit : (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j₁)
        (TopCat.diskBoundaryInclusion.{0} (m + 2) s) = z₀ := by
      rw [← ConcreteCategory.comp_apply, ← Category.assoc, ← cellAttachment_boundary]
      simpa [sphereWedgeBase_def] using hj₁
    exact (h0.trans hinit).symm
  let liftMap := cellAttachmentLift (sphereWedgeAttachingMap ι (m + 2)) constPath F hcompat
  let G : C(I × sphereWedge ι (m + 2), Z) :=
    (ContinuousMap.uncurry liftMap.hom).comp ContinuousMap.prodSwap
  have hslice (t : I) (g : sphereWedge ι (m + 2) ⟶ Z) (hg : g (sphereWedgeBase ι (m + 2)) = z₀)
      (hgd : ∀ i d,
        H i (t, d) = (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ g) d) :
      TopCat.ofHom ⟨fun w ↦ G (t, w), G.continuous.comp (continuous_const.prodMk continuous_id)⟩ =
        g := by
    refine (cellAttachmentAttachCells (sphereWedgeAttachingMap ι (m + 2))).hom_ext ?_ fun i ↦ ?_
    · ext ⟨⟩
      conv_rhs => rw [ConcreteCategory.comp_apply, ← sphereWedgeBase_def]
      exact (DFunLike.congr_fun (ConcreteCategory.congr_hom
        (cellAttachmentIncl_lift (sphereWedgeAttachingMap ι (m + 2)) constPath F hcompat)
        PUnit.unit) t).trans hg.symm
    · rw [congrArg (· ≫ _) (cellAttachmentAttachCells_cell (sphereWedgeAttachingMap ι (m + 2)) i),
        congrArg (· ≫ _) (cellAttachmentAttachCells_cell (sphereWedgeAttachingMap ι (m + 2)) i)]
      ext d
      exact (DFunLike.congr_fun (ConcreteCategory.congr_hom
        (cellAttachmentCell_lift (sphereWedgeAttachingMap ι (m + 2)) constPath F hcompat i) d)
        t).trans (hgd i d)
  refine ⟨{
    toContinuousMap := G
    map_zero_left := ConcreteCategory.congr_hom (hslice 0 j₁ hj₁ fun i d ↦ (H i).apply_zero d)
    map_one_left := ConcreteCategory.congr_hom (hslice 1 j₂ hj₂ fun i d ↦ (H i).apply_one d)
    prop' := fun t w hw ↦ by
      obtain rfl := Set.mem_singleton_iff.1 hw
      conv_lhs => rw [sphereWedgeBase_def]
      have h := ConcreteCategory.congr_hom
        (cellAttachmentIncl_lift (sphereWedgeAttachingMap ι (m + 2)) constPath F hcompat)
        PUnit.unit
      exact (DFunLike.congr_fun h t).trans hj₁.symm }⟩

/-- For every index type $\iota$ and $m \ge 0$, the characteristic sphere classes
`⟦wedgeSphereLoop ι m i⟧` generate the entire group $\pi_{m+2}(W_\iota, w_0)$. -/
theorem closure_range_wedgeSphereLoop (ι : Type) (m : ℕ) :
    Subgroup.closure (G := π_ (m + 2) (sphereWedge ι (m + 2)) (sphereWedgeBase ι (m + 2)))
      (Set.range fun i ↦ ⟦wedgeSphereLoop ι m i⟧) = ⊤ := by
  let q := wedgeSphereLoop ι m
  let φ : ι → (TopCat.diskBoundary.{0} (m + 3) ⟶ sphereWedge ι (m + 2)) :=
    fun i ↦ GenLoop.diskBoundaryMap (q i)
  let W' : TopCat.{0} := cellAttachment φ
  let j : sphereWedge ι (m + 2) ⟶ W' := cellAttachmentIncl φ
  let w₀' : W' := j (sphereWedgeBase ι (m + 2))
  rw [← ker_mapHom_cellAttachmentIncl
    (fun _ hk ↦ subsingleton_homotopyGroup_sphereWedge ι (m + 1) (Nat.le_of_lt_succ hk)) q]
  have hcell (i : ι) :
      Nonempty (((cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j).hom).HomotopyRel
        (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫
          TopCat.ofHom (ContinuousMap.const _ w₀')).hom
        (Set.range (TopCat.diskBoundaryInclusion.{0} (m + 2)))) := by
    have hkill : HomotopyGroup.map j.hom rfl
        (⟦q i⟧ : π_ (m + 2) (sphereWedge ι (m + 2)) (sphereWedgeBase ι (m + 2))) = 1 :=
      map_cellAttachmentIncl_mk_eq_one φ rfl
    rw [HomotopyGroup.map_mk] at hkill
    obtain ⟨H⟩ := Quotient.exact (hkill.trans HomotopyGroup.one_def)
    let e := diskHomeomorphCube.{0} (m + 2)
    have hzero (d : TopCat.disk.{0} (m + 2)) :
        (GenLoop.map j.hom rfl (q i)) (e d) =
          (cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ j) d := by
      rw [GenLoop.map_apply, wedgeSphereLoop_apply, e.symm_apply_apply]
      rfl
    exact ⟨{ toFun := fun p ↦ H (p.1, e p.2)
             continuous_toFun := H.continuous.comp (continuous_fst.prodMk (by fun_prop))
             map_zero_left := fun d ↦ (H.apply_zero (e d)).trans (hzero d)
             map_one_left := fun d ↦ H.apply_one (e d)
             prop' := fun t d hd ↦
               (H.eq_fst t ((diskHomeomorphCube_mem_boundary_iff d).2 hd)).trans (hzero d) }⟩
  have hhom := homotopicRel_wedgeBase_of_cell j
    (TopCat.ofHom (ContinuousMap.const (sphereWedge ι (m + 2)) w₀')) rfl rfl
    (fun i ↦ (hcell i).some)
  have htriv := HomotopyGroup.mapHom_eq_of_homotopicRel (N := Fin (m + 2))
    (f := j.hom) (g := ContinuousMap.const (sphereWedge ι (m + 2)) w₀')
    rfl (Set.mem_singleton _) hhom
  refine eq_top_iff.2 fun a _ ↦ MonoidHom.mem_ker.2 ?_
  rw [htriv, HomotopyGroup.mapHom_apply]
  exact HomotopyGroup.map_continuousMap_const_apply_eq_one w₀' _ a

/-- Pointed maps out of `sphereWedge ι (m + 2)` whose induced maps on $\pi_{m+2}$ intertwine $\psi$
on every `⟦wedgeSphereLoop ι m i⟧` satisfy $(f_2)_* = \psi \circ (f_1)_*$ on all of $\pi_{m+2}$. -/
theorem mapHom_eq_comp_of_forall_wedgeSphereLoop {ι : Type} {m : ℕ} {Z₁ : Type u} {Z₂ : Type v}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] {z₁ : Z₁} {z₂ : Z₂}
    (ψ : π_ (m + 2) Z₁ z₁ →* π_ (m + 2) Z₂ z₂)
    {f₁ : C(sphereWedge ι (m + 2), Z₁)} {f₂ : C(sphereWedge ι (m + 2), Z₂)}
    (hf₁ : f₁ (sphereWedgeBase ι (m + 2)) = z₁) (hf₂ : f₂ (sphereWedgeBase ι (m + 2)) = z₂)
    (h : ∀ i : ι, HomotopyGroup.map f₂ hf₂ (⟦wedgeSphereLoop ι m i⟧ : π_ (m + 2) _ _) =
      ψ (HomotopyGroup.map f₁ hf₁ (⟦wedgeSphereLoop ι m i⟧ : π_ (m + 2) _ _))) :
    HomotopyGroup.mapHom (N := Fin (m + 2)) f₂ hf₂ =
      ψ.comp (HomotopyGroup.mapHom (N := Fin (m + 2)) f₁ hf₁) := by
  let φ₂ := HomotopyGroup.mapHom (N := Fin (m + 2)) f₂ hf₂
  let φ₁ := ψ.comp (HomotopyGroup.mapHom (N := Fin (m + 2)) f₁ hf₁)
  have htop : Subgroup.closure (G := π_ (m + 2) (sphereWedge ι (m + 2)) (sphereWedgeBase ι (m + 2)))
      (Set.range fun i ↦ (⟦wedgeSphereLoop ι m i⟧ : π_ (m + 2) _ _)) ≤ φ₂.eqLocus φ₁ :=
    (Subgroup.closure_le _).2 <| by rintro _ ⟨i, rfl⟩; exact h i
  rw [closure_range_wedgeSphereLoop, top_le_iff] at htop
  exact MonoidHom.ext fun a ↦ SetLike.ext_iff.1 htop a |>.2 (Subgroup.mem_top a)

private def wedgeLiftLoops {ι : Type} {m : ℕ} {Z : Type} [TopologicalSpace Z] {z : Z}
    (L : ι → Ω^ (Fin (m + 2)) Z z) : sphereWedge ι (m + 2) ⟶ TopCat.of Z :=
  cellAttachmentLift (sphereWedgeAttachingMap ι (m + 2)) (TopCat.ofHom (ContinuousMap.const _ z))
    (fun i ↦ GenLoop.diskMap (X := TopCat.of Z) (L i)) fun i ↦ by
      rw [GenLoop.diskBoundaryInclusion_comp_diskMap]; ext; rfl

private lemma wedgeLiftLoops_base {ι : Type} {m : ℕ} {Z : Type} [TopologicalSpace Z] {z : Z}
    (L : ι → Ω^ (Fin (m + 2)) Z z) : wedgeLiftLoops L (sphereWedgeBase ι (m + 2)) = z := by
  rw [sphereWedgeBase_def, ← ConcreteCategory.comp_apply, wedgeLiftLoops, cellAttachmentIncl_lift]
  rfl

private lemma map_wedgeLiftLoops_wedgeSphereLoop {ι : Type} {m : ℕ} {Z : Type} [TopologicalSpace Z]
    {z : Z} (L : ι → Ω^ (Fin (m + 2)) Z z) (i : ι) :
    HomotopyGroup.map (wedgeLiftLoops L).hom (wedgeLiftLoops_base L)
        (⟦wedgeSphereLoop ι m i⟧ :
          π_ (m + 2) (sphereWedge ι (m + 2)) (sphereWedgeBase ι (m + 2))) = ⟦L i⟧ := by
  rw [HomotopyGroup.map_mk]
  congr 1
  ext t
  rw [GenLoop.map_apply, wedgeSphereLoop_apply]
  have hcell : cellAttachmentCell (sphereWedgeAttachingMap ι (m + 2)) i ≫ wedgeLiftLoops L =
      GenLoop.diskMap (X := TopCat.of Z) (L i) := by
    rw [wedgeLiftLoops, cellAttachmentCell_lift]
  exact (ConcreteCategory.congr_hom hcell ((diskHomeomorphCube (m + 2)).symm t)).trans
    ((GenLoop.diskMap_apply _ _).trans
      (congrArg _ ((diskHomeomorphCube (m + 2)).apply_symm_apply t)))

end EilenbergMacLane

section RealizationAndUniqueness

private lemma exists_path_homotopyGroupMulEquivOfPath_map_comp {N : Type*} [Fintype N]
    [Nonempty N] [DecidableEq N] {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace W] {w : W} {x : X} {y : Y}
    [Subsingleton (FundamentalGroup X x)] {f : C(W, X)} {g : C(W, Y)} {t : C(X, W)}
    (H : (f.comp t).Homotopy (ContinuousMap.id X)) (hf : f w = x) (hg : g w = y)
    (ψ : HomotopyGroup N X x →* HomotopyGroup N Y y)
    (hψ : ∀ b, ψ (HomotopyGroup.map f hf b) = HomotopyGroup.map g hg b) :
    ∃ γ : Path (g (t x)) y,
      ∀ a, homotopyGroupMulEquivOfPath γ (HomotopyGroup.map (x := x) (g.comp t) rfl a) = ψ a := by
  subst hf hg
  let α : Path w (t (f w)) := PathConnectedSpace.somePath _ _
  let δ : Path (f (t (f w))) (f w) :=
    (H.evalAt (f w)).cast (ContinuousMap.comp_apply f t (f w)).symm
      (ContinuousMap.id_apply (f w)).symm
  refine ⟨(α.map g.continuous).symm, fun a ↦ ?_⟩
  obtain ⟨b, hb⟩ := (homotopyGroupMulEquivOfPath (N := N) α).surjective
    (HomotopyGroup.map (x := f w) t rfl a)
  have hfs : HomotopyGroup.map (x := f w) (f.comp t) (ContinuousMap.comp_apply f t (f w)) a =
      homotopyGroupMulEquivOfPath (α.map f.continuous) (HomotopyGroup.map f rfl b) := by
    rw [← HomotopyGroup.map_comp_apply f rfl t rfl a, ← hb, homotopyGroupMulEquivOfPath_apply,
      ← homotopyGroupEquivOfPath_apply, map_homotopyGroupEquivOfPath,
      homotopyGroupEquivOfPath_apply, homotopyGroupMulEquivOfPath_apply]
  have hgs : HomotopyGroup.map (x := f w) (g.comp t) rfl a =
      homotopyGroupMulEquivOfPath (α.map g.continuous) (HomotopyGroup.map g rfl b) := by
    rw [← HomotopyGroup.map_comp_apply g rfl t rfl a, ← hb, homotopyGroupMulEquivOfPath_apply,
      ← homotopyGroupEquivOfPath_apply, map_homotopyGroupEquivOfPath,
      homotopyGroupEquivOfPath_apply, homotopyGroupMulEquivOfPath_apply]
  have hfb : HomotopyGroup.map f rfl b = a := by
    have h1 := homotopyGroupTransport_map_map (N := N) H (f w) a
    rw [HomotopyGroup.map_comp_apply] at h1
    rw [← h1, hfs, homotopyGroupMulEquivOfPath_apply]
    change _ = (homotopyGroupTransport δ ∘ homotopyGroupTransport (α.map f.continuous)) _
    rw [← homotopyGroupTransport_trans, ← fundamentalGroup_smul_mk, fundamentalGroup_smul_eq_self]
  rw [hgs, ← homotopyGroupMulEquivOfPath_symm, MulEquiv.symm_apply_apply, ← hψ b, hfb]

private lemma exists_presentation_extension_succ_succ {m : ℕ} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (ψ : π_ (m + 2) X x →* π_ (m + 2) Y y) :
    ∃ (P : TopCat.{0}) (_ : T2Space P) (_ : PathConnectedSpace P) (p₀ : P)
      (f₁X : P ⟶ TopCat.of X) (f₁Y : P ⟶ TopCat.of Y)
      (hf₁X : f₁X p₀ = x) (hf₁Y : f₁Y p₀ = y),
      (∀ k < m + 2, Subsingleton (π_ k P p₀)) ∧
      Function.Bijective (HomotopyGroup.map (N := Fin (m + 2)) (x := p₀) f₁X.hom rfl) ∧
      ∀ a : π_ (m + 2) P p₀,
        ψ (HomotopyGroup.map f₁X.hom hf₁X a) = HomotopyGroup.map f₁Y.hom hf₁Y a := by
  let ι : Type := Ω^ (Fin (m + 2)) X x
  let W : TopCat.{0} := sphereWedge ι (m + 2)
  let w₀ : W := sphereWedgeBase ι (m + 2)
  let f₀X := EilenbergMacLane.wedgeLiftLoops (fun α : ι ↦ α)
  let f₀Y := EilenbergMacLane.wedgeLiftLoops (fun α : ι ↦ Quotient.out (ψ ⟦α⟧))
  have hf₀X := EilenbergMacLane.wedgeLiftLoops_base (fun α : ι ↦ α)
  have hf₀Y := EilenbergMacLane.wedgeLiftLoops_base (fun α : ι ↦ Quotient.out (ψ ⟦α⟧))
  have hqX (α : ι) := EilenbergMacLane.map_wedgeLiftLoops_wedgeSphereLoop (fun α : ι ↦ α) α
  have hqY (α : ι) : HomotopyGroup.map f₀Y.hom hf₀Y
      (⟦EilenbergMacLane.wedgeSphereLoop ι m α⟧ : π_ (m + 2) W w₀) = ψ ⟦α⟧ :=
    (EilenbergMacLane.map_wedgeLiftLoops_wedgeSphereLoop _ α).trans (Quotient.out_eq (ψ ⟦α⟧))
  have hf₀XY : HomotopyGroup.mapHom (N := Fin (m + 2)) f₀Y.hom hf₀Y =
      ψ.comp (HomotopyGroup.mapHom (N := Fin (m + 2)) f₀X.hom hf₀X) :=
    EilenbergMacLane.mapHom_eq_comp_of_forall_wedgeSphereLoop ψ hf₀X hf₀Y
      fun α ↦ (hqY α).trans (congrArg ψ (hqX α).symm)
  let RelW := {r : Ω^ (Fin (m + 2)) W w₀ //
    HomotopyGroup.map f₀X.hom hf₀X (⟦r⟧ : π_ (m + 2) W w₀) = 1}
  let att : RelW → (TopCat.diskBoundary.{0} (m + 3) ⟶ W) := fun r ↦ GenLoop.diskBoundaryMap r.1
  let P : TopCat.{0} := cellAttachment att
  let jP : W ⟶ P := cellAttachmentIncl att
  let p₀ : P := jP w₀
  have hnullX (r : RelW) := (TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq _).1
    ((HomotopyGroup.map_mk_eq_one_iff_nullhomotopic_diskBoundaryMap_comp f₀X hf₀X r.1).1 r.2)
  have hnullY (r : RelW) :
      ∃ F : TopCat.disk.{0} (m + 3) ⟶ TopCat.of Y,
        TopCat.diskBoundaryInclusion (m + 3) ≫ F = att r ≫ f₀Y := by
    refine (TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq _).1
      ((HomotopyGroup.map_mk_eq_one_iff_nullhomotopic_diskBoundaryMap_comp f₀Y hf₀Y r.1).1 ?_)
    have hEq := DFunLike.congr_fun hf₀XY (⟦r.1⟧ : π_ (m + 2) W w₀)
    change HomotopyGroup.map f₀Y.hom hf₀Y (⟦r.1⟧ : π_ (m + 2) W w₀) =
      ψ (HomotopyGroup.map f₀X.hom hf₀X (⟦r.1⟧ : π_ (m + 2) W w₀)) at hEq
    rw [hEq, r.2, map_one]
  let f₁X : P ⟶ TopCat.of X :=
    cellAttachmentLift att f₀X (fun r ↦ (hnullX r).choose) (fun r ↦ (hnullX r).choose_spec.symm)
  let f₁Y : P ⟶ TopCat.of Y :=
    cellAttachmentLift att f₀Y (fun r ↦ (hnullY r).choose) (fun r ↦ (hnullY r).choose_spec.symm)
  have hf₁X_comp : jP ≫ f₁X = f₀X := cellAttachmentIncl_lift _ _ _ _
  have hf₁Y_comp : jP ≫ f₁Y = f₀Y := cellAttachmentIncl_lift _ _ _ _
  have hf₁X : f₁X p₀ = x := (ConcreteCategory.congr_hom hf₁X_comp w₀).trans hf₀X
  have hf₁Y : f₁Y p₀ = y := (ConcreteCategory.congr_hom hf₁Y_comp w₀).trans hf₀Y
  have hP_sub (k : ℕ) (hk : k < m + 2) : Subsingleton (π_ k P p₀) := by
    have := subsingleton_homotopyGroup_sphereWedge ι (m + 1) (Nat.le_of_lt_succ hk)
    exact (bijective_homotopyGroupMap_cellAttachmentIncl att (N := Fin k)
      (by simpa using hk) w₀).2.subsingleton
  have hP_conn : PathConnectedSpace P :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero p₀).2 (hP_sub 0 (by omega))
  have hsurjP := surjective_homotopyGroupMap_cellAttachmentIncl att (N := Fin (m + 2)) (by simp) w₀
  have hcompX : HomotopyGroup.map (N := Fin (m + 2)) f₁X.hom hf₁X ∘
      HomotopyGroup.map jP.hom rfl = HomotopyGroup.map f₀X.hom hf₀X :=
    HomotopyGroup.map_comp_map_of_comp_eq (congrArg TopCat.Hom.hom hf₁X_comp) hf₁X rfl hf₀X
  have hcompY : HomotopyGroup.map (N := Fin (m + 2)) f₁Y.hom hf₁Y ∘
      HomotopyGroup.map jP.hom rfl = HomotopyGroup.map f₀Y.hom hf₀Y :=
    HomotopyGroup.map_comp_map_of_comp_eq (congrArg TopCat.Hom.hom hf₁Y_comp) hf₁Y rfl hf₀Y
  refine ⟨P, inferInstance, hP_conn, p₀, f₁X, f₁Y, hf₁X, hf₁Y, hP_sub, ?_, fun a ↦ ?_⟩
  · have hbij : ∀ {x' : X} (hx' : f₁X p₀ = x'),
        Function.Bijective (HomotopyGroup.map (N := Fin (m + 2)) (x := p₀) f₁X.hom hx') →
          Function.Bijective (HomotopyGroup.map (N := Fin (m + 2)) (x := p₀) f₁X.hom rfl) := by
      rintro _ rfl h; exact h
    have hsurjW : Function.Surjective (HomotopyGroup.map (N := Fin (m + 2)) f₀X.hom hf₀X) :=
      fun c ↦ Quotient.inductionOn c fun α ↦ ⟨⟦EilenbergMacLane.wedgeSphereLoop ι m α⟧, hqX α⟩
    refine hbij hf₁X ⟨?_, Function.Surjective.of_comp (hcompX ▸ hsurjW)⟩
    refine (injective_iff_map_eq_one
      (HomotopyGroup.mapHom (N := Fin (m + 2)) f₁X.hom hf₁X)).2 fun a ha ↦ ?_
    obtain ⟨b, rfl⟩ := hsurjP a
    induction b using Quotient.inductionOn with
    | h r =>
      have hr : HomotopyGroup.map f₀X.hom hf₀X (⟦r⟧ : π_ (m + 2) W w₀) = 1 :=
        (congrFun hcompX ⟦r⟧).symm.trans ha
      exact map_cellAttachmentIncl_mk_eq_one att (i := ⟨r, hr⟩) rfl
  · obtain ⟨b, rfl⟩ := hsurjP a
    have hbX := congrFun hcompX b
    have hbY := congrFun hcompY b
    simp only [Function.comp_apply] at hbX hbY
    rw [hbX, hbY]
    exact (DFunLike.congr_fun hf₀XY b).symm

/-- Every homomorphism $\psi : \pi_{m+2}(X, x) \to \pi_{m+2}(Y, y)$ from a CW-type $K(G, m + 2)$
space into a based space with $\pi_k(Y, y)$ trivial for $k \ge m + 3$ is realized up to basepoint
path transport by a continuous map $f : C(X, Y)$. -/
theorem IsEilenbergMacLaneSpace.exists_path_homotopyGroupMulEquivOfPath_map_succ_succ
    {G : Type w} [Group G] {m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWType X] {x : X} {y : Y} (hX : IsEilenbergMacLaneSpace G (m + 2) X x)
    (hY : ∀ k, m + 3 ≤ k → Subsingleton (π_ k Y y)) (ψ : π_ (m + 2) X x →* π_ (m + 2) Y y) :
    ∃ (f : C(X, Y)) (γ : Path (f x) y),
      ∀ a, homotopyGroupMulEquivOfPath γ (HomotopyGroup.map (x := x) f rfl a) = ψ a := by
  have := hX.pathConnectedSpace
  have : Subsingleton (FundamentalGroup X x) :=
    HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1
      (hX.subsingleton_homotopyGroup (k := 1) (by omega))
  obtain ⟨P, _, _, p₀, f₁X, f₁Y, hf₁X_base, hf₁Y_base, hP_sub, hf₁X_bij, hf₁XY⟩ :=
    exists_presentation_extension_succ_succ ψ
  obtain ⟨FX, hFX_comp, hFX_whe⟩ :=
    f₁X.exists_killHomotopyGroupsIncl_comp_eq_and_isWeakHomotopyEquivalence
      (fun k _ hk ↦ hP_sub k hk) (hf₁X_base.symm ▸ hX) hf₁X_bij
  obtain ⟨FY, hFY_comp⟩ := f₁Y.exists_killHomotopyGroupsIncl_comp_eq (n := m + 3)
    fun k hk ↦ hf₁Y_base.symm ▸ hY k hk
  let K₀ := killHomotopyGroups (m + 3) P p₀
  let jK : P ⟶ K₀ := killHomotopyGroupsIncl (m + 3) P p₀
  let k₀ : K₀ := jK p₀
  have hFX_base : FX k₀ = x := (ConcreteCategory.congr_hom hFX_comp p₀).trans hf₁X_base
  have hFY_base : FY k₀ = y := (ConcreteCategory.congr_hom hFY_comp p₀).trans hf₁Y_base
  have hFXY (a : π_ (m + 2) K₀ k₀) :
      ψ (HomotopyGroup.map FX.hom hFX_base a) = HomotopyGroup.map FY.hom hFY_base a := by
    obtain ⟨b, rfl⟩ := surjective_homotopyGroupMap_killHomotopyGroupsIncl (m + 3) P p₀
      (N := Fin (m + 2)) a
    have hbX : HomotopyGroup.map FX.hom hFX_base (HomotopyGroup.map jK.hom rfl b) =
        HomotopyGroup.map f₁X.hom hf₁X_base b :=
      (HomotopyGroup.map_comp_apply FX.hom hFX_base jK.hom rfl b).trans
        (HomotopyGroup.map_congr (congrArg TopCat.Hom.hom hFX_comp) _ hf₁X_base b)
    have hbY : HomotopyGroup.map FY.hom hFY_base (HomotopyGroup.map jK.hom rfl b) =
        HomotopyGroup.map f₁Y.hom hf₁Y_base b :=
      (HomotopyGroup.map_comp_apply FY.hom hFY_base jK.hom rfl b).trans
        (HomotopyGroup.map_congr (congrArg TopCat.Hom.hom hFY_comp) _ hf₁Y_base b)
    rw [hbX, hbY]
    exact hf₁XY b
  let Kt := TauCeti.cwApproximation K₀ k₀
  let kt₀ := cwApproximationBasepoint K₀ k₀
  let wK := cwApproximationMap K₀ k₀
  let FXt : C(Kt, X) := FX.hom.comp wK.hom
  let FYt : C(Kt, Y) := FY.hom.comp wK.hom
  have hFXt_whe : FXt.IsWeakHomotopyEquivalence :=
    hFX_whe.comp (isWeakHomotopyEquivalence_cwApproximationMap K₀ k₀)
  have hFXt_base : FXt kt₀ = x :=
    (congrArg FX (cwApproximationMap_cwApproximationBasepoint K₀ k₀)).trans hFX_base
  have hFYt_base : FYt kt₀ = y :=
    (congrArg FY (cwApproximationMap_cwApproximationBasepoint K₀ k₀)).trans hFY_base
  have hFXt_Y (a : π_ (m + 2) Kt kt₀) :
      ψ (HomotopyGroup.map FXt hFXt_base a) = HomotopyGroup.map FYt hFYt_base a := by
    rw [← HomotopyGroup.map_comp_apply FX.hom hFX_base wK.hom
        (cwApproximationMap_cwApproximationBasepoint K₀ k₀) a,
      ← HomotopyGroup.map_comp_apply FY.hom hFY_base wK.hom
        (cwApproximationMap_cwApproximationBasepoint K₀ k₀) a]
    exact hFXY _
  let eX : Kt ≃ₕ X := hFXt_whe.homotopyEquiv
  have hright : (FXt.comp eX.invFun).Homotopy (ContinuousMap.id X) := by
    have hr := eX.right_inv.some
    rwa [ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun] at hr
  obtain ⟨γ, hγ⟩ := exists_path_homotopyGroupMulEquivOfPath_map_comp
    (f := FXt) (g := FYt) (t := eX.invFun) hright hFXt_base hFYt_base ψ hFXt_Y
  exact ⟨FYt.comp eX.invFun, γ, hγ⟩

private lemma pi1MulEquivFundamentalGroup_homotopyGroupMulEquivOfPath
    {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y) (u : π_ 1 X x) :
    HomotopyGroup.pi1MulEquivFundamentalGroup (homotopyGroupMulEquivOfPath γ u) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (HomotopyGroup.pi1MulEquivFundamentalGroup u) := by
  rw [homotopyGroupMulEquivOfPath_apply]
  induction u using Quotient.inductionOn with
  | h f =>
    have htr : homotopyGroupTransport γ (⟦f⟧ : π_ 1 X x) =
        (⟦GenLoop.transport γ f⟧ : π_ 1 X y) := homotopyGroupTransport_mk γ f
    have hmk : ∀ {z : X} (g : Ω^ (Fin 1) X z),
        HomotopyGroup.pi1MulEquivFundamentalGroup (⟦g⟧ : π_ 1 X z) =
          FundamentalGroup.fromPath (.mk (_root_.genLoopEquivOfUnique (Fin 1) g)) := fun _ ↦ rfl
    change HomotopyGroup.pi1MulEquivFundamentalGroup
        (homotopyGroupTransport γ (⟦f⟧ : π_ 1 X x)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (HomotopyGroup.pi1MulEquivFundamentalGroup (⟦f⟧ : π_ 1 X x))
    rw [htr, hmk, hmk, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
    let q : Path x x := _root_.genLoopEquivOfUnique (Fin 1) f
    let r : Path y y := _root_.genLoopEquivOfUnique (Fin 1) (GenLoop.transport γ f)
    let H := GenLoop.collarHomotopyAlong γ f
    let K : (q : C(I, X)).Homotopy (r : C(I, X)) :=
      ⟨⟨fun ts ↦ H.toHomotopy (ts.1, fun _ ↦ ts.2), H.toHomotopy.continuous.comp (by fun_prop)⟩,
        fun s ↦ by simp [q, genLoopEquivOfUnique], fun s ↦ by simp [r, genLoopEquivOfUnique]⟩
    have hK := (Path.Homotopic.map_trans_evalAt K Path.id).pathCast q.source.symm r.target.symm
    have hq : (Path.id.map q.continuous).cast q.source.symm q.target.symm = q := by ext; rfl
    have hr : (Path.id.map r.continuous).cast r.source.symm r.target.symm = r := by ext; rfl
    have hp₀ : (K.evalAt 0).cast q.source.symm r.source.symm = γ := by
      ext t; exact H.map_boundary t (fun _ ↦ 0) ⟨0, Or.inl rfl⟩
    have hp₁ : (K.evalAt 1).cast q.target.symm r.target.symm = γ := by
      ext t; exact H.map_boundary t (fun _ ↦ 1) ⟨0, Or.inr rfl⟩
    rw [Path.cast_trans _ _ q.source.symm q.target.symm r.target.symm,
      Path.cast_trans _ _ q.source.symm r.source.symm r.target.symm, hq, hr, hp₀, hp₁] at hK
    apply CategoryTheory.End.ext
    dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
    exact ((Path.Homotopic.refl_trans r).symm.trans
      ((Path.Homotopic.symm_trans γ).symm.hcomp (.refl r))).trans
      ((Path.Homotopic.trans_assoc γ.symm γ r).trans ((Path.Homotopic.refl γ.symm).hcomp hK.symm))

/-- Every isomorphism $\varphi : \pi_n(X, x) \simeq^* \pi_n(Y, y)$ between CW-type $K(G, n)$ and
$K(H, n)$ spaces ($n \ge 1$) is realized up to basepoint path transport by a homotopy equivalence
$e : X \simeq_h Y$. -/
theorem IsEilenbergMacLaneSpace.exists_homotopyEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    {n : ℕ} [NeZero n] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWType X] [CWType Y]
    {x : X} {y : Y} (hX : IsEilenbergMacLaneSpace G n X x) (hY : IsEilenbergMacLaneSpace H n Y y)
    (φ : π_ n X x ≃* π_ n Y y) :
    ∃ (e : X ≃ₕ Y) (γ : Path (e.toFun x) y),
      ∀ a, homotopyGroupMulEquivOfPath γ (HomotopyGroup.map (x := x) e.toFun rfl a) = φ a := by
  rcases n with _ | _ | m
  · exact (NeZero.ne 0 rfl).elim
  · have hX₁ := (isEilenbergMacLaneSpace_one_iff.1 hX).isAspherical
    have hY₁ := (isEilenbergMacLaneSpace_one_iff.1 hY).isAspherical
    let φ₁ : FundamentalGroup X x ≃* FundamentalGroup Y y :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans
        (φ.trans HomotopyGroup.pi1MulEquivFundamentalGroup)
    obtain ⟨e, γ, hγ⟩ := IsAspherical.exists_homotopyEquiv hX₁ hY₁ φ₁
    refine ⟨e, γ, fun a ↦ HomotopyGroup.pi1MulEquivFundamentalGroup.injective ?_⟩
    rw [pi1MulEquivFundamentalGroup_homotopyGroupMulEquivOfPath]
    have hmap : HomotopyGroup.pi1MulEquivFundamentalGroup (HomotopyGroup.map e.toFun rfl a) =
        FundamentalGroup.map e.toFun x (HomotopyGroup.pi1MulEquivFundamentalGroup a) :=
      (HomotopyGroup.pi1EquivFundamentalGroup_map e.toFun rfl a).trans
        (by rw [FundamentalGroup.mapOfEq_rfl]; rfl)
    rw [hmap, hγ]
    simp [φ₁]
  · obtain ⟨f, γ, hγ⟩ := hX.exists_path_homotopyGroupMulEquivOfPath_map_succ_succ
      (fun k hk ↦ hY.subsingleton_homotopyGroup (by omega)) φ.toMonoidHom
    have hf_bij : Function.Bijective (HomotopyGroup.map (N := Fin (m + 2)) (x := x) f rfl) := by
      have hcomp : (homotopyGroupMulEquivOfPath (N := Fin (m + 2)) γ ∘
          HomotopyGroup.map (N := Fin (m + 2)) (x := x) f rfl) = φ := funext hγ
      exact (Function.Bijective.of_comp_iff' (homotopyGroupMulEquivOfPath γ).bijective _).1
        (hcomp ▸ φ.bijective)
    have hf_whe : f.IsWeakHomotopyEquivalence :=
      (hX.isWeakHomotopyEquivalence_iff (hY.of_basepoint (f x)) rfl).2 hf_bij
    refine ⟨hf_whe.homotopyEquiv, ?_⟩
    rw [ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun]
    exact ⟨γ, hγ⟩

/-- **Homotopy uniqueness of CW-type $K(G, n)$ spaces.** Any two spaces of CW type that are
Eilenberg--Mac Lane spaces of type $K(G, n)$ ($n \ge 1$) are homotopy equivalent. -/
theorem IsEilenbergMacLaneSpace.nonempty_homotopyEquiv {G : Type v} [Group G] {n : ℕ} [NeZero n]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWType X] [CWType Y] {x : X} {y : Y}
    (hX : IsEilenbergMacLaneSpace G n X x) (hY : IsEilenbergMacLaneSpace G n Y y) :
    Nonempty (X ≃ₕ Y) :=
  let ⟨eX⟩ := hX.nonempty_homotopyGroupMulEquiv
  let ⟨eY⟩ := hY.nonempty_homotopyGroupMulEquiv
  let ⟨e, _⟩ := hX.exists_homotopyEquiv hY (eX.trans eY.symm)
  ⟨e⟩

/-! ### 5. Concrete `[Nontrivial]` witnesses on `Circle` -/

private def circleHomeomorphWedgeSumPUnit :
    Circle ≃ₜ WedgeSum (fun _ : PUnit.{1} ↦ (1 : Circle)) where
  toFun := WedgeSum.incl (fun _ : PUnit.{1} ↦ (1 : Circle)) PUnit.unit
  invFun := WedgeSum.proj (fun _ : PUnit.{1} ↦ (1 : Circle)) PUnit.unit
  left_inv z := WedgeSum.proj_incl_self (x := fun _ : PUnit.{1} ↦ (1 : Circle)) PUnit.unit z
  right_inv w := by induction w using WedgeSum.ind with | base => simp | incl i _ => cases i; simp
  continuous_toFun := (WedgeSum.incl _ _).continuous
  continuous_invFun := (WedgeSum.proj _ _).continuous

/-- The complex unit circle `Circle` is an Eilenberg--Mac Lane space of type $K(\mathbb{Z}, 1)$ at
every basepoint. -/
theorem isEilenbergMacLaneSpace_circle_one (z : Circle) :
    IsEilenbergMacLaneSpace (Multiplicative ℤ) 1 Circle z :=
  isEilenbergMacLaneSpace_one_iff.2 <|
    (AddCircle.isEilenbergMacLaneSpaceOne (2 * Real.pi) Real.two_pi_pos.ne' 0).of_homotopyEquiv
      (AddCircle.homeomorphCircle Real.two_pi_pos.ne').toHomotopyEquiv z

/-- Every CW-type space of type $K(\mathbb{Z}, 1)$ is homotopy equivalent to `Circle`. -/
theorem IsEilenbergMacLaneSpace.nonempty_homotopyEquiv_circle {X : Type} [TopologicalSpace X]
    [CWType X] {x : X} (hX : IsEilenbergMacLaneSpace (Multiplicative ℤ) 1 X x) :
    Nonempty (X ≃ₕ Circle) :=
  hX.nonempty_homotopyEquiv (isEilenbergMacLaneSpace_circle_one 1)

/-- Every continuous map from `Circle` into an Eilenberg--Mac Lane space of type $K(G, 2)$ (in
particular $K(\mathbb{Z}, 2)$) is nullhomotopic. -/
theorem IsEilenbergMacLaneSpace.nullhomotopic_circle_of_two {G : Type u} [Group G] {Y : Type v}
    [TopologicalSpace Y] {y₀ : Y} (hY : IsEilenbergMacLaneSpace G 2 Y y₀) (f : C(Circle, Y)) :
    f.Nullhomotopic := by
  let e := circleHomeomorphWedgeSumPUnit
  have hg := hY.homotopic_const_of_forall_isEmpty_cell
    (X := WedgeSum (fun _ : PUnit.{1} ↦ (1 : Circle)))
    (fun _ hm ↦ WedgeSum.isEmpty_cell_circleCWComplex hm)
    (f.comp ⟨e.symm, e.symm.continuous⟩)
  have hfe : (f.comp ⟨e.symm, e.symm.continuous⟩).comp ⟨e, e.continuous⟩ = f := by ext z; simp [e]
  exact ⟨y₀, hfe ▸ hg.comp (ContinuousMap.Homotopic.refl ⟨e, e.continuous⟩)⟩

/-- Separation witness between degree $2$ and degree $1$: every continuous map from `Circle` into a
$K(G, 2)$ space is nullhomotopic, whereas the identity map of `Circle` (which is a
$K(\mathbb{Z}, 1)$ space) is not nullhomotopic (`ContinuousMap.not_nullhomotopic_id_circle`). -/
theorem IsEilenbergMacLaneSpace.nullhomotopic_circle_and_not_nullhomotopic_id
    {G : Type u} [Group G] {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (hY : IsEilenbergMacLaneSpace G 2 Y y₀) :
    (∀ f : C(Circle, Y), f.Nullhomotopic) ∧ ¬ (ContinuousMap.id Circle).Nullhomotopic :=
  ⟨hY.nullhomotopic_circle_of_two, ContinuousMap.not_nullhomotopic_id_circle⟩

end RealizationAndUniqueness

end TauCeti
