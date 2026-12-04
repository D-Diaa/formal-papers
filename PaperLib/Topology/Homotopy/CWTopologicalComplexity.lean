module

public import PaperLib.Topology.Homotopy.RelativeTopologicalComplexity
public import TauCeti.Topology.CWComplex.Classical.Product
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Basic

import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.CWComplex.Classical.Compression
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.TietzeExtension

/-!
# CW Complexes, Product Inequalities, and Connectivity Bounds for LS Category and TC

This module proves the normality of Hausdorff CW complexes, Ostrand's open-partition shrinking
lemma, and the product subadditivity inequalities for Schwarz sectional category,
Lusternik--Schnirelmann category, and Farber topological complexity.

## Main declarations

- `TopologicalComplexity.normalSpace_of_cwComplex`: every CW complex in a Hausdorff ambient space is
  a normal topological space.
- `TopologicalComplexity.exists_levelwiseDisjoint_openCover_of_normalSpace`: Ostrand's
  open-partition shrinking lemma for finite open covers of normal spaces.
- `ContinuousMap.HasStrictSectionOn.iUnion_of_pairwiseDisjoint`,
  `ContinuousMap.HasHomotopySectionOn.iUnion_of_pairwiseDisjoint`: gluing strict and homotopy
  sections across pairwise disjoint open sets.
- `TopologicalComplexity.sectionalCategoryCount_prod_le`,
  `TopologicalComplexity.sectionalCategory_prod_le`,
  `TopologicalComplexity.lsCategoryCount_prod_le`,
  `TopologicalComplexity.normalizedLSCategory_prod_le`,
  `TopologicalComplexity.topologicalComplexityCount_prod_le`,
  `TopologicalComplexity.topologicalComplexity_prod_le`,
  `TopologicalComplexity.topologicalComplexityCount_prod_le_of_cwComplex`,
  `TopologicalComplexity.topologicalComplexity_prod_le_of_cwComplex`: product inequalities for
  sectional category, Lusternik--Schnirelmann category, and topological complexity.
-/

@[expose] public section

open Metric Set ContinuousMap TopologicalSpace Topology Topology.RelCWComplex TauCeti
open scoped unitInterval Topology Topology.Homotopy

private def prodOpens {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Opens X) (V : Opens Y) : Opens (X × Y) :=
  ⟨(U : Set X) ×ˢ (V : Set Y), U.isOpen.prod V.isOpen⟩

/-! ### 1. Gluing Strict and Homotopy Sections on Pairwise Disjoint Opens -/

namespace ContinuousMap
section DisjointGluing
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

private noncomputable def glueOpensMap {ι : Type*} (U : ι → Opens B)
    (hdisj : Pairwise fun i j ↦ Disjoint (U i : Set B) (U j : Set B))
    {Y : Type*} [TopologicalSpace Y]
    (f : ∀ i, C(U i, Y)) : C((⨆ i, U i : Opens B), Y) := by
  classical
  have hex : ∀ w : (⨆ i, U i : Opens B), ∃ i, (w : B) ∈ (U i : Set B) := fun w ↦ by
    have hw : (w : B) ∈ ((⨆ i, U i : Opens B) : Set B) := w.2
    simpa only [Opens.coe_iSup, mem_iUnion] using hw
  let g : (⨆ i, U i : Opens B) → Y := fun w ↦ f (hex w).choose ⟨w.1, (hex w).choose_spec⟩
  have hg_eq (i : ι) (w : (⨆ i, U i : Opens B)) (hw : (w : B) ∈ U i) :
      g w = f i ⟨w.1, hw⟩ := by
    have hi : (hex w).choose = i := by
      by_contra hne
      exact (hdisj hne).notMem_of_mem_left (hex w).choose_spec hw
    subst hi
    rfl
  refine ⟨g, continuous_iff_continuousAt.mpr fun w₀ ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hex w₀
  let V : Set (⨆ i, U i : Opens B) := {w | (w : B) ∈ U i₀}
  have hVopen : IsOpen V := (U i₀).isOpen.preimage continuous_subtype_val
  let φ : C(V, Y) := (f i₀).comp
    ⟨fun w : V ↦ ⟨w.1.1, w.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hcont : ContinuousOn g V :=
    continuousOn_iff_continuous_domRestrict.mpr
      (φ.continuous.congr fun w ↦ (hg_eq i₀ w.1 w.2).symm)
  exact hcont.continuousAt (hVopen.mem_nhds hi₀)

private lemma glueOpensMap_apply {ι : Type*} (U : ι → Opens B)
    (hdisj : Pairwise fun i j ↦ Disjoint (U i : Set B) (U j : Set B))
    {Y : Type*} [TopologicalSpace Y]
    (f : ∀ i, C(U i, Y)) (i : ι) (w : (⨆ i, U i : Opens B)) (hw : (w : B) ∈ U i) :
    glueOpensMap U hdisj f w = f i ⟨w.1, hw⟩ := by
  classical
  simp only [glueOpensMap, ContinuousMap.coe_mk]
  set hex : ∀ w : (⨆ i, U i : Opens B), ∃ i, (w : B) ∈ (U i : Set B) := fun w ↦ by
    have hw' : (w : B) ∈ ((⨆ i, U i : Opens B) : Set B) := w.2
    simpa only [Opens.coe_iSup, mem_iUnion] using hw'
  have hi : (hex w).choose = i := by
    by_contra hne
    exact (hdisj hne).notMem_of_mem_left (hex w).choose_spec hw
  subst hi
  rfl

/-- **Gluing strict sections on pairwise disjoint open sets**: if `U : ι → Opens B` are pairwise
disjoint open subsets of `B` and each `U i` admits a strict continuous section of `p : C(E, B)`,
then `⋃ i, (U i : Set B)` admits a strict continuous section of `p`. -/
theorem HasStrictSectionOn.iUnion_of_pairwiseDisjoint {p : C(E, B)} {ι : Type*}
    {U : ι → Opens B} (hdisj : Pairwise fun i j ↦ Disjoint (U i : Set B) (U j : Set B))
    (hsec : ∀ i, p.HasStrictSectionOn (U i : Set B)) :
    p.HasStrictSectionOn (⋃ i, (U i : Set B)) := by
  choose s hs using hsec
  let W : Opens B := ⨆ i, U i
  have hW : (W : Set B) = ⋃ i, (U i : Set B) := by simp [W]
  rw [← hW]
  refine ⟨glueOpensMap U hdisj s, ContinuousMap.ext fun w ↦ ?_⟩
  have hw : (w : B) ∈ ⋃ i, (U i : Set B) := by rw [← hW]; exact w.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  rw [ContinuousMap.comp_apply, glueOpensMap_apply U hdisj s i w hi]
  exact ContinuousMap.congr_fun (hs i) ⟨w.1, hi⟩

/-- **Gluing homotopy sections on pairwise disjoint open sets**: if `U : ι → Opens B` are pairwise
disjoint open subsets of `B` and each `U i` admits a homotopy section of `p : C(E, B)`, then
`⋃ i, (U i : Set B)` admits a homotopy section of `p`. -/
theorem HasHomotopySectionOn.iUnion_of_pairwiseDisjoint {p : C(E, B)} {ι : Type*}
    {U : ι → Opens B} (hdisj : Pairwise fun i j ↦ Disjoint (U i : Set B) (U j : Set B))
    (hsec : ∀ i, p.HasHomotopySectionOn (U i : Set B)) :
    p.HasHomotopySectionOn (⋃ i, (U i : Set B)) := by
  choose s hs using hsec
  let H : ∀ i, (p.comp (s i)).Homotopy (subtypeVal (U i : Set B)) := fun i ↦ (hs i).some
  let W : Opens B := ⨆ i, U i
  have hW : (W : Set B) = ⋃ i, (U i : Set B) := by simp [W]
  rw [← hW]
  let sW : C(W, E) := glueOpensMap U hdisj s
  let IU : ι → Opens (I × B) := fun i ↦ prodOpens (⊤ : Opens I) (U i)
  have hIdisj : Pairwise fun i j ↦ Disjoint (IU i : Set (I × B)) (IU j : Set (I × B)) := by
    intro i j hij
    exact (hdisj hij).set_prod_right univ univ
  let eI : (⨆ i, IU i : Opens (I × B)) ≃ₜ I × W :=
    { toFun q := ⟨q.1.1, ⟨q.1.2, by
        have hq : q.1 ∈ ((⨆ i, IU i : Opens (I × B)) : Set (I × B)) := q.2
        rw [Opens.coe_iSup] at hq
        obtain ⟨i, hi⟩ := mem_iUnion.mp hq
        have hw : (q.1.2 : B) ∈ (W : Set B) := hW.symm ▸ mem_iUnion.mpr ⟨i, hi.2⟩
        exact hw⟩⟩
      invFun q := ⟨(q.1, q.2.1), by
        have hq2 : (q.2 : B) ∈ ⋃ i, (U i : Set B) := by rw [← hW]; exact q.2.2
        obtain ⟨i, hi⟩ := mem_iUnion.mp hq2
        have hmem : (q.1, q.2.1) ∈ ((⨆ i, IU i : Opens (I × B)) : Set (I × B)) := by
          rw [Opens.coe_iSup]
          exact mem_iUnion.mpr ⟨i, trivial, hi⟩
        exact hmem⟩
      left_inv q := by ext <;> rfl
      right_inv q := by ext <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let HI : ∀ i, C(IU i, B) := fun i ↦
    (H i).toContinuousMap.comp ⟨fun q ↦ (q.1.1, ⟨q.1.2, q.2.2⟩), by fun_prop⟩
  let HW : C(I × W, B) := (glueOpensMap IU hIdisj HI).comp eI.symm
  refine ⟨sW, ⟨{
    toContinuousMap := HW
    map_zero_left w := by
      have hw : (w : B) ∈ ⋃ i, (U i : Set B) := by rw [← hW]; exact w.2
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      have hmem : (0, w.1) ∈ (IU i : Set (I × B)) := ⟨trivial, hi⟩
      change glueOpensMap IU hIdisj HI (eI.symm (0, w)) = p (sW w)
      rw [glueOpensMap_apply IU hIdisj HI i (eI.symm (0, w)) hmem,
        glueOpensMap_apply U hdisj s i w hi]
      exact (H i).apply_zero ⟨w.1, hi⟩
    map_one_left w := by
      have hw : (w : B) ∈ ⋃ i, (U i : Set B) := by rw [← hW]; exact w.2
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      have hmem : (1, w.1) ∈ (IU i : Set (I × B)) := ⟨trivial, hi⟩
      change glueOpensMap IU hIdisj HI (eI.symm (1, w)) = w.1
      rw [glueOpensMap_apply IU hIdisj HI i (eI.symm (1, w)) hmem]
      exact (H i).apply_one ⟨w.1, hi⟩ }⟩⟩
end DisjointGluing
end ContinuousMap

namespace TopologicalComplexity

/-! ### 2. Normality of CW Complexes -/

section CWNormality

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

private noncomputable def skelUrysohnStep {s t : Set C} (hs : IsClosed s) (ht : IsClosed t)
    (hst : Disjoint s t) (n : ℕ) (fn : C((skeletonLT C (n : ℕ∞) : Set X), ℝ))
    (hfn0 : ∀ (x : X) (hx : x ∈ (skeletonLT C (n : ℕ∞) : Set X)),
      (⟨x, (skeletonLT C (n : ℕ∞)).subset_complex hx⟩ : C) ∈ s → fn ⟨x, hx⟩ = 0)
    (hfn1 : ∀ (x : X) (hx : x ∈ (skeletonLT C (n : ℕ∞) : Set X)),
      (⟨x, (skeletonLT C (n : ℕ∞)).subset_complex hx⟩ : C) ∈ t → fn ⟨x, hx⟩ = 1) :
    {fn1 : C((skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X), ℝ) //
      (∀ (x : X) (hx : x ∈ (skeletonLT C (n : ℕ∞) : Set X)),
        fn1 ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩ = fn ⟨x, hx⟩) ∧
      (∀ (x : X) (hx : x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)),
        (⟨x, (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex hx⟩ : C) ∈ s → fn1 ⟨x, hx⟩ = 0) ∧
      (∀ (x : X) (hx : x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)),
        (⟨x, (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex hx⟩ : C) ∈ t → fn1 ⟨x, hx⟩ = 1)} := by
  classical
  have hex_cell (j : cell C n) : ∃ K : C(closedBall (0 : Fin n → ℝ) 1, ℝ),
      (∀ (y : closedBall (0 : Fin n → ℝ) 1) (hy : (y : Fin n → ℝ) ∈ sphere 0 1),
        K y = fn ⟨map n j y, cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩⟩) ∧
      (∀ y : closedBall (0 : Fin n → ℝ) 1,
        (⟨map n j y, closedCell_subset_complex n j ⟨y, y.2, rfl⟩⟩ : C) ∈ s → K y = 0) ∧
      (∀ y : closedBall (0 : Fin n → ℝ) 1,
        (⟨map n j y, closedCell_subset_complex n j ⟨y, y.2, rfl⟩⟩ : C) ∈ t → K y = 1) := by
    let D_j := closedBall (0 : Fin n → ℝ) 1
    let S_j : Set D_j := {y : D_j | (y : Fin n → ℝ) ∈ sphere 0 1}
    have hSj : IsClosed S_j := isClosed_sphere.preimage continuous_subtype_val
    let ι_j : C(D_j, C) :=
      ⟨fun y ↦ ⟨map n j y, closedCell_subset_complex n j ⟨y, y.2, rfl⟩⟩,
        (continuous_map_closedBall j).subtype_mk _⟩
    let φ_j : C(S_j, ℝ) :=
      ⟨fun y ↦ fn ⟨map n j y.1, cellFrontier_subset_skeletonLT n j ⟨y.1, y.2, rfl⟩⟩,
        fn.continuous.comp
          (((continuous_map_closedBall j).comp continuous_subtype_val).subtype_mk _)⟩
    obtain ⟨K, hKφ, hKs, hKt⟩ := ContinuousMap.exists_extension_eqOn_const
      (Topology.IsClosedEmbedding.subtypeVal hSj) φ_j
      (hs.preimage ι_j.continuous) (ht.preimage ι_j.continuous) (hst.preimage ι_j)
      (a := 0) (b := 1)
      (fun y hy ↦ hfn0 _ _ hy)
      (fun y hy ↦ hfn1 _ _ hy)
    exact ⟨K, fun y hy ↦ congrFun hKφ ⟨y, hy⟩, fun y hy ↦ hKs hy, fun y hy ↦ hKt hy⟩
  choose K hKφ hKs hKt using hex_cell
  let G : C(Unit × (skeletonLT C (n : ℕ∞) : Set X), ℝ) := fn.comp ContinuousMap.snd
  let KU : cell C n → C(Unit × closedBall (0 : Fin n → ℝ) 1, ℝ) :=
    fun j ↦ (K j).comp ContinuousMap.snd
  have hex := exists_continuousMap_prod_skeletonLT_succ (C := C) G KU
    fun j _ y hy ↦ hKφ j y hy
  let F := hex.choose
  obtain ⟨hFG, hFK⟩ := hex.choose_spec
  let fn1 : C((skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X), ℝ) :=
    F.comp ⟨fun x ↦ ((), x), by fun_prop⟩
  refine ⟨fn1, fun x hx ↦ hFG () x hx, fun x hx hxs ↦ ?_, fun x hx hxt ↦ ?_⟩
  · obtain hx' | ⟨j, y, hy, rfl⟩ := mem_skeletonLT_or_exists_map hx
    · have hsub : (⟨x, hx⟩ : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) =
          ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx'⟩ := rfl
      rw [hsub]
      exact (hFG () x hx').trans (hfn0 x hx' hxs)
    · have hyb : (⟨map n j y, hx⟩ : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) =
          ⟨map n j y, map_mem_skeletonLT_succ j hy.le⟩ := rfl
      rw [hyb]
      exact (hFK j () ⟨y, mem_closedBall_zero_iff.2 hy.le⟩).trans
        (hKs j ⟨y, mem_closedBall_zero_iff.2 hy.le⟩ hxs)
  · obtain hx' | ⟨j, y, hy, rfl⟩ := mem_skeletonLT_or_exists_map hx
    · have hsub : (⟨x, hx⟩ : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) =
          ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx'⟩ := rfl
      rw [hsub]
      exact (hFG () x hx').trans (hfn1 x hx' hxt)
    · have hyb : (⟨map n j y, hx⟩ : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) =
          ⟨map n j y, map_mem_skeletonLT_succ j hy.le⟩ := rfl
      rw [hyb]
      exact (hFK j () ⟨y, mem_closedBall_zero_iff.2 hy.le⟩).trans
        (hKt j ⟨y, mem_closedBall_zero_iff.2 hy.le⟩ hxt)

private noncomputable def skelUrysohnSeq {s t : Set C} (hs : IsClosed s) (ht : IsClosed t)
    (hst : Disjoint s t) :
    (n : ℕ) → {fn : C((skeletonLT C (n : ℕ∞) : Set X), ℝ) //
      (∀ (x : X) (hx : x ∈ (skeletonLT C (n : ℕ∞) : Set X)),
        (⟨x, (skeletonLT C (n : ℕ∞)).subset_complex hx⟩ : C) ∈ s → fn ⟨x, hx⟩ = 0) ∧
      (∀ (x : X) (hx : x ∈ (skeletonLT C (n : ℕ∞) : Set X)),
        (⟨x, (skeletonLT C (n : ℕ∞)).subset_complex hx⟩ : C) ∈ t → fn ⟨x, hx⟩ = 1)}
  | 0 =>
    ⟨⟨fun x ↦ False.elim (by have hx := x.2; simp [skeletonLT_zero_eq_base] at hx),
        continuous_iff_continuousAt.mpr fun x ↦
          False.elim (by have hx := x.2; simp [skeletonLT_zero_eq_base] at hx)⟩,
      fun _ hx _ ↦ False.elim (by simp [skeletonLT_zero_eq_base] at hx),
      fun _ hx _ ↦ False.elim (by simp [skeletonLT_zero_eq_base] at hx)⟩
  | n + 1 =>
    let ih := skelUrysohnSeq hs ht hst n
    let step := skelUrysohnStep C hs ht hst n ih.1 ih.2.1 ih.2.2
    ⟨step.1, step.2.2⟩

private lemma skelUrysohnSeq_succ_apply {s t : Set C} (hs : IsClosed s) (ht : IsClosed t)
    (hst : Disjoint s t) (n : ℕ) (x : X) (hx : x ∈ (skeletonLT C (n : ℕ∞) : Set X)) :
    (skelUrysohnSeq C hs ht hst (n + 1)).1
        ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩ =
      (skelUrysohnSeq C hs ht hst n).1 ⟨x, hx⟩ :=
  (skelUrysohnStep C hs ht hst n (skelUrysohnSeq C hs ht hst n).1
    (skelUrysohnSeq C hs ht hst n).2.1 (skelUrysohnSeq C hs ht hst n).2.2).2.1 x hx

/-- **Normality of CW complexes**: every CW complex `C` in a Hausdorff space `X` is a
`NormalSpace`. -/
theorem normalSpace_of_cwComplex : NormalSpace C := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  let eSkel (n : ℕ) :
      (skeletonLT C ((0 + n : ℕ) : ℕ∞) : Set X) ≃ₜ (skeletonLT C (n : ℕ∞) : Set X) :=
    Homeomorph.setCongr (by rw [zero_add])
  let F : ∀ n : ℕ, C(Unit × (skeletonLT C ((0 + n : ℕ) : ℕ∞) : Set X), ℝ) :=
    fun n ↦ ((skelUrysohnSeq C hs ht hst n).1.comp (eSkel n : C(_, _))).comp
      ContinuousMap.snd
  obtain ⟨G, hG⟩ := exists_continuousMap_prod_complex_of_skeletonLT (C := C) (Z := Unit) (k := 0) F
    fun n _ x hx ↦ by
      dsimp only [F, eSkel, ContinuousMap.comp_apply, ContinuousMap.snd_apply]
      exact skelUrysohnSeq_succ_apply C hs ht hst n x (by simpa using hx)
  let f : C(C, ℝ) := G.comp ⟨fun c ↦ ((), c), by fun_prop⟩
  have hf0 : EqOn f (fun _ ↦ 0) s := by
    intro c hc
    obtain ⟨n, hn⟩ := exists_mem_skeletonLT_add 0 c.2
    have h1 := hG n () c.1 hn
    dsimp only [F, eSkel, ContinuousMap.comp_apply, ContinuousMap.snd_apply] at h1
    have h2 := (skelUrysohnSeq C hs ht hst n).2.1 c.1 (by simpa using hn) hc
    exact h1.trans h2
  have hf1 : EqOn f (fun _ ↦ 1) t := by
    intro c hc
    obtain ⟨n, hn⟩ := exists_mem_skeletonLT_add 0 c.2
    have h1 := hG n () c.1 hn
    dsimp only [F, eSkel, ContinuousMap.comp_apply, ContinuousMap.snd_apply] at h1
    have h2 := (skelUrysohnSeq C hs ht hst n).2.2 c.1 (by simpa using hn) hc
    exact h1.trans h2
  refine ⟨f ⁻¹' Iio (1 / 2 : ℝ), f ⁻¹' Ioi (1 / 2 : ℝ),
    isOpen_Iio.preimage f.continuous, isOpen_Ioi.preimage f.continuous,
    fun c hc ↦ by simp [hf0 hc],
    fun c hc ↦ by simp [hf1 hc]; norm_num,
    disjoint_left.mpr fun c hc1 hc2 ↦ ?_⟩
  simp only [mem_preimage, mem_Iio, mem_Ioi] at hc1 hc2
  linarith

end CWNormality

/-! ### 3. Ostrand's Open-Partition Shrinking Lemma -/

section Ostrand

variable {B : Type*} [TopologicalSpace B] [NormalSpace B]

private lemma exists_openCover_closure_subset {ι : Type*} [Finite ι]
    {F : Set B} (hF : IsClosed F) (U : ι → Opens B) (hFU : F ⊆ ⋃ i, (U i : Set B)) :
    ∃ V : ι → Opens B,
      (F ⊆ ⋃ i, (V i : Set B)) ∧ ∀ i, closure (V i : Set B) ⊆ (U i : Set B) := by
  classical
  have := Fintype.ofFinite ι
  have hstep : ∀ s : Finset ι, ∃ V : ι → Opens B,
      (F ⊆ ⋃ i, (V i : Set B)) ∧
      (∀ i ∈ s, closure (V i : Set B) ⊆ (U i : Set B)) ∧
      (∀ i ∉ s, V i = U i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨U, hFU, by simp, fun _ _ ↦ rfl⟩
    | @insert a s ha ih =>
      obtain ⟨V, hFV, hVs, hVout⟩ := ih
      let C : Set B := F ∩ (⋃ i ∈ (Finset.univ.erase a), (V i : Set B))ᶜ
      have hCclosed : IsClosed C :=
        hF.inter (isOpen_biUnion fun i _ ↦ (V i).isOpen).isClosed_compl
      have hCV : C ⊆ (V a : Set B) := by
        intro x ⟨hxF, hxnot⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hFV hxF)
        by_cases hia : i = a
        · exact hia ▸ hi
        · exfalso
          exact hxnot (mem_biUnion (Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩) hi)
      obtain ⟨W, hWopen, hCW, hWU⟩ := normal_exists_closure_subset hCclosed (V a).isOpen hCV
      let V' : ι → Opens B := Function.update V a ⟨W, hWopen⟩
      refine ⟨V', fun x hxF ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases hxother : x ∈ ⋃ i ∈ (Finset.univ.erase a), (V i : Set B)
        · obtain ⟨i, hi_erase, hxi⟩ := mem_iUnion₂.mp hxother
          have hia : i ≠ a := (Finset.mem_erase.mp hi_erase).1
          exact mem_iUnion.mpr ⟨i, by simpa [V', hia] using hxi⟩
        · have hxW : x ∈ W := hCW ⟨hxF, hxother⟩
          exact mem_iUnion.mpr ⟨a, by simpa [V'] using hxW⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simp only [V', Function.update_self]
          exact hWU.trans (by rw [hVout i ha])
        · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
          simpa [V', hia] using hVs i his
      · have hia : i ≠ a := fun h ↦ hi (by simp [h])
        have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
        simp [V', hia, hVout i his]
  obtain ⟨V, hFV, hVcl, -⟩ := hstep Finset.univ
  exact ⟨V, hFV, fun i ↦ hVcl i (Finset.mem_univ i)⟩

/-- **Ostrand's open-partition shrinking lemma**: given a finite open cover
`U : Fin (m + 1) → Opens B` of a `NormalSpace B`, there exists a family of open sets
`A : (k : Fin (m + 1)) → {S : Finset (Fin (m + 1)) // S.1.card = k.1 + 1} → Opens B` covering
`univ` such that `(A k S : Set B) ⊆ ⋂ i ∈ S.1, (U i : Set B)` and `A k S`, `A k S'` are disjoint
for `S ≠ S'` at the same level `k`. -/
theorem exists_levelwiseDisjoint_openCover_of_normalSpace {m : ℕ} (U : Fin (m + 1) → Opens B)
    (hU : (univ : Set B) ⊆ ⋃ i, (U i : Set B)) :
    ∃ A : (k : Fin (m + 1)) → {S : Finset (Fin (m + 1)) // S.1.card = k.1 + 1} → Opens B,
      ((univ : Set B) ⊆
        ⋃ (k : Fin (m + 1)) (S : {S : Finset (Fin (m + 1)) // S.1.card = k.1 + 1}),
          (A k S : Set B)) ∧
      (∀ k S, (A k S : Set B) ⊆ ⋂ i ∈ S.1, (U i : Set B)) ∧
      ∀ k S S', S ≠ S' → Disjoint (A k S : Set B) (A k S' : Set B) := by
  classical
  obtain ⟨V, hVcov, hVcl⟩ := exists_openCover_closure_subset isClosed_univ U hU
  have hex_phi (i : Fin (m + 1)) :
      ∃ φ : C(B, ℝ), EqOn φ 0 (U i : Set B)ᶜ ∧ EqOn φ 1 (closure (V i : Set B)) := by
    obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed
      (U i).isOpen.isClosed_compl isClosed_closure
      (disjoint_compl_left_iff_subset.mpr (hVcl i))
    exact ⟨φ, hφ0, hφ1⟩
  choose φ hφ0 hφ1 using hex_phi
  let A : (k : Fin (m + 1)) → {S : Finset (Fin (m + 1)) // S.1.card = k.1 + 1} → Opens B :=
    fun _ S ↦
      ⟨(⋂ i ∈ S.1, {x : B | 0 < φ i x}) ∩
        (⋂ i ∈ S.1, ⋂ j ∈ Finset.univ \ S.1, {x : B | φ j x < φ i x}),
        (isOpen_biInter_finset (s := S.1) fun i _ ↦
          isOpen_lt continuous_const (φ i).continuous).inter
          (isOpen_biInter_finset (s := S.1) fun i _ ↦
            isOpen_biInter_finset (s := Finset.univ \ S.1) fun j _ ↦
              isOpen_lt (φ j).continuous (φ i).continuous)⟩
  refine ⟨A, fun x _ ↦ ?_, fun k S x hx ↦ ?_, fun k S S' hne ↦ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hVcov (mem_univ x))
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ φ i x
    have hM_pos : 0 < M := by
      have h1 : φ i₀ x = 1 := hφ1 i₀ (subset_closure hi₀)
      have hle : φ i₀ x ≤ M := Finset.le_sup' (fun i ↦ φ i x) (Finset.mem_univ i₀)
      linarith
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ φ i x = M
    obtain ⟨i_max, -, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ φ i x
    have hSne : S.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ i_max, hi_max.symm⟩⟩
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hSle : S.card ≤ m + 1 := by simpa using Finset.card_le_univ S
    let k : Fin (m + 1) := ⟨S.card - 1, by omega⟩
    have hkS : S.card = k.1 + 1 := by dsimp [k]; omega
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨S, hkS⟩, ⟨mem_iInter₂.mpr fun i hi ↦ ?_,
      mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mpr fun j hj ↦ ?_⟩⟩⟩
    · have hiM : φ i x = M := (Finset.mem_filter.mp hi).2
      change 0 < φ i x
      rw [hiM]
      exact hM_pos
    · have hiM : φ i x = M := (Finset.mem_filter.mp hi).2
      have hj_notS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hj_ne : φ j x ≠ M := fun h ↦ hj_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      have hj_le : φ j x ≤ M := Finset.le_sup' (fun l ↦ φ l x) (Finset.mem_univ j)
      exact lt_of_le_of_ne (hiM ▸ hj_le) (hiM ▸ hj_ne)
  · refine mem_iInter₂.mpr fun i hi ↦ ?_
    by_contra hxU
    have h0 : φ i x = 0 := hφ0 i hxU
    have hpos : 0 < φ i x := mem_iInter₂.mp hx.1 i hi
    linarith
  · refine disjoint_left.mpr fun x hxS hxS' ↦ ?_
    have hset_ne : S.1 ≠ S'.1 := Subtype.coe_ne_coe.mpr hne
    have hcard_eq : S.1.card = S'.1.card := S.2.trans S'.2.symm
    have hnsub₁ : ¬ (S.1 ⊆ S'.1) := fun hsub ↦
      hset_ne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
    have hnsub₂ : ¬ (S'.1 ⊆ S.1) := fun hsub ↦
      hset_ne (Finset.eq_of_subset_of_card_le hsub hcard_eq.le).symm
    obtain ⟨i, hiS, hiS'⟩ := Finset.not_subset.mp hnsub₁
    obtain ⟨j, hjS', hjS⟩ := Finset.not_subset.mp hnsub₂
    have h1 : φ j x < φ i x :=
      mem_iInter₂.mp (mem_iInter₂.mp hxS.2 i hiS) j
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩)
    have h2 : φ i x < φ j x :=
      mem_iInter₂.mp (mem_iInter₂.mp hxS'.2 j hjS') i
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS'⟩)
    linarith

end Ostrand

/-! ### 4. Product Inequalities for Sectional Category, LS Category, and TC -/

section ProductBounds

private def prodOpensHomeomorph {B₁ B₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]
    (U₁ : Opens B₁) (U₂ : Opens B₂) : (prodOpens U₁ U₂ : Opens (B₁ × B₂)) ≃ₜ U₁ × U₂ where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  invFun p := ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma hasHomotopySectionOn_prodMap {E₁ E₂ B₁ B₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace B₁] [TopologicalSpace B₂]
    {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)} {U₁ : Opens B₁} {U₂ : Opens B₂}
    (h₁ : p₁.HasHomotopySectionOn (U₁ : Set B₁))
    (h₂ : p₂.HasHomotopySectionOn (U₂ : Set B₂)) :
    (p₁.prodMap p₂).HasHomotopySectionOn
      ((prodOpens U₁ U₂ : Opens (B₁ × B₂)) : Set (B₁ × B₂)) := by
  obtain ⟨s₁, ⟨H₁⟩⟩ := h₁
  obtain ⟨s₂, ⟨H₂⟩⟩ := h₂
  let e := prodOpensHomeomorph U₁ U₂
  let s : C((prodOpens U₁ U₂ : Opens (B₁ × B₂)), E₁ × E₂) := (s₁.prodMap s₂).comp e
  refine ⟨s, ⟨{
    toFun q := (H₁ (q.1, (e q.2).1), H₂ (q.1, (e q.2).2))
    continuous_toFun := (H₁.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (e.continuous.comp continuous_snd)))).prodMk
      (H₂.continuous.comp (continuous_fst.prodMk
        (continuous_snd.comp (e.continuous.comp continuous_snd))))
    map_zero_left u := by
      ext
      · exact H₁.apply_zero (e u).1
      · exact H₂.apply_zero (e u).2
    map_one_left u := by
      ext
      · exact H₁.apply_one (e u).1
      · exact H₂.apply_one (e u).2 }⟩⟩

/-- **Product inequality for unnormalized sectional category**: for continuous maps `p₁ : C(E₁, B₁)`
and `p₂ : C(E₂, B₂)` over nonempty normal base spaces `B₁, B₂`,
`sectionalCategoryCount (p₁.prodMap p₂) univ + 1 ≤
  sectionalCategoryCount p₁ univ + sectionalCategoryCount p₂ univ`. -/
theorem sectionalCategoryCount_prod_le {E₁ E₂ B₁ B₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace B₁] [TopologicalSpace B₂]
    [NormalSpace B₁] [NormalSpace B₂] [Nonempty B₁] [Nonempty B₂]
    (p₁ : C(E₁, B₁)) (p₂ : C(E₂, B₂)) :
    sectionalCategoryCount (p₁.prodMap p₂) univ + 1 ≤
      sectionalCategoryCount p₁ univ + sectionalCategoryCount p₂ univ := by
  classical
  cases h₁ : sectionalCategoryCount p₁ univ with
  | top => simp
  | coe k₁ =>
    cases h₂ : sectionalCategoryCount p₂ univ with
    | top => simp
    | coe k₂ =>
      have hk₁_pos : 1 ≤ k₁ := by
        have hpos : 1 ≤ sectionalCategoryCount p₁ univ :=
          Order.one_le_iff_pos.mpr (sectionalCategoryCount_pos_iff.mpr univ_nonempty)
        rw [h₁] at hpos
        exact Nat.cast_le.mp hpos
      have hk₂_pos : 1 ≤ k₂ := by
        have hpos : 1 ≤ sectionalCategoryCount p₂ univ :=
          Order.one_le_iff_pos.mpr (sectionalCategoryCount_pos_iff.mpr univ_nonempty)
        rw [h₂] at hpos
        exact Nat.cast_le.mp hpos
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk₁_pos
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk₂_pos
      obtain ⟨c₁⟩ := nonempty_sectionalCover_of_sectionalCategoryCount_eq h₁
      obtain ⟨c₂⟩ := nonempty_sectionalCover_of_sectionalCategoryCount_eq h₂
      obtain ⟨A₁, hA₁cov, hA₁sub, hA₁disj⟩ :=
        exists_levelwiseDisjoint_openCover_of_normalSpace c₁.opens c₁.subset_iUnion
      obtain ⟨A₂, hA₂cov, hA₂sub, hA₂disj⟩ :=
        exists_levelwiseDisjoint_openCover_of_normalSpace c₂.opens c₂.subset_iUnion
      let G : Fin (m + 1) → Opens B₁ := fun k ↦ ⨆ S, A₁ k S
      let H : Fin (n + 1) → Opens B₂ := fun k ↦ ⨆ T, A₂ k T
      have hGcov : (univ : Set B₁) ⊆ ⋃ k, (G k : Set B₁) := by
        intro b₁ hb₁
        obtain ⟨k, S, hb₁A⟩ := mem_iUnion₂.mp (hA₁cov hb₁)
        have hmem : b₁ ∈ (G k : Set B₁) := by
          dsimp only [G]
          rw [Opens.coe_iSup]
          exact mem_iUnion.mpr ⟨S, hb₁A⟩
        exact mem_iUnion.mpr ⟨k, hmem⟩
      have hHcov : (univ : Set B₂) ⊆ ⋃ k, (H k : Set B₂) := by
        intro b₂ hb₂
        obtain ⟨k, T, hb₂A⟩ := mem_iUnion₂.mp (hA₂cov hb₂)
        have hmem : b₂ ∈ (H k : Set B₂) := by
          dsimp only [H]
          rw [Opens.coe_iSup]
          exact mem_iUnion.mpr ⟨T, hb₂A⟩
        exact mem_iUnion.mpr ⟨k, hmem⟩
      have hGsec (k : Fin (m + 1)) : p₁.HasHomotopySectionOn (G k : Set B₁) := by
        have hGk : (G k : Set B₁) = ⋃ S, (A₁ k S : Set B₁) := Opens.coe_iSup _
        rw [hGk]
        refine ContinuousMap.HasHomotopySectionOn.iUnion_of_pairwiseDisjoint
          (fun S S' hne ↦ hA₁disj k S S' hne) fun S ↦ ?_
        have hSne : S.1.Nonempty := (Finset.card_pos (s := S.1)).mp
          (by change 0 < S.1.1.card; rw [S.2]; exact Nat.succ_pos k.1)
        obtain ⟨i₀, hi₀⟩ := hSne
        exact (c₁.hasHomotopySection i₀).mono ((hA₁sub k S).trans (iInter₂_subset i₀ hi₀))
      have hHsec (k : Fin (n + 1)) : p₂.HasHomotopySectionOn (H k : Set B₂) := by
        have hHk : (H k : Set B₂) = ⋃ T, (A₂ k T : Set B₂) := Opens.coe_iSup _
        rw [hHk]
        refine ContinuousMap.HasHomotopySectionOn.iUnion_of_pairwiseDisjoint
          (fun T T' hne ↦ hA₂disj k T T' hne) fun T ↦ ?_
        have hTne : T.1.Nonempty := (Finset.card_pos (s := T.1)).mp
          (by change 0 < T.1.1.card; rw [T.2]; exact Nat.succ_pos k.1)
        obtain ⟨j₀, hj₀⟩ := hTne
        exact (c₂.hasHomotopySection j₀).mono ((hA₂sub k T).trans (iInter₂_subset j₀ hj₀))
      obtain ⟨G', hG'cov, hG'cl⟩ := exists_openCover_closure_subset isClosed_univ G hGcov
      obtain ⟨H', hH'cov, hH'cl⟩ := exists_openCover_closure_subset isClosed_univ H hHcov
      have hex_f (i : Fin (m + 1)) :
          ∃ f : C(B₁, ℝ), EqOn f 0 (G i : Set B₁)ᶜ ∧ EqOn f 1 (closure (G' i : Set B₁)) ∧
            ∀ x, f x ≤ 1 := by
        obtain ⟨f, hf0, hf1, hfb⟩ := exists_continuous_zero_one_of_isClosed
          (G i).isOpen.isClosed_compl isClosed_closure
          (disjoint_compl_left_iff_subset.mpr (hG'cl i))
        exact ⟨f, hf0, hf1, fun x ↦ (hfb x).2⟩
      have hex_g (j : Fin (n + 1)) :
          ∃ g : C(B₂, ℝ), EqOn g 0 (H j : Set B₂)ᶜ ∧ EqOn g 1 (closure (H' j : Set B₂)) ∧
            ∀ y, g y ≤ 1 := by
        obtain ⟨g, hg0, hg1, hgb⟩ := exists_continuous_zero_one_of_isClosed
          (H j).isOpen.isClosed_compl isClosed_closure
          (disjoint_compl_left_iff_subset.mpr (hH'cl j))
        exact ⟨g, hg0, hg1, fun y ↦ (hgb y).2⟩
      choose f hf0 hf1 hfle1 using hex_f
      choose g hg0 hg1 hgle1 using hex_g
      let Layer (r : Fin (m + n + 1)) :=
        {q : Fin (m + 1) × Fin (n + 1) // q.1.1 + q.2.1 = r.1}
      let cellOpen (r : Fin (m + n + 1)) (q : Layer r) : Opens (B₁ × B₂) :=
        ⟨({z : B₁ × B₂ | 0 < f q.1.1 z.1} ∩ {z : B₁ × B₂ | 0 < g q.1.2 z.2}) ∩
          ((⋂ i' ∈ Finset.univ.filter (fun i' : Fin (m + 1) ↦ i' < q.1.1),
            {z : B₁ × B₂ | f i' z.1 < g q.1.2 z.2}) ∩
          (⋂ j' ∈ Finset.univ.filter (fun j' : Fin (n + 1) ↦ j' < q.1.2),
            {z : B₁ × B₂ | g j' z.2 < f q.1.1 z.1})),
          ((isOpen_lt continuous_const ((f q.1.1).continuous.comp continuous_fst)).inter
            (isOpen_lt continuous_const ((g q.1.2).continuous.comp continuous_snd))).inter
            ((isOpen_biInter_finset (s := Finset.univ.filter (fun i' : Fin (m + 1) ↦ i' < q.1.1))
              fun i' _ ↦ isOpen_lt ((f i').continuous.comp continuous_fst)
                ((g q.1.2).continuous.comp continuous_snd)).inter
              (isOpen_biInter_finset (s := Finset.univ.filter (fun j' : Fin (n + 1) ↦ j' < q.1.2))
                fun j' _ ↦ isOpen_lt ((g j').continuous.comp continuous_snd)
                  ((f q.1.1).continuous.comp continuous_fst)))⟩
      let W : Fin (m + n + 1) → Opens (B₁ × B₂) := fun r ↦ ⨆ q : Layer r, cellOpen r q
      have hcov : (univ : Set (B₁ × B₂)) ⊆ ⋃ r, (W r : Set (B₁ × B₂)) := by
        rintro ⟨b₁, b₂⟩ _
        obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hG'cov (mem_univ b₁))
        obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (hH'cov (mem_univ b₂))
        let S₁ : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ f i b₁ = 1
        have hS₁ne : S₁.Nonempty :=
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hf1 i₀ (subset_closure hi₀)⟩⟩
        let S₂ : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ g j b₂ = 1
        have hS₂ne : S₂.Nonempty :=
          ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hg1 j₀ (subset_closure hj₀)⟩⟩
        let k₁ : Fin (m + 1) := S₁.min' hS₁ne
        let k₂ : Fin (n + 1) := S₂.min' hS₂ne
        have hk₁_eq : f k₁ b₁ = 1 := (Finset.mem_filter.mp (Finset.min'_mem S₁ hS₁ne)).2
        have hk₂_eq : g k₂ b₂ = 1 := (Finset.mem_filter.mp (Finset.min'_mem S₂ hS₂ne)).2
        have hr_lt : k₁.1 + k₂.1 < m + n + 1 := by omega
        let r : Fin (m + n + 1) := ⟨k₁.1 + k₂.1, hr_lt⟩
        refine mem_iUnion.mpr ⟨r, ?_⟩
        have hmem : (b₁, b₂) ∈ ⋃ q : Layer r, (cellOpen r q : Set (B₁ × B₂)) := by
          refine mem_iUnion.mpr ⟨⟨(k₁, k₂), rfl⟩,
            ⟨⟨by change 0 < f k₁ b₁; linarith, by change 0 < g k₂ b₂; linarith⟩, ⟨?_, ?_⟩⟩⟩
          · refine mem_iInter₂.mpr fun i' hi' ↦ ?_
            have hlt : i' < k₁ := (Finset.mem_filter.mp hi').2
            have hnotS₁ : i' ∉ S₁ := fun hiS₁ ↦ not_lt_of_ge (Finset.min'_le S₁ i' hiS₁) hlt
            have hne1 : f i' b₁ ≠ 1 :=
              fun h ↦ hnotS₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ i', h⟩)
            have hlt1 : f i' b₁ < 1 := lt_of_le_of_ne (hfle1 i' b₁) hne1
            change f i' b₁ < g k₂ b₂
            linarith
          · refine mem_iInter₂.mpr fun j' hj' ↦ ?_
            have hlt : j' < k₂ := (Finset.mem_filter.mp hj').2
            have hnotS₂ : j' ∉ S₂ := fun hjS₂ ↦ not_lt_of_ge (Finset.min'_le S₂ j' hjS₂) hlt
            have hne1 : g j' b₂ ≠ 1 :=
              fun h ↦ hnotS₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j', h⟩)
            have hlt1 : g j' b₂ < 1 := lt_of_le_of_ne (hgle1 j' b₂) hne1
            change g j' b₂ < f k₁ b₁
            linarith
        simpa [W] using hmem
      have hsec (r : Fin (m + n + 1)) :
          (p₁.prodMap p₂).HasHomotopySectionOn (W r : Set (B₁ × B₂)) := by
        have hW : (W r : Set (B₁ × B₂)) = ⋃ q : Layer r, (cellOpen r q : Set (B₁ × B₂)) := by
          simp [W]
        rw [hW]
        refine ContinuousMap.HasHomotopySectionOn.iUnion_of_pairwiseDisjoint ?_ fun q ↦ ?_
        · intro q q' hne
          refine disjoint_left.mpr fun z hz hz' ↦ ?_
          have hne' : q.1 ≠ q'.1 := Subtype.coe_ne_coe.mpr hne
          have hsum : q.1.1.1 + q.1.2.1 = q'.1.1.1 + q'.1.2.1 := q.2.trans q'.2.symm
          have h1_ne : q.1.1 ≠ q'.1.1 := fun h ↦
            hne' (Prod.ext h (Fin.ext (by have := congrArg Fin.val h; omega)))
          rcases lt_or_gt_of_ne h1_ne with hlt | hgt
          · have hj_gt : q'.1.2 < q.1.2 := Fin.lt_def.mpr (by omega)
            have h1 : f q.1.1 z.1 < g q'.1.2 z.2 :=
              mem_iInter₂.mp hz'.2.1 q.1.1
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            have h2 : g q'.1.2 z.2 < f q.1.1 z.1 :=
              mem_iInter₂.mp hz.2.2 q'.1.2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_gt⟩)
            linarith
          · have hj_lt : q.1.2 < q'.1.2 := Fin.lt_def.mpr (by omega)
            have h1 : f q'.1.1 z.1 < g q.1.2 z.2 :=
              mem_iInter₂.mp hz.2.1 q'.1.1
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
            have h2 : g q.1.2 z.2 < f q'.1.1 z.1 :=
              mem_iInter₂.mp hz'.2.2 q.1.2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩)
            linarith
        · have hsub : (cellOpen r q : Set (B₁ × B₂)) ⊆
              ((prodOpens (G q.1.1) (H q.1.2) : Opens (B₁ × B₂)) : Set (B₁ × B₂)) := by
            intro z hz
            refine ⟨?_, ?_⟩
            · by_contra hzG
              have h0 : f q.1.1 z.1 = 0 := hf0 q.1.1 hzG
              have hpos : 0 < f q.1.1 z.1 := hz.1.1
              linarith
            · by_contra hzH
              have h0 : g q.1.2 z.2 = 0 := hg0 q.1.2 hzH
              have hpos : 0 < g q.1.2 z.2 := hz.1.2
              linarith
          exact (hasHomotopySectionOn_prodMap (hGsec q.1.1) (hHsec q.1.2)).mono hsub
      have hle : sectionalCategoryCount (p₁.prodMap p₂) univ ≤ ((m + n + 1 : ℕ) : ℕ∞) :=
        SectionalCover.sectionalCategoryCount_le ⟨W, hcov, hsec⟩
      calc sectionalCategoryCount (p₁.prodMap p₂) univ + 1
          ≤ ((m + n + 1 : ℕ) : ℕ∞) + 1 := add_le_add_left hle 1
        _ = ((m + 1 : ℕ) : ℕ∞) + ((n + 1 : ℕ) : ℕ∞) := by norm_cast; omega

/-- **Product inequality for normalized sectional category**: for continuous maps `p₁ : C(E₁, B₁)`
and `p₂ : C(E₂, B₂)` over normal base spaces `B₁, B₂`,
`sectionalCategory (p₁.prodMap p₂) ≤ sectionalCategory p₁ + sectionalCategory p₂`. -/
theorem sectionalCategory_prod_le {E₁ E₂ B₁ B₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace B₁] [TopologicalSpace B₂]
    [NormalSpace B₁] [NormalSpace B₂] (p₁ : C(E₁, B₁)) (p₂ : C(E₂, B₂)) :
    sectionalCategory (p₁.prodMap p₂) ≤ sectionalCategory p₁ + sectionalCategory p₂ := by
  rcases isEmpty_or_nonempty B₁ with h1 | h1
  · simp
  rcases isEmpty_or_nonempty B₂ with h2 | h2
  · simp
  rw [sectionalCategory_le_iff]
  calc sectionalCategoryCount (p₁.prodMap p₂) univ
      ≤ sectionalCategoryCount (p₁.prodMap p₂) univ + 1 - 1 := by simp
    _ ≤ sectionalCategoryCount p₁ univ + sectionalCategoryCount p₂ univ - 1 :=
        tsub_le_tsub_right (sectionalCategoryCount_prod_le p₁ p₂) 1
    _ = (sectionalCategory p₁ + 1) + (sectionalCategory p₂ + 1) - 1 := by
        rw [sectionalCategoryCount_univ_eq_sectionalCategory_add_one p₁,
          sectionalCategoryCount_univ_eq_sectionalCategory_add_one p₂]
    _ = sectionalCategory p₁ + sectionalCategory p₂ + 1 := by
        cases sectionalCategory p₁ <;> cases sectionalCategory p₂ <;> try simp
        norm_cast
        omega

/-- **Product inequality for unnormalized Lusternik--Schnirelmann category**: for path-connected
normal spaces `X` and `Y`,
`lsCategoryCount (X × Y) univ + 1 ≤ lsCategoryCount X univ + lsCategoryCount Y univ`. -/
theorem lsCategoryCount_prod_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace X] [NormalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y] :
    lsCategoryCount (X × Y) univ + 1 ≤ lsCategoryCount X univ + lsCategoryCount Y univ := by
  let x₀ : X := Classical.arbitrary X
  let y₀ : Y := Classical.arbitrary Y
  let p₁ : C(Unit, X) := ContinuousMap.const Unit x₀
  let p₂ : C(Unit, Y) := ContinuousMap.const Unit y₀
  have h1 : sectionalCategoryCount p₁ univ = lsCategoryCount X univ :=
    sectionalCategoryCount_eq_lsCategoryCount p₁ univ
  have h2 : sectionalCategoryCount p₂ univ = lsCategoryCount Y univ :=
    sectionalCategoryCount_eq_lsCategoryCount p₂ univ
  have h12 : sectionalCategoryCount (p₁.prodMap p₂) univ = lsCategoryCount (X × Y) univ :=
    sectionalCategoryCount_eq_lsCategoryCount (p₁.prodMap p₂) univ
  rw [← h1, ← h2, ← h12]
  exact sectionalCategoryCount_prod_le p₁ p₂

/-- **Product inequality for normalized Lusternik--Schnirelmann category**: for path-connected
normal spaces `X` and `Y`,
`normalizedLSCategory (X × Y) ≤ normalizedLSCategory X + normalizedLSCategory Y`. -/
theorem normalizedLSCategory_prod_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace X] [NormalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y] :
    normalizedLSCategory (X × Y) ≤ normalizedLSCategory X + normalizedLSCategory Y := by
  rw [normalizedLSCategory_le_iff]
  calc lsCategoryCount (X × Y) univ
      ≤ lsCategoryCount (X × Y) univ + 1 - 1 := by simp
    _ ≤ lsCategoryCount X univ + lsCategoryCount Y univ - 1 :=
        tsub_le_tsub_right lsCategoryCount_prod_le 1
    _ = (normalizedLSCategory X + 1) + (normalizedLSCategory Y + 1) - 1 := by
        rw [lsCategoryCount_univ_eq_normalizedLSCategory_add_one X,
          lsCategoryCount_univ_eq_normalizedLSCategory_add_one Y]
    _ = normalizedLSCategory X + normalizedLSCategory Y + 1 := by
        cases normalizedLSCategory X <;> cases normalizedLSCategory Y <;> try simp
        norm_cast
        omega

private def pathProdHomeomorph (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    C(I, X × Y) ≃ₜ C(I, X) × C(I, Y) where
  toFun γ := (ContinuousMap.fst.comp γ, ContinuousMap.snd.comp γ)
  invFun p := p.1.prodMk p.2
  left_inv γ := by ext t <;> rfl
  right_inv p := by ext t <;> rfl
  continuous_toFun := (continuous_postcomp ContinuousMap.fst).prodMk
    (continuous_postcomp ContinuousMap.snd)
  continuous_invFun := ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- **Product inequality for unnormalized Farber topological complexity**: when `X` and `Y` are
nonempty spaces such that `X × X` and `Y × Y` are normal,
`topologicalComplexityCount (X × Y) + 1 ≤
  topologicalComplexityCount X + topologicalComplexityCount Y`. -/
theorem topologicalComplexityCount_prod_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace (X × X)] [NormalSpace (Y × Y)] [Nonempty X] [Nonempty Y] :
    topologicalComplexityCount (X × Y) + 1 ≤
      topologicalComplexityCount X + topologicalComplexityCount Y := by
  let eE : C(I, X × Y) ≃ₕ C(I, X) × C(I, Y) := (pathProdHomeomorph X Y).toHomotopyEquiv
  let eB : (X × Y) × (X × Y) ≃ₕ (X × X) × (Y × Y) :=
    (Homeomorph.prodProdProdComm X Y X Y).toHomotopyEquiv
  have hsq : eB.toFun.comp (freePathEndpoints (X × Y)) =
      ((freePathEndpoints X).prodMap (freePathEndpoints Y)).comp eE.toFun := by
    ext γ <;> rfl
  have heq : topologicalComplexityCount (X × Y) =
      sectionalCategoryCount ((freePathEndpoints X).prodMap (freePathEndpoints Y)) univ :=
    sectionalCategoryCount_univ_eq_of_homotopyEquiv eE eB (hsq ▸ Homotopic.refl _)
  rw [heq, topologicalComplexityCount_def, topologicalComplexityCount_def]
  exact sectionalCategoryCount_prod_le (freePathEndpoints X) (freePathEndpoints Y)

/-- **Product inequality for normalized Farber topological complexity**: when `X × X` and `Y × Y`
are normal spaces,
`topologicalComplexity (X × Y) ≤ topologicalComplexity X + topologicalComplexity Y`. -/
theorem topologicalComplexity_prod_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace (X × X)] [NormalSpace (Y × Y)] :
    topologicalComplexity (X × Y) ≤ topologicalComplexity X + topologicalComplexity Y := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp
  rw [topologicalComplexity_def, sectionalCategory_le_iff, ← topologicalComplexityCount_def]
  calc topologicalComplexityCount (X × Y)
      ≤ topologicalComplexityCount (X × Y) + 1 - 1 := by simp
    _ ≤ topologicalComplexityCount X + topologicalComplexityCount Y - 1 :=
        tsub_le_tsub_right topologicalComplexityCount_prod_le 1
    _ = (topologicalComplexity X + 1) + (topologicalComplexity Y + 1) - 1 := by
        rw [topologicalComplexityCount_eq_topologicalComplexity_add_one (X := X),
          topologicalComplexityCount_eq_topologicalComplexity_add_one (X := Y)]
    _ = topologicalComplexity X + topologicalComplexity Y + 1 := by
        cases topologicalComplexity X <;> cases topologicalComplexity Y <;> try simp
        norm_cast
        omega

/-- **Product inequality for unnormalized topological complexity of finite CW complexes**: for
nonempty finite CW complexes `C` and `D` in Hausdorff ambient spaces,
`topologicalComplexityCount (C × D) + 1 ≤
  topologicalComplexityCount C + topologicalComplexityCount D`. -/
theorem topologicalComplexityCount_prod_le_of_cwComplex {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    (C : Set X) (D : Set Y) [CWComplex C] [CWComplex D]
    [RelCWComplex.Finite C] [RelCWComplex.Finite D] [Nonempty C] [Nonempty D] :
    topologicalComplexityCount (C × D) + 1 ≤
      topologicalComplexityCount C + topologicalComplexityCount D := by
  have : NormalSpace (C ×ˢ C) := normalSpace_of_cwComplex (C ×ˢ C)
  have : NormalSpace (D ×ˢ D) := normalSpace_of_cwComplex (D ×ˢ D)
  have : NormalSpace (C × C) := (Homeomorph.Set.prod C C).normalSpace
  have : NormalSpace (D × D) := (Homeomorph.Set.prod D D).normalSpace
  exact topologicalComplexityCount_prod_le

/-- **Product inequality for normalized topological complexity of finite CW complexes**: for
finite CW complexes `C` and `D` in Hausdorff ambient spaces,
`topologicalComplexity (C × D) ≤ topologicalComplexity C + topologicalComplexity D`. -/
theorem topologicalComplexity_prod_le_of_cwComplex {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    (C : Set X) (D : Set Y) [CWComplex C] [CWComplex D]
    [RelCWComplex.Finite C] [RelCWComplex.Finite D] :
    topologicalComplexity (C × D) ≤ topologicalComplexity C + topologicalComplexity D := by
  have : NormalSpace (C ×ˢ C) := normalSpace_of_cwComplex (C ×ˢ C)
  have : NormalSpace (D ×ˢ D) := normalSpace_of_cwComplex (D ×ˢ D)
  have : NormalSpace (C × C) := (Homeomorph.Set.prod C C).normalSpace
  have : NormalSpace (D × D) := (Homeomorph.Set.prod D D).normalSpace
  exact topologicalComplexity_prod_le

end ProductBounds
end TopologicalComplexity
