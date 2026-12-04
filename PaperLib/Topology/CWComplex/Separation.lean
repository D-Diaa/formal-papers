module

public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.TietzeExtension
public import TauCeti.Topology.CWComplex.Classical.WedgeCircles

import Mathlib.Topology.Separation.PerfectlyNormal
import TauCeti.Topology.CWComplex.Classical.Skeleton.Induction
import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.TietzeExtension

/-!
# Perfect Normality, Complete Normality, and Cellular Tietze Extension for CW Complexes

This module establishes the separation and continuous extension properties of classical relative
and absolute CW complexes in Hausdorff ambient spaces:

1. **Exact zero-set extension on metric spaces and closed Euclidean balls**: any continuous map
   $g \colon S \to [0, 1]$ on a closed subset $S$ of a pseudometric space $M$ whose zero set on $S$
   equals $S \cap Z$ for a closed subset $Z \subseteq M$ extends to a continuous map
   $G \colon M \to [0, 1]$ with $G^{-1}(\{0\}) = Z$. Specializing to the boundary sphere
   $S^{n-1}$ inside the closed unit ball $\overline{B}^n$ yields the inductive step for Vedenissoff
   zero-set extensions across CW cells.
2. **Unconditional cellular Tietze extension**: for any relative CW complex $(C, D)$ in a Hausdorff
   space $X$ and any `TietzeExtension` target $Y$ (with no normality hypothesis on $D$ or $X$),
   every continuous map $D \to Y$, and more generally every continuous map $E \to Y$ on a
   subcomplex $E$ of $C$, extends continuously to $C$, preserving closed real intervals $[a, b]$.
3. **Relative normality**: if the base $D$ of a Hausdorff relative CW complex $(C, D)$ is normal,
   then $C$ is normal and $T_4$, with Urysohn separating maps extending cell by cell.
4. **Perfect ($T_6$) and complete ($T_5$) normality**: if $D$ is perfectly normal, then $C$ is
   perfectly normal and $T_6$. Consequently, every Hausdorff absolute CW complex $C$ (and every
   Hausdorff space $X$ carrying a CW structure on $\mathrm{univ}$) is unconditionally $T_6$ and
   $T_5$: every closed subset is a zero set and a $G_\delta$ set, every open subset is an
   $F_\sigma$ set, and every arbitrary subspace $S \subseteq C$ is $T_6$, $T_5$, and normal.
5. **Non-vacuity and non-tautology witnesses**: the countably infinite bouquet of circles
   `TauCeti.WedgeSum (fun _ : ℕ ↦ (1 : Circle))` is a nontrivial Hausdorff CW complex that is
   neither compact nor first-countable (hence non-metrizable and non-locally-finite), yet inherits
   $T_6$ and hereditary normality on its non-closed punctured subspace; conversely,
   `CofiniteTopology ℤ` is a nontrivial $T_1$ space that fails to be normal or $T_6$.

## Main declarations

- `Topology.RelCWComplex.exists_zeroSet_extension_of_isClosed`: exact zero-set extension on a
  pseudometric space from a closed subset $S$ with prescribed closed zero set $Z$.
- `Topology.RelCWComplex.exists_closedBall_zeroSet_extension`: exact zero-set extension from
  `sphere (0 : Fin n → ℝ) 1` to `closedBall (0 : Fin n → ℝ) 1`.
- `Topology.RelCWComplex.exists_extension_base`,
  `Topology.RelCWComplex.exists_extension_base_Icc`: unconditional cellular Tietze extension from
  the base $D$ to $C$.
- `Topology.RelCWComplex.Subcomplex.exists_extension`,
  `Topology.CWComplex.Subcomplex.exists_extension`,
  `Topology.RelCWComplex.Subcomplex.exists_extension_Icc`,
  `Topology.CWComplex.Subcomplex.exists_extension_Icc`: unconditional cellular Tietze extension
  from any subcomplex $E$ to $C$.
- `Topology.RelCWComplex.exists_continuous_zero_one_of_isClosed`,
  `Topology.RelCWComplex.normalSpace`,
  `Topology.RelCWComplex.t4Space`: relative Urysohn separation and normality of $(C, D)$ over a
  normal base $D$.
- `Topology.RelCWComplex.exists_continuous_zeroSet_of_isClosed`,
  `Topology.RelCWComplex.perfectlyNormalSpace`,
  `Topology.RelCWComplex.isGδ_of_isClosed`,
  `Topology.RelCWComplex.exists_iUnion_isClosed_of_isOpen`,
  `Topology.RelCWComplex.t6Space_of_perfectlyNormalSpace`,
  `Topology.RelCWComplex.t6Space`: relative perfect normality and $T_6$ structure of $(C, D)$.
- `Topology.CWComplex.instPerfectlyNormalSpace`,
  `Topology.CWComplex.instT6Space`,
  `Topology.CWComplex.instPerfectlyNormalSpaceUniv`,
  `Topology.CWComplex.instT6SpaceUniv`: unconditional `PerfectlyNormalSpace` and `T6Space`
  instances for Hausdorff CW complexes.
- `Topology.CWComplex.exists_continuous_zeroSet_of_isClosed`,
  `Topology.CWComplex.isGδ_of_isClosed`,
  `Topology.CWComplex.exists_iUnion_isClosed_of_isOpen`,
  `Topology.CWComplex.t6Space_subtype`,
  `Topology.CWComplex.t5Space_subtype`,
  `Topology.CWComplex.normalSpace_subtype`: zero-set, $G_\delta$, $F_\sigma$, and hereditary
  subspace separation consequences for Hausdorff CW complexes.
- `Topology.CWComplex.nontrivial_wedgeSum_circle_nat`,
  `Topology.CWComplex.not_compactSpace_wedgeSum_circle_nat`,
  `Topology.CWComplex.not_firstCountableTopology_wedgeSum_circle_nat`,
  `Topology.CWComplex.not_metrizableSpace_wedgeSum_circle_nat`,
  `Topology.CWComplex.t6Space_wedgeSum_circle_nat`,
  `Topology.CWComplex.exists_punctured_nonClosed_t6Space_wedgeSum_circle_nat`,
  `Topology.CWComplex.not_normalSpace_cofiniteTopology_int`,
  `Topology.CWComplex.exists_nontrivial_t1Space_not_normalSpace`: positive and negative
  `[Nontrivial]` witnesses.
-/

public section

noncomputable section

open Filter Metric Set

open scoped Topology

universe u v

namespace Topology

/-! ### Exact Zero-Set Extension on Closed Metric Balls -/

namespace RelCWComplex

/-- The canonical inclusion of the unit sphere `sphere (0 : Fin n → ℝ) 1` into the closed unit ball
`closedBall (0 : Fin n → ℝ) 1`. -/
private def sphereToClosedBall (n : ℕ) :
    sphere (0 : Fin n → ℝ) 1 → closedBall (0 : Fin n → ℝ) 1 :=
  fun y ↦ ⟨y.1, sphere_subset_closedBall y.2⟩

private lemma isClosedEmbedding_sphereToClosedBall (n : ℕ) :
    IsClosedEmbedding (sphereToClosedBall n) :=
  ((isClosed_closedBall (x := (0 : Fin n → ℝ)) (ε := 1)).isClosedEmbedding_subtypeVal.of_comp_iff
    ).mp (isClosed_sphere (x := (0 : Fin n → ℝ)) (ε := 1)).isClosedEmbedding_subtypeVal

/-- In any pseudometric space $M$, if $S, Z \subseteq M$ are closed subsets and
$g \colon S \to [0, 1]$ is a continuous map whose zero set on $S$ equals $S \cap Z$, then $g$
extends to a continuous map $G \colon M \to [0, 1]$ whose zero set on $M$ equals $Z$. -/
theorem exists_zeroSet_extension_of_isClosed {M : Type*} [PseudoMetricSpace M]
    {S Z : Set M} (hS : IsClosed S) (hZ : IsClosed Z) (g : C(S, ℝ))
    (hg : ∀ y, g y ∈ Icc (0 : ℝ) 1) (hg₀ : ∀ y : S, g y = 0 ↔ (y : M) ∈ Z) :
    ∃ G : C(M, ℝ), (∀ x, G x ∈ Icc (0 : ℝ) 1) ∧ (∀ y : S, G y = g y) ∧ Z = G ⁻¹' {0} := by
  classical
  let F : Set M := S ∪ Z
  have hF : IsClosed F := hS.union hZ
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · have hSe : S = ∅ := eq_empty_of_subset subset_union_left hFe
    have hZe : Z = ∅ := eq_empty_of_subset subset_union_right hFe
    refine ⟨ContinuousMap.const M 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      fun y ↦ False.elim (by simpa [hSe] using y.2), ?_⟩
    ext x
    simp [hZe]
  · have hIcc : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    obtain ⟨g₀, hg₀_mem, hg₀_res⟩ := g.exists_restrict_eq_forall_mem_of_closed hg hIcc hS
    let φ : M → ℝ := Z.piecewise (fun _ ↦ 0) g₀
    have hφZ : EqOn φ (fun _ ↦ 0) Z := fun x hx ↦ by simp [φ, hx]
    have hφS : EqOn φ g₀ S := by
      intro x hxS
      have hg₀x : g₀ x = g ⟨x, hxS⟩ := congr($hg₀_res ⟨x, hxS⟩)
      by_cases hxZ : x ∈ Z
      · rw [hφZ hxZ, hg₀x, (hg₀ ⟨x, hxS⟩).mpr hxZ]
      · simp [φ, hxZ]
    have hφ_cont : ContinuousOn φ F :=
      (g₀.continuous.continuousOn.congr hφS).union_of_isClosed
        (continuousOn_const.congr hφZ) hS hZ
    let φF : C(F, ℝ) := ⟨F.domRestrict φ, hφ_cont.domRestrict⟩
    have hφF_mem : ∀ x : F, φF x ∈ Icc (0 : ℝ) 1 := by
      intro x
      change φ x.1 ∈ Icc (0 : ℝ) 1
      by_cases hxZ : x.1 ∈ Z
      · rw [hφZ hxZ]
        exact ⟨le_rfl, zero_le_one⟩
      · simp only [φ, piecewise_eq_of_notMem _ _ _ hxZ]
        exact hg₀_mem x.1
    obtain ⟨h₁, hh₁_mem, hh₁_res⟩ := φF.exists_restrict_eq_forall_mem_of_closed hφF_mem hIcc hF
    have hh₁_eq : ∀ x (hx : x ∈ F), h₁ x = φ x := fun x hx ↦ congr($hh₁_res ⟨x, hx⟩)
    let G : C(M, ℝ) :=
      ⟨fun x ↦ min 1 (h₁ x + infDist x F),
        continuous_const.min (h₁.continuous.add (continuous_infDist_pt F))⟩
    refine ⟨G, fun x ↦ ⟨le_min zero_le_one (add_nonneg (hh₁_mem x).1 infDist_nonneg),
      min_le_left _ _⟩, fun y ↦ ?_, ?_⟩
    · have hyF : (y : M) ∈ F := subset_union_left y.2
      have hh₁y : h₁ y = g y :=
        (hh₁_eq y hyF).trans ((hφS y.2).trans congr($hg₀_res y))
      change min 1 (h₁ y + infDist (y : M) F) = g y
      rw [hh₁y, infDist_zero_of_mem hyF, add_zero, min_eq_right (hg y).2]
    · ext x
      simp only [mem_preimage, mem_singleton_iff]
      refine ⟨fun hxZ ↦ ?_, fun hGx ↦ ?_⟩
      · have hxF : x ∈ F := subset_union_right hxZ
        change min 1 (h₁ x + infDist x F) = 0
        rw [hh₁_eq x hxF, hφZ hxZ, infDist_zero_of_mem hxF, add_zero, min_eq_right zero_le_one]
      · by_contra hxZ
        by_cases hxS : x ∈ S
        · have hxF : x ∈ F := subset_union_left hxS
          have hh₁x : h₁ x = g ⟨x, hxS⟩ :=
            (hh₁_eq x hxF).trans ((hφS hxS).trans congr($hg₀_res ⟨x, hxS⟩))
          have hmin : min 1 (g ⟨x, hxS⟩) = 0 := by
            change min 1 (h₁ x + infDist x F) = 0 at hGx
            rwa [hh₁x, infDist_zero_of_mem hxF, add_zero] at hGx
          rw [min_eq_right (hg ⟨x, hxS⟩).2] at hmin
          exact hxZ ((hg₀ ⟨x, hxS⟩).mp hmin)
        · have hxF : x ∉ F := fun h ↦ h.elim hxS hxZ
          have hd_pos : 0 < infDist x F := (hF.notMem_iff_infDist_pos hFne).mp hxF
          have hG_pos : 0 < G x :=
            lt_min zero_lt_one (add_pos_of_nonneg_of_pos (hh₁_mem x).1 hd_pos)
          exact hG_pos.ne' hGx

/-- **Exact zero-set extension on closed unit balls**: for any $n \ge 0$, any closed subset $Z$ of
the closed unit ball $\overline{B}^n \subseteq \mathbb{R}^n$, and any continuous map
$g \colon S^{n-1} \to [0, 1]$ whose zero set on $S^{n-1}$ equals $S^{n-1} \cap Z$, there exists a
continuous map $G \colon \overline{B}^n \to [0, 1]$ extending $g$ with $Z = G^{-1}(\{0\})$. -/
theorem exists_closedBall_zeroSet_extension {n : ℕ}
    {Z : Set (closedBall (0 : Fin n → ℝ) 1)} (hZ : IsClosed Z)
    (g : C(sphere (0 : Fin n → ℝ) 1, ℝ)) (hg : ∀ y, g y ∈ Icc (0 : ℝ) 1)
    (hg₀ : ∀ y : sphere (0 : Fin n → ℝ) 1,
      g y = 0 ↔ (⟨y.1, sphere_subset_closedBall y.2⟩ : closedBall (0 : Fin n → ℝ) 1) ∈ Z) :
    ∃ G : C(closedBall (0 : Fin n → ℝ) 1, ℝ),
      (∀ x, G x ∈ Icc (0 : ℝ) 1) ∧
      (∀ y : sphere (0 : Fin n → ℝ) 1, G ⟨y.1, sphere_subset_closedBall y.2⟩ = g y) ∧
      Z = G ⁻¹' {0} := by
  let S : Set (closedBall (0 : Fin n → ℝ) 1) := Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1
  have hS : IsClosed S := isClosed_sphere.preimage continuous_subtype_val
  let toSphere : C(S, sphere (0 : Fin n → ℝ) 1) :=
    ⟨fun x ↦ ⟨x.1.1, x.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x ↦ x.2⟩
  obtain ⟨G, hG_mem, hG_S, hG_Z⟩ :=
    exists_zeroSet_extension_of_isClosed hS hZ (g.comp toSphere)
      (fun x ↦ hg (toSphere x)) (fun x ↦ hg₀ (toSphere x))
  exact ⟨G, hG_mem, fun y ↦ hG_S ⟨⟨y.1, sphere_subset_closedBall y.2⟩, y.2⟩, hG_Z⟩

/-! ### Skeletal Induction Engine with Pointwise Invariants -/

section SkeletalEngine

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {Y : Type v} [TopologicalSpace Y]

/-- Single-stage skeletal extension preserving a pointwise relation `P : C → Y → Prop`. -/
private lemma exists_extension_skeletonLT_succ_forall {P : C → Y → Prop} {n : ℕ}
    (hcell : ∀ (j : cell C n) (g : C(sphere (0 : Fin n → ℝ) 1, Y)),
      (∀ y : sphere (0 : Fin n → ℝ) 1,
        P ⟨map n j y, closedCell_subset_complex n j ⟨y, sphere_subset_closedBall y.2, rfl⟩⟩
          (g y)) →
      ∃ K : C(closedBall (0 : Fin n → ℝ) 1, Y),
        (∀ y : sphere (0 : Fin n → ℝ) 1, K ⟨y.1, sphere_subset_closedBall y.2⟩ = g y) ∧
        ∀ y : closedBall (0 : Fin n → ℝ) 1,
          P ⟨map n j y, closedCell_subset_complex n j ⟨y, y.2, rfl⟩⟩ (K y))
    (f : C(Unit × (skeletonLT C (n : ℕ∞) : Set X), Y))
    (hf : ∀ x : (skeletonLT C (n : ℕ∞) : Set X),
      P ⟨x.1, (skeletonLT C (n : ℕ∞)).subset_complex x.2⟩ (f ((), x))) :
    ∃ F : C(Unit × (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X), Y),
      (∀ z (x : X) (hx : x ∈ (skeletonLT C (n : ℕ∞) : Set X)),
        F (z, ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩) = f (z, ⟨x, hx⟩)) ∧
      ∀ x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X),
        P ⟨x.1, (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex x.2⟩ (F ((), x)) := by
  have hext (j : cell C n) :
      ∃ K₀ : C(closedBall (0 : Fin n → ℝ) 1, Y),
        (∀ y : sphere (0 : Fin n → ℝ) 1,
          K₀ ⟨y.1, sphere_subset_closedBall y.2⟩ =
            f ((), ⟨map n j y, cellFrontier_subset_skeletonLT n j ⟨y, y.2, rfl⟩⟩)) ∧
        ∀ y : closedBall (0 : Fin n → ℝ) 1,
          P ⟨map n j y, closedCell_subset_complex n j ⟨y, y.2, rfl⟩⟩ (K₀ y) := by
    let g : C(sphere (0 : Fin n → ℝ) 1, Y) :=
      ⟨fun y ↦ f ((), ⟨map n j y, cellFrontier_subset_skeletonLT n j ⟨y, y.2, rfl⟩⟩),
        f.continuous.comp (continuous_const.prodMk
          (((continuousOn n j).comp_continuous continuous_subtype_val
            fun y ↦ sphere_subset_closedBall y.2).subtype_mk _))⟩
    exact hcell j g fun y ↦ hf ⟨map n j y, cellFrontier_subset_skeletonLT n j ⟨y, y.2, rfl⟩⟩
  choose K₀ hK₀_bdry hK₀_P using hext
  let K : cell C n → C(Unit × closedBall (0 : Fin n → ℝ) 1, Y) :=
    fun j ↦ (K₀ j).comp ⟨Prod.snd, continuous_snd⟩
  have hK : ∀ j z (y : closedBall (0 : Fin n → ℝ) 1) (hy : (y : Fin n → ℝ) ∈ sphere 0 1),
      K j (z, y) = f (z, ⟨map n j y, cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩⟩) :=
    fun j () y hy ↦ hK₀_bdry j ⟨y.1, hy⟩
  obtain ⟨F, hF_restr, hF_map⟩ := TauCeti.exists_continuousMap_prod_skeletonLT_succ f K hK
  refine ⟨F, hF_restr, fun x ↦ ?_⟩
  rcases TauCeti.mem_skeletonLT_or_exists_map x.2 with hx | ⟨j, y, hy, hxy⟩
  · have hFx : F ((), x) = f ((), ⟨x.1, hx⟩) := hF_restr () x.1 hx
    rw [hFx]
    exact hf ⟨x.1, hx⟩
  · let y' : closedBall (0 : Fin n → ℝ) 1 := ⟨y, mem_closedBall_zero_iff.mpr hy.le⟩
    have hx_eq : x = ⟨map n j y', TauCeti.map_mem_skeletonLT_succ j
        (mem_closedBall_zero_iff.mp y'.2)⟩ := Subtype.ext hxy.symm
    have hFx : F ((), x) = K₀ j y' := by
      rw [hx_eq]
      exact hF_map j () y'
    have hC_eq : (⟨x.1, (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex x.2⟩ : C) =
        ⟨map n j y', closedCell_subset_complex n j ⟨y', y'.2, rfl⟩⟩ := Subtype.ext hxy.symm
    rw [hFx, hC_eq]
    exact hK₀_P j y'

/-- Bundled stage `j` of a skeletal extension carrying a pointwise invariant `P`. -/
private def skeletonExtSeq {P : C → Y → Prop}
    (hcell : ∀ (n : ℕ) (j : cell C n) (g : C(sphere (0 : Fin n → ℝ) 1, Y)),
      (∀ y : sphere (0 : Fin n → ℝ) 1,
        P ⟨map n j y, closedCell_subset_complex n j ⟨y, sphere_subset_closedBall y.2, rfl⟩⟩
          (g y)) →
      ∃ K : C(closedBall (0 : Fin n → ℝ) 1, Y),
        (∀ y : sphere (0 : Fin n → ℝ) 1, K ⟨y.1, sphere_subset_closedBall y.2⟩ = g y) ∧
        ∀ y : closedBall (0 : Fin n → ℝ) 1,
          P ⟨map n j y, closedCell_subset_complex n j ⟨y, y.2, rfl⟩⟩ (K y))
    (f₀ : C(D, Y)) (hf₀ : ∀ d : D, P ⟨d.1, base_subset_complex d.2⟩ (f₀ d)) :
    (j : ℕ) → { F : C(Unit × (skeletonLT C ((0 + j : ℕ) : ℕ∞) : Set X), Y) //
      ∀ x : (skeletonLT C ((0 + j : ℕ) : ℕ∞) : Set X),
        P ⟨x.1, (skeletonLT C ((0 + j : ℕ) : ℕ∞)).subset_complex x.2⟩ (F ((), x)) }
  | 0 =>
    have h0 : (skeletonLT C ((0 + 0 : ℕ) : ℕ∞) : Set X) ⊆ D := skeletonLT_zero_eq_base.le
    ⟨f₀.comp ⟨fun p ↦ Set.inclusion h0 p.2, (continuous_inclusion h0).comp continuous_snd⟩,
      fun x ↦ hf₀ (Set.inclusion h0 x)⟩
  | j + 1 =>
    let prev := skeletonExtSeq hcell f₀ hf₀ j
    let step := exists_extension_skeletonLT_succ_forall (hcell (0 + j)) prev.1 prev.2
    ⟨step.choose, step.choose_spec.2⟩

/-- Skeletal induction from the base `D` to the full relative CW complex `C` preserving a
pointwise invariant `P : C → Y → Prop`. -/
private lemma exists_extension_base_forall {P : C → Y → Prop} (f₀ : C(D, Y))
    (hf₀ : ∀ d : D, P ⟨d.1, base_subset_complex d.2⟩ (f₀ d))
    (hcell : ∀ (n : ℕ) (j : cell C n) (g : C(sphere (0 : Fin n → ℝ) 1, Y)),
      (∀ y : sphere (0 : Fin n → ℝ) 1,
        P ⟨map n j y, closedCell_subset_complex n j ⟨y, sphere_subset_closedBall y.2, rfl⟩⟩
          (g y)) →
      ∃ K : C(closedBall (0 : Fin n → ℝ) 1, Y),
        (∀ y : sphere (0 : Fin n → ℝ) 1, K ⟨y.1, sphere_subset_closedBall y.2⟩ = g y) ∧
        ∀ y : closedBall (0 : Fin n → ℝ) 1,
          P ⟨map n j y, closedCell_subset_complex n j ⟨y, y.2, rfl⟩⟩ (K y)) :
    ∃ F : C(C, Y),
      (∀ d : D, F ⟨d.1, base_subset_complex d.2⟩ = f₀ d) ∧
      ∀ x : C, P x (F x) := by
  let seq := skeletonExtSeq hcell f₀ hf₀
  have hcompat : ∀ j z (x : X) (hx : x ∈ (skeletonLT C ((0 + j : ℕ) : ℕ∞) : Set X)),
      (seq (j + 1)).1 (z, ⟨x, skeletonLT_mono (by exact_mod_cast (0 + j).le_succ) hx⟩) =
        (seq j).1 (z, ⟨x, hx⟩) :=
    fun j z x hx ↦
      (exists_extension_skeletonLT_succ_forall (hcell (0 + j)) (seq j).1 (seq j).2).choose_spec.1
        z x hx
  obtain ⟨G, hG⟩ := TauCeti.exists_continuousMap_prod_complex_of_skeletonLT
    (fun j ↦ (seq j).1) hcompat
  refine ⟨G.comp ⟨fun x ↦ ((), x), continuous_const.prodMk continuous_id⟩, fun d ↦ ?_,
    fun x ↦ ?_⟩
  · have hd : d.1 ∈ (skeletonLT C ((0 + 0 : ℕ) : ℕ∞) : Set X) :=
      (skeletonLT C _).base_subset d.2
    exact hG 0 () d.1 hd
  · obtain ⟨j, hj⟩ := TauCeti.exists_mem_skeletonLT_add 0 x.2
    have hGx : G ((), x) = (seq j).1 ((), ⟨x.1, hj⟩) := hG j () x.1 hj
    change P x (G ((), x))
    rw [hGx]
    exact (seq j).2 ⟨x.1, hj⟩

end SkeletalEngine

/-! ### Cellular Tietze Extension Theorem -/

section CellularTietze

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- **Cellular Tietze extension from the base**: without any normality assumption on $D$ or $X$,
every continuous map $f \colon D \to Y$ into a `TietzeExtension` space $Y$ extends to a continuous
map $F \colon C \to Y$ on the relative CW complex $C$. -/
theorem exists_extension_base {Y : Type*} [TopologicalSpace Y] [TietzeExtension.{0} Y]
    (f : C(D, Y)) :
    ∃ F : C(C, Y), ∀ d : D, F ⟨d.1, base_subset_complex d.2⟩ = f d := by
  obtain ⟨F, hF, -⟩ :=
    exists_extension_base_forall (C := C) (P := fun _ _ ↦ True) f (fun _ ↦ trivial)
    fun n _ g _ ↦ by
      obtain ⟨K, hK⟩ := g.exists_extension (isClosedEmbedding_sphereToClosedBall n)
      exact ⟨K, fun y ↦ congr($hK y), fun _ ↦ trivial⟩
  exact ⟨F, hF⟩

/-- **Bounded cellular Tietze extension from the base**: for $a \le b$, every continuous map
$f \colon D \to \mathbb{R}$ taking values in $[a, b]$ extends to a continuous map
$F \colon C \to \mathbb{R}$ taking values in $[a, b]$. -/
theorem exists_extension_base_Icc {a b : ℝ} (hab : a ≤ b) (f : C(D, ℝ))
    (hf : ∀ d, f d ∈ Icc a b) :
    ∃ F : C(C, ℝ), (∀ x, F x ∈ Icc a b) ∧
      ∀ d : D, F ⟨d.1, base_subset_complex d.2⟩ = f d := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  obtain ⟨F, hF_ext, hF_mem⟩ :=
    exists_extension_base_forall (C := C) (P := fun _ y ↦ y ∈ Icc a b) f hf
    fun n _ g hg ↦ by
      obtain ⟨K, hK_mem, hK_eq⟩ := g.exists_extension_forall_mem_of_isClosedEmbedding hg hne
        (isClosedEmbedding_sphereToClosedBall n)
      exact ⟨K, fun y ↦ congrFun hK_eq y, hK_mem⟩
  exact ⟨F, hF_mem, hF_ext⟩

/-- **Cellular Tietze extension from a subcomplex**: without any normality assumption on $D$ or $X$,
every continuous map $f \colon E \to Y$ from a subcomplex $E$ of a relative CW complex $(C, D)$
into a `TietzeExtension` space $Y$ extends to a continuous map $F \colon C \to Y$. -/
theorem Subcomplex.exists_extension (E : Subcomplex C) {Y : Type*} [TopologicalSpace Y]
    [TietzeExtension.{0} Y] (f : C(E, Y)) :
    ∃ F : C(C, Y), ∀ x : E, F ⟨x.1, E.subset_complex x.2⟩ = f x :=
  @RelCWComplex.exists_extension_base X _ _ C E E.relCWComplex Y _ _ f

/-- **Bounded cellular Tietze extension from a subcomplex**: for $a \le b$, every continuous map
$f \colon E \to \mathbb{R}$ on a subcomplex $E$ of $(C, D)$ taking values in $[a, b]$ extends to a
continuous map $F \colon C \to \mathbb{R}$ taking values in $[a, b]$. -/
theorem Subcomplex.exists_extension_Icc {a b : ℝ} (hab : a ≤ b) (E : Subcomplex C)
    (f : C(E, ℝ)) (hf : ∀ x, f x ∈ Icc a b) :
    ∃ F : C(C, ℝ), (∀ x, F x ∈ Icc a b) ∧ ∀ x : E, F ⟨x.1, E.subset_complex x.2⟩ = f x :=
  @RelCWComplex.exists_extension_base_Icc X _ _ C E E.relCWComplex a b hab f hf

end CellularTietze

end RelCWComplex

namespace CWComplex.Subcomplex
export RelCWComplex.Subcomplex (exists_extension exists_extension_Icc)
end CWComplex.Subcomplex

/-! ### Relative Normality of CW Complexes -/

namespace RelCWComplex

section RelativeNormality

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- **Relative cellular Urysohn lemma**: if the base $D$ of a Hausdorff relative CW complex $(C, D)$
is normal, then any two disjoint closed subsets $A, B \subseteq C$ are separated by a continuous
function $F \colon C \to [0, 1]$ equal to $0$ on $A$ and $1$ on $B$. -/
theorem exists_continuous_zero_one_of_isClosed [NormalSpace D] {A B : Set C}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ F : C(C, ℝ), EqOn F 0 A ∧ EqOn F 1 B ∧ ∀ x, F x ∈ Icc (0 : ℝ) 1 := by
  let ιD : C(D, C) := ⟨fun d ↦ ⟨d.1, base_subset_complex d.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨f₀, hf₀A, hf₀B, hf₀_mem⟩ :=
    _root_.exists_continuous_zero_one_of_isClosed (hA.preimage ιD.continuous)
      (hB.preimage ιD.continuous) (hAB.preimage ιD)
  obtain ⟨F, -, hF⟩ := exists_extension_base_forall
    (P := fun x y ↦ y ∈ Icc (0 : ℝ) 1 ∧ (x ∈ A → y = 0) ∧ (x ∈ B → y = 1)) f₀
    (fun d ↦ ⟨hf₀_mem d, fun hdA ↦ hf₀A hdA, fun hdB ↦ hf₀B hdB⟩)
    fun n j g hg ↦ by
      let φ : C(closedBall (0 : Fin n → ℝ) 1, C) :=
        ⟨fun y ↦ ⟨map n j y, closedCell_subset_complex n j ⟨y, y.2, rfl⟩⟩,
          (TauCeti.continuous_map_closedBall j).subtype_mk _⟩
      let ZA : Set (closedBall (0 : Fin n → ℝ) 1) := φ ⁻¹' A
      let ZB : Set (closedBall (0 : Fin n → ℝ) 1) := φ ⁻¹' B
      obtain ⟨K₀, hK₀_ext, hK₀A, hK₀B⟩ :=
        g.exists_extension_eqOn_const (isClosedEmbedding_sphereToClosedBall n)
          (hA.preimage φ.continuous) (hB.preimage φ.continuous) (hAB.preimage φ)
          (fun y hy ↦ (hg y).2.1 hy) (fun y hy ↦ (hg y).2.2 hy)
      let K : C(closedBall (0 : Fin n → ℝ) 1, ℝ) :=
        ⟨fun y ↦ max 0 (min 1 (K₀ y)),
          continuous_const.max (continuous_const.min K₀.continuous)⟩
      refine ⟨K, fun y ↦ ?_, fun y ↦ ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
        fun hyA ↦ ?_, fun hyB ↦ ?_⟩⟩
      · have hK₀y : K₀ (sphereToClosedBall n y) = g y := congrFun hK₀_ext y
        change max 0 (min 1 (K₀ (sphereToClosedBall n y))) = g y
        rw [hK₀y, min_eq_right (hg y).1.2, max_eq_right (hg y).1.1]
      · change max 0 (min 1 (K₀ y)) = 0
        rw [hK₀A hyA, min_eq_right zero_le_one, max_self]
      · change max 0 (min 1 (K₀ y)) = 1
        rw [hK₀B hyB, min_self, max_eq_right zero_le_one]
  exact ⟨F, fun x hx ↦ (hF x).2.1 hx, fun x hx ↦ (hF x).2.2 hx, fun x ↦ (hF x).1⟩

/-- **Relative normality of CW complexes**: if $(C, D)$ is a relative CW complex in a Hausdorff
space $X$ and the base $D$ is normal, then $C$ is a normal space. -/
theorem normalSpace [NormalSpace D] : NormalSpace C where
  normal A B hA hB hAB := by
    obtain ⟨F, hFA, hFB, -⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
    have hsep : SeparatedNhds {(0 : ℝ)} {1} :=
      SeparatedNhds.of_finite (finite_singleton 0) (finite_singleton 1)
        (disjoint_singleton.mpr zero_ne_one)
    exact (hsep.preimage F.continuous).mono (fun x hx ↦ hFA hx) (fun x hx ↦ hFB hx)

/-- **Relative $T_4$ separation of CW complexes**: if $(C, D)$ is a relative CW complex in a
Hausdorff space $X$ and the base $D$ is normal, then $C$ is a $T_4$ space. -/
theorem t4Space [NormalSpace D] : T4Space C :=
  { toT1Space := inferInstance
    toNormalSpace := normalSpace }

end RelativeNormality

/-! ### Perfect and Complete Normality of CW Complexes -/

section PerfectNormality

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- **Relative Vedenissoff zero-set theorem for CW complexes**: if the base $D$ of a Hausdorff
relative CW complex $(C, D)$ is perfectly normal, then every closed subset $s \subseteq C$ is the
exact zero set $f^{-1}(\{0\})$ of a continuous function $f \colon C \to [0, 1]$. -/
theorem exists_continuous_zeroSet_of_isClosed [PerfectlyNormalSpace D] {s : Set C}
    (hs : IsClosed s) :
    ∃ f : C(C, ℝ), s = f ⁻¹' {0} ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  let ιD : C(D, C) := ⟨fun d ↦ ⟨d.1, base_subset_complex d.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨f₀, hf₀_zero, hf₀_mem⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp inferInstance
      (ιD ⁻¹' s) (hs.preimage ιD.continuous)
  have hf₀_iff : ∀ d : D, f₀ d = 0 ↔ ιD d ∈ s := fun d ↦ by
    simpa only [mem_preimage, mem_singleton_iff] using (Set.ext_iff.mp hf₀_zero d).symm
  obtain ⟨F, -, hF⟩ := exists_extension_base_forall
    (P := fun x y ↦ y ∈ Icc (0 : ℝ) 1 ∧ (y = 0 ↔ x ∈ s)) f₀
    (fun d ↦ ⟨hf₀_mem d, hf₀_iff d⟩)
    fun n j g hg ↦ by
      let φ : C(closedBall (0 : Fin n → ℝ) 1, C) :=
        ⟨fun y ↦ ⟨map n j y, closedCell_subset_complex n j ⟨y, y.2, rfl⟩⟩,
          (TauCeti.continuous_map_closedBall j).subtype_mk _⟩
      let Z : Set (closedBall (0 : Fin n → ℝ) 1) := φ ⁻¹' s
      obtain ⟨K, hK_mem, hK_bdry, hK_zero⟩ :=
        exists_closedBall_zeroSet_extension (hs.preimage φ.continuous) g
          (fun y ↦ (hg y).1) (fun y ↦ (hg y).2)
      have hK_iff : ∀ y : closedBall (0 : Fin n → ℝ) 1, K y = 0 ↔ φ y ∈ s := fun y ↦ by
        simpa only [Z, mem_preimage, mem_singleton_iff] using (Set.ext_iff.mp hK_zero y).symm
      exact ⟨K, hK_bdry, fun y ↦ ⟨hK_mem y, hK_iff y⟩⟩
  refine ⟨F, ?_, fun x ↦ (hF x).1⟩
  ext x
  exact ((hF x).2).symm

/-- **Relative perfect normality of CW complexes**: if $(C, D)$ is a relative CW complex in a
Hausdorff space $X$ and the base $D$ is perfectly normal, then $C$ is perfectly normal. -/
theorem perfectlyNormalSpace [PerfectlyNormalSpace D] : PerfectlyNormalSpace C :=
  perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mpr fun _ hs ↦
    exists_continuous_zeroSet_of_isClosed hs

/-- In a Hausdorff relative CW complex $(C, D)$ over a perfectly normal base $D$, every closed
subset of $C$ is a $G_\delta$ set. -/
theorem isGδ_of_isClosed [PerfectlyNormalSpace D] {s : Set C} (hs : IsClosed s) : IsGδ s :=
  @IsClosed.isGδ C _ perfectlyNormalSpace s hs

/-- In a Hausdorff relative CW complex $(C, D)$ over a perfectly normal base $D$, every open subset
of $C$ is an $F_\sigma$ set (a countable union of closed subsets of $C$). -/
theorem exists_iUnion_isClosed_of_isOpen [PerfectlyNormalSpace D] {u : Set C} (hu : IsOpen u) :
    ∃ K : ℕ → Set C, (∀ n, IsClosed (K n)) ∧ u = ⋃ n, K n := by
  obtain ⟨V, hV_open, hV_eq⟩ := isGδ_iff_eq_iInter_nat.mp (isGδ_of_isClosed hu.isClosed_compl)
  refine ⟨fun n ↦ (V n)ᶜ, fun n ↦ (hV_open n).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← hV_eq, compl_compl]

/-- If $(C, D)$ is a relative CW complex in a Hausdorff space $X$ and the base $D$ is perfectly
normal, then $C$ is a $T_6$ space (since $C$ inherits $T_0$ from the Hausdorff ambient space
$X$). -/
theorem t6Space_of_perfectlyNormalSpace [PerfectlyNormalSpace D] : T6Space C :=
  { toT0Space := inferInstance
    toPerfectlyNormalSpace := perfectlyNormalSpace }

/-- **Relative $T_6$ separation of CW complexes**: if $(C, D)$ is a relative CW complex in a
Hausdorff space $X$ and the base $D$ is $T_6$, then $C$ is a $T_6$ space. -/
theorem t6Space [T6Space D] : T6Space C :=
  t6Space_of_perfectlyNormalSpace

end PerfectNormality

end RelCWComplex

namespace CWComplex

section AbsoluteSeparation

private lemma perfectlyNormalSpace_empty {X : Type u} [TopologicalSpace X] :
    PerfectlyNormalSpace (∅ : Set X) :=
  perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mpr fun s _ ↦
    ⟨ContinuousMap.const _ 1, Subsingleton.elim s _, fun x ↦ x.2.elim⟩

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- Every CW complex $C$ in a Hausdorff ambient space $X$ is perfectly normal. -/
instance instPerfectlyNormalSpace {C : Set X} [CWComplex C] : PerfectlyNormalSpace C :=
  have : PerfectlyNormalSpace (∅ : Set X) := perfectlyNormalSpace_empty
  RelCWComplex.perfectlyNormalSpace (C := C) (D := ∅)

/-- Every CW complex $C$ in a Hausdorff ambient space $X$ is a $T_6$ (perfectly normal Hausdorff,
hence $T_5$ and $T_4$) space. -/
instance instT6Space {C : Set X} [CWComplex C] : T6Space C :=
  { toT0Space := inferInstance
    toPerfectlyNormalSpace := inferInstance }

/-- Every Hausdorff space $X$ carrying a CW complex structure on `univ : Set X` is perfectly
normal. -/
instance instPerfectlyNormalSpaceUniv [CWComplex (univ : Set X)] : PerfectlyNormalSpace X :=
  (Homeomorph.Set.univ X).symm.isInducing.perfectlyNormalSpace

/-- Every Hausdorff space $X$ carrying a CW complex structure on `univ : Set X` is a $T_6$ (hence
$T_5$ and $T_4$) space. -/
instance instT6SpaceUniv [CWComplex (univ : Set X)] : T6Space X :=
  (Homeomorph.Set.univ X).symm.isEmbedding.t6Space

variable {C : Set X} [CWComplex C]

/-- Every closed subset of a Hausdorff CW complex $C$ is the exact zero set $f^{-1}(\{0\})$ of a
continuous function $f \colon C \to [0, 1]$. -/
theorem exists_continuous_zeroSet_of_isClosed {s : Set C} (hs : IsClosed s) :
    ∃ f : C(C, ℝ), s = f ⁻¹' {0} ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
  perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp inferInstance s hs

/-- Every closed subset of a Hausdorff CW complex $C$ is a $G_\delta$ set. -/
theorem isGδ_of_isClosed {s : Set C} (hs : IsClosed s) : IsGδ s :=
  hs.isGδ

/-- Every open subset of a Hausdorff CW complex $C$ is an $F_\sigma$ set (a countable union of
closed subsets of $C$). -/
theorem exists_iUnion_isClosed_of_isOpen {u : Set C} (hu : IsOpen u) :
    ∃ K : ℕ → Set C, (∀ n, IsClosed (K n)) ∧ u = ⋃ n, K n := by
  have : PerfectlyNormalSpace (∅ : Set X) := perfectlyNormalSpace_empty
  exact RelCWComplex.exists_iUnion_isClosed_of_isOpen (C := C) (D := ∅) hu

/-- **Hereditary $T_6$ separation**: every arbitrary subspace $S \subseteq C$ of a Hausdorff CW
complex $C$ (whether or not $S$ is closed or a subcomplex) is a $T_6$ space. -/
theorem t6Space_subtype (S : Set C) : T6Space S :=
  inferInstance

/-- **Hereditary $T_5$ separation**: every arbitrary subspace $S \subseteq C$ of a Hausdorff CW
complex $C$ is completely normal and $T_5$. -/
theorem t5Space_subtype (S : Set C) : T5Space S :=
  inferInstance

/-- **Hereditary normality**: every arbitrary subspace $S \subseteq C$ of a Hausdorff CW complex
$C$ (whether or not $S$ is closed or a subcomplex) is a normal space. -/
theorem normalSpace_subtype (S : Set C) : NormalSpace S :=
  inferInstance

end AbsoluteSeparation

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private lemma circle_neg_one_ne_one : (-1 : Circle) ≠ (1 : Circle) := by
  intro h
  have hval : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val h
  norm_num at hval

private lemma circle_exp_pi_div_add_one_ne_one (k : ℕ) :
    Circle.exp (Real.pi * ((1 : ℝ) / ((k : ℝ) + 1))) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_pos : 0 < Real.pi * ((1 : ℝ) / ((k : ℝ) + 1)) := by positivity
  have hθ_le : Real.pi * ((1 : ℝ) / ((k : ℝ) + 1)) ≤ Real.pi :=
    mul_le_of_le_one_right hpi.le (div_le_one_of_le₀ (by linarith) (by positivity))
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    pos_of_mul_pos_left (hm ▸ hθ_pos) Real.two_pi_pos.le
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_pos.mp hm_pos)
  have h2pi_le : 2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) :=
    le_mul_of_one_le_left Real.two_pi_pos.le hm_ge
  linarith

private lemma tendsto_pi_mul_one_div_add_one :
    Tendsto (fun k : ℕ ↦ Real.pi * ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := Real.pi)).mul tendsto_one_div_add_atTop_nhds_zero_nat

/-- The countably infinite bouquet of circles `TauCeti.WedgeSum (fun _ : ℕ ↦ (1 : Circle))` is
nontrivial. -/
theorem nontrivial_wedgeSum_circle_nat :
    Nontrivial (TauCeti.WedgeSum fun _ : ℕ ↦ (1 : Circle)) :=
  ⟨⟨TauCeti.WedgeSum.incl _ 0 (-1 : Circle), TauCeti.WedgeSum.base _, fun h ↦
    circle_neg_one_ne_one (TauCeti.WedgeSum.incl_eq_base_iff.mp h)⟩⟩

/-- The countably infinite bouquet of circles `TauCeti.WedgeSum (fun _ : ℕ ↦ (1 : Circle))` is not
compact, since it admits an unbounded continuous real-valued function taking the value $2 n$ on the
antipodal point of the $n$-th circle. -/
theorem not_compactSpace_wedgeSum_circle_nat :
    ¬ CompactSpace (TauCeti.WedgeSum fun _ : ℕ ↦ (1 : Circle)) := by
  intro hcomp
  let g : ∀ n : ℕ, C(Circle, ℝ) := fun n ↦
    ⟨fun z : Circle ↦ (n : ℝ) * ‖(z : ℂ) - 1‖,
      continuous_const.mul (continuous_subtype_val.sub continuous_const).norm⟩
  let f : C(TauCeti.WedgeSum (fun _ : ℕ ↦ (1 : Circle)), ℝ) :=
    TauCeti.WedgeSum.lift g 0 (fun n ↦ by simp [g])
  obtain ⟨M, hM⟩ := (isCompact_univ.image f.continuous).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hfn : f (TauCeti.WedgeSum.incl _ n (-1 : Circle)) ≤ M :=
    hM ⟨TauCeti.WedgeSum.incl _ n (-1 : Circle), mem_univ _, rfl⟩
  have hval : f (TauCeti.WedgeSum.incl _ n (-1 : Circle)) = (n : ℝ) * 2 := by
    have hlift : f (TauCeti.WedgeSum.incl _ n (-1 : Circle)) = g n (-1 : Circle) :=
      TauCeti.WedgeSum.lift_incl g 0 _ n (-1 : Circle)
    rw [hlift]
    change (n : ℝ) * ‖((-1 : Circle) : ℂ) - 1‖ = (n : ℝ) * 2
    norm_num
  linarith

/-- The countably infinite bouquet of circles `TauCeti.WedgeSum (fun _ : ℕ ↦ (1 : Circle))` fails
to be first-countable at its wedge point (hence is neither locally finite nor metrizable). -/
theorem not_firstCountableTopology_wedgeSum_circle_nat :
    ¬ FirstCountableTopology (TauCeti.WedgeSum fun _ : ℕ ↦ (1 : Circle)) := by
  intro hfc
  let x₀ : ℕ → Circle := fun _ ↦ 1
  rcases (nhds_basis_opens (TauCeti.WedgeSum.base x₀)).exists_antitone_subbasis with
    ⟨U, hU_open, hU⟩
  have hchoose (n : ℕ) :
      ∃ k : ℕ,
        TauCeti.WedgeSum.incl x₀ n (Circle.exp (Real.pi * ((1 : ℝ) / ((k : ℝ) + 1)))) ∈ U n := by
    have hUn : U n ∈ 𝓝 (TauCeti.WedgeSum.incl x₀ n 1) := by
      rw [TauCeti.WedgeSum.incl_apply_self]
      exact (hU_open n).2.mem_nhds (hU_open n).1
    have h0 : Circle.exp ⁻¹' (TauCeti.WedgeSum.incl x₀ n ⁻¹' U n) ∈ 𝓝 (0 : ℝ) := by
      refine Circle.exp.continuous.continuousAt.preimage_mem_nhds ?_
      rw [Circle.exp_zero]
      exact (TauCeti.WedgeSum.incl x₀ n).continuous.continuousAt.preimage_mem_nhds hUn
    obtain ⟨k, hk⟩ := eventually_atTop.mp (tendsto_pi_mul_one_div_add_one h0)
    exact ⟨k, hk k le_rfl⟩
  choose k hk using hchoose
  let z : ℕ → Circle := fun n ↦ Circle.exp (Real.pi * ((1 : ℝ) / ((k n : ℝ) + 1)))
  have hz_ne : ∀ n, z n ≠ 1 := fun n ↦ circle_exp_pi_div_add_one_ne_one (k n)
  let A : Set (TauCeti.WedgeSum x₀) := range fun n : ℕ ↦ TauCeti.WedgeSum.incl x₀ n (z n)
  have hA_closed : IsClosed A := by
    rw [TauCeti.WedgeSum.isClosed_iff]
    intro i
    have hpre : TauCeti.WedgeSum.incl x₀ i ⁻¹' A = {z i} := by
      ext y
      simp only [A, mem_preimage, mem_range, TauCeti.WedgeSum.incl_eq_incl_iff,
        mem_singleton_iff]
      refine ⟨?_, fun hy ↦ ⟨i, Or.inr (hy ▸ rfl)⟩⟩
      rintro ⟨n, ⟨hzn, -⟩ | hsig⟩
      · exact (hz_ne n hzn).elim
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj hsig
        exact (eq_of_heq h).symm
    rw [hpre]
    exact isClosed_singleton
  have hbase_notMem : TauCeti.WedgeSum.base x₀ ∉ A := by
    rintro ⟨n, hn⟩
    exact hz_ne n (TauCeti.WedgeSum.incl_eq_base_iff.mp hn)
  obtain ⟨n, -, hn_sub⟩ := hU.toHasBasis.mem_iff.mp (hA_closed.compl_mem_nhds hbase_notMem)
  exact hn_sub (hk n) ⟨n, rfl⟩

/-- The countably infinite bouquet of circles `TauCeti.WedgeSum (fun _ : ℕ ↦ (1 : Circle))` is not
metrizable. -/
theorem not_metrizableSpace_wedgeSum_circle_nat :
    ¬ TopologicalSpace.MetrizableSpace (TauCeti.WedgeSum fun _ : ℕ ↦ (1 : Circle)) := by
  intro hmet
  exact not_firstCountableTopology_wedgeSum_circle_nat inferInstance

/-- Positive `[Nontrivial]` CW witness: the infinite non-compact, non-metrizable bouquet of circles
`TauCeti.WedgeSum (fun _ : ℕ ↦ (1 : Circle))` is a $T_6$ space via `CWComplex.instT6SpaceUniv`. -/
theorem t6Space_wedgeSum_circle_nat :
    T6Space (TauCeti.WedgeSum fun _ : ℕ ↦ (1 : Circle)) :=
  inferInstance

/-- Positive `[Nontrivial]` hereditary witness: puncturing the infinite bouquet of circles at its
wedge point produces a nontrivial, non-closed (hence non-subcomplex) subspace that is $T_6$ and
normal. -/
theorem exists_punctured_nonClosed_t6Space_wedgeSum_circle_nat :
    ∃ S : Set (TauCeti.WedgeSum fun _ : ℕ ↦ (1 : Circle)),
      Nontrivial S ∧ ¬ IsClosed S ∧ T6Space S ∧ NormalSpace S := by
  let x₀ : ℕ → Circle := fun _ ↦ 1
  let S : Set (TauCeti.WedgeSum x₀) := {TauCeti.WedgeSum.base x₀}ᶜ
  have hp₀ : TauCeti.WedgeSum.incl x₀ 0 (-1 : Circle) ∈ S := fun h ↦
    circle_neg_one_ne_one (TauCeti.WedgeSum.incl_eq_base_iff.mp (mem_singleton_iff.mp h))
  have hp₁ : TauCeti.WedgeSum.incl x₀ 1 (-1 : Circle) ∈ S := fun h ↦
    circle_neg_one_ne_one (TauCeti.WedgeSum.incl_eq_base_iff.mp (mem_singleton_iff.mp h))
  have hnt : Nontrivial S := ⟨⟨⟨_, hp₀⟩, ⟨_, hp₁⟩, fun h ↦ by
    have hval := congrArg Subtype.val h
    rcases TauCeti.WedgeSum.incl_eq_incl_iff.mp hval with ⟨h1, -⟩ | hsig
    · exact circle_neg_one_ne_one h1
    · exact Nat.zero_ne_one (Sigma.mk.inj hsig).1⟩⟩
  have hnot_closed : ¬ IsClosed S := by
    intro hcl
    have hopen_base : IsOpen ({TauCeti.WedgeSum.base x₀} : Set (TauCeti.WedgeSum x₀)) :=
      isClosed_compl_iff.mp hcl
    have hopen_one : IsOpen (TauCeti.WedgeSum.incl x₀ 0 ⁻¹' {TauCeti.WedgeSum.base x₀}) :=
      (TauCeti.WedgeSum.isOpen_iff.mp hopen_base) 0
    have hnhds : Circle.exp ⁻¹' (TauCeti.WedgeSum.incl x₀ 0 ⁻¹' {TauCeti.WedgeSum.base x₀}) ∈
        𝓝 (0 : ℝ) := by
      refine Circle.exp.continuous.continuousAt.preimage_mem_nhds ?_
      rw [Circle.exp_zero]
      exact hopen_one.mem_nhds (TauCeti.WedgeSum.incl_apply_self 0)
    obtain ⟨k, hk⟩ := eventually_atTop.mp (tendsto_pi_mul_one_div_add_one hnhds)
    have hmem :
        TauCeti.WedgeSum.incl x₀ 0 (Circle.exp (Real.pi * ((1 : ℝ) / ((k : ℝ) + 1)))) =
          TauCeti.WedgeSum.base x₀ := hk k le_rfl
    exact circle_exp_pi_div_add_one_ne_one k (TauCeti.WedgeSum.incl_eq_base_iff.mp hmem)
  exact ⟨S, hnt, hnot_closed, inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` separation witness: `CofiniteTopology ℤ` is a $T_1$ space that fails to
be normal (and hence fails to be $T_6$). -/
theorem not_normalSpace_cofiniteTopology_int : ¬ NormalSpace (CofiniteTopology ℤ) := by
  intro hnorm
  have hT4 : T4Space (CofiniteTopology ℤ) :=
    { toT1Space := inferInstance
      toNormalSpace := hnorm }
  have hne : CofiniteTopology.of (0 : ℤ) ≠ CofiniteTopology.of (1 : ℤ) :=
    CofiniteTopology.of.injective.ne zero_ne_one
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  have hUc : Uᶜ.Finite := (CofiniteTopology.isOpen_iff.mp hU) ⟨_, hxU⟩
  have hVc : Vᶜ.Finite := (CofiniteTopology.isOpen_iff.mp hV) ⟨_, hyV⟩
  have huniv_fin : (univ : Set (CofiniteTopology ℤ)).Finite := by
    have huniv_eq : (univ : Set (CofiniteTopology ℤ)) = Uᶜ ∪ Vᶜ := by
      rw [← compl_inter, hUV.inter_eq, compl_empty]
    rw [huniv_eq]
    exact hUc.union hVc
  have hinf : Infinite (CofiniteTopology ℤ) :=
    Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
  exact infinite_univ huniv_fin

/-- Negative `[Nontrivial]` witness confirming that `NormalSpace` and `T6Space` are
non-tautological even among $T_1$ topological spaces. -/
theorem exists_nontrivial_t1Space_not_normalSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @T1Space X t ∧ ¬ @NormalSpace X t ∧ ¬ @T6Space X t :=
  ⟨CofiniteTopology ℤ, inferInstance, CofiniteTopology.of.symm.nontrivial, inferInstance,
    not_normalSpace_cofiniteTopology_int, fun h ↦ not_normalSpace_cofiniteTopology_int
      h.toPerfectlyNormalSpace.toNormalSpace⟩

end Witnesses

end CWComplex

end Topology
