module

public import PaperLib.AlgebraicTopology.SingularHomology.MappingCone
public import PaperLib.Topology.CWComplex.SubcomplexCollapse
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType

import PaperLib.Topology.CWComplex.CancellingCellPair
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
import TauCeti.Topology.CWComplex.Classical.Disk
import TauCeti.Topology.CWComplex.Classical.Pushout
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Finite One-Reduction and Cell-by-Cell Mapping Cone Induction

This module proves Geoghegan's one-dimensional cell trading lemma, the finite one-reduction
theorem for finite simply connected CW complexes (and simply connected spaces of finite CW type),
and the resulting cell-by-cell mapping cone decomposition and induction principle.

## Main declarations

- `Topology.CWComplex.exists_finite_cwComplex_unique_zeroCell_isEmpty_oneCell`: every finite simply
  connected Hausdorff CW complex is homotopy equivalent to a finite Hausdorff CW complex with a
  single `0`-cell and no `1`-cells.
- `TauCeti.FiniteCWType.exists_cwComplex_unique_zeroCell_isEmpty_oneCell`: corresponding reduction
  for any simply connected space of `TauCeti.FiniteCWType`.
- `Topology.CWComplex.cellAttachingMap`, `Topology.CWComplex.mappingConeHomeomorphUnionClosedCell`:
  attaching a single `(m + 1)`-cell to a compact subcomplex is homeomorphic to `TauCeti.MappingCone`
  of the attaching map out of `Metric.sphere (0 : Fin (m + 1) → ℝ) 1`.
- `Topology.CWComplex.induction_of_unique_zeroCell_isEmpty_oneCell`: homotopy-invariant induction
  principle for finite Hausdorff CW complexes with one `0`-cell and no `1`-cells via iterated
  mapping cones of maps out of positive-dimensional spheres.
- `TauCeti.FiniteCWType.induction_of_simplyConnectedSpace`: homotopy-invariant induction principle
  for simply connected spaces of finite CW type.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex
open PaperLib (SubspaceCollapse)
open scoped ContinuousMap

universe u

namespace Topology.CWComplex

/-! ### 1. One-Cell Trading (Geoghegan) and Finite One-Reduction -/

section OneCellTrading

open scoped Topology.Homotopy

/-- **Single one-cell trading step.** Given a finite simply connected Hausdorff CW complex `W`
with a single `0`-cell and a `1`-cell `e₀`, trading `e₀` for a `3`-cell produces a
homotopy-equivalent finite simply connected Hausdorff CW complex `W'` with one `0`-cell and
strictly fewer `1`-cells (`Nat.card (cell W' 1) + 1 = Nat.card (cell W 1)`). -/
private theorem exists_trade_oneCell {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (@univ W)] [RelCWComplex.Finite (@univ W)] [SimplyConnectedSpace W]
    [Unique (cell (@univ W) 0)] (e₀ : cell (@univ W) 1) :
    ∃ (W' : Type u) (_ : TopologicalSpace W') (_ : T2Space W') (_ : CWComplex (univ : Set W'))
      (_ : RelCWComplex.Finite (univ : Set W')),
      SimplyConnectedSpace W' ∧ Nonempty (Unique (cell (univ : Set W') 0)) ∧
      Nat.card (cell (univ : Set W') 1) + 1 = Nat.card (cell (univ : Set W) 1) ∧
      Nonempty (W ≃ₕ W') := by
  let v₀ : cell (univ : Set W) 0 := default
  let w₀ : W := map (C := (univ : Set W)) 0 v₀ ![]
  have hfront : cellFrontier (C := (univ : Set W)) 1 e₀ = {w₀} := by
    obtain ⟨x, y, hxy⟩ := exists_cellFrontier_one_eq (C := (univ : Set W)) e₀
    rw [Subsingleton.elim x v₀, Subsingleton.elim y v₀, union_self, closedCell_zero_eq_singleton]
      at hxy
    exact hxy
  let p : Ω^ (Fin 1) W w₀ :=
    ⟨⟨fun y ↦ map (C := (univ : Set W)) 1 e₀ (TauCeti.cubeHomeomorphClosedBall (Fin 1) y),
      (RelCWComplex.continuousOn 1 e₀).comp_continuous
        (continuous_subtype_val.comp (TauCeti.cubeHomeomorphClosedBall (Fin 1)).continuous)
        fun y ↦ (TauCeti.cubeHomeomorphClosedBall (Fin 1) y).2⟩,
      fun y hy ↦ by
        have hs : (TauCeti.cubeHomeomorphClosedBall (Fin 1) y : Fin 1 → ℝ) ∈
            sphere (0 : Fin 1 → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, TauCeti.norm_cubeHomeomorphClosedBall_eq_one_iff]
          exact hy
        have hmem : map (C := (univ : Set W)) 1 e₀ (TauCeti.cubeHomeomorphClosedBall (Fin 1) y) ∈
            cellFrontier (C := (univ : Set W)) 1 e₀ := ⟨_, hs, rfl⟩
        rwa [hfront, mem_singleton_iff] at hmem⟩
  let γ_hom : TopCat.diskBoundary.{u} 2 ⟶ TopCat.of W := GenLoop.diskBoundaryMap p
  let γ : C(TopCat.diskBoundary.{u} 2, W) := γ_hom.hom
  have hγ_apply (s : TopCat.diskBoundary.{u} 2) : γ s = GenLoop.toSphere p s.down :=
    GenLoop.diskBoundaryMap_apply (X := TopCat.of W) p s
  have hγ_inj : Function.Injective γ := by
    have hto : Function.Injective (GenLoop.toSphere p) := by
      rw [GenLoop.injective_toSphere_iff]
      intro y z hyz
      by_cases hy : y ∈ Cube.boundary (Fin 1)
      · by_cases hz : z ∈ Cube.boundary (Fin 1)
        · exact Or.inr ⟨hy, hz⟩
        · exfalso
          have hzb : (TauCeti.cubeHomeomorphClosedBall (Fin 1) z : Fin 1 → ℝ) ∈
              ball (0 : Fin 1 → ℝ) 1 := by
            rw [mem_ball_zero_iff]
            exact lt_of_le_of_ne (mem_closedBall_zero_iff.1
              (TauCeti.cubeHomeomorphClosedBall (Fin 1) z).2)
              (mt (TauCeti.norm_cubeHomeomorphClosedBall_eq_one_iff z).1 hz)
          have hmem_open : p z ∈ openCell (C := (univ : Set W)) 1 e₀ := ⟨_, hzb, rfl⟩
          have hpy : p y = w₀ := p.2 y hy
          rw [← hyz, hpy] at hmem_open
          exact (disjoint_openCell_of_ne (C := (univ : Set W)) (n := 0) (m := 1) (i := v₀)
            (j := e₀) (by simp)).notMem_of_mem_left (by simp [openCell_zero_eq_singleton, w₀])
            hmem_open
      · have hyb : (TauCeti.cubeHomeomorphClosedBall (Fin 1) y : Fin 1 → ℝ) ∈
            ball (0 : Fin 1 → ℝ) 1 := by
          rw [mem_ball_zero_iff]
          exact lt_of_le_of_ne (mem_closedBall_zero_iff.1
            (TauCeti.cubeHomeomorphClosedBall (Fin 1) y).2)
            (mt (TauCeti.norm_cubeHomeomorphClosedBall_eq_one_iff y).1 hy)
        have hmem_open : p y ∈ openCell (C := (univ : Set W)) 1 e₀ := ⟨_, hyb, rfl⟩
        have hz : z ∉ Cube.boundary (Fin 1) := by
          intro hz
          have hpz : p z = w₀ := p.2 z hz
          rw [hyz, hpz] at hmem_open
          exact (disjoint_openCell_of_ne (C := (univ : Set W)) (n := 0) (m := 1) (i := v₀)
            (j := e₀) (by simp)).notMem_of_mem_left (by simp [openCell_zero_eq_singleton, w₀])
            hmem_open
        have hzb : (TauCeti.cubeHomeomorphClosedBall (Fin 1) z : Fin 1 → ℝ) ∈
            ball (0 : Fin 1 → ℝ) 1 := by
          rw [mem_ball_zero_iff]
          exact lt_of_le_of_ne (mem_closedBall_zero_iff.1
            (TauCeti.cubeHomeomorphClosedBall (Fin 1) z).2)
            (mt (TauCeti.norm_cubeHomeomorphClosedBall_eq_one_iff z).1 hz)
        left
        have hval := (map (C := (univ : Set W)) 1 e₀).injOn (by rwa [source_eq])
          (by rwa [source_eq]) hyz
        exact (TauCeti.cubeHomeomorphClosedBall (Fin 1)).injective (Subtype.ext hval)
    intro s₁ s₂ hs
    rw [hγ_apply, hγ_apply] at hs
    exact ULift.ext (hto hs)
  have hγ_range : range γ = closedCell (C := (univ : Set W)) 1 e₀ := by
    ext w
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨y, hy⟩ := TauCeti.cubeToSphere_surjective 1 s.down
      have hval : γ s = p y := by
        rw [hγ_apply, ← hy, GenLoop.toSphere_cubeToSphere]
      rw [hval]
      exact ⟨_, (TauCeti.cubeHomeomorphClosedBall (Fin 1) y).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      let y := (TauCeti.cubeHomeomorphClosedBall (Fin 1)).symm ⟨x, hx⟩
      let s : TopCat.diskBoundary.{u} 2 := ULift.up (TauCeti.cubeToSphere 1 y)
      refine ⟨s, ?_⟩
      rw [hγ_apply s]
      change GenLoop.toSphere p (TauCeti.cubeToSphere 1 y) = map 1 e₀ x
      rw [GenLoop.toSphere_cubeToSphere]
      change map 1 e₀ (TauCeti.cubeHomeomorphClosedBall (Fin 1) y) = map 1 e₀ x
      simp [y]
  have hγ_skel : ∀ (_ : PUnit.{u + 1}) (s : TopCat.diskBoundary.{u} 2),
      γ s ∈ (skeletonLT (univ : Set W) (2 : ℕ) : Set W) := by
    intro _ s
    have hmem : γ s ∈ closedCell (C := (univ : Set W)) 1 e₀ := hγ_range ▸ mem_range_self s
    exact closedCell_subset_skeletonLT 1 e₀ hmem
  have hγ_null : γ_hom.hom.Nullhomotopic := by
    rw [← HomotopyGroup.mk_eq_one_iff_nullhomotopic_diskBoundaryMap]
    have hsub : Subsingleton (HomotopyGroup (Fin 1) W w₀) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.injective.subsingleton
    exact hsub.elim _ _
  obtain ⟨g_hom, hg_eq⟩ :=
    (TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq γ_hom).1 hγ_null
  have hg : ∀ c, g_hom.hom (TopCat.diskBoundaryInclusion.{u} 2 c) = γ c :=
    fun c ↦ ConcreteCategory.congr_hom hg_eq c
  let := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ 2)
  let W₁ := singleDiskAdj 2 γ
  let : CWComplex (univ : Set W₁) :=
    TauCeti.sigmaDiskAdjunctionCWComplex (fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ) hγ_skel
  have : RelCWComplex.Finite (univ : Set W₁) :=
    TauCeti.finite_sigmaDiskAdjunctionCWComplex (fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ) hγ_skel
  let ψ := cancellingPairMap g_hom.hom hg
  let heq_W_W₂ : W ≃ₕ singleDiskAdj 3 ψ := cancellingPairHomotopyEquiv g_hom.hom hg
  let := TauCeti.sigmaDiskRelCWComplex (n := fun _ : PUnit.{u + 1} ↦ 3)
  obtain ⟨ψ', hψ'_skel, -, ⟨heq_W₂'_W₂⟩⟩ :=
    (ContinuousMap.HomotopyEquiv.refl W₁).exists_homotopyEquiv_sigmaDiskAdjunction
      (n := fun _ : PUnit.{u + 1} ↦ 3) (fun _ ↦ ψ)
  let W₂' := TauCeti.relCWAdjunctionSpace (singleDiskSet.{u} 3)
    (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 3) ψ')
  let : CWComplex (univ : Set W₂') :=
    TauCeti.sigmaDiskAdjunctionCWComplex (fun _ : PUnit.{u + 1} ↦ 3) ψ' hψ'_skel
  have : RelCWComplex.Finite (univ : Set W₂') :=
    TauCeti.finite_sigmaDiskAdjunctionCWComplex (fun _ : PUnit.{u + 1} ↦ 3) ψ' hψ'_skel
  let eW₁ (m : ℕ) := TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv
    (fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ) hγ_skel m
  let eW₂' (m : ℕ) := TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv
    (fun _ : PUnit.{u + 1} ↦ 3) ψ' hψ'_skel m
  let inl₂ := pushout.inl (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 2))
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ)))
  let inr₂ := pushout.inr (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 2))
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 2) (fun _ ↦ γ)))
  let inr₃' := pushout.inr (TauCeti.relCWBaseInclusion (singleDiskSet.{u} 3))
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (n := fun _ : PUnit.{u + 1} ↦ 3) ψ'))
  let v₀' : cell (univ : Set W₂') 0 := (eW₂' 0).symm (.inl ((eW₁ 0).symm (.inl v₀)))
  let e₀' : cell (univ : Set W₂') 1 := (eW₂' 1).symm (.inl ((eW₁ 1).symm (.inl e₀)))
  let d₂' : cell (univ : Set W₂') 2 := (eW₂' 2).symm (.inl ((eW₁ 2).symm (.inr ⟨PUnit.unit, rfl⟩)))
  have hv₀'_map (x : Fin 0 → ℝ) :
      map (C := (univ : Set W₂')) 0 v₀' x = inr₃' (inr₂ (map (C := (univ : Set W)) 0 v₀ x)) := by
    rw [TauCeti.sigmaDiskAdjunctionCWComplex_map_inl, TauCeti.sigmaDiskAdjunctionCWComplex_map_inl]
  have he₀'_map (x : Fin 1 → ℝ) :
      map (C := (univ : Set W₂')) 1 e₀' x = inr₃' (inr₂ (map (C := (univ : Set W)) 1 e₀ x)) := by
    rw [TauCeti.sigmaDiskAdjunctionCWComplex_map_inl, TauCeti.sigmaDiskAdjunctionCWComplex_map_inl]
  have hd₂'_map (x : closedBall (0 : Fin 2 → ℝ) 1) :
      map (C := (univ : Set W₂')) 2 d₂' x =
        inr₃' (inl₂ ⟨⟨PUnit.unit, (TauCeti.diskHomeomorphClosedBall 2).symm x⟩,
          mk_mem_sigma (mem_univ _) (mem_univ _)⟩) := by
    dsimp only [d₂', eW₂', eW₁]
    rw [TauCeti.sigmaDiskAdjunctionCWComplex_map_inl]
    exact congrArg inr₃'
      (TauCeti.sigmaDiskAdjunctionCWComplex_map_inr (fun _ : PUnit.{u + 1} ↦ 2)
        (fun _ ↦ γ) hγ_skel PUnit.unit x)
  let I_K' : (n : ℕ) → Set (cell (univ : Set W₂') n) := fun n ↦
    if h0 : n = 0 then {h0 ▸ v₀'}
    else if h1 : n = 1 then {h1 ▸ e₀'}
    else if h2 : n = 2 then {h2 ▸ d₂'}
    else ∅
  have hIK'0 : I_K' 0 = {v₀'} := by simp [I_K']
  have hIK'1 : I_K' 1 = {e₀'} := by simp [I_K']
  have hIK'2 : I_K' 2 = {d₂'} := by simp [I_K']
  let K' : Subcomplex (univ : Set W₂') := RelCWComplex.Subcomplex.ofIsCellularClosed
    (I := I_K') <| by
    rw [CWComplex.isCellularClosed_iff]
    intro n i hi
    rcases n with _ | _ | _ | n
    · rintro z ⟨w, hw, rfl⟩
      have hw0 : w = 0 := Subsingleton.elim w 0
      rw [hw0, mem_sphere_zero_iff_norm, norm_zero] at hw
      exact absurd hw zero_ne_one
    · rw [hIK'1, mem_singleton_iff] at hi
      subst hi
      rintro _ ⟨x, hx, rfl⟩
      rw [he₀'_map]
      have hmx : map (C := (univ : Set W)) 1 e₀ x ∈ cellFrontier (C := (univ : Set W)) 1 e₀ :=
        ⟨x, hx, rfl⟩
      rw [hfront, mem_singleton_iff] at hmx
      rw [hmx]
      refine mem_iUnion₂.2 ⟨0, zero_lt_one, mem_iUnion₂.2 ⟨v₀', hIK'0.symm ▸ mem_singleton v₀', ?_⟩⟩
      exact ⟨![], by simp [ball], hv₀'_map ![]⟩
    · rw [hIK'2, mem_singleton_iff] at hi
      subst hi
      rintro _ ⟨x, hx, rfl⟩
      have hxb : x ∈ closedBall (0 : Fin 2 → ℝ) 1 := sphere_subset_closedBall hx
      rw [show map (C := (univ : Set W₂')) 2 d₂' x =
          map (C := (univ : Set W₂')) 2 d₂' (⟨x, hxb⟩ : closedBall (0 : Fin 2 → ℝ) 1) from rfl,
        hd₂'_map ⟨x, hxb⟩]
      obtain ⟨c, hc⟩ := (TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff
        ((TauCeti.diskHomeomorphClosedBall 2).symm ⟨x, hxb⟩)).1 (by simpa using hx)
      have hpt : inl₂ ⟨⟨PUnit.unit, (TauCeti.diskHomeomorphClosedBall 2).symm ⟨x, hxb⟩⟩,
          mk_mem_sigma (mem_univ _) (mem_univ _)⟩ = inr₂ (γ c) := by
        rw [← hc]
        exact singleDiskAdj_inl_bdry 2 γ c
      rw [hpt]
      have hmem : γ c ∈ closedCell (C := (univ : Set W)) 1 e₀ := hγ_range ▸ mem_range_self c
      rw [← cellFrontier_union_openCell_eq_closedCell 1 e₀, hfront] at hmem
      rcases hmem with h0 | ⟨t, ht, hteq⟩
      · rw [mem_singleton_iff.1 h0]
        refine mem_iUnion₂.2
          ⟨0, by norm_num, mem_iUnion₂.2 ⟨v₀', hIK'0.symm ▸ mem_singleton v₀', ?_⟩⟩
        exact ⟨![], by simp [ball], hv₀'_map ![]⟩
      · rw [← hteq]
        refine mem_iUnion₂.2
          ⟨1, by norm_num, mem_iUnion₂.2 ⟨e₀', hIK'1.symm ▸ mem_singleton e₀', ?_⟩⟩
        exact ⟨t, ht, he₀'_map t⟩
    · simp [I_K'] at hi
  let diskToK'Fun : TopCat.disk.{u} 2 → W₂' :=
    fun u ↦ inr₃' (inl₂ ⟨⟨PUnit.unit, u⟩, mk_mem_sigma (mem_univ _) (mem_univ _)⟩)
  have hdisk_mem (u : TopCat.disk.{u} 2) : diskToK'Fun u ∈ (K' : Set W₂') := by
    have hEq : diskToK'Fun u = map (C := (univ : Set W₂')) 2 d₂'
        (TauCeti.diskHomeomorphClosedBall 2 u) := by
      rw [hd₂'_map, Homeomorph.symm_apply_apply]
    rw [hEq]
    have hd₂'_mem : d₂' ∈ K'.I 2 := by
      rw [show K'.I 2 = I_K' 2 from rfl, hIK'2]
      exact mem_singleton d₂'
    exact K'.closedCell_subset_of_mem (n := 2) (i := d₂') hd₂'_mem
      ⟨_, (TauCeti.diskHomeomorphClosedBall 2 u).2, rfl⟩
  let diskToK' : TopCat.disk.{u} 2 → (K' : Set W₂') := fun u ↦ ⟨diskToK'Fun u, hdisk_mem u⟩
  have hdisk_cont : Continuous diskToK' :=
    (inr₃'.hom.continuous.comp (inl₂.hom.continuous.comp
      ((continuous_sigmaMk (i := PUnit.unit)).subtype_mk _))).subtype_mk _
  have hinr₂_inj : Function.Injective inr₂ :=
    (TauCeti.isClosedEmbedding_pushout_inr_relCWBaseInclusion
      (C := singleDiskSet.{u} 2) _).injective
  have hinr₃'_inj : Function.Injective inr₃' :=
    (TauCeti.isClosedEmbedding_pushout_inr_relCWBaseInclusion
      (C := singleDiskSet.{u} 3) _).injective
  have hdisk_bdry (c : TopCat.diskBoundary.{u} 2) :
      diskToK'Fun (TopCat.diskBoundaryInclusion.{u} 2 c) = inr₃' (inr₂ (γ c)) :=
    congrArg inr₃' (singleDiskAdj_inl_bdry 2 γ c)
  have hdisk_inj : Function.Injective diskToK' := by
    intro u₁ u₂ hu
    have hval : diskToK'Fun u₁ = diskToK'Fun u₂ := congrArg Subtype.val hu
    have hsplit (u : TopCat.disk.{u} 2) :
        (TauCeti.diskHomeomorphClosedBall 2 u : Fin 2 → ℝ) ∈ ball (0 : Fin 2 → ℝ) 1 ∨
        ∃ c : TopCat.diskBoundary.{u} 2, TopCat.diskBoundaryInclusion.{u} 2 c = u := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 (TauCeti.diskHomeomorphClosedBall 2 u).2)
        with h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · exact Or.inr ((TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff u).1 h)
    have hmem_bdry_not_open (c : TopCat.diskBoundary.{u} 2) :
        diskToK'Fun (TopCat.diskBoundaryInclusion.{u} 2 c) ∉
          openCell (C := (univ : Set W₂')) 2 d₂' := by
      rw [hdisk_bdry c]
      have hmem : γ c ∈ closedCell (C := (univ : Set W)) 1 e₀ := hγ_range ▸ mem_range_self c
      rw [← cellFrontier_union_openCell_eq_closedCell 1 e₀, hfront] at hmem
      rcases hmem with h0 | ⟨t, ht, hteq⟩
      · rw [mem_singleton_iff.1 h0, ← hv₀'_map ![]]
        exact (disjoint_openCell_of_ne (C := (univ : Set W₂')) (n := 0) (m := 2) (i := v₀')
          (j := d₂') (by simp)).notMem_of_mem_left ⟨![], by simp [ball], rfl⟩
      · rw [← hteq, ← he₀'_map t]
        exact (disjoint_openCell_of_ne (C := (univ : Set W₂')) (n := 1) (m := 2) (i := e₀')
          (j := d₂') (by simp)).notMem_of_mem_left ⟨t, ht, rfl⟩
    rcases hsplit u₁ with hu₁ | ⟨c₁, rfl⟩ <;> rcases hsplit u₂ with hu₂ | ⟨c₂, rfl⟩
    · have hmap₁ : diskToK'Fun u₁ =
          map (C := (univ : Set W₂')) 2 d₂' (TauCeti.diskHomeomorphClosedBall 2 u₁) := by
        rw [hd₂'_map, Homeomorph.symm_apply_apply]
      have hmap₂ : diskToK'Fun u₂ =
          map (C := (univ : Set W₂')) 2 d₂' (TauCeti.diskHomeomorphClosedBall 2 u₂) := by
        rw [hd₂'_map, Homeomorph.symm_apply_apply]
      rw [hmap₁, hmap₂] at hval
      exact (TauCeti.diskHomeomorphClosedBall 2).injective (Subtype.ext
        ((map (C := (univ : Set W₂')) 2 d₂').injOn (by rwa [source_eq]) (by rwa [source_eq]) hval))
    · exfalso
      have hmem1 : diskToK'Fun u₁ ∈ openCell (C := (univ : Set W₂')) 2 d₂' := by
        refine ⟨_, hu₁, ?_⟩
        rw [hd₂'_map, Homeomorph.symm_apply_apply]
      exact hmem_bdry_not_open c₂ (hval ▸ hmem1)
    · exfalso
      have hmem2 : diskToK'Fun u₂ ∈ openCell (C := (univ : Set W₂')) 2 d₂' := by
        refine ⟨_, hu₂, ?_⟩
        rw [hd₂'_map, Homeomorph.symm_apply_apply]
      exact hmem_bdry_not_open c₁ (hval.symm ▸ hmem2)
    · rw [hdisk_bdry c₁, hdisk_bdry c₂] at hval
      rw [hγ_inj (hinr₂_inj (hinr₃'_inj hval))]
  have hdisk_surj : Function.Surjective diskToK' := by
    rintro ⟨z, hz⟩
    dsimp only [K'] at hz
    rw [Subcomplex.coe_ofIsCellularClosed] at hz
    obtain ⟨n, ⟨j, hj⟩, hzj⟩ := mem_iUnion₂.1 hz
    rcases n with _ | _ | _ | n
    · rw [hIK'0, mem_singleton_iff] at hj
      subst hj
      obtain ⟨x, -, rfl⟩ := hzj
      have hmem : w₀ ∈ range γ := hγ_range.symm ▸
        cellFrontier_subset_closedCell 1 e₀ (hfront.symm ▸ mem_singleton w₀)
      obtain ⟨c, hc⟩ := hmem
      refine ⟨TopCat.diskBoundaryInclusion.{u} 2 c, Subtype.ext ?_⟩
      change diskToK'Fun (TopCat.diskBoundaryInclusion.{u} 2 c) = map 0 v₀' x
      rw [hdisk_bdry c, hc, hv₀'_map, Subsingleton.elim x ![]]
    · rw [hIK'1, mem_singleton_iff] at hj
      subst hj
      obtain ⟨x, hx, rfl⟩ := hzj
      have hmem : map (C := (univ : Set W)) 1 e₀ x ∈ range γ :=
        hγ_range.symm ▸ openCell_subset_closedCell 1 e₀ ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ := hmem
      refine ⟨TopCat.diskBoundaryInclusion.{u} 2 c, Subtype.ext ?_⟩
      change diskToK'Fun (TopCat.diskBoundaryInclusion.{u} 2 c) = map 1 e₀' x
      rw [hdisk_bdry c, hc, he₀'_map]
    · rw [hIK'2, mem_singleton_iff] at hj
      subst hj
      obtain ⟨x, hx, rfl⟩ := hzj
      let xb : closedBall (0 : Fin 2 → ℝ) 1 := ⟨x, ball_subset_closedBall hx⟩
      refine ⟨(TauCeti.diskHomeomorphClosedBall 2).symm xb, Subtype.ext ?_⟩
      exact (hd₂'_map xb).symm
    · simp [I_K'] at hj
  have : ContractibleSpace (K' : Set W₂') :=
    (hdisk_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective diskToK'
      ⟨hdisk_inj, hdisk_surj⟩)).contractibleSpace_iff.1 inferInstance
  have hK'_ne : (K' : Set W₂').Nonempty := ⟨diskToK'Fun (TauCeti.diskCenter 2), hdisk_mem _⟩
  let W' := SubspaceCollapse (Subtype.val ⁻¹' (K' : Set W₂') : Set (univ : Set W₂'))
  let : T2Space W' := Subcomplex.t2Space_collapse K' hK'_ne
  let : CWComplex (univ : Set W') := Subcomplex.cwComplexCollapse K' hK'_ne
  let : RelCWComplex.Finite (univ : Set W') := Subcomplex.finite_collapse K' hK'_ne
  let heq_W₂'_W' : (univ : Set W₂') ≃ₕ W' := Subcomplex.collapseHomotopyEquiv K'
  let heq_W_W' : W ≃ₕ W' :=
    heq_W_W₂.trans (heq_W₂'_W₂.symm.trans ((Homeomorph.Set.univ W₂').symm.toHomotopyEquiv.trans
      heq_W₂'_W'))
  have hSC' : SimplyConnectedSpace W' := heq_W_W'.symm.simplyConnectedSpace
  have : IsEmpty ↥(K'.I 0)ᶜ := by
    refine ⟨fun ⟨j, hj⟩ ↦ hj ?_⟩
    rw [show K'.I 0 = {v₀'} from hIK'0, mem_singleton_iff]
    have : IsEmpty { x : PUnit.{u + 1} // 3 = 0 } := ⟨fun h ↦ by cases h.2⟩
    have : IsEmpty { x : PUnit.{u + 1} // 2 = 0 } := ⟨fun h ↦ by cases h.2⟩
    have hsub : Subsingleton (cell (univ : Set W₂') 0) := by
      have e_sum : cell (univ : Set W₂') 0 ≃ cell (univ : Set W) 0 :=
        (eW₂' 0).trans ((Equiv.sumEmpty _ _).trans ((eW₁ 0).trans (Equiv.sumEmpty _ _)))
      exact e_sum.injective.subsingleton
    exact Subsingleton.elim j v₀'
  let e0' : cell (univ : Set W') 0 ≃ PUnit.{u + 1} :=
    (Subcomplex.collapseCellZeroEquiv K' hK'_ne).trans (Equiv.sumEmpty PUnit.{u + 1} ↥(K'.I 0)ᶜ)
  have hcard1 : Nat.card (cell (univ : Set W') 1) + 1 = Nat.card (cell (univ : Set W) 1) := by
    classical
    have : IsEmpty { x : PUnit.{u + 1} // 3 = 1 } := ⟨fun h ↦ by cases h.2⟩
    have : IsEmpty { x : PUnit.{u + 1} // 2 = 1 } := ⟨fun h ↦ by cases h.2⟩
    have e1_W₂' : cell (univ : Set W₂') 1 ≃ cell (univ : Set W) 1 :=
      (eW₂' 1).trans ((Equiv.sumEmpty _ _).trans ((eW₁ 1).trans (Equiv.sumEmpty _ _)))
    have : _root_.Finite (cell (univ : Set W₂') 1) := RelCWComplex.FiniteType.finite_cell 1
    have hsum : Nat.card ↥(K'.I 1) + Nat.card ↥(K'.I 1)ᶜ = Nat.card (cell (univ : Set W₂') 1) := by
      rw [← Nat.card_sum, Nat.card_congr (Equiv.Set.sumCompl (K'.I 1))]
    have hsing : Nat.card ↥(K'.I 1) = 1 := by
      rw [show K'.I 1 = {e₀'} from hIK'1, Nat.card_coe_set_eq, Set.ncard_singleton]
    have hcW' : Nat.card (cell (univ : Set W') 1) = Nat.card ↥(K'.I 1)ᶜ :=
      Nat.card_congr (Subcomplex.collapseCellSuccEquiv K' hK'_ne 0)
    have hcW₂' : Nat.card (cell (univ : Set W₂') 1) = Nat.card (cell (univ : Set W) 1) :=
      Nat.card_congr e1_W₂'
    omega
  exact ⟨W', inferInstance, inferInstance, inferInstance, inferInstance, hSC', ⟨e0'.unique⟩,
    hcard1, ⟨heq_W_W'⟩⟩

/-- **Finite one-reduction for CW complexes.** Every finite simply connected Hausdorff CW complex
`C` in an ambient space `X : Type u` is homotopy equivalent to a finite Hausdorff CW complex
`Z : Type u` with a single `0`-cell and no `1`-cells. -/
theorem exists_finite_cwComplex_unique_zeroCell_isEmpty_oneCell {X : Type u} [TopologicalSpace X]
    [T2Space X] {C : Set X} [CWComplex C] [RelCWComplex.Finite C] [SimplyConnectedSpace C] :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CWComplex (univ : Set Z))
      (_ : RelCWComplex.Finite (univ : Set Z)),
      Nonempty (Unique (cell (univ : Set Z) 0)) ∧ IsEmpty (cell (univ : Set Z) 1) ∧
      Nonempty (C ≃ₕ Z) := by
  obtain ⟨W₀, htop₀, ht2₀, hcw₀, hfin₀, ⟨huniq₀⟩, ⟨heq₀⟩⟩ :=
    exists_finite_cwComplex_unique_zeroCell (C := C)
  have hSC₀ : SimplyConnectedSpace W₀ := heq₀.symm.simplyConnectedSpace
  suffices h : ∀ (r : ℕ) (W : Type u) [TopologicalSpace W] [T2Space W]
      [CWComplex (univ : Set W)] [RelCWComplex.Finite (univ : Set W)] [SimplyConnectedSpace W]
      [Unique (cell (univ : Set W) 0)],
      Nat.card (cell (univ : Set W) 1) = r →
      ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CWComplex (univ : Set Z))
        (_ : RelCWComplex.Finite (univ : Set Z)),
        Nonempty (Unique (cell (univ : Set Z) 0)) ∧ IsEmpty (cell (univ : Set Z) 1) ∧
        Nonempty (W ≃ₕ Z) by
    obtain ⟨Z, htop, ht2, hcw, hfin, huniq, hempty, ⟨heqZ⟩⟩ :=
      h (Nat.card (cell (univ : Set W₀) 1)) W₀ rfl
    exact ⟨Z, htop, ht2, hcw, hfin, huniq, hempty, ⟨heq₀.trans heqZ⟩⟩
  intro r
  induction r with
  | zero =>
    intro W _ _ _ _ _ _ hr
    have : _root_.Finite (cell (univ : Set W) 1) := RelCWComplex.FiniteType.finite_cell 1
    have hempty : IsEmpty (cell (univ : Set W) 1) := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      exact Nat.ne_of_gt Nat.card_pos hr
    exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩, hempty,
      ⟨ContinuousMap.HomotopyEquiv.refl W⟩⟩
  | succ r ih =>
    intro W _ _ _ _ _ _ hr
    have : _root_.Finite (cell (univ : Set W) 1) := RelCWComplex.FiniteType.finite_cell 1
    have hne1 : Nonempty (cell (univ : Set W) 1) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact Nat.succ_ne_zero r (hr.symm.trans (Nat.card_eq_zero.2 (Or.inl hempty)))
    obtain ⟨e₀⟩ := hne1
    obtain ⟨W', htop', ht2', hcw', hfin', hSC', ⟨huniq'⟩, hcard', ⟨heq'⟩⟩ :=
      exists_trade_oneCell (W := W) e₀
    obtain ⟨Z, htop, ht2, hcw, hfin, huniq, hempty, ⟨heqZ⟩⟩ :=
      ih W' (by omega)
    exact ⟨Z, htop, ht2, hcw, hfin, huniq, hempty, ⟨heq'.trans heqZ⟩⟩

end OneCellTrading

/-! ### 2. Mapping Cone Decomposition and Cell-by-Cell Induction -/

section MappingConeInduction

variable {X : Type u} [TopologicalSpace X]

/-- The attaching map of an `(m + 1)`-cell `i` whose frontier lies in a subcomplex `E`, viewed as
a continuous map from the unit sphere `Metric.sphere (0 : Fin (m + 1) → ℝ) 1` into `E`. -/
@[expose]
def cellAttachingMap {C : Set X} [CWComplex C] (E : Subcomplex C) {m : ℕ} (i : cell C (m + 1))
    (hfront : cellFrontier (C := C) (m + 1) i ⊆ (E : Set X)) :
    C(sphere (0 : Fin (m + 1) → ℝ) 1, (E : Set X)) :=
  ⟨fun x ↦ ⟨map (C := C) (m + 1) i x, hfront ⟨x, x.2, rfl⟩⟩,
    ((RelCWComplex.continuousOn (m + 1) i).mono sphere_subset_closedBall).domRestrict.subtype_mk _⟩

lemma cellAttachingMap_apply {C : Set X} [CWComplex C] (E : Subcomplex C) {m : ℕ}
    (i : cell C (m + 1)) (hfront : cellFrontier (C := C) (m + 1) i ⊆ (E : Set X))
    (x : sphere (0 : Fin (m + 1) → ℝ) 1) :
    ((cellAttachingMap E i hfront x : (E : Set X)) : X) = map (C := C) (m + 1) i x :=
  rfl

variable [T2Space X]

/-- Any subcomplex `E` of a Hausdorff CW complex `C` is the union of its open cells. -/
private lemma coe_subcomplex_eq_iUnion_openCell {C : Set X} [CWComplex C] (E : Subcomplex C) :
    (E : Set X) = ⋃ n, ⋃ j ∈ E.I n, openCell (C := C) n j := by
  have h := RelCWComplex.Subcomplex.ofIsCellularClosed_subcomplex_I (C := C) E
  conv_lhs => rw [← h, Subcomplex.coe_ofIsCellularClosed]
  simp only [iUnion_coe_set]

/-- **Mapping cone homeomorphism for a single cell attachment.** Attaching an `(m + 1)`-cell `i`
outside a compact subcomplex `E` whose frontier lies in `E` produces a subspace
`E ∪ closedCell (m + 1) i` canonically homeomorphic to `TauCeti.MappingCone` of
`cellAttachingMap E i hfront`. -/
def mappingConeHomeomorphUnionClosedCell {C : Set X} [CWComplex C] (E : Subcomplex C)
    [CompactSpace (E : Set X)] {m : ℕ} (i : cell C (m + 1)) (hi : i ∉ E.I (m + 1))
    (hfront : cellFrontier (C := C) (m + 1) i ⊆ (E : Set X)) :
    TauCeti.MappingCone (cellAttachingMap E i hfront) ≃ₜ
      ((E : Set X) ∪ closedCell (C := C) (m + 1) i : Set X) := by
  let f := cellAttachingMap E i hfront
  let Y := ((E : Set X) ∪ closedCell (C := C) (m + 1) i : Set X)
  have hsmul_mem (p : unitInterval × sphere (0 : Fin (m + 1) → ℝ) 1) :
      (p.1 : ℝ) • (p.2 : Fin (m + 1) → ℝ) ∈ closedBall (0 : Fin (m + 1) → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1,
      mem_sphere_zero_iff_norm.1 p.2.2, mul_one]
    exact p.1.2.2
  let v₀ : Y := ⟨map (C := C) (m + 1) i 0, Or.inr (map_zero_mem_closedCell (m + 1) i)⟩
  let g : C(unitInterval × sphere (0 : Fin (m + 1) → ℝ) 1, Y) :=
    ⟨fun p ↦ ⟨map (C := C) (m + 1) i ((p.1 : ℝ) • (p.2 : Fin (m + 1) → ℝ)),
        Or.inr ⟨_, hsmul_mem p, rfl⟩⟩,
      ((RelCWComplex.continuousOn (m + 1) i).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))
        hsmul_mem).subtype_mk _⟩
  let k : C((E : Set X), Y) :=
    ⟨fun y ↦ ⟨y.1, Or.inl y.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hg₀ : ∀ x, g (0, x) = v₀ := fun x ↦ Subtype.ext (by simp [g, v₀])
  have hg₁ : ∀ x, g (1, x) = k (f x) := fun x ↦ Subtype.ext (by
    change map (C := C) (m + 1) i ((1 : ℝ) • (x : Fin (m + 1) → ℝ)) =
      ((cellAttachingMap E i hfront x : (E : Set X)) : X)
    rw [one_smul, cellAttachingMap_apply])
  let Φ : C(TauCeti.MappingCone f, Y) := TauCeti.MappingCone.lift v₀ g k hg₀ hg₁
  have hΦ_apex : Φ (TauCeti.MappingCone.apex f) = v₀ := TauCeti.MappingCone.lift_apex hg₀ hg₁
  have hΦ_cyl (p : unitInterval × sphere (0 : Fin (m + 1) → ℝ) 1) :
      Φ (TauCeti.MappingCone.mkCyl f p) = g p := TauCeti.MappingCone.lift_mkCyl hg₀ hg₁ p
  have hΦ_base (y : (E : Set X)) : Φ (TauCeti.MappingCone.mkBase f y) = k y :=
    TauCeti.MappingCone.lift_mkBase hg₀ hg₁ y
  have hcomp_sphere : CompactSpace (sphere (0 : Fin (m + 1) → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hcomp_cone : CompactSpace (TauCeti.MappingCone f) := by
    rw [← isCompact_univ_iff, ← TauCeti.MappingCone.isQuotientMap_sumElim.surjective.range_eq]
    exact isCompact_range TauCeti.MappingCone.isQuotientMap_sumElim.continuous
  have hdisj : Disjoint (openCell (C := C) (m + 1) i) (E : Set X) :=
    E.disjoint_openCell_subcomplex_of_notMem hi
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨z, hzE | ⟨y, hy, rfl⟩⟩
    · exact ⟨TauCeti.MappingCone.mkBase f ⟨z, hzE⟩, hΦ_base ⟨z, hzE⟩⟩
    · by_cases hy0 : y = 0
      · subst hy0
        exact ⟨TauCeti.MappingCone.apex f, hΦ_apex⟩
      · have hny_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
        let t : unitInterval := ⟨‖y‖, norm_nonneg y, mem_closedBall_zero_iff.1 hy⟩
        let u : sphere (0 : Fin (m + 1) → ℝ) 1 := ⟨‖y‖⁻¹ • y, by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg y)), inv_mul_cancel₀ hny_pos.ne']⟩
        refine ⟨TauCeti.MappingCone.mkCyl f (t, u), Subtype.ext ?_⟩
        rw [hΦ_cyl]
        change map (C := C) (m + 1) i (‖y‖ • (‖y‖⁻¹ • y)) = map (C := C) (m + 1) i y
        rw [smul_smul, mul_inv_cancel₀ hny_pos.ne', one_smul]
  have hΦ_val_open (p : unitInterval × sphere (0 : Fin (m + 1) → ℝ) 1) (hp1 : (p.1 : ℝ) < 1) :
      (Φ (TauCeti.MappingCone.mkCyl f p) : X) ∈ openCell (C := C) (m + 1) i := by
    rw [hΦ_cyl]
    refine ⟨(p.1 : ℝ) • (p.2 : Fin (m + 1) → ℝ), ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1,
      mem_sphere_zero_iff_norm.1 p.2.2, mul_one]
    exact hp1
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    have hval : (Φ a : X) = (Φ b : X) := congrArg Subtype.val hab
    have hclass (z : TauCeti.MappingCone f) :
        z = TauCeti.MappingCone.apex f ∨
        (∃ (t : unitInterval) (x : sphere (0 : Fin (m + 1) → ℝ) 1),
          0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ z = TauCeti.MappingCone.mkCyl f (t, x)) ∨
        (∃ y : (E : Set X), z = TauCeti.MappingCone.mkBase f y) := by
      induction z using TauCeti.MappingCone.ind with
      | hapex => exact Or.inl rfl
      | hbase y => exact Or.inr (Or.inr ⟨y, rfl⟩)
      | hcyl p =>
        rcases p with ⟨t, x⟩
        by_cases ht0 : t = 0
        · subst ht0
          exact Or.inl (TauCeti.MappingCone.mkCyl_zero x)
        · by_cases ht1 : t = 1
          · subst ht1
            exact Or.inr (Or.inr ⟨f x, TauCeti.MappingCone.mkCyl_one x⟩)
          · have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
            have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h))
            exact Or.inr (Or.inl ⟨t, x, h0, h1, rfl⟩)
    rcases hclass a with rfl | ⟨ta, xa, hta0, hta1, rfl⟩ | ⟨ya, rfl⟩ <;>
      rcases hclass b with rfl | ⟨tb, xb, htb0, htb1, rfl⟩ | ⟨yb, rfl⟩
    · rfl
    · exfalso
      rw [hΦ_apex, hΦ_cyl] at hval
      have h0b : (0 : Fin (m + 1) → ℝ) ∈ (map (C := C) (m + 1) i).source := by
        rw [source_eq]; exact mem_ball_self zero_lt_one
      have hbb : (tb : ℝ) • (xb : Fin (m + 1) → ℝ) ∈ (map (C := C) (m + 1) i).source := by
        rw [source_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg tb.2.1,
          mem_sphere_zero_iff_norm.1 xb.2, mul_one]
        exact htb1
      have heq := (map (C := C) (m + 1) i).injOn h0b hbb hval
      have hnorm : ‖(tb : ℝ) • (xb : Fin (m + 1) → ℝ)‖ = 0 := by rw [← heq, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg tb.2.1, mem_sphere_zero_iff_norm.1 xb.2, mul_one] at hnorm
      linarith
    · exfalso
      rw [hΦ_apex, hΦ_base] at hval
      have hval' : map (C := C) (m + 1) i 0 = yb.1 := hval
      exact hdisj.notMem_of_mem_left ⟨0, mem_ball_self zero_lt_one, rfl⟩ (hval' ▸ yb.2)
    · exfalso
      rw [hΦ_cyl, hΦ_apex] at hval
      have h0b : (0 : Fin (m + 1) → ℝ) ∈ (map (C := C) (m + 1) i).source := by
        rw [source_eq]; exact mem_ball_self zero_lt_one
      have hab' : (ta : ℝ) • (xa : Fin (m + 1) → ℝ) ∈ (map (C := C) (m + 1) i).source := by
        rw [source_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ta.2.1,
          mem_sphere_zero_iff_norm.1 xa.2, mul_one]
        exact hta1
      have heq := (map (C := C) (m + 1) i).injOn hab' h0b hval
      have hnorm : ‖(ta : ℝ) • (xa : Fin (m + 1) → ℝ)‖ = 0 := by rw [heq, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg ta.2.1, mem_sphere_zero_iff_norm.1 xa.2, mul_one] at hnorm
      linarith
    · rw [hΦ_cyl, hΦ_cyl] at hval
      have hab' : (ta : ℝ) • (xa : Fin (m + 1) → ℝ) ∈ (map (C := C) (m + 1) i).source := by
        rw [source_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ta.2.1,
          mem_sphere_zero_iff_norm.1 xa.2, mul_one]
        exact hta1
      have hbb : (tb : ℝ) • (xb : Fin (m + 1) → ℝ) ∈ (map (C := C) (m + 1) i).source := by
        rw [source_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg tb.2.1,
          mem_sphere_zero_iff_norm.1 xb.2, mul_one]
        exact htb1
      have heq := (map (C := C) (m + 1) i).injOn hab' hbb hval
      have hnorm : (ta : ℝ) = (tb : ℝ) := by
        have h := congrArg norm heq
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ta.2.1, Real.norm_of_nonneg tb.2.1,
          mem_sphere_zero_iff_norm.1 xa.2, mem_sphere_zero_iff_norm.1 xb.2, mul_one, mul_one] at h
        exact h
      have ht : ta = tb := Subtype.ext hnorm
      subst ht
      have hx : xa = xb := Subtype.ext (smul_right_injective _ hta0.ne' heq)
      subst hx
      rfl
    · exfalso
      have hmem : (Φ (TauCeti.MappingCone.mkCyl f (ta, xa)) : X) ∈ (E : Set X) := by
        rw [hval, hΦ_base]
        exact yb.2
      exact hdisj.notMem_of_mem_left (hΦ_val_open (ta, xa) hta1) hmem
    · exfalso
      rw [hΦ_base, hΦ_apex] at hval
      have hval' : map (C := C) (m + 1) i 0 = ya.1 := hval.symm
      exact hdisj.notMem_of_mem_left ⟨0, mem_ball_self zero_lt_one, rfl⟩ (hval' ▸ ya.2)
    · exfalso
      have hmem : (Φ (TauCeti.MappingCone.mkCyl f (tb, xb)) : X) ∈ (E : Set X) := by
        rw [← hval, hΦ_base]
        exact ya.2
      exact hdisj.notMem_of_mem_left (hΦ_val_open (tb, xb) htb1) hmem
    · rw [hΦ_base, hΦ_base] at hval
      exact congrArg (TauCeti.MappingCone.mkBase f) (Subtype.ext hval)
  exact Φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)

/-- **Cell-by-cell mapping cone induction for `1`-reduced finite CW complexes.** Any
homotopy-invariant property `P` that holds for `PUnit` and is preserved under taking the mapping
cone `TauCeti.MappingCone f` of every continuous map `f : S^{m + 1} → Y` (`m : ℕ`) into a
Hausdorff space `Y` of finite CW type holds for every finite Hausdorff CW complex `C` with a
single `0`-cell and no `1`-cells. -/
theorem induction_of_unique_zeroCell_isEmpty_oneCell
    (P : TopCat.{u} → Prop)
    (h_point : P (TopCat.of PUnit.{u + 1}))
    (h_equiv : ∀ {Y Z : TopCat.{u}}, Y ≃ₕ Z → P Y → P Z)
    (h_cone : ∀ {m : ℕ} {Y : TopCat.{u}} [T2Space Y] [TauCeti.FiniteCWType Y]
      (f : C(sphere (0 : Fin (m + 2) → ℝ) 1, Y)), P Y → P (TopCat.of (TauCeti.MappingCone f)))
    {C : Set X} [CWComplex C] [RelCWComplex.Finite C] [Unique (cell C 0)] [IsEmpty (cell C 1)] :
    P (TopCat.of C) := by
  let v₀ : cell C 0 := default
  have hfin_all : _root_.Finite (Σ n, cell C n) := RelCWComplex.finite_cells_of_finite
  have hfin_hi (F : Subcomplex C) : _root_.Finite (Σ n, ↥(F.I (n + 2))) :=
    Finite.of_injective (fun p : Σ n, ↥(F.I (n + 2)) ↦ (⟨p.1 + 2, p.2.1⟩ : Σ n, cell C n))
      fun ⟨n₁, ⟨i₁, _⟩⟩ ⟨n₂, ⟨i₂, _⟩⟩ h ↦ by
        cases h
        rfl
  suffices hsub : ∀ (k : ℕ) (F : Subcomplex C), v₀ ∈ F.I 0 →
      Nat.card (Σ n, ↥(F.I (n + 2))) = k → P (TopCat.of (F : Set X)) by
    have htop_coe : ((⊤ : Subcomplex C) : Set X) = C := rfl
    have hPtop : P (TopCat.of ((⊤ : Subcomplex C) : Set X)) :=
      hsub (Nat.card (Σ n, ↥((⊤ : Subcomplex C).I (n + 2)))) ⊤ trivial rfl
    exact h_equiv (Y := TopCat.of ((⊤ : Subcomplex C) : Set X)) (Z := TopCat.of C)
      (Homeomorph.setCongr htop_coe).toHomotopyEquiv hPtop
  intro k
  induction k with
  | zero =>
    intro F hv₀ hk0
    have := hfin_hi F
    have hEmptyHi : IsEmpty (Σ n, ↥(F.I (n + 2))) := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      exact Nat.ne_of_gt Nat.card_pos hk0
    have hF_eq : (F : Set X) = {map (C := C) 0 v₀ ![]} := by
      ext x
      constructor
      · intro hx
        rw [coe_subcomplex_eq_iUnion_openCell] at hx
        simp only [mem_iUnion, exists_prop] at hx
        obtain ⟨n, j, hj, hxj⟩ := hx
        match n with
        | 0 =>
          rw [Subsingleton.elim j v₀, openCell_zero_eq_singleton] at hxj
          exact hxj
        | 1 => exact isEmptyElim j
        | m + 2 => exact (hEmptyHi.false ⟨m, ⟨j, hj⟩⟩).elim
      · rintro rfl
        exact F.closedCell_subset_of_mem hv₀ (by simp [closedCell_zero_eq_singleton])
    let ePt : PUnit.{u + 1} ≃ₜ (F : Set X) :=
      { toFun := fun _ ↦ ⟨map (C := C) 0 v₀ ![], hF_eq ▸ mem_singleton _⟩
        invFun := fun _ ↦ PUnit.unit
        left_inv := fun ⟨⟩ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext ((mem_singleton_iff.1 (hF_eq ▸ hx)).symm)
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    exact h_equiv (Y := TopCat.of PUnit.{u + 1}) (Z := TopCat.of (F : Set X))
      ePt.toHomotopyEquiv h_point
  | succ r ih =>
    intro F hv₀ hkr
    classical
    have := hfin_hi F
    have hne : Nonempty (Σ n, ↥(F.I (n + 2))) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact Nat.succ_ne_zero r (hkr.symm.trans (Nat.card_eq_zero.2 (Or.inl hempty)))
    have _ := Fintype.ofFinite (Σ n, ↥(F.I (n + 2)))
    let S : Finset (Σ n, ↥(F.I (n + 2))) := Finset.univ
    obtain ⟨⟨m, ⟨i, hiF⟩⟩, -, hmax⟩ := S.exists_max_image Sigma.fst Finset.univ_nonempty
    let I_E : (n : ℕ) → Set (cell C n) := fun n ↦
      if h : n = m + 2 then F.I n \ {h ▸ i} else F.I n
    have hE_closed : RelCWComplex.IsCellularClosed (C := C) I_E := by
      rw [CWComplex.isCellularClosed_iff]
      intro n j hj
      have hjF : j ∈ F.I n := by
        dsimp only [I_E] at hj
        split_ifs at hj with h
        · exact hj.1
        · exact hj
      have hFclosed := (CWComplex.isCellularClosed_iff (C := C) (I := F.I)).1
        F.isCellularClosed_I n j hjF
      refine hFclosed.trans (iUnion₂_mono fun d hd ↦ iUnion₂_mono' fun l hl ↦ ⟨l, ?_, subset_rfl⟩)
      have hd_ne : d ≠ m + 2 := by
        intro hdm
        subst hdm
        have hn2 : 2 ≤ n := by omega
        obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn2
        have hle := hmax ⟨n', ⟨j, hjF⟩⟩ (Finset.mem_univ _)
        dsimp only at hle
        omega
      dsimp only [I_E]
      rw [dite_eq_right hd_ne]
      exact hl
    let E : Subcomplex C := RelCWComplex.Subcomplex.ofIsCellularClosed (I := I_E) hE_closed
    have hE_I (n : ℕ) : E.I n = I_E n := rfl
    have hv₀E : v₀ ∈ E.I 0 := by
      rw [hE_I]; dsimp only [I_E]; rw [dite_eq_right (by omega)]; exact hv₀
    have hi_not_E : i ∉ E.I (m + 2) := by
      rw [hE_I]; dsimp only [I_E]; rw [dite_eq_left rfl]; simp
    have hfront : cellFrontier (C := C) (m + 2) i ⊆ (E : Set X) := by
      have hFcl := (CWComplex.isCellularClosed_iff (C := C) (I := F.I)).1
        F.isCellularClosed_I (m + 2) i hiF
      refine hFcl.trans ?_
      rw [coe_subcomplex_eq_iUnion_openCell]
      refine iUnion₂_subset fun d hd ↦ iUnion₂_subset fun l hl ↦ ?_
      have hd_ne : d ≠ m + 2 := ne_of_lt hd
      have hlE : l ∈ E.I d := by
        rw [hE_I]; dsimp only [I_E]; rw [dite_eq_right hd_ne]; exact hl
      exact subset_iUnion_of_subset d (subset_iUnion₂_of_subset l hlE subset_rfl)
    have hFE_eq : ((E : Set X) ∪ closedCell (C := C) (m + 2) i : Set X) = (F : Set X) := by
      refine subset_antisymm (union_subset ?_ (F.closedCell_subset_of_mem hiF)) ?_
      · rw [coe_subcomplex_eq_iUnion_openCell, coe_subcomplex_eq_iUnion_openCell]
        refine iUnion_mono fun d ↦ iUnion₂_mono' fun l hl ↦ ⟨l, ?_, subset_rfl⟩
        rw [hE_I] at hl; dsimp only [I_E] at hl
        split_ifs at hl with hd
        · exact hl.1
        · exact hl
      · rw [coe_subcomplex_eq_iUnion_openCell]
        refine iUnion_subset fun d ↦ iUnion₂_subset fun l hl ↦ ?_
        by_cases hdm : d = m + 2
        · subst hdm
          by_cases hli : l = i
          · subst hli
            exact subset_union_of_subset_right (openCell_subset_closedCell (m + 2) l) _
          · have hlE : l ∈ E.I (m + 2) := by
              rw [hE_I]; dsimp only [I_E]; rw [dite_eq_left rfl]; exact ⟨hl, hli⟩
            exact subset_union_of_subset_left (E.openCell_subset_of_mem hlE) _
        · have hlE : l ∈ E.I d := by
            rw [hE_I]; dsimp only [I_E]; rw [dite_eq_right hdm]; exact hl
          exact subset_union_of_subset_left (E.openCell_subset_of_mem hlE) _
    have hcardE : Nat.card (Σ n, ↥(E.I (n + 2))) = r := by
      let p₀ : Σ n, ↥(F.I (n + 2)) := ⟨m, ⟨i, hiF⟩⟩
      have hE_sub_F {n : ℕ} {j : cell C (n + 2)} (hj : j ∈ E.I (n + 2)) : j ∈ F.I (n + 2) := by
        rw [hE_I] at hj; dsimp only [I_E] at hj
        split_ifs at hj with hnm
        · exact hj.1
        · exact hj
      let eSplit : (Σ n, ↥(F.I (n + 2))) ≃ PUnit.{u + 1} ⊕ (Σ n, ↥(E.I (n + 2))) :=
        { toFun := fun ⟨n, ⟨j, hj⟩⟩ ↦
            if h : (⟨n, ⟨j, hj⟩⟩ : Σ n, ↥(F.I (n + 2))) = p₀ then .inl PUnit.unit
            else .inr ⟨n, ⟨j, by
              rw [hE_I]; dsimp only [I_E]
              split_ifs with hnm
              · refine ⟨hj, fun hji ↦ h ?_⟩
                have hn : n = m := by omega
                subst hn
                have hj' : j = i := hji
                subst hj'
                rfl
              · exact hj⟩⟩
          invFun := Sum.elim (fun _ ↦ p₀) fun ⟨n, ⟨j, hj⟩⟩ ↦ ⟨n, ⟨j, hE_sub_F hj⟩⟩
          left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
            by_cases h : (⟨n, ⟨j, hj⟩⟩ : Σ n, ↥(F.I (n + 2))) = p₀
            · simp [h]
            · simp [h]
          right_inv := fun x ↦ by
            rcases x with ⟨⟩ | ⟨n, ⟨j, hj⟩⟩
            · simp
            · have hne' : (⟨n, ⟨j, hE_sub_F hj⟩⟩ : Σ n, ↥(F.I (n + 2))) ≠ p₀ := by
                intro heq
                have hn : n = m := congrArg Sigma.fst heq
                subst hn
                have hji : j = i := by
                  have h2 := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
                  exact congrArg Subtype.val h2
                subst hji
                exact hi_not_E hj
              simp [hne'] }
      have := hfin_hi E
      have hcard_sum : Nat.card (Σ n, ↥(F.I (n + 2))) = 1 + Nat.card (Σ n, ↥(E.I (n + 2))) := by
        rw [Nat.card_congr eSplit, Nat.card_sum, Nat.card_unique]
      omega
    have hPE : P (TopCat.of (E : Set X)) := ih E hv₀E hcardE
    have : CompactSpace (E : Set X) :=
      isCompact_iff_compactSpace.1 (Topology.CWComplex.isCompact_of_finite (C := (E : Set X)))
    have hPCone : P (TopCat.of (TauCeti.MappingCone (cellAttachingMap E i hfront))) :=
      h_cone (Y := TopCat.of (E : Set X)) (cellAttachingMap E i hfront) hPE
    let eHomeo : TauCeti.MappingCone (cellAttachingMap E i hfront) ≃ₜ (F : Set X) :=
      (mappingConeHomeomorphUnionClosedCell E i hi_not_E hfront).trans (Homeomorph.setCongr hFE_eq)
    exact h_equiv (Y := TopCat.of (TauCeti.MappingCone (cellAttachingMap E i hfront)))
      (Z := TopCat.of (F : Set X)) eHomeo.toHomotopyEquiv hPCone

end MappingConeInduction

end Topology.CWComplex

namespace TauCeti.FiniteCWType

/-- **Finite one-reduction for spaces of finite CW type.** Every simply connected topological space
of `TauCeti.FiniteCWType` is homotopy equivalent to a finite Hausdorff CW complex in the same
universe having a single `0`-cell and no `1`-cells. -/
theorem exists_cwComplex_unique_zeroCell_isEmpty_oneCell {X : Type u} [TopologicalSpace X]
    [hX : TauCeti.FiniteCWType X] [SimplyConnectedSpace X] :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CWComplex (univ : Set Z))
      (_ : RelCWComplex.Finite (univ : Set Z)),
      Nonempty (Unique (cell (univ : Set Z) 0)) ∧ IsEmpty (cell (univ : Set Z) 1) ∧
      Nonempty (X ≃ₕ Z) := by
  obtain ⟨Y, htopY, ht2Y, C, hcwC, hfinC, ⟨eC⟩⟩ := hX.exists_homotopyEquiv
  have : SimplyConnectedSpace C := eC.symm.simplyConnectedSpace
  obtain ⟨Z, htopZ, ht2Z, hcwZ, hfinZ, huniqZ, hemptyZ, ⟨eZ⟩⟩ :=
    Topology.CWComplex.exists_finite_cwComplex_unique_zeroCell_isEmpty_oneCell (C := C)
  exact ⟨Z, htopZ, ht2Z, hcwZ, hfinZ, huniqZ, hemptyZ, ⟨eC.trans eZ⟩⟩

/-- **Mapping cone induction for simply connected spaces of finite CW type.** Any
homotopy-invariant property `P` on `TopCat.{u}` that holds for `TopCat.of PUnit` and is preserved
under taking the mapping cone `TauCeti.MappingCone f` of every continuous map `f : S^{m + 1} → Y`
(`m : ℕ`) into a Hausdorff space `Y` of finite CW type holds for `TopCat.of X` for every simply
connected space `X` of `TauCeti.FiniteCWType`. -/
theorem induction_of_simplyConnectedSpace
    (P : TopCat.{u} → Prop)
    (h_point : P (TopCat.of PUnit.{u + 1}))
    (h_equiv : ∀ {Y Z : TopCat.{u}}, Y ≃ₕ Z → P Y → P Z)
    (h_cone : ∀ {m : ℕ} {Y : TopCat.{u}} [T2Space Y] [TauCeti.FiniteCWType Y]
      (f : C(sphere (0 : Fin (m + 2) → ℝ) 1, Y)), P Y → P (TopCat.of (TauCeti.MappingCone f)))
    (X : Type u) [TopologicalSpace X] [TauCeti.FiniteCWType X] [SimplyConnectedSpace X] :
    P (TopCat.of X) := by
  obtain ⟨Z, _, _, _, _, ⟨_⟩, _, ⟨eZ⟩⟩ :=
    exists_cwComplex_unique_zeroCell_isEmpty_oneCell (X := X)
  have hPZ : P (TopCat.of (univ : Set Z)) :=
    Topology.CWComplex.induction_of_unique_zeroCell_isEmpty_oneCell P h_point h_equiv h_cone
  exact h_equiv (Y := TopCat.of (univ : Set Z)) (Z := TopCat.of X)
    ((Homeomorph.Set.univ Z).toHomotopyEquiv.trans eZ.symm) hPZ

end TauCeti.FiniteCWType

/-! ### 3. Nontrivial Domain-Authentic Witness -/

namespace Topology.CWComplex

/-- Nontrivial witness of finite one-reduction on the `2`-sphere `S²`: `S²` is a finite simply
connected CW complex and therefore admits a homotopy-equivalent finite CW model with one `0`-cell
and no `1`-cells. -/
theorem exists_finite_oneReduction_sphereTwo :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CWComplex (univ : Set Z))
      (_ : RelCWComplex.Finite (univ : Set Z)),
      Nonempty (Unique (cell (univ : Set Z) 0)) ∧ IsEmpty (cell (univ : Set Z) 1) ∧
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₕ Z) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (by omega)
  exact TauCeti.FiniteCWType.exists_cwComplex_unique_zeroCell_isEmpty_oneCell

end Topology.CWComplex
