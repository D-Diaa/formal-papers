/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Manifold.PerelmanGeometrization
public import PaperLib.Topology.Manifold.ThreeManifoldDecompositions
public import PaperLib.Topology.Manifold.HCobordism.Basic
public import PaperLib.Topology.ManifoldStabilization.SmoothUniqueness
public import TauCeti.Topology.Homotopy.HomotopyEquiv

import PaperLib.Topology.Manifold.Contractible
import TauCeti.AlgebraicTopology.Disk
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Geometry.Manifold.LocallyFlat.Brown
import TauCeti.Topology.Schoenflies.Disc

/-!
# Topological $h$-Cobordism Rigidity, Schoenflies, and Geometric 3-Manifold Rigidity

This module re-exports `PaperLib.Topology.ManifoldStabilization.SmoothUniqueness` and develops
reusable (under standard Lean axioms) product diffeomorphism upgrade, product homotopy cancellation,
topological $h$-cobordism rigidity, and generalized Schoenflies infrastructure, together with
`@[megatheorem_corollary]` geometric `3`-manifold rigidity results underlying the smooth
classification of products `M × ℝ`:

1. **Product diffeomorphism upgrade, homotopy cancellation, and $h$-cobordism rigidity**:
   - Smooth product upgrade `PaperLib.Topology.Manifold.diffeomorphProdRealOfDiffeomorph`,
     connected `1`-manifold stabilization
     `PaperLib.Topology.Manifold.diffeomorph_prod_real_of_homeomorph_connected_one`, and
     product homotopy cancellation `PaperLib.Topology.Manifold.homotopyEquivOfHomeomorphProdReal`
     (`M × ℝ ≃ₜ N × ℝ ⇒ M ≃ₕ N`).
   - `PaperLib.Topology.Manifold.ClosedOrientableHCobordismRigidity`: the proposition that
     topologically $h$-cobordant closed connected orientable smooth `n`-manifolds are homeomorphic
     (Turaev 1988 + Perelman in dimension `3`), proved unconditionally under standard Lean axioms
     for `n = 0` and `n = 1`.
2. **`3`-dimensional Schoenflies sphere-bounds-a-ball**:
   - Homeomorphism invariance of `TauCeti.IsSphereBoundsBall`
     (`PaperLib.Topology.Manifold.isSphereBoundsBall_iff_three_manifolds`)
     and proofs (under standard Lean axioms) that every closed locally flat embedded `2`-sphere
     bounds a closed embedded `3`-ball in `S³`
     (`PaperLib.Topology.Manifold.isSphereBoundsBall_sphere_three`) and in `ℝ³`
     (`PaperLib.Topology.Manifold.isSphereBoundsBall_euclideanSpace_three`) via Brown's
     bicollaring and generalized Schoenflies theorems.
3. **`@[megatheorem_corollary]` Kneser–JSJ–Perelman decompositions and simply connected rigidity**:
   - Combined Kneser prime decomposition
     (`PaperLib.Topology.Manifold.kneser_prime_decomposition_closed_orientable_three`) and
     simultaneous JSJ + Perelman geometric torus decomposition for closed orientable irreducible
     smooth `3`-manifolds
     (`PaperLib.Topology.Manifold.jsj_and_geometrization_closed_orientable_irreducible_three`).
   - Every closed simply connected Hausdorff topological `3`-manifold satisfies
     `TauCeti.IsSphereBoundsBall`
     (`PaperLib.Topology.Manifold.isSphereBoundsBall_of_simplyConnected_three`).
   - Smooth rigidity of closed simply connected `3`-manifolds under homotopy equivalence
     (`PaperLib.Topology.Manifold.diffeomorph_of_homotopyEquiv_simplyConnected_three`) and under
     `ℝ`-stabilization homeomorphism
     (`PaperLib.Topology.Manifold.diffeomorph_of_homeomorph_prod_real_simplyConnected_three`),
     together with smooth standardness of homotopy `3`-spheres
     (`PaperLib.Topology.Manifold.diffeomorph_sphere_three_of_homotopyEquiv`).

## Main declarations

- **Under standard Lean axioms, product stabilization, $h$-cobordism rigidity & Schoenflies**:
  `PaperLib.Topology.Manifold.diffeomorphProdRealOfDiffeomorph`,
  `PaperLib.Topology.Manifold.homotopyEquivOfHomeomorphProdReal`,
  `PaperLib.Topology.Manifold.diffeomorph_prod_real_of_homeomorph_connected_one`,
  `PaperLib.Topology.Manifold.ClosedOrientableHCobordismRigidity`,
  `PaperLib.Topology.Manifold.closedOrientableHCobordismRigidity_def`,
  `PaperLib.Topology.Manifold.closedOrientableHCobordismRigidity_iff`,
  `PaperLib.Topology.Manifold.closedOrientableHCobordismRigidity_zero`,
  `PaperLib.Topology.Manifold.closedOrientableHCobordismRigidity_one`,
  `PaperLib.Topology.Manifold.isSphereBoundsBall_iff_three_manifolds`,
  `PaperLib.Topology.Manifold.isSphereBoundsBall_sphere_three`,
  `PaperLib.Topology.Manifold.isSphereBoundsBall_euclideanSpace_three`.
- **`@[megatheorem_corollary]` Kneser–JSJ–Perelman & Poincaré rigidity**:
  `PaperLib.Topology.Manifold.kneser_prime_decomposition_closed_orientable_three`,
  `PaperLib.Topology.Manifold.jsj_and_geometrization_closed_orientable_irreducible_three`,
  `PaperLib.Topology.Manifold.isSphereBoundsBall_of_simplyConnected_three`,
  `PaperLib.Topology.Manifold.diffeomorph_sphere_three_of_homotopyEquiv`,
  `PaperLib.Topology.Manifold.diffeomorph_of_homotopyEquiv_simplyConnected_three`,
  `PaperLib.Topology.Manifold.diffeomorph_of_homeomorph_prod_real_simplyConnected_three`,
  `PaperLib.Topology.Manifold.diffeomorph_prod_real_of_homeomorph_prod_real_simplyConnected_three`.
-/

public section

open Bundle Manifold Metric Module Set TauCeti Topology
open scoped ContDiff ContinuousMap Manifold

universe u v

namespace PaperLib.Topology.Manifold

/-! ### 1. Product Stabilization, Homotopy Cancellation, and Topological $h$-Cobordism Rigidity -/

section ProductAndHCobordismRigidity

open PaperLib.Topology.Manifold (AreTopologicallyHCobordant)

/-- **Product diffeomorphism upgrade**: a smooth diffeomorphism `M ≃ₘ^∞ N` induces a smooth
diffeomorphism `M × ℝ ≃ₘ^∞ N × ℝ`. -/
noncomputable def diffeomorphProdRealOfDiffeomorph {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (φ : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    (M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), (𝓡 n).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ) :=
  φ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)

@[simp, grind =]
theorem coe_diffeomorphProdRealOfDiffeomorph {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (φ : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    ⇑(diffeomorphProdRealOfDiffeomorph φ) = Prod.map φ id := by
  rfl

@[simp, grind =]
theorem coe_diffeomorphProdRealOfDiffeomorph_symm {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (φ : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    ⇑(diffeomorphProdRealOfDiffeomorph φ).symm = Prod.map φ.symm id := by
  rfl

/-- **Homotopy cancellation of `× ℝ`**: any homeomorphism `M × ℝ ≃ₜ N × ℝ` induces a homotopy
equivalence `M ≃ₕ N`. -/
noncomputable def homotopyEquivOfHomeomorphProdReal
    {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]
    (e : M × ℝ ≃ₜ N × ℝ) : M ≃ₕ N :=
  ((ContinuousMap.HomotopyEquiv.prodContractible M ℝ).symm.trans e.toHomotopyEquiv).trans
    (ContinuousMap.HomotopyEquiv.prodContractible N ℝ)

/-- Any two homeomorphic connected Hausdorff second-countable smooth `1`-manifolds have smoothly
diffeomorphic `ℝ`-stabilizations `M × ℝ ≃ₘ^∞ N × ℝ`. -/
theorem diffeomorph_prod_real_of_homeomorph_connected_one
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    (e : M ≃ₜ N) :
    Nonempty ((M × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ)) := by
  obtain ⟨φ⟩ := diffeomorph_of_homeomorph_connected_one e
  exact ⟨diffeomorphProdRealOfDiffeomorph φ⟩

/-- **Closed orientable topological $h$-cobordism rigidity in dimension `n`**: any two closed,
connected, orientable, Hausdorff, second-countable smooth `n`-manifolds that are topologically
$h$-cobordant are homeomorphic. This holds unconditionally under standard Lean axioms for `n = 0`
and `n = 1`, and
in dimension `n = 3` by Turaev's topological classification of geometric `3`-manifolds combined
with Perelman's geometrization theorem. -/
def ClosedOrientableHCobordismRigidity (n : ℕ) : Prop :=
  ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [Orientable (𝓡 n) M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [Orientable (𝓡 n) N],
    AreTopologicallyHCobordant n M N → Nonempty (M ≃ₜ N)

/-- Definitional unfolding of `PaperLib.Topology.Manifold.ClosedOrientableHCobordismRigidity`. -/
theorem closedOrientableHCobordismRigidity_def (n : ℕ) :
    ClosedOrientableHCobordismRigidity.{u} n =
      ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [Orientable (𝓡 n) M]
        [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [Orientable (𝓡 n) N],
        AreTopologicallyHCobordant n M N → Nonempty (M ≃ₜ N) := by
  rfl

/-- Characterization of `PaperLib.Topology.Manifold.ClosedOrientableHCobordismRigidity`. -/
theorem closedOrientableHCobordismRigidity_iff (n : ℕ) :
    ClosedOrientableHCobordismRigidity.{u} n ↔
      ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [Orientable (𝓡 n) M]
        [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [Orientable (𝓡 n) N],
        AreTopologicallyHCobordant n M N → Nonempty (M ≃ₜ N) :=
  Iff.rfl

/-- Under standard Lean axioms, closed orientable $h$-cobordism rigidity in dimension `0`. -/
theorem closedOrientableHCobordismRigidity_zero :
    ClosedOrientableHCobordismRigidity.{u} 0 := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨((PaperLib.Topology.Manifold.diffeomorphEuclideanSpaceZeroOfConnected (M := M)).trans
    (PaperLib.Topology.Manifold.diffeomorphEuclideanSpaceZeroOfConnected
      (M := N)).symm).toHomeomorph⟩

/-- Under standard Lean axioms, closed orientable $h$-cobordism rigidity in dimension `1`: every
compact connected
Hausdorff second-countable smooth `1`-manifold is diffeomorphic to `S¹`. -/
theorem closedOrientableHCobordismRigidity_one :
    ClosedOrientableHCobordismRigidity.{u} 1 := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨φM⟩ := diffeomorph_circle_of_connected_compact_one (M := M)
  obtain ⟨φN⟩ := diffeomorph_circle_of_connected_compact_one (M := N)
  exact ⟨(φM.trans φN.symm).toHomeomorph⟩

end ProductAndHCobordismRigidity

/-! ### 2. Generalized Schoenflies Sphere-Bounds-a-Ball in Dimension `3` -/

private theorem isSphereBoundsBall_forward {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B)
    (hA : TauCeti.IsSphereBoundsBall A) : TauCeti.IsSphereBoundsBall B := by
  rw [TauCeti.isSphereBoundsBall_iff] at hA ⊢
  intro f hf_cl hf_lf
  let eS : (TopCat.sphere 2 : TopCat.{u}) ≃ₜ (TopCat.sphere 2 : TopCat.{v}) :=
    Homeomorph.ulift.{u}.trans Homeomorph.ulift.{v}.symm
  let f' : C((TopCat.sphere 2 : TopCat.{u}), A) :=
    ⟨h.symm ∘ f ∘ eS, h.symm.continuous.comp (f.continuous.comp eS.continuous)⟩
  have hf'_cl : IsClosedEmbedding f' :=
    h.symm.isClosedEmbedding.comp (hf_cl.comp eS.isClosedEmbedding)
  have hf'_lf : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f' :=
    (hf_lf.comp_homeomorph eS).homeomorph_comp h.symm
  obtain ⟨g', hg'_cl, hg'_bd⟩ := hA f' hf'_cl hf'_lf
  let eD : (TopCat.disk 3 : TopCat.{v}) ≃ₜ (TopCat.disk 3 : TopCat.{u}) :=
    Homeomorph.ulift.{v}.trans Homeomorph.ulift.{u}.symm
  refine ⟨⟨h ∘ g' ∘ eD, h.continuous.comp (g'.continuous.comp eD.continuous)⟩,
    h.isClosedEmbedding.comp (hg'_cl.comp eD.isClosedEmbedding), ContinuousMap.ext fun s ↦ ?_⟩
  have hs := ContinuousMap.congr_fun hg'_bd (eS.symm s)
  have hbd : TopCat.diskBoundaryInclusion 3 (eS.symm s) =
      eD (TopCat.diskBoundaryInclusion 3 s) := rfl
  change h (g' (eD (TopCat.diskBoundaryInclusion 3 s))) = f s
  change g' (TopCat.diskBoundaryInclusion 3 (eS.symm s)) = f' (eS.symm s) at hs
  rw [hbd] at hs
  exact (congrArg h hs).trans
    ((h.apply_symm_apply (f (eS (eS.symm s)))).trans (congrArg f (eS.apply_symm_apply s)))

/-- **Homeomorphism invariance of `TauCeti.IsSphereBoundsBall`**: if `e : M ≃ₜ N` is a
homeomorphism between topological spaces, then every closed locally flat embedded `2`-sphere
bounds a closed embedded `3`-ball in `M` if and only if the same holds in `N`. -/
theorem isSphereBoundsBall_iff_three_manifolds {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) :
    TauCeti.IsSphereBoundsBall M ↔ TauCeti.IsSphereBoundsBall N :=
  ⟨isSphereBoundsBall_forward e, isSphereBoundsBall_forward e.symm⟩

section SchoenfliesThreeManifolds

/-- Any map `f : TopCat.sphere 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` that is locally flat
and admits a complementary region `C_y` whose closure lies inside an open subset `U` of `S³`
extends across `TopCat.disk 3` by a closed embedding into `U` (via Brown's generalized Schoenflies
theorem). -/
private theorem exists_closedEmbedding_disk_into_subset_sphere_three
    {f : C((TopCat.sphere 2 : TopCat.{0}), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hf_lf : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ range (f ∘ Homeomorph.ulift.{0}.symm))
    {P : Type} [TopologicalSpace P] [T2Space P]
    {j : P → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hj : IsOpenEmbedding j)
    (hcl_sub :
      closure (connectedComponentIn (range (f ∘ Homeomorph.ulift.{0}.symm))ᶜ y) ⊆ range j) :
    ∃ g : C((TopCat.disk 3 : TopCat.{0}), P), IsClosedEmbedding g ∧
      (ContinuousMap.mk j hj.continuous).comp
        (g.comp (TopCat.diskBoundaryInclusion 3).hom) = f := by
  let σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    f ∘ Homeomorph.ulift.{0}.symm
  have hσ_lf : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ σ :=
    hf_lf.comp_homeomorph Homeomorph.ulift.{0}.symm
  obtain ⟨b, hb⟩ := isBicollared_iff.mp ((brownBicollaring_iff.mp (brownBicollaring 2)) σ hσ_lf)
  obtain ⟨hD, hhD_inv, -⟩ := hb.exists_homeomorph_closure_connectedComponentIn_compl_range
    (by simp : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1)
    hy
  let eDisk : (TopCat.disk 3 : TopCat.{0}) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Homeomorph.ulift.{0}
  let kSub : (TopCat.disk 3 : TopCat.{0}) ≃ₜ
      closure (connectedComponentIn (range σ)ᶜ y) := eDisk.trans hD.symm
  let jEquiv : P ≃ₜ range j := hj.isEmbedding.toHomeomorph
  let gFun : (TopCat.disk 3 : TopCat.{0}) → P := fun z ↦
    jEquiv.symm ⟨(kSub z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), hcl_sub (kSub z).2⟩
  have hg_cont : Continuous gFun :=
    jEquiv.symm.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp kSub.continuous) _)
  have hg_inj : Function.Injective gFun := fun z₁ z₂ hz ↦ by
    have h1 := congrArg (fun p ↦ (jEquiv p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) hz
    simp only [gFun, Homeomorph.apply_symm_apply] at h1
    exact kSub.injective (Subtype.ext h1)
  refine ⟨⟨gFun, hg_cont⟩, hg_cont.isClosedEmbedding hg_inj, ContinuousMap.ext fun s ↦ ?_⟩
  have hjg : ∀ z, j (gFun z) = (kSub z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun z ↦ by
    have h1 := jEquiv.apply_symm_apply ⟨(kSub z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      hcl_sub (kSub z).2⟩
    exact congrArg Subtype.val h1
  change j (gFun (TopCat.diskBoundaryInclusion 3 s)) = f s
  rw [hjg]
  let x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := s.down
  have hx_mem : σ x ∈ closure (connectedComponentIn (range σ)ᶜ y) := by
    rw [hb.closure_connectedComponentIn_compl_range
      (by simp : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1)
      hy]
    exact Or.inr ⟨x, rfl⟩
  have hhD_pt : hD ⟨σ x, hx_mem⟩ = ⟨(x : EuclideanSpace ℝ (Fin 3)),
      sphere_subset_closedBall x.2⟩ :=
    Subtype.ext (hhD_inv ⟨σ x, hx_mem⟩ x rfl)
  have heDisk_pt : eDisk (TopCat.diskBoundaryInclusion 3 s) =
      ⟨(x : EuclideanSpace ℝ (Fin 3)), sphere_subset_closedBall x.2⟩ := rfl
  have hk_pt : kSub (TopCat.diskBoundaryInclusion 3 s) = ⟨σ x, hx_mem⟩ := by
    change hD.symm (eDisk (TopCat.diskBoundaryInclusion 3 s)) = ⟨σ x, hx_mem⟩
    rw [heDisk_pt, ← hhD_pt, hD.symm_apply_apply]
  have hs_eq : Homeomorph.ulift.{0}.symm x = s := by
    change ULift.up s.down = s
    exact ULift.up_down s
  exact (congrArg Subtype.val hk_pt).trans (congrArg f hs_eq)

/-- **Generalized Schoenflies theorem on `S³` (`IsSphereBoundsBall`)**: in the round `3`-sphere
`S³ ⊆ ℝ⁴`, every closed locally flat embedded `2`-sphere bounds a closed embedded `3`-ball `𝔻³`
(proved under standard Lean axioms via Brown's bicollaring and generalized Schoenflies theorems).
-/
theorem isSphereBoundsBall_sphere_three :
    IsSphereBoundsBall (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isSphereBoundsBall_iff]
  intro f _ hf_lf
  let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S3 := f ∘ Homeomorph.ulift.{0}.symm
  obtain ⟨b, hb⟩ := isBicollared_iff.mp
    ((brownBicollaring_iff.mp (brownBicollaring 2)) σ
      (hf_lf.comp_homeomorph Homeomorph.ulift.{0}.symm))
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hy : b (x₀, 1) ∉ range σ := by
    rintro ⟨x, hx⟩
    have h0 : b (x, 0) = b (x₀, 1) := (hb.apply_zero x).trans hx
    exact zero_ne_one (congrArg Prod.snd (hb.isOpenEmbedding.injective h0))
  obtain ⟨g, hg_cl, hg_bd⟩ := exists_closedEmbedding_disk_into_subset_sphere_three
    hf_lf hy IsOpenEmbedding.id (fun z _ ↦ ⟨z, rfl⟩)
  exact ⟨g, hg_cl, ContinuousMap.ext fun s ↦ ContinuousMap.congr_fun hg_bd s⟩

/-- **Generalized Schoenflies theorem on `ℝ³` (`IsSphereBoundsBall`)**: in Euclidean `3`-space
`ℝ³`, every closed locally flat embedded `2`-sphere bounds a closed embedded `3`-ball `𝔻³`
(proved under standard Lean axioms via inverse stereographic projection into `S³` and Brown's
generalized
Schoenflies theorem on the bounded complementary region). -/
theorem isSphereBoundsBall_euclideanSpace_three :
    IsSphereBoundsBall (EuclideanSpace ℝ (Fin 3)) := by
  rw [isSphereBoundsBall_iff]
  intro f _ hf_lf
  let E3 := EuclideanSpace ℝ (Fin 3)
  let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  let p_inf : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨v, by simp [hv]⟩
  have _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hfin : finrank ℝ E3 = finrank ℝ (ℝ ∙ v)ᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv0, finrank_euclideanSpace_fin] at hsum
    have hE3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    omega
  let eOrtho : E3 ≃L[ℝ] (ℝ ∙ v)ᗮ := ContinuousLinearEquiv.ofFinrankEq hfin
  let j : E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (stereographic hv).symm ∘ eOrtho
  have hj : IsOpenEmbedding j :=
    (isOpenEmbedding_stereographic_symm hv).comp eOrtho.toHomeomorph.isOpenEmbedding
  have hj_range : range j = {p_inf}ᶜ := by
    rw [Set.range_comp, eOrtho.surjective.range_eq,
      Set.image_univ, range_stereographic_symm hv]
  let fS : C((TopCat.sphere 2 : TopCat.{0}), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨j ∘ f, hj.continuous.comp f.continuous⟩
  have hfS_lf : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ fS := hf_lf.isOpenEmbedding_comp hj
  let σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fS ∘ Homeomorph.ulift.{0}.symm
  obtain ⟨b, hb⟩ := isBicollared_iff.mp
    ((brownBicollaring_iff.mp (brownBicollaring 2)) σ
      (hfS_lf.comp_homeomorph Homeomorph.ulift.{0}.symm))
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hy_pos : b (x₀, 1) ∉ range σ := by
    rintro ⟨x, hx⟩
    exact zero_ne_one
      (congrArg Prod.snd (hb.isOpenEmbedding.injective ((hb.apply_zero x).trans hx)))
  have hy_neg : b (x₀, -1) ∉ range σ := by
    rintro ⟨x, hx⟩
    have h0 : (0 : ℝ) = -1 :=
      congrArg Prod.snd (hb.isOpenEmbedding.injective ((hb.apply_zero x).trans hx))
    linarith
  have hdisj := hb.disjoint_connectedComponentIn_compl_range
    (by simp : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1)
    (by simp : 1 < finrank ℝ (EuclideanSpace ℝ (Fin 3))) x₀ x₀
    (zero_lt_one) (neg_one_lt_zero)
  have hpinf_not_range : p_inf ∉ range σ := by
    rintro ⟨x, hx⟩
    have hmem : σ x ∈ range j := ⟨f (Homeomorph.ulift.{0}.symm x), rfl⟩
    rw [hx, hj_range] at hmem
    exact hmem rfl
  have hex_y : ∃ y, y ∉ range σ ∧
      closure (connectedComponentIn (range σ)ᶜ y) ⊆ range j := by
    by_cases hp_pos : p_inf ∈ connectedComponentIn (range σ)ᶜ (b (x₀, 1))
    · refine ⟨b (x₀, -1), hy_neg, ?_⟩
      rw [hb.closure_connectedComponentIn_compl_range
        (by simp : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1)
        hy_neg, hj_range]
      rintro z (hz | hz)
      · intro hzp
        rw [Set.mem_singleton_iff] at hzp
        subst hzp
        exact Set.disjoint_left.mp hdisj hp_pos hz
      · intro hzp
        rw [Set.mem_singleton_iff] at hzp
        subst hzp
        exact hpinf_not_range hz
    · refine ⟨b (x₀, 1), hy_pos, ?_⟩
      rw [hb.closure_connectedComponentIn_compl_range
        (by simp : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1)
        hy_pos, hj_range]
      rintro z (hz | hz)
      · intro hzp
        rw [Set.mem_singleton_iff] at hzp
        subst hzp
        exact hp_pos hz
      · intro hzp
        rw [Set.mem_singleton_iff] at hzp
        subst hzp
        exact hpinf_not_range hz
  obtain ⟨y, hy, hcl_sub⟩ := hex_y
  obtain ⟨g, hg_cl, hg_bd⟩ := exists_closedEmbedding_disk_into_subset_sphere_three
    hfS_lf hy hj hcl_sub
  exact ⟨g, hg_cl, ContinuousMap.ext fun s ↦ hj.injective (ContinuousMap.congr_fun hg_bd s)⟩

end SchoenfliesThreeManifolds

/-! ### 3. `@[megatheorem_corollary]` Kneser, JSJ, Geometrization, and Poincaré Rigidity -/

section ThreeManifoldCorollaries

/-- Every closed connected orientable smooth `3`-manifold splits as an iterated connected sum of
finitely many closed prime smooth `3`-manifolds (packaging Kneser's prime decomposition theorem
with Milnor factor-count uniqueness). -/
@[megatheorem_corollary]
theorem kneser_prime_decomposition_closed_orientable_three
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M] :
    ∃ (k : ℕ) (P : Fin k → Type u) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
      (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)),
      (∀ i, IsPrimeManifold 3 (P i)) ∧ IsIteratedConnectedSum 3 P M :=
  PaperLib.Topology.Manifold.kneser_exists_isIteratedConnectedSum M

/-- Every closed orientable irreducible smooth `3`-manifold admits both a minimal JSJ torus
decomposition (`TauCeti.IsJSJDecomposition`) and a Perelman geometric torus decomposition
(`TauCeti.IsGeometricTorusDecomposition`); moreover, if it is atoroidal then it is either
Seifert-fibered or hyperbolic. -/
@[megatheorem_corollary]
theorem jsj_and_geometrization_closed_orientable_irreducible_three
    {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [ConnectedSpace M] [Orientable (𝓡 3) M]
    (hM : IsSphereBoundsBall M) :
    (∃ (n : ℕ) (T : Fin n → C(Circle × Circle, M)), IsJSJDecomposition T) ∧
    (∃ (n : ℕ) (T : Fin n → C(Circle × Circle, M)), IsGeometricTorusDecomposition T) ∧
    (IsAtoroidal M → IsSeifertFibered M ∨ IsHyperbolic (I := 𝓡 3) (M := M)) :=
  ⟨PaperLib.Topology.Manifold.jsj_exists_isJSJDecomposition hM,
    perelman_geometrization_exists_isGeometricTorusDecomposition hM,
    perelman_geometrization_closed_orientable_atoroidal_or_seifert hM⟩

/-- **Sphere-bounds-a-ball in closed simply connected `3`-manifolds** (Perelman + Brown): in every
closed Hausdorff simply connected topological `3`-manifold `M`, every closed locally flat embedded
`2`-sphere bounds a closed embedded `3`-ball `𝔻³`. -/
@[megatheorem_corollary]
theorem isSphereBoundsBall_of_simplyConnected_three
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsSphereBoundsBall M := by
  obtain ⟨e⟩ := perelman_poincare_homeomorph (M := M)
  exact (isSphereBoundsBall_iff_three_manifolds e).mpr isSphereBoundsBall_sphere_three

/-- **Homotopy `3`-sphere smooth standardness** (Perelman): any closed Hausdorff smooth
`3`-manifold homotopy equivalent to the round `3`-sphere `S³` is smoothly diffeomorphic to `S³`. -/
@[megatheorem_corollary]
theorem diffeomorph_sphere_three_of_homotopyEquiv
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (h : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨e⟩ := h
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  have _ : SimplyConnectedSpace M := e.simplyConnectedSpace
  exact perelman_poincare_diffeomorph

/-- **Simply connected `3`-manifold smooth rigidity under homotopy equivalence**: if `M` and `N`
are closed Hausdorff smooth `3`-manifolds, `N` is simply connected, and `M ≃ₕ N`, then `M` and
`N` are smoothly diffeomorphic (and in particular both are smoothly diffeomorphic to `S³`). -/
@[megatheorem_corollary]
theorem diffeomorph_of_homotopyEquiv_simplyConnected_three
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [SimplyConnectedSpace N]
    (h : Nonempty (M ≃ₕ N)) :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) := by
  obtain ⟨e⟩ := h
  have _ : SimplyConnectedSpace M := e.simplyConnectedSpace
  exact perelman_poincare_nonempty_diffeomorph_between

/-- **Simply connected `3`-manifold cancellation under `× ℝ` homeomorphism**: if `M` and `N` are
closed Hausdorff smooth `3`-manifolds with `N` simply connected and `M × ℝ ≃ₜ N × ℝ`, then `M`
and `N` are smoothly diffeomorphic (via Perelman's smooth Poincaré theorem, without invoking
Turaev's `h`-cobordism classification). -/
@[megatheorem_corollary]
theorem diffeomorph_of_homeomorph_prod_real_simplyConnected_three
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [SimplyConnectedSpace N]
    (h : Nonempty (M × ℝ ≃ₜ N × ℝ)) :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) := by
  obtain ⟨e⟩ := h
  exact diffeomorph_of_homotopyEquiv_simplyConnected_three
    ⟨homotopyEquivOfHomeomorphProdReal e⟩

/-- **Simply connected `4`-dimensional product rigidity**: if `M` and `N` are closed Hausdorff
smooth `3`-manifolds with `N` simply connected and `M × ℝ ≃ₜ N × ℝ`, then `M × ℝ` and `N × ℝ` are
smoothly diffeomorphic. -/
@[megatheorem_corollary]
theorem diffeomorph_prod_real_of_homeomorph_prod_real_simplyConnected_three
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [SimplyConnectedSpace N]
    (h : Nonempty (M × ℝ ≃ₜ N × ℝ)) :
    Nonempty ((M × ℝ) ≃ₘ^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), (𝓡 3).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ)) := by
  obtain ⟨φ⟩ := diffeomorph_of_homeomorph_prod_real_simplyConnected_three h
  exact ⟨diffeomorphProdRealOfDiffeomorph φ⟩

end ThreeManifoldCorollaries

end PaperLib.Topology.Manifold
