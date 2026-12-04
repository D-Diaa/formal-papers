module

public import PaperLib.AlgebraicTopology.RationalHomotopy.EllipticSpace
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.GroupTheory.LocallyFinite
public import TauCeti.Topology.Homotopy.SerreFibration.Basic

import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Basic
import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Hurewicz
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.ClassifyingSpace.Torsion
import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering
import TauCeti.Topology.Homotopy.HurewiczFibration.PathPullback
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Fiber-Acyclic Serre Fibrations, Torsion Eilenberg--Mac Lane Spaces, and Whitehead--Serre

This module proves four foundational results in rational homotopy theory:

1. **Fiber-acyclic Serre fibration comparison**: if $p : E \longrightarrow B$ is a Serre fibration
   over a path-connected base $B$ whose fibers are path-connected and $k$-acyclic in all positive
   degrees, then $p$ induces isomorphisms $H_n(E; k) \cong H_n(B; k)$ in every degree (via skeletal
   induction on a CW base and pullback along CW approximation in general).
2. **Rational acyclicity of torsion Eilenberg--Mac Lane spaces**: every $K(G, 1)$ for a locally
   finite group $G$, and every $K(G, n)$ ($n \ge 1$) for a torsion abelian group $G$, has vanishing
   positive-degree rational singular homology.
3. **Mod-torsion rational Hurewicz and the Rational Whitehead--Serre point theorem**: for a simply
   connected space $X$, if $\pi_{m+2}(X, x)$ is torsion for all $m < n$, then
   $H_k(X; \mathbb{Q}) = 0$ for $1 \le k < n + 2$ and
   $\mathbb{Q} \otimes_{\mathbb{Z}} \pi_{n+2}(X, x) \simeq_{\mathbb{Q}} H_{n+2}(X; \mathbb{Q})$.
   Consequently, all positive-degree rational homology of $X$ vanishes if and only if all higher
   rationalized homotopy groups vanish (equivalently, are torsion), and for rationally elliptic
   simply connected spaces, $\sum b_n(X; \mathbb{Q}) = 1 \iff
   \sum \dim_{\mathbb{Q}}(\pi_n(X) \otimes \mathbb{Q}) = 0$.
4. **Sharpness witness on $\mathbb{RP}^2$**: $\mathbb{RP}^2$ has trivial positive-degree rational
   homology ($\sum b_n(\mathbb{RP}^2; \mathbb{Q}) = 1$) while
   $\dim_{\mathbb{Q}}(\pi_2(\mathbb{RP}^2) \otimes \mathbb{Q}) = 1$, showing that simple
   connectedness cannot be dropped from the Rational Whitehead--Serre theorem.

## Main declarations

* `TauCeti.isIso_singularHomologyMap_of_serreFibrations_acyclicFiber_cw`,
  `TauCeti.isIso_singularHomologyMap_of_serreFibrations_acyclicFiber`,
  `TauCeti.isFieldHomologyEquiv_of_serreFibrations_acyclicFiber`:
  homology comparison for Serre fibrations with path-connected acyclic fibers.
* `TauCeti.isZero_singularHomology_rat_of_isEilenbergMacLaneSpaceOne_torsion`,
  `TauCeti.isZero_singularHomology_rat_of_isEilenbergMacLaneSpace_torsion`:
  rational acyclicity of torsion Eilenberg--Mac Lane spaces.
* `TauCeti.nConnectedCoverProj_isFieldHomologyEquiv_rat_of_isOfFinOrder`,
  `TauCeti.modTorsion_rationalHurewicz_and_vanishing`,
  `TauCeti.simplyConnected_ratHomology_zero_iff_ratHomotopy_zero`,
  `TauCeti.simplyConnected_ratHomology_zero_iff_isOfFinOrder`,
  `TauCeti.simplyConnected_bettiNumber_rat_zero_iff_homotopicalBettiNumber_zero`,
  `TauCeti.simplyConnected_totalRationalBetti_eq_one_iff_totalHomotopicalBetti_eq_zero`,
  `TauCeti.simplyConnected_totalRationalBetti_eq_one_iff_forall_homotopicalBettiNumber`,
  `TauCeti.simplyConnected_two_le_totalRationalBetti_of_pos_totalHomotopicalBetti`,
  `TauCeti.simplyConnected_eval_one_poincarePoly_eq_one_iff`:
  mod-torsion rational Hurewicz and Rational Whitehead--Serre point theorem.
* `TauCeti.isZero_singularHomology_rat_realProjectiveSpace_two`,
  `TauCeti.bettiNumber_rat_realProjectiveSpace_two`,
  `TauCeti.totalRationalBetti_realProjectiveSpace_two`,
  `TauCeti.nontrivial_ratTensor_pi_two_realProjectiveSpace_two`,
  `TauCeti.homotopicalBettiNumber_two_realProjectiveSpace_two`:
  $\mathbb{RP}^2$ sharpness witness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Set Topology Topology.RelCWComplex
open scoped TensorProduct Topology.Homotopy unitInterval

namespace TauCeti
open PaperLib.AlgebraicTopology.RationalHomotopy

/-! ### Part 1: Fiber-Acyclic Serre Fibration Homology Comparison -/

section FiberAcyclicSerreFibration

universe u

private lemma mem_serreFibrations_id (B : TopCat.{u}) :
    TopCat.serreFibrations (𝟙 B) :=
  TopCat.mem_serreFibrations_of_hasHomotopyLiftingProperty fun _ _ _ H hH ↦
    ⟨H, rfl, hH⟩

private lemma isIso_of_isZero {C : Type*} [Category* C]
    {X Y : C} (f : X ⟶ Y) (hX : IsZero X) (hY : IsZero Y) : IsIso f := by
  have heq : f = (hX.iso hY).hom := hX.eq_of_src f (hX.iso hY).hom
  rw [heq]
  infer_instance

private lemma isIso_singularHomologyMap_of_iso {R : Type u} [Ring R]
    {P Q : TopPair.{u}} (e : P ≅ Q) (m : ℕ) :
    IsIso (TopPair.singularHomologyMap e.hom (ModuleCat.of R R) m) :=
  ⟨⟨TopPair.singularHomologyMap e.inv (ModuleCat.of R R) m,
    by rw [← TopPair.singularHomologyMap_comp, e.hom_inv_id, TopPair.singularHomologyMap_id],
    by rw [← TopPair.singularHomologyMap_comp, e.inv_hom_id, TopPair.singularHomologyMap_id]⟩⟩

private lemma isIso_singularHomologyMap_zero_of_pathConnectedSpace
    (R : Type u) [Ring R] {X Y : TopCat.{u}} [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : X ⟶ Y) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)).map f) := by
  have hε := singularHomologyMap_singularHomology₀ε (ModuleCat.of R R) f
  have hcomp : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R)).map f ≫ Y.singularHomology₀ε (ModuleCat.of R R)) := by
    rw [hε]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Y.singularHomology₀ε (ModuleCat.of R R))

private lemma isZero_of_starConvex_closedBall
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : TopCat.{u}} {p : E ⟶ TopCat.of (closedBall (0 : V) 1)}
    (hp : TopCat.serreFibrations p) (R : Type u) [Ring R]
    {c : V} (hc : c ∈ closedBall (0 : V) 1) {S : Set V}
    (hS : StarConvex ℝ c S) (hcS : c ∈ S) (m : ℕ) :
    IsZero ((TopPair.ofSubset (p ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ∈ S})).singularHomology
      (ModuleCat.of R R) m) :=
  let G := ContinuousMap.Homotopy.affine
    ⟨((↑) : closedBall (0 : V) 1 → V), continuous_subtype_val⟩ (.const _ c)
  TopCat.isZero_singularHomology_preimage_of_deformation hp
    ⟨fun q ↦ ⟨G q, (convex_closedBall (0 : V) 1).lineMap_mem q.2.2 hc q.1.2⟩, by fun_prop⟩
    (fun x ↦ Subtype.ext (by simp [G]))
    (fun x ↦ by simpa [G] using hcS)
    (fun s x hx ↦ by
      simp only [mem_ofPred_eq, ContinuousMap.coe_mk, G, ContinuousMap.Homotopy.affine_apply,
        AffineMap.lineMap_apply_module] at hx ⊢
      rw [add_comm]
      exact hS hx s.2.1 (sub_nonneg.2 s.2.2) (add_sub_cancel _ _)) (ModuleCat.of R R) m

private abbrev ballProj {V : Type u} [NormedAddCommGroup V]
    {E : TopCat.{u}} (p : E ⟶ TopCat.of (closedBall (0 : V) 1)) : C(E, V) :=
  ⟨fun e ↦ (p e : V), continuous_subtype_val.comp p.hom.continuous⟩

private lemma isZero_half_closedBall
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : TopCat.{u}} {p : E ⟶ TopCat.of (closedBall (0 : V) 1)}
    (hp : TopCat.serreFibrations p) (R : Type u) [Ring R]
    (W : Submodule ℝ V) (φ : V →ₗ[ℝ] ℝ) (v : V) (hv : v ∈ W) (hφv : φ v = 1) (m : ℕ) :
    IsZero ((TopPair.ofSubset (ballProj p ⁻¹' {y | y ∈ W ∧ φ y ≤ 0}ᶜ)).singularHomology
      (ModuleCat.of R R) m) := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • v ∈ closedBall (0 : V) 1 :=
    ((absorbent_nhds_zero (closedBall_mem_nhds (0 : V) one_pos)).eventually_nhdsNE_zero
      v).filter_mono (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
  obtain ⟨t, htK, ht : 0 < t⟩ := (hev.and self_mem_nhdsWithin).exists
  have htv : 0 < φ (t • v) := by simpa [hφv] using ht
  exact isZero_of_starConvex_closedBall hp R htK
    (starConvex_compl_setOf_mem_and_nonpos (W.smul_mem t hv) htv)
    (fun h ↦ (not_le.2 htv) h.2) m

private lemma isIso_totalToOuter_closedBall
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : TopCat.{u}} {p : E ⟶ TopCat.of (closedBall (0 : V) 1)}
    (hp : TopCat.serreFibrations p) (R : Type u) [Ring R] (m : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopTriple.totalToOuter.app (TopTriple.ofSubset
      (preimage_mono (f := p) (show ({x : closedBall (0 : V) 1 | (x : V) ∈ sphere (0 : V) 1} :
        Set _) ⊆ {x | (x : V) ≠ 0} from fun x hx h ↦ by simp [h] at hx))))
      (ModuleCat.of R R) m) := by
  let hsub : ({x : closedBall (0 : V) 1 | (x : V) ∈ sphere (0 : V) 1} : Set _) ⊆
      {x | (x : V) ≠ 0} := fun x hx h ↦ by simp [h] at hx
  have hinner : ∀ k : ℕ, IsZero ((TopTriple.innerPair.obj (TopTriple.ofSubset
      (preimage_mono (f := p) hsub))).singularHomology (ModuleCat.of R R) k) := fun k ↦ by
    let H := ((convex_closedBall (0 : V) 1).starConvex
      (mem_closedBall_self zero_le_one)).radialHomotopy one_pos sphere_subset_closedBall
    let rad : C(I × TopCat.of ({x : closedBall (0 : V) 1 | (x : V) ≠ 0} : Set _),
        TopCat.of ({x : closedBall (0 : V) 1 | (x : V) ≠ 0} : Set _)) :=
      { toFun q := ⟨⟨H.symm (q.1, ⟨q.2, q.2.1.2, q.2.2⟩), (H.symm _).2.1⟩, (H.symm _).2.2⟩
        continuous_toFun := by fun_prop }
    have hz := TopCat.isZero_singularHomology_preimage_of_deformation
      (TopCat.mem_serreFibrations_restrictPreimage hp {x : closedBall (0 : V) 1 | (x : V) ≠ 0})
      (A := Subtype.val ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ∈ sphere (0 : V) 1}) rad
      (fun x ↦ by ext; simp [rad])
      (fun x ↦ by
        rw [mem_preimage, mem_ofPred_eq]
        simp [rad, ContinuousMap.Homotopy.symm_apply, norm_smul, (norm_pos_iff.2 x.2).ne'])
      (fun t x hx ↦ by
        rw [mem_preimage, mem_ofPred_eq] at hx ⊢
        have hcoe := StarConvex.coe_radialHomotopy_apply
          ((convex_closedBall (0 : V) 1).starConvex (mem_closedBall_self zero_le_one))
          one_pos sphere_subset_closedBall (σ t) ⟨(x.1 : V), x.1.2, x.2⟩
        have hx' : ‖(x.1 : V)‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        rw [mem_sphere_zero_iff_norm]
        change ‖((H.symm (t, ⟨(x.1 : V), x.1.2, x.2⟩) : ↥(closedBall (0 : V) 1 \ {0})) : V)‖ = 1
        rw [ContinuousMap.Homotopy.symm_apply, hcoe]
        simp [hx']) (ModuleCat.of R R) k
    exact hz.of_iso (asIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetPreimageValIso (X := E) (preimage_mono (f := p) hsub)).hom
      (ModuleCat.of R R) k)).symm
  exact TopTriple.isIso_singularHomologyMap_totalToOuter_of_isZero _ _ m (hinner m)
    fun m' _ ↦ hinner m'

private lemma isIso_singularHomologyMap_diskSphere_of_pathConnectedSpace
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E : TopCat.{u}} {p : E ⟶ TopCat.of (closedBall (0 : V) 1)}
    (hp : TopCat.serreFibrations p) (R : Type u) [Ring R]
    (hconn : ∀ b : closedBall (0 : V) 1, PathConnectedSpace (p.fiber b)) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (B := p ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ∈ sphere (0 : V) 1})
        (B' := {x : closedBall (0 : V) 1 | (x : V) ∈ sphere (0 : V) 1}) p
        (fun _ he ↦ he))
      (ModuleCat.of R R) (Module.finrank ℝ V)) := by
  let D := TopCat.of (closedBall (0 : V) 1)
  let hsub : ({x : closedBall (0 : V) 1 | (x : V) ∈ sphere (0 : V) 1} : Set _) ⊆
      {x | (x : V) ≠ 0} := fun x hx h ↦ by simp [h] at hx
  have hqp : ∀ e : E, ballProj (𝟙 D) (p e) = ballProj p e := fun _ ↦ rfl
  -- Step 1: Total space `E` is path-connected because base `D` and all fibers are path-connected.
  have hD_pc : PathConnectedSpace D :=
    isPathConnected_iff_pathConnectedSpace.1 <|
      (convex_closedBall (0 : V) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩
  have hE_pc : PathConnectedSpace E := by
    let b₀ : D := ⟨0, mem_closedBall_self zero_le_one⟩
    have := hconn b₀
    obtain ⟨e₀⟩ := (inferInstance : Nonempty (p.fiber b₀))
    refine ⟨⟨e₀.1⟩, fun e₁ e₂ ↦ ?_⟩
    have hj : Joined (p e₁) (p e₂) := PathConnectedSpace.joined (p e₁) (p e₂)
    obtain ⟨Γ, hΓ0, hΓ⟩ := TopCat.exists_path_lift_of_mem_serreFibrations hp hj.somePath (e := e₁)
    have h₁ : Joined e₁ (Γ 1) := ⟨⟨Γ, hΓ0, rfl⟩⟩
    have hmem : Γ 1 ∈ p ⁻¹' {p e₂} := by
      rw [mem_preimage, mem_singleton_iff]
      exact (congrFun hΓ 1).trans hj.somePath.target
    have := hconn (p e₂)
    have h₂ : Joined (⟨Γ 1, hmem⟩ : p.fiber (p e₂)) ⟨e₂, rfl⟩ :=
      PathConnectedSpace.joined _ _
    exact h₁.trans (h₂.map continuous_subtype_val)
  -- Step 2: Map on `(E, ∅) ⟶ (D, ∅)` is an iso on `H_0`.
  have htop : IsIso (TopPair.singularHomologyMap
      (subspaceComplPairMap (q := ballProj p) (q' := ballProj (𝟙 D)) p hqp ⊤)
      (ModuleCat.of R R) 0) := by
    have hπ := TopPair.singularHomologyπ_naturality
      (subspaceComplPairMap (q := ballProj p) (q' := ballProj (𝟙 D)) p hqp ⊤)
      (R := ModuleCat.of R R) 0
    have hfst : TopPair.Hom.fst
        (subspaceComplPairMap (q := ballProj p) (q' := ballProj (𝟙 D)) p hqp ⊤) = p :=
      subspaceComplPairMap_fst p hqp ⊤
    have : IsEmpty (subspaceComplPair (ballProj p) (⊤ : Submodule ℝ V)).snd :=
      ⟨fun x ↦ x.2 Submodule.mem_top⟩
    have : IsEmpty (subspaceComplPair (ballProj (𝟙 D)) (⊤ : Submodule ℝ V)).snd :=
      ⟨fun x ↦ x.2 Submodule.mem_top⟩
    have hπE : IsIso ((subspaceComplPair (ballProj p) (⊤ : Submodule ℝ V)).singularHomologyπ
        (ModuleCat.of R R) 0) := inferInstance
    have hπD : IsIso ((subspaceComplPair (ballProj (𝟙 D)) (⊤ : Submodule ℝ V)).singularHomologyπ
        (ModuleCat.of R R) 0) := inferInstance
    have hp0 : IsIso (SSet.homologyMap (TopCat.toSSet.map
        (TopPair.Hom.fst (subspaceComplPairMap (q := ballProj p) (q' := ballProj (𝟙 D)) p hqp ⊤)))
        (ModuleCat.of R R) 0) := by
      rw [hfst]
      exact isIso_singularHomologyMap_zero_of_pathConnectedSpace R p
    have hcomp : IsIso ((subspaceComplPair (ballProj p) (⊤ : Submodule ℝ V)).singularHomologyπ
        (ModuleCat.of R R) 0 ≫ TopPair.singularHomologyMap
          (subspaceComplPairMap (q := ballProj p) (q' := ballProj (𝟙 D)) p hqp ⊤)
          (ModuleCat.of R R) 0) := by
      rw [← hπ]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hp0 hπD
    exact IsIso.of_isIso_comp_left
      ((subspaceComplPair (ballProj p) (⊤ : Submodule ℝ V)).singularHomologyπ
        (ModuleCat.of R R) 0) _
  -- Step 3: Transport along `subspaceComplPairSingularHomologyIso` from `⊤` back to `⊥`.
  have hqE := isZero_half_closedBall hp R
  have hqD := isZero_half_closedBall (mem_serreFibrations_id D) R
  have hnat := subspaceComplPairSingularHomologyIso_hom_naturality (ModuleCat.of R R)
    hqE hqD p hqp (Module.finrank ℝ V) ⊥ (by simp) 0 (Module.finrank ℝ V) (zero_add _)
  have hbot : IsIso (TopPair.singularHomologyMap
      (subspaceComplPairMap (q := ballProj p) (q' := ballProj (𝟙 D)) p hqp ⊥)
      (ModuleCat.of R R) (Module.finrank ℝ V)) := by
    have h1 : IsIso ((subspaceComplPairSingularHomologyIso (ModuleCat.of R R) (ballProj p) hqE
        (Module.finrank ℝ V) ⊥ (by simp) 0 (Module.finrank ℝ V) (zero_add _)).hom ≫
        TopPair.singularHomologyMap
          (subspaceComplPairMap (q := ballProj p) (q' := ballProj (𝟙 D)) p hqp ⊤)
          (ModuleCat.of R R) 0) := IsIso.comp_isIso
    rw [hnat] at h1
    let isoD := subspaceComplPairSingularHomologyIso (ModuleCat.of R R) (ballProj (𝟙 D)) hqD
      (Module.finrank ℝ V) ⊥ (by simp) 0 (Module.finrank ℝ V) (zero_add _)
    exact IsIso.of_isIso_comp_right
      (TopPair.singularHomologyMap
        (subspaceComplPairMap (q := ballProj p) (q' := ballProj (𝟙 D)) p hqp ⊥)
        (ModuleCat.of R R) (Module.finrank ℝ V))
      isoD.hom
  -- Step 4: Compare `(E, p⁻¹(S)) ⟶ (E, p⁻¹(D \ {0})) = (E, qE⁻¹(⊥ᶜ))` with the same for `D`.
  let botE : TopPair.ofSubset (p ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ≠ 0}) ≅
      subspaceComplPair (ballProj p) ⊥ :=
    TopPair.ofSubsetIso (Homeomorph.refl _) fun e ↦ by
      simp only [mem_preimage, mem_compl_iff, SetLike.mem_coe, Submodule.mem_bot]
      rfl
  let botD : TopPair.ofSubset ((𝟙 D) ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ≠ 0}) ≅
      subspaceComplPair (ballProj (𝟙 D)) ⊥ :=
    TopPair.ofSubsetIso (Homeomorph.refl _) fun x ↦ by
      simp only [mem_preimage, mem_compl_iff, SetLike.mem_coe, Submodule.mem_bot]
      rfl
  let tE : TopPair.ofSubset (p ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ∈ sphere (0 : V) 1}) ⟶
      TopPair.ofSubset (p ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ≠ 0}) :=
    TopTriple.totalToOuter.app (TopTriple.ofSubset (preimage_mono (f := p) hsub))
  let tD : TopPair.ofSubset ((𝟙 D) ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ∈ sphere (0 : V) 1}) ⟶
      TopPair.ofSubset ((𝟙 D) ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ≠ 0}) :=
    TopTriple.totalToOuter.app (TopTriple.ofSubset (preimage_mono (f := 𝟙 D) hsub))
  let fSph : TopPair.ofSubset (p ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ∈ sphere (0 : V) 1}) ⟶
      TopPair.ofSubset ((𝟙 D) ⁻¹' {x : closedBall (0 : V) 1 | (x : V) ∈ sphere (0 : V) 1}) :=
    TopPair.ofSubsetMap p (fun _ he ↦ he)
  have hsq : fSph ≫ tD ≫ botD.hom =
      tE ≫ botE.hom ≫ subspaceComplPairMap (q := ballProj p) (q' := ballProj (𝟙 D)) p hqp ⊥ := by
    have htE : tE = TopPair.ofSubsetMap (𝟙 E) fun _ hx ↦ preimage_mono (f := p) hsub hx :=
      TopTriple.totalToOuter_app_ofSubset _
    have htD : tD = TopPair.ofSubsetMap (𝟙 D) fun _ hx ↦ preimage_mono (f := 𝟙 D) hsub hx :=
      TopTriple.totalToOuter_app_ofSubset _
    have hfSph_fst : TopPair.Hom.fst fSph = p := TopPair.ofSubsetMap_fst p _
    have htE_fst : TopPair.Hom.fst tE = 𝟙 E := htE ▸ TopPair.ofSubsetMap_fst (𝟙 E) _
    have htD_fst : TopPair.Hom.fst tD = 𝟙 D := htD ▸ TopPair.ofSubsetMap_fst (𝟙 D) _
    have hbotE_fst : TopPair.Hom.fst botE.hom = TopCat.ofHom (Homeomorph.refl E) := by
      dsimp only [botE]
      rw [TopPair.ofSubsetIso_hom]
      exact TopPair.ofSubsetMap_fst _ _
    have hbotD_fst : TopPair.Hom.fst botD.hom = TopCat.ofHom (Homeomorph.refl D) := by
      dsimp only [botD]
      rw [TopPair.ofSubsetIso_hom]
      exact TopPair.ofSubsetMap_fst _ _
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
      hfSph_fst, htE_fst, htD_fst, hbotE_fst, hbotD_fst, subspaceComplPairMap_fst]
    ext e
    rfl
  have h1 : IsIso (TopPair.singularHomologyMap tE (ModuleCat.of R R) (Module.finrank ℝ V)) :=
    isIso_totalToOuter_closedBall hp R (Module.finrank ℝ V)
  have h2 : IsIso (TopPair.singularHomologyMap tD (ModuleCat.of R R) (Module.finrank ℝ V)) :=
    isIso_totalToOuter_closedBall (mem_serreFibrations_id D) R (Module.finrank ℝ V)
  have h3 : IsIso (TopPair.singularHomologyMap botE.hom (ModuleCat.of R R) (Module.finrank ℝ V)) :=
    isIso_singularHomologyMap_of_iso botE (Module.finrank ℝ V)
  have h4 : IsIso (TopPair.singularHomologyMap botD.hom (ModuleCat.of R R) (Module.finrank ℝ V)) :=
    isIso_singularHomologyMap_of_iso botD (Module.finrank ℝ V)
  have h24 : IsIso (TopPair.singularHomologyMap tD (ModuleCat.of R R) (Module.finrank ℝ V) ≫
      TopPair.singularHomologyMap botD.hom (ModuleCat.of R R) (Module.finrank ℝ V)) :=
    IsIso.comp_isIso
  have hcomp : IsIso (TopPair.singularHomologyMap fSph (ModuleCat.of R R) (Module.finrank ℝ V) ≫
      TopPair.singularHomologyMap tD (ModuleCat.of R R) (Module.finrank ℝ V) ≫
      TopPair.singularHomologyMap botD.hom (ModuleCat.of R R) (Module.finrank ℝ V)) := by
    rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hsq,
      TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right (TopPair.singularHomologyMap fSph (ModuleCat.of R R)
    (Module.finrank ℝ V))
    (TopPair.singularHomologyMap tD (ModuleCat.of R R) (Module.finrank ℝ V) ≫
      TopPair.singularHomologyMap botD.hom (ModuleCat.of R R) (Module.finrank ℝ V))

private abbrev preimageSkeletonMap {E B : TopCat.{u}} (p : E ⟶ B) [T2Space B] {C : Set B}
    [Topology.CWComplex C] (d : ℕ∞) :
    TopCat.of (p ⁻¹' (skeletonLT C d : Set B)) ⟶
      TopCat.of ((𝟙 B) ⁻¹' (skeletonLT C d : Set B)) :=
  TopCat.ofHom ⟨fun e ↦ ⟨p e.1, e.2⟩, by fun_prop⟩

private def preimageSkeletonPairMap {E B : TopCat.{u}} (p : E ⟶ B) [T2Space B] {C : Set B}
    [Topology.CWComplex C] (d : ℕ) :
    TopCat.preimageSkeletonPair p C d ⟶ TopCat.preimageSkeletonPair (𝟙 B) C d :=
  TopPair.ofInclusionMap
    (preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C d))
    (preimage_mono (f := 𝟙 B) (skeletonLT_subset_skeletonLT_succ C d))
    (preimageSkeletonMap p ((d + 1 : ℕ) : ℕ∞)).hom
    (fun _ hx ↦ hx)

private lemma preimageSkeletonPairMap_fst_apply {E B : TopCat.{u}} (p : E ⟶ B) [T2Space B]
    {C : Set B} [Topology.CWComplex C] (d : ℕ)
    (x : (TopCat.preimageSkeletonPair p C d).fst) :
    (TopPair.Hom.fst (preimageSkeletonPairMap p (C := C) d) x).1 = p x.1 :=
  congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)

private def cellDiskMap {E B : TopCat.{u}} (p : E ⟶ B) {C : Set B}
    [Topology.CWComplex C] (m : ℕ) (j : cell C m) :
    TopCat.cellDiskPullbackPair p C m j ⟶ TopCat.cellDiskPullbackPair (𝟙 B) C m j :=
  TopPair.ofSubsetMap
    (X := TopCat.of {x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1 × E //
      TopCat.cellULiftMap C m j x.1 = p x.2})
    (Y := TopCat.of {x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1 × B //
      TopCat.cellULiftMap C m j x.1 = (𝟙 B) x.2})
    (B := _root_.TopCat.pullbackFst (TopCat.cellULiftMap C m j) p ⁻¹'
      {x | (x : ULift.{u} (Fin m → ℝ)) ∈ sphere 0 1})
    (B' := _root_.TopCat.pullbackFst (TopCat.cellULiftMap C m j) (𝟙 B) ⁻¹'
      {x | (x : ULift.{u} (Fin m → ℝ)) ∈ sphere 0 1})
    (TopCat.ofHom ⟨fun x ↦ ⟨(x.1.1, p x.1.2), x.2⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (p.hom.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩)
    (fun _ hx ↦ hx)

private lemma cellDiskMap_fst_apply {E B : TopCat.{u}} (p : E ⟶ B) {C : Set B}
    [Topology.CWComplex C] (m : ℕ) (j : cell C m)
    (x : (TopCat.cellDiskPullbackPair p C m j).fst) :
    (TopPair.Hom.fst (cellDiskMap p (C := C) m j) x).1 = (x.1.1, p x.1.2) := by
  let g : (TopCat.cellDiskPullbackPair p C m j).fst ⟶
      (TopCat.cellDiskPullbackPair (𝟙 B) C m j).fst :=
    TopCat.ofHom ⟨fun x ↦ ⟨(x.1.1, p x.1.2), x.2⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (p.hom.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  have h : TopPair.Hom.fst (cellDiskMap p (C := C) m j) = g :=
    TopPair.ofSubsetMap_fst g (fun _ hx ↦ hx)
  exact congrArg Subtype.val (ConcreteCategory.congr_hom h x)

private lemma isIso_singularHomologyMap_of_nat_eq {R : Type u} [Ring R]
    {P Q : TopPair.{u}} (f : P ⟶ Q) {a b : ℕ} (hab : a = b)
    (h : IsIso (TopPair.singularHomologyMap f (ModuleCat.of R R) a)) :
    IsIso (TopPair.singularHomologyMap f (ModuleCat.of R R) b) := by
  subst hab
  exact h

private lemma isIso_singularHomologyMap_cellDiskMap
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    {C : Set B} [Topology.CWComplex C]
    (R : Type u) [Ring R]
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (m : ℕ) (j : cell C m) :
    IsIso (TopPair.singularHomologyMap (cellDiskMap p (C := C) m j) (ModuleCat.of R R) m) := by
  let D := TopCat.of (closedBall (0 : ULift.{u} (Fin m → ℝ)) 1)
  let πE : (TopCat.cellDiskPullbackPair p C m j).fst ⟶ D :=
    _root_.TopCat.pullbackFst (TopCat.cellULiftMap C m j) p
  have hπE : TopCat.serreFibrations πE :=
    TopCat.mem_serreFibrations_pullbackFst hp (TopCat.cellULiftMap C m j)
  have hfib (x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1) :
      PathConnectedSpace (πE.fiber x) := by
    have e := p.fiberPullbackFstIso (TopCat.cellULiftMap C m j) x
    have := hconn (TopCat.cellULiftMap C m j x)
    exact (TopCat.homeoOfIso e.symm).toHomotopyEquiv.pathConnectedSpace
  have hfin : Module.finrank ℝ (ULift.{u} (Fin m → ℝ)) = m := by
    rw [LinearEquiv.finrank_eq (ULift.moduleEquiv (R := ℝ) (M := Fin m → ℝ))]
    exact Module.finrank_fin_fun ℝ
  have hπE_iso : IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (B := πE ⁻¹' {x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1 |
          (x : ULift.{u} (Fin m → ℝ)) ∈ sphere 0 1})
        (B' := {x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1 |
          (x : ULift.{u} (Fin m → ℝ)) ∈ sphere 0 1})
        πE (fun _ he ↦ he))
      (ModuleCat.of R R) m) :=
    isIso_singularHomologyMap_of_nat_eq _ hfin
      (isIso_singularHomologyMap_diskSphere_of_pathConnectedSpace hπE R hfib)
  let πB_iso : TopCat.cellDiskPullbackPair (𝟙 B) C m j ≅
      TopPair.ofSubset (X := D) {x | (x : ULift.{u} (Fin m → ℝ)) ∈ sphere 0 1} :=
    TopPair.ofSubsetIso
      { toFun x := x.1.1
        invFun x := ⟨(x, TopCat.cellULiftMap C m j x), rfl⟩
        left_inv x := Subtype.ext (Prod.ext rfl x.2)
        right_inv _ := rfl
        continuous_toFun := continuous_fst.comp continuous_subtype_val
        continuous_invFun :=
          (continuous_id.prodMk (TopCat.cellULiftMap C m j).hom.continuous).subtype_mk _ }
      (fun _ ↦ Iff.rfl)
  have hπB_fst : TopPair.Hom.fst πB_iso.hom = TopCat.ofHom
      ⟨fun x ↦ x.1.1, continuous_fst.comp continuous_subtype_val⟩ := by
    dsimp only [πB_iso]
    rw [TopPair.ofSubsetIso_hom]
    exact TopPair.ofSubsetMap_fst _ _
  have hfac : cellDiskMap p (C := C) m j ≫ πB_iso.hom =
      TopPair.ofSubsetMap (B := πE ⁻¹' {x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1 |
          (x : ULift.{u} (Fin m → ℝ)) ∈ sphere 0 1})
        (B' := {x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1 |
          (x : ULift.{u} (Fin m → ℝ)) ∈ sphere 0 1})
        πE (fun _ he ↦ he) := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_)
    have h1 : TopPair.Hom.fst (cellDiskMap p (C := C) m j ≫ πB_iso.hom) x =
        (TopPair.Hom.fst (cellDiskMap p (C := C) m j) x).1.1 :=
      (ConcreteCategory.congr_hom hπB_fst _)
    have h2 : (TopPair.Hom.fst (cellDiskMap p (C := C) m j) x).1.1 = x.1.1 :=
      congrArg Prod.fst (cellDiskMap_fst_apply p m j x)
    have h3 : TopPair.Hom.fst
        (TopPair.ofSubsetMap (B := πE ⁻¹' {x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1 |
            (x : ULift.{u} (Fin m → ℝ)) ∈ sphere 0 1})
          (B' := {x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1 |
            (x : ULift.{u} (Fin m → ℝ)) ∈ sphere 0 1})
          πE (fun _ he ↦ he)) x = x.1.1 :=
      TopPair.ofSubsetMap_fst_apply _ _ x
    exact h1.trans (h2.trans h3.symm)
  have hπB_iso : IsIso (TopPair.singularHomologyMap πB_iso.hom (ModuleCat.of R R) m) :=
    isIso_singularHomologyMap_of_iso πB_iso m
  have hcomp : IsIso (TopPair.singularHomologyMap (cellDiskMap p (C := C) m j)
      (ModuleCat.of R R) m ≫
      TopPair.singularHomologyMap πB_iso.hom (ModuleCat.of R R) m) := by
    rw [← TopPair.singularHomologyMap_comp, hfac]
    exact hπE_iso
  exact IsIso.of_isIso_comp_right
    (TopPair.singularHomologyMap (cellDiskMap p (C := C) m j) (ModuleCat.of R R) m)
    (TopPair.singularHomologyMap πB_iso.hom (ModuleCat.of R R) m)

private lemma isIso_singularHomologyMap_preimageSkeletonPair_diag
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    [T2Space B] {C : Set B} [Topology.CWComplex C]
    (R : Type u) [Ring R]
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (m : ℕ) :
    IsIso (TopPair.singularHomologyMap (preimageSkeletonPairMap p (C := C) m)
      (ModuleCat.of R R) m) := by
  have hid : TopCat.serreFibrations (𝟙 B) := mem_serreFibrations_id B
  let cE := TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair C hp R m m
  let cB := TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair C hid R m m
  have hcomm (j : cell C m) :
      TopCat.cellDiskPullbackPairMap p C m j ≫ preimageSkeletonPairMap p (C := C) m =
        cellDiskMap p (C := C) m j ≫ TopCat.cellDiskPullbackPairMap (𝟙 B) C m j := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext ?_)
    have hL : (TopPair.Hom.fst (TopCat.cellDiskPullbackPairMap p C m j ≫
        preimageSkeletonPairMap p (C := C) m) x).1 = p x.1.2 :=
      (preimageSkeletonPairMap_fst_apply p m _).trans
        (congrArg p (TopCat.coe_cellDiskPullbackPairMap_fst_apply m j x))
    have hR : (TopPair.Hom.fst (cellDiskMap p (C := C) m j ≫
        TopCat.cellDiskPullbackPairMap (𝟙 B) C m j) x).1 = p x.1.2 :=
      (TopCat.coe_cellDiskPullbackPairMap_fst_apply m j _).trans
        (congrArg Prod.snd (cellDiskMap_fst_apply p m j x))
    exact hL.trans hR.symm
  let eCoprod : (∐ fun j : cell C m ↦ (TopCat.cellDiskPullbackPair p C m j).singularHomology
        (ModuleCat.of R R) m) ≅
      (∐ fun j : cell C m ↦ (TopCat.cellDiskPullbackPair (𝟙 B) C m j).singularHomology
        (ModuleCat.of R R) m) :=
    Sigma.mapIso fun j ↦
      @asIso _ _ _ _ _ (isIso_singularHomologyMap_cellDiskMap hp R hconn m j)
  let isoE := cE.coconePointUniqueUpToIso (coproductIsCoproduct _)
  let isoB := cB.coconePointUniqueUpToIso (coproductIsCoproduct _)
  have heq : TopPair.singularHomologyMap (preimageSkeletonPairMap p (C := C) m)
      (ModuleCat.of R R) m = isoE.hom ≫ eCoprod.hom ≫ isoB.inv := by
    refine cE.hom_ext fun ⟨j⟩ ↦ ?_
    change (TopCat.cellDiskPullbackPair p C m j).singularHomologyMap
        (TopCat.cellDiskPullbackPairMap p C m j) (ModuleCat.of R R) m ≫ _ =
      (TopCat.cellDiskPullbackPair p C m j).singularHomologyMap
        (TopCat.cellDiskPullbackPairMap p C m j) (ModuleCat.of R R) m ≫ _
    rw [← TopPair.singularHomologyMap_comp, hcomm j, TopPair.singularHomologyMap_comp]
    have hfacE : (TopCat.cellDiskPullbackPair p C m j).singularHomologyMap
        (TopCat.cellDiskPullbackPairMap p C m j) (ModuleCat.of R R) m ≫ isoE.hom =
          Sigma.ι (fun j ↦ (TopCat.cellDiskPullbackPair p C m j).singularHomology
            (ModuleCat.of R R) m) j :=
      cE.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) ⟨j⟩
    have hfacB : Sigma.ι (fun j ↦ (TopCat.cellDiskPullbackPair (𝟙 B) C m j).singularHomology
          (ModuleCat.of R R) m) j ≫ isoB.inv =
        (TopCat.cellDiskPullbackPair (𝟙 B) C m j).singularHomologyMap
          (TopCat.cellDiskPullbackPairMap (𝟙 B) C m j) (ModuleCat.of R R) m :=
      cB.comp_coconePointUniqueUpToIso_inv (coproductIsCoproduct _) ⟨j⟩
    rw [← Category.assoc, hfacE, Sigma.ι_mapIso_hom_assoc, asIso_hom, hfacB]
  rw [heq]
  exact IsIso.comp_isIso

private lemma isZero_sigma_of_forall {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι : Type*} (f : ι → C) [HasCoproduct f] (h : ∀ j, IsZero (f j)) :
    IsZero (∐ f) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun j ↦ (h j).eq_of_src _ _

private lemma isIso_singularHomologyMap_preimageSkeletonPair
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    [T2Space B] {C : Set B} [Topology.CWComplex C]
    (R : Type u) [Ring R]
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (hacyc : ∀ (b : B) (q : ℕ), IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj
      (ModuleCat.of R R)).obj (p.fiber b)))
    (d m : ℕ) :
    IsIso (TopPair.singularHomologyMap (preimageSkeletonPairMap p (C := C) d)
      (ModuleCat.of R R) m) := by
  have hid : TopCat.serreFibrations (𝟙 B) := mem_serreFibrations_id B
  rcases lt_trichotomy m d with hlt | rfl | hgt
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hE : IsZero ((TopCat.preimageSkeletonPair p C (d' + 1)).singularHomology
        (ModuleCat.of R R) m) :=
      TopCat.isZero_singularHomology_preimage_skeletonLT (C := C) hp R
        (i := d') (k := ((d' + 1 + 1 : ℕ) : ℕ∞)) (by norm_cast; omega) (by omega)
    have hB : IsZero ((TopCat.preimageSkeletonPair (𝟙 B) C (d' + 1)).singularHomology
        (ModuleCat.of R R) m) :=
      TopCat.isZero_singularHomology_preimage_skeletonLT (C := C) hid R
        (i := d') (k := ((d' + 1 + 1 : ℕ) : ℕ∞)) (by norm_cast; omega) (by omega)
    exact isIso_of_isZero _ hE hB
  · exact isIso_singularHomologyMap_preimageSkeletonPair_diag hp R hconn m
  · obtain ⟨q, rfl⟩ : ∃ q, m = (q + 1) + d := ⟨m - d - 1, by omega⟩
    have hE : IsZero ((TopCat.preimageSkeletonPair p C d).singularHomology
        (ModuleCat.of R R) ((q + 1) + d)) := by
      refine IsZero.of_iso ?_ (TopCat.preimageSkeletonPairSingularHomologyIsoSigma C hp R d
        (q + 1))
      exact isZero_sigma_of_forall _ fun j ↦ hacyc (map d j 0) q
    have hB : IsZero ((TopCat.preimageSkeletonPair (𝟙 B) C d).singularHomology
        (ModuleCat.of R R) ((q + 1) + d)) := by
      refine IsZero.of_iso ?_ (TopCat.preimageSkeletonPairSingularHomologyIsoSigma C hid R d
        (q + 1))
      refine isZero_sigma_of_forall _ fun j ↦ ?_
      have : Unique (TopCat.of ((𝟙 B) ⁻¹' {map d j 0})) :=
        { default := ⟨map d j 0, rfl⟩
          uniq := fun x ↦ Subtype.ext x.2 }
      exact isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R)
        (TopCat.of ((𝟙 B) ⁻¹' {map d j 0})) (Nat.succ_ne_zero q)
    exact isIso_of_isZero _ hE hB

/-- **Fiber-acyclic Serre fibration comparison over a Hausdorff CW base.** Let `p : E ⟶ B` be a
Serre fibration over a Hausdorff CW complex `B` (`[Topology.CWComplex (Set.univ : Set B)]`), and
let `R` be a ring in the same universe. If every fiber `p.fiber b` is path-connected and has
vanishing positive-degree singular homology with `R`-coefficients, then `p` induces an isomorphism
on `H_n(-; R)` for every `n : ℕ`. -/
theorem isIso_singularHomologyMap_of_serreFibrations_acyclicFiber_cw
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    [T2Space B] [Topology.CWComplex (Set.univ : Set B)]
    (R : Type u) [Ring R]
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (hacyc : ∀ (b : B) (q : ℕ), IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj
      (ModuleCat.of R R)).obj (p.fiber b)))
    (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map p) := by
  let C : Set B := Set.univ
  have hid : TopCat.serreFibrations (𝟙 B) := mem_serreFibrations_id B
  -- Skeletal induction: for all `d` and `m`, `p_skel d` induces an iso on `H_m(-; R)`.
  have hskel : ∀ (d m : ℕ), IsIso (((singularHomologyFunctor (ModuleCat.{u} R) m).obj
      (ModuleCat.of R R)).map (preimageSkeletonMap p (C := C) (d : ℕ∞))) := by
    intro d
    induction d with
    | zero =>
      intro m
      have h0 : (skeletonLT C ((0 : ℕ) : ℕ∞) : Set B) = ∅ := by
        simpa only [Nat.cast_zero] using CWComplex.skeletonLT_zero_eq_empty (C := C)
      have hE_empty : IsEmpty (TopCat.of (p ⁻¹' (skeletonLT C ((0 : ℕ) : ℕ∞) : Set B))) :=
        ⟨fun x ↦ Set.notMem_empty (p x.1) (Set.mem_of_mem_of_subset x.2 h0.subset)⟩
      have hB_empty : IsEmpty (TopCat.of ((𝟙 B) ⁻¹' (skeletonLT C ((0 : ℕ) : ℕ∞) : Set B))) :=
        ⟨fun x ↦ Set.notMem_empty x.1 (Set.mem_of_mem_of_subset x.2 h0.subset)⟩
      have hhomeo : IsHomeomorph (preimageSkeletonMap p (C := C) ((0 : ℕ) : ℕ∞)) :=
        ⟨(preimageSkeletonMap p (C := C) ((0 : ℕ) : ℕ∞)).hom.continuous,
          fun _ _ ↦ by convert isOpen_empty; exact Set.eq_empty_of_isEmpty _,
          ⟨fun x _ ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩⟩
      have : IsIso (preimageSkeletonMap p (C := C) ((0 : ℕ) : ℕ∞)) :=
        (TopCat.isIso_iff_isHomeomorph _).2 hhomeo
      infer_instance
    | succ d ih =>
      intro m
      let φ := SSetPair.chainComplexShortComplexMap
        (TopPair.toSSetPair.map (preimageSkeletonPairMap p (C := C) d)) (ModuleCat.of R R)
      have hS₁ := (TopCat.preimageSkeletonPair p C d).shortExact_singularChainComplexShortComplex
        (ModuleCat.of R R)
      have hS₂ :=
        (TopCat.preimageSkeletonPair (𝟙 B) C d).shortExact_singularChainComplexShortComplex
          (ModuleCat.of R R)
      have hτ₁ : ∀ j : ℕ, IsIso (HomologicalComplex.homologyMap φ.τ₁ j) := fun j ↦ by
        rw [SSetPair.chainComplexShortComplexMap_τ₁, TopPair.toSSetPair_map_left]
        have hsnd : TopPair.Hom.snd (preimageSkeletonPairMap p (C := C) d) =
            preimageSkeletonMap p (C := C) (d : ℕ∞) := by
          ext x
          exact Subtype.ext (TopPair.ofInclusionMap_snd_apply _ _ x)
        rw [hsnd]
        exact ih j
      have hτ₃ : ∀ j : ℕ, IsIso (HomologicalComplex.homologyMap φ.τ₃ j) := fun j ↦ by
        rw [SSetPair.chainComplexShortComplexMap_τ₃]
        exact isIso_singularHomologyMap_preimageSkeletonPair hp R hconn hacyc d j
      have hτ₂ := HomologicalComplex.HomologySequence.isIso_homologyMap_τ₂ φ hS₁ hS₂ m
        (fun i _ ↦ have := hτ₃ i; inferInstance)
        (hτ₁ m) (hτ₃ m)
        (fun k _ ↦ have := hτ₁ k; inferInstance)
      rw [SSetPair.chainComplexShortComplexMap_τ₂, TopPair.toSSetPair_map_right] at hτ₂
      have hfst : TopPair.Hom.fst (preimageSkeletonPairMap p (C := C) d) =
          preimageSkeletonMap p (C := C) ((d + 1 : ℕ) : ℕ∞) := by
        ext x
        exact TopPair.ofInclusionMap_fst_apply _ _ x
      rw [hfst] at hτ₂
      exact hτ₂
  -- Compare `(n + 1)`-skeleton `skeletonLT C (n + 2)` with `skeletonLT C ⊤ = univ`.
  have hle_top : ((n + 1 : ℕ) + 1 : ℕ∞) ≤ ⊤ := le_top
  let ιE : TopCat.of (p ⁻¹' (skeletonLT C ((n + 2 : ℕ) : ℕ∞) : Set B)) ⟶
      TopCat.of (p ⁻¹' (skeletonLT C ⊤ : Set B)) :=
    TopCat.ofHom (ContinuousMap.inclusion
      (preimage_mono (f := p) (skeletonLT_mono (C := C) hle_top)))
  let ιB : TopCat.of ((𝟙 B) ⁻¹' (skeletonLT C ((n + 2 : ℕ) : ℕ∞) : Set B)) ⟶
      TopCat.of ((𝟙 B) ⁻¹' (skeletonLT C ⊤ : Set B)) :=
    TopCat.ofHom (ContinuousMap.inclusion
      (preimage_mono (f := 𝟙 B) (skeletonLT_mono (C := C) hle_top)))
  let hE_pair := TopPair.ofInclusion (X := E)
    (preimage_mono (f := p) (skeletonLT_mono (C := C) hle_top))
  let hB_pair := TopPair.ofInclusion (X := B)
    (preimage_mono (f := 𝟙 B) (skeletonLT_mono (C := C) hle_top))
  have hE_iso : IsIso (SSet.homologyMap (TopCat.toSSet.map ιE) (ModuleCat.of R R) n) :=
    TopPair.isIso_homologyMap_map_of_isZero hE_pair (ModuleCat.of R R)
      (TopCat.isZero_singularHomology_preimage_skeletonLT (C := C) hp R
        (i := n + 1) (k := ⊤) le_top le_rfl)
      (TopCat.isZero_singularHomology_preimage_skeletonLT (C := C) hp R
        (i := n + 1) (k := ⊤) le_top (Nat.le_succ n))
  have hB_iso : IsIso (SSet.homologyMap (TopCat.toSSet.map ιB) (ModuleCat.of R R) n) :=
    TopPair.isIso_homologyMap_map_of_isZero hB_pair (ModuleCat.of R R)
      (TopCat.isZero_singularHomology_preimage_skeletonLT (C := C) hid R
        (i := n + 1) (k := ⊤) le_top le_rfl)
      (TopCat.isZero_singularHomology_preimage_skeletonLT (C := C) hid R
        (i := n + 1) (k := ⊤) le_top (Nat.le_succ n))
  have htop : (skeletonLT C ⊤ : Set B) = Set.univ := by simp [C]
  let eE : TopCat.of (p ⁻¹' (skeletonLT C ⊤ : Set B)) ≅ E :=
    TopCat.isoOfHomeo
      { toFun x := x.1
        invFun x := ⟨x, by rw [htop]; trivial⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk fun _ ↦ by rw [htop]; trivial }
  let eB : TopCat.of ((𝟙 B) ⁻¹' (skeletonLT C ⊤ : Set B)) ≅ B :=
    TopCat.isoOfHomeo
      { toFun x := x.1
        invFun x := ⟨x, by rw [htop]; trivial⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk fun _ ↦ by rw [htop]; trivial }
  have hsq : ιE ≫ eE.hom ≫ p =
      preimageSkeletonMap p (C := C) ((n + 2 : ℕ) : ℕ∞) ≫ ιB ≫ eB.hom := by
    ext x; rfl
  let F := (singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)
  have hE_map_iso : IsIso (F.map ιE) := hE_iso
  have hB_map_iso : IsIso (F.map ιB) := hB_iso
  have hskel_iso : IsIso (F.map (preimageSkeletonMap p (C := C) ((n + 2 : ℕ) : ℕ∞))) :=
    hskel (n + 2) n
  have hcomp : IsIso (F.map ιE ≫ F.map eE.hom ≫ F.map p) := by
    rw [← F.map_comp, ← F.map_comp, hsq, F.map_comp, F.map_comp]
    exact IsIso.comp_isIso
  have hcomp2 : IsIso (F.map eE.hom ≫ F.map p) :=
    IsIso.of_isIso_comp_left (F.map ιE) (F.map eE.hom ≫ F.map p)
  exact IsIso.of_isIso_comp_left (F.map eE.hom) (F.map p)

/-- **Fiber-acyclic Serre fibration comparison over an arbitrary path-connected base.** Let
`p : E ⟶ B` be a Serre fibration over a path-connected space `B` and `R` be a ring in the same
universe. If every fiber `p.fiber b` is path-connected and has vanishing positive-degree singular
homology with `R`-coefficients, then `p` induces an isomorphism on `H_n(-; R)` for every `n : ℕ`. -/
theorem isIso_singularHomologyMap_of_serreFibrations_acyclicFiber
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    [PathConnectedSpace B]
    (R : Type u) [Ring R]
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (hacyc : ∀ (b : B) (q : ℕ), IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj
      (ModuleCat.of R R)).obj (p.fiber b)))
    (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map p) := by
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  let B' := cwApproximation B b₀
  let g : B' ⟶ B := cwApproximationMap B b₀
  have hg : g.hom.IsWeakHomotopyEquivalence := isWeakHomotopyEquivalence_cwApproximationMap B b₀
  let p' := TopCat.pullbackFst g p
  let f := TopCat.pullbackSnd g p
  have hp' : TopCat.serreFibrations p' := TopCat.mem_serreFibrations_pullbackFst hp g
  have hf : f.hom.IsWeakHomotopyEquivalence := TopCat.isWeakHomotopyEquivalence_pullbackSnd hp hg
  let : Topology.CWComplex (Set.univ : Set B') := (cwApproximationCWComplex B b₀).toCWComplex
  have hconn' : ∀ b' : B', PathConnectedSpace (p'.fiber b') := fun b' ↦ by
    have := hconn (g b')
    exact (TopCat.homeoOfIso (p.fiberPullbackFstIso g b').symm).toHomotopyEquiv.pathConnectedSpace
  have hacyc' : ∀ (b' : B') (q : ℕ),
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj
        (ModuleCat.of R R)).obj (p'.fiber b')) := fun b' q ↦
    (hacyc (g b') q).of_iso
      (((singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj (ModuleCat.of R R)).mapIso
        (p.fiberPullbackFstIso g b'))
  have hp'_iso : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map p') :=
    isIso_singularHomologyMap_of_serreFibrations_acyclicFiber_cw hp' R hconn' hacyc' n
  have hg_iso : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map g) :=
    hg.isIso_singularHomologyMap (ModuleCat.of R R) n
  have hf_iso : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map f) :=
    hf.isIso_singularHomologyMap (ModuleCat.of R R) n
  have hsq : f ≫ p = p' ≫ g := by
    ext x
    exact x.2.symm
  let F := (singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)
  have hcomp : IsIso (F.map f ≫ F.map p) := by
    rw [← F.map_comp, hsq, F.map_comp]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left (F.map f) (F.map p)

/-- Over a division ring `k` (in particular `ℚ`), a Serre fibration over a path-connected base
whose fibers are path-connected and `k`-acyclic in positive degrees is a `k`-homology
equivalence. -/
theorem isFieldHomologyEquiv_of_serreFibrations_acyclicFiber
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    [PathConnectedSpace B]
    (k : Type u) [DivisionRing k]
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (hacyc : ∀ (b : B) (q : ℕ), IsZero (((singularHomologyFunctor (ModuleCat.{u} k) (q + 1)).obj
      (ModuleCat.of k k)).obj (p.fiber b))) :
    p.hom.IsFieldHomologyEquiv k := fun n ↦
  isIso_singularHomologyMap_of_serreFibrations_acyclicFiber hp k hconn hacyc n

end FiberAcyclicSerreFibration

/-! ### Part 2: Rational Acyclicity of Torsion Eilenberg--Mac Lane Spaces -/

section TorsionEilenbergMacLane

private lemma isZero_singularHomology_of_weakEquiv_left
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (k : Type) [Ring k] (n : ℕ)
    (hX : IsZero (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of X))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of Y)) := by
  have := hf.isIso_singularHomologyMap (ModuleCat.of k k) n
  exact hX.of_iso (@asIso _ _ _ _ _ this).symm

private def weakEquivHomotopyGroupMulEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (n : ℕ) [NeZero n] {x : X} {y : Y} (hxy : f x = y) :
    π_ n X x ≃* π_ n Y y := by
  subst hxy
  exact MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin n) f rfl) (hf.bijective n x)

private lemma isEilenbergMacLaneSpaceOne_cwApproximation
    {G : Type} [Group G] {X : Type} [TopologicalSpace X] {x : X}
    (hEM : IsEilenbergMacLaneSpaceOne G X x) :
    IsEilenbergMacLaneSpaceOne G (cwApproximation (TopCat.of X) x)
      (cwApproximationBasepoint (TopCat.of X) x) := by
  have := hEM.isAspherical.pathConnectedSpace
  have hg := isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of X) x
  have hbase : (cwApproximationMap (TopCat.of X) x).hom
      (cwApproximationBasepoint (TopCat.of X) x) = x :=
    cwApproximationMap_cwApproximationBasepoint (TopCat.of X) x
  obtain ⟨eG⟩ := hEM.nonempty_fundamentalGroupMulEquiv
  refine IsEilenbergMacLaneSpaceOne.mk (IsAspherical.mk inferInstance fun n ↦ ?_) ?_
  · have := hEM.isAspherical.subsingleton_homotopyGroup n
    exact (weakEquivHomotopyGroupMulEquiv hg (n + 2) hbase).toEquiv.subsingleton_congr.2
      inferInstance
  · have hbij1 := hg.mapOfEq_bijective hbase
    exact ⟨(MulEquiv.ofBijective (FundamentalGroup.mapOfEq
      (cwApproximationMap (TopCat.of X) x).hom hbase) hbij1).trans eG⟩

/-- **Rational acyclicity of $K(G, 1)$ for locally finite groups.** If $(X, x)$ is an
Eilenberg--Mac Lane space of type $K(G, 1)$ where $G$ is locally finite (in particular finite, or
any torsion abelian group), then $H_{q+1}(X; \mathbb{Q}) = 0$ for every $q \in \mathbb{N}$. No CW
or Hausdorff assumption on $X$ is required. -/
theorem isZero_singularHomology_rat_of_isEilenbergMacLaneSpaceOne_torsion
    {G : Type} [Group G] [Group.IsLocallyFinite G]
    {X : Type} [TopologicalSpace X] {x : X}
    (hEM : IsEilenbergMacLaneSpaceOne G X x) (q : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of X)) := by
  have := hEM.isAspherical.pathConnectedSpace
  let Y := cwApproximation (TopCat.of X) x
  let g := cwApproximationMap (TopCat.of X) x
  have hg : g.hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of X) x
  have hY_EM : IsEilenbergMacLaneSpaceOne G Y (cwApproximationBasepoint (TopCat.of X) x) :=
    isEilenbergMacLaneSpaceOne_cwApproximation hEM
  obtain ⟨eG⟩ := hY_EM.nonempty_fundamentalGroupMulEquiv
  obtain ⟨e, -, -⟩ := hY_EM.isAspherical.exists_homotopyEquiv_classifyingSpace eG
  have hunit : ∀ a : G, IsUnit (orderOf a : ℚ) := fun a ↦
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (orderOf_pos_iff.mpr
      (Group.IsLocallyFinite.isMulTorsion a)).ne')
  have hsub : Subsingleton (((singularChains ℚ).obj
      (TopCat.of (classifyingSpace G))).homology (q + 1)) :=
    subsingleton_classifyingSpace_singularHomology_of_forall_isUnit_orderOf ℚ hunit q
  have hBG : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (classifyingSpace G))) :=
    ModuleCat.isZero_iff_subsingleton.2 hsub
  have hY_zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj Y) :=
    hBG.of_iso (e.singularHomologyIso (ModuleCat.of ℚ ℚ) (q + 1))
  exact isZero_singularHomology_of_weakEquiv_left hg ℚ (q + 1) hY_zero

/-- **Rational acyclicity of torsion Eilenberg--Mac Lane spaces $K(G, n + 1)$.** For any $n \in
\mathbb{N}$ and any torsion commutative group $G$, every Eilenberg--Mac Lane space $(X, x)$ of type
$K(G, n + 1)$ has vanishing positive-degree rational singular homology $H_{q+1}(X; \mathbb{Q}) = 0$.
-/
theorem isZero_singularHomology_rat_of_isEilenbergMacLaneSpace_torsion
    {G : Type} [CommGroup G] (htors : ∀ g : G, IsOfFinOrder g) :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] {x : X},
      IsEilenbergMacLaneSpace G (n + 1) X x →
      ∀ q : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))
  | 0, X, _, x, hEM, q => by
    have : Group.IsLocallyFinite G := Group.isLocallyFinite_iff_isMulTorsion.2 htors
    exact isZero_singularHomology_rat_of_isEilenbergMacLaneSpaceOne_torsion
      (isEilenbergMacLaneSpace_one_iff.1 hEM) q
  | n + 1, X, _, x, hEM, q => by
    have := hEM.pathConnectedSpace
    let p : TopCat.of (MappingPathFiber (ContinuousMap.id X) x) ⟶ TopCat.of X :=
      TopCat.ofHom (MappingPathFiber.proj (ContinuousMap.id X) x)
    have hp : TopCat.serreFibrations p :=
      (MappingPathFiber.isHurewiczFibration_proj.{0} (ContinuousMap.id X) x).mem_serreFibrations
    have hloop : IsEilenbergMacLaneSpace G (n + 1) (Ω X x) (Path.refl x) := hEM.loopSpace
    have hfibEquiv : ∀ b : X, Nonempty (ContinuousMap.HomotopyEquiv (p.fiber b) (Ω X x)) := fun b ↦
      ⟨MappingPathFiber.projFiberHomotopyEquivLoopSpace (ContinuousMap.id X) x b
        (PathConnectedSpace.somePath b x)⟩
    have hconn : ∀ b : TopCat.of X, PathConnectedSpace (p.fiber b) := fun b ↦ by
      obtain ⟨e⟩ := hfibEquiv b
      have := hloop.pathConnectedSpace
      exact e.symm.pathConnectedSpace
    have hacyc : ∀ (b : TopCat.of X) (r : ℕ),
        IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (r + 1)).obj
          (ModuleCat.of ℚ ℚ)).obj (p.fiber b)) := fun b r ↦ by
      obtain ⟨e⟩ := hfibEquiv b
      have hΩ := isZero_singularHomology_rat_of_isEilenbergMacLaneSpace_torsion htors n hloop r
      exact hΩ.of_iso (e.singularHomologyIso (ModuleCat.of ℚ ℚ) (r + 1))
    have hiso := isIso_singularHomologyMap_of_serreFibrations_acyclicFiber hp ℚ hconn hacyc (q + 1)
    have hP : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (MappingPathFiber (ContinuousMap.id X) x))) :=
      isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℚ ℚ) _ (Nat.succ_ne_zero q)
    exact hP.of_iso (@asIso _ _ _ _ _ hiso).symm

end TorsionEilenbergMacLane

/-! ### Part 3: Mod-Torsion Rational Hurewicz and Rational Whitehead--Serre Point Theorem -/

section WhiteheadSerre

private lemma subsingleton_ratTensor_additive_iff_isOfFinOrder
    {G : Type*} [CommGroup G] :
    Subsingleton (ℚ ⊗[ℤ] Additive G) ↔ ∀ g : G, IsOfFinOrder g := by
  rw [← isAddTorsion_iff_subsingleton_rat_tensorProduct]
  constructor
  · intro h g
    exact isOfFinAddOrder_ofMul_iff.1 (h (Additive.ofMul g))
  · intro h a
    obtain ⟨g, rfl⟩ := Additive.ofMul.surjective a
    exact isOfFinAddOrder_ofMul_iff.2 (h g)

private lemma isOfFinOrder_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {g : G} (h : IsOfFinOrder (e g)) : IsOfFinOrder g := by
  rw [isOfFinOrder_iff_pow_eq_one] at h ⊢
  obtain ⟨k, hk, hpow⟩ := h
  refine ⟨k, hk, e.injective ?_⟩
  rw [map_pow, map_one, hpow]

private lemma forall_isOfFinOrder_of_nat_eq {X : Type} [TopologicalSpace X] {x : X}
    {a b : ℕ} (hab : a = b) (h : ∀ g : π_ (a + 2) X x, IsOfFinOrder g) :
    ∀ g : π_ (b + 2) X x, IsOfFinOrder g := by
  subst hab
  exact h

private def linearEquiv_of_nat_eq {X : Type} [TopologicalSpace X] {x : X}
    {a b : ℕ} (hab : a = b)
    (e : (ℚ ⊗[ℤ] Additive (π_ (a + 2) X x)) ≃ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (a + 2)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X))) :
    (ℚ ⊗[ℤ] Additive (π_ (b + 2) X x)) ≃ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (b + 2)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)) := by
  subst hab
  exact e

/-- If `X` is a Hausdorff `(m + 1)`-connected space whose `(m + 2)`-th homotopy group is torsion,
then the `(m + 2)`-connected cover projection `X⟨m + 2⟩ → X` is a rational homology equivalence. -/
theorem nConnectedCoverProj_isFieldHomologyEquiv_rat_of_isOfFinOrder
    {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] (x : X) (m : ℕ)
    (hconn : ∀ k, 1 ≤ k → k ≤ m + 1 → Subsingleton (π_ k X x))
    (htors : ∀ g : π_ (m + 2) X x, IsOfFinOrder g) :
    (nConnectedCoverProj (m + 2) (TopCat.of X) x).hom.IsFieldHomologyEquiv ℚ := by
  have hp_hur : IsHurewiczFibration.{0} (nConnectedCoverProj (m + 2) (TopCat.of X) x).hom :=
    isHurewiczFibration_nConnectedCoverProj (m + 2) (TopCat.of X) x
  have hp_serre : TopCat.serreFibrations (nConnectedCoverProj (m + 2) (TopCat.of X) x) :=
    serreFibrations_nConnectedCoverProj (m + 2) (TopCat.of X) x
  obtain ⟨_, hEM_x⟩ :=
    isEilenbergMacLaneSpace_fiber_nConnectedCoverProj (TopCat.of X) x m
      (fun k hk0 hlt ↦ hconn k (Nat.pos_of_ne_zero hk0) (by omega)) x
  have hfibEquiv : ∀ b : TopCat.of X,
      Nonempty (ContinuousMap.HomotopyEquiv
        ((nConnectedCoverProj (m + 2) (TopCat.of X) x).fiber b)
        ((nConnectedCoverProj (m + 2) (TopCat.of X) x).fiber x)) := fun b ↦ by
    let α : Path b x := PathConnectedSpace.somePath b x
    let e := PathPullback.fiberHomotopyEquiv (α := α.toContinuousMap) hp_hur 0 1
    have h0 : α.toContinuousMap 0 = b := α.source
    have h1 : α.toContinuousMap 1 = x := α.target
    exact ⟨(Homeomorph.setCongr (by rw [h0])).toHomotopyEquiv.trans
      (e.trans (Homeomorph.setCongr (by rw [h1])).symm.toHomotopyEquiv)⟩
  have hconn_fib : ∀ b : TopCat.of X,
      PathConnectedSpace ((nConnectedCoverProj (m + 2) (TopCat.of X) x).fiber b) := fun b ↦ by
    obtain ⟨e⟩ := hfibEquiv b
    have := hEM_x.pathConnectedSpace
    exact e.symm.pathConnectedSpace
  have hacyc_fib : ∀ (b : TopCat.of X) (q : ℕ),
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj ((nConnectedCoverProj (m + 2) (TopCat.of X) x).fiber b)) :=
    fun b q ↦ by
      obtain ⟨e⟩ := hfibEquiv b
      have hx := isZero_singularHomology_rat_of_isEilenbergMacLaneSpace_torsion htors m hEM_x q
      exact hx.of_iso (e.singularHomologyIso (ModuleCat.of ℚ ℚ) (q + 1))
  exact isFieldHomologyEquiv_of_serreFibrations_acyclicFiber hp_serre ℚ hconn_fib hacyc_fib

private lemma isZero_singularHomology_rat_of_connected
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {n : ℕ}
    (hX : ∀ k, 1 ≤ k → k ≤ n + 1 → Subsingleton (π_ k X x))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of X)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rcases r with _ | r
  · have h1 : Subsingleton (π_ 1 X x) := hX 1 le_rfl (by omega)
    have hfg : Subsingleton (FundamentalGroup X x) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton_congr.1 h1
    have hab : Subsingleton (Additive (Group.Abelianization (FundamentalGroup X x))) := by
      refine Additive.toMul.subsingleton_congr.mpr ⟨fun a b ↦ ?_⟩
      obtain ⟨g, hg⟩ := Group.Abelianization.exists_eq_ofMul_of (Additive.ofMul a)
      obtain ⟨h, hh⟩ := Group.Abelianization.exists_eq_ofMul_of (Additive.ofMul b)
      exact (congrArg Additive.toMul hg).trans
        ((congrArg Group.Abelianization.of (Subsingleton.elim g h)).trans
          (congrArg Additive.toMul hh).symm)
    have : Subsingleton (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) :=
      inferInstance
    exact ModuleCat.isZero_iff_subsingleton.2
      (HurewiczOne.rationalHurewiczOneEquiv X x).symm.toEquiv.subsingleton
  · have hlt : ∀ j < r + 2, Subsingleton (HomotopyGroup (Fin j) X x) := fun j hj ↦ by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
      · exact hX j (Nat.pos_of_ne_zero hj0) (by omega)
    have hsub_pi : Subsingleton (π_ (r + 2) X x) := hX (r + 2) (by omega) (by omega)
    have : Subsingleton (Additive (π_ (r + 2) X x)) :=
      Additive.toMul.subsingleton_congr.2 hsub_pi
    have : Subsingleton (ℚ ⊗[ℤ] Additive (π_ (r + 2) X x)) := inferInstance
    exact ModuleCat.isZero_iff_subsingleton.2
      (HomotopyGroup.rationalHurewiczEquiv hlt).symm.toEquiv.subsingleton

private theorem modTorsion_rationalHurewicz_climb
    : ∀ (s r : ℕ) {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] (x : X),
      (∀ k, 1 ≤ k → k ≤ r + 1 → Subsingleton (π_ k X x)) →
      (∀ m < s, ∀ g : π_ (r + m + 2) X x, IsOfFinOrder g) →
      (∀ k, 1 ≤ k → k < r + s + 2 →
        IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of X))) ∧
      Nonempty ((ℚ ⊗[ℤ] Additive (π_ (r + s + 2) X x)) ≃ₗ[ℚ]
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) (r + s + 2)).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of X)))
  | 0, r, X, _, _, _, x, hconn, _ => by
    refine ⟨fun k hk1 hlt ↦ isZero_singularHomology_rat_of_connected hconn hk1 (by omega), ?_⟩
    have hlt : ∀ j < r + 2, Subsingleton (HomotopyGroup (Fin j) X x) := fun j hj ↦ by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
      · exact hconn j (Nat.pos_of_ne_zero hj0) (by omega)
    exact ⟨HomotopyGroup.rationalHurewiczEquiv hlt⟩
  | s + 1, r, X, _, _, _, x, hconn, htors => by
    have htors0 : ∀ g : π_ (r + 2) X x, IsOfFinOrder g := by
      simpa using htors 0 (Nat.zero_lt_succ s)
    have hp_eq : (nConnectedCoverProj (r + 2) (TopCat.of X) x).hom.IsFieldHomologyEquiv ℚ :=
      nConnectedCoverProj_isFieldHomologyEquiv_rat_of_isOfFinOrder x r hconn htors0
    have hY_t2 : T2Space (nConnectedCover (r + 2) (TopCat.of X) x) := inferInstance
    have hY_pc : PathConnectedSpace (nConnectedCover (r + 2) (TopCat.of X) x) :=
      pathConnectedSpace_nConnectedCover (r + 2) (TopCat.of X) x
    have hY_conn : ∀ k, 1 ≤ k → k ≤ (r + 1) + 1 →
        Subsingleton (π_ k (nConnectedCover (r + 2) (TopCat.of X) x)
          (nConnectedCoverBasepoint (r + 2) (TopCat.of X) x)) := fun k hk1 hk2 ↦
      subsingleton_homotopyGroup_nConnectedCover (r + 2) (TopCat.of X) x
        (by omega) (by omega)
    have hY_tors : ∀ m < s, ∀ g : π_ ((r + 1) + m + 2)
        (nConnectedCover (r + 2) (TopCat.of X) x)
        (nConnectedCoverBasepoint (r + 2) (TopCat.of X) x), IsOfFinOrder g := fun m hm g ↦ by
      have hgt : r + 2 < (r + 1) + m + 2 := by omega
      let e := nConnectedCoverHomotopyGroupMulEquiv (r + 2) (TopCat.of X) x
        ((r + 1) + m + 2) hgt
      have hstep : ∀ g' : π_ ((r + 1) + m + 2) X x, IsOfFinOrder g' :=
        forall_isOfFinOrder_of_nat_eq (by omega : r + (m + 1) = (r + 1) + m)
          (htors (m + 1) (by omega))
      exact isOfFinOrder_of_mulEquiv e (hstep (e g))
    obtain ⟨hvan, ⟨eH⟩⟩ := modTorsion_rationalHurewicz_climb s (r + 1)
      (nConnectedCoverBasepoint (r + 2) (TopCat.of X) x) hY_conn hY_tors
    refine ⟨fun k hk1 hlt ↦ ?_, ?_⟩
    · have hYk := hvan k hk1 (by omega)
      exact ModuleCat.isZero_iff_subsingleton.2
        ((hp_eq.singularHomologyLinearEquiv k).symm.toEquiv.subsingleton_congr.2
          (ModuleCat.isZero_iff_subsingleton.1 hYk))
    · have hgt : r + 2 < r + (s + 1) + 2 := by omega
      let ePi := nConnectedCoverHomotopyGroupMulEquiv (r + 2) (TopCat.of X) x
        (r + (s + 1) + 2) hgt
      let eH' := linearEquiv_of_nat_eq (by omega : (r + 1) + s = r + (s + 1)) eH
      exact ⟨ePi.symm.toAdditive.ratTensorEquiv.trans
        (eH'.trans (hp_eq.singularHomologyLinearEquiv (r + (s + 1) + 2)))⟩

/-- **Mod-torsion rational Hurewicz theorem and rational homology vanishing.** Let `X` be a simply
connected space with basepoint `x : X` and `n : ℕ`. If `π_{m+2}(X, x)` is a torsion group for every
`m < n`, then:
1. `H_k(X; ℚ) = 0` for all `1 ≤ k < n + 2`;
2. there is a `ℚ`-linear isomorphism `ℚ ⊗[ℤ] π_{n+2}(X, x) ≃ₗ[ℚ] H_{n+2}(X; ℚ)`. -/
theorem modTorsion_rationalHurewicz_and_vanishing
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) (n : ℕ)
    (htors : ∀ m < n, ∀ g : π_ (m + 2) X x, IsOfFinOrder g) :
    (∀ k, 1 ≤ k → k < n + 2 →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X))) ∧
    Nonempty ((ℚ ⊗[ℤ] Additive (π_ (n + 2) X x)) ≃ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 2)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X))) := by
  let Y := cwApproximation (TopCat.of X) x
  let y : Y := cwApproximationBasepoint (TopCat.of X) x
  let g := cwApproximationMap (TopCat.of X) x
  have hg : g.hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of X) x
  have hbase : g.hom y = x := cwApproximationMap_cwApproximationBasepoint (TopCat.of X) x
  have hY1 : ∀ k, 1 ≤ k → k ≤ 0 + 1 → Subsingleton (π_ k Y y) := fun k hk1 hk2 ↦ by
    obtain rfl : k = 1 := by omega
    have hX1 : Subsingleton (π_ 1 X x) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton_congr.2 inferInstance
    exact (weakEquivHomotopyGroupMulEquiv hg 1 hbase).toEquiv.subsingleton_congr.2 hX1
  have hYtors : ∀ m < n, ∀ a : π_ (0 + m + 2) Y y, IsOfFinOrder a := fun m hm a ↦ by
    let e : π_ (0 + m + 2) Y y ≃* π_ (0 + m + 2) X x :=
      weakEquivHomotopyGroupMulEquiv hg (0 + m + 2) hbase
    have hstep : ∀ b : π_ (0 + m + 2) X x, IsOfFinOrder b :=
      forall_isOfFinOrder_of_nat_eq (by omega : m = 0 + m) (htors m hm)
    exact isOfFinOrder_of_mulEquiv e (hstep (e a))
  obtain ⟨hvan, ⟨eH⟩⟩ := modTorsion_rationalHurewicz_climb n 0 y hY1 hYtors
  have hg_rat : g.hom.IsFieldHomologyEquiv ℚ := hg.isFieldHomologyEquiv ℚ
  refine ⟨fun k hk1 hlt ↦
      isZero_singularHomology_of_weakEquiv_left hg ℚ k (hvan k hk1 (by omega)), ?_⟩
  let ePi : π_ (n + 2) Y y ≃* π_ (n + 2) X x :=
    weakEquivHomotopyGroupMulEquiv hg (n + 2) hbase
  let eH' := linearEquiv_of_nat_eq (by omega : 0 + n = n) eH
  exact ⟨ePi.symm.toAdditive.ratTensorEquiv.trans
    (eH'.trans (hg_rat.singularHomologyLinearEquiv (n + 2)))⟩

/-- **Rational Whitehead--Serre point theorem (rationalized homotopy form).** A simply connected
space `X` has vanishing positive-degree rational homology if and only if all of its higher
rationalized homotopy groups `ℚ ⊗[ℤ] π_{m+2}(X, x)` are trivial. -/
theorem simplyConnected_ratHomology_zero_iff_ratHomotopy_zero
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) :
    (∀ k : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) ↔
    (∀ m : ℕ, Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) := by
  constructor
  · intro hH
    by_contra h
    push Not at h
    classical
    let m₀ := Nat.find h
    have hm₀ : Nontrivial (ℚ ⊗[ℤ] Additive (π_ (m₀ + 2) X x)) := Nat.find_spec h
    have hlt : ∀ m < m₀, ∀ g : π_ (m + 2) X x, IsOfFinOrder g := fun m hm ↦
      subsingleton_ratTensor_additive_iff_isOfFinOrder.1
        (not_nontrivial_iff_subsingleton.1 (Nat.find_min h hm))
    obtain ⟨-, ⟨e⟩⟩ := modTorsion_rationalHurewicz_and_vanishing x m₀ hlt
    have hsubH : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) (m₀ + 2)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :=
      ModuleCat.isZero_iff_subsingleton.1 (hH (m₀ + 1))
    exact not_subsingleton_iff_nontrivial.2 hm₀ e.toEquiv.subsingleton
  · intro hPi k
    have htors : ∀ m, ∀ g : π_ (m + 2) X x, IsOfFinOrder g := fun m ↦
      subsingleton_ratTensor_additive_iff_isOfFinOrder.1 (hPi m)
    exact (modTorsion_rationalHurewicz_and_vanishing x k (fun m _ ↦ htors m)).1
      (k + 1) (Nat.succ_pos k) (Nat.lt_succ_self (k + 1))

/-- **Rational Whitehead--Serre point theorem (torsion homotopy form).** A simply connected space
`X` has vanishing positive-degree rational homology if and only if every higher homotopy group
`π_{m+2}(X, x)` is a torsion group. -/
theorem simplyConnected_ratHomology_zero_iff_isOfFinOrder
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) :
    (∀ k : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) ↔
    (∀ m : ℕ, ∀ g : π_ (m + 2) X x, IsOfFinOrder g) :=
  (simplyConnected_ratHomology_zero_iff_ratHomotopy_zero x).trans <|
    forall_congr' fun _ ↦ subsingleton_ratTensor_additive_iff_isOfFinOrder

/-- For a simply connected space `X` with degreewise finite-dimensional rational homology and
homotopy groups, all positive-degree rational Betti numbers vanish if and only if all homotopical
Betti numbers vanish. -/
theorem simplyConnected_bettiNumber_rat_zero_iff_homotopicalBettiNumber_zero
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hHfin : ∀ n : ℕ, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)))
    (hPifin : ∀ (x : X) (m : ℕ), Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) :
    (∀ k : ℕ, bettiNumber ℚ X (k + 1) = 0) ↔ (∀ n : ℕ, homotopicalBettiNumber X n = 0) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hH_iff : (∀ k : ℕ, bettiNumber ℚ X (k + 1) = 0) ↔
      (∀ k : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) :=
    forall_congr' fun k ↦ by
      have := hHfin (k + 1)
      rw [bettiNumber_def, Module.finrank_zero_iff, ModuleCat.isZero_iff_subsingleton]
  have hPi_iff : (∀ n : ℕ, homotopicalBettiNumber X n = 0) ↔
      (∀ m : ℕ, Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) := by
    constructor
    · intro h m
      have := hPifin x m
      have hm := h (m + 2)
      rw [homotopicalBettiNumber_add_two_eq_finrank x m, Module.finrank_zero_iff] at hm
      exact hm
    · intro h n
      match n with
      | 0 => exact homotopicalBettiNumber_zero X
      | 1 => exact homotopicalBettiNumber_one_eq_zero_of_simplyConnectedSpace X
      | m + 2 =>
        have := h m
        rw [homotopicalBettiNumber_add_two_eq_finrank x m]
        exact Module.finrank_zero_of_subsingleton
  exact hH_iff.trans ((simplyConnected_ratHomology_zero_iff_ratHomotopy_zero x).trans hPi_iff.symm)

/-- **Rational Whitehead--Serre total Betti characterization.** For a simply connected rationally
elliptic space `X`, `totalRationalBetti X = 1` if and only if `totalHomotopicalBetti X = 0`. -/
theorem simplyConnected_totalRationalBetti_eq_one_iff_totalHomotopicalBetti_eq_zero
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (hX : IsRationallyElliptic X) :
    totalRationalBetti X = 1 ↔ totalHomotopicalBetti X = 0 := by
  rw [totalRationalBetti_eq_one_iff hX.hasFiniteRationalHomology,
    totalHomotopicalBetti_eq_zero_iff hX.hasFiniteRationalHomotopy]
  have h1 : (∀ n ≥ 1, bettiNumber ℚ X n = 0) ↔ (∀ k : ℕ, bettiNumber ℚ X (k + 1) = 0) :=
    ⟨fun h k ↦ h (k + 1) (Nat.succ_pos k), fun h n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact h k⟩
  exact h1.trans (simplyConnected_bettiNumber_rat_zero_iff_homotopicalBettiNumber_zero
    hX.hasFiniteRationalHomology.finite fun x m ↦ hX.hasFiniteRationalHomotopy.finite_pi x m)

/-- For a simply connected rationally elliptic space `X`, `totalRationalBetti X = 1` if and only if
every homotopical Betti number vanishes. -/
theorem simplyConnected_totalRationalBetti_eq_one_iff_forall_homotopicalBettiNumber
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (hX : IsRationallyElliptic X) :
    totalRationalBetti X = 1 ↔ ∀ n : ℕ, homotopicalBettiNumber X n = 0 :=
  (simplyConnected_totalRationalBetti_eq_one_iff_totalHomotopicalBetti_eq_zero hX).trans
    (totalHomotopicalBetti_eq_zero_iff hX.hasFiniteRationalHomotopy)

/-- A simply connected rationally elliptic space with positive total homotopical Betti number has
total rational Betti number at least `2`. -/
theorem simplyConnected_two_le_totalRationalBetti_of_pos_totalHomotopicalBetti
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (hX : IsRationallyElliptic X)
    (hpos : 0 < totalHomotopicalBetti X) :
    2 ≤ totalRationalBetti X := by
  have hge1 : 1 ≤ totalRationalBetti X := one_le_totalRationalBetti hX.hasFiniteRationalHomology
  have hne1 : totalRationalBetti X ≠ 1 := fun h1 ↦
    hpos.ne' ((simplyConnected_totalRationalBetti_eq_one_iff_totalHomotopicalBetti_eq_zero hX).1 h1)
  omega

/-- Polynomial `eval 1` form of the Rational Whitehead--Serre characterization for simply connected
rationally elliptic spaces. -/
theorem simplyConnected_eval_one_poincarePoly_eq_one_iff
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (hX : IsRationallyElliptic X) :
    (poincarePoly X).eval 1 = 1 ↔ (homotopicalPoincarePoly X).eval 1 = 0 := by
  rw [eval_one_poincarePoly hX.hasFiniteRationalHomology,
    eval_one_homotopicalPoincarePoly hX.hasFiniteRationalHomotopy]
  exact_mod_cast simplyConnected_totalRationalBetti_eq_one_iff_totalHomotopicalBetti_eq_zero hX

end WhiteheadSerre

/-! ### Part 4: Sharpness Witness on $\mathbb{RP}^2$ -/

section RealProjectiveTwoSharpness

/-- Every positive-degree rational singular homology group of $\mathbb{RP}^2$ vanishes. -/
theorem isZero_singularHomology_rat_realProjectiveSpace_two (k : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of (RealProjectiveSpace 2))) := by
  match k with
  | 0 =>
    have hsub : Subsingleton (ℚ ⧸ (ℚ ∙ (2 : ℚ))) := by
      rw [IsSimpleModule.span_singleton_eq_top ℚ (two_ne_zero : (2 : ℚ) ≠ 0)]
      infer_instance
    exact ModuleCat.isZero_iff_subsingleton.2
      (RealProjectiveSpace.singularHomologyLinearEquivOfOdd (N := 2) ℚ odd_one
        (by omega)).toEquiv.subsingleton
  | 1 =>
    exact RealProjectiveSpace.isZero_singularHomology_of_even (N := 2) ℚ
      (isRegular_iff_ne_zero.2 two_ne_zero).right even_two two_ne_zero
  | k + 2 =>
    exact RealProjectiveSpace.isZero_singularHomology_of_lt (N := 2) ℚ (by omega)

/-- The rational Betti numbers of $\mathbb{RP}^2$ are $b_0(\mathbb{RP}^2; \mathbb{Q}) = 1$ and
$b_n(\mathbb{RP}^2; \mathbb{Q}) = 0$ for all $n \ge 1$. -/
@[simp]
theorem bettiNumber_rat_realProjectiveSpace_two (n : ℕ) :
    bettiNumber ℚ (RealProjectiveSpace 2) n = if n = 0 then 1 else 0 := by
  rw [bettiNumber_def,
    RealProjectiveSpace.finrank_singularHomology_of_two_ne_zero (N := 2)
      (two_ne_zero : (2 : ℚ) ≠ 0) n]
  have hnotodd : ¬ Odd (2 : ℕ) := Nat.not_odd_iff_even.2 even_two
  simp [hnotodd]

/-- The total rational Betti number of $\mathbb{RP}^2$ is $1$. -/
@[simp]
theorem totalRationalBetti_realProjectiveSpace_two :
    totalRationalBetti (RealProjectiveSpace 2) = 1 := by
  rw [totalRationalBetti_def]
  have hsupp : Function.support (bettiNumber ℚ (RealProjectiveSpace 2)) ⊆ ({0} : Finset ℕ) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra h0
    exact hn (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp

private def ratTensorPiTwoRealProjectiveSpaceTwoEquiv
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (ℚ ⊗[ℤ] Additive (π_ 2 (RealProjectiveSpace 2) (RealProjectiveSpace.mk 2 v))) ≃ₗ[ℚ] ℚ :=
  let hcov : IsCoveringMap (RealProjectiveSpace.mk 2) := RealProjectiveSpace.isCoveringMap_mk 2
  let eCov : π_ 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v ≃*
      π_ 2 (RealProjectiveSpace 2) (RealProjectiveSpace.mk 2 v) :=
    hcov.homotopyGroupPiMulEquiv v 0
  let eSph : Additive (π_ 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v) ≃+ ℤ :=
    homotopyGroupSphereAddEquiv (n := 0) (EuclideanSpace.basisFun (Fin 3) ℝ) v
  (eCov.symm.toAdditive.trans eSph).ratTensorEquiv.trans TensorProduct.ratTensorIntEquiv

/-- At every basepoint $x \in \mathbb{RP}^2$, the rationalized second homotopy group
$\mathbb{Q} \otimes_{\mathbb{Z}} \pi_2(\mathbb{RP}^2, x)$ is nontrivial (isomorphic to
$\mathbb{Q}$). Together with `isZero_singularHomology_rat_realProjectiveSpace_two`, this shows that
simple connectedness is essential in `simplyConnected_ratHomology_zero_iff_ratHomotopy_zero`. -/
theorem nontrivial_ratTensor_pi_two_realProjectiveSpace_two (x : RealProjectiveSpace 2) :
    Nontrivial (ℚ ⊗[ℤ] Additive (π_ 2 (RealProjectiveSpace 2) x)) := by
  obtain ⟨v, rfl⟩ := RealProjectiveSpace.mk_surjective 2 x
  let eQ := ratTensorPiTwoRealProjectiveSpaceTwoEquiv v
  exact ⟨⟨eQ.symm 0, eQ.symm 1, fun h ↦ zero_ne_one (eQ.symm.injective h)⟩⟩

/-- The second homotopical Betti number of $\mathbb{RP}^2$ equals $1$. -/
@[simp]
theorem homotopicalBettiNumber_two_realProjectiveSpace_two :
    homotopicalBettiNumber (RealProjectiveSpace 2) 2 = 1 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  rw [homotopicalBettiNumber_add_two_eq_finrank (RealProjectiveSpace.mk 2 v) 0]
  exact (ratTensorPiTwoRealProjectiveSpaceTwoEquiv v).finrank_eq.trans (Module.finrank_self ℚ)

end RealProjectiveTwoSharpness

end TauCeti
