/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.BoundedJoin
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Order.Monotone.MonovaryOrder
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Cylinder

/-!
# Bestvina–Mess Bounded-Join Connectivity for Hyperbolic Graphs

This module proves under standard Lean axioms Bestvina–Mess `(m - 1)`-connectivity of the
geometric realization of the bounded `(m + 1)`-fold join complex `SimpleGraph.boundedJoinComplex`
for connected $\delta$-hyperbolic graphs at scale `d ≥ 2 * (⌊2 * δ⌋₊ + 1)`
(`SimpleGraph.isConnBelow_boundedJoinComplex`), deduces `SimpleGraph.HasBoundedJoinConnectivity`
and linear topological group complexity upper bounds for vertex-free isometric cocompact actions
(`SimpleGraph.simplicialComplexity_le_of_isGromovHyperbolic`), and supplies infinite `[Nontrivial]`
positive and scale-sharpness witnesses on `SimpleGraph.hasse ℤ`.

## Main results

- `SimpleGraph.isConnBelow_boundedJoinComplex`: for a connected $\delta$-hyperbolic graph `X` and
  `d ≥ 2 * (⌊2 * δ⌋₊ + 1)`, `(X.boundedJoinComplex m d).Realization` is `(m - 1)`-connected
  (`TopologicalSpace.IsConnBelow m`).
- `SimpleGraph.hasBoundedJoinConnectivity_of_isGromovHyperbolic`: every connected Gromov hyperbolic
  graph satisfies `X.HasBoundedJoinConnectivity m` in every degree `m`.
- `SimpleGraph.simplicialComplexity_le_of_isGromovHyperbolic`: linear upper bound
  `Group.simplicialComplexity i m G ≤ C * ENat.card (V / G)` for vertex-free isometric cocompact
  actions on uniformly locally finite connected Gromov hyperbolic graphs.
- `SimpleGraph.isConnBelow_boundedJoinComplex_hasse_int`,
  `SimpleGraph.hasBoundedJoinConnectivity_hasse_int`,
  `SimpleGraph.not_isConnBelow_one_boundedJoinComplex_hasse_int_zero`: `[Nontrivial]` infinite
  positive and scale-sharpness witnesses on `SimpleGraph.hasse ℤ`.

## References

* M. Bestvina and G. Mess, *The boundary of negatively curved groups*,
  J. Amer. Math. Soc. 4 (1991), 469–481, doi:10.1090/S0894-0347-1991-1096169-1.
* M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory*, Math. Sci. Res. Inst. Publ. 8,
  Springer, New York, 1987, 75–263, doi:10.1007/978-1-4613-9586-7_3.
* S. Bermudo, J. M. Rodríguez, J. M. Sigarreta, and J.-M. Vilaire, *Gromov hyperbolic graphs*,
  Discrete Math. 313 (2013), 1575–1585, doi:10.1016/j.disc.2013.04.009.
-/

public section

open Finset Set Topology TauCeti TauCeti.SetLike
open scoped ContinuousMap Topology Topology.Homotopy

universe u

namespace SimpleGraph

section HyperbolicBoundedJoin

private lemma finset_image_congr_decEq {α β : Type*} (inst₁ inst₂ : DecidableEq β) (f : α → β)
    (s : Finset α) : @Finset.image α β inst₁ f s = @Finset.image α β inst₂ f s := by
  rw [Subsingleton.elim inst₁ inst₂]

private lemma mem_restrict_iff_decEq {ι : Type*} [inst : DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (s : Set ι) (σ : Finset s) :
    σ ∈ K.restrict s ↔ @Finset.image s ι inst Subtype.val σ ∈ K := by
  rw [AbstractSimplicialComplex.mem_restrict_iff,
    finset_image_congr_decEq (Classical.decEq ι) inst]

private lemma joined_point_vertex_of_mem_support {W : Type*} (K : AbstractSimplicialComplex W)
    (x : K.Realization) {p : W} (hp : p ∈ x.1.support) : Joined x (K.vertex p) := by
  classical
  let σ : Face K := AbstractSimplicialComplex.carrier K x
  let g : unitInterval → AbstractSimplicialComplex.StandardSimplex σ.1 :=
    fun t ↦ ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • Finsupp.single p (1 : ℝ), by
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      refine ⟨fun w ↦ ?_, ?_, fun w hw ↦ ?_⟩
      · have hxnn := (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).1 w
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        split_ifs <;> nlinarith [t.2.1, t.2.2]
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
        simp only [smul_eq_mul, ← Finsupp.mul_sum,
          (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.1, Finsupp.sum_single_index]
        ring
      · rw [AbstractSimplicialComplex.carrier_val K x]
        rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
        · exact Finsupp.support_smul h
        · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset
            (Finsupp.support_smul h))) ▸ hp⟩
  have hg : Continuous g := by
    apply continuous_induced_rng.mpr; apply continuous_pi; intro w
    have hc : Continuous (fun t : unitInterval ↦
        (1 - (t : ℝ)) * x.1 w + (t : ℝ) * (Finsupp.single p (1 : ℝ) w)) := by fun_prop
    exact hc.congr fun t ↦ by
      simp only [Function.comp_apply, g, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨⟨⟨fun t ↦ AbstractSimplicialComplex.faceInclusion K σ (g t),
    (AbstractSimplicialComplex.continuous_faceInclusion _ _).comp hg⟩,
    Subtype.ext (by simp [g]), Subtype.ext (by simp [g, AbstractSimplicialComplex.vertex_val])⟩⟩

private lemma dist_getVert_add_le_walk {V : Type*} {X : SimpleGraph V} (hconn : X.Connected)
    {u v : V} (p : X.Walk u v) (i : ℕ) :
    ∀ k : ℕ, i + k ≤ p.length → X.dist (p.getVert i) (p.getVert (i + k)) ≤ k
  | 0, _ => by simp
  | k + 1, hik => by
    have htri := hconn.dist_triangle (u := p.getVert i) (v := p.getVert (i + k))
      (w := p.getVert (i + k + 1))
    have h1 : X.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
    have ih := dist_getVert_add_le_walk hconn p i k (by omega)
    rw [← Nat.add_assoc]; omega

private lemma dist_getVert_eq_of_geodesic {V : Type*} {X : SimpleGraph V} (hconn : X.Connected)
    {u v : V} {p : X.Walk u v} (hp : p.length = X.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    X.dist u (p.getVert i) = i ∧ X.dist (p.getVert i) v = p.length - i := by
  have h1 := dist_getVert_add_le_walk hconn p 0 i (by simpa using hi)
  have h2 := dist_getVert_add_le_walk hconn p i (p.length - i) (by omega)
  rw [p.getVert_zero, Nat.zero_add] at h1; rw [Nat.add_sub_of_le hi, p.getVert_length] at h2
  have htri := hconn.dist_triangle (u := u) (v := p.getVert i) (w := v); omega

private lemma exists_max_of_mem_barycentricSubdivision {α : Type*}
    {K : PreAbstractSimplicialComplex α} {ρ : Finset (Face K)}
    (hρ : ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) :
    ∃ σmax ∈ ρ, ∀ τ ∈ ρ, τ ≤ σmax := by
  classical
  suffices ∀ (s : Finset (Face K)), s ⊆ ρ → s.Nonempty → ∃ σmax ∈ s, ∀ τ ∈ s, τ ≤ σmax from
    this ρ Finset.Subset.rfl
      (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ).1
  intro s; induction s using Finset.induction_on with
  | empty => intro _ hs; exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    intro hsρ _
    rcases s.eq_empty_or_nonempty with rfl | hne_s
    · exact ⟨a, Finset.mem_singleton_self a, fun τ hτ ↦ (Finset.mem_singleton.mp hτ).le⟩
    · obtain ⟨b, hb, hbs⟩ := ih ((Finset.subset_insert a s).trans hsρ) hne_s
      rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
          hρ (hsρ (Finset.mem_insert_self a s)) (hsρ (Finset.mem_insert_of_mem hb)) with hab | hba
      · refine ⟨b, Finset.mem_insert_of_mem hb, fun τ hτ ↦ ?_⟩
        rcases Finset.mem_insert.mp hτ with rfl | hτs
        · exact TauCeti.SetLike.face_le_iff.mpr hab
        · exact hbs τ hτs
      · refine ⟨a, Finset.mem_insert_self a s, fun τ hτ ↦ ?_⟩
        rcases Finset.mem_insert.mp hτ with rfl | hτs
        · exact le_rfl
        · exact (hbs τ hτs).trans (TauCeti.SetLike.face_le_iff.mpr hba)

/-- Simplicial approximation `sd(L) → L` choosing a representative vertex from each face. -/
private noncomputable def subdivisionRepMap {α : Type*} [DecidableEq α]
    (L : AbstractSimplicialComplex α) (π : Face L → α) (hπ : ∀ σ : Face L, π σ ∈ σ.1) :
    PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex where
  toFun := π
  map_face' ρ hρ := by
    have hne := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ).1
    obtain ⟨σmax, _, hσmax⟩ := exists_max_of_mem_barycentricSubdivision hρ
    exact L.isRelLowerSet_faces.mem_of_le σmax.2
      (fun a ha ↦ by
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp ha
        exact (TauCeti.SetLike.face_le_iff.mp (hσmax τ hτ)) (hπ τ))
      (Finset.Nonempty.image hne π)

/-- Straight-line homotopy on `|sd(L)|` from the canonical barycentric-subdivision homeomorphism
to any vertex-choosing simplicial approximation `subdivisionRepMap L π hπ`. -/
private lemma homotopic_barycentricSubdivisionRealizationMap {α : Type*} [inst : DecidableEq α]
    (L : AbstractSimplicialComplex α) (π : Face L → α) (hπ : ∀ σ : Face L, π σ ∈ σ.1) :
    (⟨AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph L,
        (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph L).continuous⟩ :
        C(_, AbstractSimplicialComplex.Realization L)).Homotopic
      (subdivisionRepMap L π hπ).realizationMap := by
  let sdL := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    L.toPreAbstractSimplicialComplex
  let f₀ : C(AbstractSimplicialComplex.Realization sdL, AbstractSimplicialComplex.Realization L) :=
    ⟨AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph L,
      (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph L).continuous⟩
  let f₁ : C(AbstractSimplicialComplex.Realization sdL, AbstractSimplicialComplex.Realization L) :=
    (subdivisionRepMap L π hπ).realizationMap
  choose σmax _ hσmax_le using fun ρ : Face sdL ↦
    exists_max_of_mem_barycentricSubdivision ρ.2
  have hgSimp_ex : ∀ ρ : Face sdL,
      ∃ gSimp : unitInterval × AbstractSimplicialComplex.StandardSimplex ρ.1 →
          AbstractSimplicialComplex.StandardSimplex (σmax ρ).1,
        (∀ p, (gSimp p).1 =
          AffineMap.lineMap (f₀ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1
            (f₁ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1 (p.1 : ℝ)) ∧
        Continuous gSimp := fun ρ ↦ by
    have hmem_line : ∀ p : unitInterval × AbstractSimplicialComplex.StandardSimplex ρ.1,
        AffineMap.lineMap (f₀ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1
          (f₁ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1 (p.1 : ℝ) ∈
          convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' ((σmax ρ).1 : Set α)) := fun p ↦ by
      have hmem₀ : (f₀ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1 ∈
          convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' ((σmax ρ).1 : Set α)) := by
        rw [AbstractSimplicialComplex.mem_standardSimplex_iff]
        refine ⟨AbstractSimplicialComplex.Realization.nonneg L _,
          AbstractSimplicialComplex.Realization.sum_eq_one L _, fun v hv ↦ ?_⟩
        by_contra hv_not
        have hf₀_val : (f₀ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1 v =
            AbstractSimplicialComplex.barycentricSubdivisionLinearMap L p.2.1 v := by
          dsimp only [f₀, ContinuousMap.coe_mk]
          rw [AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply,
            AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val,
            AbstractSimplicialComplex.faceInclusion_val]
        rw [Finsupp.mem_support_iff, hf₀_val,
          AbstractSimplicialComplex.barycentricSubdivisionLinearMap_apply] at hv
        exact hv (Finset.sum_eq_zero fun τ hτ ↦ by
          have hτ_le : τ.1 ⊆ (σmax ρ).1 := TauCeti.SetLike.face_le_iff.mp
            (hσmax_le ρ τ (AbstractSimplicialComplex.StandardSimplex.support_subset p.2 hτ))
          split_ifs with h
          · exact absurd h (fun hh ↦ hv_not (hτ_le hh))
          · exact mul_zero _)
      have hmem₁ : (f₁ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1 ∈
          convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' ((σmax ρ).1 : Set α)) := by
        rw [AbstractSimplicialComplex.mem_standardSimplex_iff]
        refine ⟨AbstractSimplicialComplex.Realization.nonneg L _,
          AbstractSimplicialComplex.Realization.sum_eq_one L _, fun v hv ↦ ?_⟩
        have hval₁ : (f₁ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1 =
            Finsupp.mapDomain π p.2.1 := by
          dsimp only [f₁]
          rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
            AbstractSimplicialComplex.faceInclusion_val]; rfl
        rw [hval₁] at hv
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
        exact (TauCeti.SetLike.face_le_iff.mp
          (hσmax_le ρ τ (AbstractSimplicialComplex.StandardSimplex.support_subset p.2 hτ)))
          (hπ τ)
      exact (convex_convexHull ℝ _).lineMap_mem hmem₀ hmem₁ p.1.2
    let gSimp (p : unitInterval × AbstractSimplicialComplex.StandardSimplex ρ.1) :
        AbstractSimplicialComplex.StandardSimplex (σmax ρ).1 :=
      ⟨_, by
        rw [finset_image_congr_decEq _ (@Finsupp.instDecidableEq α ℝ _ inst _), Finset.coe_image]
        exact hmem_line p⟩
    refine ⟨gSimp, fun _ ↦ rfl, ?_⟩
    apply continuous_induced_rng.mpr; apply continuous_pi; intro v
    have hc₀ : Continuous (fun p : unitInterval × AbstractSimplicialComplex.StandardSimplex ρ.1 ↦
        (f₀ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1 v) :=
      (continuous_apply v).comp ((AbstractSimplicialComplex.continuous_realization_coe L).comp
        (f₀.continuous.comp
          ((AbstractSimplicialComplex.continuous_faceInclusion sdL ρ).comp continuous_snd)))
    have hc₁ : Continuous (fun p : unitInterval × AbstractSimplicialComplex.StandardSimplex ρ.1 ↦
        (f₁ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1 v) :=
      (continuous_apply v).comp ((AbstractSimplicialComplex.continuous_realization_coe L).comp
        (f₁.continuous.comp
          ((AbstractSimplicialComplex.continuous_faceInclusion sdL ρ).comp continuous_snd)))
    have ht : Continuous (fun p : unitInterval × AbstractSimplicialComplex.StandardSimplex ρ.1 ↦
        (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    exact (((continuous_const (y := (1 : ℝ))).sub ht).mul hc₀).add (ht.mul hc₁) |>.congr fun p ↦ by
      change (1 - (p.1 : ℝ)) * (f₀ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1 v +
          (p.1 : ℝ) * (f₁ (AbstractSimplicialComplex.faceInclusion sdL ρ p.2)).1 v =
        (gSimp p).1 v
      simp only [gSimp, AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul]
  choose gSimp hgSimp_val hgSimp_cont using hgSimp_ex
  refine ⟨AbstractSimplicialComplex.homotopyOfFaces sdL
    (fun ρ ↦
      { toFun := fun p ↦ AbstractSimplicialComplex.faceInclusion L (σmax ρ) (gSimp ρ p)
        continuous_toFun :=
          (AbstractSimplicialComplex.continuous_faceInclusion L (σmax ρ)).comp (hgSimp_cont ρ)
        map_zero_left := fun x ↦ Subtype.ext (by
          change (AbstractSimplicialComplex.faceInclusion L (σmax ρ) (gSimp ρ (0, x))).1 =
            (f₀ (AbstractSimplicialComplex.faceInclusion sdL ρ x)).1
          rw [AbstractSimplicialComplex.faceInclusion_val, hgSimp_val ρ (0, x)]
          change (AffineMap.lineMap _ _ ((0 : unitInterval) : ℝ)) = _
          rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, AffineMap.lineMap_apply_zero])
        map_one_left := fun x ↦ Subtype.ext (by
          change (AbstractSimplicialComplex.faceInclusion L (σmax ρ) (gSimp ρ (1, x))).1 =
            (f₁ (AbstractSimplicialComplex.faceInclusion sdL ρ x)).1
          rw [AbstractSimplicialComplex.faceInclusion_val, hgSimp_val ρ (1, x)]
          change (AffineMap.lineMap _ _ ((1 : unitInterval) : ℝ)) = _
          rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, AffineMap.lineMap_apply_one]) })
    (fun ρ τ x y hxy t ↦ Subtype.ext (by
      change (AbstractSimplicialComplex.faceInclusion L (σmax ρ) (gSimp ρ (t, x))).1 =
        (AbstractSimplicialComplex.faceInclusion L (σmax τ) (gSimp τ (t, y))).1
      rw [AbstractSimplicialComplex.faceInclusion_val,
        AbstractSimplicialComplex.faceInclusion_val, hgSimp_val, hgSimp_val, hxy]))⟩

/-- Type copy of `Face L` carrying no default `PartialOrder`, avoiding order-instance diamonds
when equipping it with a cardinality-monotone `LinearOrder` for `orderedCylinder`. -/
@[ext]
private structure OrdFace {α : Type*} (L : AbstractSimplicialComplex α) where
  val : Face L

/-- Barycentric subdivision transported to `OrdFace L`. -/
private noncomputable def ordBarycentricSubdivision {α : Type*} (L : AbstractSimplicialComplex α) :
    AbstractSimplicialComplex (OrdFace L) where
  faces := {ρ | @Finset.image (OrdFace L) (Face L.toPreAbstractSimplicialComplex)
    (Classical.decEq _) OrdFace.val ρ ∈
    TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision L.toPreAbstractSimplicialComplex}
  isRelLowerSet_faces := fun ρ hρ ↦ by
    let _ : DecidableEq (OrdFace L) := Classical.decEq _
    let _ : DecidableEq (Face L.toPreAbstractSimplicialComplex) := Classical.decEq _
    let hsd := (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L.toPreAbstractSimplicialComplex).isRelLowerSet_faces
    exact ⟨Finset.image_nonempty.mp (hsd.prop_of_mem hρ), fun _ hτρ hτ ↦
      hsd.mem_of_le hρ (Finset.image_mono _ hτρ) (hτ.image _)⟩
  singleton_mem σ := by
    let _ : DecidableEq (Face L.toPreAbstractSimplicialComplex) := Classical.decEq _
    change ({σ} : Finset (OrdFace L)).image OrdFace.val ∈
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision L.toPreAbstractSimplicialComplex
    rw [Finset.image_singleton]
    exact (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L.toPreAbstractSimplicialComplex).singleton_mem σ.val

private lemma mem_ordBarycentricSubdivision_iff {α : Type*} (L : AbstractSimplicialComplex α)
    [inst : DecidableEq (Face L.toPreAbstractSimplicialComplex)] (ρ : Finset (OrdFace L)) :
    ρ ∈ ordBarycentricSubdivision L ↔
      @Finset.image (OrdFace L) (Face L.toPreAbstractSimplicialComplex) inst OrdFace.val ρ ∈
        TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          L.toPreAbstractSimplicialComplex := by
  change @Finset.image (OrdFace L) (Face L.toPreAbstractSimplicialComplex)
    (Classical.decEq _) OrdFace.val ρ ∈
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        L.toPreAbstractSimplicialComplex ↔ _
  rw [finset_image_congr_decEq (Classical.decEq _) inst]

private noncomputable def ordBarycentricSubdivisionHomeomorph {α : Type*}
    (L : AbstractSimplicialComplex α) [DecidableEq (OrdFace L)]
    [DecidableEq (Face L.toPreAbstractSimplicialComplex)] :
    AbstractSimplicialComplex.Realization (ordBarycentricSubdivision L) ≃ₜ
      AbstractSimplicialComplex.Realization L := by
  let sdL := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    L.toPreAbstractSimplicialComplex
  let f : PreAbstractSimplicialComplex.SimplicialMap
      (ordBarycentricSubdivision L).toPreAbstractSimplicialComplex
      sdL.toPreAbstractSimplicialComplex :=
    { toFun := OrdFace.val
      map_face' := fun _ hρ ↦ (mem_ordBarycentricSubdivision_iff L _).mp hρ }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      sdL.toPreAbstractSimplicialComplex
      (ordBarycentricSubdivision L).toPreAbstractSimplicialComplex :=
    { toFun := OrdFace.mk
      map_face' := fun ρ hρ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_ordBarycentricSubdivision_iff]
        simpa only [Finset.image_image, Function.comp_def, Finset.image_id'] using
          (show ρ ∈ sdL from hρ) }
  exact (f.realizationHomeomorph g (DFunLike.ext _ _ fun _ ↦ by simp [f, g])
    (DFunLike.ext _ _ fun _ ↦ by simp [f, g])).trans
    (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph L)

private lemma ordBarycentricSubdivisionHomeomorph_apply {α : Type*}
    (L : AbstractSimplicialComplex α) [DecidableEq (OrdFace L)]
    [DecidableEq (Face L.toPreAbstractSimplicialComplex)]
    (toSd : PreAbstractSimplicialComplex.SimplicialMap
      (ordBarycentricSubdivision L).toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex)
    (htoSd : ∀ σ, toSd σ = σ.val)
    (x : AbstractSimplicialComplex.Realization (ordBarycentricSubdivision L)) :
    ordBarycentricSubdivisionHomeomorph L x =
      AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph L
        (toSd.realizationMap x) := by
  dsimp only [ordBarycentricSubdivisionHomeomorph]
  rw [Homeomorph.trans_apply,
    _root_.PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply]
  congr 1; apply Subtype.ext
  simp only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  congr 1; funext σ; exact (htoSd σ).symm

private lemma homotopic_of_orderedCylinder {α β : Type*} [LinearOrder α] [DecidableEq β]
    (K : AbstractSimplicialComplex α) (hK : K.faces.Finite) (L : AbstractSimplicialComplex β)
    (H : PreAbstractSimplicialComplex.SimplicialMap
      K.orderedCylinder.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (H.comp (AbstractSimplicialComplex.orderedCylinderZero K)).realizationMap.Homotopic
      (H.comp (AbstractSimplicialComplex.orderedCylinderOne K)).realizationMap := by
  let e := K.orderedCylinderRealizationHomeomorph hK
  refine ⟨⟨⟨fun p ↦ H.realizationMap (e.symm (p.2, p.1)),
    H.realizationMap.continuous.comp
      (e.symm.continuous.comp (continuous_snd.prodMk continuous_fst))⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · dsimp only
    rw [AbstractSimplicialComplex.orderedCylinderRealizationHomeomorph_symm_zero,
      ← ContinuousMap.comp_apply,
      ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
  · dsimp only
    rw [AbstractSimplicialComplex.orderedCylinderRealizationHomeomorph_symm_one,
      ← ContinuousMap.comp_apply,
      ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]

private lemma orderedCylinder_chain_subset {α : Type*} (L : AbstractSimplicialComplex α)
    [LinearOrder (OrdFace L)] (hcard : Monotone (fun σ : OrdFace L ↦ σ.val.1.card))
    {c : Finset (OrdFace L × Fin 2)} (hc : c ∈ (ordBarycentricSubdivision L).orderedCylinder)
    {σ₁ σ₂ : OrdFace L} (h0 : (σ₁, (0 : Fin 2)) ∈ c) (h1 : (σ₂, (1 : Fin 2)) ∈ c) :
    σ₁.val.1 ⊆ σ₂.val.1 := by
  let _ : DecidableEq (Face L.toPreAbstractSimplicialComplex) := Classical.decEq _
  have hc_sd := AbstractSimplicialComplex.image_fst_mem_of_mem_orderedCylinder hc
  have hle : σ₁ ≤ σ₂ := by
    rcases AbstractSimplicialComplex.isChain_of_mem_orderedCylinder hc h0 h1 (by simp) with h | h
    · exact h.1
    · exact absurd (by simpa using h.2 : (1 : Fin 2) ≤ 0) (by decide)
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      ((mem_ordBarycentricSubdivision_iff L _).mp hc_sd)
      (Finset.mem_image_of_mem OrdFace.val (Finset.mem_image_of_mem Prod.fst h0))
      (Finset.mem_image_of_mem OrdFace.val (Finset.mem_image_of_mem Prod.fst h1)) with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hcard hle)).symm.subset

private noncomputable def boundedJoinRestrictSimplicialMap {V α : Type*} [DecidableEq V]
    (X : SimpleGraph V) (hconn : X.Connected) (m d : ℕ) (S : Set (V × Fin (m + 1))) [DecidableEq S]
    (K : AbstractSimplicialComplex α) (f : α → S)
    (hf : ∀ σ ∈ K, ∀ a ∈ σ, ∀ b ∈ σ,
      ((f a).1.2 = (f b).1.2 → (f a).1.1 = (f b).1.1) ∧ X.dist (f a).1.1 (f b).1.1 ≤ d) :
    PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      ((X.boundedJoinComplex m d).restrict S).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_restrict_iff_decEq, mem_boundedJoinComplex_iff]
    refine ⟨Finset.Nonempty.image (Finset.Nonempty.image (K.isRelLowerSet_faces hσ).1 _) _,
      fun p hp q hq h2 ↦ ?_, fun p hp q hq ↦ ⟨hconn _ _, ?_⟩⟩ <;>
    · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq'
      first | exact (hf σ hσ a ha b hb).1 h2 | exact (hf σ hσ a ha b hb).2

private noncomputable def orderedCylinderJoinStepMap {V : Type*} [DecidableEq V]
    (X : SimpleGraph V) (hconn : X.Connected) (m d : ℕ)
    {TS TS' MS : Set (V × Fin (m + 1))} [DecidableEq MS] (hTS : TS ⊆ MS) (hTS' : TS' ⊆ MS)
    (LT : AbstractSimplicialComplex TS) [LinearOrder (OrdFace LT)]
    (hcard : Monotone (fun σ : OrdFace LT ↦ σ.val.1.card))
    (rep : Face LT → TS) (ψ : Face LT → TS')
    (h00 : ∀ {σ₁ σ₂ : Face LT}, σ₁.1 ⊆ σ₂.1 →
      ((rep σ₁).1.2 = (rep σ₂).1.2 → (rep σ₁).1.1 = (rep σ₂).1.1) ∧
        X.dist (rep σ₁).1.1 (rep σ₂).1.1 ≤ d)
    (h01 : ∀ {σ₁ σ₂ : Face LT}, σ₁.1 ⊆ σ₂.1 →
      ((rep σ₁).1.2 = (ψ σ₂).1.2 → (rep σ₁).1.1 = (ψ σ₂).1.1) ∧
        X.dist (rep σ₁).1.1 (ψ σ₂).1.1 ≤ d)
    (h11 : ∀ {σ₁ σ₂ : Face LT}, σ₁.1 ⊆ σ₂.1 →
      ((ψ σ₁).1.2 = (ψ σ₂).1.2 → (ψ σ₁).1.1 = (ψ σ₂).1.1) ∧
        X.dist (ψ σ₁).1.1 (ψ σ₂).1.1 ≤ d) :
    PreAbstractSimplicialComplex.SimplicialMap
      (ordBarycentricSubdivision LT).orderedCylinder.toPreAbstractSimplicialComplex
      ((X.boundedJoinComplex m d).restrict MS).toPreAbstractSimplicialComplex :=
  boundedJoinRestrictSimplicialMap X hconn m d MS (ordBarycentricSubdivision LT).orderedCylinder
    (fun u ↦ if u.2 = 0 then ⟨(rep u.1.val).1, hTS (rep u.1.val).2⟩
      else ⟨(ψ u.1.val).1, hTS' (ψ u.1.val).2⟩) fun c hc a ha b hb ↦ by
    let _ : DecidableEq (Face LT.toPreAbstractSimplicialComplex) := Classical.decEq _
    have hc_sd := AbstractSimplicialComplex.image_fst_mem_of_mem_orderedCylinder hc
    have hsub_or :=
      TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        ((mem_ordBarycentricSubdivision_iff LT _).mp hc_sd)
        (Finset.mem_image_of_mem OrdFace.val (Finset.mem_image_of_mem Prod.fst ha))
        (Finset.mem_image_of_mem OrdFace.val (Finset.mem_image_of_mem Prod.fst hb))
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    rcases Fin.exists_fin_two.mp ⟨a.2, rfl⟩ with ha2 | ha2 <;>
      rcases Fin.exists_fin_two.mp ⟨b.2, rfl⟩ with hb2 | hb2
    · simp only [ha2, hb2, ↓reduceIte]
      exact hsub_or.elim h00 fun hsub ↦ ⟨fun h2 ↦ ((h00 hsub).1 h2.symm).symm,
        by rw [SimpleGraph.dist_comm]; exact (h00 hsub).2⟩
    · simpa only [ha2, hb2, h10, ↓reduceIte] using h01 (orderedCylinder_chain_subset LT hcard hc
        ((by ext <;> simp [ha2] : a = (a.1, (0 : Fin 2))) ▸ ha)
        ((by ext <;> simp [hb2] : b = (b.1, (1 : Fin 2))) ▸ hb))
    · have h := h01 (orderedCylinder_chain_subset LT hcard hc
        ((by ext <;> simp [hb2] : b = (b.1, (0 : Fin 2))) ▸ hb)
        ((by ext <;> simp [ha2] : a = (a.1, (1 : Fin 2))) ▸ ha))
      simp only [ha2, hb2, h10, ↓reduceIte]
      exact ⟨fun h2 ↦ (h.1 h2.symm).symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩
    · simp only [ha2, hb2, h10, ↓reduceIte]
      exact hsub_or.elim h11 fun hsub ↦ ⟨fun h2 ↦ ((h11 hsub).1 h2.symm).symm,
        by rw [SimpleGraph.dist_comm]; exact (h11 hsub).2⟩

private lemma nullhomotopic_of_orderedCylinder_rep {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (L : AbstractSimplicialComplex α) (M : AbstractSimplicialComplex β)
    (N : AbstractSimplicialComplex γ)
    [LinearOrder (OrdFace L)] [DecidableEq (Face L.toPreAbstractSimplicialComplex)]
    (hfin : (ordBarycentricSubdivision L).faces.Finite)
    (ι : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (πOrd : PreAbstractSimplicialComplex.SimplicialMap
      (ordBarycentricSubdivision L).toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hsub_hom : (⟨ordBarycentricSubdivisionHomeomorph L,
        (ordBarycentricSubdivisionHomeomorph L).continuous⟩ :
        C(_, AbstractSimplicialComplex.Realization L)).Homotopic πOrd.realizationMap)
    (H : PreAbstractSimplicialComplex.SimplicialMap
      (ordBarycentricSubdivision L).orderedCylinder.toPreAbstractSimplicialComplex
      M.toPreAbstractSimplicialComplex)
    (ψ : PreAbstractSimplicialComplex.SimplicialMap
      (ordBarycentricSubdivision L).toPreAbstractSimplicialComplex N.toPreAbstractSimplicialComplex)
    (ι' : PreAbstractSimplicialComplex.SimplicialMap
      N.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (h0_pt : ∀ σ : OrdFace L, H (σ, (0 : Fin 2)) = ι (πOrd σ))
    (h1_pt : ∀ σ : OrdFace L, H (σ, (1 : Fin 2)) = ι' (ψ σ))
    (hnull' : ι'.realizationMap.Nullhomotopic) :
    ι.realizationMap.Nullhomotopic := by
  have heq0 : (H.comp (AbstractSimplicialComplex.orderedCylinderZero
      (ordBarycentricSubdivision L))).realizationMap =
      ι.realizationMap.comp πOrd.realizationMap := ContinuousMap.ext fun y ↦ Subtype.ext (by
    simp only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      ContinuousMap.comp_apply, ← Finsupp.mapDomain_comp]; congr 1; funext σ; simp [h0_pt])
  have heq1 : (H.comp (AbstractSimplicialComplex.orderedCylinderOne
      (ordBarycentricSubdivision L))).realizationMap =
      ι'.realizationMap.comp ψ.realizationMap := ContinuousMap.ext fun y ↦ Subtype.ext (by
    simp only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      ContinuousMap.comp_apply, ← Finsupp.mapDomain_comp]; congr 1; funext σ; simp [h1_pt])
  have hcyl := homotopic_of_orderedCylinder (ordBarycentricSubdivision L) hfin M H
  obtain ⟨c, hc⟩ := hnull'
  obtain ⟨c', hc'⟩ := (⟨c, heq0 ▸ hcyl.trans (heq1 ▸
    hc.comp (ContinuousMap.Homotopic.refl ψ.realizationMap))⟩ :
    (ι.realizationMap.comp πOrd.realizationMap).Nullhomotopic)
  let e : C(AbstractSimplicialComplex.Realization (ordBarycentricSubdivision L),
      AbstractSimplicialComplex.Realization L) :=
    ⟨ordBarycentricSubdivisionHomeomorph L, (ordBarycentricSubdivisionHomeomorph L).continuous⟩
  let eSymm : C(AbstractSimplicialComplex.Realization L,
      AbstractSimplicialComplex.Realization (ordBarycentricSubdivision L)) :=
    ⟨(ordBarycentricSubdivisionHomeomorph L).symm,
      (ordBarycentricSubdivisionHomeomorph L).symm.continuous⟩
  obtain ⟨c'', hc''⟩ := (⟨c', ((ContinuousMap.Homotopic.refl ι.realizationMap).comp
    hsub_hom).trans hc'⟩ : (ι.realizationMap.comp e).Nullhomotopic)
  have hid : ι.realizationMap = (ι.realizationMap.comp e).comp eSymm :=
    ContinuousMap.ext fun y ↦ by simp [e, eSymm]
  exact ⟨c'', hid ▸ hc''.comp (ContinuousMap.Homotopic.refl _)⟩

private lemma boundedJoin_step_dist_le {V : Type*} (X : SimpleGraph V) [hconn : Fact X.Connected]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {m d : ℕ}
    (hd : 2 * (⌊2 * δ⌋₊ + 1) ≤ d) {T : Finset V} {v₀ x x' : V} {R : ℕ}
    (hx'_dist : X.dist v₀ x' = R - (⌊2 * δ⌋₊ + 1) ∧ X.dist x' x = ⌊2 * δ⌋₊ + 1)
    (hRx : X.dist v₀ x = R) (hkR : ⌊2 * δ⌋₊ + 1 ≤ R)
    {σ : Finset (V × Fin (m + 1))} (hσ : σ ∈ X.boundedJoinComplex m d)
    {px z : V × Fin (m + 1)} (hpx : px ∈ σ) (hpx_eq : px.1 = x) (hz : z ∈ σ) (hzT : z.1 ∈ T)
    (hR : ∀ w ∈ T, X.dist v₀ w ≤ R) :
    X.dist x' z.1 ≤ d := by
  let k := ⌊2 * δ⌋₊ + 1
  have hk_gt : 2 * δ < (k : ℝ) := by
    have := Nat.lt_floor_add_one (2 * δ); push_cast [k]; exact this
  have hzx : X.dist z.1 x ≤ d := by
    rw [mem_boundedJoinComplex_iff] at hσ; rw [← hpx_eq]; exact (hσ.2.2 z hz px hpx).2
  have hfp := hδ.dist_add_dist_le (WithGraphDist.ofVert x') (WithGraphDist.ofVert z.1)
    (WithGraphDist.ofVert v₀) (WithGraphDist.ofVert x)
  simp only [dist_withGraphDist, realDist_def] at hfp
  have hzv : X.dist v₀ z.1 ≤ R := hR z.1 hzT
  rw [SimpleGraph.dist_comm (u := x') (v := v₀), hx'_dist.1, hx'_dist.2, hRx, Nat.cast_sub hkR,
    SimpleGraph.dist_comm (u := z.1) (v := v₀)] at hfp
  have hmax : (X.dist x' z.1 : ℝ) + R - 2 * δ ≤
      max ((R : ℝ) - k + X.dist z.1 x) (k + X.dist v₀ z.1) := sub_le_iff_le_add.mpr hfp
  refine Nat.cast_le (α := ℝ).mp ?_
  rcases le_max_iff.mp hmax with h | h
  · linarith [show (X.dist z.1 x : ℝ) ≤ d from mod_cast hzx]
  · linarith [show (X.dist v₀ z.1 : ℝ) ≤ R from mod_cast hzv, show (2 * k : ℝ) ≤ d from mod_cast hd]

/-- Simplicial inclusion from a restricted `(m - 1)`-skeleton of `X.boundedJoinComplex m d`
into a larger restriction of `X.boundedJoinComplex m d`. -/
private noncomputable def boundedJoinSkeletonIncl {V : Type*} (X : SimpleGraph V) (m d : ℕ)
    {TS MS : Set (V × Fin (m + 1))} [DecidableEq MS] (hsub : TS ⊆ MS) :
    PreAbstractSimplicialComplex.SimplicialMap
      (((X.boundedJoinComplex m d).skeleton (m - 1)).restrict TS).toPreAbstractSimplicialComplex
      ((X.boundedJoinComplex m d).restrict MS).toPreAbstractSimplicialComplex where
  toFun p := ⟨p.1, hsub p.2⟩
  map_face' σ hσ := by
    let _ : DecidableEq (V × Fin (m + 1)) := Classical.decEq _
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_restrict_iff] at hσ ⊢
    rw [Finset.image_image]
    exact (AbstractSimplicialComplex.mem_skeleton.mp hσ).1

/-- Every face in the restricted `(m - 1)`-skeleton of `X.boundedJoinComplex m d` omits at least
one join coordinate `j : Fin (m + 1)`. -/
private lemma exists_unused_joinCoord {V : Type*} (X : SimpleGraph V) {m d : ℕ} (hm : 1 ≤ m)
    {TS : Set (V × Fin (m + 1))}
    (σ : Face (((X.boundedJoinComplex m d).skeleton (m - 1)).restrict TS)) :
    ∃ j : Fin (m + 1), ∀ p ∈ σ.1, p.1.2 ≠ j := by
  classical
  have hused_lt : (σ.1.image fun p : TS ↦ p.1.2).card < m + 1 := by
    have hσZ := (AbstractSimplicialComplex.mem_skeleton.mp
      ((mem_restrict_iff_decEq _ _ _).mp σ.2)).2
    have hcard_im : (σ.1.image (Subtype.val : TS → V × Fin (m + 1))).card ≤ m := by omega
    rw [show σ.1.image (fun p : TS ↦ p.1.2) =
        (σ.1.image (Subtype.val : TS → V × Fin (m + 1))).image Prod.snd by
      rw [Finset.image_image]; rfl]
    exact Finset.card_image_le.trans_lt (Nat.lt_succ_of_le hcard_im)
  have hne_sdiff : (Finset.univ \ σ.1.image (fun p : TS ↦ p.1.2)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hem
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
    rw [Finset.card_univ, Fintype.card_fin] at hle; exact absurd hle (not_le_of_gt hused_lt)
  obtain ⟨j, hj⟩ := hne_sdiff
  exact ⟨j, fun p hp h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨p, hp, h⟩)⟩

/-- Simplicial approximation `ordBarycentricSubdivision L → L` choosing a representative vertex
from each face of `L`. -/
private noncomputable def ordSubdivisionRepMap {α : Type*} [DecidableEq α]
    (L : AbstractSimplicialComplex α) (rep : Face L → α) (hrep : ∀ σ : Face L, rep σ ∈ σ.1) :
    PreAbstractSimplicialComplex.SimplicialMap
      (ordBarycentricSubdivision L).toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex where
  toFun σ := rep σ.val
  map_face' ρ hρ := by
    let _ : DecidableEq (Face L.toPreAbstractSimplicialComplex) := Classical.decEq _
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    have h := (subdivisionRepMap L rep hrep).map_face
      ((mem_ordBarycentricSubdivision_iff L ρ).mp hρ)
    rwa [Finset.image_image] at h

/-- The canonical barycentric-subdivision homeomorphism `|ordBarycentricSubdivision L| ≃ₜ |L|` is
homotopic to the realization of `ordSubdivisionRepMap L rep hrep`. -/
private lemma homotopic_ordBarycentricSubdivisionHomeomorph {α : Type*} [DecidableEq α]
    (L : AbstractSimplicialComplex α) [DecidableEq (OrdFace L)]
    [DecidableEq (Face L.toPreAbstractSimplicialComplex)]
    (rep : Face L → α) (hrep : ∀ σ : Face L, rep σ ∈ σ.1) :
    (⟨ordBarycentricSubdivisionHomeomorph L,
        (ordBarycentricSubdivisionHomeomorph L).continuous⟩ :
        C(_, AbstractSimplicialComplex.Realization L)).Homotopic
      (ordSubdivisionRepMap L rep hrep).realizationMap := by
  let f₀ : C(_, AbstractSimplicialComplex.Realization L) :=
    ⟨AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph L,
      (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph L).continuous⟩
  let toSd : PreAbstractSimplicialComplex.SimplicialMap
      (ordBarycentricSubdivision L).toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
    { toFun := OrdFace.val
      map_face' := fun ρ hρ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
        exact (mem_ordBarycentricSubdivision_iff L ρ).mp hρ }
  have heq_f : (⟨ordBarycentricSubdivisionHomeomorph L,
      (ordBarycentricSubdivisionHomeomorph L).continuous⟩ :
      C(_, AbstractSimplicialComplex.Realization L)) = f₀.comp toSd.realizationMap :=
    ContinuousMap.ext fun y ↦ ordBarycentricSubdivisionHomeomorph_apply L toSd (fun _ ↦ rfl) y
  have heq_π : (ordSubdivisionRepMap L rep hrep).realizationMap =
      (subdivisionRepMap L rep hrep).realizationMap.comp toSd.realizationMap :=
    ContinuousMap.ext fun _ ↦ Subtype.ext (by
      simp only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        ContinuousMap.comp_apply, ← Finsupp.mapDomain_comp]; rfl)
  rw [heq_f, heq_π]
  exact (homotopic_barycentricSubdivisionRealizationMap L rep hrep).comp
    (ContinuousMap.Homotopic.refl toSd.realizationMap)

/-- Restricting `X.boundedJoinComplex m d` to the fiber `{v₀} × Fin (m + 1)` over a single vertex
yields a simplicial cone with apex `(v₀, 0)`. -/
private lemma isCone_boundedJoinComplex_singleton {V : Type*} (X : SimpleGraph V)
    (hconn : X.Connected) (m d : ℕ) (v₀ : V)
    [DecidableEq (({v₀} : Set V) ×ˢ (Set.univ : Set (Fin (m + 1))) : Set (V × Fin (m + 1)))] :
    PreAbstractSimplicialComplex.IsCone
      ((X.boundedJoinComplex m d).restrict
        (({v₀} : Set V) ×ˢ (Set.univ : Set (Fin (m + 1))))).toPreAbstractSimplicialComplex
      ⟨(v₀, 0), ⟨Set.mem_singleton _, Set.mem_univ _⟩⟩ := by
  let _ : DecidableEq (V × Fin (m + 1)) := Classical.decEq _
  let V0 : Set (V × Fin (m + 1)) := {v₀} ×ˢ Set.univ
  refine ⟨((X.boundedJoinComplex m d).restrict V0).singleton_mem _, fun σ _ ↦ ?_⟩
  change insert ⟨(v₀, 0), ⟨Set.mem_singleton _, Set.mem_univ _⟩⟩ σ ∈
    (X.boundedJoinComplex m d).restrict V0
  rw [mem_restrict_iff_decEq, mem_boundedJoinComplex_iff]
  refine ⟨Finset.Nonempty.image (Finset.insert_nonempty _ _) _, fun a ha b hb _ ↦ ?_,
    fun a ha b hb ↦ ⟨hconn _ _, ?_⟩⟩
  · obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
    exact a'.2.1.trans b'.2.1.symm
  · obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
    rw [Set.mem_singleton_iff.mp a'.2.1, Set.mem_singleton_iff.mp b'.2.1]; simp

private lemma exists_nullhomotopic_restrict_skeleton_boundedJoin_aux {V : Type*}
    (X : SimpleGraph V) [hconn : Fact X.Connected] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {m d : ℕ} (hm : 1 ≤ m)
    (hd : 2 * (⌊2 * δ⌋₊ + 1) ≤ d) (v₀ : V) (S : Finset V) (hS : S.Nonempty) :
    ∀ (n : ℕ) (T : Finset V) (_hv₀ : v₀ ∈ T) (hTM : (T : Set V) ⊆ metricInterval X v₀ S),
      (∑ z ∈ T, X.dist v₀ z) ≤ n →
      let MS : Set (V × Fin (m + 1)) := metricInterval X v₀ S ×ˢ Set.univ
      let _ : DecidableEq MS := Classical.decEq MS
      let ιT := boundedJoinSkeletonIncl X m d
        (Set.prod_mono hTM (Set.Subset.rfl : (Set.univ : Set (Fin (m + 1))) ⊆ Set.univ))
      ιT.realizationMap.Nullhomotopic := by
  let _ : DecidableEq V := Classical.decEq V
  let Z := X.boundedJoinComplex m d
  let MS : Set (V × Fin (m + 1)) := metricInterval X v₀ S ×ˢ Set.univ
  let _ : DecidableEq MS := Classical.decEq MS
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro T hv₀ hTM hsum
  let TS : Set (V × Fin (m + 1)) := (T : Set V) ×ˢ Set.univ
  let _ : DecidableEq TS := Classical.decEq TS
  let LT := (Z.skeleton (m - 1)).restrict TS
  let _ : DecidableEq (Face LT.toPreAbstractSimplicialComplex) := Classical.decEq _
  let hTS_MS : TS ⊆ MS := Set.prod_mono hTM Set.Subset.rfl
  let ιT := boundedJoinSkeletonIncl X m d hTS_MS
  -- Step 1: Equip the finite complex `LT` with a cardinality-monotone linear order on `OrdFace LT`
  have : Finite TS := (T.finite_toSet.prod Set.finite_univ).to_subtype
  have hfin_Ord : Finite (OrdFace LT) :=
    Equiv.finite_iff ⟨OrdFace.val, OrdFace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ |>.mpr inferInstance
  obtain ⟨lo, hcard_mono, _⟩ :=
    (monovary_iff_exists_monotone (f := fun σ : OrdFace LT ↦ σ.val.1.card)
      (g := fun _ : OrdFace LT ↦ (0 : ℕ))).mp (fun _ _ h ↦ absurd h (lt_irrefl 0))
  let _ : LinearOrder (OrdFace LT) := lo
  let sdOrd := ordBarycentricSubdivision LT
  have hfin_sdOrd : sdOrd.faces.Finite := Set.toFinite _
  choose jOf hjOf_spec using fun σ : Face LT ↦ exists_unused_joinCoord X hm σ
  choose rep hrep_mem using fun σ : Face LT ↦ (LT.isRelLowerSet_faces σ.2).1
  let πOrd := ordSubdivisionRepMap LT rep hrep_mem
  have hsub_hom := homotopic_ordBarycentricSubdivisionHomeomorph LT rep hrep_mem
  have hpair_join : ∀ {σ τ : Face LT}, σ.1 ⊆ τ.1 →
      ((rep σ).1.2 = (rep τ).1.2 → (rep σ).1.1 = (rep τ).1.1) ∧
        X.dist (rep σ).1.1 (rep τ).1.1 ≤ d := fun {σ τ} hστ ↦ by
    have hτZ : τ.1.image (Subtype.val : TS → V × Fin (m + 1)) ∈ Z :=
      (AbstractSimplicialComplex.mem_skeleton.mp ((mem_restrict_iff_decEq _ _ _).mp τ.2)).1
    rw [mem_boundedJoinComplex_iff] at hτZ
    have hσr := Finset.mem_image_of_mem (Subtype.val : TS → V × Fin (m + 1)) (hστ (hrep_mem σ))
    have hτr := Finset.mem_image_of_mem (Subtype.val : TS → V × Fin (m + 1)) (hrep_mem τ)
    exact ⟨fun h2 ↦ hτZ.2.1 _ hσr _ hτr h2, (hτZ.2.2 _ hσr _ hτr).2⟩
  let k := ⌊2 * δ⌋₊ + 1
  by_cases hball : ∀ z ∈ T, X.dist v₀ z < k
  · -- Step 2 (base case): Contract `LT` into the cone over `{v₀} × Fin (m + 1)`
    let V0 : Set (V × Fin (m + 1)) := {v₀} ×ˢ Set.univ
    let _ : DecidableEq V0 := Classical.decEq V0
    have hV0_MS : V0 ⊆ MS := fun p hp ↦
      ⟨(Set.mem_singleton_iff.mp hp.1).symm ▸ mem_metricInterval_self hS, Set.mem_univ _⟩
    let ψ₀_vert : Face LT → V0 := fun σ ↦ ⟨(v₀, jOf σ), ⟨Set.mem_singleton _, Set.mem_univ _⟩⟩
    let H₀ := orderedCylinderJoinStepMap X hconn.out m d hTS_MS hV0_MS LT hcard_mono rep ψ₀_vert
      hpair_join (fun {σ₁ σ₂} hσ₁₂ ↦ ⟨fun h2 ↦ False.elim (hjOf_spec σ₂ (rep σ₁)
        (hσ₁₂ (hrep_mem σ₁)) h2), by
          have h1 := hball (rep σ₁).1.1 (rep σ₁).2.1
          rw [SimpleGraph.dist_comm]; simp only [ψ₀_vert]; omega⟩)
      (fun _ ↦ ⟨fun _ ↦ rfl, by simp [ψ₀_vert]⟩)
    let ψ0 := boundedJoinRestrictSimplicialMap X hconn.out m d V0 sdOrd (fun σ ↦ ψ₀_vert σ.val)
      (fun _ _ _ _ _ _ ↦ ⟨fun _ ↦ rfl, by simp [ψ₀_vert]⟩)
    obtain ⟨c₀, ⟨Hc₀⟩⟩ := (contractible_iff_id_nullhomotopic _).mp
      (AbstractSimplicialComplex.contractibleSpace_realization_of_isCone
        (isCone_boundedJoinComplex_singleton X hconn.out m d v₀))
    let ιV0 : PreAbstractSimplicialComplex.SimplicialMap
        (Z.restrict V0).toPreAbstractSimplicialComplex
        (Z.restrict MS).toPreAbstractSimplicialComplex :=
      { toFun := Set.inclusion hV0_MS
        map_face' := fun σ hσ ↦ by
          rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            mem_restrict_iff_decEq] at hσ ⊢
          rwa [Finset.image_image, Set.val_comp_inclusion] }
    exact nullhomotopic_of_orderedCylinder_rep LT (Z.restrict MS) (Z.restrict V0) hfin_sdOrd
      ιT πOrd hsub_hom H₀ ψ0 ιV0 (fun _ ↦ rfl) (fun _ ↦ rfl)
      ⟨ιV0.realizationMap c₀, (ContinuousMap.Homotopic.refl _).comp ⟨Hc₀⟩⟩
  · -- Step 3 (inductive step): Push farthest vertex `x` inward to `x'` along a geodesic
    push Not at hball
    let R := T.sup (fun z ↦ X.dist v₀ z)
    obtain ⟨x, hxT, hxR⟩ := Finset.exists_mem_eq_sup T ⟨v₀, hv₀⟩ (fun z ↦ X.dist v₀ z)
    have hRx : X.dist v₀ x = R := hxR.symm
    have hkR : k ≤ R :=
      let ⟨z₀, hz₀, hkz⟩ := hball; hkz.trans (Finset.le_sup (f := fun z ↦ X.dist v₀ z) hz₀)
    have hx_ne : x ≠ v₀ := fun h ↦ by subst h; simp at hRx; omega
    obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist v₀ x
    let x' := p.getVert (R - k)
    have hx'_dist : X.dist v₀ x' = R - k ∧ X.dist x' x = k := by
      have h := dist_getVert_eq_of_geodesic hconn.out hp (i := R - k) (by omega)
      refine ⟨h.1, ?_⟩; rw [h.2, hp, hRx]; omega
    have hx'_mem : x' ∈ metricInterval X v₀ S := by
      obtain ⟨y₀, hy₀, hy₀_eq⟩ := hTM hxT
      have h1 := hconn.out.dist_triangle (u := v₀) (v := x') (w := y₀)
      have h2 := hconn.out.dist_triangle (u := x') (v := x) (w := y₀)
      exact ⟨y₀, hy₀, by omega⟩
    let T' : Finset V := insert x' (T.erase x)
    have hv₀' : v₀ ∈ T' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_ne.symm, hv₀⟩)
    have hT'M : (T' : Set V) ⊆ metricInterval X v₀ S := fun z hz ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
      · exact hx'_mem
      · exact hTM (Finset.mem_of_mem_erase hz')
    have hsum_lt : (∑ z ∈ T', X.dist v₀ z) < ∑ z ∈ T, X.dist v₀ z := by
      have hle : ∑ z ∈ T', X.dist v₀ z ≤ X.dist v₀ x' + ∑ z ∈ T.erase x, X.dist v₀ z := by
        by_cases hx' : x' ∈ T.erase x
        · rw [show T' = T.erase x from Finset.insert_eq_of_mem hx']; exact Nat.le_add_left _ _
        · rw [Finset.sum_insert hx']
      have her := Finset.add_sum_erase T (fun z ↦ X.dist v₀ z) hxT; omega
    let hasX (σ : Face LT) : Prop := x ∈ σ.1.image (fun p : TS ↦ p.1.1)
    have hxy_d : ∀ {σ : Face LT}, hasX σ → ∀ z ∈ σ.1, X.dist x' z.1.1 ≤ d :=
      fun {σ} hσx z hz ↦ by
        obtain ⟨px, hpx, hpx_eq⟩ := Finset.mem_image.mp hσx
        have hσZ : σ.1.image (Subtype.val : TS → V × Fin (m + 1)) ∈ Z :=
          (AbstractSimplicialComplex.mem_skeleton.mp ((mem_restrict_iff_decEq _ _ _).mp σ.2)).1
        exact boundedJoin_step_dist_le X hδ hd hx'_dist hRx hkR hσZ
          (Finset.mem_image_of_mem _ hpx) hpx_eq (Finset.mem_image_of_mem _ hz) z.2.1
          (fun w hw ↦ Finset.le_sup (f := fun u ↦ X.dist v₀ u) hw)
    let TS' : Set (V × Fin (m + 1)) := (T' : Set V) ×ˢ Set.univ
    let _ : DecidableEq TS' := Classical.decEq TS'
    let LT' := (Z.skeleton (m - 1)).restrict TS'
    let hTS'_MS : TS' ⊆ MS := Set.prod_mono hT'M Set.Subset.rfl
    let ψ_vert (σ : Face LT) : TS' :=
      if h : hasX σ then
        ⟨(x', jOf σ), ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), Set.mem_univ _⟩⟩
      else
        ⟨(rep σ).1, ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun heq ↦ h (Finset.mem_image.mpr ⟨rep σ, hrep_mem σ, heq⟩), (rep σ).2.1⟩)),
          Set.mem_univ _⟩⟩
    have h01 : ∀ {σ₁ σ₂ : Face LT}, σ₁.1 ⊆ σ₂.1 →
        ((rep σ₁).1.2 = (ψ_vert σ₂).1.2 → (rep σ₁).1.1 = (ψ_vert σ₂).1.1) ∧
          X.dist (rep σ₁).1.1 (ψ_vert σ₂).1.1 ≤ d := fun {σ₁ σ₂} hσ₁₂ ↦ by
      by_cases hX2 : hasX σ₂
      · simp only [ψ_vert, hX2, ↓reduceDIte]
        refine ⟨fun h2 ↦ False.elim (hjOf_spec σ₂ (rep σ₁) (hσ₁₂ (hrep_mem σ₁)) h2), ?_⟩
        rw [SimpleGraph.dist_comm]; exact hxy_d hX2 (rep σ₁) (hσ₁₂ (hrep_mem σ₁))
      · simp only [ψ_vert, hX2, ↓reduceDIte]; exact hpair_join hσ₁₂
    have h11 : ∀ {σ₁ σ₂ : Face LT}, σ₁.1 ⊆ σ₂.1 →
        ((ψ_vert σ₁).1.2 = (ψ_vert σ₂).1.2 → (ψ_vert σ₁).1.1 = (ψ_vert σ₂).1.1) ∧
          X.dist (ψ_vert σ₁).1.1 (ψ_vert σ₂).1.1 ≤ d := fun {σ₁ σ₂} hσ₁₂ ↦ by
      by_cases hX1 : hasX σ₁ <;> by_cases hX2 : hasX σ₂
      · simp [ψ_vert, hX1, hX2]
      · obtain ⟨px, hpx, hpx_eq⟩ := Finset.mem_image.mp hX1
        exact False.elim (hX2 (Finset.mem_image.mpr ⟨px, hσ₁₂ hpx, hpx_eq⟩))
      · simp only [ψ_vert, hX1, hX2, ↓reduceDIte]
        refine ⟨fun h2 ↦ False.elim (hjOf_spec σ₂ (rep σ₁) (hσ₁₂ (hrep_mem σ₁)) h2), ?_⟩
        rw [SimpleGraph.dist_comm]; exact hxy_d hX2 (rep σ₁) (hσ₁₂ (hrep_mem σ₁))
      · simp only [ψ_vert, hX1, hX2, ↓reduceDIte]; exact hpair_join hσ₁₂
    let H := orderedCylinderJoinStepMap X hconn.out m d hTS_MS hTS'_MS LT hcard_mono rep ψ_vert
      hpair_join h01 h11
    let ψ : PreAbstractSimplicialComplex.SimplicialMap
        sdOrd.toPreAbstractSimplicialComplex LT'.toPreAbstractSimplicialComplex :=
      { toFun := fun σ ↦ ψ_vert σ.val
        map_face' := fun ρ hρ ↦ by
          have hZ_im :=
            H.map_face ((AbstractSimplicialComplex.orderedCylinderOne sdOrd).map_face hρ)
          rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            mem_restrict_iff_decEq] at hZ_im
          have hZ_eq : (ρ.image (fun σ ↦ ψ_vert σ.val)).image (Subtype.val : TS' → _) =
              ((ρ.image (AbstractSimplicialComplex.orderedCylinderOne sdOrd)).image H).image
                (Subtype.val : MS → _) := by
            rw [Finset.image_image, Finset.image_image, Finset.image_image]
            exact Finset.image_congr fun σ _ ↦ by
              simp [H, orderedCylinderJoinStepMap, boundedJoinRestrictSimplicialMap]
          have hcard_ρ : ρ.card ≤ m := by
            have hD : ∀ σ ∈ LT.toPreAbstractSimplicialComplex, σ.card ≤ m := fun σ hσ ↦ by
              have hle := (AbstractSimplicialComplex.mem_skeleton.mp
                ((mem_restrict_iff_decEq _ _ _).mp hσ)).2
              rw [← Finset.card_image_of_injOn (Subtype.val_injective.injOn :
                Set.InjOn (Subtype.val : TS → V × Fin (m + 1)) σ)]; omega
            have hcard_sd :=
              TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision hD
                ((mem_ordBarycentricSubdivision_iff LT ρ).mp hρ)
            rwa [Finset.card_image_of_injOn (fun _ _ _ _ h ↦ OrdFace.ext h)] at hcard_sd
          have hc1 : ((ρ.image (fun σ ↦ ψ_vert σ.val)).image (Subtype.val : TS' → _)).card ≤
              (ρ.image (fun σ ↦ ψ_vert σ.val)).card := Finset.card_image_le
          have hc2 : (ρ.image (fun σ ↦ ψ_vert σ.val)).card ≤ ρ.card := Finset.card_image_le
          rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            mem_restrict_iff_decEq, AbstractSimplicialComplex.mem_skeleton]
          exact ⟨hZ_eq ▸ hZ_im, by omega⟩ }
    let ιT' := boundedJoinSkeletonIncl X m d hTS'_MS
    exact nullhomotopic_of_orderedCylinder_rep LT (Z.restrict MS) LT' hfin_sdOrd
      ιT πOrd hsub_hom H ψ ιT' (fun _ ↦ rfl) (fun _ ↦ rfl)
      (ih (∑ z ∈ T', X.dist v₀ z) (hsum_lt.trans_le hsum) T' hv₀' hT'M le_rfl)

private lemma surjective_homotopyGroupMap_skeleton {ι : Type*} (K : AbstractSimplicialComplex ι)
    {n : ℕ} {N : Type*} [Finite N] (hN : Nat.card N ≤ n)
    (x₀ : AbstractSimplicialComplex.Realization (K.skeleton n)) :
    let f : C(AbstractSimplicialComplex.Realization (K.skeleton n),
        AbstractSimplicialComplex.Realization K) :=
      ⟨AbstractSimplicialComplex.realizationMap (K.skeleton_le n),
        AbstractSimplicialComplex.continuous_realizationMap (K.skeleton_le n)⟩
    Function.Surjective (HomotopyGroup.map (N := N) (x := x₀) f rfl) := by
  let f : C(AbstractSimplicialComplex.Realization (K.skeleton n),
      AbstractSimplicialComplex.Realization K) :=
    ⟨AbstractSimplicialComplex.realizationMap (K.skeleton_le n),
      AbstractSimplicialComplex.continuous_realizationMap (K.skeleton_le n)⟩
  have hf_emb : Topology.IsEmbedding f :=
    (AbstractSimplicialComplex.isClosedEmbedding_realizationMap (K.skeleton_le n)).isEmbedding
  have hmid : Function.Surjective (HomotopyGroup.map (N := N) (x := hf_emb.toHomeomorph x₀)
      (ContinuousMap.inclusion (Set.subset_univ (Set.range f))) rfl) := by
    let _ : DecidableRel (WellOrderingRel : ι → ι → Prop) := fun _ _ ↦ Classical.propDecidable _
    let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    let _ := AbstractSimplicialComplex.realizationCWComplex K
    have hA : (Topology.RelCWComplex.skeletonLT
        (Set.univ : Set (AbstractSimplicialComplex.Realization K)) ((n : ℕ∞) + 1) :
        Set (AbstractSimplicialComplex.Realization K)) = Set.range f := by
      rw [show (n : ℕ∞) + 1 = ((n + 1 : ℕ) : ℕ∞) from by norm_cast,
        AbstractSimplicialComplex.skeletonLT_realizationCWComplex]
      change {x : AbstractSimplicialComplex.Realization K |
          (x.1.support.card : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞)} =
        Set.range (AbstractSimplicialComplex.realizationMap (K.skeleton_le n))
      rw [AbstractSimplicialComplex.range_realizationMap_skeleton]
      ext y; simp only [Set.mem_ofPred_eq]; norm_cast
    exact TauCeti.surjective_homotopyGroupMap_skeletonLT (N := N) hN hA
      (Set.subset_univ _) (hf_emb.toHomeomorph x₀)
  change Function.Surjective (HomotopyGroup.map (N := N) (x := x₀) f rfl)
  rw [HomotopyGroup.map_eq_comp_of_isEmbedding hf_emb x₀]
  exact (Equiv.surjective _).comp (hmid.comp (Equiv.surjective _))

/-- **Bestvina–Mess bounded-join connectivity for $\delta$-hyperbolic graphs**: if $X$ is a
connected $\delta$-hyperbolic graph and $d \ge 2(\lfloor 2\delta \rfloor + 1)$, then
`(X.boundedJoinComplex m d).Realization` is `(m - 1)`-connected (`IsConnBelow m`). -/
theorem isConnBelow_boundedJoinComplex {V : Type*} (X : SimpleGraph V) [hconn : Fact X.Connected]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (m : ℕ) {d : ℕ}
    (hd : 2 * (⌊2 * δ⌋₊ + 1) ≤ d) :
    TopologicalSpace.IsConnBelow m (X.boundedJoinComplex m d).Realization := by
  have : Nonempty V := hconn.out.nonempty
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact isConnBelow_zero_boundedJoinComplex X 0 d
  -- Step 1: Handle `k = 0` via `m = 1` connectivity and reduce `k ≥ 1` to a vertex basepoint
  have hcb1 := isConnBelow_one_boundedJoinComplex X hconn.out hm (d := d) (by omega)
  let Z := X.boundedJoinComplex m d
  rw [TopologicalSpace.isConnBelow_iff]
  refine ⟨⟨Z.vertex (Classical.arbitrary V, 0)⟩, fun z₀ k hk ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ((TopologicalSpace.isConnBelow_iff 1 _).mp hcb1).2 z₀ 0 (by omega)
  obtain ⟨p₀, hp₀⟩ := (Z.isRelLowerSet_faces (Z.support_mem z₀)).1
  obtain ⟨γ⟩ := joined_point_vertex_of_mem_support Z z₀ hp₀
  suffices hsub : Subsingleton (HomotopyGroup (Fin k) Z.Realization (Z.vertex p₀)) from
    (TauCeti.homotopyGroupEquivOfPath γ).subsingleton_congr.mpr hsub
  -- Step 2: Lift loops through the `(m - 1)`-skeleton and factor through a finite restriction
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  let vSkel : (Z.skeleton (m - 1)).Realization := (Z.skeleton (m - 1)).vertex p₀
  let ιSkel : C((Z.skeleton (m - 1)).Realization, Z.Realization) :=
    ⟨AbstractSimplicialComplex.realizationMap (Z.skeleton_le (m - 1)),
      AbstractSimplicialComplex.continuous_realizationMap (Z.skeleton_le (m - 1))⟩
  have hιSkel_v : ιSkel vSkel = Z.vertex p₀ :=
    Subtype.ext (by simp [ιSkel, vSkel, AbstractSimplicialComplex.realizationMap_val])
  suffices hsub_at : Subsingleton (HomotopyGroup (Fin k) Z.Realization (ιSkel vSkel)) by
    rwa [hιSkel_v] at hsub_at
  have hall : ∀ u : HomotopyGroup (Fin k) Z.Realization (ιSkel vSkel), u = 1 := fun u ↦ by
    obtain ⟨b, rfl⟩ := surjective_homotopyGroupMap_skeleton (N := Fin k) Z
      (by simpa [Nat.card_eq_fintype_card] using (by omega : k ≤ m - 1)) vSkel u
    refine Quotient.inductionOn b fun p ↦ ?_
    obtain ⟨W, g, hg⟩ := (Z.skeleton (m - 1)).exists_finite_restrict_factorization p.1
      (isCompact_range p.1.continuous)
    let _ : DecidableEq V := Classical.decEq V
    let S : Finset V := insert p₀.1 (W.image Prod.fst)
    have hS : S.Nonempty := Finset.insert_nonempty _ _
    have hp₀S : p₀.1 ∈ S := Finset.mem_insert_self _ _
    let TS : Set (V × Fin (m + 1)) := (S : Set V) ×ˢ Set.univ
    have hWTS : (W : Set (V × Fin (m + 1))) ⊆ TS := fun q hq ↦
      ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hq)),
        Set.mem_univ _⟩
    let _ : DecidableEq (V × Fin (m + 1)) := Classical.decEq _
    let g' : C(_, ((Z.skeleton (m - 1)).restrict TS).Realization) :=
      ((Z.skeleton (m - 1)).restrictInclusionOfSubset hWTS).realizationMap.comp g
    have hg' : ((Z.skeleton (m - 1)).restrictInclusion TS).realizationMap.comp g' = p.1 := by
      rw [← ContinuousMap.comp_assoc,
        ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
        AbstractSimplicialComplex.restrictInclusion_comp_restrictInclusionOfSubset, hg]
    let vTS : ((Z.skeleton (m - 1)).restrict TS).Realization :=
      ((Z.skeleton (m - 1)).restrict TS).vertex ⟨p₀, ⟨Finset.mem_coe.mpr hp₀S, Set.mem_univ _⟩⟩
    have hvTS : ((Z.skeleton (m - 1)).restrictInclusion TS).realizationMap vTS = vSkel := by
      apply Subtype.ext
      have hcoe : ((Z.skeleton (m - 1)).restrictInclusion TS) ⟨p₀,
          ⟨Finset.mem_coe.mpr hp₀S, Set.mem_univ _⟩⟩ = p₀ :=
        congrFun (AbstractSimplicialComplex.coe_restrictInclusion (Z.skeleton (m - 1)) TS) _
      simp [vTS, vSkel, AbstractSimplicialComplex.vertex_val, hcoe]
    have hbd : ∀ z ∈ Cube.boundary (Fin k), g' z = vTS := fun z hz ↦ by
      apply (AbstractSimplicialComplex.isClosedEmbedding_restrictInclusion_realizationMap
        (Z.skeleton (m - 1)) TS).injective
      change (((Z.skeleton (m - 1)).restrictInclusion TS).realizationMap.comp g') z = _
      rw [hg', hvTS]; exact p.2 z hz
    let q : Ω^ (Fin k) ((Z.skeleton (m - 1)).restrict TS).Realization vTS := ⟨g', hbd⟩
    have hqp : GenLoop.map ((Z.skeleton (m - 1)).restrictInclusion TS).realizationMap hvTS q = p :=
      GenLoop.ext _ _ fun z ↦ by
        rw [GenLoop.map_apply]
        exact congrFun (congrArg DFunLike.coe hg') z
    -- Step 3: Contract the finite restriction inside the metric interval `MS`
    let MS : Set (V × Fin (m + 1)) := metricInterval X p₀.1 S ×ˢ Set.univ
    let _ : DecidableEq MS := Classical.decEq MS
    have hTS_MS : TS ⊆ MS := Set.prod_mono (subset_metricInterval_self p₀.1 S) Set.Subset.rfl
    let ιTMS := boundedJoinSkeletonIncl X m d hTS_MS
    obtain ⟨c, hc⟩ := (exists_nullhomotopic_restrict_skeleton_boundedJoin_aux X hδ hm hd p₀.1 S hS
      (∑ z ∈ S, X.dist p₀.1 z) S hp₀S (subset_metricInterval_self p₀.1 S) le_rfl :
      ιTMS.realizationMap.Nullhomotopic)
    let F : C(((Z.skeleton (m - 1)).restrict TS).Realization, Z.Realization) :=
      ιSkel.comp ((Z.skeleton (m - 1)).restrictInclusion TS).realizationMap
    have hfac : F = (Z.restrictInclusion MS).realizationMap.comp ιTMS.realizationMap :=
      ContinuousMap.ext fun w ↦ Subtype.ext (by
        simp only [F, ιSkel, ιTMS, boundedJoinSkeletonIncl, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, AbstractSimplicialComplex.realizationMap_val,
          PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
          ← Finsupp.mapDomain_comp]
        congr 1; funext x
        simpa [AbstractSimplicialComplex.coe_restrictInclusion] using
          congrFun (AbstractSimplicialComplex.coe_restrictInclusion (Z.skeleton (m - 1)) TS) x)
    have hF_null : F.Nullhomotopic :=
      ⟨(Z.restrictInclusion MS).realizationMap c, hfac ▸ (ContinuousMap.Homotopic.refl _).comp hc⟩
    have hFv : F vTS = ιSkel vSkel := by
      change ιSkel (((Z.skeleton (m - 1)).restrictInclusion TS).realizationMap vTS) = ιSkel vSkel
      rw [hvTS]
    let q₀ : HomotopyGroup (Fin k) ((Z.skeleton (m - 1)).restrict TS).Realization vTS := ⟦q⟧
    have hq_map : (⟦p⟧ : HomotopyGroup (Fin k) (Z.skeleton (m - 1)).Realization vSkel) =
        HomotopyGroup.map ((Z.skeleton (m - 1)).restrictInclusion TS).realizationMap hvTS q₀ := by
      rw [HomotopyGroup.map_mk, hqp]
    exact (congrArg (HomotopyGroup.map ιSkel rfl) hq_map).trans
      ((HomotopyGroup.map_comp_apply ιSkel rfl
        ((Z.skeleton (m - 1)).restrictInclusion TS).realizationMap hvTS q₀).trans
        (HomotopyGroup.map_eq_one_of_nullhomotopic hF_null hFv q₀))
  exact Subsingleton.intro fun a b ↦ (hall a).trans (hall b).symm

/-- Every connected Gromov hyperbolic graph has bounded-join connectivity in every degree `m`. -/
theorem hasBoundedJoinConnectivity_of_isGromovHyperbolic {V : Type*} (X : SimpleGraph V)
    [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist] (m : ℕ) :
    X.HasBoundedJoinConnectivity m := by
  obtain ⟨δ, hδ⟩ :=
    Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X.WithGraphDist)
  exact ⟨2 * (⌊2 * δ⌋₊ + 1), fun _ hd ↦ isConnBelow_boundedJoinComplex X hδ m hd⟩

/-- Linear topological group complexity upper bound for vertex-free isometric cocompact actions on
uniformly locally finite connected Gromov hyperbolic graphs: there exists `C : ℕ` depending only on
`(X, m)` such that `Group.simplicialComplexity i m G ≤ C * ENat.card (V / G)`. -/
theorem simplicialComplexity_le_of_isGromovHyperbolic {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist] (m : ℕ)
    (hloc : ∀ d : ℕ, ∃ B : ℕ, ∀ v : V, ENat.card {w : V // X.dist v w ≤ d} ≤ (B : ℕ∞)) :
    ∃ C : ℕ, ∀ (i : ℕ) (G : Type u) [Group G] [MulAction G V] [X.IsIsometricAction G],
      (∀ (g : G) (v : V), g • v = v → g = 1) → Finite (MulAction.orbitRel.Quotient G V) →
      Group.simplicialComplexity i m G ≤
        (C : ℕ∞) * ENat.card (MulAction.orbitRel.Quotient G V) := by
  refine simplicialComplexity_le_of_hasBoundedJoinConnectivity X
    (hasBoundedJoinConnectivity_of_isGromovHyperbolic X m) fun d ↦ ?_
  obtain ⟨B, hB⟩ := hloc d
  refine ⟨B, fun v ↦ (le_of_eq (ENat.card_congr ?_)).trans (hB v)⟩
  exact ⟨fun w ↦ ⟨w.1, w.2.2⟩, fun w ↦ ⟨w.1, hconn.out v w.1, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma hasse_int_connected : (hasse ℤ).Connected :=
  ⟨preconnected_hasse_of_succOrder ℤ⟩

private lemma dist_hasse_int (a b : ℤ) : (hasse ℤ).dist a b = (a - b).natAbs := by
  have hle_walk : ∀ {u v : ℤ} (w : (hasse ℤ).Walk u v), (u - v).natAbs ≤ w.length := by
    intro u v w; induction w with
    | nil => simp
    | @cons u x v hadj q ih =>
      rw [hasse_adj] at hadj
      have hdiff : u + 1 = x ∨ x + 1 = u := hadj.elim
        (fun h ↦ Or.inl (Order.covBy_iff_add_one_eq.mp h))
        (fun h ↦ Or.inr (Order.covBy_iff_add_one_eq.mp h))
      rw [Walk.length_cons]; omega
  have hex_walk : ∀ (n : ℕ) (u v : ℤ), (u - v).natAbs = n →
      ∃ w : (hasse ℤ).Walk u v, w.length ≤ n := by
    intro n; induction n with
    | zero => intro u v huv; obtain rfl : u = v := by omega
              exact ⟨Walk.nil, by simp⟩
    | succ n ih =>
      intro u v huv
      rcases lt_trichotomy u v with hlt | heq | hgt
      · obtain ⟨w, hw⟩ := ih (u + 1) v (by omega)
        exact ⟨Walk.cons (hasse_adj.mpr (Or.inl (Order.covBy_iff_add_one_eq.mpr rfl))) w,
          by rw [Walk.length_cons]; omega⟩
      · omega
      · obtain ⟨w, hw⟩ := ih (u - 1) v (by omega)
        exact ⟨Walk.cons (hasse_adj.mpr (Or.inr (Order.covBy_iff_add_one_eq.mpr (by omega)))) w,
          by rw [Walk.length_cons]; omega⟩
  obtain ⟨w, hw⟩ := hex_walk (a - b).natAbs a b rfl
  have hup : (hasse ℤ).dist a b ≤ (a - b).natAbs := (dist_le w).trans hw
  obtain ⟨w0, hw0⟩ := hasse_int_connected.exists_walk_length_eq_dist a b
  have hlow : (a - b).natAbs ≤ (hasse ℤ).dist a b := hw0 ▸ hle_walk w0; omega

/-- Positive infinite `[Nontrivial]` witness: for every `m : ℕ` and `d ≥ 2`, the realization of
`((hasse ℤ).boundedJoinComplex m d)` is `(m - 1)`-connected. -/
theorem isConnBelow_boundedJoinComplex_hasse_int (m : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    TopologicalSpace.IsConnBelow m ((hasse ℤ).boundedJoinComplex m d).Realization := by
  let _ : Fact (hasse ℤ).Connected := ⟨hasse_int_connected⟩
  have hiso : Isometry (fun x : (hasse ℤ).WithGraphDist ↦ (x.toVert : ℝ)) :=
    Isometry.of_dist_eq fun x y ↦ by
      rw [Real.dist_eq, dist_withGraphDist, realDist_def, dist_hasse_int, ← Int.cast_sub,
        ← Int.cast_abs, Int.abs_eq_natAbs]; simp
  exact isConnBelow_boundedJoinComplex (hasse ℤ)
    (hiso.isGromovHyperbolicWith Metric.isGromovHyperbolicWith_zero_real) m (by simpa using hd)

/-- Positive infinite `[Nontrivial]` witness: the bi-infinite integer path graph
`SimpleGraph.hasse ℤ` satisfies `HasBoundedJoinConnectivity m` for every `m : ℕ`. -/
theorem hasBoundedJoinConnectivity_hasse_int (m : ℕ) :
    (hasse ℤ).HasBoundedJoinConnectivity m :=
  ⟨2, fun _ hd ↦ isConnBelow_boundedJoinComplex_hasse_int m hd⟩

/-- Scale-sharpness `[Nontrivial]` witness: at scale `d = 0`, `((hasse ℤ).boundedJoinComplex 1 0)`
is disconnected (`¬ IsConnBelow 1`), showing that the scale threshold `d ≥ 2(⌊2δ⌋ + 1)` cannot be
lowered to `0`. -/
theorem not_isConnBelow_one_boundedJoinComplex_hasse_int_zero :
    ¬ TopologicalSpace.IsConnBelow 1 ((hasse ℤ).boundedJoinComplex 1 0).Realization := by
  classical
  intro hconn
  rw [TopologicalSpace.isConnBelow_one_iff] at hconn
  let Z := (hasse ℤ).boundedJoinComplex 1 0
  have hpc : PathConnectedSpace Z.Realization := hconn.2
  let U : Set Z.Realization := {x | ∃ j : Fin 2, ((0 : ℤ), j) ∈ x.1.support}
  have step : ∀ σ : Face Z, AbstractSimplicialComplex.faceInclusion Z σ ⁻¹' U = ∅ ∨
      AbstractSimplicialComplex.faceInclusion Z σ ⁻¹' U = Set.univ := fun σ ↦ by
    by_cases hex : ∃ j : Fin 2, ((0 : ℤ), j) ∈ σ.1
    · right; ext y; simp only [Set.mem_preimage, Set.mem_univ, iff_true, U]
      obtain ⟨j₀, hj₀⟩ := hex
      obtain ⟨p, hp⟩ :=
        (Z.isRelLowerSet_faces (Z.support_mem (AbstractSimplicialComplex.faceInclusion Z σ y))).1
      have hpσ : p ∈ σ.1 := AbstractSimplicialComplex.StandardSimplex.support_subset y
        (by simpa [AbstractSimplicialComplex.faceInclusion_val] using hp)
      have hdist0 : (hasse ℤ).dist 0 p.1 ≤ 0 := (σ.2.2.2 ((0 : ℤ), j₀) hj₀ p hpσ).2
      rw [dist_hasse_int] at hdist0; have hp0 : p.1 = 0 := by omega
      exact ⟨p.2, by rwa [← hp0]⟩
    · left; ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, U]
      rintro ⟨j, hj⟩
      exact hex ⟨j, AbstractSimplicialComplex.StandardSimplex.support_subset y
        (by simpa [AbstractSimplicialComplex.faceInclusion_val] using hj)⟩
  have hclopen : IsClopen U := ⟨by
      rw [AbstractSimplicialComplex.isClosed_iff_faceInclusion]; intro σ
      rcases step σ with h | h <;> rw [h]
      · exact isClosed_empty
      · exact isClosed_univ, by
      rw [← isClosed_compl_iff, AbstractSimplicialComplex.isClosed_iff_faceInclusion]; intro σ
      rcases step σ with h | h <;> rw [Set.preimage_compl, h]
      · rw [compl_empty]; exact isClosed_univ
      · rw [compl_univ]; exact isClosed_empty⟩
  obtain ⟨γ⟩ := @PathConnectedSpace.joined _ _ hpc (Z.vertex (0, 0)) (Z.vertex (1, 0))
  have hsub : Set.range γ ⊆ U :=
    (isConnected_range γ.continuous).isPreconnected.subset_left_of_subset_union
      hclopen.isOpen hclopen.compl.isOpen disjoint_compl_right
      (fun x _ ↦ em (x ∈ U)) ⟨Z.vertex (0, 0), Set.mem_range.mpr ⟨0, γ.source⟩, ⟨0, by simp⟩⟩
  obtain ⟨j, hj⟩ := hsub (Set.mem_range.mpr ⟨1, γ.target⟩); simp at hj

end HyperbolicBoundedJoin

end SimpleGraph
