module

public import PaperLib.Combinatorics.AbstractCubeComplex.SquareBridge
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic

/-!
# Topological-to-Combinatorial Simple Connectivity for Abstract Cube Complexes

This module proves that topological simple connectivity of the geometric realization
`|X.barycentricSubdivision|` descends to combinatorial simple connectivity of the square complex
`X.toSquareComplex`, via a Lebesgue-number grid subdivision and cube-path telescoping argument.

## Main declarations

- `AbstractCubeComplex.simplyConnectedSpace_realization_imp_toSquareComplex_isSimplyConnected`:
  if `|X.barycentricSubdivision|` is simply connected, then `X.toSquareComplex` is
  combinatorially simply connected.
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open PaperLib (SquareComplex)

namespace AbstractCubeComplex

section SimplyConnectedBridge
variable {V : Type*}

attribute [local instance] Classical.decEq

private lemma cubeSquareComplex_map_homotopic {X : AbstractCubeComplex V} {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b })) :
    let mapV := fun y : Fin (X.cubeDim σ) → Bool ↦ (e.symm y).1
    let mapE : SquareComplex.CubeEdge (X.cubeDim σ) Set.univ →
        { p : V × V // X.oneSkeleton.Adj p.1 p.2 } := fun q ↦
      ⟨(mapV q.src, mapV (SquareComplex.flipBit q.src q.dir)),
        (adj_in_cube_iff he (e.symm q.src).2
          (e.symm (SquareComplex.flipBit q.src q.dir)).2).mpr ⟨q.dir, by simp⟩⟩
    (∀ {x y w}, (SquareComplex.cubeSquareComplex (X.cubeDim σ)).IsPath x w y →
        X.toSquareComplex.IsPath (mapV x.1) (w.map mapE) (mapV y.1)) ∧
    (∀ {x y w₁ w₂}, (SquareComplex.cubeSquareComplex (X.cubeDim σ)).Homotopic x y w₁ w₂ →
        X.toSquareComplex.Homotopic (mapV x.1) (mapV y.1) (w₁.map mapE) (w₂.map mapE)) := by
  intro mapV mapE
  have hopp : ∀ q, mapE ((SquareComplex.cubeSquareComplex (X.cubeDim σ)).opp q) =
      X.toSquareComplex.opp (mapE q) := fun q ↦ by
    rw [toSquareComplex_opp]
    refine Subtype.ext (Prod.ext rfl ?_)
    change mapV (SquareComplex.flipBit (SquareComplex.flipBit q.src q.dir) q.dir) = mapV q.src
    rw [SquareComplex.flipBit_flipBit]
  have hpath : ∀ {x y : { y : Fin (X.cubeDim σ) → Bool // y ∈ Set.univ }} {w},
      (SquareComplex.cubeSquareComplex (X.cubeDim σ)).IsPath x w y →
      X.toSquareComplex.IsPath (mapV x.1) (w.map mapE) (mapV y.1) := by
    intro x y w; induction w generalizing x with
    | nil => intro h; exact congrArg (fun z : { z // z ∈ Set.univ } ↦ mapV z.1) h
    | cons q w ih => rintro ⟨rfl, hw⟩; exact ⟨rfl, ih hw⟩
  have hsq : ∀ {q₁ q₂ q₃ q₄},
      (SquareComplex.cubeSquareComplex (X.cubeDim σ)).isSquare q₁ q₂ q₃ q₄ →
      X.toSquareComplex.isSquare (mapE q₁) (mapE q₂) (mapE q₃) (mapE q₄) := by
    intro q₁ q₂ q₃ q₄ hq
    rw [SquareComplex.cubeIdealComplex_isSquare_iff] at hq
    rcases hq with ⟨h12, h21, h3s, h3d, h4s, h4d⟩
    obtain ⟨τ, hτ, hdτ, hsτ⟩ := subcube_square_mem he q₁.src h12
    rw [toSquareComplex_isSquare_iff]
    refine ⟨by simp [mapE, mapV, h21], by simp [mapE, mapV, h21, h3s],
      by simp [mapE, mapV, h3s, h3d, h4s, SquareComplex.flipBit_comm _ h12.symm],
      by simp [mapE, mapV, h4s, h4d, SquareComplex.flipBit_flipBit], τ, hτ, hdτ,
      hsτ.trans (by simp [mapE, mapV, h21, h3s, h4s])⟩
  refine ⟨hpath, fun {x y w₁ w₂} h ↦ ?_⟩
  induction h with
  | refl => exact SquareComplex.Homotopic.refl _
  | tail _ hs ih =>
    refine ih.trans ?_
    cases hs with
    | backtrack hb =>
      cases hb with
      | insert hp hs' heq =>
        rw [SquareComplex.homotopic_def]
        simpa [List.map_append, hopp] using Relation.ReflTransGen.single
          (.backtrack (SquareComplex.BacktrackStep.insert (hpath hp) (hpath hs')
            (congrArg (fun z : { z // z ∈ Set.univ } ↦ mapV z.1) heq)))
      | delete hp hs' heq =>
        rw [SquareComplex.homotopic_def]
        simpa [List.map_append, hopp] using Relation.ReflTransGen.single
          (.backtrack (SquareComplex.BacktrackStep.delete (hpath hp) (hpath hs')
            (congrArg (fun z : { z // z ∈ Set.univ } ↦ mapV z.1) heq)))
    | squareFlip hp hf =>
      cases hf with
      | flip p s hq =>
        rw [SquareComplex.homotopic_def]
        simpa [List.map_append, hopp] using Relation.ReflTransGen.single
          (.squareFlip (by simpa [List.map_append] using hpath hp)
            (.flip (p.map mapE) (s.map mapE) (hsq hq)))

private lemma exists_cubePath {X : AbstractCubeComplex V} {σ : Finset V} (hσ : σ ∈ X)
    {u v : V} (hu : u ∈ σ) (hv : v ∈ σ) :
    ∃ w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 },
      X.toSquareComplex.IsPath u w v ∧ ∀ a ∈ w, a.1.1 ∈ σ ∧ a.1.2 ∈ σ := by
  classical
  obtain ⟨e, he⟩ := exists_coordEquiv hσ
  obtain ⟨w', hw'⟩ := SquareComplex.reachable_iff_exists_isPath.mp
    ((SquareComplex.isCATZero_cubeSquareComplex (X.cubeDim σ)).simplyConnected.1
      ⟨e ⟨u, hu⟩, trivial⟩ ⟨e ⟨v, hv⟩, trivial⟩)
  have hmap := (cubeSquareComplex_map_homotopic he).1 hw'
  simp only [Equiv.symm_apply_apply] at hmap
  refine ⟨w'.map _, hmap, fun a ha ↦ ?_⟩
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
  exact ⟨(e.symm q.src).2, (e.symm (SquareComplex.flipBit q.src q.dir)).2⟩

private lemma lift_cubePath {X : AbstractCubeComplex V} {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    {x y : V} (hx : x ∈ σ) (hy : y ∈ σ)
    (w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 })
    (hw : X.toSquareComplex.IsPath x w y) (hsub : ∀ b ∈ w, b.1.1 ∈ σ ∧ b.1.2 ∈ σ) :
    ∃ w' : List (SquareComplex.CubeEdge (X.cubeDim σ) Set.univ),
      (SquareComplex.cubeSquareComplex (X.cubeDim σ)).IsPath
        ⟨e ⟨x, hx⟩, trivial⟩ w' ⟨e ⟨y, hy⟩, trivial⟩ ∧
      w'.map (fun q ↦ ⟨((e.symm q.src).1, (e.symm (SquareComplex.flipBit q.src q.dir)).1),
        (adj_in_cube_iff he (e.symm q.src).2
          (e.symm (SquareComplex.flipBit q.src q.dir)).2).mpr ⟨q.dir, by simp⟩⟩) = w := by
  induction w generalizing x with
  | nil => obtain rfl : x = y := hw; exact ⟨[], rfl, rfl⟩
  | cons b s ih =>
    rcases hw with ⟨rfl, hs⟩
    have hb2 : b.1.2 ∈ σ := (hsub b List.mem_cons_self).2
    obtain ⟨i, hi⟩ := (adj_in_cube_iff he hx hb2).mp b.2
    have hi' : SquareComplex.flipBit (e ⟨b.1.1, hx⟩) i = e ⟨b.1.2, hb2⟩ := hi.symm
    obtain ⟨s', hs', hmap⟩ := ih hb2 hs (fun c hc ↦ hsub c (List.mem_cons_of_mem _ hc))
    have htgt : (SquareComplex.cubeSquareComplex (X.cubeDim σ)).tgt
        ⟨e ⟨b.1.1, hx⟩, i, trivial, trivial⟩ = ⟨e ⟨b.1.2, hb2⟩, trivial⟩ :=
      Subtype.ext hi'
    refine ⟨⟨e ⟨b.1.1, hx⟩, i, trivial, trivial⟩ :: s',
      SquareComplex.isPath_cons.mpr ⟨rfl, htgt ▸ hs'⟩, ?_⟩
    refine congrArg₂ List.cons (Subtype.ext (Prod.ext (by simp) ?_)) hmap
    exact congrArg Subtype.val (e.symm_apply_eq.mpr hi')

private lemma homotopic_of_subset_cube {X : AbstractCubeComplex V} {σ : Finset V} (hσ : σ ∈ X)
    {u v : V} {w₁ w₂ : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (h₁ : X.toSquareComplex.IsPath u w₁ v) (h₂ : X.toSquareComplex.IsPath u w₂ v)
    (hs₁ : ∀ a ∈ w₁, a.1.1 ∈ σ ∧ a.1.2 ∈ σ) (hs₂ : ∀ a ∈ w₂, a.1.1 ∈ σ ∧ a.1.2 ∈ σ) :
    X.toSquareComplex.Homotopic u v w₁ w₂ := by
  classical
  have endpts : ∀ {x y : V} {w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }},
      X.toSquareComplex.IsPath x w y → (∀ a ∈ w, a.1.1 ∈ σ ∧ a.1.2 ∈ σ) →
      w ≠ [] → x ∈ σ ∧ y ∈ σ := by
    intro x y w; induction w generalizing x with
    | nil => intro _ _ hne; exact absurd rfl hne
    | cons a t ih =>
      intro hw hs _
      refine ⟨hw.1 ▸ (hs a List.mem_cons_self).1, ?_⟩
      by_cases ht : t = []
      · subst ht; exact hw.2 ▸ (hs a List.mem_cons_self).2
      · exact (ih hw.2 (fun c hc ↦ hs c (List.mem_cons_of_mem _ hc)) ht).2
  by_cases h1 : w₁ = [] <;> by_cases h2 : w₂ = []
  · subst h1 h2; exact .refl _
  · obtain ⟨hu, hv⟩ := endpts h₂ hs₂ h2
    obtain ⟨e, he⟩ := exists_coordEquiv hσ
    obtain ⟨w₁', hw₁', hm1⟩ := lift_cubePath he hu hv w₁ h₁ hs₁
    obtain ⟨w₂', hw₂', hm2⟩ := lift_cubePath he hu hv w₂ h₂ hs₂
    have hhom := (SquareComplex.isCATZero_cubeSquareComplex
      (X.cubeDim σ)).simplyConnected.homotopic_of_isPath hw₁' hw₂'
    simpa [hm1, hm2] using (cubeSquareComplex_map_homotopic he).2 hhom
  all_goals
  · obtain ⟨hu, hv⟩ := endpts h₁ hs₁ h1
    obtain ⟨e, he⟩ := exists_coordEquiv hσ
    obtain ⟨w₁', hw₁', hm1⟩ := lift_cubePath he hu hv w₁ h₁ hs₁
    obtain ⟨w₂', hw₂', hm2⟩ := lift_cubePath he hu hv w₂ h₂ hs₂
    have hhom := (SquareComplex.isCATZero_cubeSquareComplex
      (X.cubeDim σ)).simplyConnected.homotopic_of_isPath hw₁' hw₂'
    simpa [hm1, hm2] using (cubeSquareComplex_map_homotopic he).2 hhom

private lemma homotopic_of_inter_cube {X : AbstractCubeComplex V} {σ τ : Finset V}
    (hσ : σ ∈ X) (hτ : τ ∈ X) {u v : V}
    {w₁ w₂ : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (huσ : u ∈ σ) (hvσ : v ∈ σ) (huτ : u ∈ τ) (hvτ : v ∈ τ)
    (h₁ : X.toSquareComplex.IsPath u w₁ v) (h₂ : X.toSquareComplex.IsPath u w₂ v)
    (hs₁ : ∀ a ∈ w₁, a.1.1 ∈ σ ∧ a.1.2 ∈ σ) (hs₂ : ∀ a ∈ w₂, a.1.1 ∈ τ ∧ a.1.2 ∈ τ) :
    X.toSquareComplex.Homotopic u v w₁ w₂ := by
  classical
  have hinter := X.inter_mem hσ hτ ⟨u, Finset.mem_inter.mpr ⟨huσ, huτ⟩⟩
  obtain ⟨w₀, hw₀, hs₀⟩ := exists_cubePath hinter
    (Finset.mem_inter.mpr ⟨huσ, huτ⟩) (Finset.mem_inter.mpr ⟨hvσ, hvτ⟩)
  exact (homotopic_of_subset_cube hσ h₁ hw₀ hs₁ fun a ha ↦
      ⟨(Finset.mem_inter.mp (hs₀ a ha).1).1, (Finset.mem_inter.mp (hs₀ a ha).2).1⟩).trans
    (homotopic_of_subset_cube hτ hw₀ h₂ (fun a ha ↦
      ⟨(Finset.mem_inter.mp (hs₀ a ha).1).2, (Finset.mem_inter.mp (hs₀ a ha).2).2⟩) hs₂)

private noncomputable def minCube {X : AbstractCubeComplex V}
    (x : X.barycentricSubdivision.Realization) : { σ : Finset V // σ ∈ X } :=
  (Finset.exists_min_image x.1.support (fun τ ↦ τ.1.card)
    ((mem_barycentricSubdivision_iff.mp (support_mem X.barycentricSubdivision x)).1)).choose

private lemma minCube_le_of_mem_openStar {X : AbstractCubeComplex V}
    {x : X.barycentricSubdivision.Realization} {σ : { s : Finset V // s ∈ X }}
    (hx : x ∈ X.barycentricSubdivision.openStarRealization σ) : minCube x ≤ σ := by
  have hsupp := support_mem X.barycentricSubdivision x
  have hspec := (Finset.exists_min_image x.1.support (fun τ ↦ τ.1.card)
    (mem_barycentricSubdivision_iff.mp hsupp).1).choose_spec
  have hσ_supp : σ ∈ x.1.support :=
    (X.barycentricSubdivision.mem_openStarRealization_iff_mem_support).mp hx
  have hchain := (mem_barycentricSubdivision_iff.mp hsupp).2
  rcases hchain.total hspec.1 hσ_supp with hle | hge
  · exact hle
  · exact (Finset.eq_of_subset_of_card_le hge (hspec.2 σ hσ_supp)).symm.le

private noncomputable def repVertex (X : AbstractCubeComplex V)
    (x : X.barycentricSubdivision.Realization) : V :=
  (X.nonempty_of_mem (minCube x).2).choose

private lemma repVertex_mem_of_openStar {X : AbstractCubeComplex V}
    {x : X.barycentricSubdivision.Realization} {σ : { s : Finset V // s ∈ X }}
    (hx : x ∈ X.barycentricSubdivision.openStarRealization σ) : repVertex X x ∈ σ.1 :=
  minCube_le_of_mem_openStar hx (X.nonempty_of_mem (minCube x).2).choose_spec

private lemma repVertex_vertex {X : AbstractCubeComplex V} (v : V) :
    repVertex X (X.barycentricSubdivision.vertex ⟨{v}, X.singleton_mem v⟩) = v := by
  have hmem : X.barycentricSubdivision.vertex ⟨{v}, X.singleton_mem v⟩ ∈
      X.barycentricSubdivision.openStarRealization ⟨{v}, X.singleton_mem v⟩ := by
    simp
  simpa using repVertex_mem_of_openStar hmem

private lemma continuous_standardSimplex_lineMap {ι : Type*} {σ : Finset ι}
    (a b : StandardSimplex σ) : Continuous (StandardSimplex.lineMap a b) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun i ↦ Continuous.congr (f := fun t : unitInterval ↦
      (1 - (t : ℝ)) * a.1 i + (t : ℝ) * b.1 i)
    ((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
      (continuous_subtype_val.mul continuous_const)) fun t ↦ ?_
  simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul]

private noncomputable def edgePath (X : AbstractCubeComplex V)
    (e : { p : V × V // X.oneSkeleton.Adj p.1 p.2 }) :
    Path (X.barycentricSubdivision.vertex ⟨{e.1.1}, X.singleton_mem e.1.1⟩)
      (X.barycentricSubdivision.vertex ⟨{e.1.2}, X.singleton_mem e.1.2⟩) :=
  let : DecidableEq { s : Finset V // s ∈ X } := Classical.decEq _
  let u := e.1.1
  let v := e.1.2
  let σu : { s : Finset V // s ∈ X } := ⟨{u}, X.singleton_mem u⟩
  let σv : { s : Finset V // s ∈ X } := ⟨{v}, X.singleton_mem v⟩
  let σe : { s : Finset V // s ∈ X } := ⟨{u, v}, (oneSkeleton_adj.mp e.2).2⟩
  let f1 : Finset { s : Finset V // s ∈ X } := {σu, σe}
  let f2 : Finset { s : Finset V // s ∈ X } := {σe, σv}
  have hf1 : f1 ∈ X.barycentricSubdivision := by
    refine mem_barycentricSubdivision_iff.mpr ⟨Finset.insert_nonempty _ _, fun a ha b hb _ ↦ ?_⟩
    simp only [f1, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .inl le_rfl
    · exact .inl (Finset.singleton_subset_iff.mpr (by simp [σe]))
    · exact .inr (Finset.singleton_subset_iff.mpr (by simp [σe]))
    · exact .inl le_rfl
  have hf2 : f2 ∈ X.barycentricSubdivision := by
    refine mem_barycentricSubdivision_iff.mpr ⟨Finset.insert_nonempty _ _, fun a ha b hb _ ↦ ?_⟩
    simp only [f2, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .inl le_rfl
    · exact .inr (Finset.singleton_subset_iff.mpr (by simp [σe]))
    · exact .inl (Finset.singleton_subset_iff.mpr (by simp [σe]))
    · exact .inl le_rfl
  let pt {f : Finset { s : Finset V // s ∈ X }} (s : { s : Finset V // s ∈ X }) (hs : s ∈ f) :
      StandardSimplex f :=
    ⟨Finsupp.single s 1, subset_convexHull _ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))⟩
  let p1 : Path (X.barycentricSubdivision.vertex σu) (X.barycentricSubdivision.vertex σe) :=
    { toFun := fun t ↦ X.barycentricSubdivision.faceInclusion ⟨f1, hf1⟩
        (StandardSimplex.lineMap (pt σu (by simp [f1])) (pt σe (by simp [f1])) t)
      continuous_toFun := (X.barycentricSubdivision.continuous_faceInclusion ⟨f1, hf1⟩).comp
        (continuous_standardSimplex_lineMap _ _)
      source' := Subtype.ext (by simp [pt])
      target' := Subtype.ext (by simp [pt]) }
  let p2 : Path (X.barycentricSubdivision.vertex σe) (X.barycentricSubdivision.vertex σv) :=
    { toFun := fun t ↦ X.barycentricSubdivision.faceInclusion ⟨f2, hf2⟩
        (StandardSimplex.lineMap (pt σe (by simp [f2])) (pt σv (by simp [f2])) t)
      continuous_toFun := (X.barycentricSubdivision.continuous_faceInclusion ⟨f2, hf2⟩).comp
        (continuous_standardSimplex_lineMap _ _)
      source' := Subtype.ext (by simp [pt])
      target' := Subtype.ext (by simp [pt]) }
  p1.trans p2

private lemma repVertex_edgePath_mem {X : AbstractCubeComplex V}
    (e : { p : V × V // X.oneSkeleton.Adj p.1 p.2 }) (t : unitInterval) :
    repVertex X (edgePath X e t) = e.1.1 ∨ repVertex X (edgePath X e t) = e.1.2 := by
  have hsub_supp : ∀ τ ∈ (edgePath X e t).1.support,
      ∀ x ∈ τ.1, x = e.1.1 ∨ x = e.1.2 := by
    intro τ hτ x hx
    dsimp only [edgePath] at hτ
    rw [Path.trans_apply] at hτ
    split_ifs at hτ with ht <;>
    · change τ ∈ (X.barycentricSubdivision.faceInclusion _ _).1.support at hτ
      rw [faceInclusion_val] at hτ
      have hs := StandardSimplex.support_subset _ hτ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;>
        (simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto)
  have hmin := (X.nonempty_of_mem (minCube (edgePath X e t)).2).choose_spec
  have hmc_supp := (Finset.exists_min_image (edgePath X e t).1.support (fun τ ↦ τ.1.card)
    ((mem_barycentricSubdivision_iff.mp
      (support_mem X.barycentricSubdivision (edgePath X e t))).1)).choose_spec.1
  exact hsub_supp _ hmc_supp _ hmin

private noncomputable def walkPath (X : AbstractCubeComplex V) :
    ∀ {u v : V} (w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }),
      X.toSquareComplex.IsPath u w v →
      Path (X.barycentricSubdivision.vertex ⟨{u}, X.singleton_mem u⟩)
        (X.barycentricSubdivision.vertex ⟨{v}, X.singleton_mem v⟩)
  | _, _, [], hw => (show _ = _ from hw) ▸ Path.refl _
  | _, _, e :: w', hw => ((show e.1.1 = _ from hw.1) ▸ edgePath X e).trans (walkPath X w' hw.2)

private lemma walkPath_cons_of_le_half {X : AbstractCubeComplex V} {u v : V}
    (e : { p : V × V // X.oneSkeleton.Adj p.1 p.2 })
    (w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 })
    (hw : X.toSquareComplex.IsPath u (e :: w) v) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    walkPath X (e :: w) hw t =
      edgePath X e ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ := by
  rw [walkPath.eq_2]
  rcases hw with ⟨rfl, hw'⟩
  rw [Path.trans_apply]
  split_ifs
  rfl

private lemma walkPath_cons_of_half_le {X : AbstractCubeComplex V} {u v : V}
    (e : { p : V × V // X.oneSkeleton.Adj p.1 p.2 })
    (w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 })
    (hw : X.toSquareComplex.IsPath u (e :: w) v) (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    walkPath X (e :: w) hw t =
      walkPath X w hw.2 ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ := by
  by_cases hlt : (t : ℝ) ≤ 1 / 2
  · have h1 : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, hlt⟩⟩ :
        unitInterval) = 1 := Subtype.ext (show 2 * (t : ℝ) = 1 by linarith)
    have h2 : (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ :
        unitInterval) = 0 := Subtype.ext (show 2 * (t : ℝ) - 1 = 0 by linarith)
    rw [walkPath_cons_of_le_half e w hw t hlt, h1, h2, Path.target, Path.source]
    rcases hw with ⟨rfl, hw'⟩; rfl
  · rw [walkPath.eq_2]
    rcases hw with ⟨rfl, hw'⟩
    rw [Path.trans_apply]
    split_ifs
    rfl

private lemma hI_pt {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) : ((a : ℝ) / b) ∈ unitInterval :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hab) (by positivity)⟩

private def concatRange {E : Type*} (a : ℕ) : ℕ → (ℕ → List E) → List E
  | 0, _ => []
  | n + 1, p => p a ++ concatRange (a + 1) n p

private lemma concatRange_add {E : Type*} (a m n : ℕ) (p : ℕ → List E) :
    concatRange a (m + n) p = concatRange a m p ++ concatRange (a + m) n p := by
  induction m generalizing a with
  | zero => simp [concatRange]
  | succ m ih =>
    rw [Nat.succ_add, concatRange, concatRange, List.append_assoc, ih (a + 1),
      Nat.add_assoc a 1 m, Nat.add_comm 1 m]

private lemma concatRange_shift {E : Type*} (a n : ℕ) (p : ℕ → List E) :
    concatRange a n p = concatRange 0 n (fun k ↦ p (a + k)) := by
  induction n generalizing a p with
  | zero => rfl
  | succ n ih =>
    simp only [concatRange, Nat.add_zero]
    rw [ih (a + 1), show (0 : ℕ) + 1 = 1 from rfl, ih 1 (fun k ↦ p (a + k))]
    congr 1
    exact congrArg (concatRange 0 n) (funext fun k ↦ by congr 1; omega)

private lemma isPath_concatRange {X : AbstractCubeComplex V}
    (v : ℕ → V) (p : ℕ → List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }) :
    ∀ a n : ℕ, (∀ k, a ≤ k → k < a + n → X.toSquareComplex.IsPath (v k) (p k) (v (k + 1))) →
      X.toSquareComplex.IsPath (v a) (concatRange a n p) (v (a + n)) := by
  intro a n; induction n generalizing a with
  | zero => intro _; simp [concatRange]
  | succ n ih =>
    intro h
    have ha := h a le_rfl (by omega)
    have hrest := ih (a + 1) fun k hk1 hk2 ↦ h k (by omega) (by omega)
    simpa [concatRange, Nat.add_assoc, Nat.add_comm 1 n] using ha.append hrest

private lemma homotopic_concatRange_congr {X : AbstractCubeComplex V}
    (v : ℕ → V) (p q : ℕ → List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }) :
    ∀ a n : ℕ,
      (∀ k, a ≤ k → k < a + n → X.toSquareComplex.Homotopic (v k) (v (k + 1)) (p k) (q k)) →
      (∀ k, a ≤ k → k < a + n → X.toSquareComplex.IsPath (v k) (q k) (v (k + 1))) →
      X.toSquareComplex.Homotopic (v a) (v (a + n)) (concatRange a n p) (concatRange a n q) := by
  intro a n; induction n generalizing a with
  | zero => intro _ _; dsimp only [concatRange]; rw [Nat.add_zero]; exact .refl _
  | succ n ih =>
    intro hh hq
    have hh_a := hh a le_rfl (by omega)
    have hq_a := hq a le_rfl (by omega)
    have hh_r := ih (a + 1) (fun k hk1 hk2 ↦ hh k (by omega) (by omega))
      (fun k hk1 hk2 ↦ hq k (by omega) (by omega))
    have hp_r := isPath_concatRange v p (a + 1) n fun k hk1 hk2 ↦
      (hh k (by omega) (by omega)).isPath_iff.mpr (hq k (by omega) (by omega))
    simpa [concatRange, Nat.add_assoc, Nat.add_comm 1 n] using hh_a.append hh_r hq_a hp_r

private lemma subset_concatRange {E' : Type*} {p : ℕ → List E'} {P : E' → Prop} :
    ∀ a n : ℕ, (∀ k, a ≤ k → k < a + n → ∀ e ∈ p k, P e) →
      ∀ e ∈ concatRange a n p, P e := by
  intro a n; induction n generalizing a with
  | zero => intro _ e he; simp [concatRange] at he
  | succ n ih =>
    intro h e he; simp only [concatRange, List.mem_append] at he
    rcases he with he | he
    · exact h a le_rfl (by omega) e he
    · exact ih (a + 1) (fun k hk1 hk2 ↦ h k (by omega) (by omega)) e he

private lemma walkPath_row_homotopic {X : AbstractCubeComplex V} :
    ∀ {u v : V} (w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 })
      (hw : X.toSquareComplex.IsPath u w v) (N₀ : ℕ) (hN₀ : 0 < N₀)
      (vert : ℕ → V)
      (hvert : ∀ (k : ℕ) (hk : k ≤ 2 ^ w.length * N₀),
        vert k = repVertex X (walkPath X w hw ⟨(k : ℝ) / ((2 ^ w.length * N₀ : ℕ) : ℝ),
          hI_pt hk (Nat.mul_pos (Nat.pow_pos (by decide)) hN₀)⟩))
      (p : ℕ → List { p : V × V // X.oneSkeleton.Adj p.1 p.2 })
      (hp : ∀ k < 2 ^ w.length * N₀,
        X.toSquareComplex.IsPath (vert k) (p k) (vert (k + 1)) ∧
        ∃ σ ∈ X, vert k ∈ σ ∧ vert (k + 1) ∈ σ ∧ ∀ a ∈ p k, a.1.1 ∈ σ ∧ a.1.2 ∈ σ),
      X.toSquareComplex.Homotopic u v (concatRange 0 (2 ^ w.length * N₀) p) w := by
  intro u v w; induction w generalizing u with
  | nil =>
    intro hw N₀ hN₀ vert hvert p hp
    have hu : u = v := hw
    subst hu
    simp only [List.length_nil, pow_zero, one_mul] at hvert hp ⊢
    have hv_eq : ∀ k ≤ N₀, vert k = u := fun k hk ↦ by
      rw [hvert k hk]; simp [walkPath, repVertex_vertex]
    have hnil_p : X.toSquareComplex.IsPath u [] u := rfl
    have hstep : ∀ n ≤ N₀, X.toSquareComplex.Homotopic u u (concatRange 0 n p) [] := by
      intro n hn; induction n with
      | zero => exact .refl _
      | succ n ih =>
        have hn' : n ≤ N₀ := Nat.le_of_succ_le hn
        obtain ⟨hpn, σ, hσ, _, _, hsub⟩ := hp n hn
        have hpn' : X.toSquareComplex.IsPath u (p n) u := by
          rwa [hv_eq n hn', hv_eq (n + 1) hn] at hpn
        have hhom_n := homotopic_of_subset_cube hσ hpn' hnil_p
          hsub fun a ha ↦ (False.elim (by simp at ha))
        have ih' := ih hn'
        rw [concatRange_add, Nat.zero_add]
        dsimp only [concatRange]; rw [List.append_nil]
        simpa only [List.append_nil] using ih'.append hhom_n hnil_p hpn'
    exact hstep N₀ le_rfl
  | cons e w' ih =>
    intro hw N₀ hN₀ vert hvert p hp
    let M := 2 ^ w'.length * N₀
    have hM_pos : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide)) hN₀
    have hN_eq : 2 ^ (e :: w').length * N₀ = 2 * M := by
      simp [M, List.length_cons, pow_succ']; ring
    rw [hN_eq, show 2 * M = M + M by omega, concatRange_add, Nat.zero_add]
    have hfirst_vert : ∀ (k : ℕ) (hk : k ≤ M),
        vert k = repVertex X (edgePath X e ⟨(k : ℝ) / M, hI_pt hk hM_pos⟩) := by
      intro k hk
      rw [hvert k (by rw [hN_eq]; omega)]
      have hle : ((k : ℝ) / ((2 ^ (e :: w').length * N₀ : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [hN_eq]; push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (k : ℝ) ≤ M := by exact_mod_cast hk
        linarith
      rw [walkPath_cons_of_le_half e w' hw _ hle]
      congr 2; apply Subtype.ext
      change 2 * ((k : ℝ) / ((2 ^ (e :: w').length * N₀ : ℕ) : ℝ)) = (k : ℝ) / (M : ℝ)
      rw [hN_eq]; push_cast; field_simp
    have hfirst_mem : ∀ k ≤ M, vert k ∈ ({e.1.1, e.1.2} : Finset V) := fun k hk ↦ by
      rw [hfirst_vert k hk]; simpa using repVertex_edgePath_mem e _
    have hfirst_u : vert 0 = u := by
      rw [hfirst_vert 0 (Nat.zero_le M)]
      have h0 : (⟨((0 : ℕ) : ℝ) / M, hI_pt (Nat.zero_le M) hM_pos⟩ : unitInterval) = 0 :=
        Subtype.ext (by simp)
      rw [h0, Path.source, repVertex_vertex]; exact hw.1
    have hfirst_mid : vert M = e.1.2 := by
      rw [hfirst_vert M le_rfl]
      have h1 : (⟨(M : ℝ) / M, hI_pt le_rfl hM_pos⟩ : unitInterval) = 1 :=
        Subtype.ext (div_self (by positivity))
      rw [h1, Path.target, repVertex_vertex]
    have hq_ex : ∀ k, k < M → ∃ q : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 },
        X.toSquareComplex.IsPath (vert k) q (vert (k + 1)) ∧
        ∀ a ∈ q, a.1.1 ∈ ({e.1.1, e.1.2} : Finset V) ∧
          a.1.2 ∈ ({e.1.1, e.1.2} : Finset V) := fun k hk ↦
      exists_cubePath (oneSkeleton_adj.mp e.2).2 (hfirst_mem k hk.le) (hfirst_mem (k + 1) hk)
    let q (k : ℕ) : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 } :=
      if hk : k < M then (hq_ex k hk).choose else []
    have hq_spec : ∀ k < M, X.toSquareComplex.IsPath (vert k) (q k) (vert (k + 1)) ∧
        ∀ a ∈ q k, a.1.1 ∈ ({e.1.1, e.1.2} : Finset V) ∧
          a.1.2 ∈ ({e.1.1, e.1.2} : Finset V) := fun k hk ↦ by
      simpa [q, hk] using (hq_ex k hk).choose_spec
    have hfirst_hom1 : X.toSquareComplex.Homotopic (vert 0) (vert M)
        (concatRange 0 M p) (concatRange 0 M q) := by
      simpa only [Nat.zero_add] using homotopic_concatRange_congr vert p q 0 M (fun k _ hk ↦ by
          obtain ⟨hpk, σ, hσ, hk1, hk2, hsub⟩ := hp k (by rw [hN_eq]; omega)
          exact homotopic_of_inter_cube hσ (oneSkeleton_adj.mp e.2).2 hk1 hk2
            (hfirst_mem k (by omega)) (hfirst_mem (k + 1) (by omega)) hpk
            (hq_spec k (by omega)).1 hsub (hq_spec k (by omega)).2)
        (fun k _ hk ↦ (hq_spec k (by omega)).1)
    have hfirst_hom2 : X.toSquareComplex.Homotopic u e.1.2 (concatRange 0 M q) [e] := by
      have hqp : X.toSquareComplex.IsPath u (concatRange 0 M q) e.1.2 := by
        simpa [hfirst_u, hfirst_mid] using
          isPath_concatRange vert q 0 M fun k _ hk ↦ (hq_spec k (by omega)).1
      refine homotopic_of_subset_cube (oneSkeleton_adj.mp e.2).2 hqp ⟨hw.1, rfl⟩
        (subset_concatRange 0 M fun k _ hk ↦ (hq_spec k (by omega)).2) fun a ha ↦ ?_
      simp only [List.mem_singleton] at ha; subst ha; simp
    have hfirst_hom : X.toSquareComplex.Homotopic u e.1.2 (concatRange 0 M p) [e] := by
      rw [hfirst_u, hfirst_mid] at hfirst_hom1
      exact hfirst_hom1.trans hfirst_hom2
    have hsecond_vert : ∀ (k : ℕ) (hk : k ≤ M),
        vert (M + k) = repVertex X (walkPath X w' hw.2 ⟨(k : ℝ) / M, hI_pt hk hM_pos⟩) := by
      intro k hk
      rw [hvert (M + k) (by rw [hN_eq]; omega)]
      have hge : 1 / 2 ≤ ((M + k : ℕ) : ℝ) / ((2 ^ (e :: w').length * N₀ : ℕ) : ℝ) := by
        rw [hN_eq]; push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      rw [walkPath_cons_of_half_le e w' hw _ hge]
      congr 2; apply Subtype.ext
      change 2 * (((M + k : ℕ) : ℝ) / ((2 ^ (e :: w').length * N₀ : ℕ) : ℝ)) - 1 =
        (k : ℝ) / (M : ℝ)
      rw [hN_eq]; push_cast; field_simp; ring
    have hsecond_hom : X.toSquareComplex.Homotopic e.1.2 v
        (concatRange M M p) w' := by
      rw [concatRange_shift]
      refine ih hw.2 N₀ hN₀ (fun k ↦ vert (M + k)) hsecond_vert (fun k ↦ p (M + k))
        fun k hk ↦ ?_
      simpa [Nat.add_assoc] using hp (M + k) (by rw [hN_eq]; omega)
    have hsecond_end : vert (M + M) = v := by
      rw [hsecond_vert M le_rfl]
      have h1 : (⟨(M : ℝ) / M, hI_pt le_rfl hM_pos⟩ : unitInterval) = 1 :=
        Subtype.ext (div_self (by positivity))
      rw [h1, Path.target, repVertex_vertex]
    have hsecond_path : X.toSquareComplex.IsPath e.1.2 (concatRange M M p) v := by
      rw [concatRange_shift]
      have hp0 := isPath_concatRange (fun k ↦ vert (M + k)) (fun k ↦ p (M + k)) 0 M fun k _ hk ↦ by
        simpa [Nat.add_assoc] using (hp (M + k) (by rw [hN_eq]; omega)).1
      simpa [Nat.add_zero, Nat.zero_add, hfirst_mid, hsecond_end] using hp0
    rw [show e :: w' = [e] ++ w' from rfl]
    exact hfirst_hom.append hsecond_hom ⟨hw.1, rfl⟩ hsecond_path

/-- If the geometric realization `|X.barycentricSubdivision|` is topologically simply connected,
then the associated combinatorial square complex `X.toSquareComplex` is combinatorially simply
connected. -/
theorem simplyConnectedSpace_realization_imp_toSquareComplex_isSimplyConnected
    {X : AbstractCubeComplex V}
    (hSC : SimplyConnectedSpace X.barycentricSubdivision.Realization) :
    X.toSquareComplex.IsSimplyConnected := by
  let K := X.barycentricSubdivision
  obtain ⟨hpc, hloops⟩ := simply_connected_iff_loops_nullhomotopic.mp hSC
  have hconn : X.oneSkeleton.Connected := by
    obtain ⟨x₀⟩ := hpc.nonempty
    have : Nonempty V := ⟨repVertex X x₀⟩
    refine ⟨fun u v ↦ ?_⟩
    let γ := hpc.somePath (K.vertex ⟨{u}, X.singleton_mem u⟩) (K.vertex ⟨{v}, X.singleton_mem v⟩)
    let U : { s : Finset V // s ∈ X } → Set unitInterval :=
      fun σ ↦ γ ⁻¹' K.openStarRealization σ
    obtain ⟨ε, hε, hleb⟩ := CompactSpace.lebesgue_number_lemma U
      (fun σ ↦ (K.isOpen_openStarRealization σ).preimage γ.continuous)
      (by rw [← Set.preimage_iUnion, K.iUnion_openStarRealization, Set.preimage_univ])
    obtain ⟨N, hN_pos, hN_lt⟩ : ∃ N : ℕ, 0 < N ∧ 1 / (N : ℝ) ≤ ε := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N + 1, Nat.succ_pos N, by exact_mod_cast hN.le⟩
    have hstep : ∀ (k : ℕ) (hk : k ≤ N), X.oneSkeleton.Reachable u
        (repVertex X (γ ⟨(k : ℝ) / N, hI_pt hk hN_pos⟩)) := by
      intro k hk; induction k with
      | zero =>
        have h0 : (⟨((0 : ℕ) : ℝ) / N, hI_pt (Nat.zero_le N) hN_pos⟩ : unitInterval) = 0 :=
          Subtype.ext (by simp)
        rw [h0, γ.source, repVertex_vertex]
      | succ k ih =>
        have hkN : k ≤ N := Nat.le_of_succ_le hk
        have hle_pt : (⟨(k : ℝ) / N, hI_pt hkN hN_pos⟩ : unitInterval) ≤
            ⟨((k + 1 : ℕ) : ℝ) / N, hI_pt hk hN_pos⟩ :=
          Subtype.mk_le_mk.mpr (div_le_div_of_nonneg_right (by norm_cast; omega) (by positivity))
        let S : Set unitInterval := Set.Icc
          ⟨(k : ℝ) / N, hI_pt hkN hN_pos⟩ ⟨((k + 1 : ℕ) : ℝ) / N, hI_pt hk hN_pos⟩
        have hS_ne : S.Nonempty := ⟨_, Set.left_mem_Icc.mpr hle_pt⟩
        have hS_diam : Metric.diam S ≤ ε := (Metric.diam_le_of_forall_dist_le
          (by positivity) fun x hx y hy ↦ by
            simp only [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
            have hle : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
            have hx1 : (k : ℝ) / N ≤ (x : ℝ) := hx.1
            have hx2 : (x : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N := hx.2
            have hy1 : (k : ℝ) / N ≤ (y : ℝ) := hy.1
            have hy2 : (y : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N := hy.2
            constructor <;> linarith).trans hN_lt
        obtain ⟨σ, hσ⟩ := hleb S hS_ne hS_diam
        have ha := repVertex_mem_of_openStar (hσ (Set.left_mem_Icc.mpr hle_pt))
        have hb := repVertex_mem_of_openStar (hσ (Set.right_mem_Icc.mpr hle_pt))
        obtain ⟨w, hw, _⟩ := exists_cubePath σ.2 ha hb
        exact (ih hkN).trans
          ⟨(X.toSquareComplex.walkOfIsPath hw).map
            ⟨id, fun h ↦ by rwa [← toSquareComplex_oneSkeleton]⟩⟩
    have hN1 : (⟨(N : ℝ) / N, hI_pt le_rfl hN_pos⟩ : unitInterval) = 1 :=
      Subtype.ext (div_self (by positivity))
    have h1 : γ 1 = K.vertex ⟨{v}, X.singleton_mem v⟩ := γ.target
    have h2 := hstep N le_rfl
    rwa [hN1, h1, repVertex_vertex] at h2
  obtain ⟨v₀⟩ := hconn.nonempty
  refine SquareComplex.isSimplyConnected_of_connected_basepoint (by simpa using hconn) v₀
    fun w hw ↦ ?_
  obtain ⟨H⟩ := hloops (K.vertex ⟨{v₀}, X.singleton_mem v₀⟩) (walkPath X w hw)
  let U : { s : Finset V // s ∈ X } → Set (unitInterval × unitInterval) :=
    fun σ ↦ H ⁻¹' K.openStarRealization σ
  obtain ⟨ε, hε, hleb⟩ := CompactSpace.lebesgue_number_lemma U
    (fun σ ↦ (K.isOpen_openStarRealization σ).preimage H.continuous)
    (by rw [← Set.preimage_iUnion, K.iUnion_openStarRealization, Set.preimage_univ])
  obtain ⟨N₀, hN₀_pos, hN₀_lt⟩ : ∃ N₀ : ℕ, 0 < N₀ ∧ 1 / ((2 ^ w.length * N₀ : ℕ) : ℝ) ≤ ε := by
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M + 1, Nat.succ_pos M, ?_⟩
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hM.le
    exact_mod_cast Nat.le_mul_of_pos_left (M + 1) (Nat.one_le_pow _ _ (by decide))
  let N := 2 ^ w.length * N₀
  have hN_pos : 0 < N := Nat.mul_pos (Nat.pow_pos (by decide)) hN₀_pos
  let pt (i : ℕ) : unitInterval :=
    if hi : i ≤ N then ⟨(i : ℝ) / N, hI_pt hi hN_pos⟩ else 1
  have pt_eq : ∀ {i : ℕ} (hi : i ≤ N), pt i = ⟨(i : ℝ) / N, hI_pt hi hN_pos⟩ :=
    fun hi ↦ by simp [pt, hi]
  have hpt_le : ∀ {i : ℕ}, i + 1 ≤ N → pt i ≤ pt (i + 1) := fun {i} hi ↦ by
    rw [pt_eq (Nat.le_of_succ_le hi), pt_eq hi]
    exact Subtype.mk_le_mk.mpr (div_le_div_of_nonneg_right (by norm_cast; omega) (by positivity))
  have hcell : ∀ i k : ℕ, i < N → k < N →
      ∃ σ : { s : Finset V // s ∈ X },
        (Set.Icc (pt i) (pt (i + 1)) ×ˢ Set.Icc (pt k) (pt (k + 1))) ⊆ U σ := by
    intro i k hi hk
    let S := Set.Icc (pt i) (pt (i + 1)) ×ˢ Set.Icc (pt k) (pt (k + 1))
    refine hleb S ⟨(pt i, pt k),
      Set.left_mem_Icc.mpr (hpt_le hi), Set.left_mem_Icc.mpr (hpt_le hk)⟩ ?_
    refine (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_).trans hN₀_lt
    rw [Prod.dist_eq, max_le_iff]
    simp only [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
    have hpi : (pt (i + 1) : ℝ) - (pt i : ℝ) = 1 / ((2 ^ w.length * N₀ : ℕ) : ℝ) := by
      rw [pt_eq hi, pt_eq hi.le]; dsimp only [N]; push_cast; ring
    have hpk : (pt (k + 1) : ℝ) - (pt k : ℝ) = 1 / ((2 ^ w.length * N₀ : ℕ) : ℝ) := by
      rw [pt_eq hk, pt_eq hk.le]; dsimp only [N]; push_cast; ring
    have hx11 : (pt i : ℝ) ≤ (x.1 : ℝ) := hx.1.1
    have hx12 : (x.1 : ℝ) ≤ (pt (i + 1) : ℝ) := hx.1.2
    have hy11 : (pt i : ℝ) ≤ (y.1 : ℝ) := hy.1.1
    have hy12 : (y.1 : ℝ) ≤ (pt (i + 1) : ℝ) := hy.1.2
    have hx21 : (pt k : ℝ) ≤ (x.2 : ℝ) := hx.2.1
    have hx22 : (x.2 : ℝ) ≤ (pt (k + 1) : ℝ) := hx.2.2
    have hy21 : (pt k : ℝ) ≤ (y.2 : ℝ) := hy.2.1
    have hy22 : (y.2 : ℝ) ≤ (pt (k + 1) : ℝ) := hy.2.2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let cellCube (i k : ℕ) (hi : i < N) (hk : k < N) : { s : Finset V // s ∈ X } :=
    (hcell i k hi hk).choose
  have hcell_sub (i k : ℕ) (hi : i < N) (hk : k < N) :
      (Set.Icc (pt i) (pt (i + 1)) ×ˢ Set.Icc (pt k) (pt (k + 1))) ⊆
        U (cellCube i k hi hk) := (hcell i k hi hk).choose_spec
  let vert (i k : ℕ) : V := repVertex X (H (pt i, pt k))
  have hvert_mem (i k : ℕ) (hi : i < N) (hk : k < N) :
      vert i k ∈ (cellCube i k hi hk).1 ∧
      vert (i + 1) k ∈ (cellCube i k hi hk).1 ∧
      vert i (k + 1) ∈ (cellCube i k hi hk).1 ∧
      vert (i + 1) (k + 1) ∈ (cellCube i k hi hk).1 :=
    ⟨repVertex_mem_of_openStar (hcell_sub i k hi hk
        ⟨Set.left_mem_Icc.mpr (hpt_le hi), Set.left_mem_Icc.mpr (hpt_le hk)⟩),
      repVertex_mem_of_openStar (hcell_sub i k hi hk
        ⟨Set.right_mem_Icc.mpr (hpt_le hi), Set.left_mem_Icc.mpr (hpt_le hk)⟩),
      repVertex_mem_of_openStar (hcell_sub i k hi hk
        ⟨Set.left_mem_Icc.mpr (hpt_le hi), Set.right_mem_Icc.mpr (hpt_le hk)⟩),
      repVertex_mem_of_openStar (hcell_sub i k hi hk
        ⟨Set.right_mem_Icc.mpr (hpt_le hi), Set.right_mem_Icc.mpr (hpt_le hk)⟩)⟩
  have hpt0 : pt 0 = 0 := Subtype.ext (by simp [pt_eq (Nat.zero_le N)])
  have hpt_ge : ∀ {i : ℕ}, N ≤ i → pt i = 1 := fun {i} hi ↦ by
    by_cases hle : i ≤ N
    · obtain rfl : i = N := le_antisymm hle hi
      exact Subtype.ext (by simp [pt_eq le_rfl, div_self (by positivity : (N : ℝ) ≠ 0)])
    · simp [pt, hle]
  have hvert_k0 (i : ℕ) : vert i 0 = v₀ := by
    simp only [vert, hpt0, Path.Homotopy.source]; exact repVertex_vertex v₀
  have hvert_kge (i k : ℕ) (hk : N ≤ k) : vert i k = v₀ := by
    simp only [vert, hpt_ge hk, Path.Homotopy.target]; exact repVertex_vertex v₀
  have hvert_ige (i k : ℕ) (hi : N ≤ i) : vert i k = v₀ := by
    have hev : H (1, pt k) = K.vertex ⟨{v₀}, X.singleton_mem v₀⟩ :=
      congrArg (fun p : Path _ _ ↦ p (pt k)) (Path.Homotopy.eval_one H)
    simp only [vert, hpt_ge hi, hev]; exact repVertex_vertex v₀
  have hhoriz_ex : ∀ (i k : ℕ) (hk : k < N),
      ∃ p : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 },
        X.toSquareComplex.IsPath (vert i k) p (vert i (k + 1)) ∧
        (N ≤ i → p = []) ∧
        (∀ a ∈ p, ∀ hi : i < N,
          a.1.1 ∈ (cellCube i k hi hk).1 ∧ a.1.2 ∈ (cellCube i k hi hk).1) := by
    intro i k hk
    by_cases hi : i < N
    · obtain ⟨p, hp, hsub⟩ := exists_cubePath (cellCube i k hi hk).2
        (hvert_mem i k hi hk).1 (hvert_mem i k hi hk).2.2.1
      exact ⟨p, hp, fun hle ↦ absurd hle (not_le_of_gt hi), fun a ha _ ↦ hsub a ha⟩
    · have hiN : N ≤ i := Nat.le_of_not_lt hi
      refine ⟨[], by simp [hvert_ige i _ hiN], fun _ ↦ rfl, fun _ _ hlt ↦ absurd hlt hi⟩
  let horiz (i k : ℕ) : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 } :=
    if hk : k < N then (hhoriz_ex i k hk).choose else []
  have hhoriz_path : ∀ i k : ℕ, k < N →
      X.toSquareComplex.IsPath (vert i k) (horiz i k) (vert i (k + 1)) := fun i k hk ↦ by
    simpa [horiz, hk] using (hhoriz_ex i k hk).choose_spec.1
  have hhoriz_N : ∀ {i k : ℕ}, N ≤ i → horiz i k = [] := fun {i k} hi ↦ by
    by_cases hk : k < N
    · simp only [horiz, hk, ↓reduceDIte]
      exact (hhoriz_ex i k hk).choose_spec.2.1 hi
    · simp [horiz, hk]
  have hhoriz_sub : ∀ {i k : ℕ} (hi : i < N) (hk : k < N), ∀ a ∈ horiz i k,
      a.1.1 ∈ (cellCube i k hi hk).1 ∧ a.1.2 ∈ (cellCube i k hi hk).1 := fun {i k} hi hk a ha ↦ by
    simp only [horiz, hk, ↓reduceDIte] at ha
    exact (hhoriz_ex i k hk).choose_spec.2.2 a ha hi
  have hvertP_ex : ∀ (i k : ℕ) (hi : i < N) (hk : k ≤ N),
      ∃ p : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 },
        X.toSquareComplex.IsPath (vert i k) p (vert (i + 1) k) ∧
        (k = 0 ∨ k = N → p = []) ∧
        (∀ a ∈ p, ∀ hk' : k < N, a.1.1 ∈ (cellCube i k hi hk').1 ∧
          a.1.2 ∈ (cellCube i k hi hk').1) := by
    intro i k hi hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨[], by simp [hvert_k0], fun _ ↦ rfl, fun _ h _ ↦ (List.not_mem_nil h).elim⟩
    · by_cases hkN : k = N
      · subst hkN
        exact ⟨[], by simp [hvert_kge _ N le_rfl],
          fun _ ↦ rfl, fun _ _ hlt ↦ absurd hlt (lt_irrefl N)⟩
      · have hk_lt : k < N := lt_of_le_of_ne hk hkN
        obtain ⟨p, hp, hsub⟩ := exists_cubePath (cellCube i k hi hk_lt).2
          (hvert_mem i k hi hk_lt).1 (hvert_mem i k hi hk_lt).2.1
        exact ⟨p, hp, fun h ↦ absurd h (not_or.mpr ⟨hk0, hkN⟩), fun a ha _ ↦ hsub a ha⟩
  let vertP (i k : ℕ) : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 } :=
    if h : i < N ∧ k ≤ N then (hvertP_ex i k h.1 h.2).choose else []
  have hvertP_path : ∀ {i k : ℕ}, i < N → k ≤ N →
      X.toSquareComplex.IsPath (vert i k) (vertP i k) (vert (i + 1) k) := fun {i k} hi hk ↦ by
    simpa [vertP, hi, hk] using (hvertP_ex i k hi hk).choose_spec.1
  have hvertP_zero : ∀ {i : ℕ}, i < N → vertP i 0 = [] := fun {i} hi ↦ by
    dsimp only [vertP]; split_ifs with h
    · exact (hvertP_ex i 0 h.1 h.2).choose_spec.2.1 (.inl rfl)
    · rfl
  have hvertP_N : ∀ {i : ℕ}, i < N → vertP i N = [] := fun {i} hi ↦ by
    dsimp only [vertP]; split_ifs with h
    · exact (hvertP_ex i N h.1 h.2).choose_spec.2.1 (.inr rfl)
    · rfl
  have hvertP_sub : ∀ {i k : ℕ} (hi : i < N) (hk : k < N), ∀ a ∈ vertP i k,
      a.1.1 ∈ (cellCube i k hi hk).1 ∧ a.1.2 ∈ (cellCube i k hi hk).1 := fun {i k} hi hk a ha ↦ by
    simp only [vertP, hi, hk.le, and_self, ↓reduceDIte] at ha
    exact (hvertP_ex i k hi hk.le).choose_spec.2.2 a ha hk
  have hcell_comm : ∀ {i k : ℕ} (hi : i < N) (hk : k < N),
      X.toSquareComplex.Homotopic (vert i k) (vert (i + 1) (k + 1))
        (horiz i k ++ vertP i (k + 1)) (vertP i k ++ horiz (i + 1) k) := by
    intro i k hi hk
    let σ := cellCube i k hi hk
    have hv := hvert_mem i k hi hk
    have hR : ∃ p', X.toSquareComplex.IsPath (vert i (k + 1)) p' (vert (i + 1) (k + 1)) ∧
        (∀ a ∈ p', a.1.1 ∈ σ.1 ∧ a.1.2 ∈ σ.1) ∧
        X.toSquareComplex.Homotopic (vert i (k + 1)) (vert (i + 1) (k + 1))
          (vertP i (k + 1)) p' := by
      by_cases hk1 : k + 1 < N
      · obtain ⟨p', hp', hsub'⟩ := exists_cubePath σ.2 hv.2.2.1 hv.2.2.2
        have hvk1 := hvert_mem i (k + 1) hi hk1
        refine ⟨p', hp', hsub', homotopic_of_inter_cube (cellCube i (k + 1) hi hk1).2 σ.2
          hvk1.1 hvk1.2.1 hv.2.2.1 hv.2.2.2 (hvertP_path hi hk) hp'
          (hvertP_sub hi hk1) hsub'⟩
      · have hN1 : k + 1 = N := by omega
        refine ⟨vertP i (k + 1), hvertP_path hi hk, fun a ha ↦ ?_, .refl _⟩
        have heq : vertP i (k + 1) = [] := hN1 ▸ hvertP_N hi
        simp [heq] at ha
    have hB : ∃ q', X.toSquareComplex.IsPath (vert (i + 1) k) q' (vert (i + 1) (k + 1)) ∧
        (∀ a ∈ q', a.1.1 ∈ σ.1 ∧ a.1.2 ∈ σ.1) ∧
        X.toSquareComplex.Homotopic (vert (i + 1) k) (vert (i + 1) (k + 1))
          (horiz (i + 1) k) q' := by
      by_cases hi1 : i + 1 < N
      · obtain ⟨q', hq', hsub'⟩ := exists_cubePath σ.2 hv.2.1 hv.2.2.2
        have hvi1 := hvert_mem (i + 1) k hi1 hk
        refine ⟨q', hq', hsub', homotopic_of_inter_cube (cellCube (i + 1) k hi1 hk).2 σ.2
          hvi1.1 hvi1.2.2.1 hv.2.1 hv.2.2.2 (hhoriz_path (i + 1) k hk) hq'
          (hhoriz_sub hi1 hk) hsub'⟩
      · have hN1 : N ≤ i + 1 := Nat.le_of_not_lt hi1
        refine ⟨horiz (i + 1) k, hhoriz_path (i + 1) k hk, fun a ha ↦ ?_, .refl _⟩
        simp [hhoriz_N hN1] at ha
    obtain ⟨p', hp', hsubp, hhomp⟩ := hR
    obtain ⟨q', hq', hsubq, hhomq⟩ := hB
    have h1 := hhomp.append_left (hhoriz_path i k hk)
    have h2 := homotopic_of_subset_cube σ.2
      ((hhoriz_path i k hk).append hp') ((hvertP_path hi hk.le).append hq')
      (fun a ha ↦ (List.mem_append.mp ha).elim (hhoriz_sub hi hk a) (hsubp a))
      (fun a ha ↦ (List.mem_append.mp ha).elim (hvertP_sub hi hk a) (hsubq a))
    have h3 := (hhomq.append_left (hvertP_path hi hk.le)).symm
    exact (h1.trans h2).trans h3
  have hrow_step : ∀ {i : ℕ} (hi : i < N) (n : ℕ) (hn : n ≤ N),
      X.toSquareComplex.Homotopic (vert i 0) (vert (i + 1) n)
        (concatRange 0 n (horiz i) ++ vertP i n)
        (vertP i 0 ++ concatRange 0 n (horiz (i + 1))) := by
    intro i hi n; induction n with
    | zero => intro _; simp only [concatRange, List.nil_append, List.append_nil]; exact .refl _
    | succ n ih =>
      intro hn
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      have hconcat_i : concatRange 0 (n + 1) (horiz i) =
          concatRange 0 n (horiz i) ++ horiz i n := by
        rw [concatRange_add, Nat.zero_add]; simp [concatRange]
      have hconcat_i1 : concatRange 0 (n + 1) (horiz (i + 1)) =
          concatRange 0 n (horiz (i + 1)) ++ horiz (i + 1) n := by
        rw [concatRange_add, Nat.zero_add]; simp [concatRange]
      have hpath_i :
          X.toSquareComplex.IsPath (vert i 0) (concatRange 0 n (horiz i)) (vert i n) := by
        have h := isPath_concatRange (vert i) (horiz i) 0 n fun k _ hk ↦ hhoriz_path i k (by omega)
        rwa [Nat.zero_add] at h
      have hc := (hcell_comm hi hn).append_left hpath_i
      have hih := (ih hn').append_right (hhoriz_path (i + 1) n hn)
      simp only [List.append_assoc] at hc hih ⊢
      rw [hconcat_i, hconcat_i1, List.append_assoc]
      exact hc.trans (by simpa [List.append_assoc] using hih)
  have hrow_eq : ∀ {i : ℕ} (hi : i < N),
      X.toSquareComplex.Homotopic v₀ v₀ (concatRange 0 N (horiz i))
        (concatRange 0 N (horiz (i + 1))) := fun {i} hi ↦ by
    have h := hrow_step hi N le_rfl
    simpa [hvert_k0, hvert_kge _ N le_rfl, hvertP_zero hi, hvertP_N hi] using h
  have hrow_all : ∀ n ≤ N,
      X.toSquareComplex.Homotopic v₀ v₀ (concatRange 0 N (horiz 0))
        (concatRange 0 N (horiz n)) := by
    intro n; induction n with
    | zero => intro _; exact .refl _
    | succ n ih => intro hn; exact (ih (Nat.le_of_succ_le hn)).trans (hrow_eq hn)
  have hrowN : concatRange 0 N (horiz N) = [] := by
    have go : ∀ a n : ℕ, concatRange a n (horiz N) = [] := by
      intro a n; induction n generalizing a with
      | zero => rfl
      | succ n ih => simp [concatRange, hhoriz_N (le_rfl : N ≤ N), ih]
    exact go 0 N
  have hrow0_nil : X.toSquareComplex.Homotopic v₀ v₀ (concatRange 0 N (horiz 0)) [] :=
    hrowN ▸ hrow_all N le_rfl
  have hrow0_w : X.toSquareComplex.Homotopic v₀ v₀ (concatRange 0 N (horiz 0)) w := by
    refine walkPath_row_homotopic w hw N₀ hN₀_pos (vert 0) (fun k hk ↦ ?_) (horiz 0) fun k hk ↦ ?_
    · have hev : H (0, ⟨(k : ℝ) / N, hI_pt hk hN_pos⟩) =
          walkPath X w hw ⟨(k : ℝ) / N, hI_pt hk hN_pos⟩ :=
        congrArg (fun p : Path _ _ ↦ p _) (Path.Homotopy.eval_zero H)
      simp only [vert, hpt0, pt_eq hk]
      rw [hev]
    · exact ⟨hhoriz_path 0 k hk, (cellCube 0 k hN_pos hk).1, (cellCube 0 k hN_pos hk).2,
        (hvert_mem 0 k hN_pos hk).1, (hvert_mem 0 k hN_pos hk).2.2.1, hhoriz_sub hN_pos hk⟩
  exact hrow0_w.symm.trans hrow0_nil

end SimplyConnectedBridge

end AbstractCubeComplex
