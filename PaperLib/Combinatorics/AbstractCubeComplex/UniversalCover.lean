module

public import PaperLib.Combinatorics.AbstractCubeComplex.SimplyConnected
public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Median

/-!
# Combinatorial Universal Cover of an Abstract Cube Complex

This module constructs the combinatorial universal cover `universalCover X v₀` of an abstract cube
complex `X` based at a vertex `v₀ : V`, using equivalence classes of edge paths in
`X.toSquareComplex` up to combinatorial homotopy (`SquareComplex.Homotopic`).

## Main declarations

- **Universal cover vertices & paths**: `AbstractCubeComplex.UniversalCoverVertex`,
  `AbstractCubeComplex.UniversalCoverVertex.base`, `AbstractCubeComplex.UniversalCoverVertex.proj`,
  `AbstractCubeComplex.UniversalCoverVertex.liftEndpoint`.
- **Universal cover cube complex**: `AbstractCubeComplex.universalCover`,
  `AbstractCubeComplex.mem_universalCover_iff`,
  `AbstractCubeComplex.oneSkeleton_universalCover_adj_iff`,
  `AbstractCubeComplex.universalCover_isLocallyFiveLarge`.
- **CAT(0) and median structure**:
  `AbstractCubeComplex.isSimplyConnected_toSquareComplex_universalCover`,
  `AbstractCubeComplex.isCATZero_toSquareComplex_universalCover`,
  `AbstractCubeComplex.isMedianGraph_oneSkeleton_universalCover`,
  `AbstractCubeComplex.boundsSquare_of_fourCycle_universalCover`.
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex
open PaperLib (SquareComplex)

namespace AbstractCubeComplex

section UniversalCover

private abbrev Edge {V : Type*} (X : AbstractCubeComplex V) :=
  { p : V × V // X.oneSkeleton.Adj p.1 p.2 }

/-! ### 1. Cube Paths and Homotopy inside a Single Cube -/

section CubePaths
variable {V : Type*}

private lemma cubeSquareComplex_map_homotopic {X : AbstractCubeComplex V} {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b })) :
    let mapV := fun y : Fin (X.cubeDim σ) → Bool ↦ (e.symm y).1
    let mapE : SquareComplex.CubeEdge (X.cubeDim σ) Set.univ → Edge X := fun q ↦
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

lemma exists_cubePath {X : AbstractCubeComplex V} {σ : Finset V} (hσ : σ ∈ X)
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
    {x y : V} (hx : x ∈ σ) (hy : y ∈ σ) (w : List (Edge X))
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
    {u v : V} {w₁ w₂ : List (Edge X)}
    (h₁ : X.toSquareComplex.IsPath u w₁ v) (h₂ : X.toSquareComplex.IsPath u w₂ v)
    (hs₁ : ∀ a ∈ w₁, a.1.1 ∈ σ ∧ a.1.2 ∈ σ) (hs₂ : ∀ a ∈ w₂, a.1.1 ∈ σ ∧ a.1.2 ∈ σ) :
    X.toSquareComplex.Homotopic u v w₁ w₂ := by
  classical
  have endpts : ∀ {x y : V} {w : List (Edge X)},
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

end CubePaths

/-! ### 2. Universal Cover Vertices and Cube Complex Structure -/

section CoverConstruction
variable {V : Type*}

/-- Directed edge path in `X.toSquareComplex` starting at `v₀` together with its terminal
vertex. -/
structure PathFrom {V : Type*} (X : AbstractCubeComplex V) (v₀ : V) where
  /-- Terminal vertex of the path. -/
  endpoint : V
  /-- Sequence of directed edges in `X.oneSkeleton`. -/
  path : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }
  /-- Proof that `path` is a valid edge path from `v₀` to `endpoint`. -/
  isPath : X.toSquareComplex.IsPath v₀ path endpoint

/-- Homotopy equivalence relation on `PathFrom X v₀`. -/
@[expose] def pathFromSetoid (X : AbstractCubeComplex V) (v₀ : V) : Setoid (PathFrom X v₀) where
  r p q := p.endpoint = q.endpoint ∧ X.toSquareComplex.Homotopic v₀ q.endpoint p.path q.path
  iseqv :=
    ⟨fun _ ↦ ⟨rfl, .refl _⟩,
     fun ⟨h, hhom⟩ ↦ ⟨h.symm, h ▸ hhom.symm⟩,
     fun ⟨h₁, hhom₁⟩ ⟨h₂, hhom₂⟩ ↦ ⟨h₁.trans h₂, (h₂ ▸ hhom₁).trans hhom₂⟩⟩

/-- Vertex type of the combinatorial universal cover of `(X, v₀)`: homotopy classes of edge paths
in `X.toSquareComplex` starting at `v₀`. -/
@[expose] def UniversalCoverVertex (X : AbstractCubeComplex V) (v₀ : V) : Type _ :=
  Quotient (pathFromSetoid X v₀)

namespace UniversalCoverVertex

/-- Basepoint of the universal cover `UniversalCoverVertex X v₀`, represented by the empty path. -/
@[expose] def base (X : AbstractCubeComplex V) (v₀ : V) : UniversalCoverVertex X v₀ :=
  Quotient.mk (pathFromSetoid X v₀) ⟨v₀, [], rfl⟩

instance (X : AbstractCubeComplex V) (v₀ : V) : Nonempty (UniversalCoverVertex X v₀) :=
  ⟨base X v₀⟩

/-- Covering projection `UniversalCoverVertex X v₀ → V` returning the terminal vertex. -/
@[expose] def proj {X : AbstractCubeComplex V} {v₀ : V} (x : UniversalCoverVertex X v₀) : V :=
  Quotient.liftOn x PathFrom.endpoint fun _ _ ⟨h, _⟩ ↦ h

@[simp] lemma proj_base (X : AbstractCubeComplex V) (v₀ : V) :
    (base X v₀).proj = v₀ := by
  unfold proj base; rfl

/-- Transport a point `x` of the universal cover along an edge path `w` in `X.toSquareComplex`
starting at `x.proj`. -/
@[expose] def liftEndpoint {X : AbstractCubeComplex V} {v₀ : V} (x : UniversalCoverVertex X v₀)
    {v : V} {w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (hw : X.toSquareComplex.IsPath x.proj w v) :
    UniversalCoverVertex X v₀ :=
  Quotient.hrecOn
    (motive := fun z : UniversalCoverVertex X v₀ ↦
      X.toSquareComplex.IsPath z.proj w v → UniversalCoverVertex X v₀)
    x
    (fun p hp ↦ Quotient.mk (pathFromSetoid X v₀) ⟨v, p.path ++ w, p.isPath.append hp⟩)
    (fun p q ⟨h, hhom⟩ ↦ by
      refine Function.hfunext (congrArg (fun u ↦ X.toSquareComplex.IsPath u w v) h)
        fun hp₁ hp₂ _ ↦ ?_
      refine heq_of_eq (Quotient.sound ⟨rfl, ?_⟩)
      exact hhom.append_right hp₂)
    hw

@[simp] lemma proj_liftEndpoint {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {v : V}
    {w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (hw : X.toSquareComplex.IsPath x.proj w v) :
    (x.liftEndpoint hw).proj = v := by
  unfold proj liftEndpoint
  induction x using Quotient.ind with
  | _ p => rfl

@[simp] lemma liftEndpoint_nil {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) :
    x.liftEndpoint (w := []) rfl = x := by
  unfold liftEndpoint
  induction x using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, by simp only [List.append_nil]; exact .refl _⟩

lemma liftEndpoint_append {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {m v : V}
    {w₁ w₂ : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (hw₁ : X.toSquareComplex.IsPath x.proj w₁ m)
    (hw₂ : X.toSquareComplex.IsPath m w₂ v) :
    x.liftEndpoint (hw₁.append hw₂) =
      (x.liftEndpoint hw₁).liftEndpoint (v := v) (w := w₂)
        (by rw [proj_liftEndpoint]; exact hw₂) := by
  unfold liftEndpoint
  induction x using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, by simp only [List.append_assoc]; exact .refl _⟩

lemma liftEndpoint_congr_homotopic {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {v : V}
    {w₁ w₂ : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (hw₁ : X.toSquareComplex.IsPath x.proj w₁ v)
    (hw₂ : X.toSquareComplex.IsPath x.proj w₂ v)
    (hhom : X.toSquareComplex.Homotopic x.proj v w₁ w₂) :
    x.liftEndpoint hw₁ = x.liftEndpoint hw₂ := by
  unfold liftEndpoint
  induction x using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, hhom.append_left p.isPath⟩

lemma liftEndpoint_base_eq_base_iff {X : AbstractCubeComplex V} {v₀ : V}
    {w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (hw : X.toSquareComplex.IsPath v₀ w v₀) :
    (base X v₀).liftEndpoint hw = base X v₀ ↔ X.toSquareComplex.Homotopic v₀ v₀ w [] := by
  unfold base liftEndpoint
  constructor
  · intro h
    obtain ⟨_, hhom⟩ := Quotient.exact h
    simpa using hhom
  · intro h
    exact Quotient.sound ⟨rfl, by simpa using h⟩

lemma liftEndpoint_eq_iff {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {v : V}
    {w₁ w₂ : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (hw₁ : X.toSquareComplex.IsPath x.proj w₁ v)
    (hw₂ : X.toSquareComplex.IsPath x.proj w₂ v) :
    x.liftEndpoint hw₁ = x.liftEndpoint hw₂ ↔ X.toSquareComplex.Homotopic x.proj v w₁ w₂ := by
  unfold liftEndpoint
  induction x using Quotient.ind with
  | _ p =>
    constructor
    · intro h
      obtain ⟨_, hhom⟩ := Quotient.exact h
      have hL := SquareComplex.Homotopic.reversePath_append_nil p.isPath
      have hA : X.toSquareComplex.Homotopic p.endpoint v
          ((X.toSquareComplex.reversePath p.path ++ p.path) ++ w₁)
          ((X.toSquareComplex.reversePath p.path ++ p.path) ++ w₂) := by
        simpa only [List.append_assoc] using hhom.append_left p.isPath.reverse
      have h1 : X.toSquareComplex.Homotopic p.endpoint v
          ((X.toSquareComplex.reversePath p.path ++ p.path) ++ w₁) w₁ := by
        simpa only [List.nil_append] using hL.append_right hw₁
      have h2 : X.toSquareComplex.Homotopic p.endpoint v
          ((X.toSquareComplex.reversePath p.path ++ p.path) ++ w₂) w₂ := by
        simpa only [List.nil_append] using hL.append_right hw₂
      exact (h1.symm.trans hA).trans h2
    · intro h
      exact Quotient.sound ⟨rfl, h.append_left p.isPath⟩

lemma liftEndpoint_reversePath {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {v : V}
    {w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (hw : X.toSquareComplex.IsPath x.proj w v) :
    (x.liftEndpoint hw).liftEndpoint (v := x.proj) (w := X.toSquareComplex.reversePath w)
      (by rw [proj_liftEndpoint]; exact hw.reverse) = x := by
  rw [← liftEndpoint_append x hw hw.reverse]
  rw [liftEndpoint_congr_homotopic x (hw.append hw.reverse) (w₂ := []) rfl
    (SquareComplex.Homotopic.append_reversePath_nil hw)]
  exact liftEndpoint_nil x

end UniversalCoverVertex

private lemma liftEndpoint_congr_edge {X : AbstractCubeComplex V} {v₀ : V}
    {x₁ x₂ : UniversalCoverVertex X v₀} (hx : x₁ = x₂)
    {v₁ v₂ : V} (hv : v₁ = v₂)
    {e₁ e₂ : Edge X} (he : e₁ = e₂)
    (h₁ : X.toSquareComplex.IsPath x₁.proj [e₁] v₁)
    (h₂ : X.toSquareComplex.IsPath x₂.proj [e₂] v₂) :
    x₁.liftEndpoint h₁ = x₂.liftEndpoint h₂ := by
  subst hx hv he; rfl

/-- Transport `x : UniversalCoverVertex X v₀` inside a cube `σ ∈ X` to the vertex over `u ∈ σ`. -/
def liftVertexInCube {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ)
    {u : V} (hu : u ∈ σ) : UniversalCoverVertex X v₀ :=
  x.liftEndpoint (exists_cubePath hσ hx hu).choose_spec.1

private lemma proj_liftVertexInCube {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ)
    {u : V} (hu : u ∈ σ) :
    (liftVertexInCube x hσ hx hu).proj = u :=
  UniversalCoverVertex.proj_liftEndpoint x _

private lemma liftVertexInCube_congr {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    {x₁ x₂ : UniversalCoverVertex X v₀} (hx : x₁ = x₂)
    {σ : Finset V} (hσ : σ ∈ X) (hx₁ : x₁.proj ∈ σ) (hx₂ : x₂.proj ∈ σ)
    {u₁ u₂ : V} (hu : u₁ = u₂) (hu₁ : u₁ ∈ σ) (hu₂ : u₂ ∈ σ) :
    liftVertexInCube x₁ hσ hx₁ hu₁ = liftVertexInCube x₂ hσ hx₂ hu₂ := by
  subst hx hu; rfl

private lemma liftVertexInCube_eq_of_path {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ)
    {u : V} (hu : u ∈ σ) {w : List (Edge X)} (hw : X.toSquareComplex.IsPath x.proj w u)
    (hsub : ∀ a ∈ w, a.1.1 ∈ σ ∧ a.1.2 ∈ σ) :
    x.liftEndpoint hw = liftVertexInCube x hσ hx hu :=
  UniversalCoverVertex.liftEndpoint_congr_homotopic x hw _
    (homotopic_of_subset_cube hσ hw (exists_cubePath hσ hx hu).choose_spec.1 hsub
      (exists_cubePath hσ hx hu).choose_spec.2)

private lemma liftVertexInCube_self {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ) :
    liftVertexInCube x hσ hx hx = x :=
  (liftVertexInCube_eq_of_path x hσ hx hx (w := []) rfl fun _ h ↦ by simp at h).symm.trans
    (UniversalCoverVertex.liftEndpoint_nil x)

private lemma liftVertexInCube_trans {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ)
    {u z : V} (hu : u ∈ σ) (hz : z ∈ σ) :
    liftVertexInCube (liftVertexInCube x hσ hx hu) hσ
      (by rw [proj_liftVertexInCube]; exact hu) hz = liftVertexInCube x hσ hx hz := by
  obtain ⟨w₁, hw₁, hs₁⟩ := exists_cubePath hσ hx hu
  obtain ⟨w₂, hw₂, hs₂⟩ := exists_cubePath hσ hu hz
  have h1 := liftVertexInCube_eq_of_path x hσ hx hu hw₁ hs₁
  have hw₂' : X.toSquareComplex.IsPath (x.liftEndpoint hw₁).proj w₂ z := by
    rw [UniversalCoverVertex.proj_liftEndpoint]; exact hw₂
  have h2 := liftVertexInCube_eq_of_path (x.liftEndpoint hw₁) hσ
    (by rw [UniversalCoverVertex.proj_liftEndpoint]; exact hu) hz hw₂' hs₂
  refine (liftVertexInCube_congr h1.symm hσ _
    (by rw [UniversalCoverVertex.proj_liftEndpoint]; exact hu) rfl hz hz).trans ?_
  rw [← h2, ← UniversalCoverVertex.liftEndpoint_append x hw₁ hw₂]
  exact liftVertexInCube_eq_of_path x hσ hx hz (hw₁.append hw₂)
    fun a ha ↦ (List.mem_append.mp ha).elim (hs₁ a) (hs₂ a)

/-- Lift a cube `σ ∈ X` containing `x.proj` to a cube in `universalCover X v₀` containing `x`. -/
def liftCube {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ) :
    Finset (UniversalCoverVertex X v₀) := by
  classical
  exact σ.attach.image fun u ↦ liftVertexInCube x hσ hx u.2

private lemma mem_liftCube_iff {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    {x y : UniversalCoverVertex X v₀} {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ) :
    y ∈ liftCube x hσ hx ↔ ∃ hy : y.proj ∈ σ, y = liftVertexInCube x hσ hx hy := by
  classical
  simp only [liftCube, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨by rw [proj_liftVertexInCube]; exact hu, ?_⟩
    exact liftVertexInCube_congr rfl hσ hx hx (proj_liftVertexInCube x hσ hx hu).symm hu _
  · rintro ⟨hy, hy_eq⟩
    exact ⟨_, hy, hy_eq.symm⟩

private lemma mem_liftCube_self {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ) :
    x ∈ liftCube x hσ hx :=
  (mem_liftCube_iff hσ hx).mpr ⟨hx, (liftVertexInCube_self x hσ hx).symm⟩

private lemma liftCube_eq_of_mem {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    {x y : UniversalCoverVertex X v₀} {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ)
    (hy : y ∈ liftCube x hσ hx) :
    liftCube y hσ ((mem_liftCube_iff hσ hx).mp hy).1 = liftCube x hσ hx := by
  obtain ⟨hy_mem, hy_eq⟩ := (mem_liftCube_iff hσ hx).mp hy
  classical
  ext z
  rw [mem_liftCube_iff, mem_liftCube_iff]
  constructor
  · rintro ⟨hz, hzeq⟩
    refine ⟨hz, hzeq.trans ?_⟩
    exact (liftVertexInCube_congr hy_eq hσ _ _ rfl hz hz).trans
      (liftVertexInCube_trans x hσ hx hy_mem hz)
  · rintro ⟨hz, hzeq⟩
    refine ⟨hz, hzeq.trans ?_⟩
    exact (liftVertexInCube_trans x hσ hx hy_mem hz).symm.trans
      (liftVertexInCube_congr hy_eq.symm hσ _ _ rfl hz hz)

private lemma image_proj_liftCube {V : Type*} [DecidableEq V] {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ) :
    (liftCube x hσ hx).image UniversalCoverVertex.proj = σ := by
  ext u; simp only [Finset.mem_image, mem_liftCube_iff]
  exact ⟨fun ⟨y, ⟨hy, _⟩, hyu⟩ ↦ hyu ▸ hy,
    fun hu ↦ ⟨liftVertexInCube x hσ hx hu,
      ⟨by rw [proj_liftVertexInCube]; exact hu,
       liftVertexInCube_congr rfl hσ hx hx (proj_liftVertexInCube x hσ hx hu).symm hu _⟩,
      proj_liftVertexInCube x hσ hx hu⟩⟩

private lemma proj_injOn_liftCube {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ) :
    Set.InjOn UniversalCoverVertex.proj (liftCube x hσ hx : Set (UniversalCoverVertex X v₀)) := by
  intro y₁ hy₁ y₂ hy₂ heq
  obtain ⟨h₁, hy₁_eq⟩ := (mem_liftCube_iff hσ hx).mp hy₁
  obtain ⟨h₂, hy₂_eq⟩ := (mem_liftCube_iff hσ hx).mp hy₂
  rw [hy₁_eq, hy₂_eq]
  exact liftVertexInCube_congr rfl hσ hx hx heq h₁ h₂

private lemma liftCube_subcube_iff {V : Type*} {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ)
    (τ : Finset (UniversalCoverVertex X v₀)) (hτ : τ ⊆ liftCube x hσ hx) :
    (∃ (ρ : Finset V) (hρ : ρ ∈ X) (y : UniversalCoverVertex X v₀) (hy : y.proj ∈ ρ),
        τ = liftCube y hρ hy) ↔
      ∃ (ρ : Finset V), ρ ∈ X ∧ ρ ⊆ σ ∧
        (τ : Set (UniversalCoverVertex X v₀)) =
          { z | z ∈ liftCube x hσ hx ∧ z.proj ∈ ρ } := by
  classical
  constructor
  · rintro ⟨ρ, hρ, y, hy, rfl⟩
    obtain ⟨z₀, hz₀⟩ := X.nonempty_of_mem hρ
    let w₀ := liftVertexInCube y hρ hy hz₀
    have hw₀_proj : w₀.proj = z₀ := proj_liftVertexInCube y hρ hy hz₀
    have hw₀_mem_ρ : w₀.proj ∈ ρ := hw₀_proj ▸ hz₀
    have hw₀ : w₀ ∈ liftCube y hρ hy :=
      (mem_liftCube_iff hρ hy).mpr ⟨hw₀_mem_ρ,
        liftVertexInCube_congr rfl hρ hy hy hw₀_proj.symm _ _⟩
    have hly : liftCube y hρ hy = liftCube w₀ hρ hw₀_mem_ρ :=
      (liftCube_eq_of_mem hρ hy hw₀).symm
    have hw₀_mem := hτ hw₀
    have hw₀σ : w₀.proj ∈ σ := ((mem_liftCube_iff hσ hx).mp hw₀_mem).1
    have hsub_proj : ρ ⊆ σ := by
      intro u hu
      have hu_mem : liftVertexInCube w₀ hρ hw₀_mem_ρ hu ∈
          liftCube x hσ hx := hτ (by
        rw [hly]
        exact (mem_liftCube_iff hρ hw₀_mem_ρ).mpr ⟨by simp [proj_liftVertexInCube, hu],
          liftVertexInCube_congr rfl hρ hw₀_mem_ρ hw₀_mem_ρ
            (proj_liftVertexInCube _ _ _ _).symm _ _⟩)
      simpa [proj_liftVertexInCube] using ((mem_liftCube_iff hσ hx).mp hu_mem).1
    refine ⟨ρ, hρ, hsub_proj, Set.ext fun z ↦ ?_⟩
    rw [Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have hzx := hτ hz
      exact ⟨hzx, ((mem_liftCube_iff hρ hy).mp hz).1⟩
    · rintro ⟨hzx, hzρ⟩
      have heq_x : liftCube x hσ hx = liftCube w₀ hσ hw₀σ := (liftCube_eq_of_mem hσ hx hw₀_mem).symm
      rw [heq_x] at hzx
      rw [hly, mem_liftCube_iff]
      obtain ⟨hzσ, hz_eq⟩ := (mem_liftCube_iff hσ hw₀σ).mp hzx
      refine ⟨hzρ, hz_eq.trans ?_⟩
      obtain ⟨wp, hwp, hsp⟩ := exists_cubePath hρ hz₀ hzρ
      have hwp' : X.toSquareComplex.IsPath w₀.proj wp z.proj := by
        rw [hw₀_proj]; exact hwp
      exact (liftVertexInCube_eq_of_path w₀ hσ hw₀σ hzσ hwp'
        fun a ha ↦ ⟨hsub_proj (hsp a ha).1, hsub_proj (hsp a ha).2⟩).symm.trans
        (liftVertexInCube_eq_of_path w₀ hρ hw₀_mem_ρ hzρ hwp' hsp)
  · rintro ⟨ρ, hρ, hρσ, hset⟩
    obtain ⟨u₀, hu₀⟩ := X.nonempty_of_mem hρ
    let y := liftVertexInCube x hσ hx (hρσ hu₀)
    have hy_proj : y.proj = u₀ := proj_liftVertexInCube x hσ hx (hρσ hu₀)
    have hyρ : y.proj ∈ ρ := hy_proj ▸ hu₀
    have hyσ : y.proj ∈ σ := hρσ hyρ
    refine ⟨ρ, hρ, y, hyρ, Finset.coe_injective ?_⟩
    rw [hset]
    ext z
    rw [Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzx, hzρ⟩
      have heq_x : liftCube x hσ hx = liftCube y hσ hyσ :=
        (liftCube_eq_of_mem hσ hx ((mem_liftCube_iff hσ hx).mpr
          ⟨hyσ, liftVertexInCube_congr rfl hσ hx hx hy_proj.symm _ _⟩)).symm
      rw [heq_x] at hzx
      rw [mem_liftCube_iff]
      obtain ⟨hzσ, hz_eq⟩ := (mem_liftCube_iff hσ hyσ).mp hzx
      refine ⟨hzρ, hz_eq.trans ?_⟩
      obtain ⟨wp, hwp, hsp⟩ := exists_cubePath hρ hu₀ hzρ
      have hwp' : X.toSquareComplex.IsPath y.proj wp z.proj := by
        rw [hy_proj]; exact hwp
      exact (liftVertexInCube_eq_of_path y hσ hyσ hzσ hwp'
        fun a ha ↦ ⟨hρσ (hsp a ha).1, hρσ (hsp a ha).2⟩).symm.trans
        (liftVertexInCube_eq_of_path y hρ hyρ hzρ hwp' hsp)
    · intro hz
      obtain ⟨hzρ, hz_eq⟩ := (mem_liftCube_iff hρ hyρ).mp hz
      obtain ⟨wp, hwp, hsp⟩ := exists_cubePath hρ hu₀ hzρ
      have hwp_y : X.toSquareComplex.IsPath y.proj wp z.proj := by
        rw [hy_proj]; exact hwp
      have h1 := liftVertexInCube_eq_of_path y hρ hyρ hzρ hwp_y hsp
      have h2 := liftVertexInCube_eq_of_path y hσ hyσ (hρσ hzρ) hwp_y
        fun a ha ↦ ⟨hρσ (hsp a ha).1, hρσ (hsp a ha).2⟩
      refine ⟨(mem_liftCube_iff hσ hx).mpr ⟨hρσ hzρ, hz_eq.trans ?_⟩, hzρ⟩
      rw [← h1, h2]
      exact (liftVertexInCube_congr rfl hσ hyσ _ rfl (hρσ hzρ) (hρσ hzρ)).trans
        (liftVertexInCube_trans x hσ hx (hρσ hu₀) (hρσ hzρ))

/-- The combinatorial universal cover
`universalCover X v₀ : AbstractCubeComplex (UniversalCoverVertex X v₀)`
of `(X, v₀)`: cubes are homotopy-coherent lifts `liftCube x hσ hx` of cubes `σ ∈ X`. -/
def universalCover (X : AbstractCubeComplex V) (v₀ : V) :
    AbstractCubeComplex (UniversalCoverVertex X v₀) where
  cubes := { τ | ∃ (σ : Finset V) (hσ : σ ∈ X) (x : UniversalCoverVertex X v₀) (hx : x.proj ∈ σ),
    τ = liftCube x hσ hx }
  nonempty_of_mem _ := fun ⟨_, hσ, x, hx, hτ⟩ ↦ hτ ▸ ⟨x, mem_liftCube_self x hσ hx⟩
  singleton_mem x := ⟨{x.proj}, X.singleton_mem x.proj, x, Finset.mem_singleton_self _, by
    classical
    ext y; rw [Finset.mem_singleton, mem_liftCube_iff]; constructor
    · intro hy; rw [hy]
      exact ⟨Finset.mem_singleton_self _, (liftVertexInCube_self x _ _).symm⟩
    · rintro ⟨hy, hy_eq⟩
      have hy' : y.proj = x.proj := Finset.mem_singleton.mp hy
      exact hy_eq.trans ((liftVertexInCube_congr rfl (X.singleton_mem x.proj)
        (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) hy' hy
        (Finset.mem_singleton_self _)).trans (liftVertexInCube_self x _ _))⟩
  inter_mem := fun [DecidableEq (UniversalCoverVertex X v₀)] {τ₁ τ₂}
      ⟨σ₁, hσ₁, x₁, hx₁, h1⟩ ⟨σ₂, hσ₂, x₂, hx₂, h2⟩ ⟨y, hy⟩ ↦ by
    classical
    subst h1 h2
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
    have hσ1_eq := (liftCube_eq_of_mem hσ₁ hx₁ hy1).symm
    have hσ2_eq := (liftCube_eq_of_mem hσ₂ hx₂ hy2).symm
    have hy1' := ((mem_liftCube_iff hσ₁ hx₁).mp hy1).1
    have hy2' := ((mem_liftCube_iff hσ₂ hx₂).mp hy2).1
    have hy_inter : y.proj ∈ σ₁ ∩ σ₂ := Finset.mem_inter.mpr ⟨hy1', hy2'⟩
    have hinter := X.inter_mem hσ₁ hσ₂ ⟨y.proj, hy_inter⟩
    refine ⟨σ₁ ∩ σ₂, hinter, y, hy_inter, ?_⟩
    ext z
    rw [Finset.mem_inter, hσ1_eq, hσ2_eq,
      mem_liftCube_iff hσ₁ hy1', mem_liftCube_iff hσ₂ hy2', mem_liftCube_iff hinter hy_inter]
    constructor
    · rintro ⟨⟨hz1, hz_eq1⟩, ⟨hz2, _⟩⟩
      have hzp : z.proj ∈ σ₁ ∩ σ₂ := Finset.mem_inter.mpr ⟨hz1, hz2⟩
      refine ⟨hzp, hz_eq1.trans ?_⟩
      obtain ⟨w, hw, hs⟩ := exists_cubePath hinter hy_inter hzp
      exact (liftVertexInCube_eq_of_path y hσ₁ hy1' hz1 hw
        fun a ha ↦ ⟨(Finset.mem_inter.mp (hs a ha).1).1,
          (Finset.mem_inter.mp (hs a ha).2).1⟩).symm.trans
        (liftVertexInCube_eq_of_path y hinter hy_inter hzp hw hs)
    · rintro ⟨hz, hz_eq⟩
      have hz1 : z.proj ∈ σ₁ := (Finset.mem_inter.mp hz).1
      have hz2 : z.proj ∈ σ₂ := (Finset.mem_inter.mp hz).2
      obtain ⟨w, hw, hs⟩ := exists_cubePath hinter hy_inter hz
      have h0 := liftVertexInCube_eq_of_path y hinter hy_inter hz hw hs
      refine ⟨⟨hz1, hz_eq.trans ?_⟩, ⟨hz2, hz_eq.trans ?_⟩⟩
      · exact h0.symm.trans (liftVertexInCube_eq_of_path y hσ₁ hy1' hz1 hw
          fun a ha ↦ ⟨(Finset.mem_inter.mp (hs a ha).1).1, (Finset.mem_inter.mp (hs a ha).2).1⟩)
      · exact h0.symm.trans (liftVertexInCube_eq_of_path y hσ₂ hy2' hz2 hw
          fun a ha ↦ ⟨(Finset.mem_inter.mp (hs a ha).1).2, (Finset.mem_inter.mp (hs a ha).2).2⟩)
  hypercube_faces := fun τ ⟨σ, hσ, x, hx, hτ⟩ ↦ by
    subst hτ
    classical
    obtain ⟨d, e, he⟩ := X.hypercube_faces hσ
    have hbij : Set.BijOn UniversalCoverVertex.proj (liftCube x hσ hx : Set _) (σ : Set V) :=
      ⟨fun z hz ↦ ((mem_liftCube_iff hσ hx).mp hz).1,
       proj_injOn_liftCube x hσ hx,
       fun u hu ↦ ⟨liftVertexInCube x hσ hx hu,
         (mem_liftCube_iff hσ hx).mpr
           ⟨by rw [proj_liftVertexInCube]; exact hu,
            liftVertexInCube_congr rfl hσ hx hx (proj_liftVertexInCube x hσ hx hu).symm hu _⟩,
         proj_liftVertexInCube x hσ hx hu⟩⟩
    let eqv : liftCube x hσ hx ≃ σ := hbij.equiv UniversalCoverVertex.proj
    refine ⟨d, eqv.trans e, fun η hη ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, liftCube_subcube_iff x hσ hx η hη]
    let η' : Finset V := η.image UniversalCoverVertex.proj
    have hη'sub : η' ⊆ σ := fun u hu ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
      exact ((mem_liftCube_iff hσ hx).mp (hη hz)).1
    have himg : (η : Set (UniversalCoverVertex X v₀)) =
        { z | z ∈ liftCube x hσ hx ∧ z.proj ∈ η' } := by
      ext z; rw [Finset.mem_coe, Set.mem_ofPred_eq]
      refine ⟨fun hz ↦ ⟨hη hz, Finset.mem_image_of_mem _ hz⟩, fun ⟨hz, hz'⟩ ↦ ?_⟩
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hz'
      rw [proj_injOn_liftCube x hσ hx hz (hη hw) heq.symm]
      exact hw
    constructor
    · rintro ⟨ρ, hρ, hρσ, hset⟩
      have hρη' : ρ = η' := by
        ext u; simp only [η', Finset.mem_image]
        constructor
        · intro hu
          have hz_mem : liftVertexInCube x hσ hx (hρσ hu) ∈
              (η : Set (UniversalCoverVertex X v₀)) := by
            rw [hset]
            exact ⟨(mem_liftCube_iff hσ hx).mpr
              ⟨by simp [proj_liftVertexInCube, hρσ hu],
               liftVertexInCube_congr rfl hσ hx hx (proj_liftVertexInCube _ _ _ _).symm _ _⟩,
              by simpa [proj_liftVertexInCube] using hu⟩
          exact ⟨_, hz_mem, proj_liftVertexInCube _ _ _ _⟩
        · rintro ⟨z, hz, rfl⟩
          have hz' : z ∈ (η : Set (UniversalCoverVertex X v₀)) := hz
          rw [hset] at hz'; exact hz'.2
      obtain ⟨f, hf⟩ := (he η' hη'sub).mp (hρη' ▸ hρ)
      refine ⟨f, Set.ext fun z ↦ ?_⟩
      rw [himg, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hzx, hzη'⟩
        have hz' : z.proj ∈ (η' : Set V) := hzη'
        rw [hf] at hz'
        obtain ⟨hzσ, hfz⟩ := hz'
        exact ⟨hzx, fun i b hb ↦ hfz i b hb⟩
      · rintro ⟨hzx, hfz⟩
        refine ⟨hzx, ?_⟩
        change z.proj ∈ (η' : Set V); rw [hf]
        exact ⟨((mem_liftCube_iff hσ hx).mp hzx).1, fun i b hb ↦ hfz i b hb⟩
    · rintro ⟨f, hf⟩
      have hη'in : η' ∈ X := (he η' hη'sub).mpr ⟨f, Set.ext fun u ↦ by
        simp only [η', Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hz' : z ∈ (η : Set (UniversalCoverVertex X v₀)) := hz
          rw [hf] at hz'
          obtain ⟨hzx, hfz⟩ := hz'
          exact ⟨((mem_liftCube_iff hσ hx).mp hzx).1, hfz⟩
        · rintro ⟨hu, hfu⟩
          let z := liftVertexInCube x hσ hx hu
          have hz_mem : z ∈ (η : Set (UniversalCoverVertex X v₀)) := by
            rw [hf]
            refine ⟨(mem_liftCube_iff hσ hx).mpr
              ⟨by simp [z, proj_liftVertexInCube, hu],
               liftVertexInCube_congr rfl hσ hx hx (proj_liftVertexInCube _ _ _ _).symm _ _⟩,
              fun i b hb ↦ ?_⟩
            have heqv_eq : eqv ⟨z, (mem_liftCube_iff hσ hx).mpr
                ⟨by simp [z, proj_liftVertexInCube, hu],
                 liftVertexInCube_congr rfl hσ hx hx (proj_liftVertexInCube _ _ _ _).symm _ _⟩⟩ =
                ⟨u, hu⟩ :=
              Subtype.ext (proj_liftVertexInCube x hσ hx hu)
            simpa [Equiv.trans_apply, heqv_eq] using hfu i b hb
          exact ⟨z, hz_mem, proj_liftVertexInCube x hσ hx hu⟩⟩
      exact ⟨η', hη'in, hη'sub, himg⟩

lemma mem_universalCover_iff {X : AbstractCubeComplex V} {v₀ : V}
    {τ : Finset (UniversalCoverVertex X v₀)} :
    τ ∈ universalCover X v₀ ↔
      ∃ (σ : Finset V) (hσ : σ ∈ X) (x : UniversalCoverVertex X v₀) (hx : x.proj ∈ σ),
        τ = liftCube x hσ hx := by
  unfold universalCover; rfl

/-- Lift any cube `σ ∈ X` containing `x.proj` to a cube `τ ∈ universalCover X v₀` containing `x`
and all endpoints of paths inside `σ` starting at `x`. -/
lemma exists_cube_universalCover_containing {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {σ : Finset V} (hσ : σ ∈ X) (hx : x.proj ∈ σ) :
    ∃ τ ∈ universalCover X v₀, x ∈ τ ∧ (∀ z ∈ τ, z.proj ∈ σ) ∧
      ∀ {u : V} {w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
        (hw : X.toSquareComplex.IsPath x.proj w u),
        (∀ a ∈ w, a.1.1 ∈ σ ∧ a.1.2 ∈ σ) → x.liftEndpoint hw ∈ τ := by
  refine ⟨liftCube x hσ hx, mem_universalCover_iff.mpr ⟨σ, hσ, x, hx, rfl⟩,
    mem_liftCube_self x hσ hx, fun z hz ↦ ((mem_liftCube_iff hσ hx).mp hz).1,
    fun {u} {w} hw hsub ↦ ?_⟩
  have huσ : u ∈ σ := by
    induction w generalizing x with
    | nil => exact hw.symm ▸ hx
    | cons a t ih =>
      rcases hw with ⟨ha_src, ht⟩
      have h12 := hsub a List.mem_cons_self
      let y := x.liftEndpoint ((SquareComplex.isPath_singleton (e := a)).mpr ⟨ha_src, rfl⟩)
      have hy : y.proj = a.1.2 := UniversalCoverVertex.proj_liftEndpoint _ _
      exact ih y (hy ▸ h12.2) (by rw [hy]; exact ht) fun c hc ↦ hsub c (List.mem_cons_of_mem _ hc)
  rw [liftVertexInCube_eq_of_path x hσ hx huσ hw hsub]
  exact (mem_liftCube_iff hσ hx).mpr
    ⟨by simp [proj_liftVertexInCube, huσ],
     liftVertexInCube_congr rfl hσ hx hx (proj_liftVertexInCube _ _ _ _).symm _ _⟩

/-- Every cube of `universalCover X v₀` projects under `UniversalCoverVertex.proj` to a cube of
`X`. -/
lemma proj_image_mem_of_mem_universalCover [DecidableEq V] {X : AbstractCubeComplex V} {v₀ : V}
    {τ : Finset (UniversalCoverVertex X v₀)} (hτ : τ ∈ universalCover X v₀) :
    τ.image UniversalCoverVertex.proj ∈ X := by
  obtain ⟨σ, hσ, x, hx, rfl⟩ := mem_universalCover_iff.mp hτ
  rwa [image_proj_liftCube x hσ hx]

@[simp] lemma oneSkeleton_universalCover_adj_iff {X : AbstractCubeComplex V} {v₀ : V}
    {x y : UniversalCoverVertex X v₀} :
    (universalCover X v₀).oneSkeleton.Adj x y ↔
      ∃ hadj : X.oneSkeleton.Adj x.proj y.proj,
        y = x.liftEndpoint
          ((SquareComplex.isPath_singleton (e := ⟨(x.proj, y.proj), hadj⟩)).mpr ⟨rfl, rfl⟩) := by
  classical
  rw [oneSkeleton_adj]
  constructor
  · rintro ⟨hne, hxy⟩
    obtain ⟨σ, hσ, z, hz, heq⟩ := mem_universalCover_iff.mp hxy
    have hx_mem : x ∈ liftCube z hσ hz := heq ▸ Finset.mem_insert_self x {y}
    have hy_mem : y ∈ liftCube z hσ hz :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have heq' := liftCube_eq_of_mem hσ hz hx_mem
    rw [← heq'] at hy_mem
    have hxσ : x.proj ∈ σ := ((mem_liftCube_iff hσ hz).mp hx_mem).1
    obtain ⟨hyσ, hy_eq⟩ := (mem_liftCube_iff hσ hxσ).mp hy_mem
    have hpne : x.proj ≠ y.proj :=
      fun h ↦ hne (proj_injOn_liftCube z hσ hz hx_mem (heq ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)) h)
    have hsub_pair : ({x.proj, y.proj} : Finset V) ⊆ σ :=
      Finset.insert_subset_iff.mpr ⟨hxσ, Finset.singleton_subset_iff.mpr hyσ⟩
    have hcard_le : σ.card ≤ 2 := by
      have : σ = (liftCube z hσ hz).image UniversalCoverVertex.proj :=
        (image_proj_liftCube z hσ hz).symm
      rw [this, ← heq]; exact Finset.card_image_le.trans (Finset.card_pair hne).le
    have hpair_eq : ({x.proj, y.proj} : Finset V) = σ :=
      Finset.eq_of_subset_of_card_le hsub_pair (by rw [Finset.card_pair hpne]; exact hcard_le)
    have hadj : X.oneSkeleton.Adj x.proj y.proj :=
      oneSkeleton_adj.mpr ⟨hpne, hpair_eq ▸ hσ⟩
    refine ⟨hadj, ?_⟩
    exact hy_eq.trans (liftVertexInCube_eq_of_path x hσ hxσ hyσ
      (w := [⟨(x.proj, y.proj), hadj⟩])
      (by simp) fun a ha ↦ by
        simp only [List.mem_singleton] at ha; subst ha
        exact ⟨hxσ, hyσ⟩).symm
  · rintro ⟨hadj, hy_eq⟩
    have hne : x ≠ y := fun h ↦ hadj.ne (congrArg UniversalCoverVertex.proj h)
    refine ⟨hne, ?_⟩
    have hpairX : ({x.proj, y.proj} : Finset V) ∈ X := (oneSkeleton_adj.mp hadj).2
    refine mem_universalCover_iff.mpr ⟨{x.proj, y.proj}, hpairX, x, Finset.mem_insert_self _ _, ?_⟩
    ext z
    simp only [mem_liftCube_iff]
    constructor
    · intro hz
      rcases Finset.mem_insert.mp hz with hz | hz
      · rw [hz]
        exact ⟨Finset.mem_insert_self _ _, (liftVertexInCube_self x hpairX _).symm⟩
      · rw [Finset.mem_singleton] at hz; rw [hz]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        refine hy_eq.trans (liftVertexInCube_eq_of_path x hpairX (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (w := [⟨(x.proj, y.proj), hadj⟩]) (by simp) fun a ha ↦ by
            simp only [List.mem_singleton] at ha; subst ha; simp)
    · rintro ⟨hz, hz_eq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with hz | hz
      · left
        exact hz_eq.trans ((liftVertexInCube_congr rfl hpairX (Finset.mem_insert_self _ _)
          (Finset.mem_insert_self _ _) hz
          (Finset.mem_insert.mpr (Or.inl hz)) (Finset.mem_insert_self _ _)).trans
          (liftVertexInCube_self x hpairX _))
      · right
        refine hz_eq.trans ?_
        refine (liftVertexInCube_congr rfl hpairX (Finset.mem_insert_self _ _)
          (Finset.mem_insert_self _ _) hz
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hz)))
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).trans ?_
        exact (liftVertexInCube_eq_of_path x hpairX (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (w := [⟨(x.proj, y.proj), hadj⟩]) (by simp) fun a ha ↦ by
            simp only [List.mem_singleton] at ha; subst ha; simp).symm.trans hy_eq.symm

end CoverConstruction

/-! ### 3. Local 5-Largeness, Simple Connectivity, CAT(0), and Median Structure -/

section CoverProperties
variable {V : Type*}

/-- If `X` is locally 5-large, then so is its universal cover `universalCover X v₀`. -/
theorem universalCover_isLocallyFiveLarge {X : AbstractCubeComplex V}
    (h5 : X.IsLocallyFiveLarge) (v₀ : V) :
    (universalCover X v₀).IsLocallyFiveLarge := by
  classical
  rw [isLocallyFiveLarge_iff] at h5 ⊢
  intro x
  let eqv : { y : UniversalCoverVertex X v₀ // (universalCover X v₀).oneSkeleton.Adj x y } ≃
      { w : V // X.oneSkeleton.Adj x.proj w } :=
    { toFun := fun y ↦ ⟨y.1.proj, (oneSkeleton_universalCover_adj_iff.mp y.2).choose⟩
      invFun := fun w ↦
        let ew : Edge X := ⟨(x.proj, w.1), w.2⟩
        let hy_path : X.toSquareComplex.IsPath x.proj [ew] w.1 :=
          (SquareComplex.isPath_singleton (e := ew)).mpr ⟨rfl, rfl⟩
        let y := x.liftEndpoint hy_path
        have hy : y.proj = w.1 := UniversalCoverVertex.proj_liftEndpoint _ _
        have hadj : X.oneSkeleton.Adj x.proj y.proj := hy.symm ▸ w.2
        let ey : Edge X := ⟨(x.proj, y.proj), hadj⟩
        have he_eq : ew = ey := Subtype.ext (Prod.ext rfl hy.symm)
        have hpath_y : X.toSquareComplex.IsPath x.proj [ey] y.proj :=
          (SquareComplex.isPath_singleton (e := ey)).mpr ⟨rfl, rfl⟩
        have hy_eq : y = x.liftEndpoint hpath_y :=
          liftEndpoint_congr_edge rfl hy.symm he_eq hy_path hpath_y
        ⟨y, oneSkeleton_universalCover_adj_iff.mpr ⟨hadj, hy_eq⟩⟩
      left_inv := fun y ↦ Subtype.ext
        (oneSkeleton_universalCover_adj_iff.mp y.2).choose_spec.symm
      right_inv := fun w ↦ Subtype.ext (UniversalCoverVertex.proj_liftEndpoint _ _) }
  have hmem : ∀ τ : Finset { y // (universalCover X v₀).oneSkeleton.Adj x y },
      τ ∈ (universalCover X v₀).vertexLink x ↔ τ.image eqv ∈ X.vertexLink x.proj := by
    intro τ
    simp only [mem_vertexLink_iff, Finset.image_nonempty]
    constructor
    · rintro ⟨hne, ρ, hρ, hsub⟩
      obtain ⟨σ, hσ, z, hz, rfl⟩ := mem_universalCover_iff.mp hρ
      have hxρ : x ∈ liftCube z hσ hz := hsub (Finset.mem_insert_self _ _)
      have hxσ : x.proj ∈ σ := ((mem_liftCube_iff hσ hz).mp hxρ).1
      have hρ_eq : liftCube z hσ hz = liftCube x hσ hxσ := (liftCube_eq_of_mem hσ hz hxρ).symm
      refine ⟨hne, σ, hσ, Finset.insert_subset_iff.mpr ⟨hxσ, Finset.image_subset_iff.mpr ?_⟩⟩
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      have hyρ : y.1 ∈ liftCube x hσ hxσ := hρ_eq ▸
        hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))
      exact ((mem_liftCube_iff hσ hxσ).mp hyρ).1
    · rintro ⟨hne, σ, hσ, hsub⟩
      have hxσ : x.proj ∈ σ := hsub (Finset.mem_insert_self _ _)
      refine ⟨hne, liftCube x hσ hxσ, mem_universalCover_iff.mpr ⟨σ, hσ, x, hxσ, rfl⟩, ?_⟩
      rw [Finset.insert_subset_iff]
      refine ⟨mem_liftCube_self x hσ hxσ, Finset.image_subset_iff.mpr fun y hy ↦ ?_⟩
      have hyσ : y.1.proj ∈ σ :=
        hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)))
      have hy_eq := (oneSkeleton_universalCover_adj_iff.mp y.2).choose_spec
      have hadj := (oneSkeleton_universalCover_adj_iff.mp y.2).choose
      rw [mem_liftCube_iff]
      refine ⟨hyσ, hy_eq.trans <| liftVertexInCube_eq_of_path x hσ hxσ hyσ
        (w := [⟨(x.proj, y.1.proj), hadj⟩]) (by simp) fun a ha ↦ ?_⟩
      simp only [List.mem_singleton] at ha; subst ha; exact ⟨hxσ, hyσ⟩
  have hadj_iff : ∀ u v, ((universalCover X v₀).vertexLink x).oneSkeleton.Adj u v ↔
      (X.vertexLink x.proj).oneSkeleton.Adj (eqv u) (eqv v) := fun u v ↦ by
    rw [AbstractSimplicialComplex.oneSkeleton_adj, AbstractSimplicialComplex.oneSkeleton_adj,
      hmem {u, v}, Finset.image_insert, Finset.image_singleton, eqv.injective.ne_iff]
  have h4 : ((universalCover X v₀).vertexLink x).oneSkeleton.HasChordalFourCycles :=
    (SimpleGraph.Iso.hasChordalFourCycles_iff
      { toEquiv := eqv, map_rel_iff' := fun {u v} ↦ (hadj_iff u v).symm }).mpr (h5 x.proj).2
  refine ⟨?_, h4⟩
  rw [← AbstractSimplicialComplex.flagClosure_eq_self_iff]
  refine le_antisymm (fun τ hτ ↦ ?_) (AbstractSimplicialComplex.le_flagClosure _)
  obtain ⟨hτne, hτcl⟩ := AbstractSimplicialComplex.mem_flagClosure_iff.mp hτ
  have hcl' : (X.vertexLink x.proj).oneSkeleton.IsClique ((τ.image eqv : Finset _) : Set _) := by
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact (hadj_iff u v).mp (hτcl hu hv fun huv ↦ hab (congrArg eqv huv))
  change τ ∈ (universalCover X v₀).vertexLink x
  rw [hmem τ, ← AbstractSimplicialComplex.flagClosure_eq_self_iff.mpr (h5 x.proj).1]
  exact AbstractSimplicialComplex.mem_flagClosure_iff.mpr ⟨hτne.image eqv, hcl'⟩

private def projEdge {X : AbstractCubeComplex V} {v₀ : V}
    (E : Edge (universalCover X v₀)) : Edge X :=
  ⟨(E.1.1.proj, E.1.2.proj), (oneSkeleton_universalCover_adj_iff.mp E.2).choose⟩

private lemma projEdge_opp {X : AbstractCubeComplex V} {v₀ : V}
    (E : Edge (universalCover X v₀)) :
    projEdge ((universalCover X v₀).toSquareComplex.opp E) = X.toSquareComplex.opp (projEdge E) :=
  rfl

private lemma isPath_projEdge {X : AbstractCubeComplex V} {v₀ : V}
    {x y : UniversalCoverVertex X v₀} {W : List (Edge (universalCover X v₀))}
    (hW : (universalCover X v₀).toSquareComplex.IsPath x W y) :
    X.toSquareComplex.IsPath x.proj (W.map projEdge) y.proj := by
  induction W generalizing x with
  | nil => exact congrArg UniversalCoverVertex.proj hW
  | cons E T ih =>
    rcases hW with ⟨rfl, hT⟩
    exact ⟨rfl, ih hT⟩

private lemma lift_isPath_unique {X : AbstractCubeComplex V} {v₀ : V}
    {x y₁ y₂ : UniversalCoverVertex X v₀} {W₁ W₂ : List (Edge (universalCover X v₀))}
    (h₁ : (universalCover X v₀).toSquareComplex.IsPath x W₁ y₁)
    (h₂ : (universalCover X v₀).toSquareComplex.IsPath x W₂ y₂)
    (heq : W₁.map projEdge = W₂.map projEdge) : W₁ = W₂ ∧ y₁ = y₂ := by
  induction W₁ generalizing x W₂ with
  | nil =>
    cases W₂ with
    | nil => exact ⟨rfl, h₁.symm.trans h₂⟩
    | cons _ _ => simp at heq
  | cons E₁ T₁ ih =>
    cases W₂ with
    | nil => simp at heq
    | cons E₂ T₂ =>
      simp only [List.map_cons, List.cons.injEq] at heq
      rcases h₁ with ⟨rfl, hT₁⟩
      rcases h₂ with ⟨hE₂, hT₂⟩
      have hsrc : E₁.1.1 = E₂.1.1 := hE₂.symm
      have htgt_proj : E₁.1.2.proj = E₂.1.2.proj := congrArg (fun e : Edge X ↦ e.1.2) heq.1
      have hspec₁ := (oneSkeleton_universalCover_adj_iff.mp E₁.2).choose_spec
      have hspec₂ := (oneSkeleton_universalCover_adj_iff.mp E₂.2).choose_spec
      have htgt : E₁.1.2 = E₂.1.2 := by
        have he_eq : (⟨(E₁.1.1.proj, E₁.1.2.proj),
            (oneSkeleton_universalCover_adj_iff.mp E₁.2).choose⟩ : Edge X) =
            ⟨(E₂.1.1.proj, E₂.1.2.proj),
            (oneSkeleton_universalCover_adj_iff.mp E₂.2).choose⟩ :=
          Subtype.ext (Prod.ext (congrArg UniversalCoverVertex.proj hsrc) htgt_proj)
        exact hspec₁.trans ((liftEndpoint_congr_edge hsrc htgt_proj he_eq _ _).trans hspec₂.symm)
      have hE : E₁ = E₂ := Subtype.ext (Prod.ext hsrc htgt)
      obtain ⟨hT, hy⟩ := ih hT₁ (by rw [hE]; exact hT₂) heq.2
      exact ⟨congrArg₂ List.cons hE hT, hy⟩

private lemma exists_lift_isPath {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {v : V} {w : List (Edge X)}
    (hw : X.toSquareComplex.IsPath x.proj w v) :
    ∃ W : List (Edge (universalCover X v₀)),
      (universalCover X v₀).toSquareComplex.IsPath x W (x.liftEndpoint hw) ∧
      W.map projEdge = w := by
  induction w generalizing x with
  | nil =>
    have hv : x.proj = v := hw
    subst hv
    exact ⟨[], (UniversalCoverVertex.liftEndpoint_nil x).symm, rfl⟩
  | cons e t ih =>
    have hadj : X.oneSkeleton.Adj x.proj e.1.2 := hw.1 ▸ e.2
    let h1 : X.toSquareComplex.IsPath x.proj [e] e.1.2 :=
      SquareComplex.isPath_singleton.mpr ⟨hw.1, rfl⟩
    let y := x.liftEndpoint h1
    have hy : y.proj = e.1.2 := UniversalCoverVertex.proj_liftEndpoint x h1
    have hadj' : X.oneSkeleton.Adj x.proj y.proj := hy.symm ▸ hadj
    let E : Edge (universalCover X v₀) := ⟨(x, y), oneSkeleton_universalCover_adj_iff.mpr
      ⟨hadj', liftEndpoint_congr_edge rfl hy.symm (Subtype.ext (Prod.ext hw.1 hy.symm)) h1 _⟩⟩
    have ht : X.toSquareComplex.IsPath y.proj t v := by rw [hy]; exact hw.2
    obtain ⟨T, hT, hTm⟩ := ih y ht
    have hpe : projEdge E = e := Subtype.ext (Prod.ext hw.1.symm hy)
    have hend : y.liftEndpoint ht = x.liftEndpoint hw := by
      have ha := UniversalCoverVertex.liftEndpoint_append x h1 (by rw [← hy]; exact ht)
      exact (UniversalCoverVertex.liftEndpoint_congr_homotopic y ht _ (.refl _)).trans
        (ha.symm.trans (UniversalCoverVertex.liftEndpoint_congr_homotopic x _ hw (.refl _)))
    exact ⟨E :: T, ⟨rfl, hend ▸ hT⟩, by simp [hpe, hTm]⟩

private lemma lift_opp_edge {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {e : Edge X} (he : e.1.1 = x.proj) :
    let h1 : X.toSquareComplex.IsPath x.proj [e] e.1.2 :=
      SquareComplex.isPath_singleton.mpr ⟨he, rfl⟩
    let y := x.liftEndpoint h1
    ∃ E : Edge (universalCover X v₀),
      E.1.1 = x ∧ E.1.2 = y ∧ projEdge E = e ∧
      ((universalCover X v₀).toSquareComplex.opp E).1.1 = y ∧
      ((universalCover X v₀).toSquareComplex.opp E).1.2 = x ∧
      projEdge ((universalCover X v₀).toSquareComplex.opp E) = X.toSquareComplex.opp e := by
  intro h1 y
  have hadj : X.oneSkeleton.Adj x.proj e.1.2 := he ▸ e.2
  have hy : y.proj = e.1.2 := UniversalCoverVertex.proj_liftEndpoint x h1
  have hadj' : X.oneSkeleton.Adj x.proj y.proj := hy.symm ▸ hadj
  let E : Edge (universalCover X v₀) := ⟨(x, y), oneSkeleton_universalCover_adj_iff.mpr
    ⟨hadj', liftEndpoint_congr_edge rfl hy.symm (Subtype.ext (Prod.ext he hy.symm)) h1 _⟩⟩
  have hpe : projEdge E = e := Subtype.ext (Prod.ext he.symm hy)
  exact ⟨E, rfl, rfl, hpe, rfl, rfl, by rw [projEdge_opp, hpe]⟩

private lemma lift_isSquare {X : AbstractCubeComplex V} {v₀ : V}
    (x : UniversalCoverVertex X v₀) {e₁ e₂ e₃ e₄ : Edge X}
    (hsq : X.toSquareComplex.isSquare e₁ e₂ e₃ e₄) (hx : e₁.1.1 = x.proj) :
    ∃ E₁ E₂ E₃ E₄ : Edge (universalCover X v₀),
      E₁.1.1 = x ∧ projEdge E₁ = e₁ ∧ projEdge E₂ = e₂ ∧ projEdge E₃ = e₃ ∧ projEdge E₄ = e₄ ∧
      (universalCover X v₀).toSquareComplex.isSquare E₁ E₂ E₃ E₄ := by
  classical
  rcases hsq with ⟨h12, h23, h34, h41, σ, hσ, hd, hs⟩
  have hxσ : x.proj ∈ σ := by rw [← Finset.mem_coe, hs, ← hx]; simp
  have he1_mem : e₁.1.1 ∈ σ ∧ e₁.1.2 ∈ σ := by
    rw [← Finset.mem_coe, ← Finset.mem_coe, hs, h12]; simp
  have he2_mem : e₂.1.1 ∈ σ ∧ e₂.1.2 ∈ σ := by
    rw [← Finset.mem_coe, ← Finset.mem_coe, hs, h23]; simp
  have he3_mem : e₃.1.1 ∈ σ ∧ e₃.1.2 ∈ σ := by
    rw [← Finset.mem_coe, ← Finset.mem_coe, hs, h34]; simp
  have he4_mem : e₄.1.1 ∈ σ ∧ e₄.1.2 ∈ σ := by
    rw [← Finset.mem_coe, ← Finset.mem_coe, hs, h41]; simp
  let h1 : X.toSquareComplex.IsPath x.proj [e₁] e₁.1.2 :=
    SquareComplex.isPath_singleton.mpr ⟨hx, rfl⟩
  let x₂ := x.liftEndpoint h1
  let h2 : X.toSquareComplex.IsPath x₂.proj [e₂] e₂.1.2 := SquareComplex.isPath_singleton.mpr
    ⟨((UniversalCoverVertex.proj_liftEndpoint x h1).trans h12).symm, rfl⟩
  let x₃ := x₂.liftEndpoint h2
  let h3 : X.toSquareComplex.IsPath x₃.proj [e₃] e₃.1.2 := SquareComplex.isPath_singleton.mpr
    ⟨((UniversalCoverVertex.proj_liftEndpoint x₂ h2).trans h23).symm, rfl⟩
  let x₄ := x₃.liftEndpoint h3
  let h4 : X.toSquareComplex.IsPath x₄.proj [e₄] e₄.1.2 := SquareComplex.isPath_singleton.mpr
    ⟨((UniversalCoverVertex.proj_liftEndpoint x₃ h3).trans h34).symm, rfl⟩
  have hx₂_eq : x₂ = liftVertexInCube x hσ hxσ he1_mem.2 :=
    liftVertexInCube_eq_of_path x hσ hxσ he1_mem.2 h1 fun a ha ↦ by
      simp only [List.mem_singleton] at ha; subst ha; exact he1_mem
  have hx₃_eq : x₃ = liftVertexInCube x hσ hxσ he2_mem.2 := by
    have ht := liftVertexInCube_eq_of_path x₂ hσ
      (by rw [UniversalCoverVertex.proj_liftEndpoint]; exact he1_mem.2) he2_mem.2 h2
      fun a ha ↦ by simp only [List.mem_singleton] at ha; subst ha; exact he2_mem
    refine ht.trans ?_
    refine (liftVertexInCube_congr hx₂_eq hσ _ (by rw [proj_liftVertexInCube]; exact he1_mem.2)
      rfl he2_mem.2 he2_mem.2).trans ?_
    exact liftVertexInCube_trans x hσ hxσ he1_mem.2 he2_mem.2
  have hx₄_eq : x₄ = liftVertexInCube x hσ hxσ he3_mem.2 := by
    have ht := liftVertexInCube_eq_of_path x₃ hσ
      (by rw [UniversalCoverVertex.proj_liftEndpoint]; exact he2_mem.2) he3_mem.2 h3
      fun a ha ↦ by simp only [List.mem_singleton] at ha; subst ha; exact he3_mem
    refine ht.trans ?_
    refine (liftVertexInCube_congr hx₃_eq hσ _ (by rw [proj_liftVertexInCube]; exact he2_mem.2)
      rfl he3_mem.2 he3_mem.2).trans ?_
    exact liftVertexInCube_trans x hσ hxσ he2_mem.2 he3_mem.2
  have hx₁_eq : x₄.liftEndpoint h4 = x := by
    have ht := liftVertexInCube_eq_of_path x₄ hσ
      (by rw [UniversalCoverVertex.proj_liftEndpoint]; exact he3_mem.2) he4_mem.2 h4
      fun a ha ↦ by simp only [List.mem_singleton] at ha; subst ha; exact he4_mem
    refine ht.trans ?_
    refine (liftVertexInCube_congr hx₄_eq hσ _ (by rw [proj_liftVertexInCube]; exact he3_mem.2)
      rfl he4_mem.2 he4_mem.2).trans ?_
    rw [liftVertexInCube_trans]
    exact (liftVertexInCube_congr rfl hσ hxσ hxσ (h41.trans hx) he4_mem.2 hxσ).trans
      (liftVertexInCube_self x hσ hxσ)
  obtain ⟨E₁, hs₁, ht₁, hp₁, _⟩ := lift_opp_edge x hx
  obtain ⟨E₂, hs₂, ht₂, hp₂, _⟩ :=
    lift_opp_edge x₂ ((UniversalCoverVertex.proj_liftEndpoint x h1).trans h12).symm
  obtain ⟨E₃, hs₃, ht₃, hp₃, _⟩ :=
    lift_opp_edge x₃ ((UniversalCoverVertex.proj_liftEndpoint x₂ h2).trans h23).symm
  obtain ⟨E₄, hs₄, ht₄, hp₄, _⟩ :=
    lift_opp_edge x₄ ((UniversalCoverVertex.proj_liftEndpoint x₃ h3).trans h34).symm
  have h12' : E₁.1.2 = E₂.1.1 := ht₁.trans hs₂.symm
  have h23' : E₂.1.2 = E₃.1.1 := ht₂.trans hs₃.symm
  have h34' : E₃.1.2 = E₄.1.1 := ht₃.trans hs₄.symm
  have h41' : E₄.1.2 = E₁.1.1 := ht₄.trans (hx₁_eq.trans hs₁.symm)
  have hl_mem : liftCube x hσ hxσ ∈ universalCover X v₀ :=
    mem_universalCover_iff.mpr ⟨σ, hσ, x, hxσ, rfl⟩
  have hl_dim : (universalCover X v₀).cubeDim (liftCube x hσ hxσ) = 2 := by
    have hcard : (liftCube x hσ hxσ).card = σ.card := by
      calc (liftCube x hσ hxσ).card
          = ((liftCube x hσ hxσ).image UniversalCoverVertex.proj).card :=
              (Finset.card_image_of_injOn (proj_injOn_liftCube x hσ hxσ)).symm
        _ = σ.card := congrArg Finset.card (image_proj_liftCube x hσ hxσ)
    rw [cubeDim_of_mem hl_mem, hcard, ← cubeDim_of_mem hσ, hd]
  have hl_set : (liftCube x hσ hxσ : Set (UniversalCoverVertex X v₀)) =
      {E₁.1.1, E₂.1.1, E₃.1.1, E₄.1.1} := by
    rw [hs₁, hs₂, hs₃, hs₄]
    ext z; simp only [Finset.mem_coe, mem_liftCube_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzσ, hz_eq⟩
      have hzp : z.proj ∈ (σ : Set V) := hzσ
      rw [hs] at hzp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzp
      rcases hzp with h | h | h | h
      · left
        exact hz_eq.trans ((liftVertexInCube_congr rfl hσ hxσ hxσ (h.trans hx) hzσ hxσ).trans
          (liftVertexInCube_self x hσ hxσ))
      · right; left; rw [hx₂_eq]
        exact hz_eq.trans (liftVertexInCube_congr rfl hσ hxσ hxσ (h.trans h12.symm) hzσ he1_mem.2)
      · right; right; left; rw [hx₃_eq]
        exact hz_eq.trans (liftVertexInCube_congr rfl hσ hxσ hxσ (h.trans h23.symm) hzσ he2_mem.2)
      · right; right; right; rw [hx₄_eq]
        exact hz_eq.trans (liftVertexInCube_congr rfl hσ hxσ hxσ (h.trans h34.symm) hzσ he3_mem.2)
    · rintro (hz | hz | hz | hz)
      · rw [hz]; exact (mem_liftCube_iff hσ hxσ).mp (mem_liftCube_self x hσ hxσ)
      · rw [hz, hx₂_eq]
        exact ⟨by simp [proj_liftVertexInCube, he1_mem.2],
          liftVertexInCube_congr rfl hσ hxσ hxσ (proj_liftVertexInCube _ _ _ _).symm _ _⟩
      · rw [hz, hx₃_eq]
        exact ⟨by simp [proj_liftVertexInCube, he2_mem.2],
          liftVertexInCube_congr rfl hσ hxσ hxσ (proj_liftVertexInCube _ _ _ _).symm _ _⟩
      · rw [hz, hx₄_eq]
        exact ⟨by simp [proj_liftVertexInCube, he3_mem.2],
          liftVertexInCube_congr rfl hσ hxσ hxσ (proj_liftVertexInCube _ _ _ _).symm _ _⟩
  exact ⟨E₁, E₂, E₃, E₄, hs₁, hp₁, hp₂, hp₃, hp₄,
    h12', h23', h34', h41', liftCube x hσ hxσ, hl_mem, hl_dim, hl_set⟩

private lemma isPath_tgt_unique {V' E' : Type*} {Y : SquareComplex V' E'} {u v₁ v₂ : V'}
    {w : List E'} (h₁ : Y.IsPath u w v₁) (h₂ : Y.IsPath u w v₂) : v₁ = v₂ := by
  induction w generalizing u with
  | nil => exact h₁.symm.trans h₂
  | cons _ _ ih => exact ih h₁.2 h₂.2

private lemma homotopic_of_homotopic_proj {X : AbstractCubeComplex V} {v₀ : V}
    {x : UniversalCoverVertex X v₀} {v : V} {w₁ w₂ : List (Edge X)}
    (hhom : X.toSquareComplex.Homotopic x.proj v w₁ w₂) :
    ∀ {y₁ y₂ : UniversalCoverVertex X v₀} {W₁ W₂ : List (Edge (universalCover X v₀))},
      (universalCover X v₀).toSquareComplex.IsPath x W₁ y₁ →
      (universalCover X v₀).toSquareComplex.IsPath x W₂ y₂ →
      W₁.map projEdge = w₁ → W₂.map projEdge = w₂ →
      y₁ = y₂ ∧ (universalCover X v₀).toSquareComplex.Homotopic x y₁ W₁ W₂ := by
  induction hhom with
  | refl =>
    intro y₁ y₂ W₁ W₂ hW₁ hW₂ hm₁ hm₂
    obtain ⟨rfl, rfl⟩ := lift_isPath_unique hW₁ hW₂ (hm₁.trans hm₂.symm)
    exact ⟨rfl, .refl _⟩
  | @tail w_mid w₃ _ hstep ih =>
    intro y₁ y₃ W₁ W₃ hW₁ hW₃ hm₁ hm₃
    have hmid_path : X.toSquareComplex.IsPath x.proj w_mid v := hstep.isPath_left
    obtain ⟨W_mid, hW_mid, hm_mid⟩ := exists_lift_isPath x hmid_path
    set ym := x.liftEndpoint hmid_path
    obtain ⟨hy1m, hhom1⟩ := ih hW₁ hW_mid hm₁ hm_mid
    subst hy1m
    suffices hstep_up : ym = y₃ ∧
        (universalCover X v₀).toSquareComplex.Homotopic x ym W_mid W₃ by
      exact ⟨hstep_up.1, hhom1.trans hstep_up.2⟩
    cases hstep with
    | backtrack hb =>
      cases hb with
      | @insert p s mid e hp hs he =>
        obtain ⟨P, S, rfl, hP, hS⟩ := List.map_eq_append_iff.mp hm_mid
        obtain ⟨z, hPz, hSz⟩ := SquareComplex.isPath_append.mp hW_mid
        have hz_proj : z.proj = e.1.1 :=
          (isPath_tgt_unique (hP ▸ isPath_projEdge hPz) hp).trans he.symm
        obtain ⟨E, hEs, _, hEp, _, _, hOp⟩ := lift_opp_edge z hz_proj.symm
        let oppE := (universalCover X v₀).toSquareComplex.opp E
        let W' := P ++ E :: oppE :: S
        have htgt_opp : (universalCover X v₀).toSquareComplex.tgt oppE = z := hEs
        have hW' : (universalCover X v₀).toSquareComplex.IsPath x W' ym :=
          hPz.append ⟨hEs, ⟨rfl, htgt_opp ▸ hSz⟩⟩
        have hm' : W'.map projEdge = p ++ e :: X.toSquareComplex.opp e :: s := by
          simp only [W', List.map_append, List.map_cons, hP, hS, hEp, oppE, hOp]
        obtain ⟨rfl, rfl⟩ := lift_isPath_unique hW' hW₃ (hm'.trans hm₃.symm)
        exact ⟨rfl, Relation.ReflTransGen.single (.backtrack (.insert hPz hSz hEs))⟩
      | @delete p s mid e hp hs he =>
        obtain ⟨P, T, rfl, hP, hT⟩ := List.map_eq_append_iff.mp hm_mid
        rcases T with _ | ⟨E₁, T'⟩
        · simp at hT
        rcases T' with _ | ⟨E₂, S⟩
        · simp at hT
        simp only [List.map_cons, List.cons.injEq] at hT
        rcases hT with ⟨hE₁p, hE₂p, hS⟩
        obtain ⟨z, hPz, hTE⟩ := SquareComplex.isPath_append.mp hW_mid
        rcases SquareComplex.isPath_cons.mp hTE with ⟨hE₁s, hE₂S⟩
        rcases SquareComplex.isPath_cons.mp hE₂S with ⟨hE₂s, hSz₂⟩
        let oppE₁ := (universalCover X v₀).toSquareComplex.opp E₁
        have hp_pair : [E₂].map projEdge = [oppE₁].map projEdge := by
          simp only [List.map_cons, List.map_nil, oppE₁, projEdge_opp, hE₁p, hE₂p]
        obtain ⟨hE2_eq, hz_eq⟩ := lift_isPath_unique
          (SquareComplex.isPath_singleton.mpr ⟨hE₂s, rfl⟩)
          (SquareComplex.isPath_singleton.mpr ⟨rfl, rfl⟩ :
            (universalCover X v₀).toSquareComplex.IsPath E₁.1.2 [oppE₁] E₁.1.1) hp_pair
        obtain rfl : E₂ = oppE₁ := (List.cons.inj hE2_eq).1
        have hSz : (universalCover X v₀).toSquareComplex.IsPath z S ym :=
          (hz_eq.symm.trans hE₁s) ▸ hSz₂
        let W' := P ++ S
        have hW' : (universalCover X v₀).toSquareComplex.IsPath x W' ym := hPz.append hSz
        have hm' : W'.map projEdge = p ++ s := by simp [W', List.map_append, hP, hS]
        obtain ⟨rfl, rfl⟩ := lift_isPath_unique hW' hW₃ (hm'.trans hm₃.symm)
        exact ⟨rfl, Relation.ReflTransGen.single (.backtrack (.delete hPz hSz hE₁s))⟩
    | squareFlip hp hf =>
      cases hf with
      | @flip p s e₁ e₂ e₃ e₄ hsq =>
        obtain ⟨P, T, rfl, hP, hT⟩ := List.map_eq_append_iff.mp hm_mid
        rcases T with _ | ⟨E₁, T'⟩
        · simp at hT
        rcases T' with _ | ⟨E₂, S⟩
        · simp at hT
        simp only [List.map_cons, List.cons.injEq] at hT
        rcases hT with ⟨hE₁p, hE₂p, hS⟩
        obtain ⟨z, hPz, hTE⟩ := SquareComplex.isPath_append.mp hW_mid
        rcases SquareComplex.isPath_cons.mp hTE with ⟨hE₁s, hE₂S⟩
        rcases SquareComplex.isPath_cons.mp hE₂S with ⟨hE₂s, hSz⟩
        have hz_proj : e₁.1.1 = z.proj :=
          hE₁s ▸ (congrArg (fun e : Edge X ↦ e.1.1) hE₁p).symm
        obtain ⟨F₁, F₂, F₃, F₄, hF₁s, hF₁p, hF₂p, hF₃p, hF₄p, hFsq⟩ :=
          lift_isSquare z hsq hz_proj
        have h12_proj : [E₁, E₂].map projEdge = [F₁, F₂].map projEdge := by
          simp [hE₁p, hE₂p, hF₁p, hF₂p]
        have h12_E : (universalCover X v₀).toSquareComplex.IsPath z [E₁, E₂] E₂.1.2 :=
          ⟨hE₁s, ⟨hE₂s, rfl⟩⟩
        have h12_F : (universalCover X v₀).toSquareComplex.IsPath z [F₁, F₂] F₂.1.2 :=
          ⟨hF₁s, ⟨hFsq.1.symm, rfl⟩⟩
        obtain ⟨hEF, _⟩ := lift_isPath_unique h12_E h12_F h12_proj
        obtain ⟨rfl, hEF2⟩ := List.cons.inj hEF
        obtain rfl : E₂ = F₂ := (List.cons.inj hEF2).1
        let oppF₄ := (universalCover X v₀).toSquareComplex.opp F₄
        let oppF₃ := (universalCover X v₀).toSquareComplex.opp F₃
        let W' := P ++ oppF₄ :: oppF₃ :: S
        have hsrc4 : (universalCover X v₀).toSquareComplex.src oppF₄ = z :=
          hFsq.2.2.2.1.trans hF₁s
        have hsrc3 : (universalCover X v₀).toSquareComplex.src oppF₃ =
            (universalCover X v₀).toSquareComplex.tgt oppF₄ :=
          hFsq.2.2.1
        have htgt3 : (universalCover X v₀).toSquareComplex.tgt oppF₃ =
            (universalCover X v₀).toSquareComplex.tgt E₂ :=
          hFsq.2.1.symm
        have hW' : (universalCover X v₀).toSquareComplex.IsPath x W' ym :=
          hPz.append ⟨hsrc4, ⟨hsrc3, htgt3 ▸ hSz⟩⟩
        have hm' : W'.map projEdge =
            p ++ X.toSquareComplex.opp e₄ :: X.toSquareComplex.opp e₃ :: s := by
          simp only [W', oppF₄, oppF₃, projEdge_opp, List.map_append, List.map_cons,
            hP, hS, hF₃p, hF₄p]
        obtain ⟨rfl, rfl⟩ := lift_isPath_unique hW' hW₃ (hm'.trans hm₃.symm)
        exact ⟨rfl, Relation.ReflTransGen.single (.squareFlip hW_mid (.flip P S hFsq))⟩

/-- The square complex `(universalCover X v₀).toSquareComplex` is combinatorially simply
connected. -/
theorem isSimplyConnected_toSquareComplex_universalCover (X : AbstractCubeComplex V) (v₀ : V) :
    (universalCover X v₀).toSquareComplex.IsSimplyConnected := by
  have hconn : (universalCover X v₀).toSquareComplex.oneSkeleton.Connected := by
    have hreach : ∀ x : UniversalCoverVertex X v₀,
        (universalCover X v₀).toSquareComplex.oneSkeleton.Reachable
          (UniversalCoverVertex.base X v₀) x := by
      intro x
      unfold UniversalCoverVertex at x
      induction x using Quotient.ind with
      | _ p =>
        obtain ⟨W, hW, _⟩ := exists_lift_isPath (UniversalCoverVertex.base X v₀) p.isPath
        have hend : (UniversalCoverVertex.base X v₀).liftEndpoint p.isPath =
            Quotient.mk (pathFromSetoid X v₀) p := by
          unfold UniversalCoverVertex.base UniversalCoverVertex.liftEndpoint
          exact Quotient.sound ⟨rfl, by simp only [List.nil_append]; exact .refl _⟩
        rw [hend] at hW
        exact SquareComplex.reachable_iff_exists_isPath.mpr ⟨W, hW⟩
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
  refine SquareComplex.isSimplyConnected_of_connected_basepoint hconn
    (UniversalCoverVertex.base X v₀) fun W hW ↦ ?_
  have hw_proj := isPath_projEdge hW
  simp only [UniversalCoverVertex.proj_base] at hw_proj
  have hbase_eq : (UniversalCoverVertex.base X v₀).liftEndpoint hw_proj =
      UniversalCoverVertex.base X v₀ := by
    obtain ⟨W', hW', hm'⟩ := exists_lift_isPath (UniversalCoverVertex.base X v₀) hw_proj
    exact (lift_isPath_unique hW hW' hm'.symm).2.symm
  have hhom_proj := (UniversalCoverVertex.liftEndpoint_base_eq_base_iff hw_proj).mp hbase_eq
  have hhom_proj' : X.toSquareComplex.Homotopic (UniversalCoverVertex.base X v₀).proj v₀
      (W.map projEdge) [] := by
    simpa [UniversalCoverVertex.proj_base] using hhom_proj
  have hnil : (universalCover X v₀).toSquareComplex.IsPath
      (UniversalCoverVertex.base X v₀) [] (UniversalCoverVertex.base X v₀) := rfl
  exact (homotopic_of_homotopic_proj hhom_proj' hW hnil rfl (by simp)).2

/-- If `X` is locally 5-large, then `(universalCover X v₀).toSquareComplex` is a combinatorial
$\mathrm{CAT}(0)$ square complex. -/
theorem isCATZero_toSquareComplex_universalCover {X : AbstractCubeComplex V}
    (h5 : X.IsLocallyFiveLarge) (v₀ : V) :
    (universalCover X v₀).toSquareComplex.IsCATZero :=
  ⟨isSimplyConnected_toSquareComplex_universalCover X v₀,
   isEmbeddedSquares_toSquareComplex _,
   noSharedConsecutiveEdges_toSquareComplex _,
   (universalCover_isLocallyFiveLarge h5 v₀).threeSquareCyclesSpanCube_toSquareComplex⟩

/-- If `X` is locally 5-large, then the $1$-skeleton of `universalCover X v₀` is a median graph. -/
theorem isMedianGraph_oneSkeleton_universalCover {X : AbstractCubeComplex V}
    (h5 : X.IsLocallyFiveLarge) (v₀ : V) :
    PaperLib.SimpleGraph.IsMedianGraph (universalCover X v₀).oneSkeleton := by
  have hcat := isCATZero_toSquareComplex_universalCover h5 v₀
  simpa using SquareComplex.isMedianGraph_oneSkeleton hcat.1 hcat.2 hcat.3 hcat.4

/-- If `X` is locally 5-large, then every simple $4$-cycle in `(universalCover X v₀).oneSkeleton`
bounds a square $2$-cell in `(universalCover X v₀).toSquareComplex`. -/
theorem boundsSquare_of_fourCycle_universalCover {X : AbstractCubeComplex V}
    (h5 : X.IsLocallyFiveLarge) (v₀ : V) {u₁ u₂ u₃ u₄ : UniversalCoverVertex X v₀}
    (h12 : (universalCover X v₀).oneSkeleton.Adj u₁ u₂)
    (h23 : (universalCover X v₀).oneSkeleton.Adj u₂ u₃)
    (h34 : (universalCover X v₀).oneSkeleton.Adj u₃ u₄)
    (h41 : (universalCover X v₀).oneSkeleton.Adj u₄ u₁)
    (h13 : u₁ ≠ u₃) (h24 : u₂ ≠ u₄) :
    (universalCover X v₀).toSquareComplex.BoundsSquare u₁ u₂ u₃ u₄ := by
  have hcat := isCATZero_toSquareComplex_universalCover h5 v₀
  rw [← toSquareComplex_oneSkeleton] at h12 h23 h34 h41
  exact SquareComplex.boundsSquare_of_fourCycle hcat.1 hcat.2 hcat.3 hcat.4
    h12 h23 h34 h41 h13 h24

end CoverProperties

end UniversalCover

end AbstractCubeComplex


