module

public import PaperLib.Combinatorics.AbstractCubeComplex.CycleComplex
public import PaperLib.Combinatorics.AbstractCubeComplex.SquareBridge
public import PaperLib.Combinatorics.AbstractCubeComplex.Thickening

import PaperLib.Combinatorics.AbstractCubeComplex.CycleFiveLarge
import PaperLib.Combinatorics.AbstractCubeComplex.ThickeningFlag
import PaperLib.Combinatorics.AbstractCubeComplex.UniversalCover

/-!
# Flag-No-Square Thickenings of 5-Large Abstract Cube Complexes

This module proves flagness and the chordal `4`-cycle property (`IsFlagNoSquare`) for both the
Osajda thickening `X.osajdaThickening` and arbitrary `α`-thickenings `X.thickening α` of any
`5`-large abstract cube complex (`X.IsFiveLarge`), without assuming global simple connectivity or
`CAT(0)` of `X`.

The argument lifts local configurations (`4`-cycles and pairwise-adjacent cliques, whose vertices
and connecting cubes all lie inside a cubical `2`-ball `X.cubicalBall 2 v₀`) to the universal
cover `universalCover X v₀` by using contractibility (hence simple connectivity) of
`|(X.cubicalBall 2 v₀).barycentricSubdivision|`.

## Main declarations

- **Osajda thickening (`IsFiveLarge`)**:
  `AbstractCubeComplex.osajdaThickening_isFlag_of_isFiveLarge`,
  `AbstractCubeComplex.osajdaThickening_hasChordalFourCycles_of_isFiveLarge`,
  `AbstractCubeComplex.osajdaThickening_isFlagNoSquare_of_isFiveLarge`.
- **`α`-thickening**:
  `AbstractCubeComplex.isFlag_thickening_of_isFiveLarge`,
  `AbstractCubeComplex.hasChordalFourCycles_thickening_of_isFiveLarge`,
  `AbstractCubeComplex.isFlagNoSquare_thickening_of_isFiveLarge`.
- **Witnesses & sharpness**:
  `AbstractCubeComplex.osajdaThickening_isFlagNoSquare_cycleCubeComplex`,
  `AbstractCubeComplex.osajdaThickening_isFlagNoSquare_cycleCubeComplex_six`,
  `AbstractCubeComplex.isFlagNoSquare_thickening_cycleCubeComplex`,
  `AbstractCubeComplex.cycleCubeComplex_four_locallyFiveLarge_not_isFlagNoSquare`,
  `AbstractCubeComplex.cycleCubeComplex_five_locallyFiveLarge_not_isFiveLarge`.
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex
open PaperLib (SquareComplex)

namespace AbstractCubeComplex

/-! ### 1. Cubical 2-Ball Lifting Helpers -/

section BallLifting
variable {V : Type*}

private abbrev BallVert (X : AbstractCubeComplex V) (v₀ : V) :=
  { w : V // X.cubicalDist v₀ w ≤ 2 }

private abbrev BallEdge (X : AbstractCubeComplex V) (v₀ : V) :=
  { p : BallVert X v₀ × BallVert X v₀ // (X.cubicalBall 2 v₀).oneSkeleton.Adj p.1 p.2 }

private abbrev CubeEdge (X : AbstractCubeComplex V) :=
  { p : V × V // X.oneSkeleton.Adj p.1 p.2 }

variable {X : AbstractCubeComplex V}

private lemma cubicalAdj_self (X : AbstractCubeComplex V) (v : V) : X.cubicalAdj v v :=
  ⟨{v}, X.singleton_mem v, Finset.mem_singleton_self v, Finset.mem_singleton_self v⟩

private lemma cubicalDist_le_one_of_cubicalAdj {u v : V} (h : X.cubicalAdj u v) :
    X.cubicalDist u v ≤ 1 := by
  by_cases huv : u = v
  · subst huv; simp [cubicalDist_def]
  · rw [cubicalDist_def]
    exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons
      (cubicalAdjGraph_adj.mpr ⟨huv, h⟩) SimpleGraph.Walk.nil)).trans (by simp)

private lemma cubicalDist_le_two_of_cubicalAdj_mem {v₀ u x : V} {σ : Finset V}
    (h0u : X.cubicalAdj v₀ u) (hσ : σ ∈ X) (hu : u ∈ σ) (hx : x ∈ σ) :
    X.cubicalDist v₀ x ≤ 2 := by
  have hux : X.cubicalAdj u x := ⟨σ, hσ, hu, hx⟩
  by_cases h0 : v₀ = u
  · subst h0; exact (cubicalDist_le_one_of_cubicalAdj hux).trans (by decide)
  · by_cases h1 : u = x
    · subst h1; exact (cubicalDist_le_one_of_cubicalAdj h0u).trans (by decide)
    · rw [cubicalDist_def]
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons
        (cubicalAdjGraph_adj.mpr ⟨h0, h0u⟩)
        (SimpleGraph.Walk.cons (cubicalAdjGraph_adj.mpr ⟨h1, hux⟩) SimpleGraph.Walk.nil))

private def liftCubeToBall (v₀ : V) (σ : Finset V) : Finset (BallVert X v₀) := by
  classical exact σ.subtype (fun w ↦ X.cubicalDist v₀ w ≤ 2)

private lemma image_liftCubeToBall [DecidableEq V] {v₀ : V} {σ : Finset V}
    (hsub : ∀ x ∈ σ, X.cubicalDist v₀ x ≤ 2) :
    (liftCubeToBall (X := X) v₀ σ).image Subtype.val = σ := by
  ext x
  simp only [liftCubeToBall, Finset.mem_image, Finset.mem_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, hsub x hx, hx, rfl⟩⟩

private lemma mem_liftCubeToBall_of_mem {v₀ : V} {σ : Finset V}
    (hsub : ∀ x ∈ σ, X.cubicalDist v₀ x ≤ 2) {x : V} (hx : x ∈ σ) :
    (⟨x, hsub x hx⟩ : BallVert X v₀) ∈ liftCubeToBall (X := X) v₀ σ := by
  classical simpa [liftCubeToBall] using hx

private lemma liftCubeToBall_mem_cubicalBall {v₀ : V} {σ : Finset V}
    (hσ : σ ∈ X) (hsub : ∀ x ∈ σ, X.cubicalDist v₀ x ≤ 2) :
    liftCubeToBall (X := X) v₀ σ ∈ X.cubicalBall 2 v₀ := by
  classical rw [mem_cubicalBall_iff, image_liftCubeToBall hsub]
  exact hσ

private def ballEdgeToEdge (v₀ : V) (e : BallEdge X v₀) : CubeEdge X :=
  ⟨(e.1.1.1, e.1.2.1), by
    classical
    obtain ⟨hne, hmem⟩ := oneSkeleton_adj.mp e.2
    rw [mem_cubicalBall_iff, Finset.image_insert, Finset.image_singleton] at hmem
    exact oneSkeleton_adj.mpr ⟨fun heq ↦ hne (Subtype.ext heq), hmem⟩⟩

private lemma ballEdgeToEdge_opp (v₀ : V) (e : BallEdge X v₀) :
    ballEdgeToEdge v₀ ((X.cubicalBall 2 v₀).toSquareComplex.opp e) =
      X.toSquareComplex.opp (ballEdgeToEdge v₀ e) :=
  rfl

private lemma isPath_map_ballEdgeToEdge {v₀ : V} {a b : BallVert X v₀} {w : List (BallEdge X v₀)}
    (hw : (X.cubicalBall 2 v₀).toSquareComplex.IsPath a w b) :
    X.toSquareComplex.IsPath a.1 (w.map (ballEdgeToEdge v₀)) b.1 := by
  induction w generalizing a with
  | nil => exact congrArg Subtype.val hw
  | cons e t ih =>
    rcases hw with ⟨rfl, ht⟩
    exact ⟨rfl, ih ht⟩

private lemma isSquare_map_ballEdgeToEdge {v₀ : V} {e₁ e₂ e₃ e₄ : BallEdge X v₀}
    (hsq : (X.cubicalBall 2 v₀).toSquareComplex.isSquare e₁ e₂ e₃ e₄) :
    X.toSquareComplex.isSquare (ballEdgeToEdge v₀ e₁) (ballEdgeToEdge v₀ e₂)
      (ballEdgeToEdge v₀ e₃) (ballEdgeToEdge v₀ e₄) := by
  classical
  rcases hsq with ⟨h12, h23, h34, h41, τ, hτ, hdim, hset⟩
  have hσ : τ.image Subtype.val ∈ X := mem_cubicalBall_iff.mp hτ
  have hcard : (τ.image Subtype.val).card = 4 := by
    rw [Finset.card_image_of_injOn (Subtype.val_injective.injOn),
      card_eq_two_pow_cubeDim hτ, hdim]
    decide
  have hpow : 2 ^ X.cubeDim (τ.image Subtype.val) = 2 ^ 2 := by
    simpa [card_eq_two_pow_cubeDim hσ] using hcard
  have hσ_dim : X.cubeDim (τ.image Subtype.val) = 2 :=
    Nat.pow_right_injective (by decide : 1 < 2) hpow
  have hσ_set : (τ.image Subtype.val : Set V) =
      {(ballEdgeToEdge v₀ e₁).1.1, (ballEdgeToEdge v₀ e₂).1.1,
        (ballEdgeToEdge v₀ e₃).1.1, (ballEdgeToEdge v₀ e₄).1.1} := by
    rw [Finset.coe_image, hset]
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl | rfl | rfl <;> simp [ballEdgeToEdge]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨e₁.1.1, Or.inl rfl, rfl⟩
      · exact ⟨e₂.1.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨e₃.1.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨e₄.1.1, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  exact ⟨congrArg Subtype.val h12, congrArg Subtype.val h23,
    congrArg Subtype.val h34, congrArg Subtype.val h41, τ.image Subtype.val, hσ, hσ_dim, hσ_set⟩

private lemma homotopic_map_ballEdgeToEdge {v₀ : V} {a b : BallVert X v₀}
    {w₁ w₂ : List (BallEdge X v₀)}
    (hhom : (X.cubicalBall 2 v₀).toSquareComplex.Homotopic a b w₁ w₂) :
    X.toSquareComplex.Homotopic a.1 b.1
      (w₁.map (ballEdgeToEdge v₀)) (w₂.map (ballEdgeToEdge v₀)) := by
  induction hhom with
  | refl => exact SquareComplex.Homotopic.refl _
  | tail _ hs ih =>
    refine ih.trans ?_
    cases hs with
    | backtrack hb =>
      cases hb with
      | insert hp hs' heq =>
        rw [SquareComplex.homotopic_def]
        simpa [List.map_append, ballEdgeToEdge_opp] using Relation.ReflTransGen.single
          (.backtrack (SquareComplex.BacktrackStep.insert
            (isPath_map_ballEdgeToEdge hp) (isPath_map_ballEdgeToEdge hs')
            (congrArg Subtype.val heq)))
      | delete hp hs' heq =>
        rw [SquareComplex.homotopic_def]
        simpa [List.map_append, ballEdgeToEdge_opp] using Relation.ReflTransGen.single
          (.backtrack (SquareComplex.BacktrackStep.delete
            (isPath_map_ballEdgeToEdge hp) (isPath_map_ballEdgeToEdge hs')
            (congrArg Subtype.val heq)))
    | squareFlip hp hf =>
      cases hf with
      | flip p s hsq =>
        rw [SquareComplex.homotopic_def]
        simpa [List.map_append, ballEdgeToEdge_opp] using Relation.ReflTransGen.single
          (.squareFlip (by simpa [List.map_append] using isPath_map_ballEdgeToEdge hp)
            (.flip (p.map (ballEdgeToEdge v₀)) (s.map (ballEdgeToEdge v₀))
              (isSquare_map_ballEdgeToEdge hsq)))

private lemma exists_ballCubePath {v₀ u x y : V} {σ : Finset V}
    (h0u : X.cubicalAdj v₀ u) (hσ : σ ∈ X) (hu : u ∈ σ) (hx : x ∈ σ) (hy : y ∈ σ) :
    ∃ (hx2 : X.cubicalDist v₀ x ≤ 2) (hy2 : X.cubicalDist v₀ y ≤ 2) (wB : List (BallEdge X v₀)),
      (X.cubicalBall 2 v₀).toSquareComplex.IsPath ⟨x, hx2⟩ wB ⟨y, hy2⟩ ∧
      X.toSquareComplex.IsPath x (wB.map (ballEdgeToEdge v₀)) y ∧
      ∀ e ∈ wB.map (ballEdgeToEdge v₀), e.1.1 ∈ σ ∧ e.1.2 ∈ σ := by
  classical
  have hsub : ∀ z ∈ σ, X.cubicalDist v₀ z ≤ 2 := fun z hz ↦
    cubicalDist_le_two_of_cubicalAdj_mem h0u hσ hu hz
  have hσB := liftCubeToBall_mem_cubicalBall hσ hsub
  obtain ⟨wB, hwB, hwBsub⟩ := exists_cubePath hσB
    (mem_liftCubeToBall_of_mem hsub hx) (mem_liftCubeToBall_of_mem hsub hy)
  refine ⟨hsub x hx, hsub y hy, wB, hwB, isPath_map_ballEdgeToEdge hwB, fun e he ↦ ?_⟩
  obtain ⟨eB, heB, rfl⟩ := List.mem_map.mp he
  have hmem := hwBsub eB heB
  simp only [liftCubeToBall, Finset.mem_subtype] at hmem
  exact hmem

end BallLifting

/-! ### 2. Five-Large implies Flag-No-Square for Thickenings -/

section FiveLargeFlagNoSquare
variable {V : Type*} {X : AbstractCubeComplex V}

/-- If `X` is `5`-large (`IsFiveLarge`), then its Osajda thickening `X.osajdaThickening` is a flag
complex. -/
theorem osajdaThickening_isFlag_of_isFiveLarge (h5 : X.IsFiveLarge) :
    X.osajdaThickening.IsFlag := by
  classical
  obtain ⟨hloc, hball⟩ := isFiveLarge_iff.mp h5
  rw [AbstractSimplicialComplex.isFlag_iff]
  intro S hSne h2
  have ⟨v₀, hv₀⟩ := hSne
  have : ContractibleSpace (X.cubicalBall 2 v₀).barycentricSubdivision.Realization := hball v₀
  have hBSC : (X.cubicalBall 2 v₀).toSquareComplex.IsSimplyConnected :=
    simplyConnectedSpace_realization_imp_toSquareComplex_isSimplyConnected inferInstance
  have h0S : ∀ v ∈ S, X.cubicalAdj v₀ v := fun v hv ↦ by
    by_cases heq : v₀ = v
    · subst heq; exact cubicalAdj_self X v₀
    · obtain ⟨_, σ, hσ, hsub⟩ := mem_osajdaThickening_iff.mp
        (h2 (Finset.insert_subset_iff.mpr ⟨hv₀, Finset.singleton_subset_iff.mpr hv⟩)
          (Finset.card_pair heq))
      exact ⟨σ, hσ, hsub (Finset.mem_insert_self _ _),
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  let bv₀ : BallVert X v₀ :=
    ⟨v₀, (cubicalDist_le_one_of_cubicalAdj (cubicalAdj_self X v₀)).trans (by decide)⟩
  have hdata : ∀ x : S,
      ∃ (hx2 : X.cubicalDist v₀ x.1 ≤ 2) (wB : List (BallEdge X v₀)),
        (X.cubicalBall 2 v₀).toSquareComplex.IsPath bv₀ wB ⟨x.1, hx2⟩ ∧
        X.toSquareComplex.IsPath v₀ (wB.map (ballEdgeToEdge v₀)) x.1 := fun x ↦ by
    obtain ⟨σ, hσ, h0σ, hxσ⟩ := h0S x.1 x.2
    obtain ⟨_, hx2, wB, hwB, hwX, _⟩ :=
      exists_ballCubePath (cubicalAdj_self X v₀) hσ h0σ h0σ hxσ
    exact ⟨hx2, wB, hwB, hwX⟩
  let liftV (x : S) : UniversalCoverVertex X v₀ :=
    (UniversalCoverVertex.base X v₀).liftEndpoint (hdata x).choose_spec.choose_spec.2
  have hproj : ∀ x : S, (liftV x).proj = x.1 := fun x ↦
    UniversalCoverVertex.proj_liftEndpoint _ _
  let S_tilde : Finset (UniversalCoverVertex X v₀) := S.attach.image liftV
  have hS_tilde_ne : S_tilde.Nonempty :=
    ⟨liftV ⟨v₀, hv₀⟩, Finset.mem_image_of_mem liftV (Finset.mem_attach S ⟨v₀, hv₀⟩)⟩
  have h2_tilde : ∀ τ ⊆ S_tilde, τ.card = 2 → τ ∈ (universalCover X v₀).osajdaThickening := by
    intro τ hτ hτc
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hτc
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (hτ (Finset.mem_insert_self a {b}))
    obtain ⟨x₂, _, rfl⟩ :=
      Finset.mem_image.mp (hτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    have hx12 : x₁.1 ≠ x₂.1 := fun heq ↦ hab (congrArg liftV (Subtype.ext heq))
    have hpair : ({x₁.1, x₂.1} : Finset V) ∈ X.osajdaThickening :=
      h2 (Finset.insert_subset_iff.mpr ⟨x₁.2, Finset.singleton_subset_iff.mpr x₂.2⟩)
        (Finset.card_pair hx12)
    obtain ⟨_, σ₁₂, hσ₁₂, hsub₁₂⟩ := mem_osajdaThickening_iff.mp hpair
    have hx₁σ : x₁.1 ∈ σ₁₂ := hsub₁₂ (Finset.mem_insert_self _ _)
    have hx₂σ : x₂.1 ∈ σ₁₂ := hsub₁₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨_, hx2_2, wB₁₂, hwB₁₂, hw₁₂, hw₁₂_sub⟩ :=
      exists_ballCubePath (h0S x₁.1 x₁.2) hσ₁₂ hx₁σ hx₁σ hx₂σ
    let wB₁ := (hdata x₁).choose_spec.choose
    let hwB₁ : (X.cubicalBall 2 v₀).toSquareComplex.IsPath bv₀ wB₁
        ⟨x₁.1, (hdata x₁).choose⟩ := (hdata x₁).choose_spec.choose_spec.1
    let wB₂ := (hdata x₂).choose_spec.choose
    let hwB₂ : (X.cubicalBall 2 v₀).toSquareComplex.IsPath bv₀ wB₂
        ⟨x₂.1, (hdata x₂).choose⟩ := (hdata x₂).choose_spec.choose_spec.1
    have hhomB : (X.cubicalBall 2 v₀).toSquareComplex.Homotopic bv₀ ⟨x₂.1, hx2_2⟩
        (wB₁ ++ wB₁₂) wB₂ :=
      hBSC.homotopic_of_isPath (hwB₁.append hwB₁₂) hwB₂
    have hhomX : X.toSquareComplex.Homotopic v₀ x₂.1
        (wB₁.map (ballEdgeToEdge v₀) ++ wB₁₂.map (ballEdgeToEdge v₀))
        (wB₂.map (ballEdgeToEdge v₀)) := by
      simpa [List.map_append] using homotopic_map_ballEdgeToEdge hhomB
    have hw₁₂' : X.toSquareComplex.IsPath (liftV x₁).proj
        (wB₁₂.map (ballEdgeToEdge v₀)) x₂.1 := by
      rw [hproj]; exact hw₁₂
    have hlift_eq : (liftV x₁).liftEndpoint hw₁₂' = liftV x₂ := by
      have h1 := (UniversalCoverVertex.liftEndpoint_append (UniversalCoverVertex.base X v₀)
        (hdata x₁).choose_spec.choose_spec.2 hw₁₂).symm
      exact h1.trans (UniversalCoverVertex.liftEndpoint_congr_homotopic _ _ _ hhomX)
    obtain ⟨ρ, hρ, hx1ρ, _, hmem_ρ⟩ :=
      exists_cube_universalCover_containing (liftV x₁) hσ₁₂ (by rw [hproj]; exact hx₁σ)
    have hx2ρ : liftV x₂ ∈ ρ := hlift_eq ▸ hmem_ρ hw₁₂' hw₁₂_sub
    exact mem_osajdaThickening_iff.mpr ⟨Finset.insert_nonempty _ _, ρ, hρ,
      Finset.insert_subset_iff.mpr ⟨hx1ρ, Finset.singleton_subset_iff.mpr hx2ρ⟩⟩
  have hS_tilde_mem : S_tilde ∈ (universalCover X v₀).osajdaThickening :=
    AbstractSimplicialComplex.isFlag_iff.mp
      (PaperLib.AbstractCubeComplex.osajdaThickening_isFlag_of_isSimplyConnected
        (isSimplyConnected_toSquareComplex_universalCover X v₀)
        fun v ↦ (isLocallyFiveLarge_iff.mp
          (universalCover_isLocallyFiveLarge hloc v₀) v).isFlag)
      hS_tilde_ne h2_tilde
  obtain ⟨_, τ, hτ, hsubτ⟩ := mem_osajdaThickening_iff.mp hS_tilde_mem
  refine mem_osajdaThickening_iff.mpr
    ⟨hSne, τ.image UniversalCoverVertex.proj, proj_image_mem_of_mem_universalCover hτ,
      fun v hv ↦ ?_⟩
  have hmem_τ : liftV ⟨v, hv⟩ ∈ τ :=
    hsubτ (Finset.mem_image_of_mem liftV (Finset.mem_attach S ⟨v, hv⟩))
  exact Finset.mem_image.mpr ⟨liftV ⟨v, hv⟩, hmem_τ, hproj ⟨v, hv⟩⟩

/-- If `X` is `5`-large (`IsFiveLarge`), then `X.osajdaThickening.oneSkeleton` has chordal
`4`-cycles. -/
theorem osajdaThickening_hasChordalFourCycles_of_isFiveLarge (h5 : X.IsFiveLarge) :
    X.osajdaThickening.oneSkeleton.HasChordalFourCycles := by
  classical
  obtain ⟨hloc, hball⟩ := isFiveLarge_iff.mp h5
  intro v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 a01 a12 a23 a30
  have : ContractibleSpace (X.cubicalBall 2 v₀).barycentricSubdivision.Realization := hball v₀
  have hBSC : (X.cubicalBall 2 v₀).toSquareComplex.IsSimplyConnected :=
    simplyConnectedSpace_realization_imp_toSquareComplex_isSimplyConnected inferInstance
  obtain ⟨σ₀₁, hσ₀₁, hv0_01, hv1_01⟩ := (oneSkeleton_osajdaThickening_adj_iff.mp a01).2
  obtain ⟨σ₁₂, hσ₁₂, hv1_12, hv2_12⟩ := (oneSkeleton_osajdaThickening_adj_iff.mp a12).2
  obtain ⟨σ₂₃, hσ₂₃, hv2_23, hv3_23⟩ := (oneSkeleton_osajdaThickening_adj_iff.mp a23).2
  obtain ⟨σ₃₀, hσ₃₀, hv3_30, hv0_30⟩ := (oneSkeleton_osajdaThickening_adj_iff.mp a30).2
  have hc01 : X.cubicalAdj v₀ v₁ := ⟨σ₀₁, hσ₀₁, hv0_01, hv1_01⟩
  have hc03 : X.cubicalAdj v₀ v₃ := ⟨σ₃₀, hσ₃₀, hv0_30, hv3_30⟩
  obtain ⟨h0_2a, _, wB₀₁, hwB₀₁, hw₀₁, hsub₀₁⟩ :=
    exists_ballCubePath (cubicalAdj_self X v₀) hσ₀₁ hv0_01 hv0_01 hv1_01
  obtain ⟨_, _, wB₁₂, hwB₁₂, hw₁₂, hsub₁₂⟩ :=
    exists_ballCubePath hc01 hσ₁₂ hv1_12 hv1_12 hv2_12
  obtain ⟨_, _, wB₂₃, hwB₂₃, hw₂₃, hsub₂₃⟩ :=
    exists_ballCubePath hc03 hσ₂₃ hv3_23 hv2_23 hv3_23
  obtain ⟨_, _, wB₃₀, hwB₃₀, hw₃₀, hsub₃₀⟩ :=
    exists_ballCubePath (cubicalAdj_self X v₀) hσ₃₀ hv0_30 hv3_30 hv0_30
  have hhomB : (X.cubicalBall 2 v₀).toSquareComplex.Homotopic
      ⟨v₀, h0_2a⟩ ⟨v₀, h0_2a⟩ (wB₀₁ ++ wB₁₂ ++ wB₂₃ ++ wB₃₀) [] :=
    hBSC.2 ⟨v₀, h0_2a⟩ _ (((hwB₀₁.append hwB₁₂).append hwB₂₃).append hwB₃₀)
  have hhomX : X.toSquareComplex.Homotopic v₀ v₀
      ((wB₀₁.map (ballEdgeToEdge v₀)) ++ (wB₁₂.map (ballEdgeToEdge v₀)) ++
        (wB₂₃.map (ballEdgeToEdge v₀)) ++ (wB₃₀.map (ballEdgeToEdge v₀))) [] := by
    simpa [List.map_append] using homotopic_map_ballEdgeToEdge hhomB
  let u₀ := UniversalCoverVertex.base X v₀
  have hu₀_proj : u₀.proj = v₀ := UniversalCoverVertex.proj_base X v₀
  have hw₀₁' : X.toSquareComplex.IsPath u₀.proj (wB₀₁.map (ballEdgeToEdge v₀)) v₁ := by
    rw [hu₀_proj]; exact hw₀₁
  let u₁ := u₀.liftEndpoint hw₀₁'
  have hu₁_proj : u₁.proj = v₁ := UniversalCoverVertex.proj_liftEndpoint _ _
  have hw₁₂' : X.toSquareComplex.IsPath u₁.proj (wB₁₂.map (ballEdgeToEdge v₀)) v₂ := by
    rw [hu₁_proj]; exact hw₁₂
  let u₂ := u₀.liftEndpoint (hw₀₁'.append hw₁₂)
  have hu₂_proj : u₂.proj = v₂ := UniversalCoverVertex.proj_liftEndpoint _ _
  have hu₂_eq : u₂ = u₁.liftEndpoint hw₁₂' :=
    UniversalCoverVertex.liftEndpoint_append u₀ hw₀₁' hw₁₂
  have hw₂₃' : X.toSquareComplex.IsPath u₂.proj (wB₂₃.map (ballEdgeToEdge v₀)) v₃ := by
    rw [hu₂_proj]; exact hw₂₃
  let u₃ := u₀.liftEndpoint ((hw₀₁'.append hw₁₂).append hw₂₃)
  have hu₃_proj : u₃.proj = v₃ := UniversalCoverVertex.proj_liftEndpoint _ _
  have hu₃_eq : u₃ = u₂.liftEndpoint hw₂₃' :=
    UniversalCoverVertex.liftEndpoint_append u₀ (hw₀₁'.append hw₁₂) hw₂₃
  have hw₃₀' : X.toSquareComplex.IsPath u₃.proj (wB₃₀.map (ballEdgeToEdge v₀)) v₀ := by
    rw [hu₃_proj]; exact hw₃₀
  let u₄ := u₀.liftEndpoint (((hw₀₁'.append hw₁₂).append hw₂₃).append hw₃₀)
  have hu₄_eq3 : u₄ = u₃.liftEndpoint hw₃₀' :=
    UniversalCoverVertex.liftEndpoint_append u₀ ((hw₀₁'.append hw₁₂).append hw₂₃) hw₃₀
  have hu₄_eq : u₄ = u₀ :=
    (UniversalCoverVertex.liftEndpoint_base_eq_base_iff
      (((hw₀₁'.append hw₁₂).append hw₂₃).append hw₃₀)).mpr hhomX
  have mk_adj : ∀ {x y : UniversalCoverVertex X v₀} {σ : Finset V} {v : V}
      {w : List (CubeEdge X)},
      σ ∈ X → x.proj ∈ σ → ∀ (hw : X.toSquareComplex.IsPath x.proj w v),
      (∀ a ∈ w, a.1.1 ∈ σ ∧ a.1.2 ∈ σ) → y = x.liftEndpoint hw → x ≠ y →
      (universalCover X v₀).osajdaThickening.oneSkeleton.Adj x y :=
    fun {x y _ _ _} hσ hx hw hsub hy hne ↦ by
      obtain ⟨τ, hτ, hxτ, _, hmem⟩ := exists_cube_universalCover_containing x hσ hx
      exact oneSkeleton_osajdaThickening_adj_iff.mpr
        ⟨hne, τ, hτ, hxτ, hy ▸ hmem hw hsub⟩
  have hn01 : u₀ ≠ u₁ := fun h ↦
    h01 (hu₀_proj.symm.trans ((congrArg UniversalCoverVertex.proj h).trans hu₁_proj))
  have hn02 : u₀ ≠ u₂ := fun h ↦
    h02 (hu₀_proj.symm.trans ((congrArg UniversalCoverVertex.proj h).trans hu₂_proj))
  have hn03 : u₀ ≠ u₃ := fun h ↦
    h03 (hu₀_proj.symm.trans ((congrArg UniversalCoverVertex.proj h).trans hu₃_proj))
  have hn12 : u₁ ≠ u₂ := fun h ↦
    h12 (hu₁_proj.symm.trans ((congrArg UniversalCoverVertex.proj h).trans hu₂_proj))
  have hn13 : u₁ ≠ u₃ := fun h ↦
    h13 (hu₁_proj.symm.trans ((congrArg UniversalCoverVertex.proj h).trans hu₃_proj))
  have hn23 : u₂ ≠ u₃ := fun h ↦
    h23 (hu₂_proj.symm.trans ((congrArg UniversalCoverVertex.proj h).trans hu₃_proj))
  have ha01_tilde := mk_adj hσ₀₁ (hu₀_proj.symm ▸ hv0_01) hw₀₁' hsub₀₁ rfl hn01
  have ha12_tilde := mk_adj hσ₁₂ (hu₁_proj.symm ▸ hv1_12) hw₁₂' hsub₁₂ hu₂_eq hn12
  have ha23_tilde := mk_adj hσ₂₃ (hu₂_proj.symm ▸ hv2_23) hw₂₃' hsub₂₃ hu₃_eq hn23
  have ha30_tilde :=
    mk_adj hσ₃₀ (hu₃_proj.symm ▸ hv3_30) hw₃₀' hsub₃₀ (hu₄_eq.symm.trans hu₄_eq3) hn03.symm
  have hchord := osajdaThickening_hasChordalFourCycles_of_isSimplyConnected
    (isSimplyConnected_toSquareComplex_universalCover X v₀)
    (universalCover_isLocallyFiveLarge hloc v₀)
    hn01 hn02 hn03 hn12 hn13 hn23 ha01_tilde ha12_tilde ha23_tilde ha30_tilde
  rcases hchord with hc | hc
  · obtain ⟨τ, hτ, h0τ, h2τ⟩ := (oneSkeleton_osajdaThickening_adj_iff.mp hc).2
    exact Or.inl (oneSkeleton_osajdaThickening_adj_iff.mpr
      ⟨h02, τ.image UniversalCoverVertex.proj, proj_image_mem_of_mem_universalCover hτ,
        Finset.mem_image.mpr ⟨u₀, h0τ, hu₀_proj⟩,
        Finset.mem_image.mpr ⟨u₂, h2τ, hu₂_proj⟩⟩)
  · obtain ⟨τ, hτ, h1τ, h3τ⟩ := (oneSkeleton_osajdaThickening_adj_iff.mp hc).2
    exact Or.inr (oneSkeleton_osajdaThickening_adj_iff.mpr
      ⟨h13, τ.image UniversalCoverVertex.proj, proj_image_mem_of_mem_universalCover hτ,
        Finset.mem_image.mpr ⟨u₁, h1τ, hu₁_proj⟩,
        Finset.mem_image.mpr ⟨u₃, h3τ, hu₃_proj⟩⟩)

/-- If `X` is `5`-large (`IsFiveLarge`), then its Osajda thickening `X.osajdaThickening` is
flag-no-square (`IsFlagNoSquare`). -/
theorem osajdaThickening_isFlagNoSquare_of_isFiveLarge (h5 : X.IsFiveLarge) :
    X.osajdaThickening.IsFlagNoSquare :=
  ⟨osajdaThickening_isFlag_of_isFiveLarge h5,
    osajdaThickening_hasChordalFourCycles_of_isFiveLarge h5⟩

end FiveLargeFlagNoSquare

section AlphaThickeningFiveLarge
variable {V Y : Type*} (X : AbstractCubeComplex V) (α : Y → V)

/-- If `X` is `5`-large (`IsFiveLarge`), then `X.thickening α` is a flag complex for every
map `α : Y → V`. -/
theorem isFlag_thickening_of_isFiveLarge (h5 : X.IsFiveLarge) :
    (X.thickening α).IsFlag :=
  X.isFlag_thickening_of_osajda α (osajdaThickening_isFlag_of_isFiveLarge h5)

/-- If `X` is `5`-large (`IsFiveLarge`), then `(X.thickening α).oneSkeleton` has chordal
`4`-cycles for every map `α : Y → V`. -/
theorem hasChordalFourCycles_thickening_of_isFiveLarge (h5 : X.IsFiveLarge) :
    (X.thickening α).oneSkeleton.HasChordalFourCycles :=
  X.hasChordalFourCycles_thickening_of_osajda α
    (osajdaThickening_hasChordalFourCycles_of_isFiveLarge h5)

/-- **Flag-no-square inheritance for `5`-large cube complexes**: if `X` is `5`-large
(`IsFiveLarge`), then for every map `α : Y → V`, the `α`-thickening `X.thickening α` is
flag-no-square (`IsFlagNoSquare`). -/
theorem isFlagNoSquare_thickening_of_isFiveLarge (h5 : X.IsFiveLarge) :
    (X.thickening α).IsFlagNoSquare :=
  X.isFlagNoSquare_thickening_of_osajda α (osajdaThickening_isFlagNoSquare_of_isFiveLarge h5)

end AlphaThickeningFiveLarge

/-! ### 3. `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

private def cycleLoop (k : ℕ)
    (hadj : ∀ x : ZMod k, (cycleCubeComplex k).oneSkeleton.Adj x (x + 1)) :
    ℕ → List (CubeEdge (cycleCubeComplex k))
  | 0 => []
  | n + 1 =>
    cycleLoop k hadj n ++ [⟨((n : ZMod k), (n : ZMod k) + 1), hadj (n : ZMod k)⟩]

private lemma cycleCubeComplex_not_isSimplyConnected {k : ℕ} (hk : 3 ≤ k) :
    ¬ (cycleCubeComplex k).toSquareComplex.IsSimplyConnected := by
  have : NeZero k := ⟨by omega⟩
  have h1ne : (1 : ZMod k) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega : k ≠ 1), ZMod.val_zero] at hv
    omega
  have h2ne : (2 : ZMod k) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    have hv2 : (2 : ZMod k).val = 2 := by
      simpa using (ZMod.val_natCast_of_lt (by omega : 2 < k) : ((2 : ℕ) : ZMod k).val = 2)
    rw [hv2, ZMod.val_zero] at hv
    omega
  let stepInt : CubeEdge (cycleCubeComplex k) → ℤ :=
    fun e ↦ if e.1.2 = e.1.1 + 1 then 1 else -1
  have hstep_opp : ∀ e, stepInt ((cycleCubeComplex k).toSquareComplex.opp e) = -stepInt e := by
    intro e
    have hadj := (cycleCubeComplex_oneSkeleton_adj.mp e.2).2
    change (if e.1.1 = e.1.2 + 1 then (1 : ℤ) else -1) = -(if e.1.2 = e.1.1 + 1 then 1 else -1)
    rcases hadj with h | h
    · have hnot : ¬ e.1.1 = e.1.2 + 1 := fun h' ↦ h2ne (by rw [h] at h'; linear_combination -h')
      rw [ite_eq_right hnot, ite_eq_left h]
    · have hnot : ¬ e.1.2 = e.1.1 + 1 := fun h' ↦ h2ne (by rw [h] at h'; linear_combination -h')
      rw [ite_eq_left h, ite_eq_right hnot]
      rfl
  have hno_sq : ∀ e₁ e₂ e₃ e₄, ¬ (cycleCubeComplex k).toSquareComplex.isSquare e₁ e₂ e₃ e₄ := by
    intro e₁ e₂ e₃ e₄ ⟨_, _, _, _, σ, hσ, hdim, _⟩
    have hcard4 : σ.card = 4 := by rw [card_eq_two_pow_cubeDim hσ, hdim]; decide
    rcases mem_cycleCubeComplex_iff.mp hσ with ⟨_, rfl⟩ | ⟨i, rfl⟩
    · simp at hcard4
    · have : ({i, i + 1} : Finset (ZMod k)).card ≤ 2 := Finset.card_le_two
      omega
  have hsum_inv : ∀ {u v : ZMod k} {w₁ w₂ : List (CubeEdge (cycleCubeComplex k))},
      (cycleCubeComplex k).toSquareComplex.Homotopic u v w₁ w₂ →
      (w₁.map stepInt).sum = (w₂.map stepInt).sum := by
    intro u v w₁ w₂ h
    induction h with
    | refl => rfl
    | tail _ hs ih =>
      refine ih.trans ?_
      cases hs with
      | backtrack hb =>
        cases hb with
        | @insert p s m e _ _ _ =>
          have hopp := hstep_opp e
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          rw [hopp]; ring
        | @delete p s m e _ _ _ =>
          have hopp := hstep_opp e
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          rw [hopp]; ring
      | squareFlip _ hf =>
        cases hf with
        | flip _ _ hsq => exact (hno_sq _ _ _ _ hsq).elim
  have hadj_step : ∀ x : ZMod k, (cycleCubeComplex k).oneSkeleton.Adj x (x + 1) := fun x ↦
    cycleCubeComplex_oneSkeleton_adj.mpr ⟨fun h ↦ h1ne (by linear_combination -h), .inl rfl⟩
  have hloop_path : ∀ n : ℕ,
      (cycleCubeComplex k).toSquareComplex.IsPath (0 : ZMod k)
        (cycleLoop k hadj_step n) (n : ZMod k) := by
    intro n
    induction n with
    | zero => simp [cycleLoop]
    | succ n ih =>
      refine ih.append (SquareComplex.isPath_singleton.mpr ⟨rfl, ?_⟩)
      simp [Nat.cast_add, Nat.cast_one]
  have hloop_sum : ∀ n : ℕ, ((cycleLoop k hadj_step n).map stepInt).sum = (n : ℤ) := by
    intro n
    induction n with
    | zero => simp [cycleLoop]
    | succ n ih =>
      simp only [cycleLoop, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, ih]
      simp [stepInt]
  intro hSC
  have hclosed :
      (cycleCubeComplex k).toSquareComplex.IsPath (0 : ZMod k)
        (cycleLoop k hadj_step k) (0 : ZMod k) := by
    simpa [ZMod.natCast_self] using hloop_path k
  have hhom := hSC.2 0 (cycleLoop k hadj_step k) hclosed
  have heq := hsum_inv hhom
  rw [hloop_sum k] at heq
  simp at heq
  omega

/-- Non-vacuity `[Nontrivial]` positive witness: for every `k ≥ 6`, `cycleCubeComplex k` is
`5`-large on a nontrivial vertex type `ZMod k`, its square complex is **not** simply connected
(so the `IsCATZero`/`IsSimplyConnected` results do not apply), yet `osajdaThickening` is
flag-no-square (`IsFlagNoSquare`). -/
theorem osajdaThickening_isFlagNoSquare_cycleCubeComplex {k : ℕ} (hk : 6 ≤ k) :
    Nontrivial (ZMod k) ∧ (cycleCubeComplex k).IsFiveLarge ∧
      ¬ (cycleCubeComplex k).toSquareComplex.IsSimplyConnected ∧
      (cycleCubeComplex k).osajdaThickening.IsFlagNoSquare := by
  have : NeZero k := ⟨by omega⟩
  have hnt : Nontrivial (ZMod k) := ⟨0, 1, fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : k ≠ 1)] at hv
    omega⟩
  have h5 := cycleCubeComplex.isFiveLarge hk
  exact ⟨hnt, h5, cycleCubeComplex_not_isSimplyConnected (by omega),
    osajdaThickening_isFlagNoSquare_of_isFiveLarge h5⟩

/-- Concrete `[Nontrivial]` witness at `k = 6`: `(cycleCubeComplex 6).osajdaThickening` is
flag-no-square (`IsFlagNoSquare`). -/
theorem osajdaThickening_isFlagNoSquare_cycleCubeComplex_six :
    (cycleCubeComplex 6).osajdaThickening.IsFlagNoSquare :=
  (osajdaThickening_isFlagNoSquare_cycleCubeComplex (by decide)).2.2.2

/-- For every `k ≥ 6` and any map `α : Y → ZMod k`, `(cycleCubeComplex k).thickening α` is
flag-no-square (`IsFlagNoSquare`). -/
theorem isFlagNoSquare_thickening_cycleCubeComplex {k : ℕ} (hk : 6 ≤ k) {Y : Type*}
    (α : Y → ZMod k) : ((cycleCubeComplex k).thickening α).IsFlagNoSquare :=
  (cycleCubeComplex k).isFlagNoSquare_thickening_of_isFiveLarge α (cycleCubeComplex.isFiveLarge hk)

/-- **Sharpness witness for local vs. global `5`-largeness**: `cycleCubeComplex 4` is locally
`5`-large on a nontrivial vertex type `ZMod 4`, yet it fails `IsFiveLarge` and its Osajda
thickening fails both `HasChordalFourCycles` and `IsFlagNoSquare` (showing local `5`-largeness
alone is insufficient without contractibility of cubical `2`-balls). -/
theorem cycleCubeComplex_four_locallyFiveLarge_not_isFlagNoSquare :
    Nontrivial (ZMod 4) ∧ (cycleCubeComplex 4).IsLocallyFiveLarge ∧
      ¬ (cycleCubeComplex 4).IsFiveLarge ∧
      ¬ (cycleCubeComplex 4).osajdaThickening.oneSkeleton.HasChordalFourCycles ∧
      ¬ (cycleCubeComplex 4).osajdaThickening.IsFlagNoSquare := by
  have hnt : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  have hadj : ∀ i : ZMod 4, (cycleCubeComplex 4).osajdaThickening.oneSkeleton.Adj i (i + 1) :=
    fun i ↦ oneSkeleton_osajdaThickening_adj_iff.mpr
      ⟨by revert i; decide, {i, i + 1}, mem_cycleCubeComplex_iff.mpr (.inr ⟨i, rfl⟩),
        by simp, by simp⟩
  have hno_ch : ¬ (cycleCubeComplex 4).osajdaThickening.oneSkeleton.HasChordalFourCycles := by
    intro hch
    have hdiag := hch (v₀ := (0 : ZMod 4)) (v₁ := 1) (v₂ := 2) (v₃ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hadj 0) (hadj 1) (hadj 2) (hadj 3)
    have hnot : ∀ a b : ZMod 4, a + 2 = b →
        ¬ (cycleCubeComplex 4).osajdaThickening.oneSkeleton.Adj a b := by
      intro a b hab hadj_ab
      obtain ⟨σ, hσ, haσ, hbσ⟩ := (oneSkeleton_osajdaThickening_adj_iff.mp hadj_ab).2
      rcases mem_cycleCubeComplex_iff.mp hσ with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [Finset.mem_singleton] at haσ hbσ
        subst haσ hbσ
        have h20 : (2 : ZMod 4) = 0 := by linear_combination hab
        revert h20; decide
      · simp only [Finset.mem_insert, Finset.mem_singleton] at haσ hbσ
        rcases haσ with rfl | rfl <;> rcases hbσ with rfl | rfl
        · have h20 : (2 : ZMod 4) = 0 := by linear_combination hab
          revert h20; decide
        · have h10 : (1 : ZMod 4) = 0 := by linear_combination hab
          revert h10; decide
        · have h30 : (3 : ZMod 4) = 0 := by linear_combination hab
          revert h30; decide
        · have h20 : (2 : ZMod 4) = 0 := by linear_combination hab
          revert h20; decide
    rcases hdiag with hc | hc
    · exact hnot 0 2 (by decide) hc
    · exact hnot 1 3 (by decide) hc
  exact ⟨hnt, cycleCubeComplex.isLocallyFiveLarge 4, cycleCubeComplex.not_isFiveLarge_four,
    hno_ch, fun h ↦ hno_ch h.hasChordalFourCycles_oneSkeleton⟩

/-- **Sharpness witness at the `k = 5` boundary**: `cycleCubeComplex 5` is locally `5`-large on
a nontrivial vertex type `ZMod 5`, yet fails `IsFiveLarge`. -/
theorem cycleCubeComplex_five_locallyFiveLarge_not_isFiveLarge :
    Nontrivial (ZMod 5) ∧ (cycleCubeComplex 5).IsLocallyFiveLarge ∧
      ¬ (cycleCubeComplex 5).IsFiveLarge :=
  ⟨⟨0, 1, by decide⟩, cycleCubeComplex.isLocallyFiveLarge 5, cycleCubeComplex.not_isFiveLarge_five⟩

end Witnesses

end AbstractCubeComplex
