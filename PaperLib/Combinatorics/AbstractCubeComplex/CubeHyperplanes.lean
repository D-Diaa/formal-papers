module

public import PaperLib.Combinatorics.AbstractCubeComplex.CubeConvexity

/-!
# Hyperplane Crossing Characterization of Cubical Adjacency

This module develops crossing hyperplanes (`HyperplaneCrosses`) and hyperplane carriers
(`hyperplaneCarrier`) on the combinatorial square complex `X.toSquareComplex` of an abstract
cube complex `X`, proves geodesic convexity of hyperplane carriers, and establishes the
hyperplane-crossing characterization of cubical adjacency
(`AbstractCubeComplex.cubicalAdj_iff_forall_hyperplaneCrosses`).

## Main declarations

- `AbstractCubeComplex.HyperplaneCrosses`, `AbstractCubeComplex.hyperplaneCrosses_def`,
  `AbstractCubeComplex.hyperplaneCrosses_iff`.
- `AbstractCubeComplex.hyperplaneDiff_congr_basepoint`,
  `AbstractCubeComplex.adj_hyperplaneDiff_eq_singleton`,
  `AbstractCubeComplex.adj_of_update_hyperplaneEmbed`,
  `AbstractCubeComplex.hyperplaneEmbed_median_apply`,
  `AbstractCubeComplex.hyperplaneCrosses_of_cubicalAdj`,
  `AbstractCubeComplex.hyperplaneCrosses_of_fourQuadrants`.
- `AbstractCubeComplex.cubicalAdj_iff_forall_hyperplaneCrosses`.
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex
open PaperLib (SquareComplex)

namespace AbstractCubeComplex

section HyperplanesAndAdjacency
variable {V : Type*} {X : AbstractCubeComplex V}

private abbrev SCEdge {V : Type*} (X : AbstractCubeComplex V) : Type _ :=
  { p : V × V // X.oneSkeleton.Adj p.1 p.2 }

private def flipCoordPred [DecidableEq V] (σ : Finset V)
    (e : σ ≃ (Fin (X.cubeDim σ) → Bool)) (i : Fin (X.cubeDim σ))
    (g : { p : V × V // X.oneSkeleton.Adj p.1 p.2 }) : Bool :=
  if h : g.1.1 ∈ σ ∧ g.1.2 ∈ σ then
    decide (e ⟨g.1.2, h.2⟩ = SquareComplex.flipBit (e ⟨g.1.1, h.1⟩) i)
  else false

private lemma flipCoordPred_of_flip [DecidableEq V] {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)} (i j : Fin (X.cubeDim σ))
    {a b : V} (ha : a ∈ σ) (hb : b ∈ σ) (hadj : X.oneSkeleton.Adj a b)
    (heq : e ⟨b, hb⟩ = SquareComplex.flipBit (e ⟨a, ha⟩) j) :
    flipCoordPred (X := X) σ e i ⟨(a, b), hadj⟩ = decide (j = i) := by
  rw [flipCoordPred, dite_eq_left ⟨ha, hb⟩, Bool.eq_iff_iff, decide_eq_true_eq,
    decide_eq_true_eq, heq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  have h0 := congrFun h j
  rw [SquareComplex.flipBit_self, SquareComplex.flipBit_apply_ne _ hne] at h0
  cases h : e ⟨a, ha⟩ j <;> simp [h] at h0

/-- Two hyperplanes `H₁` and `H₂` of `X.toSquareComplex` *cross* if `H₁ ≠ H₂` and they appear as
adjacent edges of a common square `2`-cell. -/
@[expose] def HyperplaneCrosses (X : AbstractCubeComplex V)
    (H₁ H₂ : X.toSquareComplex.Hyperplane) : Prop :=
  H₁ ≠ H₂ ∧ ∃ e₁ e₂ e₃ e₄ : { p : V × V // X.oneSkeleton.Adj p.1 p.2 },
    X.toSquareComplex.isSquare e₁ e₂ e₃ e₄ ∧
    X.toSquareComplex.hyperplaneOf e₁ = H₁ ∧ X.toSquareComplex.hyperplaneOf e₂ = H₂

lemma hyperplaneCrosses_def (X : AbstractCubeComplex V)
    (H₁ H₂ : X.toSquareComplex.Hyperplane) :
    HyperplaneCrosses X H₁ H₂ =
      (H₁ ≠ H₂ ∧ ∃ e₁ e₂ e₃ e₄ : { p : V × V // X.oneSkeleton.Adj p.1 p.2 },
        X.toSquareComplex.isSquare e₁ e₂ e₃ e₄ ∧
        X.toSquareComplex.hyperplaneOf e₁ = H₁ ∧ X.toSquareComplex.hyperplaneOf e₂ = H₂) := rfl

@[simp] lemma hyperplaneCrosses_iff {X : AbstractCubeComplex V}
    {H₁ H₂ : X.toSquareComplex.Hyperplane} :
    HyperplaneCrosses X H₁ H₂ ↔
      H₁ ≠ H₂ ∧ ∃ e₁ e₂ e₃ e₄ : { p : V × V // X.oneSkeleton.Adj p.1 p.2 },
        X.toSquareComplex.isSquare e₁ e₂ e₃ e₄ ∧
        X.toSquareComplex.hyperplaneOf e₁ = H₁ ∧ X.toSquareComplex.hyperplaneOf e₂ = H₂ := Iff.rfl

private def hyperplaneCarrier (X : AbstractCubeComplex V) (v₀ : V)
    (H : X.toSquareComplex.Hyperplane) (b : Bool) : Set V :=
  { x : V | X.toSquareComplex.hyperplaneEmbed v₀ x H = b ∧
    ∃ y : V, X.oneSkeleton.Adj x y ∧ X.toSquareComplex.hyperplaneEmbed v₀ y H = !b }

/-- The set of hyperplanes separating `u` and `v` in `X.toSquareComplex` is independent of the
parity-embedding basepoint. -/
lemma hyperplaneDiff_congr_basepoint
    (hSC : X.toSquareComplex.IsSimplyConnected) (v₀ v₁ u v : V) :
    X.toSquareComplex.hyperplaneDiff v₀ u v = X.toSquareComplex.hyperplaneDiff v₁ u v := by
  obtain ⟨w, hpw⟩ := SquareComplex.reachable_iff_exists_isPath.mp (hSC.1 u v)
  ext H
  have h0 := SquareComplex.hyperplaneEmbed_xor hSC v₀ hpw H
  have h1 := SquareComplex.hyperplaneEmbed_xor hSC v₁ hpw H
  have heq : xor (X.toSquareComplex.hyperplaneEmbed v₀ u H)
      (X.toSquareComplex.hyperplaneEmbed v₀ v H) =
      xor (X.toSquareComplex.hyperplaneEmbed v₁ u H)
        (X.toSquareComplex.hyperplaneEmbed v₁ v H) := h0.trans h1.symm
  change (X.toSquareComplex.hyperplaneEmbed v₀ u H ≠ X.toSquareComplex.hyperplaneEmbed v₀ v H) ↔
    (X.toSquareComplex.hyperplaneEmbed v₁ u H ≠ X.toSquareComplex.hyperplaneEmbed v₁ v H)
  revert heq
  cases X.toSquareComplex.hyperplaneEmbed v₀ u H <;>
    cases X.toSquareComplex.hyperplaneEmbed v₀ v H <;>
    cases X.toSquareComplex.hyperplaneEmbed v₁ u H <;>
    cases X.toSquareComplex.hyperplaneEmbed v₁ v H <;> decide

/-- Across a single `1`-skeleton edge, `hyperplaneDiff` is the singleton of the edge's
hyperplane. -/
lemma adj_hyperplaneDiff_eq_singleton
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    (v₀ : V) {u v : V} (hadj : X.oneSkeleton.Adj u v) :
    X.toSquareComplex.hyperplaneDiff v₀ u v =
      {X.toSquareComplex.hyperplaneOf ⟨(u, v), hadj⟩} := by
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  let e : SCEdge X := ⟨(u, v), hadj⟩
  have hpe : X.toSquareComplex.IsPath u [e] v :=
    SquareComplex.isPath_singleton.mpr ⟨rfl, rfl⟩
  have hdist1 : X.toSquareComplex.oneSkeleton.dist u v = 1 := by
    rw [X.toSquareComplex_oneSkeleton]
    exact X.oneSkeleton.dist_eq_one_iff_adj.mpr hadj
  have hdiff :=
    SquareComplex.hyperplaneDiff_eq_setOf_mem_geodesic hSC hEmb hNoSh hCube v₀ hpe
      (by rw [List.length_singleton, hdist1])
  rw [hdiff]
  ext H; simp [e]

private lemma hyperplaneDiff_eq_singleton_iff_adj
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    (v₀ : V) {u v : V} (H : X.toSquareComplex.Hyperplane) :
    X.toSquareComplex.hyperplaneDiff v₀ u v = {H} ↔
      ∃ hadj : X.oneSkeleton.Adj u v, X.toSquareComplex.hyperplaneOf ⟨(u, v), hadj⟩ = H := by
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  constructor
  · intro heq
    have hdist : X.toSquareComplex.oneSkeleton.dist u v = 1 := by
      rw [SquareComplex.dist_eq_ncard_hyperplaneDiff hSC hEmb hNoSh hCube v₀ u v, heq,
        Set.ncard_singleton]
    rw [X.toSquareComplex_oneSkeleton] at hdist
    have hadj : X.oneSkeleton.Adj u v := X.oneSkeleton.dist_eq_one_iff_adj.mp hdist
    refine ⟨hadj, ?_⟩
    have hdiff := adj_hyperplaneDiff_eq_singleton hSC hCube v₀ hadj
    exact Set.singleton_eq_singleton_iff.mp (hdiff.symm.trans heq)
  · rintro ⟨hadj, rfl⟩
    exact adj_hyperplaneDiff_eq_singleton hSC hCube v₀ hadj

/-- Two vertices whose hyperplane parity coordinates differ at exactly one hyperplane `H` are
adjacent along an edge of `H`. -/
lemma adj_of_update_hyperplaneEmbed
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    (v₀ : V) {u v : V} (H : X.toSquareComplex.Hyperplane)
    (hH : X.toSquareComplex.hyperplaneEmbed v₀ v H = !(X.toSquareComplex.hyperplaneEmbed v₀ u H))
    (hother : ∀ K ≠ H, X.toSquareComplex.hyperplaneEmbed v₀ v K =
      X.toSquareComplex.hyperplaneEmbed v₀ u K) :
    ∃ hadj : X.oneSkeleton.Adj u v, X.toSquareComplex.hyperplaneOf ⟨(u, v), hadj⟩ = H := by
  refine (hyperplaneDiff_eq_singleton_iff_adj hSC hCube v₀ H).mp ?_
  ext K
  rw [Set.mem_singleton_iff]
  change (X.toSquareComplex.hyperplaneEmbed v₀ u K ≠ X.toSquareComplex.hyperplaneEmbed v₀ v K) ↔
    K = H
  by_cases hKH : K = H
  · subst hKH; simp [hH]
  · simp [hKH, hother K hKH]

private lemma isMedianGraph_oneSkeleton_of_isSimplyConnected
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube) :
    PaperLib.SimpleGraph.IsMedianGraph X.oneSkeleton := by
  simpa only [X.toSquareComplex_oneSkeleton] using
    SquareComplex.isMedianGraph_oneSkeleton hSC
      (isEmbeddedSquares_toSquareComplex X)
      (noSharedConsecutiveEdges_toSquareComplex X) hCube

/-- Coordinatewise `Bool.median3` formula for any `PaperLib.SimpleGraph.IsMedianGraph X.oneSkeleton`
median under `X.toSquareComplex.hyperplaneEmbed`. -/
lemma hyperplaneEmbed_median_apply
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    (hMed : PaperLib.SimpleGraph.IsMedianGraph X.oneSkeleton) (v₀ a b c : V)
    (K : X.toSquareComplex.Hyperplane) :
    X.toSquareComplex.hyperplaneEmbed v₀ (hMed.median a b c) K =
      Bool.median3 (X.toSquareComplex.hyperplaneEmbed v₀ a K)
        (X.toSquareComplex.hyperplaneEmbed v₀ b K)
        (X.toSquareComplex.hyperplaneEmbed v₀ c K) := by
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  let m' := SquareComplex.isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube
  have hism : PaperLib.SimpleGraph.IsMedian X.toSquareComplex.oneSkeleton a b c
      (hMed.median a b c) := by
    simpa only [X.toSquareComplex_oneSkeleton] using hMed.isMedian_median a b c
  have hms : hMed.median a b c = m'.median a b c := (m'.median_eq_of_isMedian hism).symm
  rw [hms]
  exact congrFun (SquareComplex.hyperplaneEmbed_median hSC hEmb hNoSh hCube v₀ a b c) K

private lemma isGeodesicallyConvex_hyperplaneCarrier
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    (v₀ : V) (H : X.toSquareComplex.Hyperplane) (b : Bool) :
    PaperLib.SimpleGraph.IsGeodesicallyConvex X.oneSkeleton (hyperplaneCarrier X v₀ H b) := by
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  have hMed := isMedianGraph_oneSkeleton_of_isSimplyConnected hSC hCube
  let Φ := X.toSquareComplex.hyperplaneEmbed v₀
  intro x₁ x₂ w ⟨hx₁H, y₁, hadj₁, hy₁H⟩ ⟨hx₂H, y₂, hadj₂, hy₂H⟩ _ _ hbet
  have hwH : Φ w H = b := by
    rw [← X.toSquareComplex_oneSkeleton] at hbet
    exact SquareComplex.isConvex_hyperplaneHalfspace hSC hEmb hNoSh hCube v₀ H b hx₁H hx₂H hbet
  have hdiff₁ := adj_hyperplaneDiff_eq_singleton hSC hCube v₀ hadj₁
  have hdiff₂ := adj_hyperplaneDiff_eq_singleton hSC hCube v₀ hadj₂
  have hx1H' : Φ x₁ H = b := hx₁H
  have hx2H' : Φ x₂ H = b := hx₂H
  have hy1H' : Φ y₁ H = !b := hy₁H
  have hy2H' : Φ y₂ H = !b := hy₂H
  have hH_1 : X.toSquareComplex.hyperplaneOf ⟨(x₁, y₁), hadj₁⟩ = H := by
    have hmem : H ∈ X.toSquareComplex.hyperplaneDiff v₀ x₁ y₁ := by
      change Φ x₁ H ≠ Φ y₁ H; rw [hx1H', hy1H']; cases b <;> simp
    rw [hdiff₁] at hmem; exact (Set.mem_singleton_iff.mp hmem).symm
  have hH_2 : X.toSquareComplex.hyperplaneOf ⟨(x₂, y₂), hadj₂⟩ = H := by
    have hmem : H ∈ X.toSquareComplex.hyperplaneDiff v₀ x₂ y₂ := by
      change Φ x₂ H ≠ Φ y₂ H; rw [hx2H', hy2H']; cases b <;> simp
    rw [hdiff₂] at hmem; exact (Set.mem_singleton_iff.mp hmem).symm
  have hother₁ : ∀ K ≠ H, Φ y₁ K = Φ x₁ K := fun K hK ↦ by
    by_contra hne
    have hmem : K ∈ X.toSquareComplex.hyperplaneDiff v₀ x₁ y₁ := Ne.symm hne
    rw [hdiff₁, hH_1] at hmem; exact hK (Set.mem_singleton_iff.mp hmem)
  have hother₂ : ∀ K ≠ H, Φ y₂ K = Φ x₂ K := fun K hK ↦ by
    by_contra hne
    have hmem : K ∈ X.toSquareComplex.hyperplaneDiff v₀ x₂ y₂ := Ne.symm hne
    rw [hdiff₂, hH_2] at hmem; exact hK (Set.mem_singleton_iff.mp hmem)
  let z := hMed.median y₁ y₂ w
  have hz_eq : ∀ K, Φ z K = Bool.median3 (Φ y₁ K) (Φ y₂ K) (Φ w K) :=
    hyperplaneEmbed_median_apply hSC hCube hMed v₀ y₁ y₂ w
  have hbet_eq : ∀ K, Φ x₁ K = Φ x₂ K → Φ w K = Φ x₁ K := fun K heq ↦ by
    rw [← X.toSquareComplex_oneSkeleton] at hbet
    exact SquareComplex.isConvex_hyperplaneHalfspace hSC hEmb hNoSh hCube v₀ K (Φ x₁ K)
      rfl heq.symm hbet
  obtain ⟨hadj_wz, _⟩ := adj_of_update_hyperplaneEmbed hSC hCube v₀ (u := w) (v := z) H
    (by change Φ z H = !(Φ w H); rw [hz_eq H, hy1H', hy2H', Bool.median3_self_left, hwH])
    (fun K hK ↦ by
      change Φ z K = Φ w K
      rw [hz_eq K, hother₁ K hK, hother₂ K hK]
      by_cases h12 : Φ x₁ K = Φ x₂ K
      · rw [h12, Bool.median3_self_left, hbet_eq K h12, h12]
      · cases h1 : Φ x₁ K <;> cases h2 : Φ x₂ K <;> cases h3 : Φ w K <;> simp_all)
  refine ⟨hwH, z, hadj_wz, ?_⟩
  change Φ z H = !b
  rw [hz_eq H, hy1H', hy2H', Bool.median3_self_left]

/-- Four-quadrant criterion: if distinct hyperplanes `H₁, H₂` realize all four sign combinations
in `X.toSquareComplex.hyperplaneEmbed v₀`, then they cross. -/
lemma hyperplaneCrosses_of_fourQuadrants
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    (v₀ : V) {H₁ H₂ : X.toSquareComplex.Hyperplane} (hH : H₁ ≠ H₂)
    (h00 : ∃ x, X.toSquareComplex.hyperplaneEmbed v₀ x H₁ = false ∧
      X.toSquareComplex.hyperplaneEmbed v₀ x H₂ = false)
    (h01 : ∃ x, X.toSquareComplex.hyperplaneEmbed v₀ x H₁ = false ∧
      X.toSquareComplex.hyperplaneEmbed v₀ x H₂ = true)
    (h10 : ∃ x, X.toSquareComplex.hyperplaneEmbed v₀ x H₁ = true ∧
      X.toSquareComplex.hyperplaneEmbed v₀ x H₂ = false)
    (h11 : ∃ x, X.toSquareComplex.hyperplaneEmbed v₀ x H₁ = true ∧
      X.toSquareComplex.hyperplaneEmbed v₀ x H₂ = true) :
    HyperplaneCrosses X H₁ H₂ := by
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  have hMed := isMedianGraph_oneSkeleton_of_isSimplyConnected hSC hCube
  let Φ := X.toSquareComplex.hyperplaneEmbed v₀
  have ex_carrier_on_side : ∀ (b₂ : Bool) (p q : V),
      Φ p H₁ = false → Φ q H₁ = true → Φ p H₂ = b₂ → Φ q H₂ = b₂ →
      ∃ a ∈ hyperplaneCarrier X v₀ H₁ false, Φ a H₂ = b₂ := by
    intro b₂ p q hp₁ hq₁ hp₂ hq₂
    obtain ⟨g, hpg, hgeo⟩ := X.toSquareComplex.exists_isPath_length_eq_dist
      ((X.toSquareComplex_oneSkeleton.symm ▸ hMed.1) p q)
    have go : ∀ (u : V) (w : List (SCEdge X)), X.toSquareComplex.IsPath u w q →
        w.length = X.toSquareComplex.oneSkeleton.dist u q →
        Φ u H₁ = false → Φ u H₂ = b₂ →
        ∃ a ∈ hyperplaneCarrier X v₀ H₁ false, Φ a H₂ = b₂ := by
      intro u w hw hlen hu₁ hu₂
      induction w generalizing u with
      | nil => obtain rfl : u = q := hw; rw [hu₁] at hq₁; cases hq₁
      | cons e t ih =>
        obtain ⟨rfl, hpt⟩ := SquareComplex.isPath_cons.mp hw
        change X.toSquareComplex.IsPath e.1.2 t q at hpt
        change t.length + 1 = X.toSquareComplex.oneSkeleton.dist e.1.1 q at hlen
        change Φ e.1.1 H₁ = false at hu₁
        change Φ e.1.1 H₂ = b₂ at hu₂
        have htri := (X.toSquareComplex_oneSkeleton.symm ▸ hMed.1).dist_triangle
          (u := e.1.1) (v := e.1.2) (w := q)
        have h1 : X.toSquareComplex.oneSkeleton.dist e.1.1 e.1.2 = 1 := by
          rw [X.toSquareComplex_oneSkeleton]; exact X.oneSkeleton.dist_eq_one_iff_adj.mpr e.2
        have ht_le := X.toSquareComplex.dist_le_length_of_isPath hpt
        have hlen_t : t.length = X.toSquareComplex.oneSkeleton.dist e.1.2 q := by omega
        have hbet : X.toSquareComplex.oneSkeleton.dist e.1.1 q =
            X.toSquareComplex.oneSkeleton.dist e.1.1 e.1.2 +
            X.toSquareComplex.oneSkeleton.dist e.1.2 q := by
          rw [← hlen, h1, hlen_t]; omega
        have he₂ : Φ e.1.2 H₂ = b₂ :=
          SquareComplex.isConvex_hyperplaneHalfspace hSC hEmb hNoSh hCube v₀ H₂ b₂ hu₂ hq₂ hbet
        by_cases he₁ : Φ e.1.2 H₁ = true
        · exact ⟨e.1.1, ⟨hu₁, e.1.2, e.2, he₁⟩, hu₂⟩
        · exact ih e.1.2 hpt hlen_t (Bool.eq_false_iff.mpr he₁) he₂
    exact go p g hpg hgeo hp₁ hp₂
  obtain ⟨p₀₀, hp00₁, hp00₂⟩ := h00
  obtain ⟨p₀₁, hp01₁, hp01₂⟩ := h01
  obtain ⟨p₁₀, hp10₁, hp10₂⟩ := h10
  obtain ⟨p₁₁, hp11₁, hp11₂⟩ := h11
  obtain ⟨a', ha', ha'₂⟩ := ex_carrier_on_side false p₀₀ p₁₀ hp00₁ hp10₁ hp00₂ hp10₂
  obtain ⟨a, ha, ha₂⟩ := ex_carrier_on_side true p₀₁ p₁₁ hp01₁ hp11₁ hp01₂ hp11₂
  obtain ⟨g, hpg, hgeo⟩ := X.toSquareComplex.exists_isPath_length_eq_dist
    ((X.toSquareComplex_oneSkeleton.symm ▸ hMed.1) a' a)
  have find_cross : ∀ (u : V) (w : List (SCEdge X)), X.toSquareComplex.IsPath u w a →
      w.length = X.toSquareComplex.oneSkeleton.dist u a →
      u ∈ hyperplaneCarrier X v₀ H₁ false → Φ u H₂ = false →
      ∃ c ∈ hyperplaneCarrier X v₀ H₁ false, ∃ d, X.oneSkeleton.Adj c d ∧
        Φ c H₂ = false ∧ Φ d H₂ = true := by
    intro u w hw hlen huC hu₂
    induction w generalizing u with
    | nil => obtain rfl : u = a := hw; rw [hu₂] at ha₂; cases ha₂
    | cons e t ih =>
      obtain ⟨rfl, hpt⟩ := SquareComplex.isPath_cons.mp hw
      change X.toSquareComplex.IsPath e.1.2 t a at hpt
      change t.length + 1 = X.toSquareComplex.oneSkeleton.dist e.1.1 a at hlen
      change e.1.1 ∈ hyperplaneCarrier X v₀ H₁ false at huC
      change Φ e.1.1 H₂ = false at hu₂
      have h1 : X.toSquareComplex.oneSkeleton.dist e.1.1 e.1.2 = 1 := by
        rw [X.toSquareComplex_oneSkeleton]; exact X.oneSkeleton.dist_eq_one_iff_adj.mpr e.2
      have ht_le := X.toSquareComplex.dist_le_length_of_isPath hpt
      have htri := (X.toSquareComplex_oneSkeleton.symm ▸ hMed.1).dist_triangle
        (u := e.1.1) (v := e.1.2) (w := a)
      have hlen_t : t.length = X.toSquareComplex.oneSkeleton.dist e.1.2 a := by omega
      have hbet : X.oneSkeleton.dist e.1.1 a =
          X.oneSkeleton.dist e.1.1 e.1.2 + X.oneSkeleton.dist e.1.2 a := by
        rw [X.toSquareComplex_oneSkeleton] at hlen hlen_t h1
        rw [← hlen, h1, hlen_t]; omega
      have he_C := isGeodesicallyConvex_hyperplaneCarrier hSC hCube v₀ H₁ false huC ha
        (hMed.connected _ _) (hMed.connected _ _) hbet
      by_cases he₂ : Φ e.1.2 H₂ = true
      · exact ⟨e.1.1, huC, e.1.2, e.2, hu₂, he₂⟩
      · exact ih e.1.2 hpt hlen_t he_C (Bool.eq_false_iff.mpr he₂)
  obtain ⟨c, ⟨hc₁, c', hadj_cc', hc'₁⟩, d, hadj_cd, hc₂, hd₂⟩ :=
    find_cross a' g hpg hgeo ha' ha'₂
  have hc₁' : Φ c H₁ = false := hc₁
  have hc'₁' : Φ c' H₁ = !false := hc'₁
  have hp11₁' : Φ p₁₁ H₁ = true := hp11₁
  have hp11₂' : Φ p₁₁ H₂ = true := hp11₂
  have hc_diff₁ := adj_hyperplaneDiff_eq_singleton hSC hCube v₀ hadj_cc'
  have hc_H₁ : X.toSquareComplex.hyperplaneOf ⟨(c, c'), hadj_cc'⟩ = H₁ := by
    have hmem : H₁ ∈ X.toSquareComplex.hyperplaneDiff v₀ c c' := by
      change Φ c H₁ ≠ Φ c' H₁; rw [hc₁', hc'₁']; simp
    rw [hc_diff₁] at hmem; exact (Set.mem_singleton_iff.mp hmem).symm
  have hc_diff₂ := adj_hyperplaneDiff_eq_singleton hSC hCube v₀ hadj_cd
  have hc_H₂ : X.toSquareComplex.hyperplaneOf ⟨(c, d), hadj_cd⟩ = H₂ := by
    have hmem : H₂ ∈ X.toSquareComplex.hyperplaneDiff v₀ c d := by
      change Φ c H₂ ≠ Φ d H₂; rw [hc₂, hd₂]; simp
    rw [hc_diff₂] at hmem; exact (Set.mem_singleton_iff.mp hmem).symm
  have hc'_other : ∀ K ≠ H₁, Φ c' K = Φ c K := fun K hK ↦ by
    by_contra hne
    have hmem : K ∈ X.toSquareComplex.hyperplaneDiff v₀ c c' := Ne.symm hne
    rw [hc_diff₁, hc_H₁] at hmem; exact hK (Set.mem_singleton_iff.mp hmem)
  have hd_other : ∀ K ≠ H₂, Φ d K = Φ c K := fun K hK ↦ by
    by_contra hne
    have hmem : K ∈ X.toSquareComplex.hyperplaneDiff v₀ c d := Ne.symm hne
    rw [hc_diff₂, hc_H₂] at hmem; exact hK (Set.mem_singleton_iff.mp hmem)
  let q := hMed.median c' d p₁₁
  have hq_eq : ∀ K, Φ q K = Bool.median3 (Φ c' K) (Φ d K) (Φ p₁₁ K) :=
    hyperplaneEmbed_median_apply hSC hCube hMed v₀ c' d p₁₁
  have hq₁ : Φ q H₁ = true := by
    rw [hq_eq H₁, hc'₁', hd_other H₁ hH, hc₁', hp11₁']; simp
  have hq₂ : Φ q H₂ = true := by
    rw [hq_eq H₂, hc'_other H₂ hH.symm, hc₂, hd₂, hp11₂']; simp
  obtain ⟨hadj_c'q, hc'q_H⟩ := adj_of_update_hyperplaneEmbed hSC hCube v₀ (u := c') (v := q) H₂
    (by change Φ q H₂ = !(Φ c' H₂); rw [hq₂, hc'_other H₂ hH.symm, hc₂]; simp)
    (fun K hK ↦ by
      change Φ q K = Φ c' K
      by_cases hK1 : K = H₁
      · subst hK1; rw [hq₁, hc'₁']; rfl
      · rw [hq_eq K, hc'_other K hK1, hd_other K hK, Bool.median3_self_left])
  obtain ⟨hadj_dq, hdq_H⟩ := adj_of_update_hyperplaneEmbed hSC hCube v₀ (u := d) (v := q) H₁
    (by change Φ q H₁ = !(Φ d H₁); rw [hq₁, hd_other H₁ hH, hc₁']; simp)
    (fun K hK ↦ by
      change Φ q K = Φ d K
      by_cases hK2 : K = H₂
      · subst hK2; rw [hq₂, hd₂]
      · rw [hq_eq K, hc'_other K hK, hd_other K hK2, Bool.median3_self_left])
  have hcc'_ne : c ≠ q := fun h ↦ by
    have h' : Φ c H₁ = Φ q H₁ := congrArg (fun x ↦ Φ x H₁) h
    rw [hc₁', hq₁] at h'; cases h'
  have hc'd_ne : c' ≠ d := fun h ↦ by
    have h' : Φ c' H₁ = Φ d H₁ := congrArg (fun x ↦ Φ x H₁) h
    rw [hc'₁', hd_other H₁ hH, hc₁'] at h'; cases h'
  have hsq := SquareComplex.isSquare_of_fourCycle hSC hEmb hNoSh hCube
    (e₁ := ⟨(c, c'), hadj_cc'⟩) (e₂ := ⟨(c', q), hadj_c'q⟩)
    (e₃ := ⟨(q, d), hadj_dq.symm⟩) (e₄ := ⟨(d, c), hadj_cd.symm⟩)
    rfl rfl rfl rfl hcc'_ne hc'd_ne
  exact ⟨hH, ⟨(c, c'), hadj_cc'⟩, ⟨(c', q), hadj_c'q⟩, ⟨(q, d), hadj_dq.symm⟩,
    ⟨(d, c), hadj_cd.symm⟩, hsq, hc_H₁, hc'q_H⟩

private lemma hyperplaneOf_cubeEdge_eq_at_corner {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    {u : V} (hu : u ∈ σ) {y₁ y₂ : Fin (X.cubeDim σ) → Bool} {i : Fin (X.cubeDim σ)}
    (hy₁₂ : y₂ = SquareComplex.flipBit y₁ i) :
    let v₁ := (e.symm y₁).1
    let v₂ := (e.symm y₂).1
    let uᵢ := (e.symm (SquareComplex.flipBit (e ⟨u, hu⟩) i)).1
    ∀ (h12 : X.oneSkeleton.Adj v₁ v₂) (hui : X.oneSkeleton.Adj u uᵢ),
      X.toSquareComplex.hyperplaneOf ⟨(v₁, v₂), h12⟩ =
        X.toSquareComplex.hyperplaneOf ⟨(u, uᵢ), hui⟩ := by
  classical
  have go : ∀ (k : ℕ) (y₁ y₂ : Fin (X.cubeDim σ) → Bool),
      y₂ = SquareComplex.flipBit y₁ i →
      (Finset.univ.filter fun j ↦ y₁ j ≠ e ⟨u, hu⟩ j).card = k →
      ∀ (h12 : X.oneSkeleton.Adj (e.symm y₁).1 (e.symm y₂).1)
        (hui : X.oneSkeleton.Adj u (e.symm (SquareComplex.flipBit (e ⟨u, hu⟩) i)).1),
        X.toSquareComplex.hyperplaneOf ⟨(_, _), h12⟩ =
          X.toSquareComplex.hyperplaneOf ⟨(_, _), hui⟩ := by
    intro k
    induction k with
    | zero =>
      intro y₁ y₂ hy₁₂ hk h12 hui
      have heq : y₁ = e ⟨u, hu⟩ := funext fun j ↦ by
        by_contra hne
        have hmem : j ∈ Finset.univ.filter fun j ↦ y₁ j ≠ e ⟨u, hu⟩ j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [Finset.card_eq_zero.mp hk] at hmem; exact Finset.notMem_empty j hmem
      subst heq; subst hy₁₂
      congr 1; apply Subtype.ext; apply Prod.ext <;> simp
    | succ k ih =>
      intro y₁ y₂ hy₁₂ hk h12 hui
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hk]; exact Nat.succ_pos k)
      have hj_ne : y₁ j ≠ e ⟨u, hu⟩ j := (Finset.mem_filter.mp hj).2
      let y₁' := SquareComplex.flipBit y₁ j
      have hdiff_eq : (Finset.univ.filter fun m ↦ y₁' m ≠ e ⟨u, hu⟩ m) =
          (Finset.univ.filter fun m ↦ y₁ m ≠ e ⟨u, hu⟩ m).erase j := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, y₁']
        by_cases hm : m = j
        · subst hm; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_not,
            SquareComplex.flipBit_self]
          revert hj_ne; cases y₁ m <;> cases e ⟨u, hu⟩ m <;> decide
        · rw [SquareComplex.flipBit_apply_ne _ hm]; exact ⟨fun h ↦ ⟨hm, h⟩, And.right⟩
      have hk' : (Finset.univ.filter fun m ↦ y₁' m ≠ e ⟨u, hu⟩ m).card = k := by
        rw [hdiff_eq, Finset.card_erase_of_mem hj, hk]; rfl
      by_cases hji : j = i
      · subst hji
        have hy2_eq : y₂ = y₁' := hy₁₂
        have hadj' : X.oneSkeleton.Adj (e.symm y₁').1 (e.symm y₁).1 :=
          (adj_in_cube_iff he (e.symm y₁').2 (e.symm y₁).2).mpr ⟨j, by simp [y₁']⟩
        have hih := ih y₁' y₁ (by simp [y₁']) hk' hadj' hui
        have hopp : X.toSquareComplex.opp ⟨((e.symm y₁).1, (e.symm y₂).1), h12⟩ =
            ⟨((e.symm y₁').1, (e.symm y₁).1), hadj'⟩ :=
          Subtype.ext (Prod.ext (by simp [hy2_eq]) rfl)
        rw [← X.toSquareComplex.hyperplaneOf_opp, hopp]; exact hih
      · let y₂' := SquareComplex.flipBit y₁' i
        have hadj_12' : X.oneSkeleton.Adj (e.symm y₁').1 (e.symm y₂').1 :=
          (adj_in_cube_iff he (e.symm y₁').2 (e.symm y₂').2).mpr ⟨i, by simp [y₂']⟩
        have hih := ih y₁' y₂' rfl hk' hadj_12' hui
        obtain ⟨τ, hτX, hτdim, hτset⟩ := subcube_square_mem he y₁ (Ne.symm hji)
        have h1_1' : X.oneSkeleton.Adj (e.symm y₁).1 (e.symm y₁').1 :=
          (adj_in_cube_iff he (e.symm y₁).2 (e.symm y₁').2).mpr ⟨j, by simp [y₁']⟩
        have h2_2' : X.oneSkeleton.Adj (e.symm y₂).1 (e.symm y₂').1 :=
          (adj_in_cube_iff he (e.symm y₂).2 (e.symm y₂').2).mpr ⟨j, by
            simp only [e.apply_symm_apply, hy₁₂, y₂', y₁']
            exact SquareComplex.flipBit_comm y₁ hji⟩
        have hτeq : (τ : Set V) =
            {(e.symm y₁).1, (e.symm y₂).1, (e.symm y₂').1, (e.symm y₁').1} := by
          rw [hτset, hy₁₂, SquareComplex.flipBit_comm y₁ (Ne.symm hji)]
        have hsq : X.toSquareComplex.isSquare
            ⟨((e.symm y₁).1, (e.symm y₂).1), h12⟩
            ⟨((e.symm y₂).1, (e.symm y₂').1), h2_2'⟩
            ⟨((e.symm y₂').1, (e.symm y₁').1), hadj_12'.symm⟩
            ⟨((e.symm y₁').1, (e.symm y₁).1), h1_1'.symm⟩ :=
          ⟨rfl, rfl, rfl, rfl, τ, hτX, hτdim, hτeq⟩
        have hpar := X.toSquareComplex.hyperplaneOf_opposite_of_isSquare hsq
        have hopp : X.toSquareComplex.opp ⟨((e.symm y₂').1, (e.symm y₁').1), hadj_12'.symm⟩ =
            ⟨((e.symm y₁').1, (e.symm y₂').1), hadj_12'⟩ := rfl
        rw [hpar, ← X.toSquareComplex.hyperplaneOf_opp, hopp]; exact hih
  exact go _ y₁ y₂ hy₁₂ rfl

private lemma hyperplaneOf_cubeEdge_eq_at_corner' {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    {u v₁ v₂ : V} (hu : u ∈ σ) (hv₁ : v₁ ∈ σ) (hv₂ : v₂ ∈ σ) {i : Fin (X.cubeDim σ)}
    (hi : e ⟨v₂, hv₂⟩ = SquareComplex.flipBit (e ⟨v₁, hv₁⟩) i)
    (h12 : X.oneSkeleton.Adj v₁ v₂)
    (hui : X.oneSkeleton.Adj u (e.symm (SquareComplex.flipBit (e ⟨u, hu⟩) i)).1) :
    X.toSquareComplex.hyperplaneOf ⟨(v₁, v₂), h12⟩ =
      X.toSquareComplex.hyperplaneOf
        ⟨(u, (e.symm (SquareComplex.flipBit (e ⟨u, hu⟩) i)).1), hui⟩ := by
  have h1 : (e.symm (e ⟨v₁, hv₁⟩)).1 = v₁ := by simp
  have h2 : (e.symm (e ⟨v₂, hv₂⟩)).1 = v₂ := by simp
  have h12' : X.oneSkeleton.Adj (e.symm (e ⟨v₁, hv₁⟩)).1 (e.symm (e ⟨v₂, hv₂⟩)).1 := by
    rwa [h1, h2]
  have heq := hyperplaneOf_cubeEdge_eq_at_corner he hu hi h12' hui
  convert heq using 2
  · simp

private lemma exists_cubePath [DecidableEq V] {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    {u v : V} (hu : u ∈ σ) (hv : v ∈ σ) :
    ∃ w : List (SCEdge X), X.toSquareComplex.IsPath u w v ∧
      (∀ g ∈ w, g.1.1 ∈ σ ∧ g.1.2 ∈ σ) ∧
      w.length = (Finset.univ.filter fun i ↦ e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i).card ∧
      (∀ i : Fin (X.cubeDim σ), w.countP (flipCoordPred (X := X) σ e i) ≤
        if e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i then 1 else 0) := by
  have go : ∀ k : ℕ, ∀ (u : V) (hu : u ∈ σ),
      (Finset.univ.filter fun i ↦ e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i).card = k →
      ∃ w : List (SCEdge X), X.toSquareComplex.IsPath u w v ∧
        (∀ g ∈ w, g.1.1 ∈ σ ∧ g.1.2 ∈ σ) ∧ w.length = k ∧
        (∀ i : Fin (X.cubeDim σ), w.countP (flipCoordPred (X := X) σ e i) ≤
          if e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro u hu hk
      have heq : e ⟨u, hu⟩ = e ⟨v, hv⟩ := funext fun i ↦ by
        by_contra hne
        have hmem : i ∈ Finset.univ.filter fun i ↦ e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [Finset.card_eq_zero.mp hk] at hmem
        exact Finset.notMem_empty i hmem
      exact ⟨[], congrArg Subtype.val (e.injective heq),
        fun _ h ↦ absurd h (List.not_mem_nil), rfl, fun _ ↦ by simp⟩
    | succ k ih =>
      intro u hu hk
      have hne_empty : (Finset.univ.filter fun i ↦ e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hne_empty
      have hi₀_ne : e ⟨u, hu⟩ i₀ ≠ e ⟨v, hv⟩ i₀ := (Finset.mem_filter.mp hi₀).2
      let y' := SquareComplex.flipBit (e ⟨u, hu⟩) i₀
      let u' := (e.symm y').1
      have hu' : u' ∈ σ := (e.symm y').2
      have hadj : X.oneSkeleton.Adj u u' :=
        (adj_in_cube_iff he hu hu').mpr ⟨i₀, by simp [u', y']⟩
      have hu'i₀ : e ⟨u', hu'⟩ i₀ = e ⟨v, hv⟩ i₀ := by
        have h1 : e ⟨u', hu'⟩ i₀ = !(e ⟨u, hu⟩ i₀) := by simp [u', y']
        rw [h1]; revert hi₀_ne; cases e ⟨u, hu⟩ i₀ <;> cases e ⟨v, hv⟩ i₀ <;> decide
      have hdiff_eq :
          (Finset.univ.filter fun i ↦ e ⟨u', hu'⟩ i ≠ e ⟨v, hv⟩ i) =
            (Finset.univ.filter fun i ↦ e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i).erase i₀ := by
        ext i
        have hu'i : e ⟨u', hu'⟩ i = y' i := by simp [u']
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hu'i, y']
        by_cases hi : i = i₀
        · subst hi; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_not,
            SquareComplex.flipBit_self]
          revert hi₀_ne; cases e ⟨u, hu⟩ i <;> cases e ⟨v, hv⟩ i <;> decide
        · rw [SquareComplex.flipBit_apply_ne _ hi]; exact ⟨fun h ↦ ⟨hi, h⟩, And.right⟩
      have hk' : (Finset.univ.filter fun i ↦ e ⟨u', hu'⟩ i ≠ e ⟨v, hv⟩ i).card = k := by
        rw [hdiff_eq, Finset.card_erase_of_mem hi₀, hk]; rfl
      obtain ⟨w', hpw', hw'mem, hw'len, hw'cnt⟩ := ih u' hu' hk'
      let g : SCEdge X := ⟨(u, u'), hadj⟩
      refine ⟨g :: w', ⟨rfl, hpw'⟩, fun a ha ↦ ?_, by simp [hw'len], fun i ↦ ?_⟩
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨hu, hu'⟩
        · exact hw'mem a ha'
      · have hgi : flipCoordPred (X := X) σ e i g = decide (i₀ = i) :=
          flipCoordPred_of_flip i i₀ hu hu' hadj (by simp [u', y'])
        rw [List.countP_cons, hgi]
        by_cases hi : i = i₀
        · subst hi
          have h0 := hw'cnt i
          rw [ite_eq_right (not_not.mpr hu'i₀)] at h0
          rw [ite_eq_left hi₀_ne]
          simp only [decide_true, ↓reduceIte]
          omega
        · have hne_sym : i₀ ≠ i := Ne.symm hi
          have h_if : (e ⟨u', hu'⟩ i ≠ e ⟨v, hv⟩ i) ↔ (e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i) := by
            have hu'i : e ⟨u', hu'⟩ i = e ⟨u, hu⟩ i := by
              have hge : e ⟨u', hu'⟩ = y' := by simp [u']
              rw [hge]; exact SquareComplex.flipBit_apply_ne _ hi
            rw [hu'i]
          have h0 := hw'cnt i
          simp only [decide_eq_false hne_sym, Bool.false_eq_true, ↓reduceIte, add_zero]
          by_cases hdiff : e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i
          · rw [ite_eq_left hdiff]; rwa [ite_eq_left (h_if.mpr hdiff)] at h0
          · rw [ite_eq_right hdiff]; rwa [ite_eq_right (mt h_if.mp hdiff)] at h0
  exact go _ u hu rfl

private lemma exists_cubePath_geodesic [DecidableEq V] {σ : Finset V} (hσ : σ ∈ X)
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    {u v : V} (hu : u ∈ σ) (hv : v ∈ σ) (huv : u ≠ v) :
    ∃ g : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 },
      X.toSquareComplex.IsPath u g v ∧ (∀ f ∈ g, f.1.1 ∈ σ ∧ f.1.2 ∈ σ) ∧
      g.length = X.toSquareComplex.oneSkeleton.dist u v ∧
      (∀ i : Fin (X.cubeDim σ),
        g.countP (fun f ↦ if h : f.1.1 ∈ σ ∧ f.1.2 ∈ σ then
          decide (e ⟨f.1.2, h.2⟩ = SquareComplex.flipBit (e ⟨f.1.1, h.1⟩) i) else false) ≤
        if e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i then 1 else 0) := by
  obtain ⟨g, hpg, hg_mem, hglen, hg_cnt⟩ := exists_cubePath he hu hv
  have hconv := PaperLib.AbstractCubeComplex.isGeodesicallyConvex_cube hσ hSC hCube
  have hham : ∀ (a : V) (ha : a ∈ σ) (p : List (SCEdge X)),
      X.toSquareComplex.IsPath a p v →
      p.length = X.toSquareComplex.oneSkeleton.dist a v →
      (Finset.univ.filter fun i ↦ e ⟨a, ha⟩ i ≠ e ⟨v, hv⟩ i).card ≤ p.length := by
    intro a ha p hp hplen
    induction p generalizing a with
    | nil =>
      obtain rfl : a = v := hp
      simp
    | cons f t ih =>
      obtain ⟨hsrc, hpt⟩ := SquareComplex.isPath_cons.mp hp
      obtain rfl : a = f.1.1 := hsrc.symm
      change X.toSquareComplex.IsPath f.1.2 t v at hpt
      change t.length + 1 = X.toSquareComplex.oneSkeleton.dist f.1.1 v at hplen
      have h1 : X.toSquareComplex.oneSkeleton.dist f.1.1 f.1.2 = 1 := by
        rw [X.toSquareComplex_oneSkeleton]
        exact X.oneSkeleton.dist_eq_one_iff_adj.mpr f.2
      have ht_le := X.toSquareComplex.dist_le_length_of_isPath hpt
      have htri := hSC.1.dist_triangle (u := f.1.1) (v := f.1.2) (w := v)
      have hlen_t : t.length = X.toSquareComplex.oneSkeleton.dist f.1.2 v := by omega
      have hbet : X.oneSkeleton.dist f.1.1 v =
          X.oneSkeleton.dist f.1.1 f.1.2 + X.oneSkeleton.dist f.1.2 v := by
        simpa only [X.toSquareComplex_oneSkeleton] using
          (show X.toSquareComplex.oneSkeleton.dist f.1.1 v =
              X.toSquareComplex.oneSkeleton.dist f.1.1 f.1.2 +
                X.toSquareComplex.oneSkeleton.dist f.1.2 v by omega)
      have hr1 : X.oneSkeleton.Reachable f.1.1 f.1.2 := f.2.reachable
      have hr2 : X.oneSkeleton.Reachable f.1.2 v := by
        simpa only [X.toSquareComplex_oneSkeleton] using hSC.1 f.1.2 v
      have hf2 : f.1.2 ∈ σ := hconv ha hv hr1 hr2 hbet
      obtain ⟨j, hj⟩ := (adj_in_cube_iff he ha hf2).mp f.2
      have hsub : (Finset.univ.filter fun i ↦ e ⟨f.1.1, ha⟩ i ≠ e ⟨v, hv⟩ i) ⊆
          insert j (Finset.univ.filter fun i ↦ e ⟨f.1.2, hf2⟩ i ≠ e ⟨v, hv⟩ i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
        by_cases hij : i = j
        · exact Or.inl hij
        · refine Or.inr ?_
          rw [hj, SquareComplex.flipBit_apply_ne _ hij]
          exact hi
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hih := ih f.1.2 hf2 hpt hlen_t
      simp only [List.length_cons]
      omega
  obtain ⟨p, hpp, hplen⟩ := X.toSquareComplex.exists_isPath_length_eq_dist (hSC.1 u v)
  have hgeo : g.length = X.toSquareComplex.oneSkeleton.dist u v := le_antisymm
    (by rw [hglen, ← hplen]; exact hham u hu p hpp hplen)
    (X.toSquareComplex.dist_le_length_of_isPath hpg)
  exact ⟨g, hpg, hg_mem, hgeo, hg_cnt⟩

/-- Any two distinct hyperplanes separating cubically adjacent vertices `u` and `v` cross. -/
lemma hyperplaneCrosses_of_cubicalAdj
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    (v₀ : V) {u v : V} (huv : X.cubicalAdj u v)
    {H₁ H₂ : X.toSquareComplex.Hyperplane} (hH : H₁ ≠ H₂)
    (h₁ : H₁ ∈ X.toSquareComplex.hyperplaneDiff v₀ u v)
    (h₂ : H₂ ∈ X.toSquareComplex.hyperplaneDiff v₀ u v) :
    HyperplaneCrosses X H₁ H₂ := by
  classical
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  have huv_ne : u ≠ v := fun heq ↦ by subst heq; exact h₁ rfl
  obtain ⟨σ, hσ, hu, hv⟩ := huv
  obtain ⟨e, he⟩ := exists_coordEquiv hσ
  obtain ⟨g, hpg, hg_mem, hg_geo, _⟩ := exists_cubePath_geodesic hσ hSC hCube he hu hv huv_ne
  have hdiff :=
    SquareComplex.hyperplaneDiff_eq_setOf_mem_geodesic hSC hEmb hNoSh hCube v₀ hpg hg_geo
  rw [hdiff] at h₁ h₂
  obtain ⟨f₁, hf1_mem, hf1_H⟩ := List.mem_map.mp h₁
  obtain ⟨f₂, hf2_mem, hf2_H⟩ := List.mem_map.mp h₂
  have hf1 := hg_mem f₁ hf1_mem
  have hf2 := hg_mem f₂ hf2_mem
  obtain ⟨i₁, hi₁⟩ := (adj_in_cube_iff he hf1.1 hf1.2).mp f₁.2
  obtain ⟨i₂, hi₂⟩ := (adj_in_cube_iff he hf2.1 hf2.2).mp f₂.2
  let y₀ := e ⟨u, hu⟩
  let u₁ := (e.symm (SquareComplex.flipBit y₀ i₁)).1
  let u₂ := (e.symm (SquareComplex.flipBit y₀ i₂)).1
  let u₁₂ := (e.symm (SquareComplex.flipBit (SquareComplex.flipBit y₀ i₁) i₂)).1
  have hadj₁ : X.oneSkeleton.Adj u u₁ :=
    (adj_in_cube_iff he hu (e.symm _).2).mpr ⟨i₁, by simp [y₀]⟩
  have hadj₂ : X.oneSkeleton.Adj u u₂ :=
    (adj_in_cube_iff he hu (e.symm _).2).mpr ⟨i₂, by simp [y₀]⟩
  have hH₁ : X.toSquareComplex.hyperplaneOf ⟨(u, u₁), hadj₁⟩ = H₁ :=
    (hyperplaneOf_cubeEdge_eq_at_corner' he hu hf1.1 hf1.2 hi₁ f₁.2 hadj₁).symm.trans hf1_H
  have hH₂ : X.toSquareComplex.hyperplaneOf ⟨(u, u₂), hadj₂⟩ = H₂ :=
    (hyperplaneOf_cubeEdge_eq_at_corner' he hu hf2.1 hf2.2 hi₂ f₂.2 hadj₂).symm.trans hf2_H
  have hi12 : i₁ ≠ i₂ := fun heq ↦ hH <| by rw [← hH₁, ← hH₂]; subst heq; congr 1
  obtain ⟨τ, hτX, hτdim, hτset⟩ := subcube_square_mem he y₀ hi12
  have hadj₁₂ : X.oneSkeleton.Adj u₁ u₁₂ :=
    (adj_in_cube_iff he (e.symm _).2 (e.symm _).2).mpr ⟨i₂, by simp [y₀]⟩
  have hadj₂₁ : X.oneSkeleton.Adj u₂ u₁₂ :=
    (adj_in_cube_iff he (e.symm _).2 (e.symm _).2).mpr ⟨i₁, by
      simp only [e.apply_symm_apply, y₀]
      exact SquareComplex.flipBit_comm y₀ hi12⟩
  have hτset' : (τ : Set V) = {u, u₁, u₁₂, u₂} := by
    simpa [y₀, u₁, u₂, u₁₂] using hτset
  have hsq : X.toSquareComplex.isSquare
      ⟨(u, u₁), hadj₁⟩ ⟨(u₁, u₁₂), hadj₁₂⟩ ⟨(u₁₂, u₂), hadj₂₁.symm⟩ ⟨(u₂, u), hadj₂.symm⟩ :=
    ⟨rfl, rfl, rfl, rfl, τ, hτX, hτdim, hτset'⟩
  have hH₁₂ : X.toSquareComplex.hyperplaneOf ⟨(u₁, u₁₂), hadj₁₂⟩ = H₂ :=
    (hyperplaneOf_cubeEdge_eq_at_corner he hu (y₁ := SquareComplex.flipBit y₀ i₁)
      (y₂ := SquareComplex.flipBit (SquareComplex.flipBit y₀ i₁) i₂) rfl hadj₁₂ hadj₂).trans hH₂
  exact ⟨hH, ⟨(u, u₁), hadj₁⟩, ⟨(u₁, u₁₂), hadj₁₂⟩, ⟨(u₁₂, u₂), hadj₂₁.symm⟩,
    ⟨(u₂, u), hadj₂.symm⟩, hsq, hH₁, hH₁₂⟩

private lemma hyperplaneCrosses_exists_carrier_inter
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    (v₀ : V) {H₁ H₂ : X.toSquareComplex.Hyperplane}
    (hc : HyperplaneCrosses X H₁ H₂) (b₁ b₂ : Bool) :
    (hyperplaneCarrier X v₀ H₁ b₁ ∩ hyperplaneCarrier X v₀ H₂ b₂).Nonempty := by
  obtain ⟨hne, e₁, e₂, e₃, e₄, hsq, rfl, rfl⟩ := hc
  let Φ := X.toSquareComplex.hyperplaneEmbed v₀
  have hpar₁ := X.toSquareComplex.hyperplaneOf_opposite_of_isSquare hsq
  have hpar₂ :=
    X.toSquareComplex.hyperplaneOf_opposite_of_isSquare (X.toSquareComplex.isSquare_rot hsq)
  have opp_H : ∀ (f : SCEdge X) (H : X.toSquareComplex.Hyperplane),
      X.toSquareComplex.hyperplaneOf f = H →
      Φ f.1.2 H = !(Φ f.1.1 H) ∧ ∀ K ≠ H, Φ f.1.2 K = Φ f.1.1 K := fun f H hfH ↦ by
    have hd := adj_hyperplaneDiff_eq_singleton hSC hCube v₀ f.2
    rw [hfH] at hd
    refine ⟨?_, fun K hK ↦ ?_⟩
    · have hmem : H ∈ X.toSquareComplex.hyperplaneDiff v₀ f.1.1 f.1.2 := by rw [hd]; rfl
      change Φ f.1.1 H ≠ Φ f.1.2 H at hmem
      cases h1 : Φ f.1.1 H <;> cases h2 : Φ f.1.2 H <;> simp_all
    · by_contra hneK
      have hmem : K ∈ X.toSquareComplex.hyperplaneDiff v₀ f.1.1 f.1.2 := Ne.symm hneK
      rw [hd] at hmem; exact hK (Set.mem_singleton_iff.mp hmem)
  obtain ⟨h1a, h1b⟩ := opp_H e₁ (X.toSquareComplex.hyperplaneOf e₁) rfl
  obtain ⟨h2a, h2b⟩ := opp_H e₂ (X.toSquareComplex.hyperplaneOf e₂) rfl
  obtain ⟨h3a, _⟩ := opp_H e₃ (X.toSquareComplex.hyperplaneOf e₁) hpar₁.symm
  obtain ⟨h4a, h4b⟩ := opp_H e₄ (X.toSquareComplex.hyperplaneOf e₂) hpar₂.symm
  have h12 : e₁.1.2 = e₂.1.1 := hsq.1
  have h23 : e₂.1.2 = e₃.1.1 := hsq.2.1
  have h34 : e₃.1.2 = e₄.1.1 := hsq.2.2.1
  have h41 : e₄.1.2 = e₁.1.1 := hsq.2.2.2.1
  have mem_car : ∀ (c : V) (hc1 : Φ c (X.toSquareComplex.hyperplaneOf e₁) = b₁)
      (hc2 : Φ c (X.toSquareComplex.hyperplaneOf e₂) = b₂)
      (y₁ : V) (hy₁ : X.oneSkeleton.Adj c y₁)
      (hy1H : Φ y₁ (X.toSquareComplex.hyperplaneOf e₁) = !b₁)
      (y₂ : V) (hy₂ : X.oneSkeleton.Adj c y₂)
      (hy2H : Φ y₂ (X.toSquareComplex.hyperplaneOf e₂) = !b₂),
      c ∈ hyperplaneCarrier X v₀ (X.toSquareComplex.hyperplaneOf e₁) b₁ ∩
        hyperplaneCarrier X v₀ (X.toSquareComplex.hyperplaneOf e₂) b₂ :=
    fun c hc1 hc2 y₁ hy₁ hy1H y₂ hy₂ hy2H ↦ ⟨⟨hc1, y₁, hy₁, hy1H⟩, ⟨hc2, y₂, hy₂, hy2H⟩⟩
  have hp1_12 : Φ e₁.1.2 (X.toSquareComplex.hyperplaneOf e₁) =
      !(Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₁)) := h1a
  have hp2_12 : Φ e₁.1.2 (X.toSquareComplex.hyperplaneOf e₂) =
      Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₂) := h1b _ hne.symm
  have hp1_22 : Φ e₂.1.2 (X.toSquareComplex.hyperplaneOf e₁) =
      !(Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₁)) := by
    rw [h2b _ hne, ← h12, hp1_12]
  have hp2_22 : Φ e₂.1.2 (X.toSquareComplex.hyperplaneOf e₂) =
      !(Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₂)) := by
    rw [h2a, ← h12, hp2_12]
  have hp1_41 : Φ e₄.1.1 (X.toSquareComplex.hyperplaneOf e₁) =
      Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₁) := by
    have := h4b _ hne; rw [h41] at this; exact this.symm
  have hp2_41 : Φ e₄.1.1 (X.toSquareComplex.hyperplaneOf e₂) =
      !(Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₂)) := by
    have h4a' := h4a
    rw [h41] at h4a'
    cases hb4 : Φ e₄.1.1 (X.toSquareComplex.hyperplaneOf e₂) <;>
      cases hb1_2 : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₂) <;>
      rw [hb4, hb1_2] at h4a' <;> simp at h4a' ⊢
  by_cases hb1 : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₁) = b₁ <;>
    by_cases hb2 : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₂) = b₂
  · exact ⟨e₁.1.1, mem_car e₁.1.1 hb1 hb2 e₁.1.2 e₁.2 (by rw [hp1_12, hb1]) e₄.1.1
      (h41 ▸ e₄.2.symm) (by rw [hp2_41, hb2])⟩
  · have hb2' : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₂) = !b₂ := by
      cases hx : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₂) <;> cases b₂ <;>
        first | rfl | exact absurd hx hb2
    exact ⟨e₄.1.1, mem_car e₄.1.1 (hp1_41.trans hb1) (by rw [hp2_41, hb2']; cases b₂ <;> rfl)
      e₂.1.2 (h23 ▸ h34 ▸ e₃.2.symm) (by rw [hp1_22, hb1])
      e₁.1.1 (h41 ▸ e₄.2) hb2'⟩
  · have hb1' : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₁) = !b₁ := by
      cases hx : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₁) <;> cases b₁ <;>
        first | rfl | exact absurd hx hb1
    exact ⟨e₁.1.2, mem_car e₁.1.2 (by rw [hp1_12, hb1']; cases b₁ <;> rfl) (hp2_12.trans hb2)
      e₁.1.1 e₁.2.symm hb1' e₂.1.2 (h12 ▸ e₂.2) (by rw [hp2_22, hb2])⟩
  · have hb1' : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₁) = !b₁ := by
      cases hx : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₁) <;> cases b₁ <;>
        first | rfl | exact absurd hx hb1
    have hb2' : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₂) = !b₂ := by
      cases hx : Φ e₁.1.1 (X.toSquareComplex.hyperplaneOf e₂) <;> cases b₂ <;>
        first | rfl | exact absurd hx hb2
    exact ⟨e₂.1.2, mem_car e₂.1.2 (by rw [hp1_22, hb1']; cases b₁ <;> rfl)
      (by rw [hp2_22, hb2']; cases b₂ <;> rfl)
      e₄.1.1 (h23 ▸ h34 ▸ e₃.2) (hp1_41.trans hb1') e₁.1.2 (h12 ▸ e₂.2.symm) (hp2_12.trans hb2')⟩

private lemma u_mem_hyperplaneCarrier_of_mem_diff
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    {u v : V}
    (hcr : ∀ H₁ ∈ X.toSquareComplex.hyperplaneDiff u u v,
      ∀ H₂ ∈ X.toSquareComplex.hyperplaneDiff u u v, H₁ ≠ H₂ → HyperplaneCrosses X H₁ H₂)
    {H : X.toSquareComplex.Hyperplane} (hH : H ∈ X.toSquareComplex.hyperplaneDiff u u v) :
    u ∈ hyperplaneCarrier X u H false := by
  classical
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  have hMed := isMedianGraph_oneSkeleton_of_isSimplyConnected hSC hCube
  let Φ := X.toSquareComplex.hyperplaneEmbed u
  have hu_all : ∀ K, Φ u K = false := SquareComplex.hyperplaneEmbed_self hSC u
  have hvH : Φ v H = true := by
    have : Φ u H ≠ Φ v H := hH
    rw [hu_all H] at this; exact Bool.eq_true_of_not_eq_false this.symm
  obtain ⟨g, hpg, hgeo⟩ := X.toSquareComplex.exists_isPath_length_eq_dist
    ((X.toSquareComplex_oneSkeleton.symm ▸ hMed.1) u v)
  have ex_mid : ∃ z ∈ hyperplaneCarrier X u H false,
      X.oneSkeleton.dist u v = X.oneSkeleton.dist u z + X.oneSkeleton.dist z v := by
    have go : ∀ (a : V) (w : List (SCEdge X)), X.toSquareComplex.IsPath a w v →
        w.length = X.toSquareComplex.oneSkeleton.dist a v → Φ a H = false →
        X.oneSkeleton.dist u v = X.oneSkeleton.dist u a + X.oneSkeleton.dist a v →
        ∃ z ∈ hyperplaneCarrier X u H false,
          X.oneSkeleton.dist u v = X.oneSkeleton.dist u z + X.oneSkeleton.dist z v := by
      intro a w hw hlen haH habet
      induction w generalizing a with
      | nil => obtain rfl : a = v := hw; rw [haH] at hvH; cases hvH
      | cons e t ih =>
        obtain ⟨rfl, hpt⟩ := SquareComplex.isPath_cons.mp hw
        change X.toSquareComplex.IsPath e.1.2 t v at hpt
        change t.length + 1 = X.toSquareComplex.oneSkeleton.dist e.1.1 v at hlen
        change Φ e.1.1 H = false at haH
        change X.oneSkeleton.dist u v =
          X.oneSkeleton.dist u e.1.1 + X.oneSkeleton.dist e.1.1 v at habet
        have h1 : X.toSquareComplex.oneSkeleton.dist e.1.1 e.1.2 = 1 := by
          rw [X.toSquareComplex_oneSkeleton]; exact X.oneSkeleton.dist_eq_one_iff_adj.mpr e.2
        have ht_le := X.toSquareComplex.dist_le_length_of_isPath hpt
        have htri := (X.toSquareComplex_oneSkeleton.symm ▸ hMed.1).dist_triangle
          (u := e.1.1) (v := e.1.2) (w := v)
        have hlen_t : t.length = X.toSquareComplex.oneSkeleton.dist e.1.2 v := by omega
        by_cases heH : Φ e.1.2 H = true
        · exact ⟨e.1.1, ⟨haH, e.1.2, e.2, heH⟩, habet⟩
        · have hbet' : X.oneSkeleton.dist u v =
              X.oneSkeleton.dist u e.1.2 + X.oneSkeleton.dist e.1.2 v := by
            have htri1 := hMed.1.dist_triangle (u := u) (v := e.1.2) (w := v)
            have htri2 := hMed.1.dist_triangle (u := u) (v := e.1.1) (w := e.1.2)
            rw [X.oneSkeleton.dist_eq_one_iff_adj.mpr e.2] at htri2
            rw [X.toSquareComplex_oneSkeleton] at hlen hlen_t
            omega
          exact ih e.1.2 hpt hlen_t (Bool.eq_false_iff.mpr heH) hbet'
    exact go u g hpg hgeo (hu_all H) (by simp)
  let P : ℕ → Prop := fun d ↦ ∃ z ∈ hyperplaneCarrier X u H false,
    X.oneSkeleton.dist u v = X.oneSkeleton.dist u z + X.oneSkeleton.dist z v ∧
    X.oneSkeleton.dist u z = d
  have hP : ∃ d, P d := let ⟨z, hz, hbet⟩ := ex_mid; ⟨_, z, hz, hbet, rfl⟩
  obtain ⟨z, ⟨hzH, y, hadj_zy, hyH⟩, hbet_z, hdz⟩ := Nat.find_spec hP
  by_cases hzu : z = u
  · have hcar : z ∈ hyperplaneCarrier X u H false := ⟨hzH, y, hadj_zy, hyH⟩
    rwa [hzu] at hcar
  · exfalso
    obtain ⟨p, hpp, hpgeo⟩ := X.toSquareComplex.exists_isPath_length_eq_dist
      ((X.toSquareComplex_oneSkeleton.symm ▸ hMed.1) z u)
    cases p with
    | nil => exact hzu hpp
    | cons e' t' =>
      obtain ⟨hz_src, hpt'⟩ := SquareComplex.isPath_cons.mp hpp
      have hze' : z = e'.1.1 := hz_src.symm
      subst hze'
      let z' := e'.1.2
      change X.toSquareComplex.IsPath z' t' u at hpt'
      have hadj_zz' : X.oneSkeleton.Adj e'.1.1 z' := e'.2
      have hlen_t' : t'.length = X.toSquareComplex.oneSkeleton.dist z' u := by
        have h1 : X.toSquareComplex.oneSkeleton.dist e'.1.1 z' = 1 := by
          rw [X.toSquareComplex_oneSkeleton]; exact X.oneSkeleton.dist_eq_one_iff_adj.mpr e'.2
        have hle := X.toSquareComplex.dist_le_length_of_isPath hpt'
        have htri := (X.toSquareComplex_oneSkeleton.symm ▸ hMed.1).dist_triangle
          (u := e'.1.1) (v := z') (w := u)
        simp only [List.length_cons] at hpgeo; omega
      have hdz' : X.oneSkeleton.dist u e'.1.1 = 1 + X.oneSkeleton.dist u z' := by
        have h_eq : X.toSquareComplex.oneSkeleton.dist e'.1.1 u =
            1 + X.toSquareComplex.oneSkeleton.dist z' u := by
          rw [← hpgeo, List.length_cons, hlen_t']; omega
        rw [SimpleGraph.dist_comm (G := X.oneSkeleton) (u := u) (v := e'.1.1),
          SimpleGraph.dist_comm (G := X.oneSkeleton) (u := u) (v := z')]
        simpa only [X.toSquareComplex_oneSkeleton] using h_eq
      have hbet_uz' : X.oneSkeleton.dist u e'.1.1 =
          X.oneSkeleton.dist u z' + X.oneSkeleton.dist z' e'.1.1 := by
        rw [X.oneSkeleton.dist_eq_one_iff_adj.mpr e'.2.symm]; omega
      have hbet_uz'_sc : X.toSquareComplex.oneSkeleton.dist u e'.1.1 =
          X.toSquareComplex.oneSkeleton.dist u z' +
            X.toSquareComplex.oneSkeleton.dist z' e'.1.1 := by
        simpa only [X.toSquareComplex_oneSkeleton] using hbet_uz'
      have hbet_z_sc : X.toSquareComplex.oneSkeleton.dist u v =
          X.toSquareComplex.oneSkeleton.dist u e'.1.1 +
            X.toSquareComplex.oneSkeleton.dist e'.1.1 v := by
        simpa only [X.toSquareComplex_oneSkeleton] using hbet_z
      have hzH' : Φ e'.1.1 H = false := hzH
      have hyH' : Φ y H = !false := hyH
      have hz'H : Φ z' H = false :=
        SquareComplex.isConvex_hyperplaneHalfspace hSC hEmb hNoSh hCube u H false
          (hu_all H) hzH' hbet_uz'_sc
      let H' := X.toSquareComplex.hyperplaneOf e'
      have hdiff_zz' := adj_hyperplaneDiff_eq_singleton hSC hCube u hadj_zz'
      have hz'H'_ne : Φ e'.1.1 H' ≠ Φ z' H' := by
        have hmem : H' ∈ X.toSquareComplex.hyperplaneDiff u e'.1.1 z' := by rw [hdiff_zz']; rfl
        exact hmem
      have hH'H : H' ≠ H := fun heq ↦ hz'H'_ne (by rw [heq, hzH', hz'H])
      have hdiff_zy := adj_hyperplaneDiff_eq_singleton hSC hCube u hadj_zy
      have hzy_H : X.toSquareComplex.hyperplaneOf ⟨(e'.1.1, y), hadj_zy⟩ = H := by
        have hmem : H ∈ X.toSquareComplex.hyperplaneDiff u e'.1.1 y := by
          change Φ e'.1.1 H ≠ Φ y H; rw [hzH', hyH']; decide
        rw [hdiff_zy] at hmem; exact (Set.mem_singleton_iff.mp hmem).symm
      have hy_other : ∀ K ≠ H, Φ y K = Φ e'.1.1 K := fun K hK ↦ by
        by_contra hne
        have hmem : K ∈ X.toSquareComplex.hyperplaneDiff u e'.1.1 y := Ne.symm hne
        rw [hdiff_zy, hzy_H] at hmem; exact hK (Set.mem_singleton_iff.mp hmem)
      have hz'_other : ∀ K ≠ H', Φ z' K = Φ e'.1.1 K := fun K hK ↦ by
        by_contra hne
        have hmem : K ∈ X.toSquareComplex.hyperplaneDiff u e'.1.1 z' := Ne.symm hne
        rw [hdiff_zz'] at hmem; exact hK (Set.mem_singleton_iff.mp hmem)
      have hz'H'_val : Φ z' H' = false := by
        by_cases h1 : Φ e'.1.1 H' = false
        · exact SquareComplex.isConvex_hyperplaneHalfspace hSC hEmb hNoSh hCube u H' false
            (hu_all H') h1 hbet_uz'_sc
        · exact Bool.eq_false_iff.mpr fun h2 ↦
            hz'H'_ne (by rw [Bool.eq_true_of_not_eq_false h1, h2])
      have hzH'_val : Φ e'.1.1 H' = true :=
        Bool.eq_true_of_not_eq_false fun h ↦ hz'H'_ne (h.trans hz'H'_val.symm)
      have hvH'_val : Φ v H' = true := by
        by_contra hv_f
        have hz_f := SquareComplex.isConvex_hyperplaneHalfspace hSC hEmb hNoSh hCube u H' false
          (hu_all H') (Bool.eq_false_iff.mpr hv_f) hbet_z_sc
        change Φ e'.1.1 H' = false at hz_f
        rw [hzH'_val] at hz_f; cases hz_f
      have hH'_mem : H' ∈ X.toSquareComplex.hyperplaneDiff u u v := by
        change Φ u H' ≠ Φ v H'; rw [hu_all H', hvH'_val]; decide
      obtain ⟨p₀, hp0⟩ := hyperplaneCrosses_exists_carrier_inter hSC hCube u
        (hcr H hH H' hH'_mem hH'H.symm) true false
      have hp0_1 : Φ p₀ H = true := hp0.1.1
      have hp0_2 : Φ p₀ H' = false := hp0.2.1
      let w := hMed.median z' y p₀
      have hw_eq : ∀ K, Φ w K = Bool.median3 (Φ z' K) (Φ y K) (Φ p₀ K) :=
        hyperplaneEmbed_median_apply hSC hCube hMed u z' y p₀
      obtain ⟨hadj_z'w, _⟩ := adj_of_update_hyperplaneEmbed hSC hCube u (u := z') (v := w) H
        (by change Φ w H = !(Φ z' H); rw [hw_eq H, hz'H, hyH', hp0_1]; rfl)
        (fun K hK ↦ by
          change Φ w K = Φ z' K
          by_cases hK' : K = H'
          · rw [hK', hw_eq H', hz'H'_val, hy_other H' hH'H, hzH'_val, hp0_2]; rfl
          · rw [hw_eq K, hz'_other K hK', hy_other K hK, Bool.median3_self_left])
      have hbet_z' :
          X.oneSkeleton.dist u v = X.oneSkeleton.dist u z' + X.oneSkeleton.dist z' v := by
        have h1 := hMed.1.dist_triangle (u := u) (v := z') (w := v)
        have h2 := hMed.1.dist_triangle (u := z') (v := e'.1.1) (w := v)
        rw [X.oneSkeleton.dist_eq_one_iff_adj.mpr hadj_zz'.symm] at h2; omega
      have hz'car : z' ∈ hyperplaneCarrier X u H false :=
        ⟨hz'H, w, hadj_z'w, by change Φ w H = !false; rw [hw_eq H, hz'H, hyH', hp0_1]; rfl⟩
      have hle := Nat.find_min' hP ⟨z', hz'car, hbet_z', rfl⟩
      omega

/-- **Hyperplane characterization of cubical adjacency**: under `IsSimplyConnected` on
`X.toSquareComplex` and `X.IsLocallyFiveLarge`, two vertices `u, v` lie in a common cube iff
every pair of distinct hyperplanes separating `u` and `v` crosses. -/
theorem cubicalAdj_iff_forall_hyperplaneCrosses
    (hSC : X.toSquareComplex.IsSimplyConnected) (h5 : X.IsLocallyFiveLarge) {u v : V} :
    X.cubicalAdj u v ↔
      ∀ H₁ ∈ X.toSquareComplex.hyperplaneDiff u u v,
        ∀ H₂ ∈ X.toSquareComplex.hyperplaneDiff u u v,
          H₁ ≠ H₂ → HyperplaneCrosses X H₁ H₂ := by
  classical
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  have hCube := h5.threeSquareCyclesSpanCube_toSquareComplex
  have hMed : PaperLib.SimpleGraph.IsMedianGraph X.oneSkeleton := by
    simpa only [X.toSquareComplex_oneSkeleton] using
      SquareComplex.isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube
  refine ⟨fun huv _ h₁ _ h₂ hne ↦ hyperplaneCrosses_of_cubicalAdj hSC hCube u huv hne h₁ h₂,
    fun hcr ↦ ?_⟩
  let Φ := X.toSquareComplex.hyperplaneEmbed u
  have hu_all : ∀ K, Φ u K = false := SquareComplex.hyperplaneEmbed_self hSC u
  by_cases huv : u = v
  · subst huv
    exact ⟨{u}, X.singleton_mem u, Finset.mem_singleton_self u, Finset.mem_singleton_self u⟩
  have hSfin : (X.toSquareComplex.hyperplaneDiff u u v).Finite :=
    SquareComplex.finite_hyperplaneDiff hSC hEmb hNoSh hCube u u v
  let S : Finset X.toSquareComplex.Hyperplane := hSfin.toFinset
  have hSne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hdiff_emp : X.toSquareComplex.hyperplaneDiff u u v = ∅ := by
      ext H; simpa [S] using Finset.eq_empty_iff_forall_notMem.mp h0 H
    have hd0 : X.toSquareComplex.oneSkeleton.dist u v = 0 := by
      rw [SquareComplex.dist_eq_ncard_hyperplaneDiff hSC hEmb hNoSh hCube u u v, hdiff_emp,
        Set.ncard_empty]
    exact huv ((hSC.1 u v).dist_eq_zero_iff.mp hd0)
  have ex_nbr : ∀ H ∈ S, ∃ y : V, ∃ hadj : X.oneSkeleton.Adj u y,
      X.toSquareComplex.hyperplaneOf ⟨(u, y), hadj⟩ = H ∧ Φ y H = true ∧
      ∀ K ≠ H, Φ y K = false := fun H hHS ↦ by
    have hH : H ∈ X.toSquareComplex.hyperplaneDiff u u v := hSfin.mem_toFinset.mp hHS
    obtain ⟨_, y, hadj, hyH⟩ := u_mem_hyperplaneCarrier_of_mem_diff hSC hCube hcr hH
    have hyH' : Φ y H = true := by simpa using hyH
    have hd := adj_hyperplaneDiff_eq_singleton hSC hCube u hadj
    have hH_eq : X.toSquareComplex.hyperplaneOf ⟨(u, y), hadj⟩ = H := by
      have hmem : H ∈ X.toSquareComplex.hyperplaneDiff u u y := by
        change Φ u H ≠ Φ y H; rw [hu_all H, hyH']; decide
      rw [hd] at hmem; exact (Set.mem_singleton_iff.mp hmem).symm
    refine ⟨y, hadj, hH_eq, hyH', fun K hK ↦ ?_⟩
    by_contra hKf
    have hmem : K ∈ X.toSquareComplex.hyperplaneDiff u u y := by
      change Φ u K ≠ Φ y K; rw [hu_all K]; exact Ne.symm hKf
    rw [hd, hH_eq] at hmem; exact hK (Set.mem_singleton_iff.mp hmem)
  choose y hy_adj hy_H hy_t hy_f using ex_nbr
  let N : Finset { w : V // X.oneSkeleton.Adj u w } :=
    S.attach.image fun H ↦ ⟨y H.1 H.2, hy_adj H.1 H.2⟩
  have hN_ne : N.Nonempty :=
    let ⟨H, hH⟩ := hSne
    ⟨⟨y H hH, hy_adj H hH⟩, Finset.mem_image.mpr ⟨⟨H, hH⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hN_cl : (X.vertexLink u).oneSkeleton.IsClique (N : Set _) := by
    intro a ha b hb hab
    obtain ⟨⟨H₁, hH₁⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨⟨H₂, hH₂⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hH12 : H₁ ≠ H₂ := fun heq ↦ hab (Subtype.ext (by subst heq; rfl))
    obtain ⟨p₀, hp0⟩ := hyperplaneCrosses_exists_carrier_inter hSC hCube u
      (hcr H₁ (hSfin.mem_toFinset.mp hH₁) H₂ (hSfin.mem_toFinset.mp hH₂) hH12) true true
    have hp0_1 : Φ p₀ H₁ = true := hp0.1.1
    have hp0_2 : Φ p₀ H₂ = true := hp0.2.1
    let y₁ := y H₁ hH₁; let y₂ := y H₂ hH₂
    let w := hMed.median y₁ y₂ p₀
    have hw_eq : ∀ K, Φ w K = Bool.median3 (Φ y₁ K) (Φ y₂ K) (Φ p₀ K) :=
      hyperplaneEmbed_median_apply hSC hCube hMed u y₁ y₂ p₀
    obtain ⟨hadj_1w, _⟩ := adj_of_update_hyperplaneEmbed hSC hCube u (u := y₁) (v := w) H₂
      (by change Φ w H₂ = !(Φ y₁ H₂)
          rw [hw_eq H₂, hy_f H₁ hH₁ H₂ hH12.symm, hy_t H₂ hH₂, hp0_2]; rfl)
      (fun K hK2 ↦ by
        change Φ w K = Φ y₁ K
        by_cases hK1 : K = H₁
        · subst hK1; rw [hw_eq K, hy_t K hH₁, hy_f H₂ hH₂ K hH12, hp0_1]; rfl
        · rw [hw_eq K, hy_f H₁ hH₁ K hK1, hy_f H₂ hH₂ K hK2, Bool.median3_self_left])
    obtain ⟨hadj_2w, _⟩ := adj_of_update_hyperplaneEmbed hSC hCube u (u := y₂) (v := w) H₁
      (by change Φ w H₁ = !(Φ y₂ H₁)
          rw [hw_eq H₁, hy_t H₁ hH₁, hy_f H₂ hH₂ H₁ hH12, hp0_1]; rfl)
      (fun K hK1 ↦ by
        change Φ w K = Φ y₂ K
        by_cases hK2 : K = H₂
        · subst hK2; rw [hw_eq K, hy_f H₁ hH₁ K hH12.symm, hy_t K hH₂, hp0_2]; rfl
        · rw [hw_eq K, hy_f H₁ hH₁ K hK1, hy_f H₂ hH₂ K hK2, Bool.median3_self_left])
    have huw : u ≠ w := fun h ↦ by
      have h' : Φ u H₁ = Φ w H₁ := congrArg (fun x ↦ Φ x H₁) h
      rw [hu_all H₁, hw_eq H₁, hy_t H₁ hH₁, hy_f H₂ hH₂ H₁ hH12, hp0_1] at h'; cases h'
    obtain ⟨_, _, _, _, τ, hτX, _, hτset⟩ :=
      SquareComplex.isSquare_of_fourCycle hSC hEmb hNoSh hCube
      (e₁ := ⟨(u, y₁), hy_adj H₁ hH₁⟩) (e₂ := ⟨(y₁, w), hadj_1w⟩)
      (e₃ := ⟨(w, y₂), hadj_2w.symm⟩) (e₄ := ⟨(y₂, u), (hy_adj H₂ hH₂).symm⟩)
      rfl rfl rfl rfl huw (fun h ↦ hab (Subtype.ext h))
    refine AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab,
      mem_vertexLink_iff.mpr ⟨Finset.insert_nonempty _ _, τ, hτX, fun x hx ↦ ?_⟩⟩
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton] at hx
    rw [← Finset.mem_coe, hτset]
    dsimp only
    rcases hx with rfl | ⟨q, hq, rfl⟩
    · simp
    · rcases hq with rfl | rfl <;> simp [y₁, y₂]
  have hN_mem : N ∈ X.vertexLink u := by
    have hflag := AbstractSimplicialComplex.flagClosure_eq_self_iff.mpr
      (isLocallyFiveLarge_iff.mp h5 u).isFlag
    rw [← hflag]
    exact AbstractSimplicialComplex.mem_flagClosure_iff.mpr ⟨hN_ne, hN_cl⟩
  obtain ⟨_, ρ, hρ, hsubρ⟩ := mem_vertexLink_iff.mp hN_mem
  have huρ : u ∈ ρ := hsubρ (Finset.mem_insert_self _ _)
  obtain ⟨e, he⟩ := exists_coordEquiv hρ
  have hcoord : ∀ H : S, ∃ i : Fin (X.cubeDim ρ),
      e ⟨y H.1 H.2, hsubρ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_image.mpr ⟨H, Finset.mem_attach _ _, rfl⟩)))⟩ =
        SquareComplex.flipBit (e ⟨u, huρ⟩) i := fun H ↦
    (adj_in_cube_iff he huρ _).mp (hy_adj H.1 H.2)
  choose i_of hi_of using hcoord
  let y_target : Fin (X.cubeDim ρ) → Bool := fun i ↦
    if ∃ H : S, i_of H = i then !(e ⟨u, huρ⟩ i) else e ⟨u, huρ⟩ i
  let v' := (e.symm y_target).1
  have hv'ρ : v' ∈ ρ := (e.symm y_target).2
  have hΦ_v' : ∀ K, Φ v' K = Φ v K := by
    intro K
    by_cases hv'u : u = v'
    · exfalso
      obtain ⟨H₀, hH₀⟩ := hSne
      have hdiff_i : y_target (i_of ⟨H₀, hH₀⟩) ≠ e ⟨u, huρ⟩ (i_of ⟨H₀, hH₀⟩) := by
        dsimp only [y_target]
        split_ifs with hex
        · cases e ⟨u, huρ⟩ (i_of ⟨H₀, hH₀⟩) <;> decide
        · exact absurd ⟨⟨H₀, hH₀⟩, rfl⟩ hex
      have heq_y : e ⟨u, huρ⟩ (i_of ⟨H₀, hH₀⟩) = e ⟨v', hv'ρ⟩ (i_of ⟨H₀, hH₀⟩) := by
        simp_rw [hv'u]
      simp only [v', e.apply_symm_apply] at heq_y
      exact hdiff_i heq_y.symm
    obtain ⟨g, hpg, hg_mem, hg_geo, hg_cnt⟩ :=
      exists_cubePath_geodesic hρ hSC hCube he huρ hv'ρ hv'u
    have hdiff_g :=
      SquareComplex.hyperplaneDiff_eq_setOf_mem_geodesic hSC hEmb hNoSh hCube u hpg hg_geo
    have ex_flip : ∀ (a : V) (ha : a ∈ ρ) (w : List (SCEdge X))
        (hw : X.toSquareComplex.IsPath a w v') (hw_mem : ∀ f ∈ w, f.1.1 ∈ ρ ∧ f.1.2 ∈ ρ)
        (i : Fin (X.cubeDim ρ)),
        e ⟨a, ha⟩ i ≠ e ⟨v', hv'ρ⟩ i → ∃ f ∈ w, flipCoordPred (X := X) ρ e i f = true := by
      intro a ha w hw hw_mem i hne
      induction w generalizing a with
      | nil => obtain rfl : a = v' := hw; exact absurd rfl hne
      | cons f t ih =>
        obtain ⟨rfl, hpt⟩ := SquareComplex.isPath_cons.mp hw
        have hf := hw_mem f (by simp)
        obtain ⟨j, hj⟩ := (adj_in_cube_iff he hf.1 hf.2).mp f.2
        by_cases hji : j = i
        · exact ⟨f, by simp, by
            rw [flipCoordPred_of_flip i j hf.1 hf.2 f.2 hj, hji, decide_eq_true rfl]⟩
        · have heq_f : e ⟨f.1.2, hf.2⟩ i = e ⟨f.1.1, ha⟩ i := by
            rw [hj]; exact SquareComplex.flipBit_apply_ne _ (Ne.symm hji)
          obtain ⟨f', hf't, hf'p⟩ := ih f.1.2 hf.2 hpt
            (fun g hg ↦ hw_mem g (by simp [hg])) (heq_f ▸ hne)
          exact ⟨f', by simp [hf't], hf'p⟩
    have hmem_K : K ∈ g.map X.toSquareComplex.hyperplaneOf ↔ K ∈ S := by
      constructor
      · intro hKg
        obtain ⟨f, hf_mem, rfl⟩ := List.mem_map.mp hKg
        have hf := hg_mem f hf_mem
        obtain ⟨i, hi⟩ := (adj_in_cube_iff he hf.1 hf.2).mp f.2
        have hpos : 1 ≤ g.countP (flipCoordPred (X := X) ρ e i) := List.countP_pos_iff.mpr
          ⟨f, hf_mem, by rw [flipCoordPred_of_flip i i hf.1 hf.2 f.2 hi]; simp⟩
        have hpos' : 1 ≤ g.countP (fun f ↦ if h : f.1.1 ∈ ρ ∧ f.1.2 ∈ ρ then
            decide (e ⟨f.1.2, h.2⟩ = SquareComplex.flipBit (e ⟨f.1.1, h.1⟩) i) else false) := hpos
        have hle := hg_cnt i
        have hne_i : e ⟨u, huρ⟩ i ≠ e ⟨v', hv'ρ⟩ i := by
          split_ifs at hle with hne
          · exact hne
          · omega
        have hy_i : y_target i ≠ e ⟨u, huρ⟩ i := by
          simpa [v', e.apply_symm_apply] using hne_i.symm
        obtain ⟨H, hHi⟩ : ∃ H : S, i_of H = i := by
          dsimp only [y_target] at hy_i
          split_ifs at hy_i with hex
          · exact hex
          · exact absurd rfl hy_i
        have hsub_u : (e.symm (SquareComplex.flipBit (e ⟨u, huρ⟩) i)).1 = y H.1 H.2 := by
          have hc := congrArg (fun p : ρ ↦ p.1) (congrArg e.symm (hi_of H).symm)
          simp only [e.symm_apply_apply] at hc
          rwa [← hHi]
        have hadj_sub : X.oneSkeleton.Adj u (e.symm (SquareComplex.flipBit (e ⟨u, huρ⟩) i)).1 :=
          hsub_u.symm ▸ hy_adj H.1 H.2
        have heq1 := hyperplaneOf_cubeEdge_eq_at_corner' he huρ hf.1 hf.2 hi f.2 hadj_sub
        have he_u : (⟨(u, (e.symm (SquareComplex.flipBit (e ⟨u, huρ⟩) i)).1), hadj_sub⟩ :
            SCEdge X) = ⟨(u, y H.1 H.2), hy_adj H.1 H.2⟩ :=
          Subtype.ext (Prod.ext rfl hsub_u)
        have hfa : X.toSquareComplex.hyperplaneOf f = H.1 := by
          rw [heq1, he_u, hy_H H.1 H.2]
        simpa only [hfa] using H.2
      · intro hKS
        let H : S := ⟨K, hKS⟩
        let i := i_of H
        have hne_i : e ⟨u, huρ⟩ i ≠ e ⟨v', hv'ρ⟩ i := by
          have hy_t_i : y_target i = !(e ⟨u, huρ⟩ i) := by
            dsimp only [y_target]
            split_ifs with hex
            · rfl
            · exact absurd ⟨H, rfl⟩ hex
          simp only [v', e.apply_symm_apply, hy_t_i]; cases e ⟨u, huρ⟩ i <;> decide
        obtain ⟨f, hf_mem, hf_p⟩ := ex_flip u huρ g hpg hg_mem i hne_i
        have hf := hg_mem f hf_mem
        obtain ⟨j, hj⟩ := (adj_in_cube_iff he hf.1 hf.2).mp f.2
        have hji : j = i := by
          rw [flipCoordPred_of_flip i j hf.1 hf.2 f.2 hj, decide_eq_true_eq] at hf_p; exact hf_p
        subst hji
        have hsub_u : (e.symm (SquareComplex.flipBit (e ⟨u, huρ⟩) (i_of H))).1 = y K hKS := by
          have hc := congrArg (fun p : ρ ↦ p.1) (congrArg e.symm (hi_of H).symm)
          simpa only [e.symm_apply_apply] using hc
        have hadj_sub : X.oneSkeleton.Adj u
            (e.symm (SquareComplex.flipBit (e ⟨u, huρ⟩) (i_of H))).1 :=
          hsub_u.symm ▸ hy_adj K hKS
        have heq1 := hyperplaneOf_cubeEdge_eq_at_corner' he huρ hf.1 hf.2 hj f.2 hadj_sub
        have he_u : (⟨(u, (e.symm (SquareComplex.flipBit (e ⟨u, huρ⟩) (i_of H))).1),
            hadj_sub⟩ : SCEdge X) = ⟨(u, y K hKS), hy_adj K hKS⟩ :=
          Subtype.ext (Prod.ext rfl hsub_u)
        refine List.mem_map.mpr ⟨f, hf_mem, ?_⟩
        rw [heq1, he_u, hy_H K hKS]
    have hmem_diff : K ∈ X.toSquareComplex.hyperplaneDiff u u v' ↔ K ∈ S := hdiff_g.symm ▸ hmem_K
    have h1 : Φ v' K = true ↔ K ∈ X.toSquareComplex.hyperplaneDiff u u v' := by
      change Φ v' K = true ↔ Φ u K ≠ Φ v' K
      rw [hu_all K]
      cases Φ v' K <;> decide
    have h2 : Φ v K = true ↔ K ∈ S := by
      rw [hSfin.mem_toFinset]
      change Φ v K = true ↔ Φ u K ≠ Φ v K
      rw [hu_all K]
      cases Φ v K <;> decide
    exact Bool.eq_iff_iff.mpr (h1.trans (hmem_diff.trans h2.symm))
  have hv_eq : v' = v := SquareComplex.hyperplaneEmbed_injective hSC hEmb hNoSh hCube u
    (funext hΦ_v')
  exact ⟨ρ, hρ, huρ, hv_eq ▸ hv'ρ⟩

end HyperplanesAndAdjacency

end AbstractCubeComplex
