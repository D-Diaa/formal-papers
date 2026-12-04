module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongBBF.QuasiTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricGraph

/-!
# Geodesicity of `Metric.StrongQuasiTreeOfSpaces` over Unit-Edge Metric Graphs

This module proves `Metric.StrongQuasiTreeOfSpaces.isGeodesicSpace_of_metricGraph`: whenever the
piece spaces $(X_i)_{i \in \iota}$ are connected unit-edge metric graphs `SimpleGraph.MetricGraph`,
all projection sets $\pi_i(j)$ consist of vertices, the strong projection graph
`Metric.strongProjectionGraph D K` is connected, and the attached edge length is a positive natural
number $L = L_{\mathrm{nat}}$, the strong quasi-tree of spaces
`Metric.StrongQuasiTreeOfSpaces D π K L` is a geodesic space (`TauCeti.IsGeodesicSpace`).

## Main declarations

- `Metric.StrongQuasiTreeOfSpaces.isGeodesicSpace_of_metricGraph`
-/

@[expose] public section

namespace Metric

section StrongGeodesic

private lemma sMem_of_subset_finite_nat_shifts {T : Set ℝ} {d : ℝ} {C : Finset ℝ}
    (hle : ∀ r ∈ T, d ≤ r)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T, r < d + ε)
    (hshift : ∀ r ∈ T, ∃ c ∈ C, ∃ n : ℕ, r = c + (n : ℝ)) : d ∈ T := by
  classical
  let S : Set ℝ := {r : ℝ | r ∈ T ∧ d ≤ r ∧ r < d + 1}
  have hSfin : S.Finite := by
    refine ((C.finite_toSet).biUnion
      (t := fun c ↦ {r : ℝ | d ≤ r ∧ r < d + 1 ∧ ∃ n : ℕ, r = c + (n : ℝ)})
      fun c _ ↦ ?_).subset fun r hr ↦ ?_
    · refine Set.Subsingleton.finite fun r₁ hr₁ r₂ hr₂ ↦ ?_
      rcases hr₁ with ⟨h1d, h1u, n₁, rfl⟩
      rcases hr₂ with ⟨h2d, h2u, n₂, rfl⟩
      have hlt1 : (n₁ : ℝ) < (n₂ : ℝ) + 1 := by linarith
      have hlt2 : (n₂ : ℝ) < (n₁ : ℝ) + 1 := by linarith
      have hn1 : n₁ < n₂ + 1 := by exact_mod_cast hlt1
      have hn2 : n₂ < n₁ + 1 := by exact_mod_cast hlt2
      rw [show n₁ = n₂ by omega]
    · obtain ⟨c, hcC, n, rfl⟩ := hshift r hr.1
      exact Set.mem_biUnion hcC ⟨hr.2.1, hr.2.2, n, rfl⟩
  obtain ⟨r₀, hr₀T, hr₀lt⟩ := happrox 1 zero_lt_one
  have hFne : hSfin.toFinset.Nonempty :=
    ⟨r₀, hSfin.mem_toFinset.mpr ⟨hr₀T, hle r₀ hr₀T, hr₀lt⟩⟩
  let m : ℝ := hSfin.toFinset.min' hFne
  have hmS : m ∈ S := hSfin.mem_toFinset.mp (Finset.min'_mem _ hFne)
  rcases eq_or_lt_of_le hmS.2.1 with hdm | hdm
  · exact hdm ▸ hmS.1
  · obtain ⟨r, hrT, hrlt⟩ := happrox (m - d) (sub_pos.mpr hdm)
    have hrF : r ∈ hSfin.toFinset :=
      hSfin.mem_toFinset.mpr ⟨hrT, hle r hrT, by linarith [hmS.2.2]⟩
    have hmle : m ≤ r := Finset.min'_le _ r hrF
    linarith

private lemma sWalkChain_cost_from_vert {ι : Type*} {V : ι → Type*} {Γ : ∀ i, SimpleGraph (V i)}
    (hconnΓ : ∀ i, (Γ i).Connected) {D : ι → ι → ι → ℝ}
    {π : ∀ i, ι → Set (SimpleGraph.MetricGraph (Γ i))}
    (hπ_vert : ∀ ⦃i j : ι⦄ ⦃p : SimpleGraph.MetricGraph (Γ i)⦄,
      p ∈ π i j → ∃ v : V i, p = SimpleGraph.MetricGraph.vertIncl v)
    {K : ℝ} {L_nat : ℕ} {u v : Σ i, SimpleGraph.MetricGraph (Γ i)}
    (w : StrongQuasiTreeOfSpaces.WalkChain D π K u v)
    {v₀ : V u.1} (hu : u.2 = SimpleGraph.MetricGraph.vertIncl v₀) :
    ∃ (n : ℕ) (v_end : V v.1),
      @StrongQuasiTreeOfSpaces.WalkChain.cost ι (fun i ↦ SimpleGraph.MetricGraph (Γ i))
        (fun i ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ i)) D π K (L_nat : ℝ) u v w =
        (n : ℝ) + @Dist.dist _ (SimpleGraph.MetricGraph.metricSpace (hconnΓ v.1)).toDist
          (SimpleGraph.MetricGraph.vertIncl v_end) v.2 := by
  let _ : ∀ i, MetricSpace (SimpleGraph.MetricGraph (Γ i)) :=
    fun i ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ i)
  induction w with
  | single p q =>
    refine ⟨0, v₀, ?_⟩
    simp only [StrongQuasiTreeOfSpaces.WalkChain.cost_single, Nat.cast_zero, zero_add]
    exact congrArg (fun x ↦ dist x q) hu
  | @step i j p a ha hadj b hb v rest ih =>
    obtain ⟨v_a, hva⟩ := hπ_vert ha
    obtain ⟨v_b, hvb⟩ := hπ_vert hb
    obtain ⟨n', v_end, hrest⟩ := ih (v₀ := v_b) hvb
    refine ⟨(Γ i).dist v₀ v_a + L_nat + n', v_end, ?_⟩
    dsimp only at hu
    have hd : dist p a = ((Γ i).dist v₀ v_a : ℝ) := by
      rw [hu, hva]; exact SimpleGraph.MetricGraph.dist_vertIncl (hconnΓ i) v₀ v_a
    simp only [StrongQuasiTreeOfSpaces.WalkChain.cost_step, hd, hrest, Nat.cast_add]
    ring

private lemma exists_min_sWalkChain_of_metricGraph {ι : Type*} {V : ι → Type*}
    {Γ : ∀ i, SimpleGraph (V i)} (hconnΓ : ∀ i, (Γ i).Connected) {D : ι → ι → ι → ℝ}
    {π : ∀ i, ι → Set (SimpleGraph.MetricGraph (Γ i))}
    (hπ_ne : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hπ_vert : ∀ ⦃i j : ι⦄ ⦃p : SimpleGraph.MetricGraph (Γ i)⦄,
      p ∈ π i j → ∃ v : V i, p = SimpleGraph.MetricGraph.vertIncl v)
    {K : ℝ} (hconn : (strongProjectionGraph D K).Connected)
    {L_nat : ℕ} (i j : ι) (p : SimpleGraph.MetricGraph (Γ i))
    (q : SimpleGraph.MetricGraph (Γ j)) :
    ∃ w : StrongQuasiTreeOfSpaces.WalkChain D π K ⟨i, p⟩ ⟨j, q⟩,
      @StrongQuasiTreeOfSpaces.WalkChain.cost ι (fun k ↦ SimpleGraph.MetricGraph (Γ k))
        (fun k ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ k)) D π K (L_nat : ℝ) _ _ w =
        @Dist.dist _ (@instDistStrongQuasiTreeOfSpaces ι (fun k ↦ SimpleGraph.MetricGraph (Γ k))
          (fun k ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ k)) D π K (L_nat : ℝ))
          (StrongQuasiTreeOfSpaces.pieceIncl D π K (L_nat : ℝ) i p)
          (StrongQuasiTreeOfSpaces.pieceIncl D π K (L_nat : ℝ) j q) := by
  classical
  let _ : ∀ k, MetricSpace (SimpleGraph.MetricGraph (Γ k)) :=
    fun k ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ k)
  let d : ℝ := dist (StrongQuasiTreeOfSpaces.pieceIncl D π K (L_nat : ℝ) i p)
    (StrongQuasiTreeOfSpaces.pieceIncl D π K (L_nat : ℝ) j q)
  obtain ⟨u₀, u₁, tp, _, hdp⟩ := SimpleGraph.MetricGraph.exists_anchor_vertDist (hconnΓ i) p
  obtain ⟨w₀, w₁, tq, _, hdq⟩ := SimpleGraph.MetricGraph.exists_anchor_vertDist (hconnΓ j) q
  let d₀ : ℝ := if h : i = j then dist (h ▸ p) q else 0
  let C : Finset ℝ := {d₀, tp + tq, tp + (1 - tq), (1 - tp) + tq, (1 - tp) + (1 - tq)}
  let T : Set ℝ := {r : ℝ | ∃ w : StrongQuasiTreeOfSpaces.WalkChain D π K ⟨i, p⟩ ⟨j, q⟩,
    w.cost (L_nat : ℝ) = r}
  exact sMem_of_subset_finite_nat_shifts (T := T) (C := C)
    (fun r ⟨w, hr⟩ ↦
      hr ▸ StrongQuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost (Nat.cast_nonneg _) w)
    (fun ε hε ↦ by
      obtain ⟨w, hw⟩ := StrongQuasiTreeOfSpaces.exists_walkChain_cost_lt hπ_ne hconn
        (show d < d + ε by linarith)
      exact ⟨w.cost (L_nat : ℝ), ⟨w, rfl⟩, hw⟩)
    fun r ⟨w, hr⟩ ↦ by
      subst hr
      cases w with
      | single p' q' => refine ⟨d₀, by simp [C], 0, ?_⟩; simp [d₀]
      | @step _ j' _ a ha hadj b hb _ rest =>
        obtain ⟨v_a, hva⟩ := hπ_vert ha
        obtain ⟨v_b, hvb⟩ := hπ_vert hb
        obtain ⟨n, v_end, hrest⟩ :=
          sWalkChain_cost_from_vert hconnΓ hπ_vert (L_nat := L_nat) rest hvb
        let w' : StrongQuasiTreeOfSpaces.WalkChain D π K ⟨i, p⟩ ⟨j, q⟩ :=
          StrongQuasiTreeOfSpaces.WalkChain.step
            (X := fun k ↦ SimpleGraph.MetricGraph (Γ k)) p ha hadj hb rest
        have hcost : w'.cost (L_nat : ℝ) =
            dist p (SimpleGraph.MetricGraph.vertIncl v_a) + ((L_nat + n : ℕ) : ℝ) +
            dist q (SimpleGraph.MetricGraph.vertIncl v_end) := by
          simp only [w', StrongQuasiTreeOfSpaces.WalkChain.cost_step, hrest, hva, Nat.cast_add,
            dist_comm q (SimpleGraph.MetricGraph.vertIncl v_end)]
          ring
        change ∃ c ∈ C, ∃ m : ℕ, w'.cost (L_nat : ℝ) = c + (m : ℝ)
        rw [hcost, hdp v_a, hdq v_end]
        rcases min_choice (tp + ((Γ i).dist u₀ v_a : ℝ))
            ((1 - tp) + ((Γ i).dist u₁ v_a : ℝ)) with hp' | hp' <;>
          rcases min_choice (tq + ((Γ j).dist w₀ v_end : ℝ))
            ((1 - tq) + ((Γ j).dist w₁ v_end : ℝ)) with hq' | hq' <;>
          rw [hp', hq']
        · refine ⟨tp + tq, by simp [C],
            (Γ i).dist u₀ v_a + (L_nat + n) + (Γ j).dist w₀ v_end, ?_⟩; push_cast; ring
        · refine ⟨tp + (1 - tq), by simp [C],
            (Γ i).dist u₀ v_a + (L_nat + n) + (Γ j).dist w₁ v_end, ?_⟩; push_cast; ring
        · refine ⟨(1 - tp) + tq, by simp [C],
            (Γ i).dist u₁ v_a + (L_nat + n) + (Γ j).dist w₀ v_end, ?_⟩; push_cast; ring
        · refine ⟨(1 - tp) + (1 - tq), by simp [C],
            (Γ i).dist u₁ v_a + (L_nat + n) + (Γ j).dist w₁ v_end, ?_⟩; push_cast; ring

private lemma exists_geodesic_of_min_sWalkChain {ι : Type*} {V : ι → Type*}
    {Γ : ∀ i, SimpleGraph (V i)} (hconnΓ : ∀ i, (Γ i).Connected) {D : ι → ι → ι → ℝ}
    {π : ∀ i, ι → Set (SimpleGraph.MetricGraph (Γ i))}
    (hπ_ne : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    {K : ℝ} (hconn : (strongProjectionGraph D K).Connected)
    {L : ℝ} (hL : 0 < L) {u v : Σ i, SimpleGraph.MetricGraph (Γ i)}
    (w : StrongQuasiTreeOfSpaces.WalkChain D π K u v)
    (hw : @StrongQuasiTreeOfSpaces.WalkChain.cost ι (fun i ↦ SimpleGraph.MetricGraph (Γ i))
        (fun i ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ i)) D π K L u v w =
      @Dist.dist _ (@instDistStrongQuasiTreeOfSpaces ι (fun i ↦ SimpleGraph.MetricGraph (Γ i))
        (fun i ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ i)) D π K L)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L u.1 u.2)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L v.1 v.2)) :
    ∃ γ : ℝ → StrongQuasiTreeOfSpaces D π K L,
      @TauCeti.IsGeodesicSegment _
        (@StrongQuasiTreeOfSpaces.metricSpace ι (fun i ↦ SimpleGraph.MetricGraph (Γ i))
          (fun i ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ i)) D π hπ_ne K hconn L
          hL).toPseudoMetricSpace
        γ (StrongQuasiTreeOfSpaces.pieceIncl D π K L u.1 u.2)
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L v.1 v.2) := by
  let _ : ∀ k, MetricSpace (SimpleGraph.MetricGraph (Γ k)) :=
    fun k ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ k)
  let _ : MetricSpace (StrongQuasiTreeOfSpaces D π K L) :=
    StrongQuasiTreeOfSpaces.metricSpace hπ_ne hconn hL
  induction w with
  | @single i p q =>
    dsimp only at hw ⊢
    obtain ⟨γ, hγ⟩ :=
      (SimpleGraph.MetricGraph.isGeodesicSpace (hconnΓ i)).exists_isGeodesicSegment p q
    exact ⟨_, isGeodesicSegment_comp_of_dist_le_of_dist_eq
      (fun a b ↦ StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K) hL.le i a b)
      hγ hw.symm⟩
  | @step i j p a ha hadj b hb v rest ih =>
    dsimp only at hw ⊢
    let z₀ := StrongQuasiTreeOfSpaces.pieceIncl D π K L i p
    let z₁ := StrongQuasiTreeOfSpaces.pieceIncl D π K L i a
    let z₂ := StrongQuasiTreeOfSpaces.pieceIncl D π K L j b
    let z₃ := StrongQuasiTreeOfSpaces.pieceIncl D π K L v.1 v.2
    have h01 : dist z₀ z₁ ≤ dist p a :=
      StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K) hL.le i p a
    have h12 : dist z₁ z₂ = L :=
      StrongQuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj (D := D) (π := π) (K := K) hL.le hadj ha hb
    have h23 : dist z₂ z₃ ≤ rest.cost L :=
      StrongQuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost hL.le rest
    have htri4 : dist z₀ z₃ ≤ dist z₀ z₁ + dist z₁ z₂ + dist z₂ z₃ := dist_triangle4 z₀ z₁ z₂ z₃
    have hsum : dist z₀ z₃ = dist p a + L + rest.cost L := hw.symm
    have heq01 : dist z₀ z₁ = dist p a := by linarith
    have heq23 : rest.cost L = dist z₂ z₃ := by linarith
    have hcol02 : dist z₀ z₂ = dist z₀ z₁ + dist z₁ z₂ :=
      le_antisymm (dist_triangle z₀ z₁ z₂) (by linarith [dist_triangle z₀ z₂ z₃])
    have hcol03 : dist z₀ z₃ = dist z₀ z₂ + dist z₂ z₃ := by linarith
    obtain ⟨γ_in, hγ_in⟩ :=
      (SimpleGraph.MetricGraph.isGeodesicSpace (hconnΓ i)).exists_isGeodesicSegment p a
    have hγ₀₁ : TauCeti.IsGeodesicSegment
        (StrongQuasiTreeOfSpaces.pieceIncl D π K L i ∘ γ_in) z₀ z₁ :=
      isGeodesicSegment_comp_of_dist_le_of_dist_eq
        (fun x y ↦ StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K) hL.le i x y)
        hγ_in heq01
    have hγ₁₂ : TauCeti.IsGeodesicSegment
        (StrongQuasiTreeOfSpaces.edgeCurve L hadj ha hb) z₁ z₂ :=
      StrongQuasiTreeOfSpaces.isGeodesicSegment_edgeCurve hπ_ne hconn hL hadj ha hb
    obtain ⟨γ₂₃, hγ₂₃⟩ := ih heq23
    obtain ⟨γ₀₂, hγ₀₂⟩ := exists_isGeodesicSegment_of_dist_eq_add hγ₀₁ hγ₁₂ hcol02
    exact exists_isGeodesicSegment_of_dist_eq_add hγ₀₂ hγ₂₃ hcol03

/-- Every `Metric.StrongQuasiTreeOfSpaces D π K (L_nat : ℝ)` (`0 < L_nat`) whose pieces are
connected unit-edge metric graphs and whose projections land in vertices is a geodesic space. -/
theorem StrongQuasiTreeOfSpaces.isGeodesicSpace_of_metricGraph {ι : Type*} {V : ι → Type*}
    {Γ : ∀ i, SimpleGraph (V i)} (hconnΓ : ∀ i, (Γ i).Connected) {D : ι → ι → ι → ℝ}
    {π : ∀ i, ι → Set (SimpleGraph.MetricGraph (Γ i))}
    (hπ_ne : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hπ_vert : ∀ ⦃i j : ι⦄ ⦃p : SimpleGraph.MetricGraph (Γ i)⦄,
      p ∈ π i j → ∃ v : V i, p = SimpleGraph.MetricGraph.vertIncl v)
    {K : ℝ} (hconn : (strongProjectionGraph D K).Connected)
    {L_nat : ℕ} (hL_pos : 0 < L_nat) :
    @TauCeti.IsGeodesicSpace (StrongQuasiTreeOfSpaces D π K (L_nat : ℝ))
      (@StrongQuasiTreeOfSpaces.metricSpace ι (fun k ↦ SimpleGraph.MetricGraph (Γ k))
        (fun k ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ k)) D π hπ_ne K hconn (L_nat : ℝ)
        (Nat.cast_pos.mpr hL_pos)).toPseudoMetricSpace := by
  let _ : ∀ k, MetricSpace (SimpleGraph.MetricGraph (Γ k)) :=
    fun k ↦ SimpleGraph.MetricGraph.metricSpace (hconnΓ k)
  have hL : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr hL_pos
  let _ : MetricSpace (StrongQuasiTreeOfSpaces D π K (L_nat : ℝ)) :=
    StrongQuasiTreeOfSpaces.metricSpace hπ_ne hconn hL
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  rcases StrongQuasiTreeOfSpaces.exists_sameEdge_or_anchor_dist_eq hπ_ne hconn hL z₁ z₂ with
    ⟨i, j, hadj, p, hp, q, hq, s, t, hs, ht, rfl, rfl⟩ |
    ⟨i₁, p₁, i₂, p₂, γ₁, γ₂, hγ₁, hγ₂, hdist⟩
  · exact ⟨_, (StrongQuasiTreeOfSpaces.isGeodesicSegment_edgeCurve hπ_ne hconn hL
      hadj hp hq).comp_lineMap hs ht⟩
  · obtain ⟨w, hw⟩ := exists_min_sWalkChain_of_metricGraph hconnΓ hπ_ne hπ_vert hconn
      (L_nat := L_nat) i₁ i₂ p₁ p₂
    obtain ⟨γm, hγm⟩ := exists_geodesic_of_min_sWalkChain hconnΓ hπ_ne hconn hL w hw
    have hcol1 : dist z₁ (StrongQuasiTreeOfSpaces.pieceIncl D π K (L_nat : ℝ) i₂ p₂) =
        dist z₁ (StrongQuasiTreeOfSpaces.pieceIncl D π K (L_nat : ℝ) i₁ p₁) +
        dist (StrongQuasiTreeOfSpaces.pieceIncl D π K (L_nat : ℝ) i₁ p₁)
          (StrongQuasiTreeOfSpaces.pieceIncl D π K (L_nat : ℝ) i₂ p₂) :=
      le_antisymm (dist_triangle _ _ _) (by
        linarith [dist_triangle z₁
          (StrongQuasiTreeOfSpaces.pieceIncl D π K (L_nat : ℝ) i₂ p₂) z₂])
    obtain ⟨γ₁₂, hγ₁₂⟩ := exists_isGeodesicSegment_of_dist_eq_add hγ₁ hγm hcol1
    exact exists_isGeodesicSegment_of_dist_eq_add hγ₁₂ hγ₂ (by linarith)

end StrongGeodesic

end Metric
