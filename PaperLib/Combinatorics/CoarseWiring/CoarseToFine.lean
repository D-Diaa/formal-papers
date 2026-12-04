module

public import PaperLib.Combinatorics.CoarseWiring.FineToCoarse
public import PaperLib.Combinatorics.CoarseWiring.EquivariantEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coarse-to-Fine Transfer for Bounded-Degree Graph Wirings

This module establishes the coarse-to-fine half of the quantitative bridge between coarse
$k$-wirings of bounded-degree graphs and $\varepsilon$-thick topological embeddings into
Riemannian coverings of compact manifolds of dimension $n \ge 3$:

1. **Regular-map wiring transfer**: transferring coarse $k$-wirings along a $\kappa$-regular
   graph map with controlled volume and diameter.
2. **Coarse-to-fine transfer (`TauCeti.Manifold.exists_isThickEmbedding_of_isCoarse`)**: every
   coarse $k$-wiring of a finite bounded-degree graph into a bounded-degree connected graph
   quasi-isometric to $M$ induces an $\varepsilon$-thick topological embedding into $M$ with
   linearly controlled diameter and volume.

## Main declarations

- `TauCeti.Manifold.exists_isThickEmbedding_of_isCoarse`.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Set
open SimpleGraph (TopRealization)
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace TauCeti.Manifold

open PaperLib.Manifold (IsRiemannianGaloisCovering)

/-! ### 4. Coarse-to-Fine Transfer (`thm:cw-coarse-to-fine`) -/

section CoarseToFine

private lemma wiring_real_dist_le_diam {V W : Type*} {Γ : SimpleGraph V} {Y : SimpleGraph W}
    [Finite V] (hY : Y.Connected) (f : SimpleGraph.Wiring Γ Y) {x y : W}
    (hx : x ∈ f.imageVerts) (hy : y ∈ f.imageVerts) : (Y.dist x y : ℝ) ≤ f.diam := by
  classical
  have hfin := f.imageVerts_finite
  let S := hfin.toFinset; let M := S.sup fun a ↦ S.sup fun b ↦ Y.dist a b
  have htop : (⨆ a ∈ f.imageVerts, ⨆ b ∈ f.imageVerts, (Y.edist a b : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦ by
      rw [← (hY a b).coe_dist_eq_edist, ENat.toENNReal_coe]
      exact Nat.cast_le.mpr ((Finset.le_sup (f := fun z ↦ Y.dist a z)
        (hfin.mem_toFinset.mpr hb)).trans
        (Finset.le_sup (f := fun z ↦ S.sup fun w ↦ Y.dist z w) (hfin.mem_toFinset.mpr ha))))
  have hsup : (Y.edist x y : ℝ≥0∞) ≤
      ⨆ a ∈ f.imageVerts, ⨆ b ∈ f.imageVerts, (Y.edist a b : ℝ≥0∞) :=
    le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
  have htr := ENNReal.toReal_mono htop hsup
  rwa [← (hY x y).coe_dist_eq_edist, ENat.toENNReal_coe, ENNReal.toReal_natCast] at htr

private lemma encard_biUnion_finset_le' {α β : Type*} (t : Finset α) (f : α → Set β) :
    (⋃ x ∈ (t : Set α), f x).encard ≤ ∑ x ∈ t, (f x).encard := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hxt]
    exact (Set.encard_union_le _ _).trans (add_le_add_right ih _)

private lemma encard_biUnion_le_mul' {α β : Type*} {s : Set α} {f : α → Set β} {a b : ℕ}
    (hs : s.encard ≤ a) (hf : ∀ x ∈ s, (f x).encard ≤ b) :
    (⋃ x ∈ s, f x).encard ≤ (a * b : ℕ) := by
  have hfin : s.Finite := Set.finite_of_encard_le_coe hs
  calc (⋃ x ∈ s, f x).encard = (⋃ x ∈ (hfin.toFinset : Set α), f x).encard := by simp
    _ ≤ ∑ x ∈ hfin.toFinset, (f x).encard := encard_biUnion_finset_le' hfin.toFinset f
    _ ≤ ∑ _x ∈ hfin.toFinset, (b : ℕ∞) := Finset.sum_le_sum fun x hx ↦ hf x (by simpa using hx)
    _ = s.encard * b := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
    _ ≤ (a : ℕ∞) * b := mul_le_mul_left hs b
    _ = ((a * b : ℕ) : ℕ∞) := by norm_cast

private noncomputable def buildRegWiring {U V W : Type*} {Γ : SimpleGraph U}
    {X : SimpleGraph V} {Y : SimpleGraph W} {κ : ℝ} {r : V → W}
    (hr : SimpleGraph.IsRegularGraphMap κ X Y r) (ι : U → V)
    (hι : ∀ a b : U, Γ.Adj a b → X.Adj (ι a) (ι b)) : SimpleGraph.Wiring Γ Y where
  vertexMap u := r (ι u)
  edgeWalk e := Classical.choose (SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top
    (ENat.natCast_ne_top _) (hr.2.1 _ _ (hι _ _ (SimpleGraph.edgeFst_adj_edgeSnd _ e)))))

private lemma buildRegWiring_walk_len {U V W : Type*} {Γ : SimpleGraph U}
    {X : SimpleGraph V} {Y : SimpleGraph W} {κ : ℝ} {r : V → W}
    (hr : SimpleGraph.IsRegularGraphMap κ X Y r) (ι : U → V)
    (hι : ∀ a b : U, Γ.Adj a b → X.Adj (ι a) (ι b)) (e : Γ.edgeSet) :
    ((buildRegWiring hr ι hι).edgeWalk e).length ≤ ⌊2 * κ⌋₊ := by
  have hed := hr.2.1 _ _ (hι _ _ (SimpleGraph.edgeFst_adj_edgeSnd _ e))
  have hs := Classical.choose_spec (SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed))
  exact Nat.cast_le.mp (hs.symm ▸ hed)

private lemma buildRegWiring_isCoarse {U V W : Type*} {Γ : SimpleGraph U}
    {X : SimpleGraph V} {Y : SimpleGraph W} {Δ : ℕ} {κ : ℝ}
    (hX : X.HasMaxDegreeLE Δ) (hY : Y.HasMaxDegreeLE Δ) (hΔ : 0 < Δ)
    {r : V → W} (hr : SimpleGraph.IsRegularGraphMap κ X Y r)
    (ι : U → V) (hι_inj : Function.Injective ι) (hι : ∀ a b : U, Γ.Adj a b → X.Adj (ι a) (ι b)) :
    (buildRegWiring hr ι hι).IsCoarse (max 1 ((Δ + 1) ^ ⌊2 * κ⌋₊ * (⌊κ⌋₊ * (Δ + 1)) * Δ)) := by
  let L := ⌊2 * κ⌋₊; let k_v := ⌊κ⌋₊ * (Δ + 1)
  have hfib : ∀ y : W, (ι ⁻¹' (r ⁻¹' {y})).encard ≤ k_v := fun y ↦ by
    obtain ⟨S, hS, hcov⟩ := hr.2.2 y
    have hsub1 : ι '' (ι ⁻¹' (r ⁻¹' {y})) ⊆ ⋃ u ∈ (S : Set V), {v : V | X.edist u v ≤ 1} := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨w, hwS, _⟩ := hcov (ι u) (by have hy : r (ι u) = y := hu; simp [hy])
      exact Set.mem_biUnion hwS (by change X.edist w (ι u) ≤ 1; rwa [SimpleGraph.edist_comm])
    have hS_enc : (S : Set V).encard ≤ ⌊κ⌋₊ := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr (Nat.le_floor hS)
    exact (hι_inj.encard_image _).symm.trans_le ((Set.encard_le_encard hsub1).trans
      (encard_biUnion_le_mul' (b := Δ + 1) hS_enc fun u _ ↦
        (hX.ball_encard_le u 1).trans_eq (by simp)))
  refine ⟨fun y ↦ (hfib y).trans (Nat.cast_le.mpr (((Nat.le_mul_of_pos_left k_v
      (Nat.one_le_pow _ _ (by omega))).trans (Nat.le_mul_of_pos_right _ hΔ)).trans
      (le_max_right _ _))), fun e' ↦ ?_⟩
  induction e' using Sym2.ind with
  | _ a b =>
    let E_at : U → Set Γ.edgeSet := fun u ↦ {e : Γ.edgeSet | SimpleGraph.edgeFst _ e = u}
    have hEat : ∀ u : U, (E_at u).encard ≤ Δ := fun u ↦ by
      have hinj : ∀ e₁ ∈ E_at u, ∀ e₂ ∈ E_at u,
          SimpleGraph.edgeSnd _ e₁ = SimpleGraph.edgeSnd _ e₂ → e₁ = e₂ :=
        fun e₁ he₁ e₂ he₂ hs ↦ Subtype.ext (by
          rw [← SimpleGraph.mk_edgeFst_edgeSnd _ e₁, ← SimpleGraph.mk_edgeFst_edgeSnd _ e₂,
            he₁, he₂, hs])
      have hsub : SimpleGraph.edgeSnd _ '' E_at u ⊆ Γ.neighborSet u := by
        rintro _ ⟨e, he, rfl⟩; exact he ▸ SimpleGraph.edgeFst_adj_edgeSnd _ e
      have hΓu : (Γ.neighborSet u).encard ≤ Δ :=
        (hι_inj.encard_image _).symm.trans_le ((Set.encard_le_encard (t := X.neighborSet (ι u))
          (by rintro _ ⟨w, hw, rfl⟩; exact hι u w hw)).trans (hX _))
      exact (Set.InjOn.encard_image hinj).symm.trans_le ((Set.encard_le_encard hsub).trans hΓu)
    have hsub : {e : Γ.edgeSet | s(a, b) ∈ ((buildRegWiring hr ι hι).edgeWalk e).edges} ⊆
        ⋃ y ∈ {y : W | Y.edist a y ≤ L}, ⋃ u ∈ (ι ⁻¹' (r ⁻¹' {y})), E_at u := fun e he ↦ by
      obtain ⟨q₁, _, hq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp
        (((buildRegWiring hr ι hι).edgeWalk e).fst_mem_support_of_mem_edges he)
      have hlen : q₁.length ≤ L := by
        have hl := congrArg SimpleGraph.Walk.length hq; rw [SimpleGraph.Walk.length_append] at hl
        have hle := buildRegWiring_walk_len hr ι hι e; omega
      refine Set.mem_biUnion ?_ (Set.mem_biUnion rfl rfl)
      change Y.edist a (r (ι (SimpleGraph.edgeFst _ e))) ≤ L
      rw [SimpleGraph.edist_comm]; exact q₁.edist_le.trans (Nat.cast_le.mpr hlen)
    have hbd := (Set.encard_le_encard hsub).trans (encard_biUnion_le_mul' (hY.ball_encard_le a L)
      fun y _ ↦ encard_biUnion_le_mul' (hfib y) fun u _ ↦ hEat u)
    rw [← Nat.mul_assoc] at hbd; exact hbd.trans (Nat.cast_le.mpr (le_max_right _ _))

private lemma walk_interior_ncard_le' {W : Type*} {Y : SimpleGraph W} {κ : ℝ} (hκ : 1 ≤ κ)
    {u v : W} (p : Y.Walk u v) (hp : p.length ≤ ⌊2 * κ⌋₊) :
    ({w : W | w ∈ p.support ∧ w ≠ u ∧ w ≠ v}.ncard : ℝ) ≤ 2 * κ - 1 := by
  classical
  cases p with
  | nil => simp; linarith
  | cons hadj q =>
    have hdrop : {w : W | w ∈ (SimpleGraph.Walk.cons hadj q).support ∧ w ≠ u ∧ w ≠ v} ⊆
        (q.support.dropLast.toFinset : Set W) := by
      rintro w ⟨hs, hne1, hne2⟩; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hs
      have hdeq := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil q)).symm
      rw [SimpleGraph.Walk.getLast_support q] at hdeq
      rw [hdeq, List.mem_append, List.mem_singleton] at hs
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr ((hs.resolve_left hne1).resolve_right hne2))
    have hnc : {w : W | w ∈ (SimpleGraph.Walk.cons hadj q).support ∧ w ≠ u ∧ w ≠ v}.ncard ≤
        q.support.dropLast.length := (Set.ncard_le_ncard hdrop (Finset.finite_toSet _)).trans
      (by rw [Set.ncard_coe_finset]; exact List.toFinset_card_le _)
    have hqlen : q.support.dropLast.length = q.length := by
      rw [List.length_dropLast, q.length_support, Nat.add_sub_cancel]
    have h1 : {w : W | w ∈ (SimpleGraph.Walk.cons hadj q).support ∧ w ≠ u ∧ w ≠ v}.ncard + 1 ≤
        ⌊2 * κ⌋₊ := by rw [SimpleGraph.Walk.length_cons] at hp; omega
    have h2 : ({w : W | w ∈ (SimpleGraph.Walk.cons hadj q).support ∧ w ≠ u ∧ w ≠ v}.ncard : ℝ) +
        1 ≤ ⌊2 * κ⌋₊ := by exact_mod_cast h1
    linarith [Nat.floor_le (by linarith : 0 ≤ 2 * κ)]

private lemma buildRegWiring_volume_le {U V W : Type*} {Γ : SimpleGraph U} [Finite U]
    {X : SimpleGraph V} {Y : SimpleGraph W} {Δ : ℕ} {κ : ℝ}
    (hΓ : Γ.HasMaxDegreeLE Δ) (hΔ : 0 < Δ) {r : V → W}
    (hr : SimpleGraph.IsRegularGraphMap κ X Y r) (ι : U → V)
    (hι : ∀ a b : U, Γ.Adj a b → X.Adj (ι a) (ι b)) :
    ((buildRegWiring hr ι hι).volume : ℝ) ≤ (κ + 1 / 2) * Δ * Nat.card U := by
  classical
  let f := buildRegWiring hr ι hι; have hκpos := hr.1
  by_cases hU : IsEmpty U
  · have hv : f.imageVerts = ∅ := by
      ext w; simp only [SimpleGraph.Wiring.mem_imageVerts_iff, Set.mem_empty_iff_false, iff_false,
        not_or]
      exact ⟨fun ⟨u, _⟩ ↦ isEmptyElim u, fun ⟨e, _⟩ ↦ isEmptyElim (SimpleGraph.edgeFst _ e)⟩
    rw [SimpleGraph.Wiring.volume_def, hv, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · obtain ⟨u₀⟩ := not_isEmpty_iff.mp hU
    have hκ1 : 1 ≤ κ := by
      obtain ⟨S, hS, hcov⟩ := hr.2.2 (r (ι u₀)); obtain ⟨v, hvS, _⟩ := hcov (ι u₀) (by simp)
      exact (by exact_mod_cast Finset.card_pos.mpr ⟨v, hvS⟩ : (1 : ℝ) ≤ S.card).trans hS
    let interior : Γ.edgeSet → Set W := fun e ↦
      {w | w ∈ (f.edgeWalk e).support ∧
        w ≠ f.vertexMap (SimpleGraph.edgeFst _ e) ∧ w ≠ f.vertexMap (SimpleGraph.edgeSnd _ e)}
    have hint : ∀ e : Γ.edgeSet, ((interior e).ncard : ℝ) ≤ 2 * κ - 1 := fun e ↦
      walk_interior_ncard_le' hκ1 (f.edgeWalk e) (buildRegWiring_walk_len hr ι hι e)
    have hsub : f.imageVerts ⊆ Set.range f.vertexMap ∪ ⋃ e : Γ.edgeSet, interior e := fun w hw ↦ by
      rcases SimpleGraph.Wiring.mem_imageVerts_iff.mp hw with ⟨u, rfl⟩ | ⟨e, he⟩
      · exact Or.inl ⟨u, rfl⟩
      · by_cases h1 : w = f.vertexMap (SimpleGraph.edgeFst _ e); · exact Or.inl ⟨_, h1.symm⟩
        · by_cases h2 : w = f.vertexMap (SimpleGraph.edgeSnd _ e); · exact Or.inl ⟨_, h2.symm⟩
          · exact Or.inr (Set.mem_iUnion.mpr ⟨e, he, h1, h2⟩)
    have : Fintype U := Fintype.ofFinite U; have : DecidableRel Γ.Adj := Classical.decRel _
    have hfi : ∀ e : Γ.edgeSet, (interior e).Finite :=
      fun e ↦ (f.edgeWalk e).support.finite_toSet.subset fun _ h ↦ h.1
    have hfinU : (⋃ e : Γ.edgeSet, interior e).Finite := Set.finite_iUnion hfi
    have hvol : f.volume ≤ Nat.card U + ∑ e : Γ.edgeSet, (interior e).ncard := by
      have h1 := (Set.ncard_le_ncard hsub ((Set.finite_range _).union hfinU)).trans
        (Set.ncard_union_le _ _)
      have h3 : (⋃ e : Γ.edgeSet, interior e).ncard ≤ ∑ e : Γ.edgeSet, (interior e).ncard := by
        rw [← ENat.natCast_le_natCast, hfinU.cast_ncard_eq, Nat.cast_sum]
        simp_rw [(hfi _).cast_ncard_eq]
        rw [show (⋃ e : Γ.edgeSet, interior e) =
          ⋃ e ∈ ((Finset.univ : Finset Γ.edgeSet) : Set Γ.edgeSet), interior e by simp]
        exact encard_biUnion_finset_le' Finset.univ interior
      have hrg : (Set.range f.vertexMap).ncard ≤ Nat.card U := by
        rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp)
      rw [SimpleGraph.Wiring.volume_def]; omega
    have hE : (Fintype.card Γ.edgeSet : ℝ) ≤ (Δ : ℝ) * Nat.card U / 2 := by
      have hc : Fintype.card Γ.edgeSet = Γ.edgeFinset.card := (Fintype.card_congr
        ⟨fun e : Γ.edgeSet ↦ (⟨e.1, Γ.mem_edgeFinset.mpr e.2⟩ : Γ.edgeFinset),
          fun e ↦ ⟨e.1, Γ.mem_edgeFinset.mp e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
        (Fintype.card_coe Γ.edgeFinset)
      have h2m : (2 : ℝ) * Fintype.card Γ.edgeSet ≤ (Δ : ℝ) * Nat.card U := by
        rw [hc]; exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using
          hΓ.two_mul_card_edgeFinset_le : 2 * Γ.edgeFinset.card ≤ Δ * Nat.card U)
      linarith
    have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    calc (f.volume : ℝ) ≤ (Nat.card U : ℝ) + ∑ e : Γ.edgeSet, ((interior e).ncard : ℝ) := by
          exact_mod_cast hvol
      _ ≤ (Nat.card U : ℝ) + ∑ _e : Γ.edgeSet, (2 * κ - 1) :=
          add_le_add_right (Finset.sum_le_sum fun e _ ↦ hint e) _
      _ = (Nat.card U : ℝ) + (Fintype.card Γ.edgeSet : ℝ) * (2 * κ - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Nat.card U : ℝ) + ((Δ : ℝ) * Nat.card U / 2) * (2 * κ - 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hE (by linarith))
      _ ≤ (κ + 1 / 2) * Δ * Nat.card U := (mul_le_mul_of_nonneg_right
          (by linarith : 1 + κ * Δ - Δ / 2 ≤ (κ + 1 / 2) * Δ) (Nat.cast_nonneg _)).trans_eq'
          (by ring)

private lemma regular_wiring_transfer {V₁ W₁ : Type*} {Δ k₀ : ℕ} {κ : ℝ}
    {X : SimpleGraph V₁} {Y : SimpleGraph W₁} (hX : X.HasMaxDegreeLE Δ) (hY : Y.HasMaxDegreeLE Δ)
    (hΔ : 0 < Δ) (hXconn : X.Connected) (hYconn : Y.Connected) {r : V₁ → W₁}
    (hr : SimpleGraph.IsRegularGraphMap κ X Y r) :
    ∃ l : ℕ, 0 < l ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : Type*} (Γ : SimpleGraph U) [Finite U] (f : SimpleGraph.Wiring Γ X), f.IsCoarse k₀ →
        ∃ g : SimpleGraph.Wiring Γ Y, g.IsCoarse l ∧
          (g.volume : ℝ) ≤ (κ + 1 / 2) * Δ * f.volume ∧ g.diam ≤ C * f.diam + C := by
  let k_reg := max 1 ((Δ + 1) ^ ⌊2 * κ⌋₊ * (⌊κ⌋₊ * (Δ + 1)) * Δ)
  let C : ℝ := max (2 * (⌊2 * κ⌋₊ : ℝ)) 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max 1 k₀ * k_reg, Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)), C, hCpos, fun {U} Γ _ f hf ↦ ?_⟩
  let H := f.imageSubgraph
  let hι : ∀ a b : H.verts, H.coe.Adj a b → X.Adj a.1 b.1 := fun _ _ e ↦ H.adj_sub e
  let h := buildRegWiring hr (Subtype.val : H.verts → V₁) hι
  have hh_c := buildRegWiring_isCoarse hX hY hΔ hr Subtype.val Subtype.val_injective hι
  have : Finite H.verts := f.imageVerts_finite.to_subtype
  have hh_vol : (h.volume : ℝ) ≤ (κ + 1 / 2) * Δ * f.volume := by
    have hc : Nat.card H.verts = f.volume := by
      rw [SimpleGraph.Wiring.volume_def, Set.ncard_def]; rfl
    exact hc ▸ buildRegWiring_volume_le (hX.subgraph H) hΔ hr Subtype.val hι
  let g := f.comp h
  have hg_vol : (g.volume : ℝ) ≤ (κ + 1 / 2) * Δ * f.volume :=
    (Nat.cast_le.mpr (Set.ncard_le_ncard (f.comp_imageVerts_subset h)
      h.imageVerts_finite)).trans hh_vol
  have hnear : ∀ y ∈ g.imageVerts, ∃ x ∈ f.imageVerts, Y.dist y (r x) ≤ ⌊2 * κ⌋₊ := fun y hy ↦ by
    rcases SimpleGraph.Wiring.mem_imageVerts_iff.mp (f.comp_imageVerts_subset h hy) with
      ⟨u, rfl⟩ | ⟨e, he⟩
    · exact ⟨u.1, u.2, by dsimp only [h, buildRegWiring]; simp⟩
    · obtain ⟨q₁, _, hq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp he
      have hq₁ : q₁.length ≤ ⌊2 * κ⌋₊ := by
        have hl := congrArg SimpleGraph.Walk.length hq; rw [SimpleGraph.Walk.length_append] at hl
        dsimp only [h] at hl
        have hle := buildRegWiring_walk_len hr (Subtype.val : H.verts → V₁) hι e; omega
      exact ⟨(SimpleGraph.edgeFst _ e).1, (SimpleGraph.edgeFst _ e).2,
        by rw [SimpleGraph.dist_comm]; exact (SimpleGraph.dist_le q₁).trans hq₁⟩
  have hdist_map : ∀ x₁ x₂ : V₁, Y.dist (r x₁) (r x₂) ≤ ⌊2 * κ⌋₊ * X.dist x₁ x₂ := fun x₁ x₂ ↦ by
    obtain ⟨p, hp⟩ := hXconn.exists_walk_length_eq_dist x₁ x₂
    have aux : ∀ {a b : V₁} (q : X.Walk a b), Y.dist (r a) (r b) ≤ ⌊2 * κ⌋₊ * q.length := by
      intro a b q; induction q with
      | nil => simp
      | @cons a c b hac q' ih =>
        have h1 : Y.dist (r a) (r c) ≤ ⌊2 * κ⌋₊ := by
          have hed := hr.2.1 a c hac
          rw [← (hYconn (r a) (r c)).coe_dist_eq_edist] at hed; exact Nat.cast_le.mp hed
        calc Y.dist (r a) (r b) ≤ Y.dist (r a) (r c) + Y.dist (r c) (r b) := hYconn.dist_triangle
          _ ≤ ⌊2 * κ⌋₊ + ⌊2 * κ⌋₊ * q'.length := Nat.add_le_add h1 ih
          _ = ⌊2 * κ⌋₊ * (SimpleGraph.Walk.cons hac q').length := by
              rw [SimpleGraph.Walk.length_cons]; ring
    simpa [hp] using aux p
  refine ⟨g, SimpleGraph.Wiring.comp_isCoarse (hf.mono (le_max_right 1 k₀)) hh_c, hg_vol,
    SimpleGraph.Wiring.diam_le_of_forall_dist_le hYconn
      (add_nonneg (mul_nonneg hCpos.le f.diam_nonneg) hCpos.le) fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁, hx₁d⟩ := hnear y₁ hy₁; obtain ⟨x₂, hx₂, hx₂d⟩ := hnear y₂ hy₂
  have hf_dist := wiring_real_dist_le_diam hXconn f hx₁ hx₂
  have hnat : Y.dist y₁ y₂ ≤ ⌊2 * κ⌋₊ + (⌊2 * κ⌋₊ * X.dist x₁ x₂ + ⌊2 * κ⌋₊) :=
    (hYconn.dist_triangle (u := y₁) (v := r x₁) (w := y₂)).trans (Nat.add_le_add hx₁d
      ((hYconn.dist_triangle (u := r x₁) (v := r x₂) (w := y₂)).trans
        (Nat.add_le_add (hdist_map x₁ x₂) (by rwa [SimpleGraph.dist_comm]))))
  have hreal : (Y.dist y₁ y₂ : ℝ) ≤ (⌊2 * κ⌋₊ : ℝ) * X.dist x₁ x₂ + 2 * ⌊2 * κ⌋₊ := by
    have : (Y.dist y₁ y₂ : ℝ) ≤ (⌊2 * κ⌋₊ : ℝ) + ((⌊2 * κ⌋₊ : ℝ) * X.dist x₁ x₂ + ⌊2 * κ⌋₊) :=
      by exact_mod_cast hnat
    linarith
  have hC1 : (⌊2 * κ⌋₊ : ℝ) ≤ C := (by linarith : (⌊2 * κ⌋₊ : ℝ) ≤ 2 * ⌊2 * κ⌋₊).trans
    (le_max_left _ _)
  have hC2 : 2 * (⌊2 * κ⌋₊ : ℝ) ≤ C := le_max_left _ _
  linarith [mul_le_mul hC1 hf_dist (Nat.cast_nonneg _) hCpos.le]

private lemma dist_le_mul_graphDist_of_edge_bound {V M : Type*} [MetricSpace M]
    {K : SimpleGraph V} (hK : K.Connected) {Φ : TopRealization K → M} {Λ : ℝ}
    (hΛ : ∀ e : K.edgeSet, ∀ p ∈ TopRealization.edgeImage e,
      dist (Φ (.vertex (SimpleGraph.edgeFst K e))) (Φ p) ≤ Λ)
    (u₁ u₂ : V) : dist (Φ (.vertex u₁)) (Φ (.vertex u₂)) ≤ Λ * (K.dist u₁ u₂ : ℝ) := by
  obtain ⟨q, hq_len⟩ := hK.exists_walk_length_eq_dist u₁ u₂
  have hwalk : ∀ {a b : V} (p : K.Walk a b),
      dist (Φ (.vertex a)) (Φ (.vertex b)) ≤ Λ * p.length := fun p ↦ by
    induction p with
    | nil => simp
    | @cons a c b hac p' ih =>
      let e : K.edgeSet := ⟨s(a, c), K.mem_edgeSet.mpr hac⟩
      have hstep : dist (Φ (.vertex a)) (Φ (.vertex c)) ≤ Λ := by
        have he1 := hΛ e (.edgeMap e 1) ⟨1, rfl⟩; rw [TopRealization.edgeMap_one] at he1
        rcases Sym2.eq_iff.mp (SimpleGraph.mk_edgeFst_edgeSnd K e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [← h1, ← h2]
        · rwa [dist_comm, ← h2, ← h1]
      rw [SimpleGraph.Walk.length_cons]; push_cast
      linarith [dist_triangle (Φ (.vertex a)) (Φ (.vertex c)) (Φ (.vertex b))]
  exact (hwalk q).trans_eq (by rw [hq_len])

private lemma coarse_to_fine_of_thick_lift {M V W₀ : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) {Y₀ : SimpleGraph W₀} (hY₀_conn : Y₀.Connected) {T : ℕ} (hT_pos : 1 ≤ T)
    {Φ : TopRealization (SimpleGraph.thickeningGraph T Y₀) → M} {ε Λ : ℝ}
    (hΛ_pos : 0 < Λ) (hΦ_thick : SimpleGraph.IsThickEmbedding _ ε Φ)
    (hΛ_edge : ∀ e : (SimpleGraph.thickeningGraph T Y₀).edgeSet,
      ∀ p ∈ TopRealization.edgeImage e,
        dist (Φ (.vertex (SimpleGraph.edgeFst _ e))) (Φ p) ≤ Λ)
    {M_vol : ℝ} (hM_pos : 0 < M_vol)
    (hM_bd : ∀ z : M, μ (Metric.ball z (Λ + 2)) ≤ ENNReal.ofReal M_vol)
    {Γ : SimpleGraph V} [Fintype V] {C₁ κ : ℝ} {Δ_max : ℕ}
    {f_diam : ℝ} (hf_diam_nn : 0 ≤ f_diam) {f_vol ψ₀_vol : ℕ}
    (hψ₀_vol : (ψ₀_vol : ℝ) ≤ (κ + 1 / 2) * Δ_max * f_vol)
    {ψ' : SimpleGraph.Wiring Γ (SimpleGraph.thickeningGraph T Y₀)}
    (hψ'_inj : ψ'.IsInjective) (hψ'_vol : ψ'.volume ≤ T * ψ₀_vol)
    (hψ'_diam : ψ'.diam ≤ C₁ * f_diam + C₁ + 2)
    {C_diam C_vol C : ℝ} (hC_pos : 0 < C)
    (hCd_eq : C_diam = Λ * C₁ + (Λ * (C₁ + 2) + 2 * Λ))
    (hCv_eq : C_vol = M_vol * (T : ℝ) * ((κ + 1 / 2) * Δ_max))
    (hC_diam : C_diam ≤ C) (hC_vol : C_vol ≤ C) (hC₁_nn : 0 ≤ C₁) :
    ∃ g : TopRealization Γ → M,
      SimpleGraph.IsThickEmbedding Γ ε g ∧
      SimpleGraph.embeddingDiam g ≤ C * f_diam + C ∧
      ((1 ≤ f_diam ∨ Fintype.card V ≤ 1) → SimpleGraph.embeddingDiam g ≤ C * f_diam) ∧
      SimpleGraph.embeddingVol μ g ≤ C * (f_vol : ℝ) := by
  classical
  let K := SimpleGraph.thickeningGraph T Y₀
  let g : TopRealization Γ → M := Φ ∘ ψ'.toTopRealizationMap
  have hK_conn : K.Connected := SimpleGraph.thickeningGraph_connected hY₀_conn hT_pos
  have hnear : ∀ x : TopRealization Γ,
      ∃ u ∈ ψ'.imageVerts, dist (Φ (.vertex u)) (g x) ≤ Λ := fun x ↦ by
    rcases SimpleGraph.Wiring.toTopRealizationMap_mem_imageVerts_or_edgeImage ψ' x with
      ⟨u, hu, hxu⟩ | ⟨e', he', hxp⟩
    · exact ⟨u, hu, by dsimp [g]; rw [hxu, dist_self]; exact hΛ_pos.le⟩
    · rcases SimpleGraph.Wiring.mem_imageEdges_iff.mp he' with ⟨e₀, he₀⟩
      exact ⟨SimpleGraph.edgeFst K e', SimpleGraph.Wiring.mem_imageVerts_iff.mpr (Or.inr ⟨e₀,
        SimpleGraph.Walk.mem_support_of_mem_edges he₀ (SimpleGraph.edgeFst_mem K e')⟩),
        by dsimp [g]; exact hΛ_edge e' (ψ'.toTopRealizationMap x) hxp⟩
  have hdiam_le : SimpleGraph.embeddingDiam g ≤ Λ * ψ'.diam + 2 * Λ := by
    refine SimpleGraph.embeddingDiam_le_of_forall_dist_le
      (add_nonneg (mul_nonneg hΛ_pos.le ψ'.diam_nonneg) (by positivity)) fun x y ↦ ?_
    obtain ⟨u₁, hu₁, hd₁⟩ := hnear x; obtain ⟨u₂, hu₂, hd₂⟩ := hnear y; rw [dist_comm] at hd₁
    have h12 : dist (Φ (.vertex u₁)) (Φ (.vertex u₂)) ≤ Λ * ψ'.diam :=
      (dist_le_mul_graphDist_of_edge_bound hK_conn hΛ_edge u₁ u₂).trans
        (mul_le_mul_of_nonneg_left (wiring_real_dist_le_diam hK_conn ψ' hu₁ hu₂) hΛ_pos.le)
    linarith [dist_triangle (g x) (Φ (.vertex u₁)) (g y),
      dist_triangle (Φ (.vertex u₁)) (Φ (.vertex u₂)) (g y)]
  have hdiam_raw : SimpleGraph.embeddingDiam g ≤ (Λ * C₁) * f_diam + (Λ * (C₁ + 2) + 2 * Λ) :=
    hdiam_le.trans ((add_le_add (mul_le_mul_of_nonneg_left hψ'_diam hΛ_pos.le) le_rfl).trans_eq
      (by ring))
  have hdiam_add : SimpleGraph.embeddingDiam g ≤ C * f_diam + C := by
    have h1 : (Λ * C₁) * f_diam + (Λ * (C₁ + 2) + 2 * Λ) ≤ C_diam * f_diam + C_diam := by
      rw [hCd_eq]
      have hmul := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (by positivity : 0 ≤ Λ * (C₁ + 2) + 2 * Λ) : Λ * C₁ ≤ _) hf_diam_nn
      have hΛC₁ : 0 ≤ Λ * C₁ := mul_nonneg hΛ_pos.le hC₁_nn
      linarith
    exact hdiam_raw.trans (h1.trans (add_le_add (mul_le_mul_of_nonneg_right hC_diam hf_diam_nn)
      hC_diam))
  have hdiam_cases :
      (1 ≤ f_diam ∨ Fintype.card V ≤ 1) → SimpleGraph.embeddingDiam g ≤ C * f_diam := by
    rintro (h1 | hcard)
    · have h1_le : (Λ * C₁) * f_diam + (Λ * (C₁ + 2) + 2 * Λ) ≤ C_diam * f_diam := by
        have hmul := le_mul_of_one_le_right (show 0 ≤ Λ * (C₁ + 2) + 2 * Λ by positivity) h1
        rw [hCd_eq]; linarith
      exact hdiam_raw.trans (h1_le.trans (mul_le_mul_of_nonneg_right hC_diam hf_diam_nn))
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
      have : Subsingleton (TopRealization Γ) := ⟨fun a b ↦ by
        rcases TopRealization.eq_vertex_or_edgeMap_Ioo a with ⟨u, rfl⟩ | ⟨e, _, _, _⟩
        · rcases TopRealization.eq_vertex_or_edgeMap_Ioo b with ⟨v, rfl⟩ | ⟨e, _, _, _⟩
          · rw [Subsingleton.elim u v]
          · exact absurd (Subsingleton.elim (SimpleGraph.edgeFst Γ e) (SimpleGraph.edgeSnd Γ e))
              (SimpleGraph.edgeFst_ne_edgeSnd Γ e)
        · exact absurd (Subsingleton.elim (SimpleGraph.edgeFst Γ e) (SimpleGraph.edgeSnd Γ e))
            (SimpleGraph.edgeFst_ne_edgeSnd Γ e)⟩
      exact (le_antisymm (SimpleGraph.embeddingDiam_le_of_forall_dist_le le_rfl
        fun x y ↦ by rw [Subsingleton.elim x y, dist_self])
        (SimpleGraph.embeddingDiam_nonneg g)).le.trans (mul_nonneg hC_pos.le hf_diam_nn)
  refine ⟨g, hΦ_thick.comp_wiring hψ'_inj, hdiam_add, hdiam_cases, ?_⟩
  let S_fin : Finset M := ψ'.imageVerts_finite.toFinset.image (fun u ↦ Φ (.vertex u))
  have hcov : Set.range g ⊆ ⋃ z ∈ S_fin, Metric.ball z (Λ + 1) := by
    rintro _ ⟨x, rfl⟩; obtain ⟨u, hu, hd⟩ := hnear x
    exact Set.mem_iUnion₂.mpr ⟨Φ (.vertex u), Finset.mem_image.mpr
      ⟨u, ψ'.imageVerts_finite.mem_toFinset.mpr hu, rfl⟩,
      Metric.mem_ball.mpr (by rw [dist_comm]; linarith)⟩
  have hS_card : S_fin.card ≤ ψ'.volume := Finset.card_image_le.trans_eq (by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, SimpleGraph.Wiring.volume_def])
  have hevol_le : SimpleGraph.embeddingEVol μ g ≤ ENNReal.ofReal ((ψ'.volume : ℝ) * M_vol) :=
    (SimpleGraph.embeddingEVol_le_of_ball_cover μ g S_fin hcov
      (fun z _ ↦ by rw [show (Λ + 1) + 1 = Λ + 2 by ring]; exact hM_bd z)).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card) (by positivity)).trans_eq
        (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]))
  have hvol_real : SimpleGraph.embeddingVol μ g ≤ (ψ'.volume : ℝ) * M_vol := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hevol_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hM_pos.le)] at htr
  calc SimpleGraph.embeddingVol μ g ≤ (ψ'.volume : ℝ) * M_vol := hvol_real
    _ ≤ ((T : ℝ) * ψ₀_vol) * M_vol :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hψ'_vol) hM_pos.le
    _ ≤ ((T : ℝ) * ((κ + 1 / 2) * Δ_max * f_vol)) * M_vol :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ₀_vol (by positivity)) hM_pos.le
    _ = C_vol * (f_vol : ℝ) := by rw [hCv_eq]; ring
    _ ≤ C * (f_vol : ℝ) := mul_le_mul_of_nonneg_right hC_vol (Nat.cast_nonneg _)

/-- **Coarse-to-fine transfer (`thm:cw-coarse-to-fine`)**: for a compact smooth boundaryless
Riemannian manifold `N` of dimension at least `3` with Riemannian Galois covering `proj : M → N`,
any connected bounded-degree graph `Y` quasi-isometric to `M`, and `k, d : ℕ`, there exist `ε > 0`
and `C > 0` such that every coarse `k`-wiring `f` of a finite graph `Γ` of maximum degree at
most `d` into `Y` produces an `ε`-thick topological embedding `g : TopRealization Γ → M` with
linearly controlled diameter and volume. -/
theorem exists_isThickEmbedding_of_isCoarse {E H M F H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun x : N ↦ TangentSpace J x)]
    [IsRiemannianManifold J N] [CompactSpace N]
    {proj : M → N} (hproj : IsRiemannianGaloisCovering I J proj)
    (hdimF : 3 ≤ Module.finrank ℝ F)
    {W : Type*} {Y : SimpleGraph W} {Δ : ℕ} (hY : Y.HasMaxDegreeLE Δ)
    [Fact Y.Connected] (hqi : Metric.IsQuasiIsometric Y.WithGraphDist M)
    (k d : ℕ) :
    ∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧
      ∀ {V : Type*} (Γ : SimpleGraph V) [Fintype V], Γ.HasMaxDegreeLE d →
        ∀ f : SimpleGraph.Wiring Γ Y, f.IsCoarse k →
          ∃ g : TopRealization Γ → M,
            SimpleGraph.IsThickEmbedding Γ ε g ∧
            SimpleGraph.embeddingDiam g ≤ C * f.diam + C ∧
            ((1 ≤ f.diam ∨ Fintype.card V ≤ 1) →
              SimpleGraph.embeddingDiam g ≤ C * f.diam) ∧
            SimpleGraph.embeddingVol (riemannianVolume I M) g ≤ C * (f.volume : ℝ) := by
  classical
  have hYconn : Y.Connected := Fact.out; obtain ⟨_, _, f_qi₀, _, _⟩ := id hqi
  let x₀ : M := f_qi₀ (SimpleGraph.WithGraphDist.ofVert hYconn.nonempty.some)
  obtain ⟨L₀, _, hL₀⟩ := exists_deckOrbitGraph_quasiIsometric (I := I) (J := J) hproj x₀
  obtain ⟨L, hL_eq⟩ : ∃ L : ℝ, L = max L₀ 1 := ⟨_, rfl⟩
  have hL_pos : 0 < L := hL_eq ▸ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨hY₀_conn, ⟨Δ₀, hY₀_deg⟩, _, hY₀_qi⟩ := hL₀ (hL_eq ▸ le_max_left L₀ 1)
  let Y₀ := deckOrbitGraph proj x₀ L
  have hμ_cg := hasControlledGrowth_riemannianVolume (I := I) (J := J) hproj
  obtain ⟨L_qi, C_qi, f_qi, hf_qi, _⟩ :=
    Metric.IsQuasiIsometric.trans hqi (Metric.IsQuasiIsometric.symm hY₀_qi)
  obtain ⟨Δ_max, hΔ_eq⟩ : ∃ Δ_max : ℕ, Δ_max = max (max Δ Δ₀) 1 := ⟨_, rfl⟩
  have hΔ_max : 0 < Δ_max := hΔ_eq ▸ lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hY_max : Y.HasMaxDegreeLE Δ_max :=
    hY.mono (hΔ_eq ▸ le_trans (le_max_left Δ Δ₀) (le_max_left _ 1))
  have hY₀_max : Y₀.HasMaxDegreeLE Δ_max :=
    hY₀_deg.mono (hΔ_eq ▸ le_trans (le_max_right Δ Δ₀) (le_max_left _ 1))
  let r : W → {y : M // proj y = proj x₀} :=
    fun w ↦ (f_qi (SimpleGraph.WithGraphDist.ofVert w)).toVert
  have hf_qi' : Metric.IsQuasiIsometricEmbedding L_qi C_qi
      (fun x : Y.WithGraphDist ↦ SimpleGraph.WithGraphDist.ofVert (Γ := Y₀) (r x.toVert)) := hf_qi
  obtain ⟨l, hl_pos, C₁, hC₁_pos, hreg⟩ := regular_wiring_transfer (k₀ := k)
    hY_max hY₀_max hΔ_max hYconn hY₀_conn (hf_qi'.isRegularGraphMap hY_max)
  let T : ℕ := l * (Δ₀ + 1); have hT_pos : 1 ≤ T := Nat.mul_pos hl_pos (Nat.succ_pos _)
  obtain ⟨ε, Λ, hε_pos, hΛ_pos, Φ, hΦ_thick, _, hΛ_edge⟩ :=
    exists_isThickEmbedding_thickeningGraph hproj hdimF x₀ hL_pos hT_pos
  obtain ⟨M_vol, hM_pos, hM_bd⟩ := hμ_cg.exists_pos_upper_ball_bound (by positivity : 0 < Λ + 2)
  obtain ⟨κ, hκ_eq⟩ :
      ∃ κ : ℝ, κ = max (max L_qi C_qi) ((Δ_max + 1 : ℝ) ^ ⌊L_qi * (2 + C_qi)⌋₊) := ⟨_, rfl⟩
  obtain ⟨C_diam, hCd_eq⟩ : ∃ C_diam : ℝ, C_diam = Λ * C₁ + (Λ * (C₁ + 2) + 2 * Λ) := ⟨_, rfl⟩
  obtain ⟨C_vol, hCv_eq⟩ : ∃ C_vol : ℝ, C_vol = M_vol * (T : ℝ) * ((κ + 1 / 2) * Δ_max) :=
    ⟨_, rfl⟩
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = max (max C_diam C_vol) 1 := ⟨_, rfl⟩
  have hC_pos : 0 < C := hC_eq ▸ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε, C, hε_pos, hC_pos, fun {V} Γ _ _ f hf ↦ ?_⟩
  obtain ⟨ψ₀, hψ₀_coarse, hψ₀_vol, hψ₀_diam⟩ := hreg Γ f hf
  obtain ⟨ψ', hψ'_inj, hψ'_vol, hψ'_diam⟩ :=
    SimpleGraph.exists_injective_wiring_thickeningGraph hY₀_deg ψ₀ hψ₀_coarse
  exact coarse_to_fine_of_thick_lift (riemannianVolume I M) hY₀_conn hT_pos hΛ_pos hΦ_thick hΛ_edge
    hM_pos hM_bd f.diam_nonneg (hκ_eq ▸ hψ₀_vol) hψ'_inj hψ'_vol
    ((hψ'_diam hY₀_conn hT_pos).trans (by linarith)) hC_pos hCd_eq hCv_eq
    (hC_eq ▸ (le_max_left _ _).trans (le_max_left _ _))
    (hC_eq ▸ (le_max_right _ _).trans (le_max_left _ _)) hC₁_pos.le

end CoarseToFine

end TauCeti.Manifold

end
