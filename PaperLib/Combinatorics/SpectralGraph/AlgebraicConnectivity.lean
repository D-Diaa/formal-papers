/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh

/-!
# Connected Algebraic Connectivity Lower Bounds and Vector Laplacian Coercivity

This module establishes the Fiedler path-embedding lower bound on algebraic connectivity `a(G)`
for finite connected simple graphs and quantitative `L²` coercivity bounds for the vector-valued
combinatorial Laplacian `SimpleGraph.vecLap` on `EuclideanSpace ℝ ι`:

1. **Connected algebraic connectivity lower bound**: for any connected finite simple graph `G`
   on `n = Fintype.card V ≥ 2` vertices, proves
   `4 / (n * (n - 1)) ≤ G.algebraicConnectivity`, with equality at `n = 2` on `K₂`.
2. **Vector Laplacian `L²` coercivity & closed-neighborhood displacement**: proves
   `G.algebraicConnectivity ^ 2 * ∑ v, ‖z v‖ ^ 2 ≤ ∑ v, ‖G.vecLap z v‖ ^ 2` for mean-zero
   `z : V → EuclideanSpace ℝ ι`, and derives the connected lower bound on
   `∑ w, ‖((G.degree w : ℝ) + 1)⁻¹ • G.vecLap x w‖ ^ 2` in terms of vertex separation.
3. **Concrete `[Nontrivial]` witnesses**: `K₂` sharpness for `4 / (n * (n - 1))` and edgeless
   `⊥` on `Fin 2` failing the connected lower bound.

## Main declarations

- `SimpleGraph.Connected.four_div_card_mul_sub_one_le_algebraicConnectivity`.
- `SimpleGraph.algebraicConnectivity_sq_mul_sum_norm_sq_le_vecLap`,
  `SimpleGraph.Connected.eight_mul_dist_sq_div_le_sum_norm_vecLap_div`,
  `SimpleGraph.Connected.two_mul_sq_div_pow_eight_lt_sum_norm_vecLap_div`.
- Concrete witnesses on `Fin 2`:
  `SimpleGraph.four_div_card_mul_sub_one_eq_algebraicConnectivity_top_fin_two`,
  `SimpleGraph.not_four_div_card_mul_sub_one_le_algebraicConnectivity_bot_fin_two`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Connected Algebraic Connectivity Lower Bound -/

section ConnectedLowerBound

private lemma sum_sub_mid_sq_ge_one {V : Type*} [Fintype V] {u : V → ℝ}
    (hu1 : ∑ x : V, u x ^ 2 = 1) (hu0 : ∑ x : V, u x = 0) (m : ℝ) :
    1 ≤ ∑ x : V, (u x - m) ^ 2 := by
  have hexp : ∑ x : V, (u x - m) ^ 2 =
      ∑ x : V, u x ^ 2 - 2 * m * ∑ x : V, u x + (Fintype.card V : ℝ) * m ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have h2 : ∑ x : V, 2 * u x * m = 2 * m * ∑ x : V, u x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2]
  rw [hexp, hu1, hu0, mul_zero, sub_zero]
  nlinarith [sq_nonneg m, (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V)]

private lemma walk_diff_sq_le_length_mul_sum {V : Type*} (G : SimpleGraph V) (u : V → ℝ) :
    ∀ {a b : V} (w : G.Walk a b),
      (u a - u b) ^ 2 ≤
        (w.length : ℝ) *
          (w.edges.map (Sym2.lift ⟨fun x y ↦ (u x - u y) ^ 2, fun _ _ ↦ by ring⟩)).sum
  | _, _, .nil => by simp
  | a, b, .cons (v := c) _ w' => by
    have ih := walk_diff_sq_le_length_mul_sum G u w'
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one, Walk.edges_cons, List.map_cons,
      List.sum_cons, Sym2.lift_mk]
    cases hw : w'.length with
    | zero =>
      obtain ⟨rfl⟩ : c = b := by
        cases w' with
        | nil => rfl
        | cons _ _ => simp at hw
      have hw_nil : w'.edges = [] := by
        cases w' with
        | nil => rfl
        | cons _ _ => simp at hw
      simp [hw_nil]
    | succ k =>
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have htri : (u a - u b) ^ 2 ≤
          (((k + 1 : ℕ) : ℝ) + 1) * ((u a - u c) ^ 2 + (u c - u b) ^ 2 / ((k + 1 : ℕ) : ℝ)) := by
        have hnn : 0 ≤ (((k + 1 : ℕ) : ℝ) * (u a - u c) - (u c - u b)) ^ 2 /
            ((k + 1 : ℕ) : ℝ) := by positivity
        have hid : (((k + 1 : ℕ) : ℝ) + 1) *
            ((u a - u c) ^ 2 + (u c - u b) ^ 2 / ((k + 1 : ℕ) : ℝ)) -
            ((u a - u c) + (u c - u b)) ^ 2 =
            (((k + 1 : ℕ) : ℝ) * (u a - u c) - (u c - u b)) ^ 2 / ((k + 1 : ℕ) : ℝ) := by
          field_simp [hk.ne']; ring
        have hsum : u a - u b = (u a - u c) + (u c - u b) := by ring
        rw [hsum]; linarith
      have hdiv : (u c - u b) ^ 2 / ((k + 1 : ℕ) : ℝ) ≤
          (w'.edges.map (Sym2.lift ⟨fun x y ↦ (u x - u y) ^ 2, fun _ _ ↦ by ring⟩)).sum := by
        rw [div_le_iff₀ hk, mul_comm]; simpa [hw] using ih
      have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      exact htri.trans (mul_le_mul_of_nonneg_left (add_le_add_right hdiv _) hnonneg)

private lemma walk_edge_sum_le_dotProduct_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) {a b : V} (p : G.Path a b) :
    (p.1.edges.map (Sym2.lift ⟨fun x y ↦ (u x - u y) ^ 2, fun _ _ ↦ by ring⟩)).sum ≤
      u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun x y ↦ (u x - u y) ^ 2, fun _ _ ↦ by ring⟩
  have hg_nn : ∀ e : Sym2 V, 0 ≤ g e := fun e ↦ by
    induction e with | h x y => exact sq_nonneg _
  have h1 : (p.1.edges.map g).sum = ∑ e ∈ p.1.edges.toFinset, g e :=
    (List.sum_toFinset g p.2.isTrail.edges_nodup).symm
  have h2 : ∑ e ∈ p.1.edges.toFinset, g e ≤ ∑ e ∈ G.edgeFinset, g e :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun e he ↦ G.mem_edgeFinset.mpr (p.1.edges_subset_edgeSet (List.mem_toFinset.mp he)))
      fun e _ _ ↦ hg_nn e
  have hdouble : 2 * ∑ e ∈ G.edgeFinset, g e =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, (u x - u y) ^ 2 := by
    have hrewrite :
        ∑ x : V, ∑ y ∈ G.neighborFinset x, (u x - u y) ^ 2 =
          ∑ x : V, ∑ e ∈ G.incidenceFinset x, g e := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      refine Finset.sum_bij (fun y _ ↦ s(x, y))
        (fun y hy ↦ by
          rw [mem_neighborFinset] at hy; rw [mem_incidenceFinset]
          exact ⟨G.mem_edgeSet.mpr hy, Sym2.mem_mk_left x y⟩)
        (fun y₁ _ y₂ _ heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl])
        (fun e he ↦ by
          rw [mem_incidenceFinset] at he
          obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp he.2
          exact ⟨y, by simp [mem_neighborFinset, G.mem_edgeSet.mp he.1], rfl⟩)
        (fun _ _ ↦ by simp [g])
    have h2' : ∑ x : V, ∑ e ∈ G.incidenceFinset x, g e =
        ∑ e ∈ G.edgeFinset, ∑ _x ∈ Finset.univ.filter (fun x ↦ x ∈ e), g e := by
      trans ∑ x : V, ∑ e ∈ G.edgeFinset, if x ∈ e then g e else 0
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_congr
          (by ext e; simp [mem_incidenceFinset, mem_edgeFinset, incidenceSet])
          fun _ _ ↦ rfl
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
    rw [hrewrite, h2', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun x : V ↦ x ∈ e).card = 2 := by
      induction e with
      | h x y =>
        have hxy : x ≠ y := G.ne_of_adj (G.mem_edgeFinset.mp he)
        have hset : (Finset.univ.filter fun z : V ↦ z ∈ s(x, y)) = {x, y} := by
          ext z; simp [Sym2.mem_iff]
        rw [hset, Finset.card_pair hxy]
    rw [hcard]; ring
  have hquad : ∑ x : V, ∑ y ∈ G.neighborFinset x, (u x - u y) ^ 2 =
      2 * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)) := by
    have hfilter : ∑ x : V, ∑ y ∈ G.neighborFinset x, (u x - u y) ^ 2 =
        ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext y; simp [mem_neighborFinset]) fun _ _ ↦ rfl
    rw [hfilter, ← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ u]
    ring
  rw [h1]
  linarith [h2, hdouble, hquad]

/-- **Connected algebraic connectivity lower bound** (Fiedler path-embedding bound): for any
connected finite simple graph `G` on `n = Fintype.card V ≥ 2` vertices,
`4 / (n * (n - 1)) ≤ G.algebraicConnectivity`. -/
theorem Connected.four_div_card_mul_sub_one_le_algebraicConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    4 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤ G.algebraicConnectivity := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hne_fin : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  rw [algebraicConnectivity_eq_sInf_lapMatrix]
  obtain ⟨u₀, hu₀1, hu₀0, _⟩ := exists_unit_eigenvector_algebraicConnectivity G
  refine le_csInf ⟨u₀ ⬝ᵥ (G.lapMatrix ℝ *ᵥ u₀), u₀, hu₀1, hu₀0, rfl⟩ ?_
  rintro r ⟨u, hu1, hu0, rfl⟩
  obtain ⟨x_min, _, hmin⟩ := Finset.exists_min_image Finset.univ u hne_fin
  obtain ⟨x_max, _, hmax⟩ := Finset.exists_max_image Finset.univ u hne_fin
  let m : ℝ := (u x_min + u x_max) / 2
  have hle_m : ∀ x : V, (u x - m) ^ 2 ≤ ((u x_max - u x_min) / 2) ^ 2 := fun x ↦ by
    have h1 := hmin x (Finset.mem_univ x)
    have h2 := hmax x (Finset.mem_univ x)
    rw [sq_le_sq, abs_of_nonneg (by linarith : 0 ≤ (u x_max - u x_min) / 2), abs_le]
    dsimp [m]
    constructor <;> linarith
  have hsum_ub : ∑ x : V, (u x - m) ^ 2 ≤
      (Fintype.card V : ℝ) * ((u x_max - u x_min) ^ 2 / 4) := by
    calc ∑ x : V, (u x - m) ^ 2
          ≤ ∑ _x : V, ((u x_max - u x_min) / 2) ^ 2 := Finset.sum_le_sum fun x _ ↦ hle_m x
      _ = (Fintype.card V : ℝ) * ((u x_max - u x_min) ^ 2 / 4) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hgap : 4 / (Fintype.card V : ℝ) ≤ (u x_max - u x_min) ^ 2 := by
    have h1 : 1 ≤ (Fintype.card V : ℝ) * ((u x_max - u x_min) ^ 2 / 4) :=
      (sum_sub_mid_sq_ge_one hu1 hu0 m).trans hsum_ub
    rw [div_le_iff₀ hn_pos]
    linarith
  let p : G.Path x_max x_min := (Classical.choice (hG x_max x_min)).toPath
  have hlen_le : p.1.length ≤ Fintype.card V - 1 := by
    have hsup_enat : (p.1.support.length : ℕ∞) ≤ (Fintype.card V : ℕ∞) := by
      simpa using p.2.support_nodup.length_le_enatCard
    have hsup : p.1.support.length ≤ Fintype.card V := ENat.natCast_le_natCast.mp hsup_enat
    have hls := p.1.length_support
    omega
  have hlen_real : (p.1.length : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hcast : ((p.1.length : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast hlen_le
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hwalk := walk_diff_sq_le_length_mul_sum G u p.1
  have hedge := walk_edge_sum_le_dotProduct_lapMatrix G u p
  have hcomb : (u x_max - u x_min) ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)) := by
    calc (u x_max - u x_min) ^ 2
          ≤ (p.1.length : ℝ) *
              (p.1.edges.map (Sym2.lift ⟨fun x y ↦ (u x - u y) ^ 2, fun _ _ ↦ by ring⟩)).sum :=
            hwalk
      _ ≤ ((Fintype.card V : ℝ) - 1) * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)) :=
            mul_le_mul hlen_real hedge
              (List.sum_nonneg fun x hx ↦ by
                simp only [List.mem_map] at hx
                obtain ⟨e, _, rfl⟩ := hx
                induction e with | h x y => exact sq_nonneg _)
              hm1_pos.le
  rw [div_le_iff₀ (mul_pos hn_pos hm1_pos)]
  have h4 : 4 ≤ (Fintype.card V : ℝ) * (u x_max - u x_min) ^ 2 := by
    rwa [div_le_iff₀ hn_pos, mul_comm] at hgap
  calc 4 ≤ (Fintype.card V : ℝ) * (u x_max - u x_min) ^ 2 := h4
    _ ≤ (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) - 1) * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u))) :=
        mul_le_mul_of_nonneg_left hcomb hn_pos.le
    _ = u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by ring

end ConnectedLowerBound

/-! ### 2. Vector Laplacian `L²` Coercivity and Closed-Neighborhood Bounds -/

section VectorCoercivity

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- Vector-valued Laplacian `L²` coercivity: for any finite simple graph `G` and mean-zero
vector field `z : V → EuclideanSpace ℝ ι`,
`G.algebraicConnectivity ^ 2 * ∑ v, ‖z v‖ ^ 2 ≤ ∑ v, ‖G.vecLap z v‖ ^ 2`. -/
theorem algebraicConnectivity_sq_mul_sum_norm_sq_le_vecLap (G : SimpleGraph V)
    [DecidableRel G.Adj] {z : V → EuclideanSpace ℝ ι} (hz : ∑ v : V, z v = 0) :
    G.algebraicConnectivity ^ 2 * ∑ v : V, ‖z v‖ ^ 2 ≤ ∑ v : V, ‖G.vecLap z v‖ ^ 2 := by
  set S : ℝ := ∑ v : V, ‖z v‖ ^ 2
  set T : ℝ := ∑ v : V, ‖G.vecLap z v‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hS0 : S = 0
  · rw [hS0, mul_zero]; exact hT_nn
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hray := G.sum_inner_vecLap_ge_algebraicConnectivity hz
    have hcs : ∑ v : V, inner ℝ (z v) (G.vecLap z v) ≤
        Real.sqrt S * Real.sqrt T := by
      have h1 : ∑ v : V, inner ℝ (z v) (G.vecLap z v) ≤
          ∑ v : V, ‖z v‖ * ‖G.vecLap z v‖ :=
        Finset.sum_le_sum fun v _ ↦ real_inner_le_norm _ _
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v ↦ ‖z v‖)
        (fun v ↦ ‖G.vecLap z v‖)
      have h3 : (∑ v : V, ‖z v‖ * ‖G.vecLap z v‖) ^ 2 ≤ S * T := by
        simpa only [S, T] using h2
      have h4 : ∑ v : V, ‖z v‖ * ‖G.vecLap z v‖ ≤ Real.sqrt (S * T) :=
        Real.le_sqrt_of_sq_le h3
      rw [Real.sqrt_mul hS_nn] at h4
      exact h1.trans h4
    have ha_nn : 0 ≤ G.algebraicConnectivity := G.algebraicConnectivity_nonneg
    have hcomb : G.algebraicConnectivity * S ≤ Real.sqrt S * Real.sqrt T := hray.trans hcs
    have hsq_le : (G.algebraicConnectivity * S) ^ 2 ≤ (Real.sqrt S * Real.sqrt T) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha_nn hS_nn) hcomb 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hS_nn, Real.sq_sqrt hT_nn] at hsq_le
    have hdiv : G.algebraicConnectivity ^ 2 * S * S ≤ T * S := by linarith
    exact le_of_mul_le_mul_right hdiv hS_pos

/-- Connected lower bound on the closed-neighborhood averaging displacement
`((G.degree w : ℝ) + 1)⁻¹ • G.vecLap x w` in terms of any vertex pair `(u, v)`. -/
theorem Connected.eight_mul_dist_sq_div_le_sum_norm_vecLap_div {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (x : V → EuclideanSpace ℝ ι) (u v : V) :
    8 * ‖x u - x v‖ ^ 2 / ((Fintype.card V : ℝ) ^ 4 * ((Fintype.card V : ℝ) - 1) ^ 2) ≤
      ∑ w : V, ‖((G.degree w : ℝ) + 1)⁻¹ • G.vecLap x w‖ ^ 2 := by
  classical
  have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  by_cases huv : u = v
  · subst huv; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · let avg : EuclideanSpace ℝ ι := (Fintype.card V : ℝ)⁻¹ • ∑ w : V, x w
    let z : V → EuclideanSpace ℝ ι := fun w ↦ x w - avg
    have hz_sum : ∑ w : V, z w = 0 := by
      simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul, sub_self]
    have hvecLap_eq : G.vecLap z = G.vecLap x := G.vecLap_sub_mean x
    have hpair_sq : ‖x u - x v‖ ^ 2 ≤ 2 * (‖z u‖ ^ 2 + ‖z v‖ ^ 2) := by
      have hdiff : x u - x v = z u - z v := by simp [z]
      rw [hdiff]
      have htri : ‖z u - z v‖ ≤ ‖z u‖ + ‖z v‖ := norm_sub_le _ _
      have hsq : ‖z u - z v‖ ^ 2 ≤ (‖z u‖ + ‖z v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖z u‖ - ‖z v‖)]
    have hsub_sum : ‖z u‖ ^ 2 + ‖z v‖ ^ 2 ≤ ∑ w : V, ‖z w‖ ^ 2 := by
      have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair : ∑ w ∈ ({u, v} : Finset V), ‖z w‖ ^ 2 = ‖z u‖ ^ 2 + ‖z v‖ ^ 2 :=
        Finset.sum_pair huv
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hcoerc := G.algebraicConnectivity_sq_mul_sum_norm_sq_le_vecLap hz_sum
    rw [hvecLap_eq] at hcoerc
    have ha_lb := hG.four_div_card_mul_sub_one_le_algebraicConnectivity hcard
    have ha_sq : 16 / ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) ^ 2) ≤
        G.algebraicConnectivity ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) ha_lb 2
      have heq : (4 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) ^ 2 =
          16 / ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) ^ 2) := by
        rw [div_pow, mul_pow]; norm_num
      rwa [heq] at h
    have hdeg_le : ∀ w : V, (G.degree w : ℝ) + 1 ≤ (Fintype.card V : ℝ) := fun w ↦ by
      have hlt : G.degree w < Fintype.card V := G.degree_lt_card_verts w
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hnorm_disp : (Fintype.card V : ℝ)⁻¹ ^ 2 * ∑ w : V, ‖G.vecLap x w‖ ^ 2 ≤
        ∑ w : V, ‖((G.degree w : ℝ) + 1)⁻¹ • G.vecLap x w‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hd_pos : (0 : ℝ) < (G.degree w : ℝ) + 1 := by positivity
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (inv_nonneg.mpr hm_pos.le)
        ((inv_le_inv₀ hm_pos hd_pos).mpr (hdeg_le w)) 2
    have h1 : ‖x u - x v‖ ^ 2 / 2 ≤ ∑ w : V, ‖z w‖ ^ 2 := by linarith
    have h2 : (16 / ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) ^ 2)) *
        (‖x u - x v‖ ^ 2 / 2) ≤ ∑ w : V, ‖G.vecLap x w‖ ^ 2 := by
      calc (16 / ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) ^ 2)) *
            (‖x u - x v‖ ^ 2 / 2)
          ≤ G.algebraicConnectivity ^ 2 * ∑ w : V, ‖z w‖ ^ 2 :=
            mul_le_mul ha_sq h1 (by positivity) (sq_nonneg _)
        _ ≤ ∑ w : V, ‖G.vecLap x w‖ ^ 2 := hcoerc
    have h3 : (Fintype.card V : ℝ)⁻¹ ^ 2 *
        ((16 / ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) ^ 2)) *
          (‖x u - x v‖ ^ 2 / 2)) ≤
        ∑ w : V, ‖((G.degree w : ℝ) + 1)⁻¹ • G.vecLap x w‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans hnorm_disp
    have heq_lhs : (Fintype.card V : ℝ)⁻¹ ^ 2 *
        ((16 / ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) ^ 2)) *
          (‖x u - x v‖ ^ 2 / 2)) =
        8 * ‖x u - x v‖ ^ 2 / ((Fintype.card V : ℝ) ^ 4 * ((Fintype.card V : ℝ) - 1) ^ 2) := by
      field_simp [hm_pos.ne', hm1_pos.ne']; ring
    rwa [← heq_lhs]

/-- Strict `n ^ 8` displacement lower bound for any connected finite simple graph `G` on
`Fintype.card V ≤ n` vertices containing two points with `δ < ‖x u - x v‖` (`0 ≤ δ`). -/
theorem Connected.two_mul_sq_div_pow_eight_lt_sum_norm_vecLap_div {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {n : ℕ} (hmn : Fintype.card V ≤ n)
    {x : V → EuclideanSpace ℝ ι} {δ : ℝ} (hδ : 0 ≤ δ) {u v : V} (huv : δ < ‖x u - x v‖) :
    2 * δ ^ 2 / (n : ℝ) ^ 8 < ∑ w : V, ‖((G.degree w : ℝ) + 1)⁻¹ • G.vecLap x w‖ ^ 2 := by
  have hne : u ≠ v := fun h ↦ by subst h; simp at huv; linarith
  have hcard : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨u, v, hne⟩
  have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hcard.trans hmn)
  have hmn_r : (Fintype.card V : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hδ_sq : δ ^ 2 < ‖x u - x v‖ ^ 2 := by
    nlinarith [norm_nonneg (x u - x v)]
  have hdenom : (Fintype.card V : ℝ) ^ 4 * ((Fintype.card V : ℝ) - 1) ^ 2 <
      4 * (n : ℝ) ^ 8 := by
    have hm_le : (Fintype.card V : ℝ) ^ 4 * ((Fintype.card V : ℝ) - 1) ^ 2 <
        (Fintype.card V : ℝ) ^ 6 := by
      have h1 : ((Fintype.card V : ℝ) - 1) ^ 2 < (Fintype.card V : ℝ) ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_left h1 (by positivity) |>.trans_eq (by ring)
    have hn_le : (Fintype.card V : ℝ) ^ 6 ≤ (n : ℝ) ^ 6 :=
      pow_le_pow_left₀ hm_pos.le hmn_r 6
    have hn_sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn6_pos : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
    have hn68 : (n : ℝ) ^ 6 < 4 * (n : ℝ) ^ 8 := by
      calc (n : ℝ) ^ 6 < 4 * (n : ℝ) ^ 6 := by linarith
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := by
            have h4le : (4 : ℝ) ≤ (n : ℝ) ^ 2 := hn_sq
            nlinarith
        _ = (n : ℝ) ^ 8 := by ring
        _ ≤ 4 * (n : ℝ) ^ 8 := by linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 8 by positivity]
    linarith
  have hlt1 : 2 * δ ^ 2 / (n : ℝ) ^ 8 <
      8 * ‖x u - x v‖ ^ 2 / ((Fintype.card V : ℝ) ^ 4 * ((Fintype.card V : ℝ) - 1) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul1 : 2 * δ ^ 2 * ((Fintype.card V : ℝ) ^ 4 * ((Fintype.card V : ℝ) - 1) ^ 2) ≤
        2 * ‖x u - x v‖ ^ 2 * ((Fintype.card V : ℝ) ^ 4 * ((Fintype.card V : ℝ) - 1) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hnorm_pos : 0 < ‖x u - x v‖ := lt_of_le_of_lt hδ huv
    have hmul2 : 2 * ‖x u - x v‖ ^ 2 * ((Fintype.card V : ℝ) ^ 4 * ((Fintype.card V : ℝ) - 1) ^ 2) <
        2 * ‖x u - x v‖ ^ 2 * (4 * (n : ℝ) ^ 8) :=
      mul_lt_mul_of_pos_left hdenom (by positivity)
    linarith
  exact hlt1.trans_le (hG.eight_mul_dist_sq_div_le_sum_norm_vecLap_div hcard x u v)

end VectorCoercivity

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Sharpness witness: on `K₂` (`Fin 2`), `4 / (n * (n - 1)) = 2 = a(K₂)`. -/
theorem four_div_card_mul_sub_one_eq_algebraicConnectivity_top_fin_two :
    4 / ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1)) =
      (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity := by
  rw [algebraicConnectivity_top_fin_two]
  norm_num

/-- Sharpness witness for connectivity: the edgeless graph on `Fin 2` fails the connected lower
bound `4 / (n * (n - 1)) ≤ a(G)`. -/
theorem not_four_div_card_mul_sub_one_le_algebraicConnectivity_bot_fin_two :
    ¬ 4 / ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1)) ≤
      (⊥ : SimpleGraph (Fin 2)).algebraicConnectivity := by
  rw [algebraicConnectivity_bot_fin_two]
  norm_num

end Witnesses

end SimpleGraph
