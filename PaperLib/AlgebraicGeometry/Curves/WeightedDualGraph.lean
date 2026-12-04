module

public import PaperLib.AlgebraicGeometry.Curves.BalancedMultidegree
public import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.DualGraphSmoothing.Smoothing
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Iso

import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.LaplacianDuality

/-!
# Reduced Divisors, Baker–Norine Riemann–Roch, and Vertex-Weighted Dual Graphs

This module completes combinatorial Riemann–Roch theory on `TauCeti.DualGraph` and develops the
Amini–Caporaso vertex-weighted rank, base loci, and hyperelliptic dual graphs.

## Main declarations

* `TauCeti.DualGraph.exists_isReducedDiv_linearlyEquiv`, `TauCeti.DualGraph.reducedDiv`,
  `TauCeti.DualGraph.reducedDiv_eq_iff`,
  `TauCeti.DualGraph.bakerNorineRank_nonneg_iff_reducedDiv_nonneg`: existence, uniqueness API, and
  effectivity criterion for $v_0$-reduced divisors.
* `TauCeti.DualGraph.exists_orientationDiv_ge_of_bakerNorineRank_eq_neg_one`,
  `TauCeti.DualGraph.bakerNorine_riemann_roch`, `TauCeti.DualGraph.bakerNorineRank_le_divDeg`,
  `TauCeti.DualGraph.firstBetti_eq_zero_of_bakerNorineRank_eq_one_of_divDeg_eq_one`: Dhar peeling,
  Baker–Norine Riemann–Roch, and tree characterization of degree-`1` rank-`1` divisors.
* `TauCeti.DualGraph.baseLocus`, `TauCeti.DualGraph.not_mem_baseLocus_iff`,
  `TauCeti.DualGraph.Iso.bakerNorineRank_comp`: base locus, single-point rank drop, and
  isomorphism invariance.
* `TauCeti.DualGraph.virtualLoopless`, `TauCeti.DualGraph.virtualExtend`,
  `TauCeti.DualGraph.weightedRank`, `TauCeti.DualGraph.weightedPicRank`,
  `TauCeti.DualGraph.weightedBaseLocus`, `TauCeti.DualGraph.weighted_riemann_roch`: virtual
  loopless graph, Amini–Caporaso vertex-weighted rank, and weighted Riemann–Roch.
* `TauCeti.DualGraph.exists_effective_linearlyEquiv_of_weightedRank_nonneg`,
  `TauCeti.DualGraph.weightedRank_nonneg_iff_bakerNorineRank_nonneg`,
  `TauCeti.DualGraph.IsHyperelliptic`,
  `TauCeti.DualGraph.weightedRank_le_zero_of_not_isHyperelliptic_of_divDeg_le_two`,
  `TauCeti.DualGraph.weightedRank_canonical_sub_le_zero_of_genus_three`,
  `TauCeti.DualGraph.weightedRank_canonical_sub_le_zero_of_genus_four_ne_three_one`: weighted
  effectivity comparison and hyperelliptic rank bounds.
* `TauCeti.DualGraph.isHyperelliptic_thetaGraph`,
  `TauCeti.DualGraph.not_isHyperelliptic_cycle_three`,
  `TauCeti.DualGraph.weightedRank_single_zero_cycle_three`: `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace TauCeti

namespace DualGraph

open Finset

universe u u' v

/-! ### Existence of $v_0$-reduced divisors -/

section ReducedDivisorExistence

variable {ι : Type v} (G : DualGraph.{u, v} ι)

private lemma dist_lt_card_vertex (v₀ v : G.Vertex) :
    G.toSimpleGraph.dist v₀ v < Fintype.card G.Vertex := by
  obtain ⟨p, hp, hlen⟩ := G.toSimpleGraph_connected.exists_path_of_dist v₀ v
  exact hlen ▸ hp.length_lt

private lemma exists_adj_dist_succ {v₀ v : G.Vertex} (hv : v ≠ v₀) :
    ∃ w : G.Vertex, G.Adj v w ∧ G.toSimpleGraph.dist v₀ w + 1 = G.toSimpleGraph.dist v₀ v := by
  obtain ⟨p, hp⟩ := G.toSimpleGraph_connected.exists_walk_length_eq_dist v v₀
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ w _ hadj q =>
    refine ⟨w, (G.toSimpleGraph_adj.mp hadj).2, ?_⟩
    have h1 : G.toSimpleGraph.dist w v₀ ≤ q.length := SimpleGraph.dist_le q
    have h2 : G.toSimpleGraph.dist v₀ v ≤ G.toSimpleGraph.dist v₀ w + G.toSimpleGraph.dist w v :=
      G.toSimpleGraph_connected.dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at h2
    have hlen : q.length + 1 = G.toSimpleGraph.dist v v₀ := by simpa using hp
    rw [SimpleGraph.dist_comm (u := v₀) (v := w), SimpleGraph.dist_comm (u := v₀) (v := v)] at h2 ⊢
    omega

private lemma dist_le_add_one_of_halfEdgeLink_pos {v₀ u w : G.Vertex}
    (h : 0 < G.halfEdgeLink u w) :
    G.toSimpleGraph.dist v₀ u ≤ G.toSimpleGraph.dist v₀ w + 1 := by
  by_cases huw : u = w
  · subst huw; omega
  · have hadj : G.toSimpleGraph.Adj w u :=
      G.toSimpleGraph_adj.mpr ⟨Ne.symm huw, (G.halfEdgeLink_pos_iff_adj.mp h).symm⟩
    have htri : G.toSimpleGraph.dist v₀ u ≤ G.toSimpleGraph.dist v₀ w + G.toSimpleGraph.dist w u :=
      G.toSimpleGraph_connected.dist_triangle
    rwa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri

private lemma exists_nonneg_off_base_linearlyEquiv (v₀ : G.Vertex) (D : G.Vertex → ℤ) :
    ∃ D₁ : G.Vertex → ℤ, G.LinearlyEquiv D D₁ ∧ ∀ v, v ≠ v₀ → 0 ≤ D₁ v := by
  let M : ℕ := Fintype.card G.Vertex
  let B : ℤ := (∑ u : G.Vertex, (G.valence u : ℤ)) + 2
  have hB : 2 ≤ B := by
    have : (0 : ℤ) ≤ ∑ u : G.Vertex, (G.valence u : ℤ) := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    omega
  let g : G.Vertex → ℤ := fun v ↦ B ^ (M - G.toSimpleGraph.dist v₀ v)
  have hg (v : G.Vertex) : 1 ≤ g v := one_le_pow₀ (by omega)
  have hstep (v : G.Vertex) (hv : v ≠ v₀) : 1 ≤ -G.prinDiv g v := by
    obtain ⟨w₀, hadj, hdist⟩ := G.exists_adj_dist_succ hv
    have hlink : (1 : ℤ) ≤ (G.halfEdgeLink v w₀ : ℤ) := by
      exact_mod_cast G.halfEdgeLink_pos_iff_adj.mpr hadj
    have hlt : G.toSimpleGraph.dist v₀ v < M := G.dist_lt_card_vertex v₀ v
    have hgw₀ : g w₀ = B * g v := by
      have hexp : M - G.toSimpleGraph.dist v₀ w₀ = (M - G.toSimpleGraph.dist v₀ v) + 1 := by omega
      simp only [g, hexp, pow_succ, mul_comm]
    have hsum : B * g v ≤ ∑ w : G.Vertex, (G.halfEdgeLink v w : ℤ) * g w := by
      have h1 := single_le_sum (f := fun w ↦ (G.halfEdgeLink v w : ℤ) * g w)
        (fun w _ ↦ mul_nonneg (Int.natCast_nonneg _) (by have := hg w; omega)) (mem_univ w₀)
      have hBgv : 0 ≤ B * g v := by nlinarith [hg v, hB]
      rw [hgw₀] at h1; nlinarith
    have hval_le : (G.valence v : ℤ) + 2 ≤ B := by
      have := single_le_sum (f := fun u ↦ (G.valence u : ℤ))
        (fun _ _ ↦ Int.natCast_nonneg _) (mem_univ v)
      omega
    have hprin : -G.prinDiv g v =
        (∑ w : G.Vertex, (G.halfEdgeLink v w : ℤ) * g w) - (G.valence v : ℤ) * g v := by
      rw [G.prinDiv_apply, ← sum_neg_distrib,
        sum_congr rfl fun w _ ↦ show -((G.halfEdgeLink v w : ℤ) * (g v - g w)) =
          (G.halfEdgeLink v w : ℤ) * g w - (G.halfEdgeLink v w : ℤ) * g v by ring,
        sum_sub_distrib, ← sum_mul,
        show (∑ w : G.Vertex, (G.halfEdgeLink v w : ℤ)) = (G.valence v : ℤ) by
          exact_mod_cast G.sum_halfEdgeLink_eq_valence v]
    rw [hprin]; nlinarith [hg v]
  let c : ℤ := ∑ u : G.Vertex, |D u|
  have hc : 0 ≤ c := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨D + G.prinDiv (-(c • g)), ⟨-(c • g), by abel⟩, fun v hv ↦ ?_⟩
  have hprin_c : G.prinDiv (-(c • g)) v = c * (-G.prinDiv g v) := by
    rw [map_neg, Pi.neg_apply, ← G.prinDivLinear_apply, map_smul, G.prinDivLinear_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  have habs := single_le_sum (f := fun u ↦ |D u|) (fun _ _ ↦ abs_nonneg _) (mem_univ v)
  have := neg_abs_le (D v)
  rw [Pi.add_apply, hprin_c]; nlinarith [hstep v hv]

private lemma exists_min_fin_lex :
    ∀ {n : ℕ} {α : Type*} (S : Set α) (f : α → Fin n → ℕ), S.Nonempty →
      ∃ x ∈ S, ∀ y ∈ S, ∀ i : Fin n, (∀ j < i, f y j = f x j) → f x i ≤ f y i
  | 0, _, _, _, ⟨x, hx⟩ => ⟨x, hx, fun _ _ i ↦ Fin.elim0 i⟩
  | n + 1, _, S, f, hS => by
    let m := sInf ((fun a ↦ f a 0) '' S)
    obtain ⟨x₀, hx₀, hfx₀⟩ := Nat.sInf_mem (hS.image fun a ↦ f a 0)
    obtain ⟨x, ⟨hxS, hfx0⟩, hmin⟩ :=
      exists_min_fin_lex {a ∈ S | f a 0 = m} (fun a i ↦ f a i.succ) ⟨x₀, hx₀, hfx₀⟩
    refine ⟨x, hxS, fun y hyS i hprev ↦ ?_⟩
    cases i using Fin.cases with
    | zero => exact hfx0 ▸ Nat.sInf_le ⟨y, hyS, rfl⟩
    | succ k =>
      exact hmin y ⟨hyS, (hprev 0 (Fin.succ_pos k)).trans hfx0⟩ k fun j hj ↦
        hprev j.succ (Fin.succ_lt_succ_iff.mpr hj)

private lemma sum_fireSubset_of_subset {A T : Finset G.Vertex} (hAT : A ⊆ T) :
    ∑ u ∈ T, G.fireSubset A u = ∑ u ∈ A, ∑ w ∈ Tᶜ, (G.halfEdgeLink u w : ℤ) := by
  rw [← sum_sdiff hAT, sum_congr rfl fun u hu ↦ G.fireSubset_apply_of_mem hu,
    sum_congr rfl fun u hu ↦ G.fireSubset_apply_of_notMem (mem_sdiff.mp hu).2, sum_neg_distrib]
  have hswap : (∑ u ∈ T \ A, ∑ w ∈ A, (G.halfEdgeLink u w : ℤ)) =
      ∑ u ∈ A, ∑ w ∈ T \ A, (G.halfEdgeLink u w : ℤ) := by
    rw [sum_comm]; exact sum_congr rfl fun u _ ↦ sum_congr rfl fun w _ ↦ by rw [G.halfEdgeLink_comm]
  rw [hswap, add_comm, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  have hdisj : Disjoint (T \ A) Tᶜ :=
    disjoint_left.mpr fun w hw1 hw2 ↦ (mem_compl.mp hw2) (mem_sdiff.mp hw1).1
  have hunion : (T \ A) ∪ Tᶜ = Aᶜ := by
    ext w; simp only [mem_union, mem_sdiff, mem_compl]
    by_cases hwT : w ∈ T
    · simp [hwT]
    · exact ⟨fun _ hwA ↦ hwT (hAT hwA), fun _ ↦ .inr hwT⟩
  rw [← hunion, sum_union hdisj]; ring

/-- **Existence of $v_0$-reduced divisors:** every divisor `D` on a connected dual graph `G` is
linearly equivalent to a $v_0$-reduced divisor. -/
theorem exists_isReducedDiv_linearlyEquiv (v₀ : G.Vertex) (D : G.Vertex → ℤ) :
    ∃ D' : G.Vertex → ℤ, G.LinearlyEquiv D D' ∧ G.IsReducedDiv v₀ D' := by
  let M : ℕ := Fintype.card G.Vertex
  let d : G.Vertex → ℕ := fun u ↦ G.toSimpleGraph.dist v₀ u
  let S : Set (G.Vertex → ℤ) := {D' | G.LinearlyEquiv D D' ∧ ∀ v, v ≠ v₀ → 0 ≤ D' v}
  let T : Fin M → Finset G.Vertex := fun j ↦ univ.filter fun u ↦ j.val + 1 ≤ d u
  let shell : (G.Vertex → ℤ) → Fin M → ℕ := fun D' j ↦ (∑ u ∈ T j, D' u).toNat
  have hshell {D' : G.Vertex → ℤ} (hD' : D' ∈ S) (j : Fin M) :
      (shell D' j : ℤ) = ∑ u ∈ T j, D' u := by
    refine Int.toNat_of_nonneg (sum_nonneg fun u hu ↦ hD'.2 u fun hEq ↦ ?_)
    have hge : j.val + 1 ≤ d u := (mem_filter.mp hu).2
    subst hEq; simp only [d, SimpleGraph.dist_self] at hge; omega
  obtain ⟨D', hD'S, hmin⟩ :=
    exists_min_fin_lex S shell (G.exists_nonneg_off_base_linearlyEquiv v₀ D)
  refine ⟨D', hD'S.1, hD'S.2, fun A hA hv₀A ↦ ?_⟩
  by_contra! hsat
  let D'' : G.Vertex → ℤ := D' - G.fireSubset A
  have hD''_S : D'' ∈ S := by
    refine ⟨hD'S.1.trans ⟨-(fun v ↦ if v ∈ A then 1 else 0), by
        dsimp only [D'']; rw [map_neg, ← G.fireSubset_def]; abel⟩, fun v hv ↦ ?_⟩
    dsimp only [D'']; rw [Pi.sub_apply]
    by_cases hvA : v ∈ A
    · rw [G.fireSubset_apply_of_mem hvA]; linarith [hsat v hvA]
    · rw [G.fireSubset_apply_of_notMem hvA]
      have h1 : 0 ≤ D' v := hD'S.2 v hv
      have h2 : (0 : ℤ) ≤ ∑ w ∈ A, (G.halfEdgeLink v w : ℤ) :=
        sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      omega
  let k₀ : ℕ := (A.image d).min' (hA.image d)
  obtain ⟨u₀, hu₀A, hu₀_dist⟩ := mem_image.mp ((A.image d).min'_mem (hA.image d))
  change d u₀ = k₀ at hu₀_dist
  have hk₀_le : ∀ u ∈ A, k₀ ≤ d u := fun u hu ↦ (A.image d).min'_le (d u) (mem_image_of_mem d hu)
  have hu₀_ne : u₀ ≠ v₀ := fun h ↦ hv₀A (h ▸ hu₀A)
  have hk₀_pos : 0 < k₀ :=
    hu₀_dist ▸ G.toSimpleGraph_connected.pos_dist_of_ne (Ne.symm hu₀_ne)
  have hk₀_lt : k₀ < M := hu₀_dist ▸ G.dist_lt_card_vertex v₀ u₀
  let j₀ : Fin M := ⟨k₀ - 1, by omega⟩
  have hAT (j : Fin M) (hj : j ≤ j₀) : A ⊆ T j := fun u hu ↦
    mem_filter.mpr ⟨mem_univ u, by have := hk₀_le u hu; have : j.val ≤ k₀ - 1 := hj; omega⟩
  have hprev (j : Fin M) (hj : j < j₀) : shell D'' j = shell D' j := by
    have hfire0 : ∑ u ∈ T j, G.fireSubset A u = 0 := by
      rw [G.sum_fireSubset_of_subset (hAT j (le_of_lt hj))]
      refine sum_eq_zero fun u hu ↦ sum_eq_zero fun w hw ↦ ?_
      have hdu := hk₀_le u hu
      have hdw : d w < j.val + 1 := by simpa [T] using mem_compl.mp hw
      have hj_lt : j.val < k₀ - 1 := hj
      have hzero : G.halfEdgeLink u w = 0 := by
        by_contra hne
        have hle := G.dist_le_add_one_of_halfEdgeLink_pos (v₀ := v₀) (Nat.pos_of_ne_zero hne)
        change d u ≤ d w + 1 at hle; omega
      simp [hzero]
    exact Nat.cast_injective (R := ℤ) (by
      rw [hshell hD''_S j, hshell hD'S j]
      simp only [D'', Pi.sub_apply, sum_sub_distrib, hfire0, sub_zero])
  have hlt : shell D'' j₀ < shell D' j₀ := by
    obtain ⟨w₀, hadj, hw₀_dist⟩ := G.exists_adj_dist_succ hu₀_ne
    have hw₀_compl : w₀ ∈ (T j₀)ᶜ := by
      simp only [T, j₀, mem_compl, mem_filter, mem_univ, true_and, not_le]
      change d w₀ + 1 = d u₀ at hw₀_dist; omega
    have hfire_pos : (0 : ℤ) < ∑ u ∈ T j₀, G.fireSubset A u := by
      rw [G.sum_fireSubset_of_subset (hAT j₀ le_rfl)]
      have h1 : (0 : ℤ) < (G.halfEdgeLink u₀ w₀ : ℤ) := by
        exact_mod_cast G.halfEdgeLink_pos_iff_adj.mpr hadj
      have h2 := single_le_sum (f := fun w ↦ (G.halfEdgeLink u₀ w : ℤ))
        (fun _ _ ↦ Int.natCast_nonneg _) hw₀_compl
      have h3 := single_le_sum (f := fun u ↦ ∑ w ∈ (T j₀)ᶜ, (G.halfEdgeLink u w : ℤ))
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ Int.natCast_nonneg _) hu₀A
      linarith
    exact Int.ofNat_lt.mp (by
      rw [hshell hD''_S j₀, hshell hD'S j₀]
      simp only [D'', Pi.sub_apply, sum_sub_distrib]; linarith)
  exact not_lt_of_ge (hmin D'' hD''_S j₀ hprev) hlt

/-- The unique $v_0$-reduced divisor linearly equivalent to `D` on `G`. -/
noncomputable def reducedDiv (v₀ : G.Vertex) (D : G.Vertex → ℤ) : G.Vertex → ℤ :=
  (G.exists_isReducedDiv_linearlyEquiv v₀ D).choose

/-- `G.reducedDiv v₀ D` is linearly equivalent to `D`. -/
theorem reducedDiv_linearlyEquiv (v₀ : G.Vertex) (D : G.Vertex → ℤ) :
    G.LinearlyEquiv D (G.reducedDiv v₀ D) :=
  (G.exists_isReducedDiv_linearlyEquiv v₀ D).choose_spec.1

/-- `G.reducedDiv v₀ D` is $v_0$-reduced. -/
theorem reducedDiv_isReducedDiv (v₀ : G.Vertex) (D : G.Vertex → ℤ) :
    G.IsReducedDiv v₀ (G.reducedDiv v₀ D) :=
  (G.exists_isReducedDiv_linearlyEquiv v₀ D).choose_spec.2

/-- Any $v_0$-reduced divisor linearly equivalent to `D` equals `G.reducedDiv v₀ D`. -/
theorem reducedDiv_eq_of_isReducedDiv {v₀ : G.Vertex} {D D' : G.Vertex → ℤ}
    (hlin : G.LinearlyEquiv D D') (hred : G.IsReducedDiv v₀ D') : G.reducedDiv v₀ D = D' :=
  eq_of_isReducedDiv_of_linearlyEquiv (G.reducedDiv_isReducedDiv v₀ D) hred
    ((G.reducedDiv_linearlyEquiv v₀ D).symm.trans hlin)

/-- Two divisors have the same $v_0$-reduced representative iff they are linearly equivalent. -/
theorem reducedDiv_eq_iff {v₀ : G.Vertex} {D₁ D₂ : G.Vertex → ℤ} :
    G.reducedDiv v₀ D₁ = G.reducedDiv v₀ D₂ ↔ G.LinearlyEquiv D₁ D₂ :=
  ⟨fun h ↦ (G.reducedDiv_linearlyEquiv v₀ D₁).trans (h ▸ (G.reducedDiv_linearlyEquiv v₀ D₂).symm),
    fun h ↦ G.reducedDiv_eq_of_isReducedDiv (h.trans (G.reducedDiv_linearlyEquiv v₀ D₂))
      (G.reducedDiv_isReducedDiv v₀ D₂)⟩

/-- A $v_0$-reduced representative `G.reducedDiv v₀ D` is effective iff its value at `v₀` is
non-negative. -/
theorem reducedDiv_nonneg_iff_base_nonneg (v₀ : G.Vertex) (D : G.Vertex → ℤ) :
    0 ≤ G.reducedDiv v₀ D ↔ 0 ≤ G.reducedDiv v₀ D v₀ :=
  ⟨fun h ↦ h v₀, fun h v ↦ if hv : v = v₀ then hv ▸ h else (G.reducedDiv_isReducedDiv v₀ D).1 v hv⟩

/-- A divisor `D` has non-negative Baker–Norine rank iff its $v_0$-reduced representative is
effective. -/
theorem bakerNorineRank_nonneg_iff_reducedDiv_nonneg (v₀ : G.Vertex) (D : G.Vertex → ℤ) :
    0 ≤ G.bakerNorineRank D ↔ 0 ≤ G.reducedDiv v₀ D := by
  rw [(G.reducedDiv_linearlyEquiv v₀ D).bakerNorineRank_eq,
    (G.reducedDiv_isReducedDiv v₀ D).bakerNorineRank_nonneg_iff,
    G.reducedDiv_nonneg_iff_base_nonneg]

end ReducedDivisorExistence

/-! ### Baker–Norine Riemann–Roch and tree characterization -/

section BakerNorineRiemannRoch

variable {ι : Type v} (G : DualGraph.{u, v} ι)

private lemma exists_peeling_prefix {v₀ : G.Vertex} {D' : G.Vertex → ℤ}
    (hred : G.IsReducedDiv v₀ D') (hv₀ : D' v₀ ≤ -1) :
    ∀ (k : ℕ) (hk : 1 ≤ k), k ≤ Fintype.card G.Vertex →
      ∃ f : Fin k → G.Vertex, Function.Injective f ∧ f ⟨0, by omega⟩ = v₀ ∧
        ∀ i : Fin k,
          D' (f i) ≤ (∑ j ∈ univ.filter (· < i), (G.halfEdgeLink (f i) (f j) : ℤ)) - 1
  | 0, hk, _ => by omega
  | 1, _, _ =>
    ⟨fun _ ↦ v₀, fun _ _ _ ↦ Subsingleton.elim _ _, rfl, fun i ↦ by
      have : univ.filter (· < i) = ∅ := by ext j; simp [Subsingleton.elim j i]
      rw [this, sum_empty, zero_sub]; exact hv₀⟩
  | k + 2, _, hle => by
    obtain ⟨f, hfinj, hf0, hfbound⟩ := exists_peeling_prefix hred hv₀ (k + 1) (by omega) (by omega)
    let S : Finset G.Vertex := univ.image f
    have hSc_ne : Sᶜ.Nonempty := by
      rw [← card_pos]; have := card_add_card_compl S
      rw [card_image_of_injective _ hfinj, card_fin] at this; omega
    obtain ⟨v, hvSc, hvlt⟩ := hred.2 Sᶜ hSc_ne (by
      rw [mem_compl, not_not]; exact mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, hf0⟩)
    have hv_notS : v ∉ S := mem_compl.mp hvSc
    rw [compl_compl] at hvlt
    let f' : Fin (k + 2) → G.Vertex := Fin.snoc (α := fun _ ↦ G.Vertex) f v
    refine ⟨f', ?_, by
        change Fin.snoc (α := fun _ ↦ G.Vertex) f v (Fin.castSucc ⟨0, by omega⟩) = v₀
        rw [Fin.snoc_castSucc, hf0], fun i ↦ ?_⟩
    · intro a b hab
      cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
        simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
      · rfl
      · exact (hv_notS (mem_image.mpr ⟨_, mem_univ _, hab.symm⟩)).elim
      · exact (hv_notS (mem_image.mpr ⟨_, mem_univ _, hab⟩)).elim
      · exact congrArg Fin.castSucc (hfinj hab)
    · cases i using Fin.lastCases with
      | last =>
        simp only [f', Fin.snoc_last]
        have hfilt : univ.filter (· < Fin.last (k + 1)) = univ.image Fin.castSucc := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_image]
          exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨j₀, hj₀⟩ ↦ hj₀ ▸ Fin.castSucc_lt_last j₀⟩
        rw [hfilt, sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
        have hrew : (∑ x : Fin (k + 1),
              (G.halfEdgeLink v (Fin.snoc (α := fun _ ↦ G.Vertex) f v x.castSucc) : ℤ)) =
            ∑ w ∈ S, (G.halfEdgeLink v w : ℤ) := by
          rw [sum_image (fun _ _ _ _ h ↦ hfinj h)]
          exact sum_congr rfl fun x _ ↦ by rw [Fin.snoc_castSucc]
        rw [hrew]; omega
      | cast i₀ =>
        simp only [f', Fin.snoc_castSucc]
        have hfilt : univ.filter (· < i₀.castSucc) = (univ.filter (· < i₀)).image Fin.castSucc := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_image]
          exact ⟨fun hj ↦ ⟨⟨j.val, lt_trans hj i₀.isLt⟩, Fin.lt_def.mp hj, Fin.ext rfl⟩,
            fun ⟨j₀, hj₀, hEq⟩ ↦ hEq ▸ Fin.castSucc_lt_castSucc_iff.mpr hj₀⟩
        rw [hfilt, sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
        have hrew : (∑ x ∈ univ.filter (· < i₀),
              (G.halfEdgeLink (f i₀) (Fin.snoc (α := fun _ ↦ G.Vertex) f v x.castSucc) : ℤ)) =
            ∑ x ∈ univ.filter (· < i₀), (G.halfEdgeLink (f i₀) (f x) : ℤ) :=
          sum_congr rfl fun x _ ↦ by rw [Fin.snoc_castSucc]
        rw [hrew]; exact hfbound i₀

/-- **Dhar peeling for unwinnable divisors:** if `G.bakerNorineRank D = -1`, then `D` is linearly
equivalent to a divisor bounded above by some acyclic orientation divisor `G.orientationDiv σ`. -/
theorem exists_orientationDiv_ge_of_bakerNorineRank_eq_neg_one {D : G.Vertex → ℤ}
    (hD : G.bakerNorineRank D = -1) :
    ∃ D' : G.Vertex → ℤ, G.LinearlyEquiv D D' ∧
      ∃ σ : Fin (Fintype.card G.Vertex) ≃ G.Vertex, D' ≤ G.orientationDiv σ := by
  obtain ⟨v₀⟩ := G.vertexNonempty
  have hv₀ : G.reducedDiv v₀ D v₀ ≤ -1 := by
    have hnot : ¬ 0 ≤ G.bakerNorineRank D := by omega
    rw [G.bakerNorineRank_nonneg_iff_reducedDiv_nonneg v₀ D,
      G.reducedDiv_nonneg_iff_base_nonneg v₀ D] at hnot
    omega
  obtain ⟨f, hfinj, -, hfbound⟩ := G.exists_peeling_prefix (G.reducedDiv_isReducedDiv v₀ D) hv₀
    (Fintype.card G.Vertex) Fintype.card_pos le_rfl
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩)
  refine ⟨G.reducedDiv v₀ D, G.reducedDiv_linearlyEquiv v₀ D, σ, fun v ↦ ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective v
  rw [G.orientationDiv_apply, Equiv.symm_apply_apply]; exact hfbound i

private lemma bakerNorine_riemann_roch_le (hloop : ∀ v, G.halfEdgeLink v v = 0)
    (hgenus : G.genus = 0) (D : G.Vertex → ℤ) :
    divDeg D + 1 - (G.arithmeticGenus : ℤ) ≤
      G.bakerNorineRank D - G.bakerNorineRank (G.canonicalDivisor - D) := by
  let r := G.bakerNorineRank D
  have hr_ge : -1 ≤ r := G.neg_one_le_bakerNorineRank D
  have hnot_le : ¬ r + 1 ≤ G.bakerNorineRank D := by omega
  rw [G.le_bakerNorineRank_iff D (by omega : 0 ≤ r + 1)] at hnot_le
  push Not at hnot_le
  obtain ⟨E, hE, hdegE, hnot_eff⟩ := hnot_le
  obtain ⟨D', hlin, σ, hD'le⟩ := G.exists_orientationDiv_ge_of_bakerNorineRank_eq_neg_one
    ((G.bakerNorineRank_eq_neg_one_iff (D - E)).mpr hnot_eff)
  let F : G.Vertex → ℤ := G.orientationDiv σ - D'
  have hF_nn : 0 ≤ F := fun v ↦ sub_nonneg.mpr (hD'le v)
  have hdegF : divDeg F = r - divDeg D + (G.arithmeticGenus : ℤ) := by
    have hD'deg : divDeg D' = divDeg D - (r + 1) := by rw [← hlin.divDeg_eq, divDeg_sub, hdegE]
    rw [divDeg_sub, G.divDeg_orientationDiv hloop hgenus σ, hD'deg]; ring
  have hlin_dual : G.LinearlyEquiv ((G.canonicalDivisor - D) - F)
      (G.orientationDiv (Fin.revPerm.trans σ) - E) := by
    obtain ⟨f, hf⟩ := hlin
    exact ⟨-f, by
      rw [map_neg, ← hf, ← G.canonicalDivisor_sub_orientationDiv hloop hgenus σ]; dsimp [F]; abel⟩
  have hdual_not : ¬ G.HasEffectiveLinearlyEquiv ((G.canonicalDivisor - D) - F) := by
    rw [← G.bakerNorineRank_nonneg_iff, hlin_dual.bakerNorineRank_eq]
    have := (G.bakerNorineRank_sub_le_of_nonneg (G.orientationDiv (Fin.revPerm.trans σ)) hE).trans
      (G.bakerNorineRank_orientationDiv (Fin.revPerm.trans σ)).le
    omega
  have hlt : G.bakerNorineRank (G.canonicalDivisor - D) < divDeg F := by
    by_contra! hge
    exact hdual_not ((G.le_bakerNorineRank_iff (G.canonicalDivisor - D)
      (divDeg_nonneg_of_nonneg hF_nn)).mp hge F hF_nn rfl)
  omega

/-- **Baker–Norine Riemann–Roch Theorem:** on a loop-free genus-`0` dual graph `G`,
$r_G(D) - r_G(K_G - D) = \deg(D) + 1 - p_a(G)$ for every divisor `D`. -/
theorem bakerNorine_riemann_roch (hloop : ∀ v, G.halfEdgeLink v v = 0) (hgenus : G.genus = 0)
    (D : G.Vertex → ℤ) :
    G.bakerNorineRank D - G.bakerNorineRank (G.canonicalDivisor - D) =
      divDeg D + 1 - (G.arithmeticGenus : ℤ) := by
  have h1 := G.bakerNorine_riemann_roch_le hloop hgenus D
  have h2 := G.bakerNorine_riemann_roch_le hloop hgenus (G.canonicalDivisor - D)
  rw [sub_sub_cancel, divDeg_sub, G.divDeg_canonicalDivisor] at h2; omega

/-- Any divisor with non-negative Baker–Norine rank satisfies $r_G(D) \le \deg(D)$. -/
theorem bakerNorineRank_le_divDeg {D : G.Vertex → ℤ} (h : 0 ≤ G.bakerNorineRank D) :
    G.bakerNorineRank D ≤ divDeg D := by
  have := G.bakerNorineRank_le_max_divDeg D; omega

private lemma exists_cutValence_eq_one_of_linearlyEquiv_single {u v : G.Vertex} (huv : u ≠ v)
    (hlin : G.LinearlyEquiv (Pi.single u 1) (Pi.single v 1)) :
    ∃ A : Finset G.Vertex, u ∈ A ∧ v ∉ A ∧ G.cutValence A = 1 := by
  obtain ⟨f, hf⟩ := hlin
  have hvals : (univ.image f).Nonempty := ⟨f u, mem_image_of_mem f (mem_univ u)⟩
  let m : ℤ := (univ.image f).min' hvals
  have hm_le (w : G.Vertex) : m ≤ f w :=
    (univ.image f).min'_le (f w) (mem_image_of_mem f (mem_univ w))
  let A : Finset G.Vertex := univ.filter fun w ↦ f w = m
  have hA_ne : A.Nonempty := by
    obtain ⟨w, _, hw⟩ := mem_image.mp ((univ.image f).min'_mem hvals)
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
  have hAc_ne : Aᶜ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h
    have hconst : f = Function.const G.Vertex m := funext fun w ↦ by
      have hw : w ∈ A := h ▸ mem_univ w
      exact (mem_filter.mp hw).2
    rw [hconst, G.prinDiv_const] at hf
    have hu := congr_fun hf u; simp [huv] at hu
  have hsum_le : ∑ w ∈ A, G.prinDiv f w ≤ -(G.cutValence A : ℤ) := by
    rw [G.cutValence_def, Nat.cast_sum, ← sum_neg_distrib]
    refine sum_le_sum fun w hw ↦ ?_
    have hfw : f w = m := (mem_filter.mp hw).2
    rw [G.prinDiv_apply, ← sum_add_sum_compl A,
      sum_eq_zero (s := A) fun z hz ↦ by simp [hfw, (mem_filter.mp hz).2], zero_add,
      Nat.cast_sum, ← sum_neg_distrib]
    refine sum_le_sum fun z hz ↦ ?_
    have hne : f z ≠ m := by simpa [A] using hz
    have hdiff : f w - f z ≤ -1 := by have := hm_le z; omega
    nlinarith [Int.natCast_nonneg (G.halfEdgeLink w z)]
  have hsum_eq : ∑ w ∈ A, G.prinDiv f w =
      (if v ∈ A then (1 : ℤ) else 0) - (if u ∈ A then (1 : ℤ) else 0) := by
    rw [← hf]; simp only [Pi.sub_apply, sum_sub_distrib, Pi.single_apply]
    congr 1 <;> simp [Finset.sum_ite_eq']
  have hcut_pos : 0 < G.cutValence A := G.cutValence_pos_of_nonempty_of_compl_nonempty hA_ne hAc_ne
  refine ⟨A, ?_⟩
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;> simp only [huA, hvA, ↓reduceIte] at hsum_eq
  · omega
  · exact ⟨huA, hvA, by omega⟩
  · omega
  · omega

/-- A loop-free dual graph carrying a degree-`1` divisor of Baker–Norine rank `1` has first Betti
number `0` (its underlying graph is a tree). -/
theorem firstBetti_eq_zero_of_bakerNorineRank_eq_one_of_divDeg_eq_one
    (hloop : ∀ v, G.halfEdgeLink v v = 0) {D : G.Vertex → ℤ}
    (hdeg : divDeg D = 1) (hrank : G.bakerNorineRank D = 1) : G.firstBetti = 0 := by
  classical
  have hD_single (v : G.Vertex) : G.LinearlyEquiv D (Pi.single v 1) := by
    obtain ⟨E, hE, hlinE⟩ := (G.le_bakerNorineRank_iff D zero_le_one).mp (by omega)
      (Pi.single v 1) (fun w ↦ by by_cases hw : w = v <;> simp [hw]) (divDeg_single v 1)
    have hEdeg : divDeg E = 0 := by rw [← hlinE.divDeg_eq, divDeg_sub, hdeg, divDeg_single]; omega
    rw [eq_zero_of_nonneg_of_divDeg_eq_zero hE hEdeg] at hlinE
    obtain ⟨f, hf⟩ := hlinE; exact ⟨f, by rw [← hf]; abel⟩
  have hcut1 (u v : G.Vertex) (huv : u ≠ v) :=
    G.exists_cutValence_eq_one_of_linearlyEquiv_single huv ((hD_single u).symm.trans (hD_single v))
  have hlink_le_one (u v : G.Vertex) : G.halfEdgeLink u v ≤ 1 := by
    by_cases huv : u = v
    · subst huv; rw [hloop u]; exact Nat.zero_le 1
    · obtain ⟨A, huA, hvA, hcut⟩ := hcut1 u v huv
      rw [G.cutValence_def] at hcut
      have h1 := single_le_sum (f := fun w ↦ G.halfEdgeLink u w) (fun _ _ ↦ Nat.zero_le _)
        (mem_compl.mpr hvA)
      have h2 := single_le_sum (f := fun x ↦ ∑ w ∈ Aᶜ, G.halfEdgeLink x w)
        (fun _ _ ↦ Nat.zero_le _) huA
      omega
  have hacyc : G.toSimpleGraph.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro u v hadj
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨p⟩
    obtain ⟨A, huA, hvA, hcut⟩ := hcut1 u v hadj.ne
    obtain ⟨d, _, hda, hdb⟩ := p.exists_boundary_dart (A : Set G.Vertex) huA hvA
    have hadj_del : (G.toSimpleGraph.deleteEdges {s(u, v)}).Adj d.fst d.snd := d.adj
    rw [SimpleGraph.deleteEdges_adj] at hadj_del
    have hpair_ne : (u, v) ≠ (d.fst, d.snd) := fun h ↦ by
      have ⟨h1, h2⟩ := Prod.mk.inj h; exact hadj_del.2 (by simp [← h1, ← h2])
    have huv_pos := G.halfEdgeLink_pos_iff_adj.mpr (G.toSimpleGraph_adj.mp hadj).2
    have hab_pos := G.halfEdgeLink_pos_iff_adj.mpr (G.toSimpleGraph_adj.mp hadj_del.1).2
    have hsum_ge : G.halfEdgeLink u v + G.halfEdgeLink d.fst d.snd ≤ G.cutValence A := by
      rw [G.cutValence_def, ← sum_product']
      have hsub : ({(u, v), (d.fst, d.snd)} : Finset (G.Vertex × G.Vertex)) ⊆ A ×ˢ Aᶜ := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact mem_product.mpr ⟨huA, mem_compl.mpr hvA⟩
        · rw [mem_singleton.mp hx]; exact mem_product.mpr ⟨hda, mem_compl.mpr hdb⟩
      have hle := sum_le_sum_of_subset_of_nonneg (f := fun x : G.Vertex × G.Vertex ↦
        G.halfEdgeLink x.1 x.2) hsub fun _ _ _ ↦ Nat.zero_le _
      rwa [sum_pair hpair_ne] at hle
    omega
  have hcard_tree : G.toSimpleGraph.edgeSet.ncard + 1 = Fintype.card G.Vertex := by
    have := SimpleGraph.IsTree.ncard_edgeSet_add_one ⟨G.toSimpleGraph_connected, hacyc⟩
    rwa [Nat.card_eq_fintype_card] at this
  have hends_inj : Function.Injective G.ends := by
    intro e₁ e₂ hEq; by_contra hne
    have hpair (i : Fin 2) (h0 : G.endpoint e₂ i = G.endpoint e₁ 0)
        (h1 : G.endpoint e₂ i.rev = G.endpoint e₁ 1) :
        2 ≤ G.halfEdgeLink (G.endpoint e₁ 0) (G.endpoint e₁ 1) := by
      rw [G.halfEdgeLink_def]
      calc 2 = #({(e₁, (0 : Fin 2)), (e₂, i)} : Finset (G.Edge × Fin 2)) :=
            (card_pair fun h ↦ hne (congrArg Prod.fst h)).symm
        _ ≤ _ := card_le_card fun x hx ↦ by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [h0, h1]
    rw [G.ends_def, G.ends_def, Sym2.eq_iff] at hEq
    have hge2 : 2 ≤ G.halfEdgeLink (G.endpoint e₁ 0) (G.endpoint e₁ 1) := by
      rcases hEq with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact hpair 0 h0.symm h1.symm
      · exact hpair 1 h0.symm h1.symm
    have := hlink_le_one (G.endpoint e₁ 0) (G.endpoint e₁ 1); omega
  have hends_range : Set.range G.ends = G.toSimpleGraph.edgeSet := by
    ext s; refine ⟨?_, fun hs ↦ ?_⟩
    · rintro ⟨e, rfl⟩
      rw [G.ends_def, SimpleGraph.mem_edgeSet]
      exact G.toSimpleGraph_adj.mpr
        ⟨(G.halfEdgeLink_self_eq_zero_iff.mp (hloop (G.endpoint e 0)) e rfl).symm,
          G.adj_iff.mpr ⟨e, .inl ⟨rfl, rfl⟩⟩⟩
    · induction s using Sym2.ind with
      | h u v =>
        obtain ⟨e, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ :=
          G.adj_iff.mp (G.toSimpleGraph_adj.mp (SimpleGraph.mem_edgeSet _ |>.mp hs)).2
        · exact ⟨e, by rw [G.ends_def, h0, h1]⟩
        · exact ⟨e, by rw [G.ends_def, h0, h1, Sym2.eq_swap]⟩
  have hcard_edge : Fintype.card G.Edge = G.toSimpleGraph.edgeSet.ncard := by
    rw [← hends_range, Set.ncard_range_of_injective hends_inj, Nat.card_eq_fintype_card]
  have := G.firstBetti_add_card_vertex; omega

end BakerNorineRiemannRoch

/-! ### Base locus, single-point rank drop, and isomorphism invariance -/

section BaseLocusAndIso

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- The base locus $\mathrm{Bs}(|D|_G)$ of `D`: vertices `v` whose subtraction preserves
`G.bakerNorineRank D`. -/
def baseLocus (D : G.Vertex → ℤ) : Set G.Vertex :=
  {v | G.bakerNorineRank (D - Pi.single v 1) = G.bakerNorineRank D}

/-- Definitional equality for `DualGraph.baseLocus`. -/
lemma baseLocus_def (D : G.Vertex → ℤ) :
    G.baseLocus D = {v | G.bakerNorineRank (D - Pi.single v 1) = G.bakerNorineRank D} := rfl

/-- Membership characterization for the base locus `G.baseLocus D`. -/
@[simp, grind =]
lemma mem_baseLocus_iff (D : G.Vertex → ℤ) (v : G.Vertex) :
    v ∈ G.baseLocus D ↔ G.bakerNorineRank (D - Pi.single v 1) = G.bakerNorineRank D := Iff.rfl

/-- Subtracting a single vertex never increases the Baker–Norine rank. -/
theorem bakerNorineRank_sub_single_le (D : G.Vertex → ℤ) (v : G.Vertex) :
    G.bakerNorineRank (D - Pi.single v 1) ≤ G.bakerNorineRank D :=
  G.bakerNorineRank_sub_le_of_nonneg D fun w ↦ by by_cases hw : w = v <;> simp [hw]

/-- Subtracting a single vertex decreases the Baker–Norine rank by at most `1`. -/
theorem bakerNorineRank_sub_one_le_sub_single (D : G.Vertex → ℤ) (v : G.Vertex) :
    G.bakerNorineRank D - 1 ≤ G.bakerNorineRank (D - Pi.single v 1) := by
  by_cases hr : 1 ≤ G.bakerNorineRank D
  · rw [G.le_bakerNorineRank_iff (D - Pi.single v 1) (by omega)]
    intro E hE hdegE
    have hEP_nn : 0 ≤ E + Pi.single v 1 := fun w ↦ by
      have hEw : (0 : ℤ) ≤ E w := hE w
      by_cases hw : w = v
      · simp only [hw, Pi.zero_apply, Pi.add_apply, Pi.single_eq_same]
        have hEv : (0 : ℤ) ≤ E v := hE v; omega
      · simp only [Pi.zero_apply, Pi.add_apply, Pi.single_eq_of_ne hw, add_zero]
        exact hEw
    have hEP_deg : divDeg (E + Pi.single v 1) = G.bakerNorineRank D := by
      rw [divDeg_add, hdegE, divDeg_single]; omega
    have heff :=
      (G.le_bakerNorineRank_iff D (by omega)).mp le_rfl (E + Pi.single v 1) hEP_nn hEP_deg
    have hrew : (D - Pi.single v 1) - E = D - (E + Pi.single v 1) := by abel
    rwa [hrew]
  · have := G.neg_one_le_bakerNorineRank (D - Pi.single v 1); omega

/-- A vertex `v` lies outside `G.baseLocus D` iff subtracting `Pi.single v 1` drops the rank by
exactly `1`. -/
theorem not_mem_baseLocus_iff (D : G.Vertex → ℤ) (v : G.Vertex) :
    v ∉ G.baseLocus D ↔ G.bakerNorineRank (D - Pi.single v 1) = G.bakerNorineRank D - 1 := by
  rw [G.mem_baseLocus_iff]
  have h1 := G.bakerNorineRank_sub_single_le D v
  have h2 := G.bakerNorineRank_sub_one_le_sub_single D v
  omega

/-- If `D` has a non-base-point, then `0 ≤ G.bakerNorineRank D`. -/
theorem bakerNorineRank_nonneg_of_not_mem_baseLocus {D : G.Vertex → ℤ} {v : G.Vertex}
    (hv : v ∉ G.baseLocus D) : 0 ≤ G.bakerNorineRank D := by
  have h1 := (G.not_mem_baseLocus_iff D v).mp hv
  have h2 := G.neg_one_le_bakerNorineRank (D - Pi.single v 1); omega

/-- Every vertex belongs to the base locus of an unwinnable divisor (`G.bakerNorineRank D = -1`). -/
theorem mem_baseLocus_of_bakerNorineRank_eq_neg_one {D : G.Vertex → ℤ}
    (h : G.bakerNorineRank D = -1) (v : G.Vertex) : v ∈ G.baseLocus D := by
  by_contra hv; have := G.bakerNorineRank_nonneg_of_not_mem_baseLocus hv; omega

variable {G} in
/-- Linearly equivalent divisors have the same base locus. -/
theorem LinearlyEquiv.baseLocus_eq {D₁ D₂ : G.Vertex → ℤ} (h : G.LinearlyEquiv D₁ D₂) :
    G.baseLocus D₁ = G.baseLocus D₂ := by
  ext v
  simp only [mem_baseLocus_iff, h.bakerNorineRank_eq,
    (h.sub (LinearlyEquiv.refl G (Pi.single v 1))).bakerNorineRank_eq]

variable {G} {H : DualGraph.{u', v} ι}

/-- Dual-graph isomorphisms preserve half-edge link multiplicities. -/
theorem Iso.halfEdgeLink_vertexEquiv (f : G.Iso H) (u w : G.Vertex) :
    H.halfEdgeLink (f.vertexEquiv u) (f.vertexEquiv w) = G.halfEdgeLink u w := by
  simp only [halfEdgeLink_def, card_filter, Fintype.sum_prod_type]
  rw [← f.edgeEquiv.sum_comp]
  refine sum_congr rfl fun e _ ↦ ?_
  rcases Sym2.eq_iff.mp (f.mk_endpoint_edgeEquiv e) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [Fin.sum_univ_two, h0, h1, add_comm, -sum_boole]

/-- Pulling back a potential along a dual-graph isomorphism commutes with `prinDiv`. -/
theorem Iso.prinDiv_comp (f : G.Iso H) (φ : H.Vertex → ℤ) :
    G.prinDiv (φ ∘ f.vertexEquiv) = (H.prinDiv φ) ∘ f.vertexEquiv := by
  ext v; simp only [Function.comp_apply, prinDiv_apply]
  rw [← f.vertexEquiv.sum_comp]
  exact sum_congr rfl fun w _ ↦ by rw [f.halfEdgeLink_vertexEquiv]

/-- Pulling back divisors along a dual-graph isomorphism preserves linear equivalence. -/
theorem Iso.linearlyEquiv_comp_iff (f : G.Iso H) (D₁ D₂ : H.Vertex → ℤ) :
    G.LinearlyEquiv (D₁ ∘ f.vertexEquiv) (D₂ ∘ f.vertexEquiv) ↔ H.LinearlyEquiv D₁ D₂ := by
  simp only [linearlyEquiv_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g ∘ f.vertexEquiv.symm, ?_⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ ∘ f.vertexEquiv, ?_⟩⟩
  · ext w; obtain ⟨v, rfl⟩ := f.vertexEquiv.surjective w
    have hcomp : (g ∘ f.vertexEquiv.symm) ∘ f.vertexEquiv = g := funext fun u ↦ by simp
    have hv := congr_fun (f.prinDiv_comp (g ∘ f.vertexEquiv.symm)) v
    rw [hcomp] at hv
    simpa [Function.comp_apply] using (congr_fun hg v).trans hv
  · rw [f.prinDiv_comp, ← hφ]; rfl

/-- Pulling back a divisor along a dual-graph isomorphism preserves `HasEffectiveLinearlyEquiv`. -/
theorem Iso.hasEffectiveLinearlyEquiv_comp_iff (f : G.Iso H) (D : H.Vertex → ℤ) :
    G.HasEffectiveLinearlyEquiv (D ∘ f.vertexEquiv) ↔ H.HasEffectiveLinearlyEquiv D := by
  simp only [hasEffectiveLinearlyEquiv_iff]
  refine ⟨fun ⟨E, hE, hlin⟩ ↦ ⟨E ∘ f.vertexEquiv.symm, fun _ ↦ hE _,
      (f.linearlyEquiv_comp_iff D _).mp (by simpa [Function.comp_assoc] using hlin)⟩,
    fun ⟨E, hE, hlin⟩ ↦ ⟨E ∘ f.vertexEquiv, fun _ ↦ hE _, (f.linearlyEquiv_comp_iff D E).mpr hlin⟩⟩

/-- Dual-graph isomorphisms preserve the Baker–Norine rank of divisors. -/
theorem Iso.bakerNorineRank_comp (f : G.Iso H) (D : H.Vertex → ℤ) :
    G.bakerNorineRank (D ∘ f.vertexEquiv) = H.bakerNorineRank D := by
  have hset : G.bakerNorineRankSet (D ∘ f.vertexEquiv) = H.bakerNorineRankSet D := by
    ext r; simp only [mem_bakerNorineRankSet_iff]
    refine and_congr_right' ⟨fun h E hE hdegE ↦ ?_, fun h E hE hdegE ↦ ?_⟩
    · have hdeg' : divDeg (E ∘ f.vertexEquiv) = (r.toNat : ℤ) := by
        simp only [divDeg_def, Function.comp_apply]
        rw [f.vertexEquiv.sum_comp, ← divDeg_def, hdegE]
      exact (f.hasEffectiveLinearlyEquiv_comp_iff (D - E)).mp
        (h (E ∘ f.vertexEquiv) (fun _ ↦ hE _) hdeg')
    · have hdeg' : divDeg (E ∘ f.vertexEquiv.symm) = (r.toNat : ℤ) := by
        simp only [divDeg_def, Function.comp_apply]
        rw [f.vertexEquiv.symm.sum_comp, ← divDeg_def, hdegE]
      have heff := (f.hasEffectiveLinearlyEquiv_comp_iff (D - E ∘ f.vertexEquiv.symm)).mpr
        (h (E ∘ f.vertexEquiv.symm) (fun _ ↦ hE _) hdeg')
      have hrew : (D - E ∘ f.vertexEquiv.symm) ∘ f.vertexEquiv = D ∘ f.vertexEquiv - E := by
        ext v; simp
      rwa [hrew] at heff
  rw [bakerNorineRank_def, bakerNorineRank_def, hset]

end BaseLocusAndIso

/-! ### Virtual loopless dual graph and Amini–Caporaso vertex-weighted rank -/

section VirtualLoopless

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- The virtual loopless genus-`0` dual graph $\bar{G}^\bullet$ associated to `G`: every vertex `v`
receives `G.genus v` loops and every loop (original or added) is subdivided by inserting a
bivalent genus-`0` midpoint vertex joined to its anchor by two parallel edges. -/
abbrev virtualLoopless : DualGraph.{u, v} ι where
  Vertex := G.Vertex ⊕
    ({e : G.Edge // G.endpoint e 0 = G.endpoint e 1} ⊕ Σ v : G.Vertex, Fin (G.genus v))
  Edge := {e : G.Edge // G.endpoint e 0 ≠ G.endpoint e 1} ⊕
    (({e : G.Edge // G.endpoint e 0 = G.endpoint e 1} ⊕ Σ v : G.Vertex, Fin (G.genus v)) × Fin 2)
  endpoint e i := match e with
    | Sum.inl e₀ => Sum.inl (G.endpoint e₀.1 i)
    | Sum.inr (m, _) =>
      if i = 0 then Sum.inl (Sum.elim (fun e₀ ↦ G.endpoint e₀.1 0) Sigma.fst m) else Sum.inr m
  genus _ := 0
  marking a := Sum.inl (G.marking a)
  connected x y := by
    have hconn {M : Type u} {r : G.Vertex ⊕ M → G.Vertex ⊕ M → Prop} (anchor : M → G.Vertex)
        (hG : ∀ e : G.Edge, G.endpoint e 0 ≠ G.endpoint e 1 →
          r (Sum.inl (G.endpoint e 0)) (Sum.inl (G.endpoint e 1)) ∧
            r (Sum.inl (G.endpoint e 1)) (Sum.inl (G.endpoint e 0)))
        (hM : ∀ m : M, r (Sum.inl (anchor m)) (Sum.inr m) ∧ r (Sum.inr m) (Sum.inl (anchor m)))
        (a b : G.Vertex ⊕ M) : Relation.ReflTransGen r a b := by
      have hinl : ∀ v w : G.Vertex, Relation.ReflTransGen r (Sum.inl v) (Sum.inl w) := by
        intro v w
        induction G.connected v w with
        | refl => exact .refl
        | @tail p q _ hpq ih =>
          obtain ⟨e, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hpq
          · by_cases heq : G.endpoint e 0 = G.endpoint e 1
            · exact (h0.symm.trans (heq.trans h1)) ▸ ih
            · exact ih.tail (h0 ▸ h1 ▸ (hG e heq).1)
          · by_cases heq : G.endpoint e 0 = G.endpoint e 1
            · exact (h1.symm.trans (heq.symm.trans h0)) ▸ ih
            · exact ih.tail (h0 ▸ h1 ▸ (hG e heq).2)
      cases a with
      | inl va =>
        cases b with
        | inl vb => exact hinl va vb
        | inr mb => exact (hinl va (anchor mb)).trans (.single (hM mb).1)
      | inr ma =>
        cases b with
        | inl vb => exact (Relation.ReflTransGen.single (hM ma).2).trans (hinl (anchor ma) vb)
        | inr mb =>
          exact (Relation.ReflTransGen.single (hM ma).2).trans
            ((hinl (anchor ma) (anchor mb)).trans (Relation.ReflTransGen.single (hM mb).1))
    exact hconn (Sum.elim (fun e₀ ↦ G.endpoint e₀.1 0) Sigma.fst)
      (fun e hne ↦ ⟨⟨Sum.inl ⟨e, hne⟩, .inl ⟨rfl, rfl⟩⟩, ⟨Sum.inl ⟨e, hne⟩, .inr ⟨rfl, rfl⟩⟩⟩)
      (fun m ↦ ⟨⟨Sum.inr (m, 0), .inl ⟨rfl, rfl⟩⟩, ⟨Sum.inr (m, 0), .inr ⟨rfl, rfl⟩⟩⟩) x y

/-- The virtual loopless dual graph `G.virtualLoopless` has no self-loops. -/
theorem halfEdgeLink_virtualLoopless_self (u : G.virtualLoopless.Vertex) :
    G.virtualLoopless.halfEdgeLink u u = 0 := by
  rw [G.virtualLoopless.halfEdgeLink_self_eq_zero_iff]
  rintro (⟨e, hne⟩ | ⟨m, k⟩) h0 h1
  · exact hne (Sum.inl.inj (h0.trans h1.symm))
  · exact Sum.inl_ne_inr (h0.trans h1.symm)

/-- Every vertex of `G.virtualLoopless` has genus `0`. -/
theorem genus_virtualLoopless : G.virtualLoopless.genus = 0 := rfl

/-- Half-edge link between distinct original vertices is unchanged in `G.virtualLoopless`. -/
lemma halfEdgeLink_virtualLoopless_inl_inl {v w : G.Vertex} (hvw : v ≠ w) :
    G.virtualLoopless.halfEdgeLink (Sum.inl v) (Sum.inl w) = G.halfEdgeLink v w := by
  rw [G.virtualLoopless.halfEdgeLink_def, G.halfEdgeLink_def, card_filter, card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type, add_comm,
    sum_eq_zero (fun _ _ ↦ by rw [Fin.sum_univ_two]; simp), zero_add]
  have hsub : (∑ e : {e : G.Edge // G.endpoint e 0 ≠ G.endpoint e 1},
        ∑ i : Fin 2, if G.virtualLoopless.endpoint (Sum.inl e) i = Sum.inl v ∧
          G.virtualLoopless.endpoint (Sum.inl e) i.rev = Sum.inl w then 1 else 0) =
      ∑ e ∈ univ.filter (fun e : G.Edge ↦ G.endpoint e 0 ≠ G.endpoint e 1),
        ∑ i : Fin 2, if G.endpoint e i = v ∧ G.endpoint e i.rev = w then 1 else 0 :=
    (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp).trans
      (sum_subtype (univ.filter fun e : G.Edge ↦ G.endpoint e 0 ≠ G.endpoint e 1) (fun _ ↦ by simp)
        (fun e ↦ ∑ i : Fin 2, if G.endpoint e i = v ∧ G.endpoint e i.rev = w then 1 else 0)).symm
  dsimp only; rw [hsub]; symm
  rw [← sum_filter_add_sum_filter_not univ (fun e : G.Edge ↦ G.endpoint e 0 ≠ G.endpoint e 1),
    add_comm, sum_eq_zero (fun e he ↦ by
      have heq : G.endpoint e 0 = G.endpoint e 1 := not_not.mp (mem_filter.mp he).2
      rw [Fin.sum_univ_two]
      simp [show ¬ (G.endpoint e 0 = v ∧ G.endpoint e 1 = w) from
          fun ⟨a, b⟩ ↦ hvw (a.symm.trans (heq.trans b)),
        show ¬ (G.endpoint e 1 = v ∧ G.endpoint e 0 = w) from
          fun ⟨a, b⟩ ↦ hvw (a.symm.trans (heq.symm.trans b))]), zero_add]

/-- Added virtual midpoint vertices in `G.virtualLoopless` have no edges between them. -/
lemma halfEdgeLink_virtualLoopless_inr_inr
    (m₁ m₂ : {e : G.Edge // G.endpoint e 0 = G.endpoint e 1} ⊕ Σ v : G.Vertex, Fin (G.genus v)) :
    G.virtualLoopless.halfEdgeLink (Sum.inr m₁) (Sum.inr m₂) = 0 := by
  rw [G.virtualLoopless.halfEdgeLink_def, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨e | ⟨m, k⟩, i⟩ _ ⟨h1, h2⟩
  · exact Sum.inl_ne_inr h1
  · fin_cases i <;> [exact Sum.inl_ne_inr h1; exact Sum.inl_ne_inr h2]

/-- Each virtual midpoint vertex in `G.virtualLoopless` is linked by `2` edges to its anchor vertex
and `0` edges to all other original vertices. -/
lemma halfEdgeLink_virtualLoopless_inr_inl
    (m : {e : G.Edge // G.endpoint e 0 = G.endpoint e 1} ⊕ Σ v : G.Vertex, Fin (G.genus v))
    (v : G.Vertex) :
    G.virtualLoopless.halfEdgeLink (Sum.inr m) (Sum.inl v) =
      if Sum.elim (fun e₀ ↦ G.endpoint e₀.1 0) Sigma.fst m = v then 2 else 0 := by
  rw [G.virtualLoopless.halfEdgeLink_def, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type,
    sum_eq_zero (fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp), zero_add, Fintype.sum_prod_type]
  have hinner (m' : {e : G.Edge // G.endpoint e 0 = G.endpoint e 1} ⊕
      Σ u : G.Vertex, Fin (G.genus u)) (k : Fin 2) :
      (∑ i : Fin 2, if G.virtualLoopless.endpoint (Sum.inr (m', k)) i = Sum.inr m ∧
          G.virtualLoopless.endpoint (Sum.inr (m', k)) i.rev = Sum.inl v then 1 else 0) =
        if m' = m ∧ Sum.elim (fun e₀ ↦ G.endpoint e₀.1 0) Sigma.fst m' = v then 1 else 0 := by
    rw [Fin.sum_univ_two]; simp
  rw [sum_congr rfl fun m' _ ↦ sum_congr rfl fun k _ ↦ hinner m' k]
  by_cases hv : Sum.elim (fun e₀ ↦ G.endpoint e₀.1 0) Sigma.fst m = v
  · simp only [hv, ↓reduceIte]
    rw [sum_eq_single m (fun _ _ hne ↦ by simp [hne]) (fun hm ↦ (hm (mem_univ m)).elim)]; simp [hv]
  · simp only [hv, ↓reduceIte]
    refine sum_eq_zero fun m' _ ↦ sum_eq_zero fun _ _ ↦ ?_
    by_cases hm' : m' = m
    · subst hm'; simp [hv]
    · simp [hm']

/-- Every added virtual midpoint vertex of `G.virtualLoopless` has valence `2`. -/
lemma valence_virtualLoopless_inr
    (m : {e : G.Edge // G.endpoint e 0 = G.endpoint e 1} ⊕ Σ v : G.Vertex, Fin (G.genus v)) :
    G.virtualLoopless.valence (Sum.inr m) = 2 := by
  rw [← G.virtualLoopless.sum_halfEdgeLink_eq_valence, Fintype.sum_sum_type,
    sum_eq_zero (fun m' _ ↦ G.halfEdgeLink_virtualLoopless_inr_inr m m'), add_zero,
    sum_congr rfl fun v _ ↦ G.halfEdgeLink_virtualLoopless_inr_inl m v]; simp

/-- Every original vertex `v` has valence `G.valence v + 2 * G.genus v` in `G.virtualLoopless`. -/
lemma valence_virtualLoopless_inl (v : G.Vertex) :
    G.virtualLoopless.valence (Sum.inl v) = G.valence v + 2 * G.genus v := by
  rw [← G.virtualLoopless.sum_halfEdgeLink_eq_valence, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : (∑ w : G.Vertex, G.virtualLoopless.halfEdgeLink (Sum.inl v) (Sum.inl w)) =
      G.valence v - G.halfEdgeLink v v := by
    rw [← add_sum_erase univ _ (mem_univ v), G.halfEdgeLink_virtualLoopless_self, zero_add,
      sum_congr rfl fun w hw ↦ G.halfEdgeLink_virtualLoopless_inl_inl (ne_of_mem_erase hw).symm]
    have htot := G.sum_halfEdgeLink_eq_valence v
    rw [← add_sum_erase univ _ (mem_univ v)] at htot; omega
  have h2 : (∑ e : {e : G.Edge // G.endpoint e 0 = G.endpoint e 1},
      G.virtualLoopless.halfEdgeLink (Sum.inl v) (Sum.inr (Sum.inl e))) = G.halfEdgeLink v v := by
    rw [sum_congr rfl fun e _ ↦ by
        rw [G.virtualLoopless.halfEdgeLink_comm, G.halfEdgeLink_virtualLoopless_inr_inl,
          Sum.elim_inl],
      ← sum_subtype (univ.filter fun e : G.Edge ↦ G.endpoint e 0 = G.endpoint e 1) (fun _ ↦ by simp)
        (fun e ↦ if G.endpoint e 0 = v then 2 else 0),
      G.halfEdgeLink_def, card_filter, Fintype.sum_prod_type]
    symm
    rw [← sum_filter_add_sum_filter_not univ (fun e : G.Edge ↦ G.endpoint e 0 = G.endpoint e 1),
      add_comm, sum_eq_zero (fun e he ↦ by
        have hne : G.endpoint e 0 ≠ G.endpoint e 1 := (mem_filter.mp he).2
        rw [Fin.sum_univ_two]
        simp [show ¬ (G.endpoint e 0 = v ∧ G.endpoint e 1 = v) from
            fun ⟨a, b⟩ ↦ hne (a.trans b.symm),
          show ¬ (G.endpoint e 1 = v ∧ G.endpoint e 0 = v) from
            fun ⟨a, b⟩ ↦ hne (b.trans a.symm)]),
      zero_add]
    exact sum_congr rfl fun e he ↦ by
      have heq : G.endpoint e 0 = G.endpoint e 1 := (mem_filter.mp he).2
      rw [Fin.sum_univ_two]; by_cases hv0 : G.endpoint e 0 = v <;> simp [hv0, ← heq]
  have h3 : (∑ p : Σ u : G.Vertex, Fin (G.genus u),
      G.virtualLoopless.halfEdgeLink (Sum.inl v) (Sum.inr (Sum.inr p))) = 2 * G.genus v := by
    rw [sum_congr rfl fun p _ ↦ by
        rw [G.virtualLoopless.halfEdgeLink_comm, G.halfEdgeLink_virtualLoopless_inr_inl,
          Sum.elim_inr],
      Fintype.sum_sigma,
      sum_eq_single v (fun _ _ huv ↦ by simp [huv]) (fun h ↦ (h (mem_univ v)).elim)]
    simp [mul_comm]
  have hle : G.halfEdgeLink v v ≤ G.valence v :=
    G.sum_halfEdgeLink_eq_valence v ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v)
  rw [h1, h2, h3]; omega

/-- Zero-extension of divisors from `G` to `G.virtualLoopless`. -/
def virtualExtend : (G.Vertex → ℤ) →ₗ[ℤ] (G.virtualLoopless.Vertex → ℤ) where
  toFun D := Sum.elim D 0
  map_add' _ _ := by ext (_ | _) <;> simp
  map_smul' _ _ := by ext (_ | _) <;> simp

/-- Definitional equality for `DualGraph.virtualExtend`. -/
lemma virtualExtend_def (D : G.Vertex → ℤ) : G.virtualExtend D = Sum.elim D 0 := rfl

/-- Evaluation of `G.virtualExtend D` at an original vertex `Sum.inl v`. -/
@[simp, grind =]
lemma virtualExtend_apply_inl (D : G.Vertex → ℤ) (v : G.Vertex) :
    G.virtualExtend D (Sum.inl v) = D v := rfl

/-- Evaluation of `G.virtualExtend D` at an added midpoint vertex `Sum.inr m`. -/
@[simp, grind =]
lemma virtualExtend_apply_inr (D : G.Vertex → ℤ)
    (m : {e : G.Edge // G.endpoint e 0 = G.endpoint e 1} ⊕ Σ v : G.Vertex, Fin (G.genus v)) :
    G.virtualExtend D (Sum.inr m) = 0 := rfl

/-- Zero-extension preserves total divisor degree. -/
@[simp, grind =]
theorem divDeg_virtualExtend (D : G.Vertex → ℤ) : divDeg (G.virtualExtend D) = divDeg D := by
  rw [divDeg_def, divDeg_def, Fintype.sum_sum_type, add_comm,
    sum_eq_zero (fun m (_ : m ∈ univ) ↦ G.virtualExtend_apply_inr D m), zero_add]; rfl

/-- Zero-extension carries a point mass `Pi.single v n` to `Pi.single (Sum.inl v) n`. -/
@[simp, grind =]
lemma virtualExtend_single (v : G.Vertex) (n : ℤ) :
    G.virtualExtend (Pi.single v n) = Pi.single (Sum.inl v) n := by
  ext (w | m)
  · by_cases hw : w = v <;> simp [hw, G.virtualExtend_apply_inl]
  · simp [G.virtualExtend_apply_inr]

/-- Zero-extension of a divisor is effective iff the original divisor is effective. -/
lemma virtualExtend_nonneg_iff {D : G.Vertex → ℤ} : 0 ≤ G.virtualExtend D ↔ 0 ≤ D :=
  ⟨fun h v ↦ h (Sum.inl v), fun h x ↦ by cases x with | inl v => exact h v | inr _ => exact le_rfl⟩

/-- Zero-extension sends `G.canonicalDivisor` to `G.virtualLoopless.canonicalDivisor`. -/
@[simp, grind =]
theorem virtualExtend_canonicalDivisor :
    G.virtualExtend G.canonicalDivisor = G.virtualLoopless.canonicalDivisor := by
  ext (v | m)
  · simp only [canonicalDivisor_apply, G.valence_virtualLoopless_inl v]
    change 2 * (G.genus v : ℤ) - 2 + (G.valence v : ℤ) =
      2 * (0 : ℤ) - 2 + ((G.valence v + 2 * G.genus v : ℕ) : ℤ)
    push_cast; ring
  · simp only [canonicalDivisor_apply, G.valence_virtualLoopless_inr m]
    change (0 : ℤ) = 2 * (0 : ℤ) - 2 + (2 : ℤ); ring

/-- The virtual loopless dual graph `G.virtualLoopless` has the same arithmetic genus as `G`. -/
theorem arithmeticGenus_virtualLoopless :
    G.virtualLoopless.arithmeticGenus = G.arithmeticGenus := by
  have h := G.virtualLoopless.divDeg_canonicalDivisor
  rw [← G.virtualExtend_canonicalDivisor, G.divDeg_virtualExtend, G.divDeg_canonicalDivisor] at h
  omega

/-- Zero-extension of a principal divisor `G.prinDiv f` equals the principal divisor on
`G.virtualLoopless` of the pulled-back potential assigning each midpoint its anchor value. -/
theorem virtualExtend_prinDiv (f : G.Vertex → ℤ) :
    G.virtualExtend (G.prinDiv f) =
      G.virtualLoopless.prinDiv
        (Sum.elim f fun m ↦ f (Sum.elim (fun e ↦ G.endpoint e.1 0) Sigma.fst m)) := by
  ext (v | m)
  · rw [virtualExtend_apply_inl, G.prinDiv_apply, G.virtualLoopless.prinDiv_apply,
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hmid : (∑ m, (G.virtualLoopless.halfEdgeLink (Sum.inl v) (Sum.inr m) : ℤ) *
        (f v - f (Sum.elim (fun e ↦ G.endpoint e.1 0) Sigma.fst m))) = 0 :=
      sum_eq_zero fun m _ ↦ by
        rw [G.virtualLoopless.halfEdgeLink_comm, G.halfEdgeLink_virtualLoopless_inr_inl]
        by_cases hv : Sum.elim (fun e ↦ G.endpoint e.1 0) Sigma.fst m = v <;> simp [hv]
    rw [hmid, add_zero]
    exact sum_congr rfl fun w _ ↦ by
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [G.halfEdgeLink_virtualLoopless_inl_inl hvw]
  · rw [virtualExtend_apply_inr, G.virtualLoopless.prinDiv_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sum_eq_zero (fun w _ ↦ by
        rw [G.halfEdgeLink_virtualLoopless_inr_inl]
        by_cases hw : Sum.elim (fun e ↦ G.endpoint e.1 0) Sigma.fst m = w <;> simp [hw]),
      sum_eq_zero (fun m' _ ↦ by simp [G.halfEdgeLink_virtualLoopless_inr_inr]), add_zero]

/-- Zero-extension maps `G.prinSubmodule` into `G.virtualLoopless.prinSubmodule`. -/
theorem virtualExtend_mem_prinSubmodule {d : G.Vertex → ℤ} (hd : d ∈ G.prinSubmodule) :
    G.virtualExtend d ∈ G.virtualLoopless.prinSubmodule := by
  obtain ⟨f, rfl⟩ := G.mem_prinSubmodule_iff.mp hd
  exact G.virtualLoopless.mem_prinSubmodule_iff.mpr ⟨_, (G.virtualExtend_prinDiv f).symm⟩

variable {G} in
/-- Zero-extension preserves linear equivalence of divisors. -/
theorem LinearlyEquiv.virtualExtend {D₁ D₂ : G.Vertex → ℤ} (h : G.LinearlyEquiv D₁ D₂) :
    G.virtualLoopless.LinearlyEquiv (G.virtualExtend D₁) (G.virtualExtend D₂) := by
  rw [← G.virtualLoopless.sub_mem_prinSubmodule_iff, ← map_sub]
  exact G.virtualExtend_mem_prinSubmodule (G.sub_mem_prinSubmodule_iff.mpr h)

/-- Amini–Caporaso vertex-weighted rank $r_{\bar{G}}(D) := r_{\bar{G}^\bullet}(D)$ of `D`. -/
noncomputable def weightedRank (D : G.Vertex → ℤ) : ℤ :=
  G.virtualLoopless.bakerNorineRank (G.virtualExtend D)

/-- Definitional equality for `DualGraph.weightedRank`. -/
lemma weightedRank_def (D : G.Vertex → ℤ) :
    G.weightedRank D = G.virtualLoopless.bakerNorineRank (G.virtualExtend D) := rfl

/-- Every divisor satisfies $-1 \le r_{\bar{G}}(D)$. -/
theorem neg_one_le_weightedRank (D : G.Vertex → ℤ) : -1 ≤ G.weightedRank D :=
  G.virtualLoopless.neg_one_le_bakerNorineRank (G.virtualExtend D)

variable {G} in
/-- Linearly equivalent divisors on `G` have equal vertex-weighted rank. -/
theorem LinearlyEquiv.weightedRank_eq {D₁ D₂ : G.Vertex → ℤ} (h : G.LinearlyEquiv D₁ D₂) :
    G.weightedRank D₁ = G.weightedRank D₂ :=
  h.virtualExtend.bakerNorineRank_eq

/-- Any divisor with non-negative vertex-weighted rank satisfies $r_{\bar{G}}(D) \le \deg(D)$. -/
theorem weightedRank_le_divDeg {D : G.Vertex → ℤ} (h : 0 ≤ G.weightedRank D) :
    G.weightedRank D ≤ divDeg D := by
  have hle := G.virtualLoopless.bakerNorineRank_le_divDeg h
  rwa [G.divDeg_virtualExtend] at hle

/-- If a divisor `D` on `G` has non-negative vertex-weighted rank $r_{\bar{G}}(D) \ge 0$, then `D`
is linearly equivalent on `G` itself to an effective divisor. -/
theorem exists_effective_linearlyEquiv_of_weightedRank_nonneg {D : G.Vertex → ℤ}
    (h : 0 ≤ G.weightedRank D) : G.HasEffectiveLinearlyEquiv D := by
  obtain ⟨E', hE', f', hf'⟩ :=
    (G.virtualLoopless.bakerNorineRank_nonneg_iff (G.virtualExtend D)).mp h
  let anchor : ({e : G.Edge // G.endpoint e 0 = G.endpoint e 1} ⊕
      Σ v : G.Vertex, Fin (G.genus v)) → G.Vertex :=
    Sum.elim (fun e ↦ G.endpoint e.1 0) Sigma.fst
  have hmid_le (m) : f' (Sum.inl (anchor m)) ≤ f' (Sum.inr m) := by
    have hm_eq := congr_fun hf' (Sum.inr m)
    rw [Pi.sub_apply, virtualExtend_apply_inr, sub_zero, G.virtualLoopless.prinDiv_apply,
      Fintype.sum_sum_type, add_comm,
      sum_eq_zero (fun m' _ ↦ by simp [G.halfEdgeLink_virtualLoopless_inr_inr]), zero_add,
      sum_eq_single (anchor m)
        (fun w _ hne ↦ by rw [G.halfEdgeLink_virtualLoopless_inr_inl]; simp [anchor, hne.symm])
        (fun hmem ↦ (hmem (mem_univ _)).elim), G.halfEdgeLink_virtualLoopless_inr_inl] at hm_eq
    simp only [show Sum.elim (fun e₀ ↦ G.endpoint e₀.1 0) Sigma.fst m = anchor m from rfl,
      ↓reduceIte, Nat.cast_ofNat] at hm_eq
    have hnn : 0 ≤ E' (Sum.inr m) := hE' (Sum.inr m); omega
  let f : G.Vertex → ℤ := fun v ↦ f' (Sum.inl v)
  refine ⟨D + G.prinDiv f, fun v ↦ ?_, f, by abel⟩
  have hv_eq := congr_fun hf' (Sum.inl v)
  rw [Pi.sub_apply, virtualExtend_apply_inl, G.virtualLoopless.prinDiv_apply,
    Fintype.sum_sum_type] at hv_eq
  have h1 : (∑ w : G.Vertex, (G.virtualLoopless.halfEdgeLink (Sum.inl v) (Sum.inl w) : ℤ) *
      (f' (Sum.inl v) - f' (Sum.inl w))) = G.prinDiv f v := by
    rw [G.prinDiv_apply]
    exact sum_congr rfl fun w _ ↦ by
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [f, G.halfEdgeLink_virtualLoopless_inl_inl hvw]
  have h2 : (∑ m, (G.virtualLoopless.halfEdgeLink (Sum.inl v) (Sum.inr m) : ℤ) *
      (f' (Sum.inl v) - f' (Sum.inr m))) ≤ 0 :=
    sum_nonpos fun m _ ↦ by
      rw [G.virtualLoopless.halfEdgeLink_comm, G.halfEdgeLink_virtualLoopless_inr_inl]
      by_cases hv : anchor m = v
      · have hle := hmid_le m; rw [hv] at hle; simp only [anchor] at hv; simp [hv]; omega
      · simp only [anchor] at hv; simp [hv]
  have hnn : 0 ≤ E' (Sum.inl v) := hE' (Sum.inl v)
  change (0 : ℤ) ≤ D v + G.prinDiv f v; linarith

/-- Non-negativity of the vertex-weighted rank is equivalent to non-negativity of the unweighted
Baker–Norine rank. -/
theorem weightedRank_nonneg_iff_bakerNorineRank_nonneg (D : G.Vertex → ℤ) :
    0 ≤ G.weightedRank D ↔ 0 ≤ G.bakerNorineRank D := by
  rw [G.bakerNorineRank_nonneg_iff]
  refine ⟨G.exists_effective_linearlyEquiv_of_weightedRank_nonneg, fun ⟨E, hE, hlin⟩ ↦ ?_⟩
  exact (G.virtualLoopless.bakerNorineRank_nonneg_iff _).mpr
    ⟨G.virtualExtend E, G.virtualExtend_nonneg_iff.mpr hE, hlin.virtualExtend⟩

/-- The vertex-weighted rank never exceeds the unweighted Baker–Norine rank. -/
theorem weightedRank_le_bakerNorineRank (D : G.Vertex → ℤ) :
    G.weightedRank D ≤ G.bakerNorineRank D := by
  by_cases hnn : 0 ≤ G.weightedRank D
  · rw [G.le_bakerNorineRank_iff D hnn]
    intro E hE hdegE
    have heff' := (G.virtualLoopless.le_bakerNorineRank_iff (G.virtualExtend D) hnn).mp le_rfl
      (G.virtualExtend E) (G.virtualExtend_nonneg_iff.mpr hE)
      (by rwa [G.divDeg_virtualExtend])
    rw [← map_sub, ← G.virtualLoopless.bakerNorineRank_nonneg_iff] at heff'
    exact G.exists_effective_linearlyEquiv_of_weightedRank_nonneg heff'
  · have := G.neg_one_le_bakerNorineRank D; omega

/-- On a loop-free genus-`0` dual graph `G`, `G` is canonically isomorphic to
`G.virtualLoopless`. -/
def isoVirtualLooplessOfLooplessGenusZero
    (hloop : ∀ v, G.halfEdgeLink v v = 0) (hgenus : G.genus = 0) :
    G.Iso G.virtualLoopless := by
  have hne_end (e : G.Edge) : G.endpoint e 0 ≠ G.endpoint e 1 :=
    (G.halfEdgeLink_self_eq_zero_iff.mp (hloop (G.endpoint e 0)) e rfl).symm
  have hmid_empty :
      IsEmpty ({e : G.Edge // G.endpoint e 0 = G.endpoint e 1} ⊕
        Σ v : G.Vertex, Fin (G.genus v)) :=
    ⟨fun m ↦ match m with
      | Sum.inl ⟨e, he⟩ => hne_end e he
      | Sum.inr ⟨v, i⟩ => Fin.elim0 (by rwa [congr_fun hgenus v] at i)⟩
  exact
    { vertexEquiv :=
        { toFun := Sum.inl
          invFun := Sum.elim id fun m ↦ hmid_empty.elim m
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ by cases x with | inl v => rfl | inr m => exact hmid_empty.elim m }
      edgeEquiv :=
        { toFun := fun e₀ ↦ Sum.inl ⟨e₀, hne_end e₀⟩
          invFun := Sum.elim Subtype.val fun p ↦ hmid_empty.elim p.1
          left_inv := fun _ ↦ rfl
          right_inv := fun e₀ ↦ by
            cases e₀ with | inl _ => rfl | inr p => exact hmid_empty.elim p.1 }
      ends_edgeEquiv := fun _ ↦ by rw [ends_def, ends_def, Sym2.map_mk]; rfl
      genus_vertexEquiv := fun v ↦ (congr_fun hgenus v).symm
      vertexEquiv_marking := fun _ ↦ rfl }

/-- On a loop-free genus-`0` dual graph, `G.weightedRank D` agrees with `G.bakerNorineRank D`. -/
theorem weightedRank_eq_bakerNorineRank_of_loopless_of_genus_zero
    (hloop : ∀ v, G.halfEdgeLink v v = 0) (hgenus : G.genus = 0) (D : G.Vertex → ℤ) :
    G.weightedRank D = G.bakerNorineRank D := by
  let e := G.isoVirtualLooplessOfLooplessGenusZero hloop hgenus
  have hiso := e.bakerNorineRank_comp (G.virtualExtend D)
  have hcomp : G.virtualExtend D ∘ e.vertexEquiv = D := rfl
  rw [hcomp] at hiso; exact hiso.symm

/-- Vertex-weighted rank descended to the Picard group `G.Pic`. -/
noncomputable def weightedPicRank : G.Pic → ℤ :=
  Quotient.lift G.weightedRank fun _ _ h ↦
    (G.pic_mk_eq_mk_iff.mp (Quotient.sound h)).weightedRank_eq

/-- Evaluation of `G.weightedPicRank` on a divisor class `Submodule.Quotient.mk D`. -/
@[simp, grind =]
lemma weightedPicRank_mk (D : G.Vertex → ℤ) :
    G.weightedPicRank (Submodule.Quotient.mk D) = G.weightedRank D := rfl

/-- The weighted base locus of `D`: vertices `v` whose subtraction preserves `G.weightedRank D`. -/
def weightedBaseLocus (D : G.Vertex → ℤ) : Set G.Vertex :=
  {v | G.weightedRank (D - Pi.single v 1) = G.weightedRank D}

/-- Definitional equality for `DualGraph.weightedBaseLocus`. -/
lemma weightedBaseLocus_def (D : G.Vertex → ℤ) :
    G.weightedBaseLocus D = {v | G.weightedRank (D - Pi.single v 1) = G.weightedRank D} := rfl

/-- Membership characterization for the weighted base locus `G.weightedBaseLocus D`. -/
@[simp, grind =]
lemma mem_weightedBaseLocus_iff (D : G.Vertex → ℤ) (v : G.Vertex) :
    v ∈ G.weightedBaseLocus D ↔ G.weightedRank (D - Pi.single v 1) = G.weightedRank D := Iff.rfl

/-- A vertex `v` lies in `G.weightedBaseLocus D` iff `Sum.inl v` lies in the base locus of
`G.virtualExtend D` on `G.virtualLoopless`. -/
theorem mem_weightedBaseLocus_iff_mem_baseLocus_virtualLoopless (D : G.Vertex → ℤ) (v : G.Vertex) :
    v ∈ G.weightedBaseLocus D ↔ Sum.inl v ∈ G.virtualLoopless.baseLocus (G.virtualExtend D) := by
  rw [G.mem_weightedBaseLocus_iff, G.virtualLoopless.mem_baseLocus_iff, weightedRank_def,
    weightedRank_def, map_sub, G.virtualExtend_single]

/-- Subtracting a single vertex never increases the vertex-weighted rank. -/
theorem weightedRank_sub_single_le (D : G.Vertex → ℤ) (v : G.Vertex) :
    G.weightedRank (D - Pi.single v 1) ≤ G.weightedRank D := by
  rw [weightedRank_def, weightedRank_def, map_sub, G.virtualExtend_single]
  exact G.virtualLoopless.bakerNorineRank_sub_single_le _ _

/-- Subtracting a single vertex decreases the vertex-weighted rank by at most `1`. -/
theorem weightedRank_sub_one_le_sub_single (D : G.Vertex → ℤ) (v : G.Vertex) :
    G.weightedRank D - 1 ≤ G.weightedRank (D - Pi.single v 1) := by
  rw [weightedRank_def, weightedRank_def, map_sub, G.virtualExtend_single]
  exact G.virtualLoopless.bakerNorineRank_sub_one_le_sub_single _ _

/-- A vertex `v` lies outside `G.weightedBaseLocus D` iff subtracting `Pi.single v 1` drops the
vertex-weighted rank by `1`. -/
theorem not_mem_weightedBaseLocus_iff (D : G.Vertex → ℤ) (v : G.Vertex) :
    v ∉ G.weightedBaseLocus D ↔ G.weightedRank (D - Pi.single v 1) = G.weightedRank D - 1 := by
  rw [G.mem_weightedBaseLocus_iff_mem_baseLocus_virtualLoopless,
    G.virtualLoopless.not_mem_baseLocus_iff, weightedRank_def, weightedRank_def, map_sub,
    G.virtualExtend_single]

/-- If `D` has a vertex outside its weighted base locus, then `0 ≤ G.weightedRank D`. -/
theorem weightedRank_nonneg_of_not_mem_weightedBaseLocus {D : G.Vertex → ℤ} {v : G.Vertex}
    (hv : v ∉ G.weightedBaseLocus D) : 0 ≤ G.weightedRank D :=
  G.virtualLoopless.bakerNorineRank_nonneg_of_not_mem_baseLocus
    ((G.mem_weightedBaseLocus_iff_mem_baseLocus_virtualLoopless D v).not.mp hv)

/-- **Amini–Caporaso Weighted Riemann–Roch Theorem:** for every divisor `D` on any dual graph `G`,
$r_{\bar{G}}(D) - r_{\bar{G}}(K_G - D) = \deg(D) + 1 - p_a(G)$. -/
theorem weighted_riemann_roch (D : G.Vertex → ℤ) :
    G.weightedRank D - G.weightedRank (G.canonicalDivisor - D) =
      divDeg D + 1 - (G.arithmeticGenus : ℤ) := by
  have hrr := G.virtualLoopless.bakerNorine_riemann_roch
    G.halfEdgeLink_virtualLoopless_self G.genus_virtualLoopless (G.virtualExtend D)
  rw [← G.virtualExtend_canonicalDivisor, ← map_sub, G.divDeg_virtualExtend,
    G.arithmeticGenus_virtualLoopless] at hrr
  exact hrr

end VirtualLoopless

/-! ### Hyperelliptic dual graphs and low-genus rank bounds -/

section Hyperelliptic

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- A dual graph `G` is hyperelliptic if $p_a(G) \ge 2$ and its virtual loopless graph
`G.virtualLoopless` carries a divisor of degree `2` and Baker–Norine rank `1`. -/
def IsHyperelliptic : Prop :=
  2 ≤ G.arithmeticGenus ∧
    ∃ D : G.virtualLoopless.Vertex → ℤ,
      divDeg D = 2 ∧ G.virtualLoopless.bakerNorineRank D = 1

/-- Definitional equality for `DualGraph.IsHyperelliptic`. -/
lemma isHyperelliptic_def :
    G.IsHyperelliptic =
      (2 ≤ G.arithmeticGenus ∧
        ∃ D : G.virtualLoopless.Vertex → ℤ,
          divDeg D = 2 ∧ G.virtualLoopless.bakerNorineRank D = 1) := rfl

/-- Characterization of `G.IsHyperelliptic` via genus $\ge 2$ and a degree-`2` rank-`1` divisor
on `G.virtualLoopless`. -/
@[grind =]
lemma isHyperelliptic_iff :
    G.IsHyperelliptic ↔
      2 ≤ G.arithmeticGenus ∧
        ∃ D : G.virtualLoopless.Vertex → ℤ,
          divDeg D = 2 ∧ G.virtualLoopless.bakerNorineRank D = 1 := Iff.rfl

variable {G} in
/-- An isomorphism `f : G.Iso H` preserves whether an edge is a self-loop. -/
lemma Iso.endpoint_eq_iff {H : DualGraph.{u', v} ι} (f : G.Iso H) (e : G.Edge) :
    G.endpoint e 0 = G.endpoint e 1 ↔
      H.endpoint (f.edgeEquiv e) 0 = H.endpoint (f.edgeEquiv e) 1 := by
  rcases Sym2.eq_iff.mp (f.mk_endpoint_edgeEquiv e) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1, f.vertexEquiv.injective.eq_iff]
  · rw [h0, h1, f.vertexEquiv.injective.eq_iff, eq_comm]

variable {G} in
/-- An isomorphism `f : G.Iso H` of vertex-weighted dual graphs induces an isomorphism
`G.virtualLoopless.Iso H.virtualLoopless` between their virtual loopless graphs. -/
def Iso.virtualLoopless {H : DualGraph.{u', v} ι} (f : G.Iso H) :
    G.virtualLoopless.Iso H.virtualLoopless := by
  let eLoop : {e : G.Edge // G.endpoint e 0 = G.endpoint e 1} ≃
      {e : H.Edge // H.endpoint e 0 = H.endpoint e 1} :=
    f.edgeEquiv.subtypeEquiv (p := fun e ↦ G.endpoint e 0 = G.endpoint e 1)
      (q := fun e ↦ H.endpoint e 0 = H.endpoint e 1) f.endpoint_eq_iff
  let eNonloop : {e : G.Edge // G.endpoint e 0 ≠ G.endpoint e 1} ≃
      {e : H.Edge // H.endpoint e 0 ≠ H.endpoint e 1} :=
    f.edgeEquiv.subtypeEquiv (p := fun e ↦ G.endpoint e 0 ≠ G.endpoint e 1)
      (q := fun e ↦ H.endpoint e 0 ≠ H.endpoint e 1) fun e ↦ (f.endpoint_eq_iff e).not
  let eGen : (Σ v : G.Vertex, Fin (G.genus v)) ≃ (Σ w : H.Vertex, Fin (H.genus w)) :=
    Equiv.sigmaCongr f.vertexEquiv fun v ↦
      (Fin.castOrderIso (f.genus_vertexEquiv v).symm).toEquiv
  let eMid := Equiv.sumCongr eLoop eGen
  have hanchor : ∀ m,
      Sum.elim (fun e₀ ↦ H.endpoint e₀.1 0) Sigma.fst (eMid m) =
        f.vertexEquiv (Sum.elim (fun e₀ ↦ G.endpoint e₀.1 0) Sigma.fst m) := by
    rintro (⟨e, he⟩ | ⟨v, i⟩)
    · change H.endpoint (f.edgeEquiv e) 0 = f.vertexEquiv (G.endpoint e 0)
      rcases Sym2.eq_iff.mp (f.mk_endpoint_edgeEquiv e) with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact h0
      · rw [h0, ← he]
    · rfl
  exact
    { vertexEquiv := Equiv.sumCongr f.vertexEquiv eMid
      edgeEquiv := Equiv.sumCongr eNonloop (Equiv.prodCongr eMid (.refl (Fin 2)))
      ends_edgeEquiv := fun e ↦ by
        cases e with
        | inl e₀ =>
          have h := congrArg (Sym2.map (Sum.inl : H.Vertex → H.virtualLoopless.Vertex))
            (f.mk_endpoint_edgeEquiv e₀.1)
          simp only [Sym2.map_mk] at h
          simp only [ends_def, Sym2.map_mk, Equiv.sumCongr_apply, Sum.map_inl]
          exact h
        | inr p =>
          simp only [ends_def, Sym2.map_mk]
          change s(Sum.inl (Sum.elim (fun e₀ ↦ H.endpoint e₀.1 0) Sigma.fst (eMid p.1)),
              Sum.inr (eMid p.1)) =
            s(Sum.inl (f.vertexEquiv (Sum.elim (fun e₀ ↦ G.endpoint e₀.1 0) Sigma.fst p.1)),
              Sum.inr (eMid p.1))
          rw [hanchor]
      genus_vertexEquiv := fun _ ↦ rfl
      vertexEquiv_marking := fun a ↦ congrArg Sum.inl (f.vertexEquiv_marking a) }

variable {G} in
/-- Pulling back a divisor along an isomorphism `f : G.Iso H` preserves vertex-weighted rank. -/
theorem Iso.weightedRank_comp {H : DualGraph.{u', v} ι} (f : G.Iso H) (D : H.Vertex → ℤ) :
    G.weightedRank (D ∘ f.vertexEquiv) = H.weightedRank D := by
  let f' := f.virtualLoopless
  have hcomp : H.virtualExtend D ∘ f'.vertexEquiv = G.virtualExtend (D ∘ f.vertexEquiv) := by
    ext (v | m) <;> rfl
  rw [weightedRank_def, weightedRank_def, ← hcomp]
  exact f'.bakerNorineRank_comp (H.virtualExtend D)

variable {G} in
/-- Hyperellipticity is invariant under dual-graph isomorphism. -/
theorem IsHyperelliptic.of_iso {H : DualGraph.{u', v} ι} (f : G.Iso H)
    (hG : G.IsHyperelliptic) : H.IsHyperelliptic := by
  obtain ⟨hg, D, hdeg, hrank⟩ := hG
  let f' := f.virtualLoopless
  refine ⟨f.arithmeticGenus_eq ▸ hg, D ∘ f'.vertexEquiv.symm, ?_, ?_⟩
  · simp only [divDeg_def, Function.comp_apply]
    rw [f'.vertexEquiv.symm.sum_comp, ← divDeg_def, hdeg]
  · have hcomp : (D ∘ f'.vertexEquiv.symm) ∘ f'.vertexEquiv = D := funext fun _ ↦ by simp
    have hrank' := f'.bakerNorineRank_comp (D ∘ f'.vertexEquiv.symm)
    rw [hcomp, hrank] at hrank'; exact hrank'.symm

private lemma bakerNorineRank_virtualLoopless_le_zero_of_not_isHyperelliptic
    (hg : 2 ≤ G.arithmeticGenus) (hnh : ¬ G.IsHyperelliptic)
    {D : G.virtualLoopless.Vertex → ℤ} (hdeg : divDeg D ≤ 2) :
    G.virtualLoopless.bakerNorineRank D ≤ 0 := by
  by_contra! hpos
  have hle_deg := G.virtualLoopless.bakerNorineRank_le_divDeg
    (by omega : (0 : ℤ) ≤ G.virtualLoopless.bakerNorineRank D)
  have htree {D' : G.virtualLoopless.Vertex → ℤ} (hd1 : divDeg D' = 1)
      (hr1 : G.virtualLoopless.bakerNorineRank D' = 1) : False := by
    have hb0 := G.virtualLoopless.firstBetti_eq_zero_of_bakerNorineRank_eq_one_of_divDeg_eq_one
      G.halfEdgeLink_virtualLoopless_self hd1 hr1
    have hga : G.virtualLoopless.arithmeticGenus = 0 := by
      rw [G.virtualLoopless.arithmeticGenus_def, hb0, add_zero]; exact sum_eq_zero fun _ _ ↦ rfl
    rw [G.arithmeticGenus_virtualLoopless] at hga; omega
  have hcases : (divDeg D = 1 ∧ G.virtualLoopless.bakerNorineRank D = 1) ∨
      (divDeg D = 2 ∧ G.virtualLoopless.bakerNorineRank D = 1) ∨
      (divDeg D = 2 ∧ G.virtualLoopless.bakerNorineRank D = 2) := by omega
  rcases hcases with ⟨hd1, hr1⟩ | ⟨hd2, hr1⟩ | ⟨hd2, hr2⟩
  · exact htree hd1 hr1
  · exact hnh ⟨hg, D, hd2, hr1⟩
  · obtain ⟨v⟩ := G.virtualLoopless.vertexNonempty
    have h1 := G.virtualLoopless.bakerNorineRank_sub_one_le_sub_single D v
    have hd : divDeg (D - Pi.single v 1) = 1 := by rw [divDeg_sub, hd2, divDeg_single]; omega
    have h2 := G.virtualLoopless.bakerNorineRank_le_divDeg
      (by omega : 0 ≤ G.virtualLoopless.bakerNorineRank (D - Pi.single v 1))
    exact htree hd (by omega)

/-- On a non-hyperelliptic dual graph of arithmetic genus $\ge 2$, every divisor of degree $\le 2$
has vertex-weighted rank $\le 0$. -/
theorem weightedRank_le_zero_of_not_isHyperelliptic_of_divDeg_le_two
    (hg : 2 ≤ G.arithmeticGenus) (hnh : ¬ G.IsHyperelliptic) {D : G.Vertex → ℤ}
    (hdeg : divDeg D ≤ 2) : G.weightedRank D ≤ 0 :=
  G.bakerNorineRank_virtualLoopless_le_zero_of_not_isHyperelliptic hg hnh
    (by rwa [G.divDeg_virtualExtend])

/-- On a non-hyperelliptic dual graph of arithmetic genus `3`, if $r_{\bar{G}}(D) \ge 1$ then
$r_{\bar{G}}(K_G - D) \le 0$. -/
theorem weightedRank_canonical_sub_le_zero_of_genus_three
    (hg : G.arithmeticGenus = 3) (hnh : ¬ G.IsHyperelliptic) {D : G.Vertex → ℤ}
    (hr : 1 ≤ G.weightedRank D) : G.weightedRank (G.canonicalDivisor - D) ≤ 0 := by
  have hdegD : 3 ≤ divDeg D := by
    by_contra! hlt
    have := G.weightedRank_le_zero_of_not_isHyperelliptic_of_divDeg_le_two (by omega) hnh
      (D := D) (by omega)
    omega
  refine G.weightedRank_le_zero_of_not_isHyperelliptic_of_divDeg_le_two (by omega) hnh ?_
  rw [divDeg_sub, G.divDeg_canonicalDivisor, hg]; omega

/-- On a non-hyperelliptic dual graph of arithmetic genus `4`, if $r_{\bar{G}}(D) \ge 1$ and
`D` does not have $(\deg(D), r_{\bar{G}}(D)) = (3, 1)$, then $r_{\bar{G}}(K_G - D) \le 0$. -/
theorem weightedRank_canonical_sub_le_zero_of_genus_four_ne_three_one
    (hg : G.arithmeticGenus = 4) (hnh : ¬ G.IsHyperelliptic) {D : G.Vertex → ℤ}
    (hr : 1 ≤ G.weightedRank D) (hne : ¬ (divDeg D = 3 ∧ G.weightedRank D = 1)) :
    G.weightedRank (G.canonicalDivisor - D) ≤ 0 := by
  have hdegD : 4 ≤ divDeg D := by
    by_contra! hlt
    by_cases hle2 : divDeg D ≤ 2
    · have := G.weightedRank_le_zero_of_not_isHyperelliptic_of_divDeg_le_two (by omega) hnh hle2
      omega
    · obtain ⟨v⟩ := G.vertexNonempty
      have h1 := G.weightedRank_sub_one_le_sub_single D v
      have h2 := G.weightedRank_le_zero_of_not_isHyperelliptic_of_divDeg_le_two (by omega) hnh
        (D := D - Pi.single v 1) (by rw [divDeg_sub, divDeg_single]; omega)
      omega
  refine G.weightedRank_le_zero_of_not_isHyperelliptic_of_divDeg_le_two (by omega) hnh ?_
  rw [divDeg_sub, G.divDeg_canonicalDivisor, hg]; omega

end Hyperelliptic

/-! ### `[Nontrivial]` witnesses on `thetaGraph` and `cycle 3` -/

section Witnesses

/-- Positive `[Nontrivial]` witness: the genus-`2` theta graph `thetaGraph` is hyperelliptic,
witnessed by the canonical divisor `![1, 1]` of degree `2` and rank `1`. -/
theorem isHyperelliptic_thetaGraph : thetaGraph.IsHyperelliptic := by
  refine ⟨by rw [arithmeticGenus_thetaGraph], thetaGraph.virtualExtend ![1, 1], ?_, ?_⟩
  · rw [thetaGraph.divDeg_virtualExtend, divDeg_def, Fin.sum_univ_two]; decide
  · change thetaGraph.weightedRank ![1, 1] = 1
    rw [thetaGraph.weightedRank_eq_bakerNorineRank_of_loopless_of_genus_zero
      (fun v ↦ by rw [thetaGraph.halfEdgeLink_self_eq_zero_iff]; revert v; decide) rfl,
      bakerNorineRank_one_one_thetaGraph]

/-- Negative `[Nontrivial]` witness: the genus-`1` triangle `cycle 3` is not hyperelliptic. -/
theorem not_isHyperelliptic_cycle_three : ¬ (cycle 3).IsHyperelliptic := by
  intro h; have hg := h.1; rw [arithmeticGenus_cycle] at hg; omega

/-- Active `[Nontrivial]` witness for `weightedRank`: on `cycle 3`, `Pi.single 0 1` has
vertex-weighted rank `0`. -/
theorem weightedRank_single_zero_cycle_three :
    (cycle 3).weightedRank (Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1) = 0 := by
  rw [(cycle 3).weightedRank_eq_bakerNorineRank_of_loopless_of_genus_zero
    (fun v ↦ by rw [(cycle 3).halfEdgeLink_self_eq_zero_iff]; revert v; decide) rfl,
    bakerNorineRank_single_zero_cycle_three]

end Witnesses

end DualGraph

end TauCeti
