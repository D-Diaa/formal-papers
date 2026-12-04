module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Models
public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import PaperLib.Combinatorics.SpectralGraph.ExpanderFamily
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Combinatorics.StructuralDecomposition.KPRPaddedDecomp
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Data.Nat.Log

/-!
# Rao's Planar Graph Geodesic Euclidean Embedding Theorem and Expander Sharpness

This module proves Rao's theorem on low-distortion Euclidean embeddings of finite planar graph
metrics (`SimpleGraph.exists_rao_planar_geodesic_embedding`), derives the logarithmic-dimension
refinement via Johnson--Lindenstrauss (`SimpleGraph.exists_rao_planar_geodesic_embedding_low_dim`),
and establishes base-case and sharpness results from standard Lean axioms:

- **Rao's planar geodesic embedding**: proved via three-round fattened Klein--Plotkin--Rao (KPR)
  padded decompositions (`SimpleGraph.exists_kpr_padded_partition_fin`) combined with multiscale
  cluster-distance Parseval embeddings over dyadic distance scales.
- **Path graph base cases**: every path graph `pathGraph n` is topologically planar
  (`SimpleGraph.isTopologicallyPlanar_pathGraph`) and embeds isometrically into `ℝ¹`
  (`SimpleGraph.exists_pathGraph_geodesic_euclidean_embedding`).
- **Expander Poincaré inequality**: for any `(d, μ)`-spectral expander `G` and any map
  `f : V → EuclideanSpace ℝ (Fin D)`,
  `(d - μ) * ∑ u, ∑ v, dist (f u) (f v) ^ 2 ≤`
  `|V| * ∑ u, ∑ v ∈ G.neighborFinset u, dist (f u) (f v) ^ 2`
  (`SimpleGraph.IsSpectralExpander.sum_sub_sq_le_adj_spectralGap`).
- **Sharpness obstruction**: for every `C : ℝ`, there exists a finite connected non-planar
  constant-degree spectral expander admitting no Euclidean embedding with distortion at most
  `C * √(log |V|)` (`SimpleGraph.exists_isSpectralExpander_no_rao_embedding`).

## Main declarations

- `SimpleGraph.exists_rao_planar_geodesic_embedding`: Rao (SoCG 1999, Theorem 9) —
  every finite connected topologically planar simple graph on `|V| ≥ 2` vertices embeds into some
  `EuclideanSpace ℝ (Fin D)` with bi-Lipschitz geodesic distortion at most `C * √(log |V|)`.
- `SimpleGraph.exists_rao_planar_geodesic_embedding_low_dim`:
  dimension-reduced version (`D ≤ C₂ * log |V|`) obtained via Johnson--Lindenstrauss.
- `SimpleGraph.isTopologicallyPlanar_pathGraph`: topological planarity of `pathGraph n`.
- `SimpleGraph.exists_pathGraph_geodesic_euclidean_embedding`: exact isometric embedding of
  `(pathGraph n).dist` into `EuclideanSpace ℝ (Fin 1)`.
- `SimpleGraph.IsSpectralExpander.sum_sub_sq_le_adj_spectralGap`: Euclidean Poincaré inequality
  for spectral expanders.
- `SimpleGraph.exists_isSpectralExpander_no_rao_embedding`: expander obstruction showing planarity
  cannot be dropped from Rao's theorem.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph

/-! ### 1. Rao's Planar Graph Geodesic Embedding Theorem and Low-Dimension Corollary -/

section RaoPlanarPillar

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hlt : 2 * (1 : ℝ) / (1 + 2) < Real.log (1 + 1) :=
    Real.lt_log_one_add_of_pos one_pos
  norm_num at hlt
  linarith

private noncomputable def clusterDistNat {n : ℕ} (G : SimpleGraph (Fin n)) (ρ : ℕ)
    (C : Finset (Fin n)) (x : Fin n) : ℕ :=
  if hS : (Finset.univ \ C).Nonempty then
    min ρ ((Finset.univ \ C).inf' hS (fun w ↦ G.dist x w))
  else
    ρ

private lemma clusterDistNat_eq_zero_of_notMem {n : ℕ} (G : SimpleGraph (Fin n)) (ρ : ℕ)
    {C : Finset (Fin n)} {x : Fin n} (hx : x ∉ C) :
    clusterDistNat G ρ C x = 0 := by
  have hxS : x ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
  have hS : (Finset.univ \ C).Nonempty := ⟨x, hxS⟩
  rw [clusterDistNat, dite_eq_left hS]
  have hle : (Finset.univ \ C).inf' hS (fun w ↦ G.dist x w) ≤ G.dist x x :=
    Finset.inf'_le _ hxS
  simp only [dist_self, Nat.le_zero] at hle
  simp [hle]

private lemma clusterDistNat_eq_rho {n : ℕ} {G : SimpleGraph (Fin n)} {ρ : ℕ}
    {C : Finset (Fin n)} {x : Fin n} (hpad : ∀ y : Fin n, G.dist x y ≤ ρ → y ∈ C) :
    clusterDistNat G ρ C x = ρ := by
  by_cases hS : (Finset.univ \ C).Nonempty
  · rw [clusterDistNat, dite_eq_left hS]
    have hge : ρ ≤ (Finset.univ \ C).inf' hS (fun w ↦ G.dist x w) := by
      rw [Finset.le_inf'_iff]
      intro w hw
      have hw_notC : w ∉ C := (Finset.mem_sdiff.mp hw).2
      by_contra hlt
      exact hw_notC (hpad w (by omega))
    exact Nat.min_eq_left hge
  · rw [clusterDistNat, dite_eq_right hS]

private lemma clusterDistNat_lipschitz {n : ℕ} {G : SimpleGraph (Fin n)} (hConnG : G.Connected)
    (ρ : ℕ) (C : Finset (Fin n)) (u v : Fin n) :
    |(clusterDistNat G ρ C u : ℝ) - (clusterDistNat G ρ C v : ℝ)| ≤ (G.dist u v : ℝ) := by
  by_cases hS : (Finset.univ \ C).Nonempty
  · simp only [clusterDistNat, dite_eq_left hS]
    set a := (Finset.univ \ C).inf' hS (fun w ↦ G.dist u w)
    set b := (Finset.univ \ C).inf' hS (fun w ↦ G.dist v w)
    have hab : a ≤ G.dist u v + b := by
      obtain ⟨w, hw, hbw⟩ := Finset.exists_mem_eq_inf' hS (fun w ↦ G.dist v w)
      have haw : a ≤ G.dist u w := Finset.inf'_le _ hw
      have htri : G.dist u w ≤ G.dist u v + G.dist v w := hConnG.dist_triangle
      change a ≤ G.dist u v + b
      omega
    have hba : b ≤ G.dist u v + a := by
      obtain ⟨w, hw, haw⟩ := Finset.exists_mem_eq_inf' hS (fun w ↦ G.dist u w)
      have hbw : b ≤ G.dist v w := Finset.inf'_le _ hw
      have htri : G.dist v w ≤ G.dist v u + G.dist u w := hConnG.dist_triangle
      rw [SimpleGraph.dist_comm (u := v) (v := u)] at htri
      change b ≤ G.dist u v + a
      omega
    have h1 : min ρ a ≤ min ρ b + G.dist u v := by omega
    have h2 : min ρ b ≤ min ρ a + G.dist u v := by omega
    have h1r : ((min ρ a : ℕ) : ℝ) ≤ ((min ρ b : ℕ) : ℝ) + (G.dist u v : ℝ) := by exact_mod_cast h1
    have h2r : ((min ρ b : ℕ) : ℝ) ≤ ((min ρ a : ℕ) : ℝ) + (G.dist u v : ℝ) := by exact_mod_cast h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · simp only [clusterDistNat, dite_eq_right hS, sub_self, abs_zero]
    exact Nat.cast_nonneg _

private noncomputable def activeClusterCoord {n : ℕ} (G : SimpleGraph (Fin n)) (ρ : ℕ)
    (P : Fin n → Finset (Fin n)) (c x : Fin n) : ℝ :=
  if (P c).Nonempty ∧ (∀ y ∈ P c, c ≤ y) then
    (clusterDistNat G ρ (P c) x : ℝ)
  else
    0

private lemma activeClusterCoord_eq_zero_of_ne_min {n : ℕ} (G : SimpleGraph (Fin n)) (ρ : ℕ)
    {P : Fin n → Finset (Fin n)} (hmem : ∀ z, z ∈ P z)
    (heq : ∀ z y, y ∈ P z → P y = P z) (c x : Fin n)
    (hne : c ≠ (P x).min' ⟨x, hmem x⟩) :
    activeClusterCoord G ρ P c x = 0 := by
  by_cases hc : (P c).Nonempty ∧ (∀ y ∈ P c, c ≤ y)
  · rw [activeClusterCoord, ite_eq_left hc]
    have hx_not : x ∉ P c := by
      intro hxPc
      have hPc_eq : P x = P c := heq c x hxPc
      let m := (P x).min' ⟨x, hmem x⟩
      have hm_le_c : m ≤ c := Finset.min'_le (P x) c (hPc_eq ▸ hmem c)
      have hc_le_m : c ≤ m := hc.2 m (hPc_eq.symm ▸ Finset.min'_mem (P x) ⟨x, hmem x⟩)
      exact hne (le_antisymm hc_le_m hm_le_c)
    simp [clusterDistNat_eq_zero_of_notMem G ρ hx_not]
  · rw [activeClusterCoord, ite_eq_right hc]

private lemma activeClusterCoord_at_min {n : ℕ} (G : SimpleGraph (Fin n)) (ρ : ℕ)
    {P : Fin n → Finset (Fin n)} (hmem : ∀ z, z ∈ P z)
    (heq : ∀ z y, y ∈ P z → P y = P z) (x : Fin n) :
    activeClusterCoord G ρ P ((P x).min' ⟨x, hmem x⟩) x =
      (clusterDistNat G ρ (P x) x : ℝ) := by
  let m := (P x).min' ⟨x, hmem x⟩
  have hm_mem : m ∈ P x := Finset.min'_mem (P x) ⟨x, hmem x⟩
  have hPm : P m = P x := heq x m hm_mem
  have hm_cond : (P m).Nonempty ∧ (∀ y ∈ P m, m ≤ y) := by
    rw [hPm]
    exact ⟨⟨x, hmem x⟩, fun y hy ↦ Finset.min'_le (P x) y hy⟩
  rw [activeClusterCoord, ite_eq_left hm_cond, hPm]

private lemma sum_sq_activeClusterCoord_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hConnG : G.Connected) (ρ : ℕ) {P : Fin n → Finset (Fin n)}
    (hmem : ∀ z, z ∈ P z) (heq : ∀ z y, y ∈ P z → P y = P z) (u v : Fin n) :
    ∑ c : Fin n, (activeClusterCoord G ρ P c u - activeClusterCoord G ρ P c v) ^ 2 ≤
      2 * (G.dist u v : ℝ) ^ 2 := by
  let cu := (P u).min' ⟨u, hmem u⟩
  let cv := (P v).min' ⟨v, hmem v⟩
  let pairSet : Finset (Fin n) := {cu, cv}
  have hsub_sum : ∑ c : Fin n,
        (activeClusterCoord G ρ P c u - activeClusterCoord G ρ P c v) ^ 2 =
      ∑ c ∈ pairSet, (activeClusterCoord G ρ P c u - activeClusterCoord G ρ P c v) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc_not ↦ ?_
    have hne_u : c ≠ cu := fun h ↦ hc_not (by simp [pairSet, h])
    have hne_v : c ≠ cv := fun h ↦ hc_not (by simp [pairSet, h])
    rw [activeClusterCoord_eq_zero_of_ne_min G ρ hmem heq c u hne_u,
      activeClusterCoord_eq_zero_of_ne_min G ρ hmem heq c v hne_v]
    ring
  have hterm_le : ∀ c ∈ pairSet,
      (activeClusterCoord G ρ P c u - activeClusterCoord G ρ P c v) ^ 2 ≤
        (G.dist u v : ℝ) ^ 2 := by
    intro c _
    by_cases hc : (P c).Nonempty ∧ (∀ y ∈ P c, c ≤ y)
    · simp only [activeClusterCoord, ite_eq_left hc]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (clusterDistNat_lipschitz hConnG ρ (P c) u v) 2
    · simp only [activeClusterCoord, ite_eq_right hc, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
  have hcard_le : #pairSet ≤ 2 := Finset.card_le_two
  rw [hsub_sum]
  calc ∑ c ∈ pairSet, (activeClusterCoord G ρ P c u - activeClusterCoord G ρ P c v) ^ 2
      ≤ ∑ _c ∈ pairSet, (G.dist u v : ℝ) ^ 2 := Finset.sum_le_sum hterm_le
    _ = (#pairSet : ℝ) * (G.dist u v : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (G.dist u v : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg _)

private lemma dist_lt_card_fin {n : ℕ} {G : SimpleGraph (Fin n)} (hConnG : G.Connected)
    (u v : Fin n) : G.dist u v < n := by
  let q := (hConnG u v).some.toPath
  have hlen : q.1.support.length ≤ n := by
    simpa [Fintype.card_fin] using q.2.support_nodup.length_le_card
  rw [Walk.length_support] at hlen
  have hd : G.dist u v ≤ q.1.length := dist_le q.1
  omega

private noncomputable def raoRawCoord {n K : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin (K + 1) → ℕ) (P : ∀ t : Fin (K + 1), Fin (M t) → Fin n → Finset (Fin n))
    (x : Fin n) : Fin n ⊕ (Σ t : Fin (K + 1), Fin (M t) × Fin n) → ℝ
  | Sum.inl c => if x = c then 1 else 0
  | Sum.inr ⟨t, (i, c)⟩ =>
    (1 / Real.sqrt (M t : ℝ)) * activeClusterCoord G (2 ^ t.val) (P t i) c x

private lemma exists_rao_fin {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hConnG : G.Connected)
    (hNoK33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    ∃ (D : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin D)), ∀ u v : Fin n,
      (G.dist u v : ℝ) ≤ Dist.dist (f u) (f v) ∧
        Dist.dist (f u) (f v) ≤
          2400 * Real.sqrt (Real.log (n : ℝ)) * (G.dist u v : ℝ) := by
  let K := Nat.log 2 n
  choose M P hM_pos hP_mem hP_eq hP_diam hP_pad using fun t : Fin (K + 1) ↦
    exists_kpr_padded_partition_fin G hn hConnG hNoK33 (Nat.one_le_pow t.val 2 (by decide))
  let Ι : Type := Fin n ⊕ (Σ t : Fin (K + 1), Fin (M t) × Fin n)
  let D := Fintype.card Ι
  let eqv : Fin D ≃ Ι := (Fintype.equivFin Ι).symm
  let scale : ℝ := Real.sqrt 460800
  let F₀ : Fin n → Ι → ℝ := raoRawCoord G M P
  let f : Fin n → EuclideanSpace ℝ (Fin D) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin D ↦ scale * F₀ x (eqv i))
  refine ⟨D, f, fun u v ↦ ?_⟩
  have hdist_sq : Dist.dist (f u) (f v) ^ 2 =
      460800 * ((∑ c : Fin n, (F₀ u (Sum.inl c) - F₀ v (Sum.inl c)) ^ 2) +
        ∑ t : Fin (K + 1), ∑ i : Fin (M t), ∑ c : Fin n,
          (F₀ u (Sum.inr ⟨t, (i, c)⟩) - F₀ v (Sum.inr ⟨t, (i, c)⟩)) ^ 2) := by
    rw [EuclideanSpace.dist_sq_eq]
    have hstep₁ : (∑ j : Fin D, Dist.dist (f u j) (f v j) ^ 2) =
        ∑ idx : Ι, (scale * F₀ u idx - scale * F₀ v idx) ^ 2 := by
      have hterm : ∀ j : Fin D, Dist.dist (f u j) (f v j) ^ 2 =
          (scale * F₀ u (eqv j) - scale * F₀ v (eqv j)) ^ 2 := fun j ↦ by
        rw [Real.dist_eq, sq_abs]
      simp_rw [hterm]
      exact Equiv.sum_comp eqv (fun idx ↦ (scale * F₀ u idx - scale * F₀ v idx) ^ 2)
    rw [hstep₁]
    have hpull : ∀ idx : Ι, (scale * F₀ u idx - scale * F₀ v idx) ^ 2 =
        460800 * (F₀ u idx - F₀ v idx) ^ 2 := fun idx ↦ by
      have hsub : scale * F₀ u idx - scale * F₀ v idx = scale * (F₀ u idx - F₀ v idx) := by ring
      rw [hsub, mul_pow, Real.sq_sqrt (by norm_num)]
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_sum_type]
    congr 1
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fintype.sum_prod_type]
  have hbase_eq : ∑ c : Fin n, (F₀ u (Sum.inl c) - F₀ v (Sum.inl c)) ^ 2 =
      if u = v then 0 else 2 := by
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_eq_right huv]
      have hsub : ∑ c : Fin n, (F₀ u (Sum.inl c) - F₀ v (Sum.inl c)) ^ 2 =
          ∑ c ∈ ({u, v} : Finset (Fin n)), (F₀ u (Sum.inl c) - F₀ v (Sum.inl c)) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
        have hcu : u ≠ c := fun h ↦ hc (by simp [h])
        have hcv : v ≠ c := fun h ↦ hc (by simp [h])
        simp [F₀, raoRawCoord, hcu, hcv]
      rw [hsub, Finset.sum_pair huv]
      simp [F₀, raoRawCoord, huv, Ne.symm huv]
      norm_num
  have hbase_ub : ∑ c : Fin n, (F₀ u (Sum.inl c) - F₀ v (Sum.inl c)) ^ 2 ≤
      2 * (G.dist u v : ℝ) ^ 2 := by
    rw [hbase_eq]
    by_cases huv : u = v
    · simp [huv]
    · rw [ite_eq_right huv]
      have hpos : 1 ≤ G.dist u v := hConnG.pos_dist_of_ne huv
      have hpos_r : (1 : ℝ) ≤ (G.dist u v : ℝ) := by exact_mod_cast hpos
      nlinarith
  have hscale_ub : ∀ t : Fin (K + 1),
      ∑ i : Fin (M t), ∑ c : Fin n,
        (F₀ u (Sum.inr ⟨t, (i, c)⟩) - F₀ v (Sum.inr ⟨t, (i, c)⟩)) ^ 2 ≤
        2 * (G.dist u v : ℝ) ^ 2 := by
    intro t
    let ρ := 2 ^ t.val
    have hM_r : 0 < (M t : ℝ) := by exact_mod_cast hM_pos t
    have hterm : ∀ i : Fin (M t), ∀ c : Fin n,
        (F₀ u (Sum.inr ⟨t, (i, c)⟩) - F₀ v (Sum.inr ⟨t, (i, c)⟩)) ^ 2 =
          (1 / (M t : ℝ)) *
            (activeClusterCoord G ρ (P t i) c u - activeClusterCoord G ρ (P t i) c v) ^ 2 := by
      intro i c
      dsimp only [F₀, raoRawCoord]
      have hsub :
          1 / Real.sqrt (M t : ℝ) * activeClusterCoord G ρ (P t i) c u -
            1 / Real.sqrt (M t : ℝ) * activeClusterCoord G ρ (P t i) c v =
          (1 / Real.sqrt (M t : ℝ)) *
            (activeClusterCoord G ρ (P t i) c u - activeClusterCoord G ρ (P t i) c v) := by ring
      rw [hsub, mul_pow, one_div, inv_pow, Real.sq_sqrt hM_r.le, ← one_div]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_le : ∑ i : Fin (M t), ∑ c : Fin n,
          (activeClusterCoord G ρ (P t i) c u - activeClusterCoord G ρ (P t i) c v) ^ 2 ≤
        (M t : ℝ) * (2 * (G.dist u v : ℝ) ^ 2) := by
      calc ∑ i : Fin (M t), ∑ c : Fin n,
            (activeClusterCoord G ρ (P t i) c u - activeClusterCoord G ρ (P t i) c v) ^ 2
          ≤ ∑ _i : Fin (M t), 2 * (G.dist u v : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              sum_sq_activeClusterCoord_le hConnG ρ (hP_mem t i) (hP_eq t i) u v
        _ = (M t : ℝ) * (2 * (G.dist u v : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc 1 / (M t : ℝ) *
          ∑ i : Fin (M t), ∑ c : Fin n,
            (activeClusterCoord G ρ (P t i) c u - activeClusterCoord G ρ (P t i) c v) ^ 2
        ≤ 1 / (M t : ℝ) * ((M t : ℝ) * (2 * (G.dist u v : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * (G.dist u v : ℝ) ^ 2 := by
          have hne : (M t : ℝ) ≠ 0 := hM_r.ne'
          field_simp
  have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hK_le : (K : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hpow : 2 ^ K ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpow_r : ((2 : ℝ) ^ K) ≤ (n : ℝ) := by exact_mod_cast hpow
    have hlog_le := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog_le
    have hlog2 := half_lt_log_two
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith
  have hub_sq : Dist.dist (f u) (f v) ^ 2 ≤
      (2400 * Real.sqrt (Real.log (n : ℝ)) * (G.dist u v : ℝ)) ^ 2 := by
    have hscales : ∑ t : Fin (K + 1), ∑ i : Fin (M t), ∑ c : Fin n,
          (F₀ u (Sum.inr ⟨t, (i, c)⟩) - F₀ v (Sum.inr ⟨t, (i, c)⟩)) ^ 2 ≤
        ((K : ℝ) + 1) * (2 * (G.dist u v : ℝ) ^ 2) := by
      calc ∑ t : Fin (K + 1), ∑ i : Fin (M t), ∑ c : Fin n,
            (F₀ u (Sum.inr ⟨t, (i, c)⟩) - F₀ v (Sum.inr ⟨t, (i, c)⟩)) ^ 2
          ≤ ∑ _t : Fin (K + 1), 2 * (G.dist u v : ℝ) ^ 2 :=
            Finset.sum_le_sum fun t _ ↦ hscale_ub t
        _ = ((K : ℝ) + 1) * (2 * (G.dist u v : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have htot_raw : (∑ c : Fin n, (F₀ u (Sum.inl c) - F₀ v (Sum.inl c)) ^ 2) +
          ∑ t : Fin (K + 1), ∑ i : Fin (M t), ∑ c : Fin n,
            (F₀ u (Sum.inr ⟨t, (i, c)⟩) - F₀ v (Sum.inr ⟨t, (i, c)⟩)) ^ 2 ≤
        12 * Real.log (n : ℝ) * (G.dist u v : ℝ) ^ 2 := by
      have hfactor : 2 + ((K : ℝ) + 1) * 2 ≤ 12 * Real.log (n : ℝ) := by linarith
      have hd_nn : 0 ≤ (G.dist u v : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    rw [hdist_sq, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    have hd_nn : 0 ≤ (G.dist u v : ℝ) ^ 2 := sq_nonneg _
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
    nlinarith
  have hlb_sq : (G.dist u v : ℝ) ^ 2 ≤ Dist.dist (f u) (f v) ^ 2 := by
    by_cases huv : u = v
    · subst huv; simp
    have hscales_nn : 0 ≤ ∑ t : Fin (K + 1), ∑ i : Fin (M t), ∑ c : Fin n,
        (F₀ u (Sum.inr ⟨t, (i, c)⟩) - F₀ v (Sum.inr ⟨t, (i, c)⟩)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hd240 : G.dist u v < 240
    · have hbase_two : ∑ c : Fin n, (F₀ u (Sum.inl c) - F₀ v (Sum.inl c)) ^ 2 = 2 := by
        rw [hbase_eq, ite_eq_right huv]
      have hd_r : (G.dist u v : ℝ) ≤ 240 := by exact_mod_cast hd240.le
      have hd_nn : (0 : ℝ) ≤ (G.dist u v : ℝ) := Nat.cast_nonneg _
      rw [hdist_sq, hbase_two]
      nlinarith
    · push Not at hd240
      have hd_lt_n : G.dist u v < n := dist_lt_card_fin hConnG u v
      let q := G.dist u v / 240
      let t_val := Nat.log 2 q
      have ht_le_K : t_val ≤ K := Nat.log_mono_right ((Nat.div_le_self _ _).trans hd_lt_n.le)
      let t₀ : Fin (K + 1) := ⟨t_val, by omega⟩
      let ρ := 2 ^ t₀.val
      have hρ_lo : 240 * ρ ≤ G.dist u v := by
        have h1 : ρ ≤ q := Nat.pow_log_le_self 2 (by omega)
        have hdiv := Nat.div_add_mod (G.dist u v) 240
        have hmul : 240 * ρ ≤ 240 * q := Nat.mul_le_mul_left 240 h1
        omega
      have hρ_hi : G.dist u v < 480 * ρ := by
        have h1 : q < 2 ^ (t_val + 1) := Nat.lt_pow_succ_log_self (by decide) q
        have h2 : 2 ^ (t_val + 1) = 2 * ρ := by dsimp [ρ, t₀]; ring
        rw [h2] at h1
        have hdiv := Nat.div_add_mod (G.dist u v) 240
        have hmod : G.dist u v % 240 < 240 := Nat.mod_lt _ (by decide)
        have hmul : 240 * (q + 1) ≤ 240 * (2 * ρ) := Nat.mul_le_mul_left 240 h1
        omega
      have hM_r : 0 < (M t₀ : ℝ) := by exact_mod_cast hM_pos t₀
      let Good : Finset (Fin (M t₀)) := @Finset.filter (Fin (M t₀))
        (fun i ↦ ∀ y : Fin n, G.dist u y ≤ ρ → y ∈ P t₀ i u)
        (Classical.decPred _) Finset.univ
      have hGood_card : M t₀ ≤ 2 * #Good := hP_pad t₀ u
      have hi_lb : ∀ i ∈ Good,
          (ρ : ℝ) ^ 2 / (M t₀ : ℝ) ≤
            ∑ c : Fin n, (F₀ u (Sum.inr ⟨t₀, (i, c)⟩) - F₀ v (Sum.inr ⟨t₀, (i, c)⟩)) ^ 2 := by
        intro i hi
        let cu := (P t₀ i u).min' ⟨u, hP_mem t₀ i u⟩
        have hpad_u : ∀ y : Fin n, G.dist u y ≤ ρ → y ∈ P t₀ i u :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi).2
        have hv_not_Pu : v ∉ P t₀ i u := by
          intro hvPu
          have hdiam := hP_diam t₀ i u u v (hP_mem t₀ i u) hvPu
          change G.dist u v < 240 * ρ at hdiam
          omega
        have hcu_u : activeClusterCoord G ρ (P t₀ i) cu u = (ρ : ℝ) := by
          rw [activeClusterCoord_at_min G ρ (hP_mem t₀ i) (hP_eq t₀ i) u,
            clusterDistNat_eq_rho hpad_u]
        have hcu_v : activeClusterCoord G ρ (P t₀ i) cu v = 0 := by
          have hne_c : cu ≠ (P t₀ i v).min' ⟨v, hP_mem t₀ i v⟩ := by
            intro heq_c
            have hm_in_Pv : (P t₀ i v).min' ⟨v, hP_mem t₀ i v⟩ ∈ P t₀ i v :=
              Finset.min'_mem (P t₀ i v) ⟨v, hP_mem t₀ i v⟩
            rw [← heq_c] at hm_in_Pv
            have hP_eq_v : P t₀ i cu = P t₀ i v := hP_eq t₀ i v cu hm_in_Pv
            have hP_eq_u : P t₀ i cu = P t₀ i u :=
              hP_eq t₀ i u cu (Finset.min'_mem (P t₀ i u) ⟨u, hP_mem t₀ i u⟩)
            exact hv_not_Pu (hP_eq_u ▸ hP_eq_v ▸ hP_mem t₀ i v)
          exact activeClusterCoord_eq_zero_of_ne_min G ρ (hP_mem t₀ i) (hP_eq t₀ i) cu v hne_c
        have hsingle : (F₀ u (Sum.inr ⟨t₀, (i, cu)⟩) - F₀ v (Sum.inr ⟨t₀, (i, cu)⟩)) ^ 2 ≤
            ∑ c : Fin n, (F₀ u (Sum.inr ⟨t₀, (i, c)⟩) - F₀ v (Sum.inr ⟨t₀, (i, c)⟩)) ^ 2 :=
          Finset.single_le_sum
            (f := fun c : Fin n ↦ (F₀ u (Sum.inr ⟨t₀, (i, c)⟩) - F₀ v (Sum.inr ⟨t₀, (i, c)⟩)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ cu)
        refine hsingle.trans' ?_
        dsimp only [F₀, raoRawCoord]
        change (ρ : ℝ) ^ 2 / (M t₀ : ℝ) ≤
          (1 / Real.sqrt (M t₀ : ℝ) * activeClusterCoord G ρ (P t₀ i) cu u -
            1 / Real.sqrt (M t₀ : ℝ) * activeClusterCoord G ρ (P t₀ i) cu v) ^ 2
        rw [hcu_u, hcu_v, mul_zero, sub_zero, mul_pow, one_div, inv_pow,
          Real.sq_sqrt hM_r.le, div_eq_inv_mul, mul_comm]
      have ht₀_lb : (G.dist u v : ℝ) ^ 2 / 460800 ≤
          ∑ i : Fin (M t₀), ∑ c : Fin n,
            (F₀ u (Sum.inr ⟨t₀, (i, c)⟩) - F₀ v (Sum.inr ⟨t₀, (i, c)⟩)) ^ 2 := by
        have hsum_good : (#Good : ℝ) * ((ρ : ℝ) ^ 2 / (M t₀ : ℝ)) ≤
            ∑ i : Fin (M t₀), ∑ c : Fin n,
              (F₀ u (Sum.inr ⟨t₀, (i, c)⟩) - F₀ v (Sum.inr ⟨t₀, (i, c)⟩)) ^ 2 := by
          calc (#Good : ℝ) * ((ρ : ℝ) ^ 2 / (M t₀ : ℝ))
              = ∑ _i ∈ Good, (ρ : ℝ) ^ 2 / (M t₀ : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ Good, ∑ c : Fin n,
                  (F₀ u (Sum.inr ⟨t₀, (i, c)⟩) - F₀ v (Sum.inr ⟨t₀, (i, c)⟩)) ^ 2 :=
                Finset.sum_le_sum hi_lb
            _ ≤ ∑ i : Fin (M t₀), ∑ c : Fin n,
                  (F₀ u (Sum.inr ⟨t₀, (i, c)⟩) - F₀ v (Sum.inr ⟨t₀, (i, c)⟩)) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hgood_r : (M t₀ : ℝ) ≤ 2 * (#Good : ℝ) := by exact_mod_cast hGood_card
        have hhalf : (ρ : ℝ) ^ 2 / 2 ≤ (#Good : ℝ) * ((ρ : ℝ) ^ 2 / (M t₀ : ℝ)) := by
          have h1 : (1 / 2 : ℝ) ≤ (#Good : ℝ) / (M t₀ : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hM_r]
            linarith
          calc (ρ : ℝ) ^ 2 / 2 = (1 / 2 : ℝ) * (ρ : ℝ) ^ 2 := by ring
            _ ≤ ((#Good : ℝ) / (M t₀ : ℝ)) * (ρ : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ = (#Good : ℝ) * ((ρ : ℝ) ^ 2 / (M t₀ : ℝ)) := by ring
        have hd_le_480 : (G.dist u v : ℝ) ≤ 480 * (ρ : ℝ) := by exact_mod_cast hρ_hi.le
        have hd_sq_le : (G.dist u v : ℝ) ^ 2 ≤ (480 * (ρ : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_480 2
        linarith
      have hall_scales_lb : (G.dist u v : ℝ) ^ 2 / 460800 ≤
          ∑ t : Fin (K + 1), ∑ i : Fin (M t), ∑ c : Fin n,
            (F₀ u (Sum.inr ⟨t, (i, c)⟩) - F₀ v (Sum.inr ⟨t, (i, c)⟩)) ^ 2 :=
        ht₀_lb.trans (Finset.single_le_sum
          (f := fun t : Fin (K + 1) ↦ ∑ i : Fin (M t), ∑ c : Fin n,
            (F₀ u (Sum.inr ⟨t, (i, c)⟩) - F₀ v (Sum.inr ⟨t, (i, c)⟩)) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ t₀))
      have hbase_nn : 0 ≤ ∑ c : Fin n, (F₀ u (Sum.inl c) - F₀ v (Sum.inl c)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [hdist_sq]
      linarith
  exact ⟨le_of_sq_le_sq hlb_sq dist_nonneg,
    le_of_sq_le_sq hub_sq
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _))⟩

/-- **Rao's Planar Graph Geodesic Embedding Theorem** (S. Rao, "Small distortion and volume
preserving embeddings for planar and Euclidean metrics", *Proc. 15th Annual Symposium on
Computational Geometry (SoCG 1999)*, ACM, pp. 300–306, Theorem 9): there exists a universal constant
`C > 0` such that for every finite connected topologically planar simple graph `G` on `V` with
`2 ≤ Fintype.card V`, there exist a dimension `D : ℕ` and an embedding
`f : V → EuclideanSpace ℝ (Fin D)` satisfying
`(G.dist u v : ℝ) ≤ dist (f u) (f v) ≤ C * √(log |V|) * (G.dist u v : ℝ)` for all `u, v : V`. -/
theorem exists_rao_planar_geodesic_embedding.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.IsTopologicallyPlanar → G.Connected → 2 ≤ Fintype.card V →
      ∃ (D : ℕ) (f : V → EuclideanSpace ℝ (Fin D)), ∀ u v : V,
        (G.dist u v : ℝ) ≤ Dist.dist (f u) (f v) ∧
          Dist.dist (f u) (f v) ≤
            C * Real.sqrt (Real.log (Fintype.card V : ℝ)) * (G.dist u v : ℝ) := by
  refine ⟨2400, by norm_num, ?_⟩
  intro V _ G hPlan hConn hcard
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by simp [G'] }
  have hPlan' : G'.IsTopologicallyPlanar := (Iso.isTopologicallyPlanar_iff iso).mp hPlan
  have hConn' : G'.Connected := iso.connected_iff.mp hConn
  have hNoK33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G' :=
    hPlan'.not_isMinor_completeBipartiteGraph_fin3
  obtain ⟨D, f', hf'⟩ := exists_rao_fin G' hcard hConn' hNoK33
  refine ⟨D, fun v ↦ f' (e v), fun u v ↦ ?_⟩
  have hdist : G'.dist (e u) (e v) = G.dist u v := iso.dist_eq u v
  simpa only [hdist] using hf' (e u) (e v)

/-- **Dimension-reduced Rao Planar Geodesic Embedding** (Rao 1999, Section 4 via
Johnson--Lindenstrauss): there exist universal constants `C₁, C₂ > 0` such that every finite
connected topologically planar simple graph `G` on `|V| ≥ 2` vertices embeds into
`EuclideanSpace ℝ (Fin D)` with `D ≤ C₂ * log |V|` and geodesic bi-Lipschitz distortion at most
`C₁ * √(log |V|)`. -/
theorem exists_rao_planar_geodesic_embedding_low_dim.{u} :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.IsTopologicallyPlanar → G.Connected → 2 ≤ Fintype.card V →
      ∃ (D : ℕ) (f : V → EuclideanSpace ℝ (Fin D)),
        (D : ℝ) ≤ C₂ * Real.log (Fintype.card V : ℝ) ∧
        ∀ u v : V,
          (G.dist u v : ℝ) ≤ Dist.dist (f u) (f v) ∧
            Dist.dist (f u) (f v) ≤
              C₁ * Real.sqrt (Real.log (Fintype.card V : ℝ)) * (G.dist u v : ℝ) := by
  obtain ⟨C, hC, hRao⟩ := exists_rao_planar_geodesic_embedding.{u}
  refine ⟨Real.sqrt 3 * C, 50, mul_pos (Real.sqrt_pos.mpr (by norm_num)) hC, by norm_num, ?_⟩
  intro V _ G hPlan hConn hcard
  obtain ⟨D, f, hf⟩ := hRao G hPlan hConn hcard
  let M : ℕ := Fintype.card V
  let D' : ℕ := Nat.ceil (48 * Real.log (M : ℝ))
  have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
  have hlog2_le : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) h2M
  have hhalf_lt_logM : (1 / 2 : ℝ) < Real.log (M : ℝ) := half_lt_log_two.trans_le hlog2_le
  have hD'_nonneg : 0 ≤ 48 * Real.log (M : ℝ) := by linarith
  have hD'_lt : (D' : ℝ) < 48 * Real.log (M : ℝ) + 1 := Nat.ceil_lt_add_one hD'_nonneg
  have hD'_dim : (D' : ℝ) ≤ 50 * Real.log (M : ℝ) := by linarith
  have hD'_jl :
      4 * Real.log (M : ℝ) / ((1 / 2 : ℝ) ^ 2 / 2 - (1 / 2 : ℝ) ^ 3 / 3) ≤ (D' : ℝ) := by
    have h48 : 4 * Real.log (M : ℝ) / ((1 / 2 : ℝ) ^ 2 / 2 - (1 / 2 : ℝ) ^ 3 / 3) =
        48 * Real.log (M : ℝ) := by ring
    rw [h48]
    exact Nat.le_ceil _
  let e : Fin M ≃ V := (Fintype.equivFin V).symm
  obtain ⟨φ, hφ⟩ := ProbabilityTheory.exists_linearMap_johnsonLindenstrauss
    (M := M) (n := D) (k := D') hcard (η := 1 / 2) (by norm_num) (by norm_num) hD'_jl
    (fun i ↦ f (e i))
  let f' : V → EuclideanSpace ℝ (Fin D') := fun v ↦ Real.sqrt 2 • φ (f v)
  refine ⟨D', f', hD'_dim, fun u v ↦ ?_⟩
  have huv_orig := hf u v
  have hφ_uv := hφ (e.symm u) (e.symm v)
  simp only [e.apply_symm_apply] at hφ_uv
  have hnorm_sq_f' : Dist.dist (f' u) (f' v) ^ 2 = 2 * ‖φ (f u) - φ (f v)‖ ^ 2 := by
    rw [dist_eq_norm]
    have hsub : f' u - f' v = Real.sqrt 2 • (φ (f u) - φ (f v)) := by
      simp [f', smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      Real.sq_sqrt (by norm_num)]
  have hnorm_sq_f : Dist.dist (f u) (f v) ^ 2 = ‖f u - f v‖ ^ 2 := by rw [dist_eq_norm]
  have hlo_f : Dist.dist (f u) (f v) ≤ Dist.dist (f' u) (f' v) := by
    have hsq : Dist.dist (f u) (f v) ^ 2 ≤ Dist.dist (f' u) (f' v) ^ 2 := by
      rw [hnorm_sq_f, hnorm_sq_f']
      linarith [hφ_uv.1]
    exact le_of_sq_le_sq hsq dist_nonneg
  have hhi_f : Dist.dist (f' u) (f' v) ≤ Real.sqrt 3 * Dist.dist (f u) (f v) := by
    have hsq : Dist.dist (f' u) (f' v) ^ 2 ≤ (Real.sqrt 3 * Dist.dist (f u) (f v)) ^ 2 := by
      rw [hnorm_sq_f', mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq_f]
      linarith [hφ_uv.2]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 3) dist_nonneg)
  refine ⟨huv_orig.1.trans hlo_f, hhi_f.trans ?_⟩
  calc Real.sqrt 3 * Dist.dist (f u) (f v)
      ≤ Real.sqrt 3 * (C * Real.sqrt (Real.log (M : ℝ)) * (G.dist u v : ℝ)) :=
        mul_le_mul_of_nonneg_left huv_orig.2 (Real.sqrt_nonneg 3)
    _ = Real.sqrt 3 * C * Real.sqrt (Real.log (M : ℝ)) * (G.dist u v : ℝ) := by ring

end RaoPlanarPillar

/-! ### 2. Unmarked Path Graph Base Cases -/

section PathGraphBaseCases

/-- Every finite path graph `SimpleGraph.pathGraph n` (`n : ℕ`) is topologically planar. -/
theorem isTopologicallyPlanar_pathGraph (n : ℕ) : (pathGraph n).IsTopologicallyPlanar :=
  (isTopologicallyPlanar_cycleGraph n).mono pathGraph_le_cycleGraph

private lemma exists_walk_pathGraph_of_add {n k : ℕ} :
    ∀ {a b : Fin n}, a.val + k = b.val → ∃ w : (pathGraph n).Walk a b, w.length = k := by
  induction k with
  | zero =>
    intro a b hab
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro a b hab
    let a' : Fin n := ⟨a.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj a a' := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨w, hw⟩ := ih (a := a') (b := b) (by simp [a']; omega)
    exact ⟨Walk.cons hadj w, by simp [hw]⟩

private lemma natAbs_sub_le_walk_length_pathGraph {n : ℕ} {u v : Fin n}
    (w : (pathGraph n).Walk u v) :
    Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj p ih =>
    have hadj_val : a.val + 1 = b.val ∨ b.val + 1 = a.val := pathGraph_adj.mp hadj
    have hab : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ 1 := by
      rcases hadj_val with h | h <;> omega
    have htri : Int.natAbs ((a : ℤ) - (c : ℤ)) ≤
        Int.natAbs ((a : ℤ) - (b : ℤ)) + Int.natAbs ((b : ℤ) - (c : ℤ)) := by
      have hsum : ((a : ℤ) - (c : ℤ)) = ((a : ℤ) - (b : ℤ)) + ((b : ℤ) - (c : ℤ)) := by ring
      rw [hsum]
      exact Int.natAbs_add_le _ _
    simp only [Walk.length_cons]
    omega

private lemma pathGraph_dist_eq_natAbs {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = Int.natAbs ((u : ℤ) - (v : ℤ)) := by
  have hne : n ≠ 0 := by rintro rfl; exact Fin.elim0 u
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr hne
  apply le_antisymm
  · rcases le_total u.val v.val with huv | hvu
    · obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_add (k := v.val - u.val) (a := u) (b := v)
        (by omega)
      have hle : (pathGraph n).dist u v ≤ w.length := dist_le w
      omega
    · obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_add (k := u.val - v.val) (a := v) (b := u)
        (by omega)
      have hle : (pathGraph n).dist v u ≤ w.length := dist_le w
      rw [dist_comm] at hle
      omega
  · obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
    rw [← hw]
    exact natAbs_sub_le_walk_length_pathGraph w

/-- Exact one-dimensional isometric Euclidean embedding of the geodesic metric of
`SimpleGraph.pathGraph n`. -/
theorem exists_pathGraph_geodesic_euclidean_embedding (n : ℕ) :
    ∃ f : Fin n → EuclideanSpace ℝ (Fin 1),
      ∀ u v : Fin n, Dist.dist (f u) (f v) = ((pathGraph n).dist u v : ℝ) := by
  refine ⟨fun u ↦ WithLp.toLp 2 (fun _ ↦ (u.val : ℝ)), fun u v ↦ ?_⟩
  rw [EuclideanSpace.dist_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.dist_eq,
    sq_abs, Real.sqrt_sq_eq_abs, pathGraph_dist_eq_natAbs u v]
  rw [← Int.cast_natCast (Int.natAbs _), Int.natCast_natAbs, Int.cast_abs]
  push_cast
  rfl

end PathGraphBaseCases

/-! ### 3. Expander Poincaré Inequality and Sharpness Obstruction -/

section ExpanderObstruction

private lemma toDigraph_adjMatrix_transpose_real {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.toDigraph.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := by
  classical
  ext u v
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

private lemma poincare_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ)
    (g : V → ℝ) (hg : ∑ u : V, g u = 0) :
    ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, (g u - g v) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u, (g u - g v) ^ 2 := by
  classical
  have hdig := (Digraph.isSpectralExpander_iff_transpose_mulVec.mp
    hG.toDigraph_isSpectralExpander).2.2 g hg
  rw [toDigraph_adjMatrix_transpose_real] at hdig
  have hgg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g (G.adjMatrix ℝ *ᵥ g)
  have hcs' : (g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) ^ 2 ≤ (μ * (g ⬝ᵥ g)) ^ 2 := by
    calc (g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) ^ 2
        ≤ (g ⬝ᵥ g) * ((G.adjMatrix ℝ *ᵥ g) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) := by
          simpa only [dotProduct, sq] using hcs
      _ ≤ (g ⬝ᵥ g) * (μ ^ 2 * (g ⬝ᵥ g)) := mul_le_mul_of_nonneg_left hdig hgg
      _ = (μ * (g ⬝ᵥ g)) ^ 2 := by ring
  have hdot_le : g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ μ * (g ⬝ᵥ g) :=
    (abs_le_of_sq_le_sq' hcs' (mul_nonneg hG.nonneg hgg)).2
  have hfull : ∑ u : V, ∑ v : V, (g u - g v) ^ 2 = 2 * (Fintype.card V : ℝ) * (g ⬝ᵥ g) := by
    have hexp : ∀ u v : V, (g u - g v) ^ 2 = g u ^ 2 + g v ^ 2 - 2 * (g u * g v) :=
      fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hg, mul_zero,
      sub_zero, dotProduct, sq]
    ring
  have hedge : ∑ u : V, ∑ v ∈ G.neighborFinset u, (g u - g v) ^ 2 =
      2 * (d : ℝ) * (g ⬝ᵥ g) - 2 * (g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) := by
    have hexp : ∀ u v : V, (g u - g v) ^ 2 = g u ^ 2 + g v ^ 2 - 2 * (g u * g v) :=
      fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hleft : ∑ u : V, ∑ _v ∈ G.neighborFinset u, g u ^ 2 = (d : ℝ) * (g ⬝ᵥ g) := by
      have hterm : ∀ u : V, ∑ _v ∈ G.neighborFinset u, g u ^ 2 = (d : ℝ) * (g u * g u) :=
          fun u ↦ by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hG.isRegularOfDegree.degree_eq u,
          nsmul_eq_mul, sq]
      simp_rw [hterm, ← Finset.mul_sum]
      rfl
    have hright : ∑ u : V, ∑ v ∈ G.neighborFinset u, g v ^ 2 = (d : ℝ) * (g ⬝ᵥ g) := by
      have hite : ∀ u : V, ∑ v ∈ G.neighborFinset u, g v ^ 2 =
          ∑ v : V, if G.Adj u v then g v ^ 2 else 0 := fun u ↦ by
        rw [G.neighborFinset_eq_filter, Finset.sum_filter]
      simp_rw [hite]
      rw [Finset.sum_comm]
      have hswap : ∀ v : V, ∑ u : V, (if G.Adj u v then g v ^ 2 else 0) =
          (d : ℝ) * (g v * g v) := fun v ↦ by
        have hif : ∀ u : V, (if G.Adj u v then g v ^ 2 else 0) =
            if G.Adj v u then g v ^ 2 else 0 := fun u ↦ by simp [G.adj_comm]
        simp_rw [hif, ← Finset.sum_filter, ← G.neighborFinset_eq_filter, Finset.sum_const,
          G.card_neighborFinset_eq_degree, hG.isRegularOfDegree.degree_eq v, nsmul_eq_mul, sq]
      simp_rw [hswap, ← Finset.mul_sum]
      rfl
    have hcross : ∑ u : V, ∑ v ∈ G.neighborFinset u, 2 * (g u * g v) =
        2 * (g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) := by
      simp_rw [← Finset.mul_sum]
      simp_rw [← adjMatrix_mulVec_apply]
      rfl
    rw [hleft, hright, hcross]
    ring
  rw [hfull, hedge]
  have h1 : ((d : ℝ) - μ) * (g ⬝ᵥ g) ≤ (d : ℝ) * (g ⬝ᵥ g) - g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) := by
    linarith
  have hN : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Expander Poincaré inequality** for vector-valued maps into `EuclideanSpace ℝ (Fin D)`:
for any `(d, μ)`-spectral expander `G` on `V` and any `f : V → EuclideanSpace ℝ (Fin D)`,
`(d - μ) * ∑ u, ∑ v, dist (f u) (f v) ^ 2 ≤`
`|V| * ∑ u, ∑ v ∈ G.neighborFinset u, dist (f u) (f v) ^ 2`. -/
theorem IsSpectralExpander.sum_sub_sq_le_adj_spectralGap {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ)
    {D : ℕ} (f : V → EuclideanSpace ℝ (Fin D)) :
    ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, Dist.dist (f u) (f v) ^ 2 ≤
      (Fintype.card V : ℝ) *
        ∑ u : V, ∑ v ∈ G.neighborFinset u, Dist.dist (f u) (f v) ^ 2 := by
  classical
  have : Nonempty V := hG.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let g : Fin D → V → ℝ := fun k u ↦ (f u) k - (∑ w : V, (f w) k) / (Fintype.card V : ℝ)
  have hzero : ∀ k : Fin D, ∑ u : V, g k u = 0 := fun k ↦ by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hcoord : ∀ k : Fin D,
      ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, ((f u) k - (f v) k) ^ 2 ≤
        (Fintype.card V : ℝ) *
          ∑ u : V, ∑ v ∈ G.neighborFinset u, ((f u) k - (f v) k) ^ 2 := fun k ↦ by
    have hdiff : ∀ u v : V, (g k u - g k v) ^ 2 = ((f u) k - (f v) k) ^ 2 := fun u v ↦ by
      simp only [g]
      ring
    have hpoinc := poincare_real hG (g k) (hzero k)
    simp_rw [hdiff] at hpoinc
    refine hpoinc.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp [G.mem_neighborFinset]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hcoord k
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hdist_sq :
      ∀ u v : V, ∑ k : Fin D, ((f u) k - (f v) k) ^ 2 = Dist.dist (f u) (f v) ^ 2 :=
    fun u v ↦ by
      rw [EuclideanSpace.dist_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.dist_eq, sq_abs]
  have hlhs : (∑ k : Fin D, ∑ u : V, ∑ v : V, ((f u) k - (f v) k) ^ 2) =
      ∑ u : V, ∑ v : V, Dist.dist (f u) (f v) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ hdist_sq u v
  have hrhs : (∑ k : Fin D, ∑ u : V, ∑ v ∈ G.neighborFinset u, ((f u) k - (f v) k) ^ 2) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, Dist.dist (f u) (f v) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ hdist_sq u v
  rwa [hlhs, hrhs] at hsum

private lemma card_closedBall_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hConn : G.Connected) {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d) :
    ∀ (r : ℕ) (u : V), #(Finset.univ.filter (fun v ↦ G.dist u v ≤ r)) ≤ (d + 1) ^ r
  | 0, u => by
    classical
    have heq : Finset.univ.filter (fun v ↦ G.dist u v ≤ 0) = {u} := by
      ext v
      simp [hConn.dist_eq_zero_iff, eq_comm]
    rw [heq, Finset.card_singleton, pow_zero]
  | r + 1, u => by
    classical
    let S := Finset.univ.filter (fun v ↦ G.dist u v ≤ r)
    have hsub : Finset.univ.filter (fun v ↦ G.dist u v ≤ r + 1) ⊆
        S ∪ S.biUnion (fun w ↦ G.neighborFinset w) := by
      intro v hv
      have hdist : G.dist u v ≤ r + 1 := (Finset.mem_filter.mp hv).2
      by_cases hle : G.dist u v ≤ r
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      · have heq : G.dist u v = r + 1 := by omega
        obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist u v
        have hrev_len : p.reverse.length = r + 1 := by rw [Walk.length_reverse, hp, heq]
        cases hrev : p.reverse with
        | nil => simp [hrev] at hrev_len
        | @cons _ w _ hadj q =>
          have hq_len : q.length = r := by
            rw [hrev, Walk.length_cons] at hrev_len
            omega
          have huw : G.dist u w ≤ r := by
            have hle_q := dist_le q.reverse
            rwa [Walk.length_reverse, hq_len] at hle_q
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
          · exact (G.mem_neighborFinset w v).mpr hadj.symm
    have hih := card_closedBall_le hConn hdeg r u
    have hbi : #(S.biUnion (fun w ↦ G.neighborFinset w)) ≤ d * #S := by
      calc #(S.biUnion (fun w ↦ G.neighborFinset w))
          ≤ ∑ w ∈ S, #(G.neighborFinset w) := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ S, d := Finset.sum_le_sum fun w _ ↦ by
            rw [G.card_neighborFinset_eq_degree]; exact hdeg w
        _ = d * #S := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc #(Finset.univ.filter (fun v ↦ G.dist u v ≤ r + 1))
        ≤ #(S ∪ S.biUnion (fun w ↦ G.neighborFinset w)) := Finset.card_le_card hsub
      _ ≤ #S + #(S.biUnion (fun w ↦ G.neighborFinset w)) := Finset.card_union_le _ _
      _ ≤ #S + d * #S := Nat.add_le_add_left hbi _
      _ = (d + 1) * #S := by ring
      _ ≤ (d + 1) * (d + 1) ^ r := Nat.mul_le_mul_left _ hih
      _ = (d + 1) ^ (r + 1) := by ring

/-- **Sharpness obstruction for Rao's embedding theorem**: for every `C : ℝ`, there exists a finite
connected non-planar simple graph `G` on `n ≥ 2` vertices (obtained from a constant-degree spectral
expander family of degree `d ≥ 7`) such that `G` admits no Euclidean embedding of geodesic
distortion at most `C * √(log n)`. -/
theorem exists_isSpectralExpander_no_rao_embedding (C : ℝ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      2 ≤ n ∧ G.Connected ∧ ¬ G.IsTopologicallyPlanar ∧
      ∀ (D : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin D)),
        ¬ ∀ u v : Fin n, (G.dist u v : ℝ) ≤ Dist.dist (f u) (f v) ∧
          Dist.dist (f u) (f v) ≤ C * Real.sqrt (Real.log (n : ℝ)) * (G.dist u v : ℝ) := by
  classical
  obtain ⟨d, hd1, hd7, N₀, hfam⟩ := exists_isSpectralExpander_family_ge 7
    (ε := 1 / 2) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let A : ℝ := |4 * C ^ 2 * Real.log 4|
  let B : ℝ := |4 * C ^ 2 * Real.log ((d + 1 : ℕ) : ℝ)|
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (A + B + 1) ((N₀ : ℝ) + 1))
  have hm_AB : A + B + 1 < (m : ℝ) := (le_max_left _ _).trans_lt hm_gt
  have hm_N0 : (N₀ : ℝ) + 1 < (m : ℝ) := (le_max_right _ _).trans_lt hm_gt
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) ≤ A + B := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this.le
  let N : ℕ := 4 * (d + 1) ^ m
  have hN0_le : N₀ ≤ N := by
    have hpow_gt : m < (d + 1) ^ m := Nat.lt_pow_self (by omega : 1 < d + 1)
    have hN0_lt_m : N₀ < m := by exact_mod_cast (show (N₀ : ℝ) < (m : ℝ) by linarith)
    have : m ≤ 4 * (d + 1) ^ m := by nlinarith
    omega
  obtain ⟨n, ⟨hn_lo, hn_hi⟩, G, hG⟩ := hfam N hN0_le
  have hn_ge_pow : 2 * (d + 1) ^ m ≤ n := by
    have h1 : ((2 * (d + 1) ^ m : ℕ) : ℝ) = (1 - (1 / 2 : ℝ)) * (N : ℝ) := by
      simp [N]; ring
    exact_mod_cast h1.le.trans hn_lo
  have hn_le_N : n ≤ N := by exact_mod_cast hn_hi
  have hd1_pow_ge : 8 ≤ (d + 1) ^ m := by
    calc 8 ≤ d + 1 := by omega
      _ = (d + 1) ^ 1 := (pow_one _).symm
      _ ≤ (d + 1) ^ m := Nat.pow_le_pow_right (by omega) hm1
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnotPlan : ¬ G.IsTopologicallyPlanar := by
    intro hPlan
    have heul := hPlan.satisfiesEulerPlanarBound.1 (by simpa [Nat.card_fin] using hn3)
    have hncard : G.edgeSet.ncard = #G.edgeFinset := by
      rw [← Set.fintypeCard_eq_ncard, G.card_edgeSet]
    have hhand : 2 * G.edgeSet.ncard = n * d := by
      rw [hncard, ← G.sum_degrees_eq_twice_card_edges]
      have hsum_deg : ∑ v : Fin n, G.degree v = ∑ _v : Fin n, d :=
        Finset.sum_congr rfl fun v _ ↦ hG.isRegularOfDegree.degree_eq v
      rw [hsum_deg, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [Nat.card_fin] at heul
    have hge : 7 * n ≤ n * d := by rw [Nat.mul_comm n d]; exact Nat.mul_le_mul_right n hd7
    omega
  refine ⟨n, G, hn2, hG.connected, hnotPlan, fun D f hf ↦ ?_⟩
  have hG_deg : ∀ v : Fin n, G.degree v ≤ d := fun v ↦ (hG.isRegularOfDegree.degree_eq v).le
  have hball : ∀ u : Fin n, #(Finset.univ.filter (fun v ↦ G.dist u v ≤ m)) ≤ (d + 1) ^ m :=
    card_closedBall_le hG.connected hG_deg m
  have hfar : ∀ u : Fin n,
      (n : ℝ) / 2 ≤ (#(Finset.univ.filter (fun v ↦ m < G.dist u v)) : ℝ) := by
    intro u
    have hpart : #(Finset.univ.filter (fun v ↦ G.dist u v ≤ m)) +
        #(Finset.univ.filter (fun v ↦ m < G.dist u v)) = n := by
      have hdisj : Disjoint (Finset.univ.filter (fun v ↦ G.dist u v ≤ m))
          (Finset.univ.filter (fun v ↦ m < G.dist u v)) := by
        rw [Finset.disjoint_filter]
        intro v _ h1 h2
        omega
      have hunion : Finset.univ.filter (fun v ↦ G.dist u v ≤ m) ∪
          Finset.univ.filter (fun v ↦ m < G.dist u v) = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (le_or_gt (G.dist u v) m)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    have hfar_nat : n - (d + 1) ^ m ≤ #(Finset.univ.filter (fun v ↦ m < G.dist u v)) := by
      have := hball u
      omega
    have hfar_real : ((n - (d + 1) ^ m : ℕ) : ℝ) ≤
        (#(Finset.univ.filter (fun v ↦ m < G.dist u v)) : ℝ) := by exact_mod_cast hfar_nat
    have hpow_le_n : ((d + 1) ^ m : ℝ) ≤ (n : ℝ) / 2 := by
      have : ((2 * (d + 1) ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_pow
      push_cast at this
      linarith
    have hsub_cast : ((n - (d + 1) ^ m : ℕ) : ℝ) = (n : ℝ) - (((d + 1) ^ m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hpow_cast : (((d + 1) ^ m : ℕ) : ℝ) = ((d : ℝ) + 1) ^ m := by push_cast; ring
    rw [hpow_cast] at hsub_cast
    linarith
  have hsum_dist_lb : (n : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / 2 ≤
      ∑ u : Fin n, ∑ v : Fin n, Dist.dist (f u) (f v) ^ 2 := by
    have hpair : ∀ u v : Fin n, (G.dist u v : ℝ) ^ 2 ≤ Dist.dist (f u) (f v) ^ 2 := fun u v ↦
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hf u v).1 2
    have hrow : ∀ u : Fin n,
        (n : ℝ) / 2 * ((m : ℝ) + 1) ^ 2 ≤ ∑ v : Fin n, (G.dist u v : ℝ) ^ 2 := by
      intro u
      let F := Finset.univ.filter (fun v : Fin n ↦ m < G.dist u v)
      calc (n : ℝ) / 2 * ((m : ℝ) + 1) ^ 2
          ≤ (#F : ℝ) * ((m : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (hfar u) (sq_nonneg _)
        _ = ∑ _v ∈ F, ((m : ℝ) + 1) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ F, (G.dist u v : ℝ) ^ 2 := Finset.sum_le_sum fun v hv ↦ by
            have hlt : m < G.dist u v := (Finset.mem_filter.mp hv).2
            have hle : (m : ℝ) + 1 ≤ (G.dist u v : ℝ) := by exact_mod_cast hlt
            exact pow_le_pow_left₀ (by positivity) hle 2
        _ ≤ ∑ v : Fin n, (G.dist u v : ℝ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun v ↦ sq_nonneg _
    calc (n : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / 2
        = ∑ _u : Fin n, (n : ℝ) / 2 * ((m : ℝ) + 1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, (G.dist u v : ℝ) ^ 2 := Finset.sum_le_sum fun u _ ↦ hrow u
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, Dist.dist (f u) (f v) ^ 2 :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair u v
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hedge_ub : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, Dist.dist (f u) (f v) ^ 2 ≤
      (n : ℝ) * (d : ℝ) * (C ^ 2 * Real.log (n : ℝ)) := by
    have hterm : ∀ u : Fin n, ∀ v ∈ G.neighborFinset u,
        Dist.dist (f u) (f v) ^ 2 ≤ C ^ 2 * Real.log (n : ℝ) := by
      intro u v hv
      have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
      have hdist1 : G.dist u v = 1 := by
        have hed : G.edist u v = 1 := edist_eq_one_iff_adj.mpr hadj
        simp [dist, hed]
      have hle := (hf u v).2
      rw [hdist1, Nat.cast_one, mul_one] at hle
      have hsq := pow_le_pow_left₀ dist_nonneg hle 2
      rwa [mul_pow, Real.sq_sqrt hlogn_nonneg] at hsq
    calc ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, Dist.dist (f u) (f v) ^ 2
        ≤ ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, (C ^ 2 * Real.log (n : ℝ)) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ hterm u v hv
      _ = ∑ _u : Fin n, (d : ℝ) * (C ^ 2 * Real.log (n : ℝ)) :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree,
              hG.isRegularOfDegree.degree_eq u, nsmul_eq_mul]
      _ = (n : ℝ) * (d : ℝ) * (C ^ 2 * Real.log (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hpoinc := hG.sum_sub_sq_le_adj_spectralGap f
  rw [Fintype.card_fin] at hpoinc
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpoinc_comb :
      ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / 2) ≤
        (n : ℝ) * ((n : ℝ) * (d : ℝ) * (C ^ 2 * Real.log (n : ℝ))) := by
    have hgap : (d : ℝ) - 1 / 2 * (d : ℝ) = (d : ℝ) / 2 := by ring
    rw [hgap] at hpoinc
    calc ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / 2)
        ≤ ((d : ℝ) / 2) * ∑ u : Fin n, ∑ v : Fin n, Dist.dist (f u) (f v) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_dist_lb (by positivity)
      _ ≤ (n : ℝ) * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, Dist.dist (f u) (f v) ^ 2 := hpoinc
      _ ≤ (n : ℝ) * ((n : ℝ) * (d : ℝ) * (C ^ 2 * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hedge_ub (Nat.cast_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcancel : ((m : ℝ) + 1) ^ 2 ≤ 4 * C ^ 2 * Real.log (n : ℝ) := by
    have hdiff : 0 ≤ (n : ℝ) ^ 2 * (d : ℝ) / 4 *
        (4 * C ^ 2 * Real.log (n : ℝ) - ((m : ℝ) + 1) ^ 2) := by
      have heq : (n : ℝ) ^ 2 * (d : ℝ) / 4 *
          (4 * C ^ 2 * Real.log (n : ℝ) - ((m : ℝ) + 1) ^ 2) =
          (n : ℝ) * ((n : ℝ) * (d : ℝ) * (C ^ 2 * Real.log (n : ℝ))) -
            ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / 2) := by ring
      linarith
    have hpos_fac : 0 < (n : ℝ) ^ 2 * (d : ℝ) / 4 := by positivity
    have hnn := nonneg_of_mul_nonneg_right hdiff hpos_fac
    linarith
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log 4 + (m : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) := by
    have hn_le_real : (n : ℝ) ≤ 4 * (((d + 1 : ℕ) : ℝ) ^ m) := by
      have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le_N
      have hN_cast : (N : ℝ) = 4 * (((d + 1 : ℕ) : ℝ) ^ m) := by
        dsimp [N]
        push_cast
        ring
      exact this.trans_eq hN_cast
    have hle := Real.log_le_log hn_pos hn_le_real
    have hpow_ne : (((d + 1 : ℕ) : ℝ) ^ m) ≠ 0 := by positivity
    rw [Real.log_mul (by norm_num) hpow_ne, Real.log_pow] at hle
    exact hle
  have hrhs_bound : 4 * C ^ 2 * Real.log (n : ℝ) ≤ A + B * (m : ℝ) := by
    have h1 : 4 * C ^ 2 * Real.log (n : ℝ) ≤
        4 * C ^ 2 * (Real.log 4 + (m : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogn_le (by positivity)
    calc 4 * C ^ 2 * Real.log (n : ℝ)
        ≤ 4 * C ^ 2 * Real.log 4 + (4 * C ^ 2 * Real.log ((d + 1 : ℕ) : ℝ)) * (m : ℝ) := by
          linarith
      _ ≤ |4 * C ^ 2 * Real.log 4| +
            |4 * C ^ 2 * Real.log ((d + 1 : ℕ) : ℝ)| * (m : ℝ) := by
          gcongr <;> exact le_abs_self _
      _ = A + B * (m : ℝ) := rfl
  have hquad : A + B * (m : ℝ) < ((m : ℝ) + 1) ^ 2 := by
    have hA_nn : 0 ≤ A := abs_nonneg _
    have hB_nn : 0 ≤ B := abs_nonneg _
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

end ExpanderObstruction

end SimpleGraph
