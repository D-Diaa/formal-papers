/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Distance Perron Eigenvectors, Transmission Bounds, and Diameter-Two Complements

This module develops Perron–Frobenius eigenvector theory, transmission and edge-count bounds, and
diameter-at-most-two complement identities for the distance spectral radius
`PaperLib.SimpleGraph.distSpectralRadius` (`ρ_D(G)`) of finite simple graphs under standard Lean
axioms.

Building on `PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius`, we establish the
Rayleigh equality criterion for `G.distanceMatrix ℝ`, existence and uniqueness of the strictly
positive unit distance Perron eigenvector `SimpleGraph.Connected.distPerronVec` together with
isomorphism and automorphism invariance, average and uniform transmission bounds, degree and
edge-count lower bounds, exact transmission formulas for connected graphs of diameter at most `2`,
the complement distance-matrix decomposition `D(G) = J - I + A(Gᶜ)`, the spectral comparison
`ρ_A(Gᶜ) ≤ ρ_D(G)` and complement resolvent identity, and the disconnected-complement sufficient
condition for diameter at most `2`.

## Main declarations

- **Rayleigh equality & distance Perron vector (`SimpleGraph`)**:
  `mulVec_eq_distSpectralRadius_smul_of_dotProduct`,
  `Connected.existsUnique_pos_unit_eigenvector_distSpectralRadius`, `Connected.distPerronVec`,
  `Connected.distPerronVec_pos`, `Connected.distPerronVec_dotProduct_self`,
  `Connected.distanceMatrix_mulVec_distPerronVec`, `Connected.distSpectralRadius_mul_distPerronVec`,
  `Connected.eq_distPerronVec`, `Connected.distPerronVec_comp_iso`,
  `Connected.distPerronVec_comp_aut`.
- **Transmission, degree, and edge-count bounds (`SimpleGraph`)**:
  `sum_transmission_div_card_le_distSpectralRadius`,
  `le_distSpectralRadius_of_forall_le_transmission`,
  `distSpectralRadius_le_of_forall_transmission_le`, `distSpectralRadius_top_fin_two`,
  `Connected.card_sub_one_le_distSpectralRadius`,
  `Connected.two_mul_card_sub_one_sub_degree_le_transmission`,
  `Connected.transmission_eq_of_ediam_le_two`,
  `Connected.card_le_distSpectralRadius_of_ediam_le_two_of_degree_le`,
  `not_card_le_distSpectralRadius_fin_one`,
  `Connected.two_mul_card_sub_one_sub_le_distSpectralRadius`.
- **Diameter at most `2` & complement bounds (`SimpleGraph`)**:
  `distanceMatrix_eq_of_ediam_le_two`, `Connected.adjSpectralRadius_compl_le_distSpectralRadius`,
  `Connected.smul_one_sub_adjMatrix_compl_mulVec_distPerronVec`,
  `ediam_le_two_of_two_le_card_connectedComponent_compl`.
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Rayleigh Equality and the Distance Perron Eigenvector -/

section DistPerronFrobenius

variable {V : Type*} [Fintype V]

/-- Rayleigh equality criterion: if a vector `c` attains equality in the Rayleigh upper bound for
`G.distanceMatrix ℝ`, then `c` is an eigenvector for
`PaperLib.SimpleGraph.distSpectralRadius G`. -/
theorem mulVec_eq_distSpectralRadius_smul_of_dotProduct [Nonempty V] {G : SimpleGraph V}
    {c : V → ℝ}
    (hc : c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) =
      PaperLib.SimpleGraph.distSpectralRadius G * (c ⬝ᵥ c)) :
    G.distanceMatrix ℝ *ᵥ c = PaperLib.SimpleGraph.distSpectralRadius G • c := by
  rw [PaperLib.SimpleGraph.distSpectralRadius_eq_maxEigenvalue] at hc ⊢
  exact (G.isSymm_distanceMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hc

/-- **Perron–Frobenius existence and uniqueness** for the distance matrix of a connected finite
simple graph `G`: there is a unique strictly positive unit vector `x : V → ℝ` satisfying
`G.distanceMatrix ℝ *ᵥ x = PaperLib.SimpleGraph.distSpectralRadius G • x`. -/
theorem Connected.existsUnique_pos_unit_eigenvector_distSpectralRadius {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃! x : V → ℝ, (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      G.distanceMatrix ℝ *ᵥ x = PaperLib.SimpleGraph.distSpectralRadius G • x := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨v₀⟩ := hG.nonempty
    have huniv : (Finset.univ : Finset V) = {v₀} := by
      ext u
      simp [Subsingleton.elim u v₀]
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, by simp [dotProduct, huniv], ?_⟩, ?_⟩
    · ext v
      rw [PaperLib.SimpleGraph.distSpectralRadius_of_subsingleton, zero_smul, Pi.zero_apply,
        Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun u _ ↦ by
        rw [Subsingleton.elim u v, distanceMatrix_self, zero_mul]
    · rintro y ⟨hy_pos, hy1, -⟩
      have hv₀ : y v₀ * y v₀ = 1 := by simpa [dotProduct, huniv] using hy1
      have hy0 : y v₀ = 1 := by nlinarith [hy_pos v₀]
      ext v
      rw [Subsingleton.elim v v₀, hy0]
  · obtain ⟨x, hx_pos, hx1, hx_eig⟩ :=
      PaperLib.SimpleGraph.Connected.exists_pos_unit_eigenvector_distSpectralRadius hG
    refine ⟨x, ⟨hx_pos, hx1, hx_eig⟩, ?_⟩
    rintro y ⟨hy_pos, hy1, hy_eig⟩
    have hy_ne : y ≠ 0 := fun h0 ↦ (hy_pos hG.nonempty.some).ne' (congrFun h0 _)
    have hirr := PaperLib.SimpleGraph.Connected.isIrreducible_distanceMatrix hG
    obtain ⟨c, hc_pos, rfl⟩ :=
      hirr.exists_pos_eq_smul_of_mulVec_eq_smul hx_pos hx_eig
        (fun v ↦ (hy_pos v).le) hy_ne hy_eig
    have hc_sq : c * c = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hx1,
        mul_one] at hy1
      exact hy1
    have hc1 : c = 1 := by nlinarith
    rw [hc1, one_smul]

/-- The unique strictly positive unit Perron eigenvector of `G.distanceMatrix ℝ` corresponding to
`PaperLib.SimpleGraph.distSpectralRadius G` for a connected finite simple graph `G`. -/
noncomputable def Connected.distPerronVec {G : SimpleGraph V} (hG : G.Connected) : V → ℝ :=
  Classical.choose hG.existsUnique_pos_unit_eigenvector_distSpectralRadius

/-- Every coordinate of `hG.distPerronVec` is strictly positive. -/
theorem Connected.distPerronVec_pos {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    0 < hG.distPerronVec v :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distSpectralRadius).1.1 v

/-- `hG.distPerronVec` is a unit vector in `ℝ^V`. -/
theorem Connected.distPerronVec_dotProduct_self {G : SimpleGraph V} (hG : G.Connected) :
    hG.distPerronVec ⬝ᵥ hG.distPerronVec = 1 :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distSpectralRadius).1.2.1

/-- `hG.distPerronVec` satisfies the eigenvalue equation
`G.distanceMatrix ℝ *ᵥ x = PaperLib.SimpleGraph.distSpectralRadius G • x`. -/
theorem Connected.distanceMatrix_mulVec_distPerronVec {G : SimpleGraph V} (hG : G.Connected) :
    G.distanceMatrix ℝ *ᵥ hG.distPerronVec =
      PaperLib.SimpleGraph.distSpectralRadius G • hG.distPerronVec :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distSpectralRadius).1.2.2

/-- Coordinate form of the distance Perron eigenvalue equation for a connected finite simple graph
`G`: `ρ_D(G) * x v = ∑ u, d_G(u, v) * x u`. -/
theorem Connected.distSpectralRadius_mul_distPerronVec {G : SimpleGraph V} (hG : G.Connected)
    (v : V) :
    PaperLib.SimpleGraph.distSpectralRadius G * hG.distPerronVec v =
      ∑ u : V, (G.dist u v : ℝ) * hG.distPerronVec u := by
  have hrow := congrFun hG.distanceMatrix_mulVec_distPerronVec v
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
  rw [← hrow]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [distanceMatrix_apply, G.dist_comm]

/-- Uniqueness characterization of `hG.distPerronVec`: any strictly positive unit eigenvector of
`G.distanceMatrix ℝ` for `PaperLib.SimpleGraph.distSpectralRadius G` equals `hG.distPerronVec`. -/
theorem Connected.eq_distPerronVec {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ}
    (hy_pos : ∀ v, 0 < y v) (hy1 : y ⬝ᵥ y = 1)
    (heig : G.distanceMatrix ℝ *ᵥ y = PaperLib.SimpleGraph.distSpectralRadius G • y) :
    y = hG.distPerronVec :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distSpectralRadius).2 y
    ⟨hy_pos, hy1, heig⟩

/-- Isomorphism invariance of the distance Perron vector: for any graph isomorphism `e : G ≃g H`
between connected finite simple graphs, `hH.distPerronVec (e v) = hG.distPerronVec v`. -/
theorem Connected.distPerronVec_comp_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (e : G ≃g H) (v : V) :
    hH.distPerronVec (e v) = hG.distPerronVec v := by
  let y : V → ℝ := fun u ↦ hH.distPerronVec (e u)
  have hy_pos : ∀ u, 0 < y u := fun u ↦ hH.distPerronVec_pos (e u)
  have hy1 : y ⬝ᵥ y = 1 := by
    simpa only [dotProduct, y] using
      (Fintype.sum_equiv e.toEquiv (fun u ↦ hH.distPerronVec (e u) * hH.distPerronVec (e u))
        (fun w ↦ hH.distPerronVec w * hH.distPerronVec w) fun _ ↦ rfl).trans
        hH.distPerronVec_dotProduct_self
  have hy_eig : G.distanceMatrix ℝ *ᵥ y = PaperLib.SimpleGraph.distSpectralRadius G • y := by
    ext u
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      PaperLib.SimpleGraph.Iso.distSpectralRadius_eq e,
      hH.distSpectralRadius_mul_distPerronVec (e u)]
    refine Fintype.sum_equiv e.toEquiv _ _ fun a ↦ ?_
    change (G.dist u a : ℝ) * hH.distPerronVec (e a) =
      (H.dist (e a) (e u) : ℝ) * hH.distPerronVec (e a)
    rw [dist_comm, e.dist_eq]
  exact congrFun (hG.eq_distPerronVec hy_pos hy1 hy_eig) v

/-- Automorphism invariance of the distance Perron vector: for every automorphism `φ : G ≃g G` of a
connected finite simple graph `G`, `hG.distPerronVec (φ v) = hG.distPerronVec v`. -/
theorem Connected.distPerronVec_comp_aut {G : SimpleGraph V} (hG : G.Connected) (φ : G ≃g G)
    (v : V) : hG.distPerronVec (φ v) = hG.distPerronVec v :=
  hG.distPerronVec_comp_iso hG φ v

end DistPerronFrobenius

/-! ### 2. Transmission, Degree, and Edge-Count Spectral Bounds -/

section TransmissionAndEdgeBounds

variable {V : Type*} [Fintype V]

/-- Average-transmission lower bound for the distance spectral radius:
`(∑ u, Tr_G(u)) / |V| ≤ ρ_D(G)`. -/
theorem sum_transmission_div_card_le_distSpectralRadius [Nonempty V] (G : SimpleGraph V) :
    (∑ u : V, (G.transmission u : ℝ)) / (Fintype.card V : ℝ) ≤
      PaperLib.SimpleGraph.distSpectralRadius G := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hray := PaperLib.SimpleGraph.distSpectralRadius_dotProduct_mulVec_le G (1 : V → ℝ)
  have hdot : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = Fintype.card V := by
    simp [dotProduct]
  have hquad : (1 : V → ℝ) ⬝ᵥ (G.distanceMatrix ℝ *ᵥ (1 : V → ℝ)) =
      ∑ u : V, (G.transmission u : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [transmission_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [distanceMatrix_apply]
  rw [hdot, hquad] at hray
  exact (div_le_iff₀ hcard_pos).mpr (by linarith)

/-- Uniform lower transmission bound for `PaperLib.SimpleGraph.distSpectralRadius`: if every
vertex has transmission at least `r`, then `r ≤ PaperLib.SimpleGraph.distSpectralRadius G`. -/
theorem le_distSpectralRadius_of_forall_le_transmission [Nonempty V] {G : SimpleGraph V} {r : ℝ}
    (h : ∀ u : V, r ≤ (G.transmission u : ℝ)) :
    r ≤ PaperLib.SimpleGraph.distSpectralRadius G := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card V : ℝ) * r ≤ ∑ u : V, (G.transmission u : ℝ) := by
    calc (Fintype.card V : ℝ) * r = ∑ _u : V, r := by simp
      _ ≤ ∑ u : V, (G.transmission u : ℝ) := Finset.sum_le_sum fun u _ ↦ h u
  exact ((le_div_iff₀' hcard_pos).mpr hsum).trans
    G.sum_transmission_div_card_le_distSpectralRadius

/-- Uniform upper transmission bound for `PaperLib.SimpleGraph.distSpectralRadius`: if every
vertex has transmission at most `M`, then `PaperLib.SimpleGraph.distSpectralRadius G ≤ M`. -/
theorem distSpectralRadius_le_of_forall_transmission_le [Nonempty V] {G : SimpleGraph V} {M : ℝ}
    (h : ∀ u : V, (G.transmission u : ℝ) ≤ M) :
    PaperLib.SimpleGraph.distSpectralRadius G ≤ M := by
  obtain ⟨u, hu⟩ := G.exists_transmission_eq_maxTransmission
  exact (PaperLib.SimpleGraph.distSpectralRadius_le_maxTransmission G).trans
    (by simpa only [hu] using h u)

/-- On `Fin 2`, the complete graph `⊤` (`K₂`) has distance spectral radius `1`. -/
theorem distSpectralRadius_top_fin_two :
    PaperLib.SimpleGraph.distSpectralRadius (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [PaperLib.SimpleGraph.distSpectralRadius_top, Fintype.card_fin]
  norm_num

/-- Every connected finite simple graph `G` satisfies `|V| - 1 ≤ ρ_D(G)`. -/
theorem Connected.card_sub_one_le_distSpectralRadius {G : SimpleGraph V} (hG : G.Connected) :
    (Fintype.card V : ℝ) - 1 ≤ PaperLib.SimpleGraph.distSpectralRadius G := by
  have : Nonempty V := hG.nonempty
  refine le_distSpectralRadius_of_forall_le_transmission fun u ↦ ?_
  have hreal : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ G.transmission u :=
    Nat.cast_le.mpr (PaperLib.SimpleGraph.Connected.card_sub_one_le_transmission hG u)
  rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hreal

private lemma transmission_eq_degree_add_sum_nonadj [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u : V) :
    G.degree u ≤ Fintype.card V - 1 ∧
      ((Finset.univ.erase u) \ G.neighborFinset u).card = Fintype.card V - 1 - G.degree u ∧
      G.transmission u =
        G.degree u + ∑ v ∈ (Finset.univ.erase u) \ G.neighborFinset u, G.dist u v := by
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
    Finset.mem_erase.mpr ⟨(G.mem_neighborFinset u v).mp hv |>.ne.symm, Finset.mem_univ v⟩
  have hdeg_le : G.degree u ≤ Fintype.card V - 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    simpa [Finset.card_erase_of_mem (Finset.mem_univ u)] using Finset.card_le_card hsub
  have hcard : ((Finset.univ.erase u) \ G.neighborFinset u).card =
      Fintype.card V - 1 - G.degree u := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, G.card_neighborFinset_eq_degree]
  have h1 : ∑ v ∈ G.neighborFinset u, G.dist u v = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun v hv ↦
      dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset u v).mp hv)
  have htr : G.transmission u =
      G.degree u + ∑ v ∈ (Finset.univ.erase u) \ G.neighborFinset u, G.dist u v := by
    rw [transmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), dist_self, zero_add,
      ← Finset.sum_sdiff hsub, add_comm, h1]
  exact ⟨hdeg_le, hcard, htr⟩

/-- In any connected finite simple graph `G`, every vertex `u` satisfies
`2 * (|V| - 1) - deg_G(u) ≤ Tr_G(u)`, with equality when `G.ediam ≤ 2`. -/
theorem Connected.two_mul_card_sub_one_sub_degree_le_transmission {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (u : V) :
    2 * (Fintype.card V - 1) - G.degree u ≤ G.transmission u := by
  classical
  obtain ⟨hdeg_le, hcard, htr⟩ := transmission_eq_degree_add_sum_nonadj (G := G) u
  have h2 : 2 * (Fintype.card V - 1 - G.degree u) ≤
      ∑ v ∈ (Finset.univ.erase u) \ G.neighborFinset u, G.dist u v := by
    calc 2 * (Fintype.card V - 1 - G.degree u)
        = ∑ _v ∈ (Finset.univ.erase u) \ G.neighborFinset u, 2 := by
            rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ (Finset.univ.erase u) \ G.neighborFinset u, G.dist u v := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            obtain ⟨hv_s, hv_n⟩ := Finset.mem_sdiff.mp hv
            have hne : u ≠ v := (Finset.mem_erase.mp hv_s).1.symm
            have hnadj : ¬ G.Adj u v := fun h ↦ hv_n ((G.mem_neighborFinset u v).mpr h)
            exact hG.one_lt_dist_of_ne_of_not_adj hne hnadj
  omega

/-- In a connected finite simple graph `G` with `G.ediam ≤ 2`, every vertex `u` has exact
transmission `Tr_G(u) = 2 * (|V| - 1) - deg_G(u)`. -/
theorem Connected.transmission_eq_of_ediam_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hdiam : G.ediam ≤ 2) (u : V) :
    G.transmission u = 2 * (Fintype.card V - 1) - G.degree u := by
  classical
  refine le_antisymm ?_ (hG.two_mul_card_sub_one_sub_degree_le_transmission u)
  obtain ⟨hdeg_le, hcard, htr⟩ := transmission_eq_degree_add_sum_nonadj (G := G) u
  have h2 : ∑ v ∈ (Finset.univ.erase u) \ G.neighborFinset u, G.dist u v ≤
      2 * (Fintype.card V - 1 - G.degree u) := by
    calc ∑ v ∈ (Finset.univ.erase u) \ G.neighborFinset u, G.dist u v
        ≤ ∑ _v ∈ (Finset.univ.erase u) \ G.neighborFinset u, 2 := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hcoe : (G.dist u v : ℕ∞) = G.edist u v := (hG u v).coe_dist_eq_edist
            have hle' : (G.dist u v : ℕ∞) ≤ (2 : ℕ) := by
              simpa [hcoe] using hdiam.trans' edist_le_ediam
            exact Nat.cast_le.mp hle'
      _ = 2 * (Fintype.card V - 1 - G.degree u) := by
            rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
  omega

/-- If a connected finite simple graph `G` on a nontrivial vertex type has diameter at most `2` and
maximum degree at most `|V| - 2`, then `|V| ≤ ρ_D(G)`. -/
theorem Connected.card_le_distSpectralRadius_of_ediam_le_two_of_degree_le [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.ediam ≤ 2)
    (hdeg : ∀ u : V, G.degree u ≤ Fintype.card V - 2) :
    (Fintype.card V : ℝ) ≤ PaperLib.SimpleGraph.distSpectralRadius G := by
  have : Nonempty V := hG.nonempty
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  refine le_distSpectralRadius_of_forall_le_transmission fun u ↦ ?_
  have h1 := hG.transmission_eq_of_ediam_le_two hdiam u
  have h2 := hdeg u
  exact_mod_cast (by omega : Fintype.card V ≤ G.transmission u)

/-- Sharpness of `[Nontrivial V]` in
`Connected.card_le_distSpectralRadius_of_ediam_le_two_of_degree_le`: on `Fin 1`, `K₁` satisfies
connectedness, `ediam ≤ 2`, and `degree u ≤ 1 - 2 = 0`, yet `1 > ρ_D(K₁)`. -/
theorem not_card_le_distSpectralRadius_fin_one :
    ¬ ((Fintype.card (Fin 1) : ℝ) ≤
      PaperLib.SimpleGraph.distSpectralRadius (⊤ : SimpleGraph (Fin 1))) := by
  rw [PaperLib.SimpleGraph.distSpectralRadius_of_subsingleton, Fintype.card_fin]
  norm_num

/-- Edge-count transmission lower bound for the distance spectral radius of any connected finite
simple graph `G`: `2 * (|V| - 1) - 2 * |E(G)| / |V| ≤ ρ_D(G)`. -/
theorem Connected.two_mul_card_sub_one_sub_le_distSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    2 * ((Fintype.card V : ℝ) - 1) - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      PaperLib.SimpleGraph.distSpectralRadius G := by
  have : Nonempty V := hG.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ u : V, (2 * ((Fintype.card V : ℝ) - 1) - (G.degree u : ℝ)) ≤
      ∑ u : V, (G.transmission u : ℝ) := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hnat := hG.two_mul_card_sub_one_sub_degree_le_transmission u
    have hlt := G.degree_lt_card_verts u
    have hdeg_le : G.degree u ≤ 2 * (Fintype.card V - 1) := by omega
    have hreal : ((2 * (Fintype.card V - 1) - G.degree u : ℕ) : ℝ) ≤ G.transmission u :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_sub hdeg_le, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hreal
    exact hreal
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat] at hsum
  have hdiv : (2 * ((Fintype.card V : ℝ) - 1) -
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ≤
      (∑ u : V, (G.transmission u : ℝ)) / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ hcard_pos]
    have hid : (2 * ((Fintype.card V : ℝ) - 1) -
        2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) * (2 * ((Fintype.card V : ℝ) - 1)) -
          2 * (G.edgeFinset.card : ℝ) := by
      have hne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
      field_simp
    linarith
  exact hdiv.trans G.sum_transmission_div_card_le_distSpectralRadius

end TransmissionAndEdgeBounds

/-! ### 3. Diameter at Most Two and Complement Spectral Bounds -/

section DiameterTwoAndComplement

variable {V : Type*}

/-- Complement distance-matrix identity for connected graphs of diameter at most `2`:
`D(G) = J - I + A(Gᶜ)`. -/
theorem distanceMatrix_eq_of_ediam_le_two [DecidableEq V] {G : SimpleGraph V} [DecidableRel Gᶜ.Adj]
    (hconn : G.Connected) (hdiam : G.ediam ≤ 2) (R : Type*) [AddGroupWithOne R] :
    G.distanceMatrix R = Matrix.of (fun _ _ ↦ (1 : R)) - 1 + Gᶜ.adjMatrix R := by
  ext u v
  simp only [distanceMatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, adjMatrix_apply, compl_adj]
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : G.Adj u v
    · simp [huv, hadj, dist_eq_one_iff_adj.mpr hadj]
    · have hgt : 1 < G.dist u v := hconn.one_lt_dist_of_ne_of_not_adj huv hadj
      have hle : G.dist u v ≤ 2 := by
        have hcoe : (G.dist u v : ℕ∞) = G.edist u v := (hconn u v).coe_dist_eq_edist
        have hle' : (G.dist u v : ℕ∞) ≤ (2 : ℕ) := by
          simpa [hcoe] using hdiam.trans' edist_le_ediam
        exact Nat.cast_le.mp hle'
      have hdist2 : G.dist u v = 2 := by omega
      simp [huv, hadj, hdist2, one_add_one_eq_two]

/-- For a finite connected simple graph `G` of diameter at most `2`, the adjacency spectral radius
of its complement `Gᶜ` is at most the distance spectral radius of `G`. -/
theorem Connected.adjSpectralRadius_compl_le_distSpectralRadius [Fintype V] {G : SimpleGraph V}
    [DecidableRel Gᶜ.Adj] (hconn : G.Connected) (hdiam : G.ediam ≤ 2) :
    Gᶜ.adjSpectralRadius ≤ PaperLib.SimpleGraph.distSpectralRadius G := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv_nn, hv1, heig⟩ := Gᶜ.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hcomp_ray : v ⬝ᵥ (Gᶜ.adjMatrix ℝ *ᵥ v) = Gᶜ.adjSpectralRadius := by
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  have hJ_nonneg : 0 ≤ v ⬝ᵥ ((Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]
    refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (hv_nn u) (Finset.sum_nonneg fun w _ ↦ ?_)
    refine mul_nonneg ?_ (hv_nn w)
    split_ifs <;> norm_num
  have hD_eq := distanceMatrix_eq_of_ediam_le_two hconn hdiam ℝ
  have hD_ray : v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) ≤
      PaperLib.SimpleGraph.distSpectralRadius G := by
    simpa only [hv1, mul_one] using
      PaperLib.SimpleGraph.distSpectralRadius_dotProduct_mulVec_le G v
  rw [hD_eq, Matrix.add_mulVec, dotProduct_add, hcomp_ray] at hD_ray
  linarith

/-- Complement resolvent identity on the distance Perron eigenvector when `G` is connected of
diameter at most `2`: `((ρ_D(G) + 1) I - A(Gᶜ)) x = (1ᵀ x) · 1`. -/
theorem Connected.smul_one_sub_adjMatrix_compl_mulVec_distPerronVec [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel Gᶜ.Adj] (hconn : G.Connected) (hdiam : G.ediam ≤ 2) :
    ((PaperLib.SimpleGraph.distSpectralRadius G + 1) • (1 : Matrix V V ℝ) - Gᶜ.adjMatrix ℝ) *ᵥ
        hconn.distPerronVec =
      ((1 : V → ℝ) ⬝ᵥ hconn.distPerronVec) • (1 : V → ℝ) := by
  let x := hconn.distPerronVec
  have hD_eq := distanceMatrix_eq_of_ediam_le_two hconn hdiam ℝ
  have heig : G.distanceMatrix ℝ *ᵥ x = PaperLib.SimpleGraph.distSpectralRadius G • x :=
    hconn.distanceMatrix_mulVec_distPerronVec
  have hJ : Matrix.of (fun _ _ ↦ (1 : ℝ)) *ᵥ x = ((1 : V → ℝ) ⬝ᵥ x) • (1 : V → ℝ) := by
    ext u
    simp [Matrix.mulVec, dotProduct]
  rw [hD_eq, Matrix.add_mulVec, Matrix.sub_mulVec, hJ, Matrix.one_mulVec] at heig
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul, one_smul]
  ext u
  have hrow := congrFun heig u
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hrow ⊢
  linarith

/-- If the complement `Gᶜ` has at least `2` connected components, then `G` is connected and has
extended diameter at most `2`. -/
theorem ediam_le_two_of_two_le_card_connectedComponent_compl {G : SimpleGraph V}
    [Fintype Gᶜ.ConnectedComponent] (h : 2 ≤ Fintype.card Gᶜ.ConnectedComponent) :
    G.Connected ∧ G.ediam ≤ 2 := by
  have hnt : Nontrivial Gᶜ.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiam : G.ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rcases eq_or_ne u v with rfl | huv
    · simp
    · by_cases hcomp : Gᶜ.Adj u v
      · obtain ⟨w, hw⟩ := ConnectedComponent.exists.mp (exists_ne (Gᶜ.connectedComponentMk u))
        have hwu_ne : w ≠ u := fun hwu ↦ hw (by rw [hwu])
        have hwv_ne : w ≠ v := fun hwv ↦
          hw (by rw [hwv]; exact (ConnectedComponent.sound hcomp.reachable).symm)
        have hwu_nadj : ¬ Gᶜ.Adj w u := fun hadj ↦
          hw (ConnectedComponent.sound hadj.reachable)
        have hwv_nadj : ¬ Gᶜ.Adj w v := fun hadj ↦
          hw ((ConnectedComponent.sound hadj.reachable).trans
            (ConnectedComponent.sound hcomp.reachable).symm)
        have huw : G.Adj u w := by
          have h1 := (compl_adj G w u).not.mp hwu_nadj
          push Not at h1
          exact (h1 hwu_ne).symm
        have hwv : G.Adj w v := by
          have h2 := (compl_adj G w v).not.mp hwv_nadj
          push Not at h2
          exact h2 hwv_ne
        exact (Walk.edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))).trans_eq (by simp)
      · have hadj : G.Adj u v := by
          have h1 := (compl_adj G u v).not.mp hcomp
          push Not at h1
          exact h1 huv
        exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
  have hne : Nonempty V := by
    obtain ⟨c⟩ := (inferInstance : Nonempty Gᶜ.ConnectedComponent)
    obtain ⟨v, _⟩ := Quot.exists_rep c
    exact ⟨v⟩
  exact ⟨G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) hdiam), hdiam⟩

end DiameterTwoAndComplement

end SimpleGraph
