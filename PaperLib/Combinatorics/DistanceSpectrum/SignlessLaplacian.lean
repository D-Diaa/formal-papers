/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Vertex Transmissions, the Distance Signless Laplacian, and Perron–Frobenius Theory

This module develops vertex transmissions `SimpleGraph.transmission` (`Tr_G(u)`), maximum
transmission `SimpleGraph.maxTransmission` (`Tr_max(G)`), the all-pairs distance matrix
`SimpleGraph.distanceMatrix` (`D(G)`), the transmission diagonal matrix
`SimpleGraph.transmissionMatrix` (`Tr(G)`), the distance signless Laplacian matrix
`SimpleGraph.distSignlessLapMatrix` (`Q_D(G) = Tr(G) + D(G)`), and its real spectral radius
`SimpleGraph.distSignlessLapSpectralRadius` (`ρ_Q(G)`).

For finite connected graphs, we establish positive definiteness of `Q_D(G)` when `3 ≤ |V|`
(with a `Fin 2` counterexample on `K₂`), strict entrywise positivity of `Q_D(G)` when
`Nontrivial V`, existence and uniqueness of the strictly positive unit Perron vector
`SimpleGraph.Connected.distSignlessLapPerronVec` with isomorphism and automorphism invariance,
Rayleigh difference and equality criteria for graft comparisons, Minc's strict lower bound
`Tr_max(G) < ρ_Q(G)` for nontrivial connected graphs, and exact evaluations `ρ_Q(K_n) = 2(n - 1)`.

## Main declarations

- **Transmissions (`SimpleGraph`)**: `transmission`, `transmission_def`, `transmission_top`,
  `transmission_eq_zero_of_subsingleton`, `Connected.transmission_pos`, `Iso.transmission_eq`,
  `transmission_map_aut`, `maxTransmission`, `maxTransmission_def`, `maxTransmission_top`,
  `transmission_le_maxTransmission`, `exists_transmission_eq_maxTransmission`,
  `Iso.maxTransmission_eq`, `Connected.maxTransmission_pos`.
- **Matrices & quadratic forms (`SimpleGraph`)**: `distanceMatrix`, `distanceMatrix_apply`,
  `distanceMatrix_self`, `isSymm_distanceMatrix`, `isHermitian_distanceMatrix`,
  `Iso.reindex_distanceMatrix`, `transmissionMatrix`, `transmissionMatrix_apply_eq`,
  `transmissionMatrix_apply_ne`, `Iso.reindex_transmissionMatrix`, `distSignlessLapMatrix`,
  `distSignlessLapMatrix_apply_eq`, `distSignlessLapMatrix_apply_ne`,
  `isSymm_distSignlessLapMatrix`, `Connected.distSignlessLapMatrix_pos`,
  `distSignlessLapMatrix_mulVec_apply_split`, `distSignlessLapMatrix_mulVec_apply`,
  `two_mul_dotProduct_distSignlessLapMatrix_mulVec`, `dotProduct_distSignlessLapMatrix_mulVec`,
  `dotProduct_distSignlessLapMatrix_mulVec_eq_sum_sym2`,
  `dotProduct_sub_distSignlessLapMatrix_mulVec`, `posSemidef_distSignlessLapMatrix`,
  `Connected.posDef_distSignlessLapMatrix`.
- **Spectral radius, Rayleigh criteria & Perron vector (`SimpleGraph`)**:
  `distSignlessLapSpectralRadius`, `distSignlessLapSpectralRadius_def`,
  `distSignlessLapSpectralRadius_eq_maxEigenvalue`,
  `distSignlessLapSpectralRadius_dotProduct_mulVec_le`,
  `le_distSignlessLapSpectralRadius_of_dotProduct_mulVec`,
  `mulVec_eq_distSignlessLapSpectralRadius_smul_of_dotProduct`,
  `sub_distSignlessLapSpectralRadius_ge_dotProduct`,
  `distSignlessLapSpectralRadius_lt_of_dotProduct_sub_pos`,
  `sub_distSignlessLapMatrix_mulVec_eq_zero_of_spectralRadius_eq`,
  `Iso.distSignlessLapSpectralRadius_eq`,
  `Connected.existsUnique_pos_unit_eigenvector_distSignlessLapSpectralRadius`,
  `Connected.distSignlessLapPerronVec`, `Connected.distSignlessLapPerronVec_pos`,
  `Connected.distSignlessLapPerronVec_dotProduct_self`,
  `Connected.distSignlessLapMatrix_mulVec_perronVec`,
  `Connected.distSignlessLapSpectralRadius_mul_perronVec`, `Connected.eq_distSignlessLapPerronVec`,
  `Connected.distSignlessLapPerronVec_comp_iso`, `Connected.distSignlessLapPerronVec_comp_aut`.
- **Minc's bound & witnesses (`SimpleGraph`)**:
  `Connected.transmission_lt_distSignlessLapSpectralRadius`,
  `Connected.maxTransmission_lt_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_top`, `distSignlessLapSpectralRadius_top_fin_two`,
  `distSignlessLapSpectralRadius_top_fin_three`,
  `posDef_distSignlessLapMatrix_completeGraph_fin_three`,
  `not_posDef_distSignlessLapMatrix_completeGraph_fin_two`,
  `not_maxTransmission_lt_distSignlessLapSpectralRadius_fin_one`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Vertex Transmissions and Maximum Transmission -/

section Transmission

variable {V : Type*} [Fintype V]

/-- The *transmission* `Tr_G(u)` of a vertex `u` in a finite simple graph `G`, defined as the sum
of shortest-path distances from `u` to all vertices of `G`. -/
noncomputable def transmission (G : SimpleGraph V) (u : V) : ℕ := ∑ v : V, G.dist u v

theorem transmission_def (G : SimpleGraph V) (u : V) :
    G.transmission u = ∑ v : V, G.dist u v := rfl

@[simp] theorem transmission_bot (u : V) : (⊥ : SimpleGraph V).transmission u = 0 := by
  simp [transmission_def]

/-- Every vertex in the complete graph `⊤` has transmission `Fintype.card V - 1`. -/
theorem transmission_top (u : V) : (⊤ : SimpleGraph V).transmission u = Fintype.card V - 1 := by
  classical
  rw [transmission_def]
  simp only [dist_top, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    smul_eq_mul, mul_one]
  have hfilter : (Finset.univ.filter fun v : V ↦ ¬ u = v) = Finset.univ.erase u := by
    ext v; simp [ne_comm]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

/-- On a subsingleton vertex type, every vertex has transmission `0`. -/
theorem transmission_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (u : V) :
    G.transmission u = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by rw [Subsingleton.elim v u, dist_self]

/-- In a connected finite simple graph on a nontrivial vertex type, every vertex has strictly
positive transmission. -/
theorem Connected.transmission_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    0 < G.transmission u := by
  obtain ⟨v, hvu⟩ := exists_ne u
  exact lt_of_lt_of_le (hG.pos_dist_of_ne hvu.symm) <|
    Finset.single_le_sum (f := fun w ↦ G.dist u w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

/-- Graph isomorphisms preserve vertex transmissions. -/
theorem Iso.transmission_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : H.transmission (e u) = G.transmission u :=
  (Fintype.sum_equiv e.toEquiv (fun v ↦ G.dist u v) (fun w ↦ H.dist (e u) w)
    fun v ↦ (e.dist_eq u v).symm).symm

/-- Graph automorphisms preserve vertex transmissions. -/
theorem transmission_map_aut {G : SimpleGraph V} (φ : G ≃g G) (u : V) :
    G.transmission (φ u) = G.transmission u := φ.transmission_eq u

/-- The *maximum transmission* `Tr_max(G)` of a finite simple graph `G`, defined as the supremum of
vertex transmissions over all vertices (`0` on an empty vertex type). -/
noncomputable def maxTransmission (G : SimpleGraph V) : ℕ := Finset.univ.sup G.transmission

theorem maxTransmission_def (G : SimpleGraph V) :
    G.maxTransmission = Finset.univ.sup G.transmission := rfl

@[simp] theorem maxTransmission_bot : (⊥ : SimpleGraph V).maxTransmission = 0 :=
  le_antisymm (Finset.sup_le fun _ _ ↦ by simp) (Nat.zero_le _)

/-- The maximum transmission of the complete graph `⊤` is `Fintype.card V - 1`. -/
theorem maxTransmission_top : (⊤ : SimpleGraph V).maxTransmission = Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨u⟩⟩
  · rw [maxTransmission_def, Fintype.card_eq_zero]; simp
  · rw [maxTransmission_def]
    refine le_antisymm (Finset.sup_le fun v _ ↦ by rw [transmission_top]) ?_
    simpa only [transmission_top] using Finset.le_sup (f := (⊤ : SimpleGraph V).transmission)
      (Finset.mem_univ u)

/-- On a subsingleton vertex type, the maximum transmission is `0`. -/
theorem maxTransmission_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.maxTransmission = 0 :=
  le_antisymm (Finset.sup_le fun u _ ↦ by rw [G.transmission_eq_zero_of_subsingleton u])
    (Nat.zero_le _)

/-- Every vertex transmission is bounded above by `G.maxTransmission`. -/
theorem transmission_le_maxTransmission (G : SimpleGraph V) (u : V) :
    G.transmission u ≤ G.maxTransmission := Finset.le_sup (f := G.transmission) (Finset.mem_univ u)

/-- On a nonempty finite vertex type, some vertex attains `G.maxTransmission`. -/
theorem exists_transmission_eq_maxTransmission [Nonempty V] (G : SimpleGraph V) :
    ∃ u : V, G.transmission u = G.maxTransmission := by
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ G.transmission Finset.univ_nonempty
  exact ⟨u, le_antisymm (G.transmission_le_maxTransmission u) (Finset.sup_le fun v hv ↦ hu v hv)⟩

/-- Isomorphic finite simple graphs have equal maximum transmissions. -/
theorem Iso.maxTransmission_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.maxTransmission = H.maxTransmission := by
  refine le_antisymm (Finset.sup_le fun u _ ↦ ?_) (Finset.sup_le fun w _ ↦ ?_)
  · rw [← e.transmission_eq u]; exact Finset.le_sup (f := H.transmission) (Finset.mem_univ (e u))
  · have h := e.transmission_eq (e.symm w); rw [e.apply_symm_apply] at h; rw [h]
    exact Finset.le_sup (f := G.transmission) (Finset.mem_univ (e.symm w))

/-- A connected finite simple graph on a nontrivial vertex type has strictly positive maximum
transmission. -/
theorem Connected.maxTransmission_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    0 < G.maxTransmission :=
  lt_of_lt_of_le (hG.transmission_pos hG.nonempty.some) (G.transmission_le_maxTransmission _)

end Transmission

/-! ### 2. Distance Matrix and Transmission Diagonal Matrix -/

section DistanceAndTransmissionMatrices

variable {V : Type*}

/-- The *all-pairs distance matrix* `D(G)` of a simple graph `G` with entries in `R`, whose
`(u, v)`-entry is `(G.dist u v : R)`. -/
noncomputable def distanceMatrix (G : SimpleGraph V) (R : Type*) [NatCast R] : Matrix V V R :=
  Matrix.of fun u v ↦ (G.dist u v : R)

theorem distanceMatrix_def (G : SimpleGraph V) (R : Type*) [NatCast R] :
    G.distanceMatrix R = Matrix.of fun u v ↦ (G.dist u v : R) := rfl

@[simp, grind =] theorem distanceMatrix_apply (G : SimpleGraph V) (R : Type*) [NatCast R]
    (u v : V) : G.distanceMatrix R u v = (G.dist u v : R) := rfl

/-- Every diagonal entry of `G.distanceMatrix R` is `0`. -/
theorem distanceMatrix_self (G : SimpleGraph V) (R : Type*) [AddMonoidWithOne R] (v : V) :
    G.distanceMatrix R v v = 0 := by simp

/-- The all-pairs distance matrix `G.distanceMatrix R` is symmetric. -/
theorem isSymm_distanceMatrix (G : SimpleGraph V) (R : Type*) [NatCast R] :
    (G.distanceMatrix R).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, distanceMatrix_apply, G.dist_comm]

/-- The all-pairs distance matrix `G.distanceMatrix R` is Hermitian over any star semiring `R`. -/
theorem isHermitian_distanceMatrix (G : SimpleGraph V) (R : Type*) [NonAssocSemiring R]
    [StarRing R] : (G.distanceMatrix R).IsHermitian := by
  ext u v; simp only [Matrix.conjTranspose_apply, distanceMatrix_apply, star_natCast, G.dist_comm]

/-- Every entry of the real all-pairs distance matrix `G.distanceMatrix ℝ` is nonnegative. -/
theorem distanceMatrix_nonneg (G : SimpleGraph V) (u v : V) : 0 ≤ G.distanceMatrix ℝ u v :=
  Nat.cast_nonneg _

/-- A graph isomorphism `e : G ≃g H` conjugates `G.distanceMatrix R` to `H.distanceMatrix R`. -/
theorem Iso.reindex_distanceMatrix {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : Type*) [NatCast R] :
    (G.distanceMatrix R).reindex e e = H.distanceMatrix R := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change (G.dist (e.symm u) (e.symm v) : R) = (H.dist u v : R)
  have h := e.dist_eq (e.symm u) (e.symm v); rw [e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h]

/-- The *transmission diagonal matrix* `Tr(G)` of a finite simple graph `G` with entries in `R`,
whose `(v, v)`-entry is `(G.transmission v : R)` and whose off-diagonal entries are `0`. -/
noncomputable def transmissionMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [Zero R]
    [NatCast R] [DecidableEq V] : Matrix V V R :=
  Matrix.diagonal fun v ↦ (G.transmission v : R)

theorem transmissionMatrix_def (G : SimpleGraph V) (R : Type*) [Fintype V] [Zero R] [NatCast R]
    [DecidableEq V] : G.transmissionMatrix R = Matrix.diagonal fun v ↦ (G.transmission v : R) := rfl

@[simp, grind =] theorem transmissionMatrix_apply_eq (G : SimpleGraph V) (R : Type*) [Fintype V]
    [Zero R] [NatCast R] [DecidableEq V] (v : V) :
    G.transmissionMatrix R v v = (G.transmission v : R) := by simp [transmissionMatrix_def]

@[simp, grind =] theorem transmissionMatrix_apply_ne (G : SimpleGraph V) (R : Type*) [Fintype V]
    [Zero R] [NatCast R] [DecidableEq V] {u v : V} (h : u ≠ v) :
    G.transmissionMatrix R u v = 0 := by simp [transmissionMatrix_def, h]

/-- The transmission diagonal matrix `G.transmissionMatrix R` is symmetric. -/
theorem isSymm_transmissionMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [Zero R] [NatCast R]
    [DecidableEq V] : (G.transmissionMatrix R).IsSymm := Matrix.diagonal_transpose _

/-- The transmission diagonal matrix `G.transmissionMatrix R` is Hermitian over any star semiring
`R`. -/
theorem isHermitian_transmissionMatrix (G : SimpleGraph V) (R : Type*) [NonAssocSemiring R]
    [StarRing R] [Fintype V] [DecidableEq V] : (G.transmissionMatrix R).IsHermitian := by
  ext u v; by_cases huv : u = v
  · subst huv; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, huv, Ne.symm huv]

/-- A graph isomorphism `e : G ≃g H` conjugates `G.transmissionMatrix R` to
`H.transmissionMatrix R`. -/
theorem Iso.reindex_transmissionMatrix {W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Type*) [Zero R]
    [NatCast R] : (G.transmissionMatrix R).reindex e e = H.transmissionMatrix R := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change G.transmissionMatrix R (e.symm u) (e.symm v) = H.transmissionMatrix R u v
  by_cases huv : u = v
  · subst huv; rw [transmissionMatrix_apply_eq, transmissionMatrix_apply_eq]
    have h := e.transmission_eq (e.symm u); rw [e.apply_symm_apply] at h; rw [h]
  · rw [transmissionMatrix_apply_ne G R fun h ↦ huv (e.symm.injective h),
      transmissionMatrix_apply_ne H R huv]

end DistanceAndTransmissionMatrices

/-! ### 3. The Distance Signless Laplacian Matrix and Quadratic Form -/

section DistSignlessLapMatrix

variable {V : Type*}

/-- The *distance signless Laplacian matrix* `Q_D(G) = Tr(G) + D(G)` of a finite simple graph `G`
over `R`, defined as the sum of its transmission diagonal matrix and all-pairs distance matrix. -/
noncomputable def distSignlessLapMatrix (G : SimpleGraph V) (R : Type*) [Fintype V]
    [AddMonoidWithOne R] [DecidableEq V] : Matrix V V R :=
  G.transmissionMatrix R + G.distanceMatrix R

theorem distSignlessLapMatrix_def (G : SimpleGraph V) (R : Type*) [Fintype V] [AddMonoidWithOne R]
    [DecidableEq V] : G.distSignlessLapMatrix R = G.transmissionMatrix R + G.distanceMatrix R := rfl

@[simp, grind =] theorem distSignlessLapMatrix_apply_eq (G : SimpleGraph V) (R : Type*) [Fintype V]
    [AddMonoidWithOne R] [DecidableEq V] (v : V) :
    G.distSignlessLapMatrix R v v = (G.transmission v : R) := by simp [distSignlessLapMatrix_def]

@[simp, grind =] theorem distSignlessLapMatrix_apply_ne (G : SimpleGraph V) (R : Type*) [Fintype V]
    [AddMonoidWithOne R] [DecidableEq V] {u v : V} (h : u ≠ v) :
    G.distSignlessLapMatrix R u v = (G.dist u v : R) := by simp [distSignlessLapMatrix_def, h]

@[simp] theorem distSignlessLapMatrix_bot (R : Type*) [Fintype V] [AddMonoidWithOne R]
    [DecidableEq V] : (⊥ : SimpleGraph V).distSignlessLapMatrix R = 0 := by
  ext u v; by_cases h : u = v <;> simp [h]

/-- The distance signless Laplacian matrix `G.distSignlessLapMatrix R` is symmetric. -/
theorem isSymm_distSignlessLapMatrix (G : SimpleGraph V) (R : Type*) [Fintype V]
    [AddMonoidWithOne R] [DecidableEq V] : (G.distSignlessLapMatrix R).IsSymm :=
  (G.isSymm_transmissionMatrix R).add (G.isSymm_distanceMatrix R)

/-- The distance signless Laplacian matrix `G.distSignlessLapMatrix R` is Hermitian over any star
semiring `R`. -/
theorem isHermitian_distSignlessLapMatrix (G : SimpleGraph V) (R : Type*) [NonAssocSemiring R]
    [StarRing R] [Fintype V] [DecidableEq V] : (G.distSignlessLapMatrix R).IsHermitian :=
  (G.isHermitian_transmissionMatrix R).add (G.isHermitian_distanceMatrix R)

/-- Every entry of `G.distSignlessLapMatrix ℝ` is nonnegative. -/
theorem distSignlessLapMatrix_nonneg (G : SimpleGraph V) [Fintype V] [DecidableEq V] (u v : V) :
    0 ≤ G.distSignlessLapMatrix ℝ u v := by
  by_cases h : u = v
  · subst h; simp
  · rw [distSignlessLapMatrix_apply_ne G ℝ h]; exact Nat.cast_nonneg _

/-- For any connected finite simple graph on a nontrivial vertex type, every entry of
`G.distSignlessLapMatrix ℝ` is strictly positive. -/
theorem Connected.distSignlessLapMatrix_pos [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    0 < G.distSignlessLapMatrix ℝ u v := by
  by_cases huv : u = v
  · subst huv; rw [distSignlessLapMatrix_apply_eq]; exact Nat.cast_pos.mpr (hG.transmission_pos u)
  · rw [distSignlessLapMatrix_apply_ne G ℝ huv]; exact Nat.cast_pos.mpr (hG.pos_dist_of_ne huv)

/-- A graph isomorphism `e : G ≃g H` conjugates `G.distSignlessLapMatrix R` to
`H.distSignlessLapMatrix R`. -/
theorem Iso.reindex_distSignlessLapMatrix {W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Type*)
    [AddMonoidWithOne R] : (G.distSignlessLapMatrix R).reindex e e = H.distSignlessLapMatrix R := by
  ext u v
  have hT := congrFun (congrFun (e.reindex_transmissionMatrix R) u) v
  have hD := congrFun (congrFun (e.reindex_distanceMatrix R) u) v
  simpa only [distSignlessLapMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply] using congrArg₂ (· + ·) hT hD

/-- Split coordinate action of `G.distSignlessLapMatrix R` on a vector `x : V → R`:
`(G.distSignlessLapMatrix R *ᵥ x) v = Tr_G(v) * x v + ∑ u, d_G(u, v) * x u`. -/
theorem distSignlessLapMatrix_mulVec_apply_split {R : Type*} [NonAssocSemiring R] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (v : V) (x : V → R) :
    (G.distSignlessLapMatrix R *ᵥ x) v =
      (G.transmission v : R) * x v + ∑ u : V, (G.dist u v : R) * x u := by
  rw [distSignlessLapMatrix_def, Matrix.add_mulVec, Pi.add_apply, transmissionMatrix_def,
    Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by rw [distanceMatrix_apply, G.dist_comm]

/-- Combined coordinate action of `G.distSignlessLapMatrix R` on a vector `x : V → R`:
`(G.distSignlessLapMatrix R *ᵥ x) v = ∑ u, d_G(u, v) * (x u + x v)`. -/
theorem distSignlessLapMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (v : V) (x : V → R) :
    (G.distSignlessLapMatrix R *ᵥ x) v = ∑ u : V, (G.dist u v : R) * (x u + x v) := by
  rw [distSignlessLapMatrix_mulVec_apply_split, transmission_def, Nat.cast_sum, Finset.sum_mul,
    add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [G.dist_comm, mul_add]

/-- Division-free quadratic-form identity for the distance signless Laplacian matrix over any
commutative ring `R`:
`2 * (x ⬝ᵥ (G.distSignlessLapMatrix R *ᵥ x)) = ∑ u, ∑ v, d_G(u, v) * (x u + x v) ^ 2`. -/
theorem two_mul_dotProduct_distSignlessLapMatrix_mulVec {R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (x : V → R) :
    2 * (x ⬝ᵥ (G.distSignlessLapMatrix R *ᵥ x)) =
      ∑ u : V, ∑ v : V, (G.dist u v : R) * (x u + x v) ^ 2 := by
  have hdot : x ⬝ᵥ (G.distSignlessLapMatrix R *ᵥ x) =
      ∑ v : V, ∑ u : V, (G.dist u v : R) * (x v * (x u + x v)) := by
    simp only [dotProduct, distSignlessLapMatrix_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  rw [two_mul, hdot]
  conv_lhs => enter [1]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [G.dist_comm (u := v) (v := u)]
  ring

/-- Quadratic-form identity for the distance signless Laplacian matrix over any field of
characteristic zero:
`x ⬝ᵥ (G.distSignlessLapMatrix R *ᵥ x) = (∑ u, ∑ v, d_G(u, v) * (x u + x v) ^ 2) / 2`. -/
theorem dotProduct_distSignlessLapMatrix_mulVec {R : Type*} [Field R] [CharZero R] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (x : V → R) :
    x ⬝ᵥ (G.distSignlessLapMatrix R *ᵥ x) =
      (∑ u : V, ∑ v : V, (G.dist u v : R) * (x u + x v) ^ 2) / 2 := by
  rw [← two_mul_dotProduct_distSignlessLapMatrix_mulVec, mul_div_cancel_left₀ _ two_ne_zero]

/-- Unordered-pair quadratic-form identity for the distance signless Laplacian matrix over any
field of characteristic zero, expressed as a sum over `Sym2 V` (where diagonal pairs contribute
`0`). -/
theorem dotProduct_distSignlessLapMatrix_mulVec_eq_sum_sym2 {R : Type*} [Field R] [CharZero R]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V → R) :
    x ⬝ᵥ (G.distSignlessLapMatrix R *ᵥ x) =
      ∑ e : Sym2 V,
        e.lift ⟨fun u v ↦ (G.dist u v : R) * (x u + x v) ^ 2,
          fun u v ↦ by dsimp only; rw [G.dist_comm, add_comm]⟩ := by
  let f : Sym2 V → R := Sym2.lift ⟨fun u v ↦ (G.dist u v : R) * (x u + x v) ^ 2,
    fun u v ↦ by dsimp only; rw [G.dist_comm, add_comm]⟩
  have hdiag : ∀ e : Sym2 V, e.IsDiag → f e = 0 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v => obtain rfl := Sym2.mk_isDiag_iff.mp he; simp [f]
  have h2sum : 2 * ∑ e : Sym2 V, f e =
      ∑ u : V, ∑ v : V, (G.dist u v : R) * (x u + x v) ^ 2 := by
    have hfilt : ∑ e : Sym2 V, f e =
        ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag), f e :=
      (Finset.sum_filter_of_ne (s := Finset.univ) (p := fun e : Sym2 V ↦ ¬ e.IsDiag)
        fun e _ hne h ↦ hne (hdiag e h)).symm
    rw [hfilt, Finset.mul_sum, ← Fintype.sum_prod_type', ← Finset.univ_product_univ,
      ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    have hdiag0 : ∑ p ∈ (Finset.univ : Finset V).diag,
        (G.dist p.1 p.2 : R) * (x p.1 + x p.2) ^ 2 = 0 :=
      Finset.sum_eq_zero fun p h ↦ by simp [(Finset.mem_diag.mp h).2]
    rw [hdiag0, zero_add]
    have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag,
        s(p.1, p.2) ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag) := fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_isDiag_mk_of_mem_offDiag hp⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
      have hfib : (Finset.univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        exact ⟨And.right, fun h ↦
          ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hne, hne.symm], h⟩⟩
      rw [hfib, Finset.sum_pair (by simp [hne])]
      simp [f, two_mul, G.dist_comm, add_comm]
  rw [dotProduct_distSignlessLapMatrix_mulVec, ← h2sum, mul_div_cancel_left₀ _ two_ne_zero]

/-- Difference of real distance signless Laplacian quadratic forms for two graphs `G` and `G'` on
the same finite vertex type `V`:
`x ⬝ᵥ ((Q_D(G') - Q_D(G)) *ᵥ x) = (∑ u, ∑ v, (d_{G'}(u, v) - d_G(u, v)) * (x u + x v) ^ 2) / 2`.
-/
theorem dotProduct_sub_distSignlessLapMatrix_mulVec [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ ((G'.distSignlessLapMatrix ℝ - G.distSignlessLapMatrix ℝ) *ᵥ x) =
      (∑ u : V, ∑ v : V, ((G'.dist u v : ℝ) - (G.dist u v : ℝ)) * (x u + x v) ^ 2) / 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, G'.dotProduct_distSignlessLapMatrix_mulVec,
    G.dotProduct_distSignlessLapMatrix_mulVec, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- The real distance signless Laplacian quadratic form is nonnegative for every vector `x`. -/
theorem dotProduct_distSignlessLapMatrix_mulVec_nonneg [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ x) := by
  rw [dotProduct_distSignlessLapMatrix_mulVec]
  positivity

/-- The real distance signless Laplacian matrix `G.distSignlessLapMatrix ℝ` is positive
semidefinite for every finite simple graph `G`. -/
theorem posSemidef_distSignlessLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (G.distSignlessLapMatrix ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (G.isHermitian_distSignlessLapMatrix ℝ) fun x ↦ ?_
  rw [star_trivial]
  exact G.dotProduct_distSignlessLapMatrix_mulVec_nonneg x

/-- Every connected finite simple graph on at least `3` vertices has a strictly positive definite
real distance signless Laplacian matrix `G.distSignlessLapMatrix ℝ`. -/
theorem Connected.posDef_distSignlessLapMatrix [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (G.distSignlessLapMatrix ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨G.isHermitian_distSignlessLapMatrix ℝ, fun x hx ↦ ?_⟩
  rw [star_trivial]
  refine (G.dotProduct_distSignlessLapMatrix_mulVec_nonneg x).lt_of_ne' fun hzero ↦ hx ?_
  rw [dotProduct_distSignlessLapMatrix_mulVec, div_eq_zero_iff] at hzero
  have hsum0 : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (x u + x v) ^ 2 = 0 :=
    hzero.resolve_right two_ne_zero
  have hterm0 : ∀ u v : V, (G.dist u v : ℝ) * (x u + x v) ^ 2 = 0 := fun u v ↦ by
    have hu := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ by positivity).mp hsum0 u (Finset.mem_univ u)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by positivity).mp hu v (Finset.mem_univ v)
  have hneg : ∀ u v : V, u ≠ v → x u + x v = 0 := fun u v huv ↦ by
    have hd : (G.dist u v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hG.pos_dist_of_ne huv)).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm0 u v)).resolve_left hd)
  ext u
  rw [Pi.zero_apply]
  have hcard_er : 1 < (Finset.univ.erase u).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp hcard_er
  have h1 := hneg u v (Finset.mem_erase.mp hv).1.symm
  have h2 := hneg u w (Finset.mem_erase.mp hw).1.symm
  have h3 := hneg v w hvw
  linarith

end DistSignlessLapMatrix

/-! ### 4. Spectral Radius, Rayleigh Criteria, and the Perron Vector -/

section DistSignlessLapSpectralRadius

variable {V : Type*} [Fintype V]

private lemma distSignlessLapMatrix_congr_decEq (G : SimpleGraph V) (d₁ d₂ : DecidableEq V) :
    @distSignlessLapMatrix V G ℝ _ _ d₁ = @distSignlessLapMatrix V G ℝ _ _ d₂ := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂; subst hd; rfl

/-- The *distance signless Laplacian spectral radius* `ρ_Q(G)` of a finite simple graph `G`,
defined as the real spectral radius of `G.distSignlessLapMatrix ℝ`. -/
noncomputable def distSignlessLapSpectralRadius (G : SimpleGraph V) : ℝ := by
  classical exact (G.distSignlessLapMatrix ℝ).realSpectralRadius

theorem distSignlessLapSpectralRadius_def [DecidableEq V] (G : SimpleGraph V) :
    G.distSignlessLapSpectralRadius = (G.distSignlessLapMatrix ℝ).realSpectralRadius := by
  unfold distSignlessLapSpectralRadius
  exact congrArg Matrix.realSpectralRadius (distSignlessLapMatrix_congr_decEq G _ _)

/-- Nonnegativity of `SimpleGraph.distSignlessLapSpectralRadius`. -/
theorem distSignlessLapSpectralRadius_nonneg (G : SimpleGraph V) :
    0 ≤ G.distSignlessLapSpectralRadius := by
  classical
  rw [distSignlessLapSpectralRadius_def]
  exact (G.distSignlessLapMatrix ℝ).realSpectralRadius_nonneg

@[simp] theorem distSignlessLapSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.distSignlessLapSpectralRadius = 0 := by
  classical
  rw [distSignlessLapSpectralRadius_def]
  exact (G.distSignlessLapMatrix ℝ).realSpectralRadius_isEmpty

@[simp] theorem distSignlessLapSpectralRadius_bot :
    (⊥ : SimpleGraph V).distSignlessLapSpectralRadius = 0 := by
  classical
  rw [distSignlessLapSpectralRadius_def, distSignlessLapMatrix_bot, Matrix.realSpectralRadius_zero]

/-- On any subsingleton vertex type, the distance signless Laplacian spectral radius is `0`. -/
theorem distSignlessLapSpectralRadius_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.distSignlessLapSpectralRadius = 0 := by
  classical
  have hzero : G.distSignlessLapMatrix ℝ = 0 := by
    ext u v; rw [Subsingleton.elim v u, distSignlessLapMatrix_apply_eq,
      G.transmission_eq_zero_of_subsingleton u, Nat.cast_zero, Matrix.zero_apply]
  rw [distSignlessLapSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- On a nonempty finite vertex type, `G.distSignlessLapSpectralRadius` equals the largest
eigenvalue `maxEigenvalue` of `G.distSignlessLapMatrix ℝ`. -/
theorem distSignlessLapSpectralRadius_eq_maxEigenvalue [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.distSignlessLapSpectralRadius = (G.isSymm_distSignlessLapMatrix ℝ).maxEigenvalue := by
  rw [distSignlessLapSpectralRadius_def]
  exact (G.isSymm_distSignlessLapMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    G.distSignlessLapMatrix_nonneg

/-- Rayleigh upper bound for the distance signless Laplacian spectral radius:
`c ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ c) ≤ G.distSignlessLapSpectralRadius * (c ⬝ᵥ c)`. -/
theorem distSignlessLapSpectralRadius_dotProduct_mulVec_le [DecidableEq V] (G : SimpleGraph V)
    (c : V → ℝ) :
    c ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ c) ≤ G.distSignlessLapSpectralRadius * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [distSignlessLapSpectralRadius_eq_maxEigenvalue]
    exact (G.isSymm_distSignlessLapMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul c

/-- Rayleigh lower bound for the distance signless Laplacian spectral radius: if `c ≠ 0` and
`r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ c)`, then
`r ≤ G.distSignlessLapSpectralRadius`. -/
theorem le_distSignlessLapSpectralRadius_of_dotProduct_mulVec [DecidableEq V] {G : SimpleGraph V}
    {c : V → ℝ} (hc : c ≠ 0) {r : ℝ}
    (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ c)) :
    r ≤ G.distSignlessLapSpectralRadius := by
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact le_of_mul_le_mul_right
    (hrc.trans (G.distSignlessLapSpectralRadius_dotProduct_mulVec_le c)) hc_pos

/-- Rayleigh equality criterion: if a vector `c` attains equality in the Rayleigh upper bound for
`G.distSignlessLapMatrix ℝ`, then `c` is an eigenvector for `G.distSignlessLapSpectralRadius`. -/
theorem mulVec_eq_distSignlessLapSpectralRadius_smul_of_dotProduct [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} {c : V → ℝ}
    (hc : c ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ c) = G.distSignlessLapSpectralRadius * (c ⬝ᵥ c)) :
    G.distSignlessLapMatrix ℝ *ᵥ c = G.distSignlessLapSpectralRadius • c := by
  rw [distSignlessLapSpectralRadius_eq_maxEigenvalue] at hc ⊢
  exact (G.isSymm_distSignlessLapMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hc

/-- Rayleigh difference lower bound for comparing two finite simple graphs `G` and `G'` on the same
vertex type `V`: for any unit eigenvector `x` of `Q_D(G)` for `ρ_Q(G)`,
`x ⬝ᵥ ((Q_D(G') - Q_D(G)) *ᵥ x) ≤ ρ_Q(G') - ρ_Q(G)`. -/
theorem sub_distSignlessLapSpectralRadius_ge_dotProduct [DecidableEq V] {G G' : SimpleGraph V}
    {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : G.distSignlessLapMatrix ℝ *ᵥ x = G.distSignlessLapSpectralRadius • x) :
    x ⬝ᵥ ((G'.distSignlessLapMatrix ℝ - G.distSignlessLapMatrix ℝ) *ᵥ x) ≤
      G'.distSignlessLapSpectralRadius - G.distSignlessLapSpectralRadius := by
  have hG : x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ x) = G.distSignlessLapSpectralRadius := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hG' : x ⬝ᵥ (G'.distSignlessLapMatrix ℝ *ᵥ x) ≤ G'.distSignlessLapSpectralRadius := by
    simpa only [hx1, mul_one] using G'.distSignlessLapSpectralRadius_dotProduct_mulVec_le x
  rw [Matrix.sub_mulVec, dotProduct_sub, hG]
  linarith

/-- Strict spectral radius increase from a strictly positive Rayleigh difference at a unit
eigenvector `x` of `Q_D(G)`. -/
theorem distSignlessLapSpectralRadius_lt_of_dotProduct_sub_pos [DecidableEq V]
    {G G' : SimpleGraph V} {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : G.distSignlessLapMatrix ℝ *ᵥ x = G.distSignlessLapSpectralRadius • x)
    (hpos : 0 < x ⬝ᵥ ((G'.distSignlessLapMatrix ℝ - G.distSignlessLapMatrix ℝ) *ᵥ x)) :
    G.distSignlessLapSpectralRadius < G'.distSignlessLapSpectralRadius := by
  linarith [sub_distSignlessLapSpectralRadius_ge_dotProduct (G' := G') hx1 heig]

/-- Rayleigh equality contradiction step for graph transformations: if `x` is a unit eigenvector
of `Q_D(G)` for `ρ_Q(G)`, the Rayleigh difference `x ⬝ᵥ ((Q_D(G') - Q_D(G)) *ᵥ x)` is nonnegative,
and `ρ_Q(G') = ρ_Q(G)`, then `(Q_D(G') - Q_D(G)) *ᵥ x = 0`. -/
theorem sub_distSignlessLapMatrix_mulVec_eq_zero_of_spectralRadius_eq [Nonempty V] [DecidableEq V]
    {G G' : SimpleGraph V} {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : G.distSignlessLapMatrix ℝ *ᵥ x = G.distSignlessLapSpectralRadius • x)
    (hdiff : 0 ≤ x ⬝ᵥ ((G'.distSignlessLapMatrix ℝ - G.distSignlessLapMatrix ℝ) *ᵥ x))
    (heq : G'.distSignlessLapSpectralRadius = G.distSignlessLapSpectralRadius) :
    (G'.distSignlessLapMatrix ℝ - G.distSignlessLapMatrix ℝ) *ᵥ x = 0 := by
  have hG : x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ x) = G.distSignlessLapSpectralRadius := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hG'_le : x ⬝ᵥ (G'.distSignlessLapMatrix ℝ *ᵥ x) ≤ G'.distSignlessLapSpectralRadius := by
    simpa only [hx1, mul_one] using G'.distSignlessLapSpectralRadius_dotProduct_mulVec_le x
  rw [Matrix.sub_mulVec, dotProduct_sub, hG] at hdiff
  have hG'_eq : x ⬝ᵥ (G'.distSignlessLapMatrix ℝ *ᵥ x) =
      G'.distSignlessLapSpectralRadius * (x ⬝ᵥ x) := by
    rw [hx1, mul_one]; linarith
  have heig' := mulVec_eq_distSignlessLapSpectralRadius_smul_of_dotProduct hG'_eq
  rw [Matrix.sub_mulVec, heig', heig, heq, sub_self]

private lemma iso_distSignlessLapSpectralRadius_le {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.distSignlessLapSpectralRadius ≤ H.distSignlessLapSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [distSignlessLapSpectralRadius_isEmpty, distSignlessLapSpectralRadius_isEmpty]
  · obtain ⟨v, hv1, heig⟩ :=
      (G.isSymm_distSignlessLapMatrix ℝ).exists_unit_eigenvector_maxEigenvalue
    rw [← G.distSignlessLapSpectralRadius_eq_maxEigenvalue] at heig
    let w : W → ℝ := fun a ↦ v (e.toEquiv.symm a)
    have hw1 : w ⬝ᵥ w = 1 := by
      simpa only [dotProduct, w] using
        (Fintype.sum_equiv e.toEquiv.symm (fun a ↦ v (e.toEquiv.symm a) * v (e.toEquiv.symm a))
          (fun i ↦ v i * v i) fun _ ↦ rfl).trans hv1
    have hQw_vec : ∀ a : W,
        (H.distSignlessLapMatrix ℝ *ᵥ w) a =
          (G.distSignlessLapMatrix ℝ *ᵥ v) (e.toEquiv.symm a) := fun a ↦ by
      rw [← e.reindex_distSignlessLapMatrix ℝ, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Fintype.sum_equiv e.toEquiv.symm _ _ fun b ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, w]; rfl
    have hQw : w ⬝ᵥ (H.distSignlessLapMatrix ℝ *ᵥ w) =
        v ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ v) := by
      simp only [dotProduct, hQw_vec, w]
      exact Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
    have hG_ray : v ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ v) = G.distSignlessLapSpectralRadius := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hH_ray := H.distSignlessLapSpectralRadius_dotProduct_mulVec_le w
    rw [hQw, hG_ray, hw1, mul_one] at hH_ray
    exact hH_ray

/-- Isomorphic finite simple graphs have equal distance signless Laplacian spectral radii. -/
theorem Iso.distSignlessLapSpectralRadius_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.distSignlessLapSpectralRadius = H.distSignlessLapSpectralRadius :=
  le_antisymm (iso_distSignlessLapSpectralRadius_le e)
    (iso_distSignlessLapSpectralRadius_le e.symm)

/-- **Perron–Frobenius existence and uniqueness** for the distance signless Laplacian of a
connected finite simple graph `G`: there is a unique strictly positive unit vector `x : V → ℝ`
satisfying `G.distSignlessLapMatrix ℝ *ᵥ x = G.distSignlessLapSpectralRadius • x`. -/
theorem Connected.existsUnique_pos_unit_eigenvector_distSignlessLapSpectralRadius [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    ∃! x : V → ℝ, (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      G.distSignlessLapMatrix ℝ *ᵥ x = G.distSignlessLapSpectralRadius • x := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · let _ : Unique V := _root_.uniqueOfSubsingleton hG.nonempty.some
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, by simp [dotProduct], ?_⟩, ?_⟩
    · ext v
      rw [distSignlessLapMatrix_mulVec_apply, distSignlessLapSpectralRadius_subsingleton, zero_smul,
        Pi.zero_apply]
      exact Finset.sum_eq_zero fun u _ ↦ by
        rw [Subsingleton.elim u v, dist_self, Nat.cast_zero, zero_mul]
    · rintro y ⟨hy_pos, hy1, -⟩
      have hv₀ : y default * y default = 1 := by simpa [dotProduct] using hy1
      have hy0 : y default = 1 := by nlinarith [hy_pos default]
      ext v; rw [Subsingleton.elim v default, hy0]
  · have hQ_pos : ∀ u v : V, 0 < G.distSignlessLapMatrix ℝ u v := hG.distSignlessLapMatrix_pos
    obtain ⟨r, -, w, hw_pos, hQw⟩ := Matrix.exists_mulVec_eq_smul_of_pos hQ_pos
    have hr_eq : G.distSignlessLapSpectralRadius = r := by
      rw [distSignlessLapSpectralRadius_def]
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.distSignlessLapMatrix_nonneg
        hw_pos hQw
    have hw_ne : w ≠ 0 := fun h0 ↦ (hw_pos hG.nonempty.some).ne' (congrFun h0 _)
    have hw_norm_pos : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
    let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hw_norm_pos)
    let x : V → ℝ := s • w
    have hx_pos : ∀ v, 0 < x v := fun v ↦ mul_pos hs_pos (hw_pos v)
    have hx1 : x ⬝ᵥ x = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by
        simp only [s, ← mul_inv, Real.mul_self_sqrt hw_norm_pos.le]
      rw [hsq, inv_mul_cancel₀ hw_norm_pos.ne']
    have hx_eig : G.distSignlessLapMatrix ℝ *ᵥ x = G.distSignlessLapSpectralRadius • x := by
      rw [Matrix.mulVec_smul, hQw, hr_eq, smul_comm]
    refine ⟨x, ⟨hx_pos, hx1, hx_eig⟩, ?_⟩
    rintro y ⟨hy_pos, hy1, hy_eig⟩
    have hy_ne : y ≠ 0 := fun h0 ↦ (hy_pos hG.nonempty.some).ne' (congrFun h0 _)
    obtain ⟨c, hc_pos, rfl⟩ := Matrix.exists_pos_eq_smul_of_mulVec_eq_smul hQ_pos hx_pos hx_eig
      (fun v ↦ (hy_pos v).le) hy_ne hy_eig
    have hc_sq : c * c = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hx1,
        mul_one] at hy1
      exact hy1
    have hc1 : c = 1 := by nlinarith
    rw [hc1, one_smul]

/-- The unique strictly positive unit Perron eigenvector of `G.distSignlessLapMatrix ℝ`
corresponding to `G.distSignlessLapSpectralRadius` for a connected finite simple graph `G`. -/
noncomputable def Connected.distSignlessLapPerronVec {G : SimpleGraph V} (hG : G.Connected) :
    V → ℝ := by
  classical
  exact Classical.choose hG.existsUnique_pos_unit_eigenvector_distSignlessLapSpectralRadius

private lemma Connected.distSignlessLapPerronVec_spec_aux [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (∀ v, 0 < hG.distSignlessLapPerronVec v) ∧
      hG.distSignlessLapPerronVec ⬝ᵥ hG.distSignlessLapPerronVec = 1 ∧
      G.distSignlessLapMatrix ℝ *ᵥ hG.distSignlessLapPerronVec =
        G.distSignlessLapSpectralRadius • hG.distSignlessLapPerronVec := by
  have hspec := (Classical.choose_spec
    (@Connected.existsUnique_pos_unit_eigenvector_distSignlessLapSpectralRadius V _
      (Classical.decEq V) G hG)).1
  refine ⟨hspec.1, hspec.2.1, ?_⟩
  convert hspec.2.2 using 2
  · exact distSignlessLapMatrix_congr_decEq G _ _
  · rfl
  · rfl

/-- Every coordinate of `hG.distSignlessLapPerronVec` is strictly positive. -/
theorem Connected.distSignlessLapPerronVec_pos {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    0 < hG.distSignlessLapPerronVec v := by
  classical exact hG.distSignlessLapPerronVec_spec_aux.1 v

/-- `hG.distSignlessLapPerronVec` is a unit vector in `ℝ^V`. -/
theorem Connected.distSignlessLapPerronVec_dotProduct_self {G : SimpleGraph V} (hG : G.Connected) :
    hG.distSignlessLapPerronVec ⬝ᵥ hG.distSignlessLapPerronVec = 1 := by
  classical exact hG.distSignlessLapPerronVec_spec_aux.2.1

/-- `hG.distSignlessLapPerronVec` satisfies the eigenvalue equation
`G.distSignlessLapMatrix ℝ *ᵥ x = G.distSignlessLapSpectralRadius • x`. -/
theorem Connected.distSignlessLapMatrix_mulVec_perronVec [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.distSignlessLapMatrix ℝ *ᵥ hG.distSignlessLapPerronVec =
      G.distSignlessLapSpectralRadius • hG.distSignlessLapPerronVec :=
  hG.distSignlessLapPerronVec_spec_aux.2.2

/-- Coordinate form of the Perron eigenvalue equation for a connected finite simple graph `G`:
`ρ_Q(G) * x v = ∑ u, d_G(u, v) * (x u + x v)`. -/
theorem Connected.distSignlessLapSpectralRadius_mul_perronVec {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    G.distSignlessLapSpectralRadius * hG.distSignlessLapPerronVec v =
      ∑ u : V, (G.dist u v : ℝ) *
        (hG.distSignlessLapPerronVec u + hG.distSignlessLapPerronVec v) := by
  classical
  have hrow := congrFun hG.distSignlessLapMatrix_mulVec_perronVec v
  rw [distSignlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
  exact hrow.symm

/-- Uniqueness characterization of `hG.distSignlessLapPerronVec`: any strictly positive unit
eigenvector of `G.distSignlessLapMatrix ℝ` for `G.distSignlessLapSpectralRadius` equals
`hG.distSignlessLapPerronVec`. -/
theorem Connected.eq_distSignlessLapPerronVec [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {y : V → ℝ} (hy_pos : ∀ v, 0 < y v) (hy1 : y ⬝ᵥ y = 1)
    (heig : G.distSignlessLapMatrix ℝ *ᵥ y = G.distSignlessLapSpectralRadius • y) :
    y = hG.distSignlessLapPerronVec := by
  have huniq := (Classical.choose_spec
    (@Connected.existsUnique_pos_unit_eigenvector_distSignlessLapSpectralRadius V _
      (Classical.decEq V) G hG)).2
  refine huniq y ⟨hy_pos, hy1, ?_⟩
  convert heig using 2
  exact distSignlessLapMatrix_congr_decEq G _ _

/-- Isomorphism invariance of the distance signless Laplacian Perron vector: for any graph
isomorphism `e : G ≃g H` between connected finite simple graphs,
`hH.distSignlessLapPerronVec (e v) = hG.distSignlessLapPerronVec v`. -/
theorem Connected.distSignlessLapPerronVec_comp_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (e : G ≃g H) (v : V) :
    hH.distSignlessLapPerronVec (e v) = hG.distSignlessLapPerronVec v := by
  classical
  let y : V → ℝ := fun u ↦ hH.distSignlessLapPerronVec (e u)
  have hy_pos : ∀ u, 0 < y u := fun u ↦ hH.distSignlessLapPerronVec_pos (e u)
  have hy1 : y ⬝ᵥ y = 1 := by
    simpa only [dotProduct, y] using
      (Fintype.sum_equiv e.toEquiv (fun u ↦ hH.distSignlessLapPerronVec (e u) *
        hH.distSignlessLapPerronVec (e u))
        (fun w ↦ hH.distSignlessLapPerronVec w * hH.distSignlessLapPerronVec w)
        fun _ ↦ rfl).trans hH.distSignlessLapPerronVec_dotProduct_self
  have hy_eig : G.distSignlessLapMatrix ℝ *ᵥ y = G.distSignlessLapSpectralRadius • y := by
    ext u
    rw [distSignlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
      e.distSignlessLapSpectralRadius_eq, hH.distSignlessLapSpectralRadius_mul_perronVec (e u)]
    refine Fintype.sum_equiv e.toEquiv _ _ fun a ↦ ?_
    change (G.dist a u : ℝ) * (hH.distSignlessLapPerronVec (e a) +
      hH.distSignlessLapPerronVec (e u)) =
      (H.dist (e a) (e u) : ℝ) * (hH.distSignlessLapPerronVec (e a) +
        hH.distSignlessLapPerronVec (e u))
    rw [e.dist_eq]
  exact congrFun (hG.eq_distSignlessLapPerronVec hy_pos hy1 hy_eig) v

/-- Automorphism invariance of the distance signless Laplacian Perron vector: for every
automorphism `φ : G ≃g G` of a connected finite simple graph `G`,
`hG.distSignlessLapPerronVec (φ v) = hG.distSignlessLapPerronVec v`. -/
theorem Connected.distSignlessLapPerronVec_comp_aut {G : SimpleGraph V} (hG : G.Connected)
    (φ : G ≃g G) (v : V) :
    hG.distSignlessLapPerronVec (φ v) = hG.distSignlessLapPerronVec v :=
  hG.distSignlessLapPerronVec_comp_iso hG φ v

end DistSignlessLapSpectralRadius

/-! ### 5. Minc's Strict Transmission Lower Bound and Complete-Graph Witnesses -/

section TransmissionBoundAndWitnesses

variable {V : Type*} [Fintype V]

/-- **Strict vertex transmission lower bound**: in any connected finite simple graph `G` on a
nontrivial vertex type, every vertex `v` satisfies `(G.transmission v : ℝ) < ρ_Q(G)`. -/
theorem Connected.transmission_lt_distSignlessLapSpectralRadius [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    (G.transmission v : ℝ) < G.distSignlessLapSpectralRadius := by
  classical
  let x := hG.distSignlessLapPerronVec
  have hrow := congrFun hG.distSignlessLapMatrix_mulVec_perronVec v
  rw [distSignlessLapMatrix_mulVec_apply_split, Pi.smul_apply, smul_eq_mul] at hrow
  obtain ⟨u, huv⟩ := exists_ne v
  have hterm_pos : 0 < (G.dist u v : ℝ) * x u :=
    mul_pos (Nat.cast_pos.mpr (hG.pos_dist_of_ne huv)) (hG.distSignlessLapPerronVec_pos u)
  have hsum_pos : 0 < ∑ w : V, (G.dist w v : ℝ) * x w :=
    lt_of_lt_of_le hterm_pos <|
      Finset.single_le_sum (f := fun w ↦ (G.dist w v : ℝ) * x w)
        (fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (hG.distSignlessLapPerronVec_pos w).le)
        (Finset.mem_univ u)
  have hmul_lt : (G.transmission v : ℝ) * x v < G.distSignlessLapSpectralRadius * x v := by
    linarith
  exact lt_of_mul_lt_mul_right hmul_lt (hG.distSignlessLapPerronVec_pos v).le

/-- **Minc's strict maximum-transmission lower bound**: for any connected finite simple graph `G`
on a nontrivial vertex type, `(G.maxTransmission : ℝ) < G.distSignlessLapSpectralRadius`. -/
theorem Connected.maxTransmission_lt_distSignlessLapSpectralRadius [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (G.maxTransmission : ℝ) < G.distSignlessLapSpectralRadius := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := G.exists_transmission_eq_maxTransmission
  rw [← hv]
  exact hG.transmission_lt_distSignlessLapSpectralRadius v

/-- The complete graph `⊤ : SimpleGraph V` on any nonempty finite vertex type has distance signless
Laplacian spectral radius `2 * (Fintype.card V - 1)`. -/
theorem distSignlessLapSpectralRadius_top [Nonempty V] :
    (⊤ : SimpleGraph V).distSignlessLapSpectralRadius = 2 * ((Fintype.card V : ℝ) - 1) := by
  classical
  rw [distSignlessLapSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (⊤ : SimpleGraph V).distSignlessLapMatrix_nonneg (v := (1 : V → ℝ)) (fun _ ↦ zero_lt_one) ?_
  ext v
  simp only [distSignlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  have hsum :
      ∑ u : V, ((⊤ : SimpleGraph V).dist u v : ℝ) * (1 + 1) =
        2 * (((⊤ : SimpleGraph V).transmission v : ℕ) : ℝ) := by
    rw [transmission_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [SimpleGraph.dist_comm]; ring
  rw [hsum, transmission_top, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- On `Fin 2`, the complete graph `⊤` (`K₂`) has distance signless Laplacian spectral radius
`2`. -/
theorem distSignlessLapSpectralRadius_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).distSignlessLapSpectralRadius = 2 := by
  rw [distSignlessLapSpectralRadius_top, Fintype.card_fin]; norm_num

/-- On `Fin 3`, the complete graph `⊤` (`K₃`) has distance signless Laplacian spectral radius
`4`. -/
theorem distSignlessLapSpectralRadius_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).distSignlessLapSpectralRadius = 4 := by
  rw [distSignlessLapSpectralRadius_top, Fintype.card_fin]; norm_num

/-- Concrete `[Nontrivial]` positive-definiteness witness: `Q_D(K₃)` is positive definite. -/
theorem posDef_distSignlessLapMatrix_completeGraph_fin_three :
    ((completeGraph (Fin 3)).distSignlessLapMatrix ℝ).PosDef :=
  (connected_top (V := Fin 3)).posDef_distSignlessLapMatrix (by simp)

/-- Sharpness of `3 ≤ Fintype.card V` for positive definiteness of `Q_D(G)`: on `Fin 2`,
`Q_D(K₂)` annihilates `![1, -1]` and is therefore not positive definite. -/
theorem not_posDef_distSignlessLapMatrix_completeGraph_fin_two :
    ¬ ((completeGraph (Fin 2)).distSignlessLapMatrix ℝ).PosDef := by
  intro hpd
  let x : Fin 2 → ℝ := ![1, -1]
  have hx : x ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; norm_num [x] at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hx
  rw [star_trivial, dotProduct_distSignlessLapMatrix_mulVec] at hpos
  have hzero :
      ∑ u : Fin 2, ∑ v : Fin 2,
        ((completeGraph (Fin 2)).dist u v : ℝ) * (x u + x v) ^ 2 = 0 := by
    simp only [Fin.sum_univ_two, dist_self, Nat.cast_zero, zero_mul, zero_add, add_zero, x,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hzero, zero_div] at hpos
  exact lt_irrefl 0 hpos

/-- Sharpness of `[Nontrivial V]` in Minc's strict transmission lower bound: on `Fin 1`,
`Tr_max(K₁) = 0 = ρ_Q(K₁)`. -/
theorem not_maxTransmission_lt_distSignlessLapSpectralRadius_fin_one :
    ¬ (((⊥ : SimpleGraph (Fin 1)).maxTransmission : ℝ) <
      (⊥ : SimpleGraph (Fin 1)).distSignlessLapSpectralRadius) := by
  simp

end TransmissionBoundAndWitnesses

end SimpleGraph
