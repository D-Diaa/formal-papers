/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Distance Spectral Radius, Perron Vector, and Equitable Partitions

This module develops the real distance spectral radius `SimpleGraph.distanceSpecRadius` and
the canonical strictly positive unit Perron eigenvector
`SimpleGraph.Connected.distancePerronVec` of the distance matrix `G.distanceMatrix ℝ`
(`PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian`) for finite simple graphs:

1. **Distance spectral radius and Rayleigh bounds**: nonnegativity, empty/subsingleton vanishing,
   symmetric `maxEigenvalue` bridge, isomorphism invariance, Rayleigh upper and lower bounds, and
   Rayleigh equality eigenvector criterion.
2. **Average transmission / distance-sum lower bound**: `(∑ u, ∑ v, d_G(u, v)) / |V| ≤ λ₁(D(G))`
   and `(∑ u, Tr_G(u)) / |V| ≤ λ₁(D(G))` via the unit all-ones Rayleigh vector.
3. **Connected Perron–Frobenius theory and strict edge-addition monotonicity**: existence and
   uniqueness of the strictly positive unit Perron eigenvector `hG.distancePerronVec`, isomorphism
   and automorphism invariance (`hG.distancePerronVec (φ v) = hG.distancePerronVec v`), strict
   positivity `0 < G.distanceSpecRadius` when `2 ≤ |V|`, and strict decrease
   `H.distanceSpecRadius < G.distanceSpecRadius` upon adding at least one edge to a
   connected graph (`G ≤ H`, `G ≠ H`).
4. **Equitable partitions of distance matrices**: `G.distanceSpecRadius` is the greatest real
   root of the quotient matrix characteristic polynomial.
5. **Concrete `[Nontrivial]` witnesses**: exact distance spectral radii of complete graphs `K_n`
   and edgeless graphs.

## Main declarations

- `SimpleGraph.distanceSpecRadius`, `SimpleGraph.distanceSpecRadius_def`,
  `SimpleGraph.distanceSpecRadius_nonneg`, `SimpleGraph.distanceSpecRadius_isEmpty`,
  `SimpleGraph.distanceSpecRadius_subsingleton`,
  `SimpleGraph.distanceSpecRadius_eq_maxEigenvalue`,
  `SimpleGraph.Iso.distanceSpecRadius_eq`,
  `SimpleGraph.distanceSpecRadius_dotProduct_mulVec_le`,
  `SimpleGraph.le_distanceSpecRadius_of_dotProduct_mulVec`,
  `SimpleGraph.mulVec_eq_distanceSpecRadius_smul_of_dotProduct`.
- `SimpleGraph.sum_dist_div_card_le_distanceSpecRadius`,
  `SimpleGraph.sum_transmission_div_card_le_distanceSpecRadius`.
- `SimpleGraph.Connected.existsUnique_pos_unit_eigenvector_distanceSpecRadius`,
  `SimpleGraph.Connected.distancePerronVec`, `SimpleGraph.Connected.distancePerronVec_pos`,
  `SimpleGraph.Connected.distancePerronVec_dotProduct_self`,
  `SimpleGraph.Connected.distanceMatrix_mulVec_distancePerronVec`,
  `SimpleGraph.Connected.distanceSpecRadius_mul_distancePerronVec`,
  `SimpleGraph.Connected.eq_distancePerronVec`,
  `SimpleGraph.Connected.distancePerronVec_comp_iso`,
  `SimpleGraph.Connected.distancePerronVec_comp_aut`,
  `SimpleGraph.Connected.distanceSpecRadius_pos`,
  `SimpleGraph.Connected.distanceSpecRadius_lt_of_lt`,
  `SimpleGraph.Connected.distanceSpecRadius_eq_iff_eq_of_le`.
- `SimpleGraph.isGreatest_isRoot_charpoly_distanceSpecRadius`,
  `SimpleGraph.distanceSpecRadius_eq_csSup_charpoly`.
- `SimpleGraph.distanceSpecRadius_top`, `SimpleGraph.distanceSpecRadius_bot_fin_two`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Distance Spectral Radius and Rayleigh Variational Bounds -/

section DistanceSpectralRadius

variable {V W : Type*}

/-- The **distance spectral radius** `λ₁(D(G))` of a finite simple graph `G`, defined as the real
spectral radius of its real all-pairs distance matrix `G.distanceMatrix ℝ`. -/
noncomputable def distanceSpecRadius [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.distanceMatrix ℝ).realSpectralRadius

/-- Definitional expansion of `SimpleGraph.distanceSpecRadius`. -/
theorem distanceSpecRadius_def [Fintype V] (G : SimpleGraph V) :
    G.distanceSpecRadius = (G.distanceMatrix ℝ).realSpectralRadius := by rfl

/-- The distance spectral radius of any finite simple graph is nonnegative. -/
theorem distanceSpecRadius_nonneg [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.distanceSpecRadius :=
  (G.distanceMatrix ℝ).realSpectralRadius_nonneg

/-- On an empty vertex type, the distance spectral radius is `0`. -/
@[simp]
theorem distanceSpecRadius_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.distanceSpecRadius = 0 :=
  (G.distanceMatrix ℝ).realSpectralRadius_isEmpty

/-- On a subsingleton vertex type, the distance spectral radius is `0`. -/
@[simp]
theorem distanceSpecRadius_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    G.distanceSpecRadius = 0 := by
  have hzero : G.distanceMatrix ℝ = 0 := by
    ext u v
    rw [Subsingleton.elim u v, distanceMatrix_self, Matrix.zero_apply]
  rw [distanceSpecRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- On a nonempty finite vertex type, `G.distanceSpecRadius` equals the largest real
eigenvalue of `G.distanceMatrix ℝ`. -/
theorem distanceSpecRadius_eq_maxEigenvalue [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.distanceSpecRadius = (G.isSymm_distanceMatrix ℝ).maxEigenvalue :=
  (G.isSymm_distanceMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg G.distanceMatrix_nonneg

/-- Rayleigh quotient upper bound for the distance spectral radius on a nonempty finite vertex
type. -/
theorem distanceSpecRadius_dotProduct_mulVec_le [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (v : V → ℝ) :
    v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) ≤ G.distanceSpecRadius * (v ⬝ᵥ v) := by
  rw [G.distanceSpecRadius_eq_maxEigenvalue]
  exact (G.isSymm_distanceMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul v

/-- Rayleigh quotient lower bound for the distance spectral radius on a nonempty finite vertex
type. -/
theorem le_distanceSpecRadius_of_dotProduct_mulVec [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {v : V → ℝ} (hv : v ⬝ᵥ v = 1) :
    v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) ≤ G.distanceSpecRadius := by
  simpa [hv] using G.distanceSpecRadius_dotProduct_mulVec_le v

/-- Any vector achieving equality in the Rayleigh upper bound for `G.distanceSpecRadius` is
an eigenvector of `G.distanceMatrix ℝ` with eigenvalue `G.distanceSpecRadius`. -/
theorem mulVec_eq_distanceSpecRadius_smul_of_dotProduct [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {v : V → ℝ}
    (hv : v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) = G.distanceSpecRadius * (v ⬝ᵥ v)) :
    G.distanceMatrix ℝ *ᵥ v = G.distanceSpecRadius • v := by
  rw [G.distanceSpecRadius_eq_maxEigenvalue] at hv ⊢
  exact (G.isSymm_distanceMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hv

private theorem distanceSpecRadius_le_of_iso [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) :
    G₁.distanceSpecRadius ≤ G₂.distanceSpecRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [distanceSpecRadius_isEmpty]
    exact G₂.distanceSpecRadius_nonneg
  · have : Nonempty W := hV.map φ
    obtain ⟨v, hv1, hv_eig⟩ := (G₁.isSymm_distanceMatrix ℝ).exists_unit_eigenvector_maxEigenvalue
    let w : W → ℝ := fun b ↦ v (φ.symm b)
    have hw_norm : w ⬝ᵥ w = 1 := by
      dsimp only [dotProduct, w]
      exact (Fintype.sum_equiv φ.symm.toEquiv _ _ fun _ ↦ rfl).trans hv1
    have hmul : G₂.distanceMatrix ℝ *ᵥ w = (G₁.isSymm_distanceMatrix ℝ).maxEigenvalue • w := by
      ext b
      have hb := congrFun hv_eig (φ.symm b)
      dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, w] at hb ⊢
      simp only [distanceMatrix_apply, ← φ.symm.dist_eq] at hb ⊢
      exact (Fintype.sum_equiv φ.symm.toEquiv _ _ fun _ ↦ rfl).trans hb
    have hray := G₂.le_distanceSpecRadius_of_dotProduct_mulVec hw_norm
    have hmax_eq : (G₁.isSymm_distanceMatrix ℝ).maxEigenvalue = G₁.distanceSpecRadius :=
      G₁.distanceSpecRadius_eq_maxEigenvalue.symm
    rw [hmul, dotProduct_smul, hw_norm, smul_eq_mul, mul_one, hmax_eq] at hray
    exact hray

/-- Isomorphic finite simple graphs have equal distance spectral radii. -/
theorem Iso.distanceSpecRadius_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.distanceSpecRadius = H.distanceSpecRadius :=
  le_antisymm (distanceSpecRadius_le_of_iso e) (distanceSpecRadius_le_of_iso e.symm)

end DistanceSpectralRadius

/-! ### 2. Average Distance-Sum and Transmission Lower Bounds -/

section AverageTransmissionBound

variable {V : Type*} [Fintype V]

/-- **All-ones Rayleigh lower bound**: for every finite simple graph `G` on a nonempty vertex type,
`(∑ u, ∑ v, d_G(u, v)) / |V| ≤ λ₁(D(G))`. -/
theorem sum_dist_div_card_le_distanceSpecRadius [Nonempty V] (G : SimpleGraph V) :
    (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) / (Fintype.card V : ℝ) ≤ G.distanceSpecRadius := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let u : V → ℝ := fun _ ↦ (Real.sqrt n)⁻¹
  have hu_norm : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
    exact mul_inv_cancel₀ hn_pos.ne'
  have hray := G.le_distanceSpecRadius_of_dotProduct_mulVec hu_norm
  have hval : u ⬝ᵥ (G.distanceMatrix ℝ *ᵥ u) = (∑ x : V, ∑ y : V, (G.dist x y : ℝ)) / n := by
    simp only [u, dotProduct, Matrix.mulVec, distanceMatrix_apply]
    calc
      ∑ x : V, (Real.sqrt n)⁻¹ * ∑ y : V, (G.dist x y : ℝ) * (Real.sqrt n)⁻¹
          = (∑ x : V, ∑ y : V, (G.dist x y : ℝ)) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (∑ x : V, ∑ y : V, (G.dist x y : ℝ)) * n⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
      _ = (∑ x : V, ∑ y : V, (G.dist x y : ℝ)) / n := by
            rw [div_eq_mul_inv]
  rwa [hval] at hray

/-- **Average transmission lower bound**: for every finite simple graph `G` on a nonempty vertex
type, `(∑ u, Tr_G(u)) / |V| ≤ λ₁(D(G))`. -/
theorem sum_transmission_div_card_le_distanceSpecRadius [Nonempty V] (G : SimpleGraph V) :
    (∑ u : V, (G.transmission u : ℝ)) / (Fintype.card V : ℝ) ≤ G.distanceSpecRadius := by
  have heq : (∑ u : V, (G.transmission u : ℝ)) = ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [G.transmission_def u, Nat.cast_sum]
  rw [heq]
  exact G.sum_dist_div_card_le_distanceSpecRadius

end AverageTransmissionBound

/-! ### 3. Connected Perron–Frobenius Theory and Strict Edge-Addition Monotonicity -/

section ConnectedPerronFrobenius

variable {V : Type*} [Fintype V]

/-- **Existence and uniqueness of the positive unit Perron eigenvector of `D(G)`**: every connected
finite simple graph `G` admits a unique strictly positive unit vector `x : V → ℝ` satisfying
`G.distanceMatrix ℝ *ᵥ x = G.distanceSpecRadius • x`. -/
theorem Connected.existsUnique_pos_unit_eigenvector_distanceSpecRadius {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃! x : V → ℝ, (∀ v : V, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      G.distanceMatrix ℝ *ᵥ x = G.distanceSpecRadius • x := by
  classical
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · let _ : Unique V := _root_.uniqueOfSubsingleton hG.nonempty.some
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, by simp [dotProduct], ?_⟩, ?_⟩
    · ext v
      rw [distanceSpecRadius_subsingleton, zero_smul, Pi.zero_apply]
      simp [Matrix.mulVec, dotProduct, Subsingleton.elim _ v]
    · rintro y ⟨hy_pos, hy1, -⟩
      have hv₀ : y default * y default = 1 := by simpa [dotProduct] using hy1
      have hy0 : y default = 1 := by nlinarith [hy_pos default]
      ext v; rw [Subsingleton.elim v default, hy0]
  · let A₁ : Matrix V V ℝ := G.distanceMatrix ℝ + 1
    have hA₁_pos : ∀ u v : V, 0 < A₁ u v := fun u v ↦ by
      dsimp only [A₁, Matrix.add_apply, distanceMatrix_apply, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv; simp
      · simp only [huv, ↓reduceIte, add_zero, Nat.cast_pos]
        exact hG.pos_dist_of_ne huv
    obtain ⟨r₁, -, w, hw_pos, hA₁w⟩ := Matrix.exists_mulVec_eq_smul_of_pos hA₁_pos
    have hDw : G.distanceMatrix ℝ *ᵥ w = (r₁ - 1) • w := by
      have hadd : (G.distanceMatrix ℝ + 1) *ᵥ w = G.distanceMatrix ℝ *ᵥ w + w := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec]
      have h1 : G.distanceMatrix ℝ *ᵥ w + w = r₁ • w := hadd ▸ hA₁w
      ext v
      have hv := congrFun h1 v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢
      linarith
    have hr_eq : G.distanceSpecRadius = r₁ - 1 := by
      rw [distanceSpecRadius_def]
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.distanceMatrix_nonneg hw_pos hDw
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
    have hx_eig : G.distanceMatrix ℝ *ᵥ x = G.distanceSpecRadius • x := by
      rw [Matrix.mulVec_smul, hDw, hr_eq, smul_comm]
    have hx_A₁ : A₁ *ᵥ x = (G.distanceSpecRadius + 1) • x := by
      dsimp only [A₁]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hx_eig, add_smul, one_smul]
    refine ⟨x, ⟨hx_pos, hx1, hx_eig⟩, ?_⟩
    rintro y ⟨hy_pos, hy1, hy_eig⟩
    have hy_ne : y ≠ 0 := fun h0 ↦ (hy_pos hG.nonempty.some).ne' (congrFun h0 _)
    have hy_A₁ : A₁ *ᵥ y = (G.distanceSpecRadius + 1) • y := by
      dsimp only [A₁]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hy_eig, add_smul, one_smul]
    obtain ⟨c, hc_pos, rfl⟩ := Matrix.exists_pos_eq_smul_of_mulVec_eq_smul hA₁_pos hx_pos hx_A₁
      (fun v ↦ (hy_pos v).le) hy_ne hy_A₁
    have hc_sq : c * c = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hx1,
        mul_one] at hy1
      exact hy1
    have hc1 : c = 1 := by nlinarith
    rw [hc1, one_smul]

/-- The unique strictly positive unit Perron eigenvector of `G.distanceMatrix ℝ` corresponding to
`G.distanceSpecRadius` for a connected finite simple graph `G`. -/
noncomputable def Connected.distancePerronVec {G : SimpleGraph V} (hG : G.Connected) : V → ℝ :=
  Classical.choose hG.existsUnique_pos_unit_eigenvector_distanceSpecRadius

/-- Every coordinate of `hG.distancePerronVec` is strictly positive. -/
theorem Connected.distancePerronVec_pos {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    0 < hG.distancePerronVec v :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distanceSpecRadius).1.1 v

/-- `hG.distancePerronVec` is a unit vector in `ℝ^V`. -/
theorem Connected.distancePerronVec_dotProduct_self {G : SimpleGraph V} (hG : G.Connected) :
    hG.distancePerronVec ⬝ᵥ hG.distancePerronVec = 1 :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distanceSpecRadius).1.2.1

/-- `hG.distancePerronVec` satisfies the eigenvalue equation
`G.distanceMatrix ℝ *ᵥ hG.distancePerronVec = G.distanceSpecRadius • hG.distancePerronVec`. -/
theorem Connected.distanceMatrix_mulVec_distancePerronVec {G : SimpleGraph V} (hG : G.Connected) :
    G.distanceMatrix ℝ *ᵥ hG.distancePerronVec =
      G.distanceSpecRadius • hG.distancePerronVec :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distanceSpecRadius).1.2.2

/-- Coordinate form of the distance Perron eigenvalue equation:
`λ₁(D(G)) * x v = ∑ u, d_G(v, u) * x u`. -/
theorem Connected.distanceSpecRadius_mul_distancePerronVec {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    G.distanceSpecRadius * hG.distancePerronVec v =
      ∑ u : V, (G.dist v u : ℝ) * hG.distancePerronVec u := by
  have hrow := congrFun hG.distanceMatrix_mulVec_distancePerronVec v
  simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Pi.smul_apply, smul_eq_mul] at hrow
  exact hrow.symm

/-- Uniqueness characterization of `hG.distancePerronVec`: any strictly positive unit eigenvector
of `G.distanceMatrix ℝ` for `G.distanceSpecRadius` equals `hG.distancePerronVec`. -/
theorem Connected.eq_distancePerronVec {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ}
    (hy_pos : ∀ v, 0 < y v) (hy1 : y ⬝ᵥ y = 1)
    (heig : G.distanceMatrix ℝ *ᵥ y = G.distanceSpecRadius • y) :
    y = hG.distancePerronVec :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distanceSpecRadius).2 y
    ⟨hy_pos, hy1, heig⟩

/-- Isomorphism invariance of `distancePerronVec`: for any graph isomorphism `e : G ≃g H` between
connected finite simple graphs, `hH.distancePerronVec (e v) = hG.distancePerronVec v`. -/
theorem Connected.distancePerronVec_comp_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (e : G ≃g H) (v : V) :
    hH.distancePerronVec (e v) = hG.distancePerronVec v := by
  let y : V → ℝ := fun u ↦ hH.distancePerronVec (e u)
  have hy_pos : ∀ u, 0 < y u := fun u ↦ hH.distancePerronVec_pos (e u)
  have hy1 : y ⬝ᵥ y = 1 := by
    simpa only [dotProduct, y] using
      (Fintype.sum_equiv e.toEquiv
        (fun u ↦ hH.distancePerronVec (e u) * hH.distancePerronVec (e u))
        (fun w ↦ hH.distancePerronVec w * hH.distancePerronVec w) fun _ ↦ rfl).trans
        hH.distancePerronVec_dotProduct_self
  have hy_eig : G.distanceMatrix ℝ *ᵥ y = G.distanceSpecRadius • y := by
    ext u
    simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Pi.smul_apply, smul_eq_mul, y,
      e.distanceSpecRadius_eq, hH.distanceSpecRadius_mul_distancePerronVec (e u)]
    refine Fintype.sum_equiv e.toEquiv _ _ fun a ↦ ?_
    change (G.dist u a : ℝ) * hH.distancePerronVec (e a) =
      (H.dist (e u) (e a) : ℝ) * hH.distancePerronVec (e a)
    rw [e.dist_eq]
  exact congrFun (hG.eq_distancePerronVec hy_pos hy1 hy_eig) v

/-- Automorphism invariance of `distancePerronVec`: for every automorphism `φ : G ≃g G` of a
connected finite simple graph `G`, `hG.distancePerronVec (φ v) = hG.distancePerronVec v`. -/
theorem Connected.distancePerronVec_comp_aut {G : SimpleGraph V} (hG : G.Connected)
    (φ : G ≃g G) (v : V) :
    hG.distancePerronVec (φ v) = hG.distancePerronVec v :=
  hG.distancePerronVec_comp_iso hG φ v

/-- For a connected finite simple graph `G` with `2 ≤ |V|`, `0 < G.distanceSpecRadius`. -/
theorem Connected.distanceSpecRadius_pos {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : 0 < G.distanceSpecRadius := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv⟩ :=
    Fintype.exists_pair_of_one_lt_card (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  have hrow := hG.distanceSpecRadius_mul_distancePerronVec u
  have hsum_pos : 0 < ∑ w : V, (G.dist u w : ℝ) * hG.distancePerronVec w :=
    Finset.sum_pos'
      (fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (hG.distancePerronVec_pos w).le)
      ⟨v, Finset.mem_univ v, mul_pos (Nat.cast_pos.mpr (hG.pos_dist_of_ne huv))
        (hG.distancePerronVec_pos v)⟩
  rw [← hrow] at hsum_pos
  exact pos_of_mul_pos_left hsum_pos (hG.distancePerronVec_pos u).le

/-- **Strict edge-addition monotonicity of distance spectral radius**: if `G` is connected and
`H` is obtained from `G` by adding at least one edge (`G ≤ H`, `G ≠ H`), then
`H.distanceSpecRadius < G.distanceSpecRadius`. -/
theorem Connected.distanceSpecRadius_lt_of_lt {G H : SimpleGraph V} (hG : G.Connected)
    (hle : G ≤ H) (hne : G ≠ H) :
    H.distanceSpecRadius < G.distanceSpecRadius := by
  have hneV : Nonempty V := hG.nonempty
  have hH : H.Connected := hG.mono hle
  let x := hH.distancePerronVec
  have hx_pos : ∀ v : V, 0 < x v := hH.distancePerronVec_pos
  have hx_norm : x ⬝ᵥ x = 1 := hH.distancePerronVec_dotProduct_self
  have hHx : H.distanceMatrix ℝ *ᵥ x = H.distanceSpecRadius • x :=
    hH.distanceMatrix_mulVec_distancePerronVec
  have hdist_le : ∀ u v : V, H.dist u v ≤ G.dist u v := fun u v ↦ by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    rw [← hp]
    simpa using SimpleGraph.dist_le (p.map (Hom.ofLE hle))
  have hex_edge : ∃ u₀ v₀ : V, H.Adj u₀ v₀ ∧ ¬ G.Adj u₀ v₀ := by
    by_contra hall
    push Not at hall
    exact hne (le_antisymm hle fun u v huv ↦ hall u v huv)
  obtain ⟨u₀, v₀, hH_adj, hG_nadj⟩ := hex_edge
  have hdist_lt : H.dist u₀ v₀ < G.dist u₀ v₀ := by
    have hH1 : H.dist u₀ v₀ = 1 := dist_eq_one_iff_adj.mpr hH_adj
    have hG_ne0 : G.dist u₀ v₀ ≠ 0 := by
      rw [ne_eq, hG.dist_eq_zero_iff]
      exact hH_adj.ne
    have hG_ne1 : G.dist u₀ v₀ ≠ 1 := fun h1 ↦
      hG_nadj (dist_eq_one_iff_adj.mp h1)
    omega
  have hrayG : x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) ≤ G.distanceSpecRadius :=
    G.le_distanceSpecRadius_of_dotProduct_mulVec hx_norm
  have hrayH : x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) = H.distanceSpecRadius := by
    rw [hHx, dotProduct_smul, hx_norm, smul_eq_mul, mul_one]
  have hdiff_pos : 0 < x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) - x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) := by
    have hrew : x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) - x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) =
        ∑ p : V × V, x p.1 * (G.distanceMatrix ℝ p.1 p.2 - H.distanceMatrix ℝ p.1 p.2) * x p.2 := by
      dsimp only [dotProduct, Matrix.mulVec]
      rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hrew]
    refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨(u₀, v₀), Finset.mem_univ _, ?_⟩
    · refine mul_nonneg (mul_nonneg (hx_pos p.1).le ?_) (hx_pos p.2).le
      exact sub_nonneg.mpr (Nat.cast_le.mpr (hdist_le p.1 p.2))
    · refine mul_pos (mul_pos (hx_pos u₀) ?_) (hx_pos v₀)
      exact sub_pos.mpr (Nat.cast_lt.mpr hdist_lt)
  have hlt_ray : x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) < x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) :=
    sub_pos.mp hdiff_pos
  rw [hrayH] at hlt_ray
  exact lt_of_lt_of_le hlt_ray hrayG

/-- For a connected finite simple graph `G` and supergraph `G ≤ H`, equality of distance spectral
radii holds if and only if `G = H`. -/
theorem Connected.distanceSpecRadius_eq_iff_eq_of_le {G H : SimpleGraph V} (hG : G.Connected)
    (hle : G ≤ H) :
    H.distanceSpecRadius = G.distanceSpecRadius ↔ G = H := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  by_contra hne
  exact (hG.distanceSpecRadius_lt_of_lt hle hne).ne heq

end ConnectedPerronFrobenius

/-! ### 4. Equitable Partitions of Distance Matrices -/

section EquitablePartition

variable {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]

/-- If `π : V → k` is a surjective equitable partition of `G.distanceMatrix ℝ` with quotient
matrix `M`, then `G.distanceSpecRadius` is the greatest real root of `M.charpoly`. -/
theorem isGreatest_isRoot_charpoly_distanceSpecRadius [Nonempty V] (G : SimpleGraph V)
    {π : V → k} (hπ : Function.Surjective π) {M : Matrix k k ℝ}
    (heq : Matrix.IsEquitablePartition π M (G.distanceMatrix ℝ)) :
    IsGreatest {μ : ℝ | M.charpoly.IsRoot μ} G.distanceSpecRadius := by
  rw [G.distanceSpecRadius_eq_maxEigenvalue]
  exact heq.isGreatest_isRoot_charpoly_maxEigenvalue hπ (G.isHermitian_distanceMatrix ℝ)
    G.distanceMatrix_nonneg

/-- Supremum characterization of `G.distanceSpecRadius` via the quotient characteristic
polynomial of a surjective equitable partition. -/
theorem distanceSpecRadius_eq_csSup_charpoly [Nonempty V] (G : SimpleGraph V)
    {π : V → k} (hπ : Function.Surjective π) {M : Matrix k k ℝ}
    (heq : Matrix.IsEquitablePartition π M (G.distanceMatrix ℝ)) :
    G.distanceSpecRadius = sSup {μ : ℝ | M.charpoly.IsRoot μ} :=
  (G.isGreatest_isRoot_charpoly_distanceSpecRadius hπ heq).csSup_eq.symm

end EquitablePartition

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- The distance spectral radius of the complete graph `⊤ : SimpleGraph V` on any nonempty finite
vertex type is `Fintype.card V - 1`. -/
theorem distanceSpecRadius_top {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).distanceSpecRadius = (Fintype.card V : ℝ) - 1 := by
  classical
  have hmul :
      (⊤ : SimpleGraph V).distanceMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) =
        ((Fintype.card V : ℝ) - 1) • (fun _ : V ↦ (1 : ℝ)) := by
    ext u
    simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Pi.smul_apply, smul_eq_mul,
      mul_one]
    have hdist : ∀ v : V, ((⊤ : SimpleGraph V).dist u v : ℝ) = if v = u then 0 else 1 := fun v ↦ by
      split_ifs with hvu
      · subst hvu; simp
      · simp [dist_top_of_ne (Ne.symm hvu)]
    simp_rw [hdist]
    rw [Finset.sum_ite]
    simp [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ u),
      Nat.cast_sub Fintype.card_pos, sub_eq_add_neg]
  rw [distanceSpecRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (⊤ : SimpleGraph V).distanceMatrix_nonneg (fun _ ↦ zero_lt_one) hmul

/-- The distance spectral radius of the edgeless graph on `Fin 2` is `0`. -/
theorem distanceSpecRadius_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).distanceSpecRadius = 0 := by
  have hmat : (⊥ : SimpleGraph (Fin 2)).distanceMatrix ℝ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [distanceSpecRadius_def, hmat, Matrix.realSpectralRadius_zero]

end Witnesses

end SimpleGraph
