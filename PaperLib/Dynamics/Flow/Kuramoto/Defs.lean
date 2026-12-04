/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Homogeneous Kuramoto Potential, Equilibria, Hessians, and Strong Graph Density

This module develops the foundational algebraic and spectral objects for weighted and unweighted
homogeneous Kuramoto oscillator networks on finite simple graphs:

1. **Zero-sum Rayleigh infimum (`PaperLib.Matrix.zeroSumRayleighInf`)**: variational algebraic
   connectivity $a(H)$ of a square real matrix $H \in M_V(\mathbb{R})$ restricted to the mean-zero
   hyperplane $\mathbf{1}^\perp = \{u : V \to \mathbb{R} \mid \sum_x u(x) = 0\}$, together with the
   Rayleigh lower bound, unit mean-zero eigenvector attainment, positive-definiteness criterion on
   $\mathbf{1}^\perp$, and spectral evaluation from a zero-sum eigenbasis.
2. **Kuramoto potential, vector field, equilibria, and torus consensus**: weighted and unweighted
   potentials `PaperLib.SimpleGraph.weightedKuramotoPotential` and
   `PaperLib.SimpleGraph.kuramotoPotential`, vector fields
   `PaperLib.SimpleGraph.weightedKuramotoField` and `PaperLib.SimpleGraph.kuramotoField`,
   equilibrium predicates `PaperLib.SimpleGraph.IsWeightedKuramotoEquilibrium` and
   `PaperLib.SimpleGraph.IsKuramotoEquilibrium`, and torus consensus
   `PaperLib.SimpleGraph.IsKuramotoConsensus` modulo $2\pi\mathbb{Z}$.
3. **Kuramoto Hessians, algebraic connectivity, and linear stability**: Hessian matrices
   `PaperLib.SimpleGraph.weightedKuramotoHessian` and `PaperLib.SimpleGraph.kuramotoHessian`,
   symmetry, all-ones nullvector, edge-difference quadratic form, coincidence with `G.lapMatrix ℝ`
   at torus consensus, variational algebraic connectivities
   `PaperLib.SimpleGraph.weightedKuramotoAlgebraicConnectivity` and
   `PaperLib.SimpleGraph.kuramotoAlgebraicConnectivity`, and linear stability predicates
   `PaperLib.SimpleGraph.IsLinearlyStableWeightedKuramoto` and
   `PaperLib.SimpleGraph.IsLinearlyStableKuramoto`.
4. **Strong minimum-degree density (`PaperLib.SimpleGraph.strongDensity`)**: the normalized minimum
   degree $\mu(G) = \delta(G) / (|V| - 1)$ for $|V| \ge 2$ (and $0$ for $|V| \le 1$), unit-interval
   bounds, isomorphism invariance, and regular-graph formulas connecting $\mu(G)$ to degree and
   ordinary edge density $|E(G)| / \binom{|V|}{2}$.

## Main definitions

- `PaperLib.Matrix.zeroSumRayleighInf`: variational algebraic connectivity on $\mathbf{1}^\perp$.
- `PaperLib.SimpleGraph.weightedKuramotoPotential`, `PaperLib.SimpleGraph.kuramotoPotential`:
  weighted and unweighted homogeneous Kuramoto potential energies.
- `PaperLib.SimpleGraph.weightedKuramotoField`, `PaperLib.SimpleGraph.kuramotoField`:
  weighted and unweighted homogeneous Kuramoto vector fields.
- `PaperLib.SimpleGraph.IsWeightedKuramotoEquilibrium`,
  `PaperLib.SimpleGraph.IsKuramotoEquilibrium`, `PaperLib.SimpleGraph.IsKuramotoConsensus`:
  equilibrium and torus consensus predicates.
- `PaperLib.SimpleGraph.weightedKuramotoHessian`, `PaperLib.SimpleGraph.kuramotoHessian`,
  `PaperLib.SimpleGraph.weightedKuramotoAlgebraicConnectivity`,
  `PaperLib.SimpleGraph.kuramotoAlgebraicConnectivity`,
  `PaperLib.SimpleGraph.IsLinearlyStableWeightedKuramoto`,
  `PaperLib.SimpleGraph.IsLinearlyStableKuramoto`: Kuramoto Hessians, algebraic connectivities,
  and linear stability predicates.
- `PaperLib.SimpleGraph.strongDensity`: strong minimum-degree graph density $\mu(G)$.

## Main results

- `PaperLib.Matrix.zeroSumRayleighInf_mul_sum_sq_le`,
  `PaperLib.Matrix.exists_unit_eigenvector_zeroSumRayleighInf`,
  `PaperLib.Matrix.zeroSumRayleighInf_le_of_eigenvector`,
  `PaperLib.Matrix.zeroSumRayleighInf_pos_iff`, `PaperLib.Matrix.zeroSumRayleighInf_eq_of_basis`.
- `PaperLib.SimpleGraph.sum_weightedKuramotoField_eq_zero`,
  `PaperLib.SimpleGraph.sum_kuramotoField_eq_zero`,
  `PaperLib.SimpleGraph.isKuramotoConsensus_iff_cos_eq_one`,
  `PaperLib.SimpleGraph.isKuramotoConsensus_iff_exists_phase`.
- `PaperLib.SimpleGraph.isSymm_weightedKuramotoHessian`,
  `PaperLib.SimpleGraph.dotProduct_weightedKuramotoHessian_mulVec`,
`PaperLib.SimpleGraph.kuramotoAlgebraicConnectivity_eq_algebraicConnectivity_of_isKuramotoConsensus`
  and `PaperLib.SimpleGraph.kuramotoHessian_eq_lapMatrix_of_isKuramotoConsensus`.
- `PaperLib.SimpleGraph.strongDensity_nonneg`, `PaperLib.SimpleGraph.strongDensity_le_one`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.strongDensity_eq`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.strongDensity_eq_edgeDensity`,
  `PaperLib.SimpleGraph.Iso.strongDensity_eq`.

## References

- Y. Kuramoto, *Chemical Oscillations, Waves, and Turbulence*, Springer, 1984.
  doi:10.1007/978-3-642-69689-3
- S. H. Strogatz, *Nonlinear Dynamics and Chaos*, CRC Press, 2018.
  doi:10.1201/9780429492563
- R. Taylor, *There is no non-zero stable fixed point for dense networks in the homogeneous
  Kuramoto model*, Journal of Physics A: Mathematical and Theoretical, 2012.
  doi:10.1088/1751-8113/45/5/055102
- S. Ling, R. Xu, and A. S. Bandeira, *On the Landscape of Synchronization Networks: A Perspective
  from Nonconvex Optimization*, SIAM Journal on Optimization, 2019.
  doi:10.1137/18m1217644
- M. Kassabov, S. H. Strogatz, and A. Townsend, *Sufficiently dense Kuramoto networks are globally
  synchronizing*, Chaos: An Interdisciplinary Journal of Nonlinear Science, 2021.
  doi:10.1063/5.0057659
-/

public section

open Finset
open scoped Matrix InnerProductSpace

/-! ### 1. Variational Algebraic Connectivity of Real Matrices on $\mathbf{1}^\perp$ -/

namespace PaperLib.Matrix

section ZeroSumRayleighInf

variable {V : Type*} [Fintype V]

/-- The variational algebraic connectivity of a square real matrix $H \in M_V(\mathbb{R})$ on the
mean-zero subspace $\mathbf{1}^\perp = \{u : V \to \mathbb{R} \mid \sum_x u(x) = 0\}$, defined as
$\inf\{u^\top H u \mid \sum_x u(x)^2 = 1,\; \sum_x u(x) = 0\}$ when $V$ is nontrivial and $0$ when
$V$ is subsingleton. -/
noncomputable def zeroSumRayleighInf (H : _root_.Matrix V V ℝ) : ℝ := by
  classical
  exact if Nontrivial V then
    sInf { r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = u ⬝ᵥ (H *ᵥ u) }
  else 0

/-- Definitional unfolding of `PaperLib.Matrix.zeroSumRayleighInf`. -/
lemma zeroSumRayleighInf_def (H : _root_.Matrix V V ℝ) :
    zeroSumRayleighInf H =
      let _ := Classical.propDecidable (Nontrivial V)
      if Nontrivial V then
        sInf { r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
          r = u ⬝ᵥ (H *ᵥ u) }
      else 0 := by
  unfold zeroSumRayleighInf
  congr!

/-- On any subsingleton index type, `PaperLib.Matrix.zeroSumRayleighInf` equals $0$. -/
@[simp, grind =]
theorem zeroSumRayleighInf_of_subsingleton [Subsingleton V] (H : _root_.Matrix V V ℝ) :
    zeroSumRayleighInf H = 0 := by
  classical
  simp [zeroSumRayleighInf, not_nontrivial_iff_subsingleton.mpr inferInstance]

/-- On any nontrivial finite index type, `PaperLib.Matrix.zeroSumRayleighInf` equals the infimum of
$u^\top H u$ over unit mean-zero vectors $u : V \to \mathbb{R}$. -/
theorem zeroSumRayleighInf_of_nontrivial [Nontrivial V] (H : _root_.Matrix V V ℝ) :
    zeroSumRayleighInf H =
      sInf { r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ (H *ᵥ u) } := by
  classical
  simp [zeroSumRayleighInf, ‹Nontrivial V›]

private lemma bddBelow_zeroSumRayleighSet (H : _root_.Matrix V V ℝ) :
    BddBelow { r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = u ⬝ᵥ (H *ᵥ u) } := by
  refine ⟨-(∑ x : V, ∑ y : V, |H x y|), ?_⟩
  rintro r ⟨u, hu1, _, rfl⟩
  have habs : ∀ x : V, |u x| ≤ 1 := fun x ↦ by
    rw [← sq_le_one_iff_abs_le_one, ← hu1]
    exact Finset.single_le_sum (fun z _ ↦ sq_nonneg (u z)) (Finset.mem_univ x)
  have hquad : u ⬝ᵥ (H *ᵥ u) = ∑ x : V, ∑ y : V, u x * (H x y * u y) := by
    simp only [dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]
  rw [hquad, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun y _ ↦ neg_le_of_abs_le ?_
  rw [abs_mul, abs_mul]
  exact (mul_le_mul (habs x) (mul_le_mul_of_nonneg_left (habs y) (abs_nonneg _))
    (by positivity) zero_le_one).trans_eq (by ring)

private lemma inner_euclideanSpace_eq_dotProduct (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫_ℝ = (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp y) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_euclideanSpace_eq_sum_sq (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ v : V, (WithLp.ofLp x v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Variational Rayleigh lower bound on $\mathbf{1}^\perp$: for every real matrix
$H \in M_V(\mathbb{R})$ and every mean-zero vector $u : V \to \mathbb{R}$,
$a(H) \sum_x u(x)^2 \le u^\top H u$. -/
theorem zeroSumRayleighInf_mul_sum_sq_le (H : _root_.Matrix V V ℝ) {u : V → ℝ}
    (hu : ∑ x : V, u x = 0) :
    zeroSumRayleighInf H * ∑ x : V, u x ^ 2 ≤ u ⬝ᵥ (H *ᵥ u) := by
  set s : ℝ := ∑ x : V, u x ^ 2
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hs0 : s = 0
  · have hu_zero : u = 0 := funext fun x ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs0 x (Finset.mem_univ x)
    simp [s, hs0, hu_zero]
  · have hnt : Nontrivial V := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      by_cases hne : Nonempty V
      · obtain ⟨x₀⟩ := hne
        have huniv : (Finset.univ : Finset V) = {x₀} := by ext x; simp [Subsingleton.elim x x₀]
        have hux₀ : u x₀ = 0 := by simpa [huniv] using hu
        exact hs0 (by simp [s, huniv, hux₀])
      · have : IsEmpty V := not_nonempty_iff.mp hne
        exact hs0 (by simp [s])
    set c : ℝ := (Real.sqrt s)⁻¹
    let v : V → ℝ := c • u
    have hc2 : c ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs_nonneg]
    have hv1 : ∑ x : V, v x ^ 2 = 1 := by
      simp_rw [v, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hc2]
      exact inv_mul_cancel₀ hs0
    have hv0 : ∑ x : V, v x = 0 := by
      simp only [v, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu, mul_zero]
    have hv_quad : v ⬝ᵥ (H *ᵥ v) = s⁻¹ * (u ⬝ᵥ (H *ᵥ u)) := by
      simp only [v, _root_.Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, ← sq, hc2]
    have hle : zeroSumRayleighInf H ≤ v ⬝ᵥ (H *ᵥ v) := by
      rw [zeroSumRayleighInf_of_nontrivial H]
      exact csInf_le (bddBelow_zeroSumRayleighSet H) ⟨v, hv1, hv0, rfl⟩
    rw [hv_quad] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hs_nonneg
    rwa [mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one] at hmul

/-- Any nonzero mean-zero eigenvector of $H$ with eigenvalue $\mu$ bounds
`PaperLib.Matrix.zeroSumRayleighInf` from above by $\mu$. -/
theorem zeroSumRayleighInf_le_of_eigenvector {H : _root_.Matrix V V ℝ} {u : V → ℝ} {μ : ℝ}
    (hu_ne : u ≠ 0) (hu_sum : ∑ x : V, u x = 0) (heig : H *ᵥ u = μ • u) :
    zeroSumRayleighInf H ≤ μ := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu_ne
  have hsq_pos : 0 < ∑ x : V, u x ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
  have hle := zeroSumRayleighInf_mul_sum_sq_le H hu_sum
  have hdot : u ⬝ᵥ (H *ᵥ u) = μ * ∑ x : V, u x ^ 2 := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    congr 1; simp [dotProduct, sq]
  rw [hdot] at hle
  exact le_of_mul_le_mul_right hle hsq_pos

/-- For any symmetric real matrix $H$ with zero row sums ($H\mathbf{1} = 0$) on a nontrivial finite
index set $V$, `PaperLib.Matrix.zeroSumRayleighInf` is attained by a unit mean-zero eigenvector
of $H$. -/
theorem exists_unit_eigenvector_zeroSumRayleighInf [Nontrivial V] {H : _root_.Matrix V V ℝ}
    (hSymm : H.IsSymm) (hOne : H *ᵥ (fun _ ↦ 1) = 0) :
    ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      H *ᵥ u = zeroSumRayleighInf H • u := by
  classical
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W ↔ ∑ x : V, WithLp.ofLp v x = 0 := fun v ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_euclideanSpace_eq_dotProduct,
      dotProduct]
    simp [ones]
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := _root_.Matrix.toEuclideanLin H
  have hHerm : H.IsHermitian := by
    rwa [_root_.Matrix.IsHermitian, _root_.Matrix.conjTranspose_eq_transpose_of_trivial]
  have hL_symm : L.IsSymmetric := _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, _root_.Matrix.toLpLin_apply, ones] using congr_fun hOne x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  set m : ℕ := Module.finrank ℝ W
  have hm_pos : 0 < m := by
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne V
    let w₀ : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (fun x : V ↦ (if x = x₀ then (1 : ℝ) else 0) - if x = x₁ then 1 else 0)
    have hw₀_mem : w₀ ∈ W := by rw [hmem_W]; simp [w₀, Finset.sum_sub_distrib]
    have hw₀_ne : (⟨w₀, hw₀_mem⟩ : W) ≠ 0 := fun h0 ↦ by
      have hx₀ := congr_fun (congrArg WithLp.ofLp (congrArg Subtype.val h0)) x₀
      simp [w₀, hne] at hx₀
    have : Nontrivial W := ⟨⟨⟨w₀, hw₀_mem⟩, 0, hw₀_ne⟩⟩
    exact Module.finrank_pos
  let bW : OrthonormalBasis (Fin m) ℝ W := hLW_symm.eigenvectorBasis rfl
  let lamW : Fin m → ℝ := hLW_symm.eigenvalues rfl
  let kmin : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  have hmin : ∀ i : Fin m, lamW kmin ≤ lamW i := fun i ↦
    hLW_symm.eigenvalues_antitone rfl (by simp only [kmin, Fin.le_def]; omega)
  let u₀ : V → ℝ := WithLp.ofLp (bW kmin : EuclideanSpace ℝ V)
  have hu₀_sq : ∑ x : V, u₀ x ^ 2 = 1 := by
    rw [← norm_sq_euclideanSpace_eq_sum_sq (bW kmin : EuclideanSpace ℝ V)]
    change ‖(bW kmin : W)‖ ^ 2 = 1
    rw [bW.orthonormal.1 kmin, one_pow]
  have hu₀_sum : ∑ x : V, u₀ x = 0 := (hmem_W (bW kmin : EuclideanSpace ℝ V)).mp (bW kmin).2
  have hu₀_eig : H *ᵥ u₀ = lamW kmin • u₀ := by
    have h2 : L (bW kmin : EuclideanSpace ℝ V) = lamW kmin • (bW kmin : EuclideanSpace ℝ V) :=
      congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis rfl kmin)
    exact congrArg WithLp.ofLp h2
  have hle : zeroSumRayleighInf H ≤ lamW kmin :=
    zeroSumRayleighInf_le_of_eigenvector (fun h0 ↦ by simp [h0] at hu₀_sq) hu₀_sum hu₀_eig
  have hge : lamW kmin ≤ zeroSumRayleighInf H := by
    rw [zeroSumRayleighInf_of_nontrivial H]
    refine le_csInf ⟨lamW kmin, u₀, hu₀_sq, hu₀_sum, ?_⟩ ?_
    · rw [hu₀_eig, dotProduct_smul, smul_eq_mul]
      have hdot : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
      rw [hdot, mul_one]
    · rintro r ⟨u, hu1, hu0, rfl⟩
      let v : EuclideanSpace ℝ V := WithLp.toLp 2 u
      let w : W := ⟨v, (hmem_W v).mpr hu0⟩
      have hw_norm : ∑ i : Fin m, ⟪bW i, w⟫_ℝ ^ 2 = 1 := by
        have hparseval := bW.sum_sq_norm_inner_right w
        simp only [Real.norm_eq_abs, sq_abs] at hparseval
        rw [hparseval]; change ‖v‖ ^ 2 = 1; rwa [norm_sq_euclideanSpace_eq_sum_sq]
      have hw_quad : u ⬝ᵥ (H *ᵥ u) = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
        have hLWw : LW w = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i := by
          conv_lhs => rw [(bW.sum_repr' w).symm]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have heig_i : LW (bW i) = lamW i • bW i := hLW_symm.apply_eigenvectorBasis rfl i
          rw [map_smul, heig_i, smul_smul, mul_comm]
        calc
          u ⬝ᵥ (H *ᵥ u) = ⟪w, LW w⟫_ℝ := (inner_euclideanSpace_eq_dotProduct v (L v)).symm
          _ = ⟪w, ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i⟫_ℝ := by rw [hLWw]
          _ = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
                rw [inner_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [inner_smul_right, real_inner_comm w (bW i)]; ring
      rw [hw_quad]
      calc
        lamW kmin = ∑ i : Fin m, lamW kmin * ⟪bW i, w⟫_ℝ ^ 2 := by
          rw [← Finset.mul_sum, hw_norm, mul_one]
        _ ≤ ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  exact ⟨u₀, hu₀_sq, hu₀_sum, (le_antisymm hle hge).symm ▸ hu₀_eig⟩

/-- Positive-definiteness criterion on $\mathbf{1}^\perp$: for any symmetric real matrix $H$ with
zero row sums ($H\mathbf{1} = 0$) on a nontrivial finite index set $V$,
`PaperLib.Matrix.zeroSumRayleighInf` is strictly positive if and only if $u^\top H u > 0$ for every
nonzero mean-zero vector $u : V \to \mathbb{R}$. -/
theorem zeroSumRayleighInf_pos_iff [Nontrivial V] {H : _root_.Matrix V V ℝ}
    (hSymm : H.IsSymm) (hOne : H *ᵥ (fun _ ↦ 1) = 0) :
    0 < zeroSumRayleighInf H ↔
      ∀ u : V → ℝ, u ≠ 0 → ∑ x : V, u x = 0 → 0 < u ⬝ᵥ (H *ᵥ u) := by
  constructor
  · intro hpos u hu_ne hu_sum
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu_ne
    have hsq_pos : 0 < ∑ x : V, u x ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
    exact (mul_pos hpos hsq_pos).trans_le (zeroSumRayleighInf_mul_sum_sq_le H hu_sum)
  · intro hall
    obtain ⟨u, hu_sq, hu_sum, heig⟩ := exists_unit_eigenvector_zeroSumRayleighInf hSymm hOne
    have hpos := hall u (fun h0 ↦ by simp [h0] at hu_sq) hu_sum
    have hdot : u ⬝ᵥ (H *ᵥ u) = zeroSumRayleighInf H := by
      rw [heig, dotProduct_smul, smul_eq_mul]
      have h1 : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu_sq
      rw [h1, mul_one]
    rwa [hdot] at hpos

/-- Exact spectral evaluation of `PaperLib.Matrix.zeroSumRayleighInf` from an eigenbasis of $H$
whose $i_0$-th vector is a nonzero constant $c\mathbf{1}$ and whose remaining eigenvectors have
zero coordinate sum and attain minimum eigenvalue $\mu$. -/
theorem zeroSumRayleighInf_eq_of_basis [Nontrivial V] {H : _root_.Matrix V V ℝ} {ι : Type*}
    [Finite ι] (hSymm : H.IsSymm) (b : Module.Basis ι ℝ (V → ℝ)) (lam : ι → ℝ) (i₀ : ι) (c μ : ℝ)
    (hc : c ≠ 0) (hb_eig : ∀ i, H *ᵥ b i = lam i • b i)
    (hb_const : b i₀ = fun _ ↦ c) (hb_sum : ∀ i, i ≠ i₀ → ∑ x : V, b i x = 0)
    (hmin : ∀ i, i ≠ i₀ → μ ≤ lam i) (hatt : ∃ i₁, i₁ ≠ i₀ ∧ lam i₁ = μ) :
    zeroSumRayleighInf H = μ := by
  classical
  cases nonempty_fintype ι
  obtain ⟨i₁, hi₁_ne, hlam₁⟩ := hatt
  have hb₁_ne : b i₁ ≠ 0 := b.ne_zero i₁
  have hb₁_sum : ∑ x : V, b i₁ x = 0 := hb_sum i₁ hi₁_ne
  have hle : zeroSumRayleighInf H ≤ μ :=
    zeroSumRayleighInf_le_of_eigenvector hb₁_ne hb₁_sum (hlam₁ ▸ hb_eig i₁)
  have hge : μ ≤ zeroSumRayleighInf H := by
    rw [zeroSumRayleighInf_of_nontrivial H]
    have hne_set :
        ({ r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
          r = u ⬝ᵥ (H *ᵥ u) }).Nonempty := by
      set s₁ : ℝ := ∑ x : V, (b i₁ x) ^ 2
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hb₁_ne
      have hs₁_pos : 0 < s₁ :=
        Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
      let u₁ : V → ℝ := (Real.sqrt s₁)⁻¹ • b i₁
      refine ⟨u₁ ⬝ᵥ (H *ᵥ u₁), u₁, ?_, ?_, rfl⟩
      · simp_rw [u₁, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
          Real.sq_sqrt hs₁_pos.le]
        exact inv_mul_cancel₀ hs₁_pos.ne'
      · simp [u₁, ← Finset.mul_sum, hb₁_sum]
    refine le_csInf hne_set ?_
    rintro r ⟨u, hu1, hu0, rfl⟩
    let α : ι → ℝ := b.repr u
    have hu_exp : u = ∑ i : ι, α i • b i := (b.sum_repr u).symm
    have hα_i₀ : α i₀ = 0 := by
      have hsum_u : ∑ x : V, u x = ∑ i : ι, α i * ∑ x : V, b i x := by
        conv_lhs => rw [hu_exp]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hu0, Finset.sum_eq_single i₀] at hsum_u
      · rw [hb_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_u
        exact (mul_eq_zero.mp hsum_u.symm).resolve_right
          (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hc)
      · exact fun i _ hi ↦ by rw [hb_sum i hi, mul_zero]
      · exact fun hi₀ ↦ False.elim (hi₀ (Finset.mem_univ i₀))
    let I' : Finset ι := Finset.univ.erase i₀
    have hu_erase : u = ∑ i ∈ I', α i • b i := by
      conv_lhs => rw [hu_exp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp [I', hα_i₀]
    let S : Finset ℝ := I'.image lam
    let y : ℝ → (V → ℝ) := fun ν ↦ ∑ i ∈ I'.filter (fun i ↦ lam i = ν), α i • b i
    have hu_S : u = ∑ ν ∈ S, y ν := by
      rw [hu_erase]
      exact (Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem lam hi) _).symm
    have hy_eig : ∀ ν : ℝ, H *ᵥ y ν = ν • y ν := fun ν ↦ by
      simp only [y, _root_.Matrix.mulVec_sum, _root_.Matrix.mulVec_smul, hb_eig, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, smul_comm]
    have hSymm_dot : ∀ w₁ w₂ : V → ℝ, (H *ᵥ w₁) ⬝ᵥ w₂ = w₁ ⬝ᵥ (H *ᵥ w₂) := fun w₁ w₂ ↦ by
      rw [dotProduct_comm, _root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose,
        hSymm.eq, dotProduct_comm]
    have hy_orth : ∀ ν₁ ν₂ : ℝ, ν₁ ≠ ν₂ → y ν₁ ⬝ᵥ y ν₂ = 0 := fun ν₁ ν₂ hne ↦ by
      have h1 : ν₁ * (y ν₁ ⬝ᵥ y ν₂) = ν₂ * (y ν₁ ⬝ᵥ y ν₂) := by
        calc
          ν₁ * (y ν₁ ⬝ᵥ y ν₂) = (H *ᵥ y ν₁) ⬝ᵥ y ν₂ := by
            rw [hy_eig ν₁, smul_dotProduct, smul_eq_mul]
          _ = y ν₁ ⬝ᵥ (H *ᵥ y ν₂) := hSymm_dot (y ν₁) (y ν₂)
          _ = ν₂ * (y ν₁ ⬝ᵥ y ν₂) := by rw [hy_eig ν₂, dotProduct_smul, smul_eq_mul]
      exact (mul_eq_zero.mp (show (ν₁ - ν₂) * (y ν₁ ⬝ᵥ y ν₂) = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr hne)
    have hu_norm : ∑ ν ∈ S, (y ν ⬝ᵥ y ν) = 1 := by
      have h1 : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
      rw [← h1]; conv_rhs => rw [hu_S]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun ν₁ hν₁ ↦ ?_
      rw [dotProduct_sum (y ν₁) S y, Finset.sum_eq_single ν₁]
      · exact fun ν₂ _ hne ↦ hy_orth ν₁ ν₂ hne.symm
      · exact fun habs ↦ False.elim (habs hν₁)
    have hu_quad : u ⬝ᵥ (H *ᵥ u) = ∑ ν ∈ S, ν * (y ν ⬝ᵥ y ν) := by
      have hHu : H *ᵥ u = ∑ ν ∈ S, ν • y ν := by
        conv_lhs => rw [hu_S]
        rw [_root_.Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun ν _ ↦ hy_eig ν
      rw [hHu]; conv_lhs => rw [hu_S]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun ν₁ hν₁ ↦ ?_
      rw [dotProduct_sum (y ν₁) S (fun ν ↦ ν • y ν), Finset.sum_eq_single ν₁]
      · rw [dotProduct_smul, smul_eq_mul]
      · exact fun ν₂ _ hne ↦ by rw [dotProduct_smul, smul_eq_mul, hy_orth ν₁ ν₂ hne.symm, mul_zero]
      · exact fun habs ↦ False.elim (habs hν₁)
    rw [hu_quad]
    calc
      μ = ∑ ν ∈ S, μ * (y ν ⬝ᵥ y ν) := by rw [← Finset.mul_sum, hu_norm, mul_one]
      _ ≤ ∑ ν ∈ S, ν * (y ν ⬝ᵥ y ν) := Finset.sum_le_sum fun ν hν ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hν
        exact mul_le_mul_of_nonneg_right (hmin i (Finset.ne_of_mem_erase hi))
          (Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (y (lam i) x))
  exact le_antisymm hle hge

end ZeroSumRayleighInf

end PaperLib.Matrix

/-! ### 2. Homogeneous Kuramoto Potential, Vector Field, Equilibria, and Torus Consensus -/

namespace PaperLib.SimpleGraph

open PaperLib.Matrix

section PotentialAndField

variable {V : Type*} [Fintype V]

/-- The weighted homogeneous Kuramoto potential energy
$U_{G,w}(\theta) = \frac{1}{2} \sum_{v \in V} \sum_{u \sim v} w(v, u)
(1 - \cos(\theta_u - \theta_v))$ of a finite simple graph $G$ with weight function
$w : V \to V \to \mathbb{R}$ and phase configuration $\theta : V \to \mathbb{R}$. -/
noncomputable def weightedKuramotoPotential (G : SimpleGraph V) (w : V → V → ℝ)
    (θ : V → ℝ) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ v : V, ∑ u : V,
    if G.Adj v u then w v u * (1 - Real.cos (θ u - θ v)) else 0

/-- The unweighted homogeneous Kuramoto potential energy
$U_G(\theta) = \frac{1}{2} \sum_{v \in V} \sum_{u \sim v} (1 - \cos(\theta_u - \theta_v))$ of a
finite simple graph $G$. -/
noncomputable def kuramotoPotential (G : SimpleGraph V) (θ : V → ℝ) : ℝ :=
  weightedKuramotoPotential G 1 θ

/-- Definitional unfolding of `PaperLib.SimpleGraph.weightedKuramotoPotential`. -/
lemma weightedKuramotoPotential_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (θ : V → ℝ) :
    weightedKuramotoPotential G w θ =
      (1 / 2 : ℝ) * ∑ v : V, ∑ u : V,
        if G.Adj v u then w v u * (1 - Real.cos (θ u - θ v)) else 0 := by
  unfold weightedKuramotoPotential
  congr!

/-- Definitional unfolding of `PaperLib.SimpleGraph.kuramotoPotential`. -/
lemma kuramotoPotential_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ) :
    kuramotoPotential G θ =
      (1 / 2 : ℝ) * ∑ v : V, ∑ u : V,
        if G.Adj v u then 1 - Real.cos (θ u - θ v) else 0 := by
  simp [kuramotoPotential, weightedKuramotoPotential_def]

@[simp, grind =]
theorem weightedKuramotoPotential_one (G : SimpleGraph V) (θ : V → ℝ) :
    weightedKuramotoPotential G 1 θ = kuramotoPotential G θ := by
  rfl

/-- Under nonnegative edge weights, `PaperLib.SimpleGraph.weightedKuramotoPotential` is
nonnegative. -/
theorem weightedKuramotoPotential_nonneg (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ v u : V, 0 ≤ w v u) (θ : V → ℝ) :
    0 ≤ weightedKuramotoPotential G w θ := by
  classical
  rw [weightedKuramotoPotential_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun u _ ↦ ?_)
  split_ifs
  · exact mul_nonneg (hw v u) (sub_nonneg.mpr (Real.cos_le_one _))
  · exact le_rfl

/-- The unweighted Kuramoto potential `PaperLib.SimpleGraph.kuramotoPotential` is always
nonnegative. -/
theorem kuramotoPotential_nonneg (G : SimpleGraph V) (θ : V → ℝ) :
    0 ≤ kuramotoPotential G θ :=
  weightedKuramotoPotential_nonneg G (fun _ _ ↦ zero_le_one) θ

/-- `PaperLib.SimpleGraph.weightedKuramotoPotential` is invariant under uniform phase translations
$\theta \mapsto \theta + c\mathbf{1}$. -/
@[simp]
theorem weightedKuramotoPotential_add_const (G : SimpleGraph V) (w : V → V → ℝ)
    (θ : V → ℝ) (c : ℝ) :
    weightedKuramotoPotential G w (fun v ↦ θ v + c) = weightedKuramotoPotential G w θ := by
  classical
  simp [weightedKuramotoPotential_def, add_sub_add_right_eq_sub]

/-- `PaperLib.SimpleGraph.kuramotoPotential` is invariant under uniform phase translations
$\theta \mapsto \theta + c\mathbf{1}$. -/
@[simp]
theorem kuramotoPotential_add_const (G : SimpleGraph V) (θ : V → ℝ) (c : ℝ) :
    kuramotoPotential G (fun v ↦ θ v + c) = kuramotoPotential G θ :=
  weightedKuramotoPotential_add_const G 1 θ c

/-- `PaperLib.SimpleGraph.weightedKuramotoPotential` is periodic under $2\pi\mathbb{Z}^V$
shifts. -/
theorem weightedKuramotoPotential_add_int_mul_two_pi (G : SimpleGraph V) (w : V → V → ℝ)
    (θ : V → ℝ) (k : V → ℤ) :
    weightedKuramotoPotential G w (fun v ↦ θ v + 2 * Real.pi * k v) =
      weightedKuramotoPotential G w θ := by
  classical
  simp only [weightedKuramotoPotential_def]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · have hdiff : (θ u + 2 * Real.pi * k u) - (θ v + 2 * Real.pi * k v) =
        (θ u - θ v) + ((k u - k v : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [hdiff, Real.cos_add_int_mul_two_pi]
  · rfl

/-- `PaperLib.SimpleGraph.kuramotoPotential` is periodic under $2\pi\mathbb{Z}^V$ shifts. -/
theorem kuramotoPotential_add_int_mul_two_pi (G : SimpleGraph V) (θ : V → ℝ) (k : V → ℤ) :
    kuramotoPotential G (fun v ↦ θ v + 2 * Real.pi * k v) = kuramotoPotential G θ :=
  weightedKuramotoPotential_add_int_mul_two_pi G 1 θ k

/-- Cosine-sum expansion of `PaperLib.SimpleGraph.weightedKuramotoPotential`. -/
theorem weightedKuramotoPotential_eq_sub_sum_cos (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (θ : V → ℝ) :
    weightedKuramotoPotential G w θ =
      (1 / 2 : ℝ) * (∑ v : V, ∑ u : V, if G.Adj v u then w v u else 0) -
        (1 / 2 : ℝ) * ∑ v : V, ∑ u : V,
          if G.Adj v u then w v u * Real.cos (θ u - θ v) else 0 := by
  rw [weightedKuramotoPotential_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> ring

/-- Cosine-sum expansion of `PaperLib.SimpleGraph.kuramotoPotential` in terms of `#G.edgeFinset`. -/
theorem kuramotoPotential_eq_card_edgeFinset_sub_sum_cos (G : SimpleGraph V)
    [DecidableRel G.Adj] (θ : V → ℝ) :
    kuramotoPotential G θ =
      (#G.edgeFinset : ℝ) -
        (1 / 2 : ℝ) * ∑ v : V, ∑ u : V, if G.Adj v u then Real.cos (θ u - θ v) else 0 := by
  have h1 := weightedKuramotoPotential_eq_sub_sum_cos G 1 θ
  simp only [weightedKuramotoPotential_one, Pi.one_apply, one_mul] at h1
  have hdeg : (∑ v : V, ∑ u : V, if G.Adj v u then (1 : ℝ) else 0) =
      2 * (#G.edgeFinset : ℝ) := by
    have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [← hsum]
    exact Finset.sum_congr rfl fun v _ ↦ (G.degree_eq_sum_if_adj v).symm
  rw [h1, hdeg]; ring

/-- The weighted homogeneous Kuramoto vector field
$F_{G,w}(\theta)_v = \sum_{u \sim v} w(v, u) \sin(\theta_u - \theta_v)$ on a finite simple graph
$G$. -/
noncomputable def weightedKuramotoField (G : SimpleGraph V) (w : V → V → ℝ)
    (θ : V → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ u : V, if G.Adj v u then w v u * Real.sin (θ u - θ v) else 0

/-- The unweighted homogeneous Kuramoto vector field
$F_G(\theta)_v = \sum_{u \sim v} \sin(\theta_u - \theta_v)$ on a finite simple graph $G$. -/
noncomputable def kuramotoField (G : SimpleGraph V) (θ : V → ℝ) : V → ℝ :=
  weightedKuramotoField G 1 θ

/-- Definitional unfolding of `PaperLib.SimpleGraph.weightedKuramotoField`. -/
lemma weightedKuramotoField_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (θ : V → ℝ) :
    weightedKuramotoField G w θ =
      fun v ↦ ∑ u : V, if G.Adj v u then w v u * Real.sin (θ u - θ v) else 0 := by
  ext v; unfold weightedKuramotoField; congr!

/-- Coordinate evaluation of `PaperLib.SimpleGraph.weightedKuramotoField`. -/
@[grind =]
theorem weightedKuramotoField_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (θ : V → ℝ) (v : V) :
    weightedKuramotoField G w θ v =
      ∑ u : V, if G.Adj v u then w v u * Real.sin (θ u - θ v) else 0 := by
  rw [weightedKuramotoField_def]

/-- Definitional unfolding of `PaperLib.SimpleGraph.kuramotoField`. -/
lemma kuramotoField_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ) :
    kuramotoField G θ =
      fun v ↦ ∑ u : V, if G.Adj v u then Real.sin (θ u - θ v) else 0 := by
  ext v; simp [kuramotoField, weightedKuramotoField_apply]

/-- Coordinate evaluation of `PaperLib.SimpleGraph.kuramotoField`. -/
@[grind =]
theorem kuramotoField_apply (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ) (v : V) :
    kuramotoField G θ v = ∑ u : V, if G.Adj v u then Real.sin (θ u - θ v) else 0 := by
  rw [kuramotoField_def]

@[simp, grind =]
theorem weightedKuramotoField_one (G : SimpleGraph V) (θ : V → ℝ) :
    weightedKuramotoField G 1 θ = kuramotoField G θ := by
  rfl

/-- `PaperLib.SimpleGraph.weightedKuramotoField` is invariant under uniform phase translations
$\theta \mapsto \theta + c\mathbf{1}$. -/
@[simp]
theorem weightedKuramotoField_add_const (G : SimpleGraph V) (w : V → V → ℝ)
    (θ : V → ℝ) (c : ℝ) :
    weightedKuramotoField G w (fun v ↦ θ v + c) = weightedKuramotoField G w θ := by
  classical
  ext v; simp [weightedKuramotoField_apply, add_sub_add_right_eq_sub]

/-- `PaperLib.SimpleGraph.kuramotoField` is invariant under uniform phase translations
$\theta \mapsto \theta + c\mathbf{1}$. -/
@[simp]
theorem kuramotoField_add_const (G : SimpleGraph V) (θ : V → ℝ) (c : ℝ) :
    kuramotoField G (fun v ↦ θ v + c) = kuramotoField G θ :=
  weightedKuramotoField_add_const G 1 θ c

/-- `PaperLib.SimpleGraph.weightedKuramotoField` is periodic under $2\pi\mathbb{Z}^V$ shifts. -/
theorem weightedKuramotoField_add_int_mul_two_pi (G : SimpleGraph V) (w : V → V → ℝ)
    (θ : V → ℝ) (k : V → ℤ) :
    weightedKuramotoField G w (fun v ↦ θ v + 2 * Real.pi * k v) =
      weightedKuramotoField G w θ := by
  classical
  ext v
  simp only [weightedKuramotoField_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · have hdiff : (θ u + 2 * Real.pi * k u) - (θ v + 2 * Real.pi * k v) =
        (θ u - θ v) + ((k u - k v : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [hdiff, Real.sin_add_int_mul_two_pi]
  · rfl

/-- `PaperLib.SimpleGraph.kuramotoField` is periodic under $2\pi\mathbb{Z}^V$ shifts. -/
theorem kuramotoField_add_int_mul_two_pi (G : SimpleGraph V) (θ : V → ℝ) (k : V → ℤ) :
    kuramotoField G (fun v ↦ θ v + 2 * Real.pi * k v) = kuramotoField G θ :=
  weightedKuramotoField_add_int_mul_two_pi G 1 θ k

/-- `PaperLib.SimpleGraph.weightedKuramotoField` is an odd map in the phase configuration
$\theta$. -/
@[simp, grind =]
theorem weightedKuramotoField_neg (G : SimpleGraph V) (w : V → V → ℝ) (θ : V → ℝ) :
    weightedKuramotoField G w (-θ) = -weightedKuramotoField G w θ := by
  classical
  ext v
  simp only [Pi.neg_apply, weightedKuramotoField_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · rw [show -θ u - -θ v = -(θ u - θ v) by ring, Real.sin_neg, mul_neg]
  · simp

/-- `PaperLib.SimpleGraph.kuramotoField` is an odd map in the phase configuration $\theta$. -/
@[simp, grind =]
theorem kuramotoField_neg (G : SimpleGraph V) (θ : V → ℝ) :
    kuramotoField G (-θ) = -kuramotoField G θ :=
  weightedKuramotoField_neg G 1 θ

/-- Under symmetric weights ($w(u, v) = w(v, u)$), the coordinates of
`PaperLib.SimpleGraph.weightedKuramotoField` sum to zero. -/
theorem sum_weightedKuramotoField_eq_zero (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v : V, w u v = w v u) (θ : V → ℝ) :
    ∑ v : V, weightedKuramotoField G w θ v = 0 := by
  classical
  simp only [weightedKuramotoField_apply]
  set S : ℝ := ∑ v : V, ∑ u : V, if G.Adj v u then w v u * Real.sin (θ u - θ v) else 0
  have hswap : S = -S := by
    calc
      S = ∑ u : V, ∑ v : V, if G.Adj v u then w v u * Real.sin (θ u - θ v) else 0 := by
            dsimp [S]; rw [Finset.sum_comm]
      _ = ∑ u : V, ∑ v : V, -(if G.Adj u v then w u v * Real.sin (θ v - θ u) else 0) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hadj : G.Adj u v
            · have hsin : Real.sin (θ u - θ v) = -Real.sin (θ v - θ u) := by
                rw [← Real.sin_neg]; congr 1; ring
              simp only [hadj, hadj.symm, ↓reduceIte]
              rw [hw v u, hsin]; ring
            · have hnadj : ¬ G.Adj v u := fun h ↦ hadj h.symm
              simp only [hadj, hnadj, ↓reduceIte, neg_zero]
      _ = -S := by simp only [S, Finset.sum_neg_distrib]
  linarith

/-- The coordinates of `PaperLib.SimpleGraph.kuramotoField` always sum to zero. -/
@[simp, grind =]
theorem sum_kuramotoField_eq_zero (G : SimpleGraph V) (θ : V → ℝ) :
    ∑ v : V, kuramotoField G θ v = 0 :=
  sum_weightedKuramotoField_eq_zero G (fun _ _ ↦ rfl) θ

end PotentialAndField

/-! ### 3. Equilibria and Torus Consensus -/

section EquilibriaAndConsensus

/-- A phase configuration $\theta : V \to \mathbb{R}$ is an equilibrium of the weighted
homogeneous Kuramoto network $(G, w)$ if `PaperLib.SimpleGraph.weightedKuramotoField G w θ v = 0`
for all $v \in V$. -/
def IsWeightedKuramotoEquilibrium {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (θ : V → ℝ) : Prop :=
  ∀ v : V, weightedKuramotoField G w θ v = 0

/-- A phase configuration $\theta : V \to \mathbb{R}$ is an equilibrium of the unweighted
homogeneous Kuramoto network $G$ if `PaperLib.SimpleGraph.kuramotoField G θ v = 0` for all
$v \in V$. -/
def IsKuramotoEquilibrium {V : Type*} [Fintype V] (G : SimpleGraph V) (θ : V → ℝ) : Prop :=
  ∀ v : V, kuramotoField G θ v = 0

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsWeightedKuramotoEquilibrium`. -/
lemma isWeightedKuramotoEquilibrium_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (θ : V → ℝ) :
    IsWeightedKuramotoEquilibrium G w θ = ∀ v : V, weightedKuramotoField G w θ v = 0 := by
  rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsKuramotoEquilibrium`. -/
lemma isKuramotoEquilibrium_def {V : Type*} [Fintype V] (G : SimpleGraph V) (θ : V → ℝ) :
    IsKuramotoEquilibrium G θ = ∀ v : V, kuramotoField G θ v = 0 := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsWeightedKuramotoEquilibrium` by coordinatewise
vanishing of the weighted Kuramoto vector field. -/
@[grind =]
theorem isWeightedKuramotoEquilibrium_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (θ : V → ℝ) :
    IsWeightedKuramotoEquilibrium G w θ ↔ ∀ v : V, weightedKuramotoField G w θ v = 0 :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsKuramotoEquilibrium` by coordinatewise vanishing of
the unweighted Kuramoto vector field. -/
@[grind =]
theorem isKuramotoEquilibrium_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (θ : V → ℝ) :
    IsKuramotoEquilibrium G θ ↔ ∀ v : V, kuramotoField G θ v = 0 :=
  Iff.rfl

/-- Specialization of `PaperLib.SimpleGraph.IsWeightedKuramotoEquilibrium` to unit weights. -/
theorem isWeightedKuramotoEquilibrium_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (θ : V → ℝ) :
    IsWeightedKuramotoEquilibrium G 1 θ ↔ IsKuramotoEquilibrium G θ :=
  Iff.rfl

/-- A phase configuration $\theta : V \to \mathbb{R}$ is in torus consensus if all pairwise phase
differences lie in $2\pi\mathbb{Z}$, i.e., $\forall u, v \in V,\ \exists k \in \mathbb{Z},\
\theta(u) - \theta(v) = 2\pi k$. -/
def IsKuramotoConsensus {V : Type*} (θ : V → ℝ) : Prop :=
  ∀ u v : V, ∃ k : ℤ, θ u - θ v = 2 * Real.pi * k

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsKuramotoConsensus`. -/
lemma isKuramotoConsensus_def {V : Type*} (θ : V → ℝ) :
    IsKuramotoConsensus θ = ∀ u v : V, ∃ k : ℤ, θ u - θ v = 2 * Real.pi * k := by
  rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsKuramotoConsensus`. -/
@[grind =]
theorem isKuramotoConsensus_iff {V : Type*} (θ : V → ℝ) :
    IsKuramotoConsensus θ ↔ ∀ u v : V, ∃ k : ℤ, θ u - θ v = 2 * Real.pi * k :=
  Iff.rfl

/-- Every constant phase configuration $v \mapsto c$ is in torus consensus. -/
theorem isKuramotoConsensus_const {V : Type*} (c : ℝ) :
    IsKuramotoConsensus (fun _ : V ↦ c) := fun _ _ ↦ ⟨0, by simp⟩

/-- Every phase configuration on a subsingleton vertex set is in torus consensus. -/
theorem isKuramotoConsensus_of_subsingleton {V : Type*} [Subsingleton V] (θ : V → ℝ) :
    IsKuramotoConsensus θ := fun u v ↦ ⟨0, by simp [Subsingleton.elim u v]⟩

/-- Any vertex set admitting a non-consensus phase configuration is nontrivial. -/
theorem nontrivial_of_not_isKuramotoConsensus {V : Type*} {θ : V → ℝ}
    (h : ¬ IsKuramotoConsensus θ) : Nontrivial V := by
  rw [← not_subsingleton_iff_nontrivial]
  exact fun hsub ↦ h (isKuramotoConsensus_of_subsingleton θ)

/-- Torus consensus holds if and only if $\cos(\theta_u - \theta_v) = 1$ for all $u, v \in V$. -/
theorem isKuramotoConsensus_iff_cos_eq_one {V : Type*} {θ : V → ℝ} :
    IsKuramotoConsensus θ ↔ ∀ u v : V, Real.cos (θ u - θ v) = 1 := by
  simp only [isKuramotoConsensus_iff, Real.cos_eq_one_iff]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ exists_congr fun k ↦ ?_
  constructor <;> intro h <;> linarith

/-- At any torus consensus configuration $\theta$, $\sin(\theta_u - \theta_v) = 0$ for all
$u, v \in V$. -/
theorem IsKuramotoConsensus.sin_sub_eq_zero {V : Type*} {θ : V → ℝ}
    (h : IsKuramotoConsensus θ) (u v : V) :
    Real.sin (θ u - θ v) = 0 := by
  obtain ⟨k, hk⟩ := h u v
  rw [show θ u - θ v = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; linarith, Real.sin_int_mul_pi]

/-- At any torus consensus configuration $\theta$, $\cos(\theta_u - \theta_v) = 1$ for all
$u, v \in V$. -/
theorem IsKuramotoConsensus.cos_sub_eq_one {V : Type*} {θ : V → ℝ}
    (h : IsKuramotoConsensus θ) (u v : V) :
    Real.cos (θ u - θ v) = 1 :=
  isKuramotoConsensus_iff_cos_eq_one.mp h u v

/-- Every torus consensus configuration is a weighted Kuramoto equilibrium for any graph $G$ and
weight function $w$. -/
theorem IsKuramotoConsensus.isWeightedKuramotoEquilibrium {V : Type*} [Fintype V]
    {θ : V → ℝ} (h : IsKuramotoConsensus θ) (G : SimpleGraph V) (w : V → V → ℝ) :
    IsWeightedKuramotoEquilibrium G w θ := by
  classical
  intro v; simp [weightedKuramotoField_apply, h.sin_sub_eq_zero]

/-- Every torus consensus configuration is an unweighted Kuramoto equilibrium for any graph $G$. -/
theorem IsKuramotoConsensus.isKuramotoEquilibrium {V : Type*} [Fintype V]
    {θ : V → ℝ} (h : IsKuramotoConsensus θ) (G : SimpleGraph V) :
    IsKuramotoEquilibrium G θ :=
  h.isWeightedKuramotoEquilibrium G 1

/-- Uniform phase translation preserves and reflects torus consensus. -/
theorem isKuramotoConsensus_add_const_iff {V : Type*} (θ : V → ℝ) (c : ℝ) :
    IsKuramotoConsensus (fun v ↦ θ v + c) ↔ IsKuramotoConsensus θ := by
  simp [isKuramotoConsensus_iff, add_sub_add_right_eq_sub]

/-- Single-phase characterization of torus consensus: $\theta$ is in torus consensus if and only if
there exist a reference phase $\varphi \in \mathbb{R}$ and an integer winding vector
$k : V \to \mathbb{Z}$ such that $\theta(v) = \varphi + 2\pi k(v)$ for all $v \in V$. -/
theorem isKuramotoConsensus_iff_exists_phase {V : Type*} {θ : V → ℝ} :
    IsKuramotoConsensus θ ↔ ∃ φ : ℝ, ∃ k : V → ℤ, ∀ v : V, θ v = φ + 2 * Real.pi * k v := by
  constructor
  · intro h
    by_cases hne : Nonempty V
    · obtain ⟨v₀⟩ := hne
      refine ⟨θ v₀, fun v ↦ Classical.choose (h v v₀), fun v ↦ ?_⟩
      linarith [Classical.choose_spec (h v v₀)]
    · have : IsEmpty V := not_nonempty_iff.mp hne
      exact ⟨0, fun _ ↦ 0, fun v ↦ IsEmpty.elim inferInstance v⟩
  · rintro ⟨φ, k, hθ⟩ u v
    exact ⟨k u - k v, by rw [hθ u, hθ v]; push_cast; ring⟩

end EquilibriaAndConsensus

/-! ### 4. Kuramoto Hessians, Variational Algebraic Connectivity, and Linear Stability -/

section HessianAndStability

variable {V : Type*} [Fintype V]

/-- The Hessian matrix $H_{G,w}(\theta) = \nabla^2 U_{G,w}(\theta) \in M_V(\mathbb{R})$ of the
weighted homogeneous Kuramoto potential at $\theta$, with off-diagonal entries
$-w(u, v) \cos(\theta_u - \theta_v)$ for $u \sim v$, diagonal entries
$\sum_{z \sim u} w(u, z) \cos(\theta_u - \theta_z)$, and $0$ elsewhere. -/
noncomputable def weightedKuramotoHessian (G : SimpleGraph V) (w : V → V → ℝ)
    (θ : V → ℝ) : _root_.Matrix V V ℝ := by
  classical
  exact _root_.Matrix.of fun u v ↦
    if u = v then
      ∑ z : V, if G.Adj u z then w u z * Real.cos (θ u - θ z) else 0
    else if G.Adj u v then
      -w u v * Real.cos (θ u - θ v)
    else
      0

/-- The Hessian matrix $H_G(\theta) = \nabla^2 U_G(\theta) \in M_V(\mathbb{R})$ of the unweighted
homogeneous Kuramoto potential at $\theta$. -/
noncomputable def kuramotoHessian (G : SimpleGraph V) (θ : V → ℝ) : _root_.Matrix V V ℝ :=
  weightedKuramotoHessian G 1 θ

/-- Definitional unfolding of `PaperLib.SimpleGraph.weightedKuramotoHessian`. -/
lemma weightedKuramotoHessian_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (θ : V → ℝ) :
    weightedKuramotoHessian G w θ =
      _root_.Matrix.of fun u v ↦
        if u = v then
          ∑ z : V, if G.Adj u z then w u z * Real.cos (θ u - θ z) else 0
        else if G.Adj u v then
          -w u v * Real.cos (θ u - θ v)
        else
          0 := by
  ext u v; unfold weightedKuramotoHessian; simp only [_root_.Matrix.of_apply]; split_ifs <;> congr!

/-- Definitional unfolding of `PaperLib.SimpleGraph.kuramotoHessian`. -/
lemma kuramotoHessian_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : V → ℝ) :
    kuramotoHessian G θ =
      _root_.Matrix.of fun u v ↦
        if u = v then
          ∑ z : V, if G.Adj u z then Real.cos (θ u - θ z) else 0
        else if G.Adj u v then
          -Real.cos (θ u - θ v)
        else
          0 := by
  ext u v; simp [kuramotoHessian, weightedKuramotoHessian_def]

@[simp, grind =]
theorem weightedKuramotoHessian_one (G : SimpleGraph V) (θ : V → ℝ) :
    weightedKuramotoHessian G 1 θ = kuramotoHessian G θ := by
  rfl

/-- Diagonal entry of `PaperLib.SimpleGraph.weightedKuramotoHessian`. -/
@[simp, grind =]
theorem weightedKuramotoHessian_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (θ : V → ℝ) (u : V) :
    weightedKuramotoHessian G w θ u u =
      ∑ z : V, if G.Adj u z then w u z * Real.cos (θ u - θ z) else 0 := by
  classical
  simp [weightedKuramotoHessian_def]

/-- Diagonal entry of `PaperLib.SimpleGraph.kuramotoHessian`. -/
@[simp, grind =]
theorem kuramotoHessian_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : V → ℝ) (u : V) :
    kuramotoHessian G θ u u =
      ∑ z : V, if G.Adj u z then Real.cos (θ u - θ z) else 0 := by
  classical
  simp [kuramotoHessian_def]

/-- Adjacent off-diagonal entry of `PaperLib.SimpleGraph.weightedKuramotoHessian`. -/
theorem weightedKuramotoHessian_offDiag_of_adj {G : SimpleGraph V} (w : V → V → ℝ)
    (θ : V → ℝ) {u v : V} (hadj : G.Adj u v) :
    weightedKuramotoHessian G w θ u v = -w u v * Real.cos (θ u - θ v) := by
  classical
  rw [weightedKuramotoHessian_def]; simp [G.ne_of_adj hadj, hadj]

/-- Adjacent off-diagonal entry of `PaperLib.SimpleGraph.kuramotoHessian`. -/
theorem kuramotoHessian_offDiag_of_adj {G : SimpleGraph V} (θ : V → ℝ) {u v : V}
    (hadj : G.Adj u v) :
    kuramotoHessian G θ u v = -Real.cos (θ u - θ v) := by
  simpa using weightedKuramotoHessian_offDiag_of_adj (G := G) 1 θ hadj

/-- Non-adjacent off-diagonal entry of `PaperLib.SimpleGraph.weightedKuramotoHessian`. -/
theorem weightedKuramotoHessian_offDiag_of_not_adj {G : SimpleGraph V} (w : V → V → ℝ)
    (θ : V → ℝ) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    weightedKuramotoHessian G w θ u v = 0 := by
  classical
  rw [weightedKuramotoHessian_def]; simp [hne, hnadj]

/-- Non-adjacent off-diagonal entry of `PaperLib.SimpleGraph.kuramotoHessian`. -/
theorem kuramotoHessian_offDiag_of_not_adj {G : SimpleGraph V} (θ : V → ℝ) {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    kuramotoHessian G θ u v = 0 :=
  weightedKuramotoHessian_offDiag_of_not_adj (G := G) 1 θ hne hnadj

/-- Under symmetric weights ($w(u, v) = w(v, u)$), `PaperLib.SimpleGraph.weightedKuramotoHessian`
is a symmetric matrix. -/
theorem isSymm_weightedKuramotoHessian (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v : V, w u v = w v u) (θ : V → ℝ) :
    (weightedKuramotoHessian G w θ).IsSymm := by
  ext u v
  simp only [_root_.Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · by_cases hadj : G.Adj u v
    · have hcos : Real.cos (θ v - θ u) = Real.cos (θ u - θ v) := by
        rw [← Real.cos_neg]; congr 1; ring
      rw [weightedKuramotoHessian_offDiag_of_adj w θ hadj.symm,
        weightedKuramotoHessian_offDiag_of_adj w θ hadj, hw v u, hcos]
    · rw [weightedKuramotoHessian_offDiag_of_not_adj w θ (Ne.symm huv) (fun h ↦ hadj h.symm),
        weightedKuramotoHessian_offDiag_of_not_adj w θ huv hadj]

/-- The unweighted Kuramoto Hessian `PaperLib.SimpleGraph.kuramotoHessian` is always symmetric. -/
theorem isSymm_kuramotoHessian (G : SimpleGraph V) (θ : V → ℝ) :
    (kuramotoHessian G θ).IsSymm :=
  isSymm_weightedKuramotoHessian G (fun _ _ ↦ rfl) θ

/-- Every row of `PaperLib.SimpleGraph.weightedKuramotoHessian` sums to zero:
$H_{G,w}(\theta)\mathbf{1} = 0$. -/
@[simp, grind =]
theorem weightedKuramotoHessian_mulVec_one (G : SimpleGraph V) (w : V → V → ℝ) (θ : V → ℝ) :
    weightedKuramotoHessian G w θ *ᵥ (fun _ ↦ 1) = 0 := by
  classical
  ext u
  simp only [Pi.zero_apply, _root_.Matrix.mulVec, dotProduct, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), weightedKuramotoHessian_diag]
  have hoff : ∑ v ∈ Finset.univ.erase u, weightedKuramotoHessian G w θ u v =
      -(∑ z : V, if G.Adj u z then w u z * Real.cos (θ u - θ z) else 0) := by
    rw [← Finset.sum_neg_distrib]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    simp only [G.loopless.irrefl u, ↓reduceIte, neg_zero, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    by_cases hadj : G.Adj u v
    · simp [weightedKuramotoHessian_offDiag_of_adj w θ hadj, hadj]
    · simp [weightedKuramotoHessian_offDiag_of_not_adj w θ hne hadj, hadj]
  rw [hoff, add_neg_cancel]

/-- Every row of `PaperLib.SimpleGraph.kuramotoHessian` sums to zero:
$H_G(\theta)\mathbf{1} = 0$. -/
@[simp, grind =]
theorem kuramotoHessian_mulVec_one (G : SimpleGraph V) (θ : V → ℝ) :
    kuramotoHessian G θ *ᵥ (fun _ ↦ 1) = 0 :=
  weightedKuramotoHessian_mulVec_one G 1 θ

/-- Edge-difference quadratic-form identity for `PaperLib.SimpleGraph.weightedKuramotoHessian`
under symmetric weights:
$x^\top H_{G,w}(\theta) x = \frac{1}{2} \sum_u \sum_{v \sim u} w(u, v) \cos(\theta_u - \theta_v)
(x_u - x_v)^2$. -/
theorem dotProduct_weightedKuramotoHessian_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ u v : V, w u v = w v u) (θ x : V → ℝ) :
    x ⬝ᵥ (weightedKuramotoHessian G w θ *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if G.Adj u v then w u v * Real.cos (θ u - θ v) * (x u - x v) ^ 2 else 0 := by
  have hrow : ∀ u : V, (weightedKuramotoHessian G w θ *ᵥ x) u =
      ∑ v : V, if G.Adj u v then w u v * Real.cos (θ u - θ v) * (x u - x v) else 0 := by
    classical
    intro u
    simp only [_root_.Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), weightedKuramotoHessian_diag,
      Finset.sum_mul]
    have hoff : ∑ v ∈ Finset.univ.erase u, weightedKuramotoHessian G w θ u v * x v =
        ∑ v : V, if G.Adj u v then -(w u v * Real.cos (θ u - θ v) * x v) else 0 := by
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp only [G.loopless.irrefl u, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      by_cases hadj : G.Adj u v
      · simp [weightedKuramotoHessian_offDiag_of_adj w θ hadj, hadj]
      · simp [weightedKuramotoHessian_offDiag_of_not_adj w θ hne hadj, hadj]
    rw [hoff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  have hquad1 : x ⬝ᵥ (weightedKuramotoHessian G w θ *ᵥ x) =
      ∑ u : V, ∑ v : V,
        if G.Adj u v then w u v * Real.cos (θ u - θ v) * (x u * (x u - x v)) else 0 := by
    simp only [dotProduct, hrow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  have hquad2 : x ⬝ᵥ (weightedKuramotoHessian G w θ *ᵥ x) =
      ∑ u : V, ∑ v : V,
        if G.Adj u v then w u v * Real.cos (θ u - θ v) * (-(x v * (x u - x v))) else 0 := by
    rw [hquad1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · have hcos : Real.cos (θ v - θ u) = Real.cos (θ u - θ v) := by
        rw [← Real.cos_neg]; congr 1; ring
      simp only [hadj, hadj.symm, ↓reduceIte]
      rw [hw v u, hcos]; ring
    · have hnadj : ¬ G.Adj v u := fun h ↦ hadj h.symm
      simp only [hadj, hnadj, ↓reduceIte]
  have hdouble : 2 * (x ⬝ᵥ (weightedKuramotoHessian G w θ *ᵥ x)) =
      ∑ u : V, ∑ v : V,
        if G.Adj u v then w u v * Real.cos (θ u - θ v) * (x u - x v) ^ 2 else 0 := by
    calc
      2 * (x ⬝ᵥ (weightedKuramotoHessian G w θ *ᵥ x))
          = (∑ u : V, ∑ v : V,
              if G.Adj u v then w u v * Real.cos (θ u - θ v) * (x u * (x u - x v)) else 0) +
            (∑ u : V, ∑ v : V,
              if G.Adj u v then w u v * Real.cos (θ u - θ v) * (-(x v * (x u - x v))) else 0) := by
              rw [two_mul]; exact congrArg₂ (· + ·) hquad1 hquad2
      _ = ∑ u : V, ∑ v : V,
            if G.Adj u v then w u v * Real.cos (θ u - θ v) * (x u - x v) ^ 2 else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> ring
  linarith

/-- Edge-difference quadratic-form identity for `PaperLib.SimpleGraph.kuramotoHessian`:
$x^\top H_G(\theta) x = \frac{1}{2} \sum_u \sum_{v \sim u} \cos(\theta_u - \theta_v)
(x_u - x_v)^2$. -/
theorem dotProduct_kuramotoHessian_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ x : V → ℝ) :
    x ⬝ᵥ (kuramotoHessian G θ *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if G.Adj u v then Real.cos (θ u - θ v) * (x u - x v) ^ 2 else 0 := by
  simpa using dotProduct_weightedKuramotoHessian_mulVec G (w := 1) (fun _ _ ↦ rfl) θ x

/-- At any torus consensus configuration $\theta$, the unweighted Kuramoto Hessian coincides with
the combinatorial Laplacian matrix `G.lapMatrix ℝ`. -/
theorem kuramotoHessian_eq_lapMatrix_of_isKuramotoConsensus [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : V → ℝ} (hθ : IsKuramotoConsensus θ) :
    kuramotoHessian G θ = G.lapMatrix ℝ := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [kuramotoHessian_diag, hθ.cos_sub_eq_one, _root_.SimpleGraph.lapMatrix,
      _root_.SimpleGraph.degMatrix, _root_.Matrix.sub_apply, _root_.Matrix.diagonal_apply_eq,
      _root_.SimpleGraph.adjMatrix_apply, G.loopless.irrefl u, ↓reduceIte, sub_zero]
    exact (G.degree_eq_sum_if_adj u).symm
  · by_cases hadj : G.Adj u v
    · rw [kuramotoHessian_offDiag_of_adj (G := G) θ hadj, hθ.cos_sub_eq_one u v]
      simp [_root_.SimpleGraph.lapMatrix, _root_.SimpleGraph.degMatrix,
        _root_.Matrix.diagonal_apply_ne _ huv, _root_.SimpleGraph.adjMatrix_apply, hadj]
    · rw [kuramotoHessian_offDiag_of_not_adj (G := G) θ huv hadj]
      simp [_root_.SimpleGraph.lapMatrix, _root_.SimpleGraph.degMatrix,
        _root_.Matrix.diagonal_apply_ne _ huv, _root_.SimpleGraph.adjMatrix_apply, hadj]

/-- Variational algebraic connectivity $a_{G,w}(\theta) = a(H_{G,w}(\theta))$ of the weighted
Kuramoto Hessian on $\mathbf{1}^\perp$. -/
noncomputable def weightedKuramotoAlgebraicConnectivity (G : SimpleGraph V)
    (w : V → V → ℝ) (θ : V → ℝ) : ℝ :=
  zeroSumRayleighInf (weightedKuramotoHessian G w θ)

/-- Variational algebraic connectivity $a_G(\theta) = a(H_G(\theta))$ of the unweighted Kuramoto
Hessian on $\mathbf{1}^\perp$. -/
noncomputable def kuramotoAlgebraicConnectivity (G : SimpleGraph V) (θ : V → ℝ) : ℝ :=
  zeroSumRayleighInf (kuramotoHessian G θ)

/-- Definitional unfolding of `PaperLib.SimpleGraph.weightedKuramotoAlgebraicConnectivity`. -/
lemma weightedKuramotoAlgebraicConnectivity_def (G : SimpleGraph V) (w : V → V → ℝ)
    (θ : V → ℝ) :
    weightedKuramotoAlgebraicConnectivity G w θ =
      zeroSumRayleighInf (weightedKuramotoHessian G w θ) := by
  rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.kuramotoAlgebraicConnectivity`. -/
lemma kuramotoAlgebraicConnectivity_def (G : SimpleGraph V) (θ : V → ℝ) :
    kuramotoAlgebraicConnectivity G θ = zeroSumRayleighInf (kuramotoHessian G θ) := by
  rfl

@[simp, grind =]
theorem weightedKuramotoAlgebraicConnectivity_one (G : SimpleGraph V) (θ : V → ℝ) :
    weightedKuramotoAlgebraicConnectivity G 1 θ = kuramotoAlgebraicConnectivity G θ := by
  rfl

/-- At any torus consensus configuration $\theta$, the Kuramoto algebraic connectivity
`PaperLib.SimpleGraph.kuramotoAlgebraicConnectivity G θ` equals the graph Laplacian algebraic
connectivity `G.algebraicConnectivity`. -/
theorem kuramotoAlgebraicConnectivity_eq_algebraicConnectivity_of_isKuramotoConsensus
    (G : SimpleGraph V) {θ : V → ℝ} (hθ : IsKuramotoConsensus θ) :
    kuramotoAlgebraicConnectivity G θ = G.algebraicConnectivity := by
  classical
  by_cases hsub : Subsingleton V
  · rw [kuramotoAlgebraicConnectivity_def, zeroSumRayleighInf_of_subsingleton,
      G.algebraicConnectivity_of_subsingleton]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    rw [kuramotoAlgebraicConnectivity_def,
      kuramotoHessian_eq_lapMatrix_of_isKuramotoConsensus G hθ,
      zeroSumRayleighInf_of_nontrivial, G.algebraicConnectivity_eq_sInf_lapMatrix]

/-- A phase configuration $\theta : V \to \mathbb{R}$ is linearly stable for the weighted
homogeneous Kuramoto network $(G, w)$ if $V$ is nontrivial, $\theta$ is a weighted Kuramoto
equilibrium, and `PaperLib.SimpleGraph.weightedKuramotoAlgebraicConnectivity G w θ > 0`. -/
def IsLinearlyStableWeightedKuramoto (G : SimpleGraph V) (w : V → V → ℝ) (θ : V → ℝ) : Prop :=
  Nontrivial V ∧ IsWeightedKuramotoEquilibrium G w θ ∧
    0 < weightedKuramotoAlgebraicConnectivity G w θ

/-- A phase configuration $\theta : V \to \mathbb{R}$ is linearly stable for the unweighted
homogeneous Kuramoto network $G$ if $V$ is nontrivial, $\theta$ is an unweighted Kuramoto
equilibrium, and `PaperLib.SimpleGraph.kuramotoAlgebraicConnectivity G θ > 0`. -/
def IsLinearlyStableKuramoto (G : SimpleGraph V) (θ : V → ℝ) : Prop :=
  Nontrivial V ∧ IsKuramotoEquilibrium G θ ∧ 0 < kuramotoAlgebraicConnectivity G θ

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsLinearlyStableWeightedKuramoto`. -/
lemma isLinearlyStableWeightedKuramoto_def (G : SimpleGraph V) (w : V → V → ℝ) (θ : V → ℝ) :
    IsLinearlyStableWeightedKuramoto G w θ =
      (Nontrivial V ∧ IsWeightedKuramotoEquilibrium G w θ ∧
        0 < weightedKuramotoAlgebraicConnectivity G w θ) := by
  rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsLinearlyStableKuramoto`. -/
lemma isLinearlyStableKuramoto_def (G : SimpleGraph V) (θ : V → ℝ) :
    IsLinearlyStableKuramoto G θ =
      (Nontrivial V ∧ IsKuramotoEquilibrium G θ ∧ 0 < kuramotoAlgebraicConnectivity G θ) := by
  rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsLinearlyStableWeightedKuramoto`. -/
@[grind =]
theorem isLinearlyStableWeightedKuramoto_iff (G : SimpleGraph V) (w : V → V → ℝ) (θ : V → ℝ) :
    IsLinearlyStableWeightedKuramoto G w θ ↔
      Nontrivial V ∧ IsWeightedKuramotoEquilibrium G w θ ∧
        0 < weightedKuramotoAlgebraicConnectivity G w θ :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsLinearlyStableKuramoto`. -/
@[grind =]
theorem isLinearlyStableKuramoto_iff (G : SimpleGraph V) (θ : V → ℝ) :
    IsLinearlyStableKuramoto G θ ↔
      Nontrivial V ∧ IsKuramotoEquilibrium G θ ∧ 0 < kuramotoAlgebraicConnectivity G θ :=
  Iff.rfl

/-- Specialization of `PaperLib.SimpleGraph.IsLinearlyStableWeightedKuramoto` to unit weights. -/
theorem isLinearlyStableWeightedKuramoto_one (G : SimpleGraph V) (θ : V → ℝ) :
    IsLinearlyStableWeightedKuramoto G 1 θ ↔ IsLinearlyStableKuramoto G θ :=
  Iff.rfl

end HessianAndStability

/-! ### 5. Strong Minimum-Degree Graph Density -/

section StrongDensity

variable {V : Type*} [Fintype V]

/-- The strong minimum-degree density $\mu(G)$ of a finite simple graph $G$ on vertex set $V$:
$\mu(G) = \delta(G) / (|V| - 1)$ when $|V| \ge 2$, and $0$ when $|V| \le 1$. -/
noncomputable def strongDensity (G : SimpleGraph V) : ℝ := by
  classical
  exact if Fintype.card V ≤ 1 then 0 else (G.minDegree : ℝ) / ((Fintype.card V : ℝ) - 1)

/-- Definitional unfolding of `PaperLib.SimpleGraph.strongDensity`. -/
lemma strongDensity_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    strongDensity G =
      if Fintype.card V ≤ 1 then 0 else (G.minDegree : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  unfold strongDensity
  congr!

/-- On any vertex set of cardinality at most $1$, `PaperLib.SimpleGraph.strongDensity` equals
$0$. -/
theorem strongDensity_of_card_le_one (G : SimpleGraph V) (h : Fintype.card V ≤ 1) :
    strongDensity G = 0 := by
  classical
  simp [strongDensity_def, h]

@[simp, grind =]
theorem strongDensity_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    strongDensity G = 0 :=
  strongDensity_of_card_le_one G (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)

/-- On any vertex set of cardinality at least $2$, `PaperLib.SimpleGraph.strongDensity` equals
`G.minDegree / (Fintype.card V - 1)`. -/
theorem strongDensity_eq_of_two_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 ≤ Fintype.card V) :
    strongDensity G = (G.minDegree : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hnot : ¬ Fintype.card V ≤ 1 := by omega
  simp [strongDensity_def, hnot]

/-- `PaperLib.SimpleGraph.strongDensity` is always nonnegative. -/
theorem strongDensity_nonneg (G : SimpleGraph V) : 0 ≤ strongDensity G := by
  classical
  rw [strongDensity_def]
  split_ifs with h
  · exact le_rfl
  · have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (show 2 ≤ Fintype.card V by omega)
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)

/-- `PaperLib.SimpleGraph.strongDensity` is always at most $1$. -/
theorem strongDensity_le_one (G : SimpleGraph V) : strongDensity G ≤ 1 := by
  classical
  rw [strongDensity_def]
  split_ifs with h
  · exact zero_le_one
  · have hcard2 : 2 ≤ Fintype.card V := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hlt : G.minDegree < Fintype.card V := G.minDegree_lt_card
    have hle_real : (G.minDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast (show G.minDegree ≤ Fintype.card V - 1 by omega)
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard2
    exact div_le_one_of_le₀ hle_real (by linarith)

/-- For any $d$-regular graph $G$ on at least $2$ vertices,
$\mu(G) = d / (|V| - 1)$. -/
theorem IsRegularOfDegree.strongDensity_eq {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (h : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V) :
    strongDensity G = (d : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin : G.minDegree = d := by
    apply _root_.SimpleGraph.IsRegularOfDegree.minDegree_eq (d := d)
    intro v
    rw [← _root_.SimpleGraph.ncard_neighborSet]
    exact (@_root_.SimpleGraph.ncard_neighborSet V G v (‹G.LocallyFinite› v)).trans (h v)
  rw [strongDensity_eq_of_two_le G hcard, hmin]

/-- For any $d$-regular graph $G$ on at least $2$ vertices, strong density coincides with the
ordinary edge density $|E(G)| / \binom{|V|}{2}$. -/
theorem IsRegularOfDegree.strongDensity_eq_edgeDensity {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V) :
    strongDensity G = (#G.edgeFinset : ℝ) / ((Fintype.card V).choose 2 : ℝ) := by
  rw [IsRegularOfDegree.strongDensity_eq h hcard]
  set n : ℕ := Fintype.card V
  have hsum : 2 * #G.edgeFinset = n * d := by
    rw [← G.sum_degrees_eq_twice_card_edges]; simp [h.degree_eq, n]
  have hsum_real : (2 : ℝ) * (#G.edgeFinset : ℝ) = (n : ℝ) * (d : ℝ) := by exact_mod_cast hsum
  have hchoose_nat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hchoose_real : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast]; exact_mod_cast hchoose_nat
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
    linarith
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by nlinarith
  rw [eq_div_iff hchoose_pos.ne', div_mul_eq_mul_div, div_eq_iff hn1_pos.ne']
  nlinarith

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.strongDensity`. -/
theorem Iso.strongDensity_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    strongDensity G = strongDensity H := by
  classical
  simp only [strongDensity_def, Fintype.card_congr e.toEquiv, e.minDegree_eq]

/-- The edgeless graph $\bot$ has strong density $0$. -/
@[simp, grind =]
theorem strongDensity_bot : strongDensity (⊥ : SimpleGraph V) = 0 := by
  classical
  simp [strongDensity_def]

/-- The complete graph $\top$ on at least $2$ vertices has strong density $1$. -/
theorem strongDensity_top (h : 2 ≤ Fintype.card V) : strongDensity (⊤ : SimpleGraph V) = 1 := by
  classical
  rw [strongDensity_eq_of_two_le (⊤ : SimpleGraph V) h, _root_.SimpleGraph.minDegree_top,
    Nat.cast_sub (by omega), Nat.cast_one, div_self]
  have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h
  linarith

end StrongDensity

end PaperLib.SimpleGraph
