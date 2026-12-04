/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Euclidean.TwoDistance.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Spectral Relative Bounds and the Larman–Rogers–Seidel Theorem

This module proves the spectral relative upper bound for finite two-distance sets in
finite-dimensional real inner product spaces, together with its equality-to-sphericity
characterization, its specialization to Larman–Rogers–Seidel distance ratios, and the
Larman–Rogers–Seidel theorem itself.

Let $E$ be a $d$-dimensional real inner product space and $X \subseteq E$ a finite set whose
pairwise squared distances belong to $\{a, b\}$ with $0 < a < b$. Setting $\gamma = (a+b)/(b-a)$,
the symmetric Seidel-type matrix $B_{ij} = \gamma - \frac{2}{b-a} \Vert x_i - x_j \Vert^2$ has
diagonal entries $\gamma$, off-diagonal entries $\pm 1$, and at most $d + 1$ positive eigenvalues.
Applying Cauchy–Schwarz to the positive eigenvalues yields the relative bound
$|X| \le \frac{(d+1)(\gamma^2 - 1)}{\gamma^2 - d - 1}$ whenever $\gamma^2 > d + 1$, and equality
forces $B$ to be positive semidefinite of rank $d + 1$, whence $X$ has full affine dimension $d$
and lies on a sphere in its affine hull.

When $|X| > 2d + 3$, the short-distance adjacency matrix $A$ has eigenvalue $-b/(b-a)$ of
multiplicity at least $|X| - d - 2$. Analyzing the minimal polynomial of $-b/(b-a)$ over
$\mathbb{Q}$ together with the relative bound forces $a / b = (\kappa - 1) / \kappa$ for an
integer $\kappa \ge 2$ satisfying $(2\kappa - 1)^2 \le 2d$.

## Main declarations

* `Set.ncard_mul_le_of_sq_dist_mem_and_spherical_of_eq`: Division-free spectral relative bound
  and full affine dimension / sphericity characterization at equality.
* `Set.ncard_le_of_sq_dist_mem_and_spherical_of_eq`: Fraction form of the spectral relative bound
  and equality characterization.
* `Set.ncard_mul_le_of_sq_dist_mem_lrs_ratio`: Specialization of the relative bound and equality
  characterization to distance ratios $\sqrt{\kappa - 1} : \sqrt{\kappa}$.
* `le_floor_one_add_sqrt_two_mul_div_two_iff`: Equivalence between
  $\kappa \le \lfloor (1 + \sqrt{2d}) / 2 \rfloor$ and $(2\kappa - 1)^2 \le 2d$.
* `Set.larman_rogers_seidel`: The Larman–Rogers–Seidel theorem for finite two-distance sets of
  cardinality strictly exceeding $2d + 3$.
* `exists_twoDistance_relativeBound_eq`: Nontrivial concrete witness in
  `EuclideanSpace ℝ (Fin 4)` attaining equality in the spectral relative bound via $J(5, 2)$.
* `exists_twoDistance_larman_rogers_seidel_witness`: Nontrivial concrete witness in
  `EuclideanSpace ℝ (Fin 6)` satisfying $|X| > 2d + 3$ via $J(7, 2)$.
-/

open scoped InnerProductSpace

section SpectralHelpers

private lemma trace_sq_eq_sum_eigenvalues_sq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) :
    (M * M).trace = ∑ k : Fin N, hM.eigenvalues k ^ 2 := by
  have hspec := hM.spectral_theorem
  have hsq : M * M =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℝ) hM.eigenvectorUnitary
        (Matrix.diagonal fun k ↦ hM.eigenvalues k ^ 2) := by
    conv_lhs => rw [hspec]
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i j
    simp [sq]
  rw [hsq, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]

private lemma inner_toEuclideanLin_eq_sum_eigenvalues {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (z : EuclideanSpace ℝ (Fin N)) :
    ⟪z, Matrix.toEuclideanLin M z⟫_ℝ =
      ∑ k : Fin N, hM.eigenvalues k * (hM.eigenvectorBasis.repr z k) ^ 2 := by
  set u := hM.eigenvectorBasis
  have hz : z = ∑ k : Fin N, u.repr z k • u k := (u.sum_repr z).symm
  have hMu : ∀ k : Fin N, Matrix.toEuclideanLin M (u k) = hM.eigenvalues k • u k := by
    intro k
    apply PiLp.ext
    intro i
    have hmul := congr_fun (hM.mulVec_eigenvectorBasis k) i
    simpa [Matrix.toLpLin_apply, u] using hmul
  have hMz : Matrix.toEuclideanLin M z = ∑ k : Fin N, (hM.eigenvalues k * u.repr z k) • u k := by
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hMu k, smul_smul, mul_comm]
  rw [hMz, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, real_inner_comm, ← OrthonormalBasis.repr_apply_apply u z k]
  ring

private lemma matrix_apply_eq_sum_eigenvalues {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (i j : Fin N) :
    M i j =
      ∑ k : Fin N, hM.eigenvalues k * (hM.eigenvectorBasis k i * hM.eigenvectorBasis k j) := by
  have hspec := hM.spectral_theorem
  have hij := congr_fun (congr_fun hspec i) j
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at hij
  rw [hij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.star_apply, RCLike.star_def, conj_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq]
  ring

private lemma sq_eq_smul_one_of_eigenvalues_sq_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : ∀ k : Fin N, hM.eigenvalues k ^ 2 = c) :
    M * M = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have hspec := hM.spectral_theorem
  conv_lhs => rw [hspec]
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal (fun k ↦ (RCLike.ofReal ∘ hM.eigenvalues) k *
      (RCLike.ofReal ∘ hM.eigenvalues) k) = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [sq] using hc i
    · simp [hij]
  rw [hdiag, map_smul, map_one]

end SpectralHelpers

section IsometricTransfer

private lemma finrank_vectorSpan_eq_and_spherical_of_sq_dist_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {N : ℕ} (hN : 0 < N) (x : Fin N → E) (y : Fin N → F)
    (hdist : ∀ i j : Fin N, ‖x i - x j‖ ^ 2 = ‖y i - y j‖ ^ 2)
    {r : ℝ} (hy_norm : ∀ i : Fin N, ‖y i‖ ^ 2 = r) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range x)) =
      Module.finrank ℝ (vectorSpan ℝ (Set.range y)) ∧
    ∃ c ∈ affineSpan ℝ (Set.range x), ∃ t : ℝ, ∀ i : Fin N, ‖x i - c‖ ^ 2 = t := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hinner : ∀ i j : Fin N, ⟪x i - x i₀, x j - x i₀⟫_ℝ = ⟪y i - y i₀, y j - y i₀⟫_ℝ := by
    intro i j
    have hx := norm_sub_sq_real (x i - x i₀) (x j - x i₀)
    have hy := norm_sub_sq_real (y i - y i₀) (y j - y i₀)
    have hsubx : (x i - x i₀) - (x j - x i₀) = x i - x j := by abel
    have hsuby : (y i - y i₀) - (y j - y i₀) = y i - y j := by abel
    rw [hsubx] at hx
    rw [hsuby] at hy
    have h1 := hdist i i₀
    have h2 := hdist j i₀
    have h3 := hdist i j
    linarith
  let Fx : (Fin N → ℝ) →ₗ[ℝ] E :=
    { toFun := fun w ↦ ∑ i : Fin N, w i • (x i - x i₀)
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.smul_sum, mul_smul] }
  let Fy : (Fin N → ℝ) →ₗ[ℝ] F :=
    { toFun := fun w ↦ ∑ i : Fin N, w i • (y i - y i₀)
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.smul_sum, mul_smul] }
  have hnorm_eq : ∀ w : Fin N → ℝ, ‖Fx w‖ ^ 2 = ‖Fy w‖ ^ 2 := by
    intro w
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [Fx, Fy, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ congr_arg (w i * ·) ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinner j i]
  have hker : LinearMap.ker Fx = LinearMap.ker Fy := by
    ext w
    simp only [LinearMap.mem_ker]
    constructor <;> intro hw
    · have h0 : ‖Fy w‖ ^ 2 = 0 := by rw [← hnorm_eq w, hw, norm_zero, zero_pow two_ne_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · have h0 : ‖Fx w‖ ^ 2 = 0 := by rw [hnorm_eq w, hw, norm_zero, zero_pow two_ne_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hrange_x : LinearMap.range Fx = vectorSpan ℝ (Set.range x) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self i₀)]
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      change ∑ i : Fin N, w i • (x i - x i₀) ∈ _
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨x i, Set.mem_range_self i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp [Fx]
  have hrange_y : LinearMap.range Fy = vectorSpan ℝ (Set.range y) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self i₀)]
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      change ∑ i : Fin N, w i • (y i - y i₀) ∈ _
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨y i, Set.mem_range_self i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp [Fy]
  have hfinrank : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) =
      Module.finrank ℝ (vectorSpan ℝ (Set.range y)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Fx
    have h2 := LinearMap.finrank_range_add_finrank_ker Fy
    rw [hrange_x, hker] at h1
    rw [hrange_y] at h2
    omega
  refine ⟨hfinrank, ?_⟩
  let Vy := vectorSpan ℝ (Set.range y)
  let cy : F := y i₀ - Vy.starProjection (y i₀)
  have hcy_sub_mem : cy - y i₀ ∈ LinearMap.range Fy := by
    rw [hrange_y]
    have hneg : cy - y i₀ = -(Vy.starProjection (y i₀)) := by simp [cy]
    rw [hneg]
    exact Submodule.neg_mem Vy (Submodule.starProjection_apply_mem Vy (y i₀))
  obtain ⟨w, hw⟩ := hcy_sub_mem
  let cx : E := x i₀ + Fx w
  have hcx_mem : cx ∈ affineSpan ℝ (Set.range x) := by
    have hdir : Fx w ∈ (affineSpan ℝ (Set.range x)).direction := by
      rw [direction_affineSpan, ← hrange_x]
      exact LinearMap.mem_range_self Fx w
    simpa [cx, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ (Set.mem_range_self i₀))
  refine ⟨cx, hcx_mem, r - ‖cy‖ ^ 2, fun j ↦ ?_⟩
  have hxj : x j - cx = Fx (Pi.single j 1 - w) := by
    rw [map_sub]
    have hsingle : Fx (Pi.single j 1) = x j - x i₀ := by simp [Fx]
    rw [hsingle]
    simp [cx]
    abel
  have hyj : y j - cy = Fy (Pi.single j 1 - w) := by
    rw [map_sub]
    have hsingle : Fy (Pi.single j 1) = y j - y i₀ := by simp [Fy]
    rw [hsingle, hw]
    abel
  rw [hxj, hnorm_eq, ← hyj]
  have hcy_orth : ⟪y j - cy, cy⟫_ℝ = 0 := by
    have hmem_dir : y j - cy ∈ Vy := by
      have hdecomp : y j - cy = (y j - y i₀) + Vy.starProjection (y i₀) := by
        simp [cy]
        abel
      rw [hdecomp]
      exact Submodule.add_mem Vy
        (vsub_mem_vectorSpan ℝ (Set.mem_range_self j) (Set.mem_range_self i₀))
        (Submodule.starProjection_apply_mem Vy (y i₀))
    have hmem_orth : cy ∈ Vyᗮ := Submodule.sub_starProjection_mem_orthogonal (y i₀)
    exact Submodule.inner_right_of_mem_orthogonal hmem_dir hmem_orth
  have hpyth := norm_add_sq_real (y j - cy) cy
  rw [sub_add_cancel, hcy_orth, mul_zero, add_zero, hy_norm j] at hpyth
  linarith

end IsometricTransfer

section RelativeBoundCore

/-- Auxiliary Seidel-type matrix $B_{ij} = \gamma - \frac{2}{b-a} \Vert x_i - x_j \Vert^2$. -/
private noncomputable def seidelDistMatrix
    {E : Type*} [NormedAddCommGroup E] {N : ℕ} (x : Fin N → E) (a b : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (a + b) / (b - a) - (2 / (b - a)) * ‖x i - x j‖ ^ 2

private lemma seidelDistMatrix_isHermitian
    {E : Type*} [NormedAddCommGroup E] {N : ℕ} (x : Fin N → E) (a b : ℝ) :
    (seidelDistMatrix x a b).IsHermitian := by
  ext i j
  simp [seidelDistMatrix, Matrix.conjTranspose_apply, norm_sub_rev]

private lemma seidelDistMatrix_pos_eig_card_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (x : Fin N → E) {a b : ℝ} :
    let hB := seidelDistMatrix_isHermitian x a b
    (Finset.univ.filter fun k : Fin N ↦ 0 < hB.eigenvalues k).card ≤ Module.finrank ℝ E + 1 := by
  classical
  dsimp only
  set B := seidelDistMatrix x a b
  set hB := seidelDistMatrix_isHermitian x a b
  set d := Module.finrank ℝ E
  set γ := (a + b) / (b - a)
  let Φ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] E × ℝ :=
    { toFun := fun z ↦ (∑ i : Fin N, z i • x i, ∑ i : Fin N, z i)
      map_add' := fun u v ↦ by ext <;> simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext
        · simp [Finset.smul_sum, mul_smul]
        · simp [Finset.mul_sum] }
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.ker Φ
  have hK_dim : N ≤ (d + 1) + Module.finrank ℝ K := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [finrank_euclideanSpace_fin] at hrn
    have hker_eq : Module.finrank ℝ (LinearMap.ker Φ) = Module.finrank ℝ K := rfl
    have hrange_le : Module.finrank ℝ (LinearMap.range Φ) ≤ d + 1 := by
      calc
        Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (E × ℝ) := Submodule.finrank_le _
        _ = d + 1 := by simp [d]
    omega
  have hK_quad : ∀ z ∈ K, ⟪z, Matrix.toEuclideanLin B z⟫_ℝ = 0 := by
    intro z hz
    have hz_vec : ∑ i : Fin N, z i • x i = 0 := congr_arg Prod.fst (LinearMap.mem_ker.mp hz)
    have hz_sum : ∑ i : Fin N, z i = 0 := congr_arg Prod.snd (LinearMap.mem_ker.mp hz)
    have hinner_B : ⟪z, Matrix.toEuclideanLin B z⟫_ℝ =
        ∑ i : Fin N, ∑ j : Fin N, z i * (B i j * z j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, Finset.mul_sum]
    rw [hinner_B]
    have hexpand : ∀ i j : Fin N,
        z i * (B i j * z j) =
          γ * (z i * z j)
          - (2 / (b - a)) * ((z i * ‖x i‖ ^ 2) * z j)
          - (2 / (b - a)) * (z i * (z j * ‖x j‖ ^ 2))
          + (4 / (b - a)) * ⟪z i • x i, z j • x j⟫_ℝ := fun i j ↦ by
      simp only [B, seidelDistMatrix, Matrix.of_apply, norm_sub_sq_real, inner_smul_left,
        inner_smul_right, conj_trivial, γ]
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ i : Fin N, z i * ∑ j : Fin N, z j = 0 := by simp [hz_sum]
    have h2 : ∑ i : Fin N, z i * ‖x i‖ ^ 2 * ∑ j : Fin N, z j = 0 := by simp [hz_sum]
    have h3 : ∑ i : Fin N, z i * ∑ j : Fin N, z j * ‖x j‖ ^ 2 = 0 := by
      rw [← Finset.sum_mul, hz_sum, zero_mul]
    have h4 : ∑ i : Fin N, ∑ j : Fin N, ⟪z i • x i, z j • x j⟫_ℝ = 0 := by
      simp_rw [← inner_sum, ← sum_inner, hz_vec, inner_zero_left]
    rw [h1, h2, h3, h4]
    ring
  set μ := hB.eigenvalues
  set u := hB.eigenvectorBasis
  let P : Finset (Fin N) := Finset.univ.filter fun k ↦ 0 < μ k
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (u '' (P : Set (Fin N)))
  have hS_dim : Module.finrank ℝ S = P.card := by
    have hli : LinearIndependent ℝ (fun k : P ↦ u k) :=
      u.toBasis.linearIndependent.comp (Subtype.val : P → Fin N) Subtype.val_injective
    have hspan : Set.range (fun k : P ↦ u k) = u '' (P : Set (Fin N)) := by ext v; simp
    rw [show S = Submodule.span ℝ (Set.range fun k : P ↦ u k) by rw [hspan],
      finrank_span_eq_card hli, Fintype.card_coe]
  have hSK_inf : S ⊓ K = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hrepr_zero : ∀ k : Fin N, k ∉ P → u.repr z k = 0 := by
      intro k hk
      have huk_orth : u k ∈ Sᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        refine Submodule.span_induction ?_ (inner_zero_left _)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
        rintro _ ⟨j, hj, rfl⟩
        exact u.orthonormal.2 fun h ↦ hk (h ▸ hj)
      rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
      exact (Submodule.mem_orthogonal S (u k)).mp huk_orth z hz.1
    have hquad := hK_quad z hz.2
    rw [inner_toEuclideanLin_eq_sum_eigenvalues hB z] at hquad
    have hsum_P : ∑ k ∈ P, μ k * (u.repr z k) ^ 2 = 0 := by
      rw [← hquad]
      refine Finset.sum_subset (Finset.subset_univ P) fun k _ hk ↦ ?_
      rw [hrepr_zero k hk, zero_pow two_ne_zero, mul_zero]
    have hrepr_P : ∀ k ∈ P, u.repr z k = 0 := by
      intro k hk
      have hnonneg : ∀ j ∈ P, 0 ≤ μ j * (u.repr z j) ^ 2 := fun j hj ↦
        mul_nonneg (le_of_lt (Finset.mem_filter.mp hj).2) (sq_nonneg _)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_P k hk
      exact sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hterm).resolve_left (Finset.mem_filter.mp hk).2.ne')
    apply u.repr.injective
    ext k
    by_cases hk : k ∈ P
    · simpa using hrepr_P k hk
    · simpa using hrepr_zero k hk
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S K
  rw [hS_dim, hSK_inf, finrank_bot, add_zero] at hsup
  have hleN : Module.finrank ℝ ↥(S ⊔ K) ≤ N := by
    calc
      Module.finrank ℝ ↥(S ⊔ K) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) :=
        Submodule.finrank_le _
      _ = N := finrank_euclideanSpace_fin
  change P.card ≤ d + 1
  omega

private lemma seidelDistMatrix_eq_forces_full_dim_and_spherical
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (hN : 0 < N) (x : Fin N → E) {a b : ℝ} (hab : a < b)
    (hp_eq : (Finset.univ.filter fun k : Fin N ↦
        0 < (seidelDistMatrix_isHermitian x a b).eigenvalues k).card = Module.finrank ℝ E + 1)
    (hcompl_zero : ∀ k : Fin N,
      k ∉ (Finset.univ.filter fun j : Fin N ↦
        0 < (seidelDistMatrix_isHermitian x a b).eigenvalues j) →
      (seidelDistMatrix_isHermitian x a b).eigenvalues k = 0) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range x)) = Module.finrank ℝ E ∧
    ∃ c ∈ affineSpan ℝ (Set.range x), ∃ t : ℝ, ∀ i : Fin N, ‖x i - c‖ ^ 2 = t := by
  classical
  set B := seidelDistMatrix x a b
  set hB := seidelDistMatrix_isHermitian x a b
  set d := Module.finrank ℝ E
  set γ := (a + b) / (b - a)
  set μ := hB.eigenvalues
  set u := hB.eigenvectorBasis
  let P : Finset (Fin N) := Finset.univ.filter fun k ↦ 0 < μ k
  have hba : 0 < b - a := sub_pos.mpr hab
  have hB_diag : ∀ i : Fin N, B i i = γ := fun i ↦ by simp [B, seidelDistMatrix, γ]
  let eP : Fin (d + 1) ≃ P :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hp_eq])).symm
  let v : Fin N → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦
    WithLp.toLp 2 fun r : Fin (d + 1) ↦ Real.sqrt (μ (eP r)) * u (eP r) i
  have hv_gram : ∀ i j : Fin N, ⟪v i, v j⟫_ℝ = B i j := by
    intro i j
    change ⟪v i, v j⟫_ℝ = seidelDistMatrix x a b i j
    rw [matrix_apply_eq_sum_eigenvalues hB i j]
    have hinner_v : ⟪v i, v j⟫_ℝ =
        ∑ r : Fin (d + 1), μ (eP r) * (u (eP r) i * u (eP r) j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hμ_nonneg : 0 ≤ μ (eP r) := le_of_lt (Finset.mem_filter.mp (eP r).2).2
      simp only [v, RCLike.inner_apply, conj_trivial]
      calc
        Real.sqrt (μ (eP r)) * u (eP r) j * (Real.sqrt (μ (eP r)) * u (eP r) i)
          = (Real.sqrt (μ (eP r)) * Real.sqrt (μ (eP r))) * (u (eP r) i * u (eP r) j) := by ring
        _ = μ (eP r) * (u (eP r) i * u (eP r) j) := by rw [Real.mul_self_sqrt hμ_nonneg]
    rw [hinner_v]
    calc
      ∑ r : Fin (d + 1), μ (eP r) * (u (eP r) i * u (eP r) j)
        = ∑ k : P, μ k * (u k i * u k j) :=
          Fintype.sum_equiv eP _ (fun k : P ↦ μ k * (u k i * u k j)) fun _ ↦ rfl
      _ = ∑ k ∈ P, μ k * (u k i * u k j) := by
          simpa using (Finset.sum_coe_sort P fun k ↦ μ k * (u k i * u k j))
      _ = ∑ k : Fin N, μ k * (u k i * u k j) := by
          refine Finset.sum_subset (Finset.subset_univ P) fun k _ hk ↦ ?_
          rw [hcompl_zero k hk, zero_mul]
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    have hw_zero : ∀ i : Fin N, ⟪v i, w⟫_ℝ = 0 := fun i ↦
      (Submodule.mem_orthogonal _ w).mp hw (v i) (Submodule.subset_span (Set.mem_range_self i))
    have hlin : ∑ r : Fin (d + 1), (w r * Real.sqrt (μ (eP r))) • u (eP r) = 0 := by
      apply PiLp.ext
      intro i
      have hi := hw_zero i
      rw [PiLp.inner_apply] at hi
      simp only [v, RCLike.inner_apply, conj_trivial, PiLp.zero_apply] at hi ⊢
      have hlhs : (∑ r : Fin (d + 1), (w r * Real.sqrt (μ (eP r))) • u (eP r)) i =
          ∑ r : Fin (d + 1), w r * (Real.sqrt (μ (eP r)) * u (eP r) i) := by
        simp [mul_assoc]
      rw [hlhs]
      exact hi
    have hli : LinearIndependent ℝ (fun r : Fin (d + 1) ↦ u (eP r)) :=
      u.toBasis.linearIndependent.comp (fun r : Fin (d + 1) ↦ (eP r : Fin N))
        (Subtype.val_injective.comp eP.injective)
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun r ↦ w r * Real.sqrt (μ (eP r))) hlin
    apply PiLp.ext
    intro r
    have hsqrt_pos : 0 < Real.sqrt (μ (eP r)) :=
      Real.sqrt_pos.mpr (Finset.mem_filter.mp (eP r).2).2
    exact (mul_eq_zero.mp (hcoeff r)).resolve_right hsqrt_pos.ne'
  set s : ℝ := Real.sqrt (b - a) / 2
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr hba) two_pos
  have hs_sq : s ^ 2 = (b - a) / 4 := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt hba.le]
    norm_num
  let y : Fin N → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ s • v i
  have hy_norm : ∀ i : Fin N, ‖y i‖ ^ 2 = s ^ 2 * γ := fun i ↦ by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, ← real_inner_self_eq_norm_sq,
      hv_gram i i, hB_diag i]
  have hy_dist : ∀ i j : Fin N, ‖x i - x j‖ ^ 2 = ‖y i - y j‖ ^ 2 := by
    intro i j
    have hv_dist : ‖v i - v j‖ ^ 2 = (4 / (b - a)) * ‖x i - x j‖ ^ 2 := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hv_gram i i, hv_gram i j, hv_gram j j, hB_diag i, hB_diag j]
      simp only [B, seidelDistMatrix, Matrix.of_apply, γ]
      ring
    have hy_sub : y i - y j = s • (v i - v j) := (smul_sub s (v i) (v j)).symm
    rw [hy_sub, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, hs_sq, hv_dist]
    field_simp [hba.ne']
  obtain ⟨hfinrank_eq, hsph⟩ :=
    finrank_vectorSpan_eq_and_spherical_of_sq_dist_eq hN x y hy_dist hy_norm
  have hy_span : Submodule.span ℝ (Set.range y) = ⊤ := by
    rw [eq_top_iff, ← hv_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hvi : v i = s⁻¹ • y i := by simp [y, inv_smul_smul₀ hs_pos.ne']
    rw [hvi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let i₀ : Fin N := ⟨0, hN⟩
  let Vy : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := vectorSpan ℝ (Set.range y)
  let Ly : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := Submodule.span ℝ {y i₀}
  have htop_le : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) ≤ Vy ⊔ Ly := by
    rw [← hy_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hyi : y i = (y i - y i₀) + y i₀ := by abel
    rw [hyi]
    exact Submodule.add_mem_sup
      (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self i₀))
      (Submodule.subset_span (Set.mem_singleton _))
  have hd_le : d ≤ Module.finrank ℝ Vy := by
    have h1 : d + 1 = Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := by
      rw [finrank_top, finrank_euclideanSpace_fin]
    have h2 : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) ≤
        Module.finrank ℝ ↥(Vy ⊔ Ly) :=
      Submodule.finrank_mono htop_le
    have h3 : Module.finrank ℝ ↥(Vy ⊔ Ly) ≤ Module.finrank ℝ Vy + Module.finrank ℝ Ly := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq Vy Ly
      omega
    have h4 : Module.finrank ℝ Ly ≤ 1 := by
      simpa [Ly] using finrank_span_le_card ({y i₀} : Set (EuclideanSpace ℝ (Fin (d + 1))))
    omega
  have hVy_eq : Module.finrank ℝ Vy = Module.finrank ℝ (vectorSpan ℝ (Set.range y)) := rfl
  have hd_ge : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) ≤ d := Submodule.finrank_le _
  exact ⟨by omega, hsph⟩

private lemma relativeBound_core
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (hN : 0 < N) (x : Fin N → E)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : ∀ i j : Fin N, i ≠ j → ‖x i - x j‖ ^ 2 = a ∨ ‖x i - x j‖ ^ 2 = b) :
    let γ := (a + b) / (b - a)
    let d := Module.finrank ℝ E
    (N : ℝ) * (γ ^ 2 - (d : ℝ) - 1) ≤ ((d : ℝ) + 1) * (γ ^ 2 - 1) ∧
    ((N : ℝ) * (γ ^ 2 - (d : ℝ) - 1) = ((d : ℝ) + 1) * (γ ^ 2 - 1) →
      Module.finrank ℝ (vectorSpan ℝ (Set.range x)) = d ∧
      ∃ c ∈ affineSpan ℝ (Set.range x), ∃ t : ℝ, ∀ i : Fin N, ‖x i - c‖ ^ 2 = t) := by
  classical
  dsimp only
  set γ : ℝ := (a + b) / (b - a)
  set d : ℕ := Module.finrank ℝ E
  set B := seidelDistMatrix x a b
  set hB := seidelDistMatrix_isHermitian x a b
  set μ := hB.eigenvalues
  have hba : 0 < b - a := sub_pos.mpr hab
  have hγ_pos : 0 < γ := div_pos (by linarith) hba
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hB_diag : ∀ i : Fin N, B i i = γ := fun i ↦ by simp [B, seidelDistMatrix, γ]
  have hB_off_sq : ∀ i j : Fin N, i ≠ j → B i j ^ 2 = 1 := by
    intro i j hij
    rcases hx i j hij with h | h
    · have hval : B i j = 1 := by
        simp only [B, seidelDistMatrix, Matrix.of_apply, h]
        field_simp [hba.ne']
        ring
      rw [hval, one_pow]
    · have hval : B i j = -1 := by
        simp only [B, seidelDistMatrix, Matrix.of_apply, h]
        field_simp [hba.ne']
        ring
      rw [hval]
      norm_num
  have hB_trace : B.trace = (N : ℝ) * γ := by simp [Matrix.trace, hB_diag]
  have hB_sq_trace : (B * B).trace = (N : ℝ) * (γ ^ 2 + (N : ℝ) - 1) := by
    have hrow : ∀ i : Fin N, ∑ j : Fin N, B i j * B j i = γ ^ 2 + (N : ℝ) - 1 := by
      intro i
      have hsym : ∀ j : Fin N, B i j * B j i = B i j ^ 2 := fun j ↦ by
        have hji : B j i = B i j := by
          simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB i) j
        rw [hji, sq]
      simp_rw [hsym]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hB_diag i]
      have herase : ∑ j ∈ Finset.univ.erase i, B i j ^ 2 = ((N - 1 : ℕ) : ℝ) := by
        calc
          ∑ j ∈ Finset.univ.erase i, B i j ^ 2
            = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
              Finset.sum_congr rfl fun j hj ↦ hB_off_sq i j (Finset.ne_of_mem_erase hj).symm
          _ = ((Finset.univ.erase i).card : ℝ) := by simp
          _ = ((N - 1 : ℕ) : ℝ) := by simp [Finset.card_erase_of_mem]
      rw [herase, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
      ring
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hrow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let P : Finset (Fin N) := Finset.univ.filter fun k ↦ 0 < μ k
  have hp_le : P.card ≤ d + 1 := seidelDistMatrix_pos_eig_card_le x
  have hsum_all : ∑ k : Fin N, μ k = (N : ℝ) * γ := by
    have htr := hB.trace_eq_sum_eigenvalues
    rw [hB_trace] at htr
    exact htr.symm
  have hsum_sq_all : ∑ k : Fin N, μ k ^ 2 = (N : ℝ) * (γ ^ 2 + (N : ℝ) - 1) := by
    rw [← trace_sq_eq_sum_eigenvalues_sq hB, hB_sq_trace]
  have hsum_le_P : (N : ℝ) * γ ≤ ∑ k ∈ P, μ k := by
    rw [← hsum_all, ← Finset.sum_add_sum_compl P μ]
    have hcompl : ∑ k ∈ Pᶜ, μ k ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ by
        have hk' : k ∉ P := Finset.mem_compl.mp hk
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk'
        exact hk'
    linarith
  have hstep1 : ((N : ℝ) * γ) ^ 2 ≤ (∑ k ∈ P, μ k) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hN_pos.le hγ_pos.le) hsum_le_P 2
  have hstep2 : (∑ k ∈ P, μ k) ^ 2 ≤ (P.card : ℝ) * ∑ k ∈ P, μ k ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hstep3 : (P.card : ℝ) * ∑ k ∈ P, μ k ^ 2 ≤ ((d : ℝ) + 1) * ∑ k ∈ P, μ k ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact_mod_cast hp_le
  have hstep4 : ((d : ℝ) + 1) * ∑ k ∈ P, μ k ^ 2 ≤ ((d : ℝ) + 1) * ∑ k : Fin N, μ k ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hchain : ((N : ℝ) * γ) ^ 2 ≤ ((d : ℝ) + 1) * ((N : ℝ) * (γ ^ 2 + (N : ℝ) - 1)) := by
    calc
      ((N : ℝ) * γ) ^ 2 ≤ (∑ k ∈ P, μ k) ^ 2 := hstep1
      _ ≤ (P.card : ℝ) * ∑ k ∈ P, μ k ^ 2 := hstep2
      _ ≤ ((d : ℝ) + 1) * ∑ k ∈ P, μ k ^ 2 := hstep3
      _ ≤ ((d : ℝ) + 1) * ∑ k : Fin N, μ k ^ 2 := hstep4
      _ = ((d : ℝ) + 1) * ((N : ℝ) * (γ ^ 2 + (N : ℝ) - 1)) := by rw [hsum_sq_all]
  refine ⟨by nlinarith, fun heq ↦ ?_⟩
  have hchain_eq : ((N : ℝ) * γ) ^ 2 = ((d : ℝ) + 1) * ∑ k : Fin N, μ k ^ 2 := by
    rw [hsum_sq_all]
    nlinarith
  have hstep3_eq : (P.card : ℝ) * ∑ k ∈ P, μ k ^ 2 = ((d : ℝ) + 1) * ∑ k ∈ P, μ k ^ 2 := by
    linarith [hstep1, hstep2, hstep3, hstep4, hchain_eq]
  have hstep4_eq : ((d : ℝ) + 1) * ∑ k ∈ P, μ k ^ 2 = ((d : ℝ) + 1) * ∑ k : Fin N, μ k ^ 2 := by
    linarith [hstep1, hstep2, hstep3, hstep4, hchain_eq]
  have hsumP_sq_pos : 0 < ∑ k ∈ P, μ k ^ 2 := by
    have hprod_pos : 0 < (P.card : ℝ) * ∑ k ∈ P, μ k ^ 2 := by
      have hNγ_pos : 0 < ((N : ℝ) * γ) ^ 2 := by positivity
      linarith [hstep1, hstep2]
    rcases mul_pos_iff.mp hprod_pos with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (not_lt_of_ge (Nat.cast_nonneg _))
  have hp_eq : P.card = d + 1 := by
    have hcast : (P.card : ℝ) = (d : ℝ) + 1 := mul_right_cancel₀ hsumP_sq_pos.ne' hstep3_eq
    exact_mod_cast hcast
  have hcompl_zero : ∀ k : Fin N, k ∉ P → μ k = 0 := by
    have hsum_eq : ∑ k ∈ P, μ k ^ 2 = ∑ k : Fin N, μ k ^ 2 :=
      mul_left_cancel₀ (by positivity : ((d : ℝ) + 1) ≠ 0) hstep4_eq
    have hcompl_sum : ∑ k ∈ Pᶜ, μ k ^ 2 = 0 := by
      have hsplit := Finset.sum_add_sum_compl P (fun k ↦ μ k ^ 2)
      linarith
    intro k hk
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hcompl_sum k (Finset.mem_compl.mpr hk)
    exact sq_eq_zero_iff.mp hsq
  exact seidelDistMatrix_eq_forces_full_dim_and_spherical hN x hab hp_eq hcompl_zero

end RelativeBoundCore

section LRSAdjacencyCore

private lemma exists_pow_mul_not_dvd {q : Polynomial ℚ} (hq : 0 < q.natDegree) :
    ∀ (n : ℕ) (f : Polynomial ℚ), f ≠ 0 → f.natDegree ≤ n →
      ∃ (e : ℕ) (r : Polynomial ℚ), f = q ^ e * r ∧ ¬ q ∣ r := by
  intro n
  induction n with
  | zero =>
    intro f hf hdeg
    refine ⟨0, f, by simp, fun hdvd ↦ ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hf
    omega
  | succ n ih =>
    intro f hf hdeg
    by_cases hdvd : q ∣ f
    · obtain ⟨g, rfl⟩ := hdvd
      have hg0 : g ≠ 0 := right_ne_zero_of_mul hf
      have hq0 : q ≠ 0 := left_ne_zero_of_mul hf
      have hgdeg : g.natDegree ≤ n := by
        rw [Polynomial.natDegree_mul hq0 hg0] at hdeg
        omega
      obtain ⟨e, r, hgr, hr⟩ := ih g hg0 hgdeg
      exact ⟨e + 1, r, by rw [hgr, pow_succ']; ring, hr⟩
    · exact ⟨0, f, by simp, hdvd⟩

private lemma zero_one_symm_sq_ne_smul_one {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℤ} (hA_symm : ∀ i j, A i j = A j i)
    (hA_01 : ∀ i j, A i j = 0 ∨ A i j = 1) {lam : ℝ} (hlam : 1 < lam ^ 2) :
    let Aℝ : Matrix (Fin N) (Fin N) ℝ := A.map (Int.castRingHom ℝ)
    Aℝ * Aℝ ≠ lam ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  classical
  dsimp only
  set Aℝ : Matrix (Fin N) (Fin N) ℝ := A.map (Int.castRingHom ℝ)
  intro hAsq
  let i₀ : Fin N := ⟨0, hN⟩
  let S₀ : Finset (Fin N) := Finset.univ.filter fun j ↦ A i₀ j = 1
  have hdiag_00 : (S₀.card : ℝ) = lam ^ 2 := by
    have h00 := congr_fun (congr_fun hAsq i₀) i₀
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.mul_apply] at h00
    have hsum : ∑ j : Fin N, Aℝ i₀ j * Aℝ j i₀ = (S₀.card : ℝ) := by
      have hterm : ∀ j : Fin N, Aℝ i₀ j * Aℝ j i₀ = if j ∈ S₀ then 1 else 0 := by
        intro j
        have hsym : Aℝ j i₀ = Aℝ i₀ j := by simp [Aℝ, hA_symm j i₀]
        rw [hsym]
        by_cases hj : j ∈ S₀
        · have h1 : A i₀ j = 1 := (Finset.mem_filter.mp hj).2
          simp [hj, Aℝ, h1]
        · have hne : A i₀ j ≠ 1 := by simpa [S₀] using hj
          have h0 : A i₀ j = 0 := (hA_01 i₀ j).resolve_right hne
          simp [hj, Aℝ, h0]
      simp [hterm]
    linarith
  have hS₀_gt_one : 1 < S₀.card := by
    have h1 : (1 : ℝ) < (S₀.card : ℝ) := by linarith
    exact_mod_cast h1
  obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp hS₀_gt_one
  have hoff := congr_fun (congr_fun hAsq j₁) j₂
  simp only [Matrix.smul_apply, Matrix.one_apply_ne hjne, smul_eq_mul, mul_zero,
    Matrix.mul_apply] at hoff
  have hge_one : (1 : ℝ) ≤ ∑ k : Fin N, Aℝ j₁ k * Aℝ k j₂ := by
    have hnonneg : ∀ k : Fin N, 0 ≤ Aℝ j₁ k * Aℝ k j₂ := fun k ↦ by
      rcases hA_01 j₁ k with h1 | h1 <;> rcases hA_01 k j₂ with h2 | h2 <;>
        simp [Aℝ, h1, h2]
    have hterm0 : Aℝ j₁ i₀ * Aℝ i₀ j₂ = 1 := by
      have h1 : A i₀ j₁ = 1 := (Finset.mem_filter.mp hj₁).2
      have h2 : A i₀ j₂ = 1 := (Finset.mem_filter.mp hj₂).2
      simp [Aℝ, hA_symm j₁ i₀, h1, h2]
    calc
      (1 : ℝ) = Aℝ j₁ i₀ * Aℝ i₀ j₂ := hterm0.symm
      _ ≤ ∑ k : Fin N, Aℝ j₁ k * Aℝ k j₂ :=
        Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ i₀)
  linarith

private lemma lrs_adj_eig_dvd_charpoly
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (x : Fin N → E) {a b : ℝ} (hab : a < b)
    (hx : ∀ i j : Fin N, i ≠ j → ‖x i - x j‖ ^ 2 = a ∨ ‖x i - x j‖ ^ 2 = b)
    (hcard : Module.finrank ℝ E + 2 < N) :
    let A : Matrix (Fin N) (Fin N) ℤ :=
      Matrix.of fun i j ↦ if i ≠ j ∧ ‖x i - x j‖ ^ 2 = a then 1 else 0
    let Aℝ : Matrix (Fin N) (Fin N) ℝ := A.map (Int.castRingHom ℝ)
    (Polynomial.X - Polynomial.C (-b / (b - a))) ^ (N - (Module.finrank ℝ E + 2)) ∣
      Aℝ.charpoly := by
  classical
  dsimp only
  set d : ℕ := Module.finrank ℝ E
  set lam : ℝ := -b / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  let A : Matrix (Fin N) (Fin N) ℤ :=
    Matrix.of fun i j ↦ if i ≠ j ∧ ‖x i - x j‖ ^ 2 = a then 1 else 0
  let Aℝ : Matrix (Fin N) (Fin N) ℝ := A.map (Int.castRingHom ℝ)
  have hA_diag : ∀ i : Fin N, A i i = 0 := fun i ↦ by simp [A]
  have hA_symm : ∀ i j : Fin N, A i j = A j i := fun i j ↦ by
    simp only [A, Matrix.of_apply, ne_comm, norm_sub_rev]
  have hAℝ_herm : Aℝ.IsHermitian := by
    ext i j
    simp [Aℝ, Matrix.conjTranspose_apply, hA_symm i j]
  have hdist_eq : ∀ i j : Fin N,
      ‖x i - x j‖ ^ 2 = b - b * (if i = j then 1 else 0) - (b - a) * Aℝ i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [Aℝ, hA_diag]
    · simp only [hij, ↓reduceIte, mul_zero, sub_zero, Aℝ, Matrix.map_apply, A, Matrix.of_apply,
        ne_eq, not_false_eq_true, true_and]
      rcases hx i j hij with h | h
      · simp [h]
      · simp [h, hab.ne']
  let Ψ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] E × ℝ × ℝ :=
    { toFun := fun z ↦ (∑ j : Fin N, z j • x j, ∑ j : Fin N, z j, ∑ j : Fin N, z j * ‖x j‖ ^ 2)
      map_add' := fun u v ↦ by ext <;> simp [add_smul, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext
        · simp [Finset.smul_sum, mul_smul]
        · simp [Finset.mul_sum]
        · simp [Finset.mul_sum, mul_assoc] }
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.ker Ψ
  have hW_dim : N ≤ (d + 2) + Module.finrank ℝ W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [finrank_euclideanSpace_fin] at hrn
    have hker_eq : Module.finrank ℝ (LinearMap.ker Ψ) = Module.finrank ℝ W := rfl
    have hrange_le : Module.finrank ℝ (LinearMap.range Ψ) ≤ d + 2 := by
      calc
        Module.finrank ℝ (LinearMap.range Ψ) ≤ Module.finrank ℝ (E × ℝ × ℝ) :=
          Submodule.finrank_le _
        _ = d + 2 := by simp [d]
    omega
  have hW_eig : ∀ z ∈ W, Matrix.toEuclideanLin Aℝ z = lam • z := by
    intro z hz
    have hz_mem := LinearMap.mem_ker.mp hz
    have hz_vec : ∑ j : Fin N, z j • x j = 0 := congr_arg Prod.fst hz_mem
    have hz_sum : ∑ j : Fin N, z j = 0 := congr_arg (Prod.fst ∘ Prod.snd) hz_mem
    have hz_norm : ∑ j : Fin N, z j * ‖x j‖ ^ 2 = 0 := congr_arg (Prod.snd ∘ Prod.snd) hz_mem
    apply PiLp.ext
    intro i
    have hDz_zero : ∑ j : Fin N, ‖x i - x j‖ ^ 2 * z j = 0 := by
      have hexp : ∀ j : Fin N,
          ‖x i - x j‖ ^ 2 * z j =
            ‖x i‖ ^ 2 * z j - 2 * ⟪x i, z j • x j⟫_ℝ + z j * ‖x j‖ ^ 2 := fun j ↦ by
        rw [norm_sub_sq_real, inner_smul_right]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← inner_sum, hz_sum, hz_vec, hz_norm, inner_zero_right]
      ring
    have hDz_A : ∑ j : Fin N, ‖x i - x j‖ ^ 2 * z j =
        -b * z i - (b - a) * (Aℝ.mulVec z.ofLp) i := by
      have hterm : ∀ j : Fin N,
          ‖x i - x j‖ ^ 2 * z j =
            b * z j - (b * (if i = j then (1 : ℝ) else 0)) * z j - (b - a) * (Aℝ i j * z j) := by
        intro j
        rw [hdist_eq i j]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hz_sum, mul_zero, zero_sub]
      have hdiag_sum : ∑ j : Fin N, (b * if i = j then (1 : ℝ) else 0) * z j = b * z i := by
        simp [Finset.sum_ite_eq]
      have hA_sum : ∑ j : Fin N, Aℝ i j * z j = (Aℝ.mulVec z.ofLp) i := rfl
      rw [hdiag_sum, hA_sum]
      ring
    have hmul : (b - a) * (Aℝ.mulVec z.ofLp) i = -b * z i := by linarith
    have heq : (Aℝ.mulVec z.ofLp) i = lam * z i := by
      dsimp only [lam]
      field_simp [hba.ne']
      linarith
    simpa [Matrix.toLpLin_apply, PiLp.smul_apply] using heq
  set μ := hAℝ_herm.eigenvalues
  set u := hAℝ_herm.eigenvectorBasis
  let Elam : Finset (Fin N) := Finset.univ.filter fun k ↦ μ k = lam
  have hW_le_Elam : Module.finrank ℝ W ≤ Elam.card := by
    have hW_sub : W ≤ Submodule.span ℝ (u '' (Elam : Set (Fin N))) := by
      intro z hz
      have hrepr : ∀ k : Fin N, k ∉ Elam → u.repr z k = 0 := by
        intro k hk
        have hne : μ k ≠ lam := by simpa [Elam] using hk
        have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hAℝ_herm) (u k) z
        have hMu : Matrix.toEuclideanLin Aℝ (u k) = μ k • u k := by
          apply PiLp.ext
          intro i
          simpa [Matrix.toLpLin_apply, u] using congr_fun (hAℝ_herm.mulVec_eigenvectorBasis k) i
        rw [hMu, hW_eig z hz, inner_smul_left, inner_smul_right, conj_trivial] at hsym
        have hrepr_eq : u.repr z k = ⟪u k, z⟫_ℝ := u.repr_apply_apply z k
        rw [← hrepr_eq] at hsym
        have hdiff : (μ k - lam) * u.repr z k = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
      rw [← u.sum_repr z]
      have hsum : ∑ k : Fin N, u.repr z k • u k = ∑ k ∈ Elam, u.repr z k • u k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ Elam) fun k _ hk ↦ ?_
        rw [hrepr k hk, zero_smul]
      rw [hsum]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (u '' (Elam : Set (Fin N)))) =
        Elam.card := by
      have hli : LinearIndependent ℝ (fun k : Elam ↦ u k) :=
        u.toBasis.linearIndependent.comp (Subtype.val : Elam → Fin N) Subtype.val_injective
      have hrange : Set.range (fun k : Elam ↦ u k) = u '' (Elam : Set (Fin N)) := by ext v; simp
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
    exact (Submodule.finrank_mono hW_sub).trans_eq hspan_dim
  have hpow_dvd : (Polynomial.X - Polynomial.C lam) ^ Elam.card ∣ Aℝ.charpoly := by
    have hchar : Aℝ.charpoly = ∏ k : Fin N, (Polynomial.X - Polynomial.C (μ k)) := by
      simpa [μ] using hAℝ_herm.charpoly_eq
    rw [hchar, ← Finset.prod_mul_prod_compl Elam]
    have hprod_eq : ∏ k ∈ Elam, (Polynomial.X - Polynomial.C (μ k)) =
        (Polynomial.X - Polynomial.C lam) ^ Elam.card := by
      calc
        ∏ k ∈ Elam, (Polynomial.X - Polynomial.C (μ k))
          = ∏ _k ∈ Elam, (Polynomial.X - Polynomial.C lam) :=
            Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
        _ = (Polynomial.X - Polynomial.C lam) ^ Elam.card := by simp
    rw [hprod_eq]
    exact dvd_mul_right _ _
  exact dvd_trans (pow_dvd_pow _ (by omega : N - (d + 2) ≤ Elam.card)) hpow_dvd

private lemma lrs_eigenvalue_int
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (x : Fin N → E)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : ∀ i j : Fin N, i ≠ j → ‖x i - x j‖ ^ 2 = a ∨ ‖x i - x j‖ ^ 2 = b)
    (hcard : 2 * Module.finrank ℝ E + 3 < N) :
    ∃ κ : ℕ, 2 ≤ κ ∧ a * (κ : ℝ) = b * ((κ : ℝ) - 1) := by
  classical
  set d : ℕ := Module.finrank ℝ E
  set lam : ℝ := -b / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hN_pos : 0 < N := by omega
  have hlam_lt : lam < -1 := by
    dsimp only [lam]
    rw [div_lt_iff₀ hba]
    linarith
  let A : Matrix (Fin N) (Fin N) ℤ :=
    Matrix.of fun i j ↦ if i ≠ j ∧ ‖x i - x j‖ ^ 2 = a then 1 else 0
  let Aℝ : Matrix (Fin N) (Fin N) ℝ := A.map (Int.castRingHom ℝ)
  have hA_symm : ∀ i j : Fin N, A i j = A j i := fun i j ↦ by
    simp only [A, Matrix.of_apply, ne_comm, norm_sub_rev]
  have hA_01 : ∀ i j : Fin N, A i j = 0 ∨ A i j = 1 := fun i j ↦ by
    simp only [A, Matrix.of_apply]
    split_ifs <;> simp
  have hAℝ_herm : Aℝ.IsHermitian := by
    ext i j
    simp [Aℝ, Matrix.conjTranspose_apply, hA_symm i j]
  have hAℝ_trace : Aℝ.trace = 0 := by simp [Matrix.trace, Aℝ, A]
  set m : ℕ := N - (d + 2)
  have hm_pos : 0 < m := by omega
  have hpow_dvd : (Polynomial.X - Polynomial.C lam) ^ m ∣ Aℝ.charpoly :=
    lrs_adj_eig_dvd_charpoly x hab hx (by omega)
  let pℤ : Polynomial ℤ := A.charpoly
  have hpℤ_monic : pℤ.Monic := Matrix.charpoly_monic A
  have hpℤ_map_ℝ : pℤ.map (Int.castRingHom ℝ) = Aℝ.charpoly :=
    (Matrix.charpoly_map A (Int.castRingHom ℝ)).symm
  have hroot_ℝ : (pℤ.map (Int.castRingHom ℝ)).IsRoot lam := by
    rw [hpℤ_map_ℝ, ← Polynomial.dvd_iff_isRoot]
    exact dvd_trans (dvd_pow_self _ hm_pos.ne') hpow_dvd
  have h_intℤ : IsIntegral ℤ lam :=
    ⟨pℤ, hpℤ_monic, by rw [Polynomial.eval₂_eq_eval_map]; exact hroot_ℝ⟩
  let pℚ : Polynomial ℚ := pℤ.map (Int.castRingHom ℚ)
  have hpℚ_monic : pℚ.Monic := hpℤ_monic.map _
  have hpℚ_ne : pℚ ≠ 0 := hpℚ_monic.ne_zero
  have hpℚ_deg : pℚ.natDegree = N := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hpℚ_map_ℝ : pℚ.map (Rat.castHom ℝ) = Aℝ.charpoly := by
    rw [← hpℤ_map_ℝ, Polynomial.map_map]
    congr 1
  have h_intℚ : IsIntegral ℚ lam := by
    refine ⟨pℚ, hpℚ_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    change (pℚ.map (Rat.castHom ℝ)).eval lam = 0
    rw [hpℚ_map_ℝ, ← hpℤ_map_ℝ]
    exact hroot_ℝ
  let q : Polynomial ℚ := minpoly ℚ lam
  have hq_monic : q.Monic := minpoly.monic h_intℚ
  have hq_irred : Irreducible q := minpoly.irreducible h_intℚ
  have hq_deg_pos : 0 < q.natDegree := minpoly.natDegree_pos h_intℚ
  obtain ⟨e, r, hpℚ_eq, hr_not_dvd⟩ :=
    exists_pow_mul_not_dvd hq_deg_pos pℚ.natDegree pℚ hpℚ_ne le_rfl
  let qℝ : Polynomial ℝ := q.map (Rat.castHom ℝ)
  let rℝ : Polynomial ℝ := r.map (Rat.castHom ℝ)
  have hqℝ_monic : qℝ.Monic := hq_monic.map _
  have hqℝ_deg : qℝ.natDegree = q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Rat.cast_injective _
  have hXsub_dvd_qℝ : Polynomial.X - Polynomial.C lam ∣ qℝ := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    have haev := minpoly.aeval ℚ lam
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at haev
    exact haev
  have hcop_qℝ_rℝ : IsCoprime qℝ rℝ :=
    (hq_irred.coprime_iff_not_dvd.mpr hr_not_dvd).map (Polynomial.mapRingHom (Rat.castHom ℝ))
  have hcop_Xsub_rℝ : IsCoprime (Polynomial.X - Polynomial.C lam) rℝ := by
    obtain ⟨u₁, v₁, huv⟩ := hcop_qℝ_rℝ
    obtain ⟨w₁, hw₁⟩ := hXsub_dvd_qℝ
    exact ⟨u₁ * w₁, v₁, by rw [← huv, hw₁]; ring⟩
  have hpow_dvd_qℝe : (Polynomial.X - Polynomial.C lam) ^ m ∣ qℝ ^ e := by
    have hA_fac : Aℝ.charpoly = qℝ ^ e * rℝ := by
      rw [← hpℚ_map_ℝ, hpℚ_eq, Polynomial.map_mul, Polynomial.map_pow]
    rw [hA_fac] at hpow_dvd
    exact (hcop_Xsub_rℝ.pow_left (m := m)).dvd_of_dvd_mul_right hpow_dvd
  have hq_sep : IsCoprime q q.derivative := by
    refine hq_irred.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hder_ne : q.derivative ≠ 0 := fun h0 ↦ by
      have := Polynomial.derivative_eq_zero.mp h0; omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd hder_ne
    have hlt := Polynomial.natDegree_derivative_lt hq_deg_pos.ne'
    omega
  have hqℝ_sep : IsCoprime qℝ qℝ.derivative := by
    simpa [qℝ, Polynomial.derivative_map] using hq_sep.map (Polynomial.mapRingHom (Rat.castHom ℝ))
  obtain ⟨s, hqℝ_eq⟩ := hXsub_dvd_qℝ
  have hXsub_not_dvd_s : ¬ (Polynomial.X - Polynomial.C lam) ∣ s := by
    rintro ⟨t, rfl⟩
    have hunit : IsUnit (Polynomial.X - Polynomial.C lam) :=
      Polynomial.isUnit_of_self_mul_dvd_separable ((Polynomial.separable_def qℝ).mpr hqℝ_sep)
        ⟨t, by rw [hqℝ_eq]; ring⟩
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    simp at hdeg0
  have hcop_Xsub_s : IsCoprime (Polynomial.X - Polynomial.C lam) s :=
    (Polynomial.irreducible_X_sub_C lam).coprime_iff_not_dvd.mpr hXsub_not_dvd_s
  have hpow_dvd_pow : (Polynomial.X - Polynomial.C lam) ^ m ∣
      (Polynomial.X - Polynomial.C lam) ^ e := by
    rw [hqℝ_eq, mul_pow] at hpow_dvd_qℝe
    exact ((hcop_Xsub_s.pow_left (m := m)).pow_right (n := e)).dvd_of_dvd_mul_right hpow_dvd_qℝe
  have hm_le_e : m ≤ e := by
    have hdeg := Polynomial.natDegree_le_of_dvd hpow_dvd_pow
      (pow_ne_zero e (Polynomial.X_sub_C_ne_zero lam))
    simpa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] using hdeg
  have hdeg_mul : e * q.natDegree ≤ N := by
    have hle := Polynomial.natDegree_le_of_dvd ⟨r, hpℚ_eq⟩ hpℚ_ne
    rw [hpℚ_deg, Polynomial.natDegree_pow] at hle
    exact hle
  have hq_deg_le_two : q.natDegree ≤ 2 := by
    by_contra hgt
    have h1 : 3 * e ≤ e * q.natDegree := by nlinarith
    omega
  have hq_deg_ne_two : q.natDegree ≠ 2 := by
    intro hq2
    have h2e : 2 * e ≤ N := by
      have hmul2 : e * 2 ≤ N := by simpa [hq2] using hdeg_mul
      omega
    have he_eq : e = d + 2 := by omega
    have hN_eq : N = 2 * d + 4 := by omega
    have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hpℚ_eq ▸ hpℚ_ne)
    have hr_deg : r.natDegree = 0 := by
      have h1 : pℚ.natDegree = (q ^ e).natDegree + r.natDegree := by
        rw [hpℚ_eq, Polynomial.natDegree_mul (pow_ne_zero e hq_monic.ne_zero) hr_ne]
      rw [hpℚ_deg, Polynomial.natDegree_pow, hq2] at h1
      omega
    have hr_one : r = 1 := by
      have hlc : pℚ.leadingCoeff = (q ^ e).leadingCoeff * r.leadingCoeff := by
        rw [hpℚ_eq, Polynomial.leadingCoeff_mul]
      rw [hpℚ_monic.leadingCoeff, (hq_monic.pow e).leadingCoeff, one_mul] at hlc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
      have : r.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hr_deg] using hlc.symm
      simp [this]
    have hA_eq_qpow : Aℝ.charpoly = qℝ ^ (d + 2) := by
      rw [← hpℚ_map_ℝ, hpℚ_eq, hr_one, mul_one, he_eq, Polynomial.map_pow]
    have hs_monic : s.Monic := by
      have hlc : qℝ.leadingCoeff =
          (Polynomial.X - Polynomial.C lam).leadingCoeff * s.leadingCoeff := by
        rw [hqℝ_eq, Polynomial.leadingCoeff_mul]
      rw [hqℝ_monic.leadingCoeff, (Polynomial.monic_X_sub_C lam).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hs_deg : s.natDegree = 1 := by
      have h1 : qℝ.natDegree = (Polynomial.X - Polynomial.C lam).natDegree + s.natDegree := by
        rw [hqℝ_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero lam) hs_monic.ne_zero]
      rw [hqℝ_deg, hq2, Polynomial.natDegree_X_sub_C] at h1
      omega
    set r₂ : ℝ := -s.coeff 0
    have hs_eq : s = Polynomial.X - Polynomial.C r₂ := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hs_deg)
      have hc1 : s.coeff 1 = 1 := by
        simpa [Polynomial.leadingCoeff, hs_deg] using hs_monic.leadingCoeff
      rw [hc1, map_one, one_mul] at hlin
      rw [hlin]
      simp [r₂, sub_eq_add_neg]
    have hroots : Aℝ.charpoly.roots =
        Multiset.replicate (d + 2) lam + Multiset.replicate (d + 2) r₂ := by
      rw [hA_eq_qpow, hqℝ_eq, hs_eq, mul_pow,
        Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
          (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
        Polynomial.roots_pow, Polynomial.roots_pow,
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp [Multiset.nsmul_singleton]
    have hsum_roots : (Aℝ.charpoly.roots).sum = 0 := by
      rw [hAℝ_herm.roots_charpoly_eq_eigenvalues]
      have htr := hAℝ_herm.trace_eq_sum_eigenvalues
      rw [hAℝ_trace] at htr
      change ∑ k : Fin N, hAℝ_herm.eigenvalues k = 0
      exact htr.symm
    have hr₂_eq : r₂ = -lam := by
      rw [hroots, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
        nsmul_eq_mul, nsmul_eq_mul] at hsum_roots
      have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
      have hmul : ((d + 2 : ℕ) : ℝ) * (lam + r₂) = 0 := by linarith
      have hadd : lam + r₂ = 0 := (mul_eq_zero.mp hmul).resolve_left hd2.ne'
      linarith
    have heig_sq : ∀ k : Fin N, hAℝ_herm.eigenvalues k ^ 2 = lam ^ 2 := by
      intro k
      have hmem : hAℝ_herm.eigenvalues k ∈ Aℝ.charpoly.roots := by
        rw [hAℝ_herm.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
      rw [hroots, hr₂_eq, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]
      · rw [h]; ring
    exact zero_one_symm_sq_ne_smul_one hN_pos hA_symm hA_01 (by nlinarith)
      (sq_eq_smul_one_of_eigenvalues_sq_eq hAℝ_herm heig_sq)
  have hq_deg_one : q.natDegree = 1 := by omega
  have hlam_rat : lam ∈ Set.range (Rat.cast : ℚ → ℝ) := by
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hq_deg_one)
    have hc1 : q.coeff 1 = 1 := by
      simpa [Polynomial.leadingCoeff, hq_deg_one] using hq_monic.leadingCoeff
    rw [hc1, map_one, one_mul] at hlin
    have haev := minpoly.aeval ℚ lam
    change Polynomial.aeval lam q = 0 at haev
    rw [hlin] at haev
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at haev
    refine ⟨-q.coeff 0, ?_⟩
    push_cast
    linarith
  obtain ⟨mℤ, hmℤ⟩ := (IsIntegral.mem_range_ratCast_iff h_intℤ).mp hlam_rat
  have hmℤ_le : mℤ ≤ -2 := by
    have hlt : (mℤ : ℝ) < -1 := hmℤ.symm ▸ hlam_lt
    have hltℤ : mℤ < -1 := by exact_mod_cast hlt
    omega
  refine ⟨(-mℤ).toNat, by omega, ?_⟩
  have hκ_cast : (((-mℤ).toNat : ℕ) : ℝ) = -(mℤ : ℝ) := by
    have hnonneg : (0 : ℤ) ≤ -mℤ := by omega
    have h1 : (((-mℤ).toNat : ℤ) : ℝ) = ((-mℤ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnonneg]
    rw [Int.cast_natCast, Int.cast_neg] at h1
    exact h1
  have hlam_eq : (mℤ : ℝ) = -b / (b - a) := hmℤ
  rw [hκ_cast]
  have hclear : (mℤ : ℝ) * (b - a) = -b := by
    rw [hlam_eq, div_mul_cancel₀ _ hba.ne']
  nlinarith

end LRSAdjacencyCore

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Spectral relative bound and equality characterization (division-free form)**:
for a finite set `X` in a `d`-dimensional real inner product space whose pairwise squared
distances belong to `{a, b}` with `0 < a < b`, putting `γ = (a + b) / (b - a)`, we have
`X.ncard * (γ ^ 2 - d - 1) ≤ (d + 1) * (γ ^ 2 - 1)`. Moreover, equality forces `X` to
have full affine dimension `d` and to lie on a sphere in its affine hull. -/
theorem Set.ncard_mul_le_of_sq_dist_mem_and_spherical_of_eq
    {X : Set E} {a b : ℝ} (hfin : X.Finite) (ha : 0 < a) (hab : a < b)
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ^ 2 = a ∨ ‖x - y‖ ^ 2 = b) :
    let γ := (a + b) / (b - a)
    let d := Module.finrank ℝ E
    (X.ncard : ℝ) * (γ ^ 2 - (d : ℝ) - 1) ≤ ((d : ℝ) + 1) * (γ ^ 2 - 1) ∧
    ((X.ncard : ℝ) * (γ ^ 2 - (d : ℝ) - 1) = ((d : ℝ) + 1) * (γ ^ 2 - 1) →
      Module.finrank ℝ (vectorSpan ℝ X) = d ∧
      ∃ c ∈ affineSpan ℝ X, ∃ t : ℝ, ∀ x ∈ X, ‖x - c‖ ^ 2 = t) := by
  classical
  dsimp only
  set γ : ℝ := (a + b) / (b - a)
  set d : ℕ := Module.finrank ℝ E
  have hba : 0 < b - a := sub_pos.mpr hab
  have hγ_gt_one : 1 < γ := by
    rw [show γ = (a + b) / (b - a) from rfl, one_lt_div hba]
    linarith
  by_cases hne : X.Nonempty
  · let s : Finset E := hfin.toFinset
    have hcard_eq : X.ncard = s.card := Set.ncard_eq_toFinset_card X hfin
    have hs_pos : 0 < s.card := Finset.card_pos.mpr (by simpa [s] using hne)
    let e : Fin s.card ≃ s := s.equivFin.symm
    let x : Fin s.card → E := fun i ↦ (e i : E)
    have hx_inj : Function.Injective x := Subtype.val_injective.comp e.injective
    have hx_range : Set.range x = X := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact (hfin.mem_toFinset).mp (e i).2
      · intro hv
        have hvs : v ∈ s := hfin.mem_toFinset.mpr hv
        exact ⟨e.symm ⟨v, hvs⟩, by simp [x]⟩
    have hx_dist : ∀ i j : Fin s.card, i ≠ j → ‖x i - x j‖ ^ 2 = a ∨ ‖x i - x j‖ ^ 2 = b := by
      intro i j hij
      exact hX (x i) (hx_range ▸ Set.mem_range_self i) (x j) (hx_range ▸ Set.mem_range_self j)
        (fun h ↦ hij (hx_inj h))
    obtain ⟨hbound, heq⟩ := relativeBound_core hs_pos x ha hab hx_dist
    rw [hcard_eq]
    refine ⟨hbound, fun h ↦ ?_⟩
    obtain ⟨hdim, c, hc, t, ht⟩ := heq h
    rw [hx_range] at hdim hc
    refine ⟨hdim, c, hc, t, fun v hv ↦ ?_⟩
    rw [← hx_range] at hv
    obtain ⟨i, rfl⟩ := hv
    exact ht i
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hrhs_pos : 0 < ((d : ℝ) + 1) * (γ ^ 2 - 1) :=
      mul_pos (by positivity) (by nlinarith)
    simp only [Set.ncard_empty, Nat.cast_zero, zero_mul]
    exact ⟨hrhs_pos.le, fun h ↦ absurd h.symm hrhs_pos.ne'⟩

/-- **Spectral relative bound and equality characterization (fraction form)**:
for a finite set `X` in a `d`-dimensional real inner product space whose pairwise squared
distances belong to `{a, b}` with `0 < a < b` and `d + 1 < γ ^ 2` where `γ = (a + b) / (b - a)`,
we have `X.ncard ≤ (d + 1) * (γ ^ 2 - 1) / (γ ^ 2 - d - 1)`. Moreover, equality forces `X` to
have full affine dimension `d` and to lie on a sphere in its affine hull. -/
theorem Set.ncard_le_of_sq_dist_mem_and_spherical_of_eq
    {X : Set E} {a b : ℝ} (hfin : X.Finite) (ha : 0 < a) (hab : a < b)
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ^ 2 = a ∨ ‖x - y‖ ^ 2 = b)
    (hγ : (Module.finrank ℝ E : ℝ) + 1 < ((a + b) / (b - a)) ^ 2) :
    let γ := (a + b) / (b - a)
    let d := Module.finrank ℝ E
    (X.ncard : ℝ) ≤ ((d : ℝ) + 1) * (γ ^ 2 - 1) / (γ ^ 2 - (d : ℝ) - 1) ∧
    ((X.ncard : ℝ) = ((d : ℝ) + 1) * (γ ^ 2 - 1) / (γ ^ 2 - (d : ℝ) - 1) →
      Module.finrank ℝ (vectorSpan ℝ X) = d ∧
      ∃ c ∈ affineSpan ℝ X, ∃ t : ℝ, ∀ x ∈ X, ‖x - c‖ ^ 2 = t) := by
  dsimp only
  set γ : ℝ := (a + b) / (b - a)
  set d : ℕ := Module.finrank ℝ E
  have hden : 0 < γ ^ 2 - (d : ℝ) - 1 := by linarith
  obtain ⟨hbound, heq⟩ :=
    Set.ncard_mul_le_of_sq_dist_mem_and_spherical_of_eq hfin ha hab hX
  refine ⟨(le_div_iff₀ hden).mpr hbound, fun h ↦ heq ((eq_div_iff hden.ne').mp h)⟩

/-- **Relative bound for Larman–Rogers–Seidel ratios**:
for a finite set `X` in a `d`-dimensional real inner product space whose pairwise squared
distances belong to `{a, b}` with `0 < a`, `a * κ = b * (κ - 1)` for an integer `κ ≥ 2`, and
`d < 4 * κ * (κ - 1)`, we have `X.ncard * (4 * κ * (κ - 1) - d) ≤ 4 * κ * (κ - 1) * (d + 1)`.
Moreover, equality forces `X` to have full affine dimension `d` and to lie on a sphere in its
affine hull. -/
theorem Set.ncard_mul_le_of_sq_dist_mem_lrs_ratio
    {X : Set E} {a b : ℝ} {κ : ℕ} (hfin : X.Finite) (ha : 0 < a) (hκ : 2 ≤ κ)
    (hratio : a * (κ : ℝ) = b * ((κ : ℝ) - 1))
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ^ 2 = a ∨ ‖x - y‖ ^ 2 = b)
    (hd : Module.finrank ℝ E < 4 * κ * (κ - 1)) :
    let d := Module.finrank ℝ E
    X.ncard * (4 * κ * (κ - 1) - d) ≤ 4 * κ * (κ - 1) * (d + 1) ∧
    (X.ncard * (4 * κ * (κ - 1) - d) = 4 * κ * (κ - 1) * (d + 1) →
      Module.finrank ℝ (vectorSpan ℝ X) = d ∧
      ∃ c ∈ affineSpan ℝ X, ∃ t : ℝ, ∀ x ∈ X, ‖x - c‖ ^ 2 = t) := by
  dsimp only
  set d : ℕ := Module.finrank ℝ E
  have hκ1 : (0 : ℝ) < (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    linarith
  have hab : a < b := by nlinarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hγ_eq : (a + b) / (b - a) = 2 * (κ : ℝ) - 1 := by
    rw [div_eq_iff hba.ne']
    linarith
  have hγ_sq_sub : ((a + b) / (b - a)) ^ 2 - 1 = (4 * κ * (κ - 1) : ℕ) := by
    rw [hγ_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ κ),
      Nat.cast_one]
    ring
  obtain ⟨hbound, heq⟩ :=
    Set.ncard_mul_le_of_sq_dist_mem_and_spherical_of_eq hfin ha hab hX
  have hsub_cast : ((4 * κ * (κ - 1) - d : ℕ) : ℝ) = ((a + b) / (b - a)) ^ 2 - (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd.le, ← hγ_sq_sub]
    ring
  have hrhs_cast : ((4 * κ * (κ - 1) * (d + 1) : ℕ) : ℝ) =
      ((d : ℝ) + 1) * (((a + b) / (b - a)) ^ 2 - 1) := by
    rw [Nat.cast_mul, ← hγ_sq_sub, Nat.cast_add, Nat.cast_one]
    ring
  have hbound_nat : X.ncard * (4 * κ * (κ - 1) - d) ≤ 4 * κ * (κ - 1) * (d + 1) := by
    have hℝ : ((X.ncard * (4 * κ * (κ - 1) - d) : ℕ) : ℝ) ≤
        ((4 * κ * (κ - 1) * (d + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, hsub_cast, hrhs_cast]
      exact hbound
    exact_mod_cast hℝ
  refine ⟨hbound_nat, fun h ↦ heq ?_⟩
  have hℝ : ((X.ncard * (4 * κ * (κ - 1) - d) : ℕ) : ℝ) =
      ((4 * κ * (κ - 1) * (d + 1) : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_mul, hsub_cast, hrhs_cast] at hℝ
  exact hℝ

/-- Equivalence between the floor-radical form and polynomial form of the Larman–Rogers–Seidel
parameter bound for positive integers `κ ≥ 1`. -/
theorem le_floor_one_add_sqrt_two_mul_div_two_iff {κ d : ℕ} (hκ : 1 ≤ κ) :
    κ ≤ ⌊(1 + Real.sqrt (2 * (d : ℝ))) / 2⌋₊ ↔ (2 * κ - 1) ^ 2 ≤ 2 * d := by
  have hnonneg : 0 ≤ (1 + Real.sqrt (2 * (d : ℝ))) / 2 := by positivity
  rw [Nat.le_floor_iff hnonneg]
  have h2κ_nonneg : 0 ≤ 2 * (κ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    linarith
  have hcast : (((2 * κ - 1) ^ 2 : ℕ) : ℝ) = (2 * (κ : ℝ) - 1) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * κ), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
  constructor
  · intro h
    have hle : 2 * (κ : ℝ) - 1 ≤ Real.sqrt (2 * (d : ℝ)) := by linarith
    have hsq : (2 * (κ : ℝ) - 1) ^ 2 ≤ 2 * (d : ℝ) := by
      calc
        (2 * (κ : ℝ) - 1) ^ 2 ≤ (Real.sqrt (2 * (d : ℝ))) ^ 2 :=
          pow_le_pow_left₀ h2κ_nonneg hle 2
        _ = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
    have hℝ : (((2 * κ - 1) ^ 2 : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by
      rw [hcast, Nat.cast_mul, Nat.cast_ofNat]
      exact hsq
    exact_mod_cast hℝ
  · intro h
    have hℝ : (((2 * κ - 1) ^ 2 : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast h
    rw [hcast, Nat.cast_mul, Nat.cast_ofNat] at hℝ
    have hle : 2 * (κ : ℝ) - 1 ≤ Real.sqrt (2 * (d : ℝ)) :=
      Real.le_sqrt_of_sq_le hℝ
    linarith

/-- **Larman–Rogers–Seidel theorem**:
if `X` is a finite set in a `d`-dimensional real inner product space with `2 * d + 3 < X.ncard`
whose pairwise squared distances belong to `{a, b}` with `0 < a < b`, then there exists an
integer `κ ≥ 2` such that `(2 * κ - 1) ^ 2 ≤ 2 * d` and `a * κ = b * (κ - 1)`. -/
theorem Set.larman_rogers_seidel
    {X : Set E} {a b : ℝ} (hfin : X.Finite) (ha : 0 < a) (hab : a < b)
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ^ 2 = a ∨ ‖x - y‖ ^ 2 = b)
    (hcard : 2 * Module.finrank ℝ E + 3 < X.ncard) :
    ∃ κ : ℕ, 2 ≤ κ ∧ (2 * κ - 1) ^ 2 ≤ 2 * Module.finrank ℝ E ∧
      a * (κ : ℝ) = b * ((κ : ℝ) - 1) := by
  classical
  set d : ℕ := Module.finrank ℝ E
  let s : Finset E := hfin.toFinset
  have hcard_eq : X.ncard = s.card := Set.ncard_eq_toFinset_card X hfin
  rw [hcard_eq] at hcard
  let e : Fin s.card ≃ s := s.equivFin.symm
  let x : Fin s.card → E := fun i ↦ (e i : E)
  have hx_inj : Function.Injective x := Subtype.val_injective.comp e.injective
  have hx_dist : ∀ i j : Fin s.card, i ≠ j → ‖x i - x j‖ ^ 2 = a ∨ ‖x i - x j‖ ^ 2 = b := by
    intro i j hij
    exact hX (x i) (hfin.mem_toFinset.mp (e i).2) (x j) (hfin.mem_toFinset.mp (e j).2)
      (fun h ↦ hij (hx_inj h))
  obtain ⟨κ, hκ, hratio⟩ := lrs_eigenvalue_int x ha hab hx_dist hcard
  refine ⟨κ, hκ, ?_, hratio⟩
  set γ : ℝ := (a + b) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hγ_eq : γ = 2 * (κ : ℝ) - 1 := by
    dsimp only [γ]
    rw [div_eq_iff hba.ne']
    linarith
  have hγ_ge : (3 : ℝ) ≤ γ := by
    have : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    linarith
  have hγ_sq_le : γ ^ 2 ≤ 2 * (d : ℝ) := by
    by_cases hγ_gt : (d : ℝ) + 1 < γ ^ 2
    · obtain ⟨hbound, _⟩ :=
        Set.ncard_mul_le_of_sq_dist_mem_and_spherical_of_eq hfin ha hab hX
      have hncard_ge : (2 * (d : ℝ) + 4) ≤ (X.ncard : ℝ) := by
        rw [hcard_eq]
        have hnat : 2 * d + 4 ≤ s.card := by omega
        exact_mod_cast hnat
      have hmul : (2 * (d : ℝ) + 4) * (γ ^ 2 - (d : ℝ) - 1) ≤ ((d : ℝ) + 1) * (γ ^ 2 - 1) := by
        have hpos : 0 ≤ γ ^ 2 - (d : ℝ) - 1 := by linarith
        nlinarith
      by_cases hd3 : 3 ≤ d
      · have hdℝ : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        nlinarith
      · have hdℝ : (d : ℝ) ≤ 2 := by
          have : d ≤ 2 := by omega
          exact_mod_cast this
        have h9 : (9 : ℝ) ≤ γ ^ 2 := by nlinarith
        nlinarith
    · push Not at hγ_gt
      have h9 : (9 : ℝ) ≤ γ ^ 2 := by nlinarith
      linarith
  have hℝ : (((2 * κ - 1) ^ 2 : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * κ), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, ← hγ_eq]
    exact hγ_sq_le
  exact_mod_cast hℝ

/-- Concrete nontrivial witness attaining equality in the spectral relative bound: the Johnson
configuration $J(5, 2)$ in $\mathbb{R}^4$ has $10$ points, squared distances $\{2, 4\}$
($\gamma = 3$), satisfies $4 + 1 < 3^2$, attains $10 = \frac{(4 + 1)(3^2 - 1)}{3^2 - 4 - 1}$,
has affine dimension $4$, and lies on a sphere in its affine hull. -/
theorem exists_twoDistance_relativeBound_eq :
    ∃ X : Set (EuclideanSpace ℝ (Fin 4)),
      X.Finite ∧ X.ncard = 10 ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ^ 2 = 2 ∨ ‖x - y‖ ^ 2 = 4) ∧
      (X.ncard : ℝ) =
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) + 1) *
          (((2 + 4 : ℝ) / (4 - 2)) ^ 2 - 1) /
          (((2 + 4 : ℝ) / (4 - 2)) ^ 2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) - 1) ∧
      Module.finrank ℝ (vectorSpan ℝ X) = 4 ∧
      ∃ c ∈ affineSpan ℝ X, ∃ t : ℝ, ∀ x ∈ X, ‖x - c‖ ^ 2 = t := by
  let X : Set (EuclideanSpace ℝ (Fin 4)) := EuclideanSpace.johnsonConfigEmbedded 4
  have hfin : X.Finite := (EuclideanSpace.johnsonConfigEmbedded 4).finite_toSet
  have hcard10 : X.ncard = 10 := by
    rw [Set.ncard_coe_finset, EuclideanSpace.card_johnsonConfigEmbedded]
    decide
  have hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ^ 2 = 2 ∨ ‖x - y‖ ^ 2 = 4 :=
    EuclideanSpace.hasSquaredDistancesIn_johnsonConfigEmbedded 4
  have hγ :
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) + 1 < ((2 + 4 : ℝ) / (4 - 2)) ^ 2 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have heq : (X.ncard : ℝ) =
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) + 1) *
        (((2 + 4 : ℝ) / (4 - 2)) ^ 2 - 1) /
        (((2 + 4 : ℝ) / (4 - 2)) ^ 2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) - 1) := by
    rw [hcard10, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨_, hchar⟩ :=
    Set.ncard_le_of_sq_dist_mem_and_spherical_of_eq hfin (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < 4) hdist hγ
  obtain ⟨hdim, hsph⟩ := hchar heq
  rw [finrank_euclideanSpace_fin] at hdim
  exact ⟨X, hfin, hcard10, hdist, heq, hdim, hsph⟩

/-- Concrete nontrivial witness satisfying the hypotheses of the Larman–Rogers–Seidel theorem:
the Johnson configuration $J(7, 2)$ in $\mathbb{R}^6$ has $21 > 2 \cdot 6 + 3$ points with
pairwise squared distances $\{2, 4\}$. -/
theorem exists_twoDistance_larman_rogers_seidel_witness :
    ∃ X : Set (EuclideanSpace ℝ (Fin 6)),
      X.Finite ∧ 2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) + 3 < X.ncard ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ^ 2 = 2 ∨ ‖x - y‖ ^ 2 = 4 := by
  let X : Set (EuclideanSpace ℝ (Fin 6)) := EuclideanSpace.johnsonConfigEmbedded 6
  refine ⟨X, (EuclideanSpace.johnsonConfigEmbedded 6).finite_toSet, ?_,
    EuclideanSpace.hasSquaredDistancesIn_johnsonConfigEmbedded 6⟩
  rw [Set.ncard_coe_finset, EuclideanSpace.card_johnsonConfigEmbedded, finrank_euclideanSpace_fin]
  decide

end
