/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic

/-!
# Courant–Hilbert Weyl Eigenvalue Bounds for the Dirichlet Laplacian

Variational identification of weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbases with
`TauCeti.PDE.dirichletVariationalEigenvalue` and explicit non-asymptotic Courant–Hilbert two-sided
power-law Weyl bounds $\lambda_n(\Omega) \asymp n^{2/d}$ on open cubes and arbitrary nonempty
bounded open domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$).

## Main declarations

* `DirichletLaplacian.bessel_dirichletEnergy_sum_le`: Bessel-type Dirichlet energy inequality
  $\sum_{k < N} \kappa_k \langle e_k, v \rangle_{L^2(\Omega)}^2 \le \mathcal{E}_\Omega(v)$
  for any weak $H^1_0(\Omega)$ Dirichlet eigenbasis $(e_k, \kappa_k, u_k)$.
* `DirichletLaplacian.dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis`: exact variational
  identification $\lambda_{n+1}(\Omega) = \kappa_n$ for any monotone weak $H^1_0(\Omega)$
  Dirichlet eigenbasis.
* `DirichletLaplacian.dirichletVariationalEigenvalue_openBox_succ_eq`,
  `DirichletLaplacian.exists_openBox_dirichletVariationalEigenvalue_eq`: variational identification
  of `TauCeti.PDE.dirichletVariationalEigenvalue` along monotone $\mathbb{N}$-enumerations of the
  product sine eigenvalues `TauCeti.PDE.openBoxDirichletEigenvalue`.
* `DirichletLaplacian.openBox_cube_eigenvalue_lower_bound`,
  `DirichletLaplacian.openBox_cube_eigenvalue_upper_bound`,
  `DirichletLaplacian.dirichletVariationalEigenvalue_openBox_cube_bounds`: explicit Courant–Hilbert
  Weyl bounds $(\pi/L)^2 (n+1)^{2/d} \le \lambda_{n+1}(Q) \le 4 d (\pi/L)^2 (n+1)^{2/d}$ on any
  $d$-dimensional open cube $Q$ of side length $L > 0$.
* `DirichletLaplacian.exists_openCube_subset_of_isOpen_nonempty`,
  `DirichletLaplacian.exists_subset_openCube_of_isBounded`: inner and outer open cube enclosures
  for nonempty open and bounded open sets in $\mathbb{R}^d$.
* `DirichletLaplacian.exists_courantHilbert_bounds_dirichletVariationalEigenvalue`,
  `DirichletLaplacian.exists_courantHilbert_bounds_of_hilbertBasis`,
  `DirichletLaplacian.exists_courantHilbert_ratio_bounds_of_hilbertBasis`,
  `DirichletLaplacian.exists_laplacian_hilbertBasis_courantHilbert_bounds`: global two-sided
  Courant–Hilbert Weyl bounds and consecutive eigenvalue ratio enclosures on arbitrary nonempty
  bounded open domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$).
* `DirichletLaplacian.dirichletVariationalEigenvalue_unitSquareDomain_one`,
  `DirichletLaplacian.unitSquareDomain_courantHilbert_witness`,
  `DirichletLaplacian.dirichletVariationalEigenvalue_top_eq_zero`,
  `DirichletLaplacian.not_exists_courantHilbert_lower_bound_top`: concrete non-vacuity witness on
  $(0, 1)^2$ and sharpness witness on $\Omega = \mathbb{R}^d$ (in particular $\mathbb{R}^1$)
  showing boundedness is essential.
-/

public section

noncomputable section

namespace DirichletLaplacian

open Bornology Filter _root_.MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Variational Identification for Weak $H^1_0(\Omega)$ Dirichlet Eigenbases -/

section EigenbasisIdentification

private theorem dirichletBilin_of_hilbertBasis {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (k : ℕ) (v : W1p0 volume Ω 2) :
    dirichletBilin (u k) v = κ k * basis.repr (W1p.value (v : W1p volume Ω 2)) k := by
  rw [dirichletBilin_eq_energyFormH1, heig k v, basis.repr_apply_apply]

private theorem dirichletBilin_basis_basis {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (j k : ℕ) :
    dirichletBilin (u j) (u k) = if j = k then κ j else 0 := by
  rw [dirichletBilin_of_hilbertBasis basis heig j (u k), hval k, basis.repr_apply_apply,
    orthonormal_iff_ite.1 basis.orthonormal j k]
  split_ifs <;> ring

private def gradL (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    W1p0 volume Ω 2 →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap.comp
    (w1p0Submodule volume Ω 2).toSubmodule.subtype

private theorem gradL_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (x : W1p0 volume Ω 2) :
    gradL d Ω x = W1p.gradient (x : W1p volume Ω 2) := by
  simp only [gradL, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, W1p.gradientL_apply]

private theorem dirichletBilin_eq_gradL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (x y : W1p0 volume Ω 2) : dirichletBilin x y = ⟪gradL d Ω x, gradL d Ω y⟫_ℝ := by
  rw [dirichletBilin_def, gradL_apply, gradL_apply]

private theorem inner_add_neg_one_smul_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    ⟪x + (-1 : ℝ) • y, x + (-1 : ℝ) • y⟫_ℝ = ⟪x, x⟫_ℝ - 2 * ⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ := by
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm y x]
  ring

private theorem dirichletEnergy_add_neg_smul_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v w : W1p0 volume Ω 2) :
    dirichletEnergy (v + (-1 : ℝ) • w) =
      dirichletEnergy v - 2 * dirichletBilin v w + dirichletBilin w w := by
  have hgrad : gradL d Ω (v + (-1 : ℝ) • w) = gradL d Ω v + (-1 : ℝ) • gradL d Ω w := by
    simp only [map_add, map_smul]
  rw [← dirichletBilin_self, dirichletBilin_eq_gradL, hgrad, inner_add_neg_one_smul_self,
    ← dirichletBilin_eq_gradL, ← dirichletBilin_eq_gradL, ← dirichletBilin_eq_gradL,
    dirichletBilin_self, dirichletBilin_self]

private theorem dirichletBilin_sum_smul_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → W1p0 volume Ω 2) (v : W1p0 volume Ω 2) :
    dirichletBilin (∑ k ∈ s, c k • f k) v = ∑ k ∈ s, c k * dirichletBilin (f k) v := by
  simp_rw [dirichletBilin_eq_gradL, map_sum, map_smul, sum_inner, real_inner_smul_left]

private theorem dirichletBilin_sum_smul_right {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : W1p0 volume Ω 2) (f : ι → W1p0 volume Ω 2) :
    dirichletBilin v (∑ k ∈ s, c k • f k) = ∑ k ∈ s, c k * dirichletBilin v (f k) := by
  rw [dirichletBilin_comm, dirichletBilin_sum_smul_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dirichletBilin_comm]

/-- **Bessel-type Dirichlet energy inequality**: for any weak $H^1_0(\Omega)$ Dirichlet eigenbasis
$(e_k, \kappa_k, u_k)$ and any $v \in H^1_0(\Omega)$, the partial energy sum
$\sum_{k < N} \kappa_k \langle e_k, v \rangle_{L^2(\Omega)}^2$ is bounded above by the Dirichlet
energy $\mathcal{E}_\Omega(v)$. -/
theorem bessel_dirichletEnergy_sum_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (v : W1p0 volume Ω 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, κ k * (basis.repr (W1p.value (v : W1p volume Ω 2)) k) ^ 2 ≤
      dirichletEnergy v := by
  let c : ℕ → ℝ := fun k ↦ basis.repr (W1p.value (v : W1p volume Ω 2)) k
  let w : W1p0 volume Ω 2 := ∑ k ∈ Finset.range N, c k • u k
  have hvw : dirichletBilin v w = ∑ k ∈ Finset.range N, κ k * (c k) ^ 2 := by
    rw [dirichletBilin_sum_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dirichletBilin_comm, dirichletBilin_of_hilbertBasis basis heig k v]
    dsimp only [c]
    ring
  have hww : dirichletBilin w w = ∑ k ∈ Finset.range N, κ k * (c k) ^ 2 := by
    rw [dirichletBilin_sum_smul_left]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [dirichletBilin_sum_smul_right]
    simp_rw [dirichletBilin_basis_basis basis hval heig j]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
      (fun h ↦ (h hj).elim)]
    simp only [↓reduceIte]
    ring
  have hdiff : dirichletEnergy (v + (-1 : ℝ) • w) =
      dirichletEnergy v - ∑ k ∈ Finset.range N, κ k * (c k) ^ 2 := by
    rw [dirichletEnergy_add_neg_smul_eq v w, hvw, hww]
    ring
  linarith [dirichletEnergy_nonneg (v + (-1 : ℝ) • w), hdiff]

private theorem linearIndependent_hilbertBasis_u {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {u : ℕ → W1p0 volume Ω 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k) (m : ℕ) :
    LinearIndependent ℝ (fun j : Fin m ↦ u j) := by
  refine linearIndependent_of_almostOrthonormalL2 (ε₀ := 0) le_rfl (by simp) fun j k ↦ ?_
  rw [dirichletL2Inner_def, hval j, hval k, orthonormal_iff_ite.1 basis.orthonormal j.1 k.1]
  have hjk : (j.1 = k.1) ↔ j = k := ⟨Fin.ext, congrArg Fin.val⟩
  simp [hjk]

private theorem exists_mem_inter_ker_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : Submodule ℝ V} [FiniteDimensional ℝ L] {m : ℕ} (hm : m < Module.finrank ℝ L)
    (F : V →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ w ∈ L, w ≠ 0 ∧ w ∈ LinearMap.ker F := by
  let G : L →ₗ[ℝ] (Fin m → ℝ) := F.comp L.subtype
  have hrg : Module.finrank ℝ (LinearMap.range G) ≤ m :=
    (Submodule.finrank_le _).trans_eq (by simp)
  have hkerG : 0 < Module.finrank ℝ (LinearMap.ker G) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker G
    omega
  have : Nontrivial (LinearMap.ker G) := Module.nontrivial_of_finrank_pos (R := ℝ) hkerG
  obtain ⟨⟨⟨w, hwL⟩, hwG⟩, hwne⟩ := exists_ne (0 : LinearMap.ker G)
  exact ⟨w, hwL, fun h ↦ hwne (Subtype.ext (Subtype.ext h)),
    by simpa [G, LinearMap.mem_ker] using hwG⟩

/-- **Variational identification for weak $H^1_0(\Omega)$ Dirichlet eigenbases**: if $(e_k)$ is a
Hilbert basis of $L^2(\Omega)$ represented by weak $H^1_0(\Omega)$ eigenfunctions $u_k$ with
nondecreasing eigenvalues $\kappa_k$, then $\lambda_{n+1}(\Omega) = \kappa_n$ for every
$n \in \mathbb{N}$. -/
theorem dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hmono : Monotone κ)
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (n : ℕ) :
    dirichletVariationalEigenvalue Ω (n + 1) = κ n := by
  let Φ : Fin (n + 1) → W1p0 volume Ω 2 := fun j ↦ u j
  have hli := linearIndependent_hilbertBasis_u basis hval (n + 1)
  let L : Submodule ℝ (W1p0 volume Ω 2) := Submodule.span ℝ (Set.range Φ)
  have hfin : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  have hrank : Module.finrank ℝ L = n + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hupper_fun : ∀ w ∈ L, w ≠ 0 → dirichletRayleighQuotient w ≤ κ n := fun w hwL hw0 ↦ by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hwL
    have hL2 : dirichletL2NormSq (∑ j : Fin (n + 1), c j • Φ j) =
        ∑ j : Fin (n + 1), (c j) ^ 2 := by
      rw [← dirichletL2Inner_self, dirichletL2Inner_def, ← W1p0.valueL_apply, map_sum]
      simp_rw [map_smul, W1p0.valueL_apply, Φ, hval]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, inner_sum]
      simp_rw [real_inner_smul_right, orthonormal_iff_ite.1 basis.orthonormal j.1]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
          simp [show j.1 ≠ k.1 from fun h ↦ hkj (Fin.ext h.symm)])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp [sq]
    have hEn : dirichletEnergy (∑ j : Fin (n + 1), c j • Φ j) =
        ∑ j : Fin (n + 1), κ j * (c j) ^ 2 := by
      rw [← dirichletBilin_self, dirichletBilin_sum_smul_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dirichletBilin_sum_smul_right]
      simp_rw [Φ, dirichletBilin_basis_basis basis hval heig j.1]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
          simp [show j.1 ≠ k.1 from fun h ↦ hkj (Fin.ext h.symm)])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp only [↓reduceIte]; ring
    have hEn_le : dirichletEnergy (∑ j : Fin (n + 1), c j • Φ j) ≤
        κ n * dirichletL2NormSq (∑ j : Fin (n + 1), c j • Φ j) := by
      rw [hEn, hL2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hmono (Nat.le_of_lt_succ j.isLt)) (sq_nonneg _)
    rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.2 hw0)]
    exact hEn_le
  have hupper : dirichletVariationalEigenvalue Ω (n + 1) ≤ κ n :=
    dirichletVariationalEigenvalue_le_of_finrank (Nat.succ_pos n) hrank hupper_fun
  have hbdd : BddAbove {m : ℝ | ∃ (F : W1p0 volume Ω 2 →ₗ[ℝ] (Fin ((n + 1) - 1) → ℝ)),
      (LinearMap.ker F : Set (W1p0 volume Ω 2)).Nontrivial ∧
      subspaceRayleighInf (LinearMap.ker F) = m} := by
    refine ⟨κ n, ?_⟩
    rintro _ ⟨F, _, rfl⟩
    obtain ⟨w, hwL, hw0, hwF⟩ :=
      exists_mem_inter_ker_ne_zero (L := L) (by rw [hrank]; omega) F
    exact (subspaceRayleighInf_le hwF hw0).trans (hupper_fun w hwL hw0)
  let F : W1p0 volume Ω 2 →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v j ↦ basis.repr (W1p.value (v : W1p volume Ω 2)) j
      map_add' := fun v₁ v₂ ↦ by
        ext j
        simp only [← W1p0.valueL_apply, map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun r v ↦ by
        ext j
        simp only [← W1p0.valueL_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] }
  have hun_ne : u n ≠ 0 := by
    refine dirichletL2NormSq_pos_iff.1 ?_
    rw [dirichletL2NormSq_def, hval n, basis.orthonormal.1 n]
    norm_num
  have hun_ker : u n ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker]
    ext j
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, hval n, basis.repr_self, Pi.zero_apply]
    have hjn : (n : ℕ) ≠ j.1 := j.isLt.ne'
    simp [hjn]
  have hker_nontriv : (LinearMap.ker F : Set (W1p0 volume Ω 2)).Nontrivial :=
    ⟨u n, hun_ker, 0, (LinearMap.ker F).zero_mem, hun_ne⟩
  have hinf_ge : κ n ≤ subspaceRayleighInf (LinearMap.ker F) := by
    refine le_subspaceRayleighInf hker_nontriv fun v hvF hv0 ↦ ?_
    rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hv0)]
    let f := W1p.value (v : W1p volume Ω 2)
    have hc_lt : ∀ k : ℕ, k < n → basis.repr f k = 0 := fun k hk ↦ by
      have hvFj := congrFun (LinearMap.mem_ker.1 hvF) ⟨k, hk⟩
      simpa [F, f] using hvFj
    have hsum_le : ∀ N : ℕ,
        κ n * ∑ k ∈ Finset.range N, (basis.repr f k) ^ 2 ≤ dirichletEnergy v := fun N ↦ by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
        (bessel_dirichletEnergy_sum_le basis hval heig v N)
      by_cases hk : k < n
      · have h0 : basis.repr (W1p.value (v : W1p volume Ω 2)) k = 0 := hc_lt k hk
        change κ n * (basis.repr (W1p.value (v : W1p volume Ω 2)) k) ^ 2 ≤
          κ k * (basis.repr (W1p.value (v : W1p volume Ω 2)) k) ^ 2
        simp [h0]
      · exact mul_le_mul_of_nonneg_right (hmono (not_lt.1 hk)) (sq_nonneg _)
    have hparseval := basis.hasSum_norm_sq_inner f
    have hsum_eq : (fun N : ℕ ↦ κ n * ∑ k ∈ Finset.range N, (basis.repr f k) ^ 2) =
        fun N : ℕ ↦ κ n * ∑ k ∈ Finset.range N, ‖⟪basis k, f⟫_ℝ‖ ^ 2 := by
      ext N
      refine congrArg (κ n * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have htend : Tendsto (fun N : ℕ ↦ κ n * ∑ k ∈ Finset.range N, (basis.repr f k) ^ 2)
        atTop (𝓝 (κ n * dirichletL2NormSq v)) := by
      rw [hsum_eq, dirichletL2NormSq_def]
      exact tendsto_const_nhds.mul hparseval.tendsto_sum_nat
    exact le_of_tendsto htend (Eventually.of_forall hsum_le)
  refine le_antisymm hupper ?_
  rw [dirichletVariationalEigenvalue_def]
  exact hinf_ge.trans (le_csSup hbdd ⟨F, hker_nontriv, rfl⟩)

end EigenbasisIdentification

/-! ### Exact Variational Identification and Courant–Hilbert Weyl Bounds on Open Boxes -/

section BoxAndCubeBounds

/-- Variational identification of `TauCeti.PDE.dirichletVariationalEigenvalue` on an arbitrary
nonempty open coordinate box along any nondecreasing $\mathbb{N}$-enumeration `e` of
`TauCeti.PDE.openBoxDirichletEigenvalue`. -/
theorem dirichletVariationalEigenvalue_openBox_succ_eq {d : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    dirichletVariationalEigenvalue (openBox a b) (n + 1) =
      (openBoxDirichletEigenvalue a b ∘ e) n := by
  let B₀ := openBoxSineHilbertBasis hab
  let B : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d))))) :=
    HilbertBasis.mk (B₀.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, B₀.dense_span])
  have hB : ∀ k, B k = B₀ (e k) := fun k ↦ by
    simp only [B, HilbertBasis.coe_mk, Function.comp_apply]
  choose u hu_val hu_eig using fun k ↦ exists_w1p0_openBoxSineHilbertBasis hab (e k)
  refine dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis B hmono
    (fun k ↦ (hu_val k).trans (hB k).symm) (fun k v ↦ ?_) n
  rw [hu_eig k v, hu_val k, ← hB k, Function.comp_apply]

/-- Existence of a monotone $\mathbb{N}$-enumeration of the open-box Dirichlet sine Hilbert basis
matching `TauCeti.PDE.dirichletVariationalEigenvalue` at every index `n + 1`. -/
theorem exists_openBox_dirichletVariationalEigenvalue_eq {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ (e : ℕ ≃ (Fin d → ℕ))
      (B : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))))),
      Monotone (openBoxDirichletEigenvalue a b ∘ e) ∧
      Tendsto (openBoxDirichletEigenvalue a b ∘ e) atTop atTop ∧
      (∀ n, B n = openBoxSineHilbertBasis hab (e n)) ∧
      ∀ n, dirichletVariationalEigenvalue (openBox a b) (n + 1) =
        (openBoxDirichletEigenvalue a b ∘ e) n := by
  obtain ⟨e, B, hmono, htend, hB, _⟩ := exists_openBoxSineHilbertBasis_nat_monotone hab
  exact ⟨e, B, hmono, htend, hB, fun n ↦ dirichletVariationalEigenvalue_openBox_succ_eq hab hmono n⟩

private theorem openBoxDirichletEigenvalue_cube_eq {d : ℕ}
    {a b : Fin d → ℝ} {L : ℝ} (hcube : ∀ i, b i - a i = L) (k : Fin d → ℕ) :
    openBoxDirichletEigenvalue a b k =
      (Real.pi / L) ^ 2 * ∑ i : Fin d, ((k i + 1 : ℕ) : ℝ) ^ 2 := by
  rw [openBoxDirichletEigenvalue_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcube i]
  ring

/-- **Lower Courant–Hilbert Weyl bound on an open cube**: for an open cube `openBox a b` in
$\mathbb{R}^d$ ($d \ge 1$) of side length $L > 0$ and any monotone enumeration `e` of its Dirichlet
eigenvalues, $(\pi / L)^2 (n + 1)^{2/d} \le (\lambda \circ e)(n)$ for every $n \in \mathbb{N}$. -/
theorem openBox_cube_eigenvalue_lower_bound {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (hcube : ∀ i, b i - a i = L)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤
      (openBoxDirichletEigenvalue a b ∘ e) n := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hpiL_pos : 0 < (Real.pi / L) ^ 2 := sq_pos_of_pos (div_pos Real.pi_pos hL)
  let R : ℝ := ∑ i : Fin d, ((e n i + 1 : ℕ) : ℝ) ^ 2
  have hR_ge : (1 : ℝ) ≤ R := by
    have h0 : (1 : ℝ) ≤ ((e n ⟨0, NeZero.pos d⟩ + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((e n ⟨0, NeZero.pos d⟩ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      nlinarith
    exact h0.trans (Finset.single_le_sum (f := fun i : Fin d ↦ ((e n i + 1 : ℕ) : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, NeZero.pos d⟩ : Fin d)))
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
  let M : ℕ := Nat.floor (Real.sqrt R)
  let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range M
  have hinj : Set.InjOn e (Finset.range (n + 1) : Set ℕ) := e.injective.injOn
  have hmaps : MapsTo e (Finset.range (n + 1)) box := fun j hj ↦ by
    have hj_le : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hlam : (openBoxDirichletEigenvalue a b ∘ e) j ≤
        (openBoxDirichletEigenvalue a b ∘ e) n := hmono hj_le
    simp only [Function.comp_apply, openBoxDirichletEigenvalue_cube_eq hcube] at hlam
    have hsum_le : ∑ i : Fin d, ((e j i + 1 : ℕ) : ℝ) ^ 2 ≤ R :=
      le_of_mul_le_mul_left hlam hpiL_pos
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, ← Nat.succ_le_iff]
    have hi_sq : ((e j i + 1 : ℕ) : ℝ) ^ 2 ≤ R :=
      (Finset.single_le_sum (f := fun m : Fin d ↦ ((e j m + 1 : ℕ) : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum_le
    exact Nat.le_floor (Real.le_sqrt_of_sq_le hi_sq)
  have hcard : n + 1 ≤ box.card := by
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn e hmaps hinj
  have hbox_card : box.card = M ^ d := by
    simp [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_range]
  have hpow : (n + 1 : ℝ) ≤ (M : ℝ) ^ d := by
    exact_mod_cast hcard.trans_eq hbox_card
  have hM_le : (M : ℝ) ≤ Real.sqrt R := Nat.floor_le (Real.sqrt_nonneg R)
  have hsqrt_pow : (n + 1 : ℝ) ≤ R ^ ((d : ℝ) / 2) := by
    have h1 : (n + 1 : ℝ) ≤ (Real.sqrt R) ^ d :=
      hpow.trans (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le d)
    have h2 : (Real.sqrt R) ^ d = R ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
      congr 1
      ring
    exact h1.trans_eq h2
  have hrpow : (n + 1 : ℝ) ^ (2 / (d : ℝ)) ≤ R := by
    have h1 := Real.rpow_le_rpow (by positivity) hsqrt_pow (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
    have h2 : (R ^ ((d : ℝ) / 2)) ^ (2 / (d : ℝ)) = R := by
      rw [← Real.rpow_mul hR_pos.le, show ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 by
        field_simp [hd_pos.ne'], Real.rpow_one]
    exact h1.trans_eq h2
  rw [Function.comp_apply, openBoxDirichletEigenvalue_cube_eq hcube]
  exact mul_le_mul_of_nonneg_left hrpow hpiL_pos.le

/-- **Upper Courant–Hilbert Weyl bound on an open cube**: for an open cube `openBox a b` in
$\mathbb{R}^d$ ($d \ge 1$) of side length $L > 0$ and any monotone enumeration `e` of its Dirichlet
eigenvalues, $(\lambda \circ e)(n) \le 4 d (\pi / L)^2 (n + 1)^{2/d}$ for every
$n \in \mathbb{N}$. -/
theorem openBox_cube_eigenvalue_upper_bound {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (hcube : ∀ i, b i - a i = L)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    (openBoxDirichletEigenvalue a b ∘ e) n ≤
      4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hpiL_nn : 0 ≤ (Real.pi / L) ^ 2 := (sq_pos_of_pos (div_pos Real.pi_pos hL)).le
  have hn1_ge : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  let x : ℝ := (n + 1 : ℝ) ^ (1 / (d : ℝ))
  have hx_ge : (1 : ℝ) ≤ x := Real.one_le_rpow hn1_ge (by positivity)
  let M : ℕ := Nat.floor x + 1
  have hx_lt_M : x < (M : ℝ) := by
    dsimp only [M]
    push_cast
    exact Nat.lt_floor_add_one x
  have hn1_lt_pow : (n + 1 : ℝ) < (M : ℝ) ^ d := by
    have h1 : x ^ d < (M : ℝ) ^ d := pow_lt_pow_left₀ hx_lt_M (by positivity) (NeZero.ne d)
    have h2 : x ^ d = (n + 1 : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n + 1),
        one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    exact h2 ▸ h1
  have hn_lt_Md : n < M ^ d := by
    have hn1_lt_Md : n + 1 < M ^ d := by exact_mod_cast hn1_lt_pow
    omega
  let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range M
  have hcard_lt : ((Finset.range n).image e).card < box.card := by
    have hbox_card : box.card = M ^ d := by
      simp [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_range]
    rw [hbox_card]
    exact (Finset.card_image_le.trans (Finset.card_range n).le).trans_lt hn_lt_Md
  obtain ⟨k, hk_box, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  let j : ℕ := e.symm k
  have hj_ge : n ≤ j := by
    by_contra hj_lt
    push Not at hj_lt
    exact hk_not (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj_lt, e.apply_symm_apply k⟩)
  have he_le : (openBoxDirichletEigenvalue a b ∘ e) n ≤ openBoxDirichletEigenvalue a b k := by
    simpa [j] using hmono hj_ge
  have hk_lt_M : ∀ i : Fin d, k i < M := by
    simpa [box, Fintype.mem_piFinset, Finset.mem_range] using hk_box
  have hM_le_2x : (M : ℝ) ≤ 2 * x := by
    have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by positivity)
    dsimp only [M]
    push_cast
    linarith
  have hterm_le : ∀ i : Fin d, ((k i + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
    intro i
    have hki_le : ((k i + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (hk_lt_M i)
    have hki_2x : ((k i + 1 : ℕ) : ℝ) ≤ 2 * x := hki_le.trans hM_le_2x
    have hsq : ((k i + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * x) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hki_2x 2
    have hx_sq : x ^ 2 = (n + 1 : ℝ) ^ (2 / (d : ℝ)) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n + 1)]
      congr 1
      ring
    nlinarith [hx_sq]
  have hsum_le : ∑ i : Fin d, ((k i + 1 : ℕ) : ℝ) ^ 2 ≤
      (d : ℝ) * (4 * ((n + 1 : ℝ) ^ (2 / (d : ℝ)))) := by
    calc ∑ i : Fin d, ((k i + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ _i : Fin d, 4 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (d : ℝ) * (4 * ((n + 1 : ℝ) ^ (2 / (d : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc (openBoxDirichletEigenvalue a b ∘ e) n
      ≤ openBoxDirichletEigenvalue a b k := he_le
    _ = (Real.pi / L) ^ 2 * ∑ i : Fin d, ((k i + 1 : ℕ) : ℝ) ^ 2 :=
        openBoxDirichletEigenvalue_cube_eq hcube k
    _ ≤ (Real.pi / L) ^ 2 * ((d : ℝ) * (4 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left hsum_le hpiL_nn
    _ = 4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by ring

/-- **Two-sided Courant–Hilbert Weyl bounds for `dirichletVariationalEigenvalue` on an open cube**:
$(\pi/L)^2 (n+1)^{2/d} \le \lambda_{n+1}(Q) \le 4 d (\pi/L)^2 (n+1)^{2/d}$. -/
theorem dirichletVariationalEigenvalue_openBox_cube_bounds {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (hcube : ∀ i, b i - a i = L) (n : ℕ) :
    (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤
      dirichletVariationalEigenvalue (openBox a b) (n + 1) ∧
    dirichletVariationalEigenvalue (openBox a b) (n + 1) ≤
      4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  have hab : ∀ i, a i < b i := fun i ↦ sub_pos.1 (by rw [hcube i]; exact hL)
  obtain ⟨e, _, hmono, _, _, heq⟩ := exists_openBox_dirichletVariationalEigenvalue_eq hab
  rw [heq n]
  exact ⟨openBox_cube_eigenvalue_lower_bound hL hcube hmono n,
    openBox_cube_eigenvalue_upper_bound hL hcube hmono n⟩

end BoxAndCubeBounds

/-! ### Global Courant–Hilbert Weyl Bounds on Arbitrary Nonempty Bounded Open Domains -/

section GlobalWeylBounds

/-- Every nonempty open set $\Omega \subseteq \mathbb{R}^d$ contains a nonempty open coordinate
cube `openBox a b ≤ Ω` of positive side length $L > 0$. -/
theorem exists_openCube_subset_of_isOpen_nonempty {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (a b : Fin d → ℝ) (L : ℝ), 0 < L ∧ (∀ i, b i - a i = L) ∧ openBox a b ≤ Ω := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  let r : ℝ := ε / ((d : ℝ) + 1)
  have hr : 0 < r := by positivity
  refine ⟨fun i ↦ x₀ i - r, fun i ↦ x₀ i + r, 2 * r, by positivity, fun i ↦ by ring,
    fun x hx ↦ hball ?_⟩
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  refine (Real.sqrt_lt' hε).2 ?_
  have hterm : ∀ i : Fin d, ‖(x - x₀) i‖ ^ 2 ≤ r ^ 2 := fun i ↦ by
    have hxi := (mem_openBox_iff _ _ _).1 hx i
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    exact sq_le_sq.2 (by rw [abs_of_pos hr]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have hsum : ∑ i : Fin d, ‖(x - x₀) i‖ ^ 2 ≤ (d : ℝ) * r ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hlt : (d : ℝ) * r ^ 2 < ε ^ 2 := by
    have hr_sq : r ^ 2 * ((d : ℝ) + 1) ^ 2 = ε ^ 2 := by
      dsimp only [r]
      field_simp
    have hdl : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    calc (d : ℝ) * r ^ 2
        < ((d : ℝ) + 1) ^ 2 * r ^ 2 := mul_lt_mul_of_pos_right hdl (sq_pos_of_pos hr)
      _ = ε ^ 2 := by linarith
  exact hsum.trans_lt hlt

/-- Every bounded open set $\Omega \subseteq \mathbb{R}^d$ is contained in a nonempty open
coordinate cube `Ω ≤ openBox a b` of positive side length $L > 0$. -/
theorem exists_subset_openCube_of_isBounded {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (a b : Fin d → ℝ) (L : ℝ), 0 < L ∧ (∀ i, b i - a i = L) ∧ Ω ≤ openBox a b := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hΩ
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by positivity
  refine ⟨fun _ ↦ -r, fun _ ↦ r, 2 * r, by positivity, fun _ ↦ by ring,
    fun x hx ↦ (mem_openBox_iff _ _ _).2 fun i ↦ ?_⟩
  have hnorm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hx
  have hi : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hlt : |x i| < r :=
    hi.trans_lt (hnorm.trans_lt (lt_add_of_le_of_pos (le_max_left R 0) zero_lt_one))
  exact abs_lt.1 hlt

/-- **Global Courant–Hilbert Weyl bounds for `dirichletVariationalEigenvalue`**: for any nonempty
bounded open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), there exist constants
$e_1, e_2 > 0$ such that $e_1 (n + 1)^{2/d} \le \lambda_{n+1}(\Omega) \le e_2 (n + 1)^{2/d}$ for
all $n \in \mathbb{N}$. -/
theorem exists_courantHilbert_bounds_dirichletVariationalEigenvalue {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ n : ℕ,
      e₁ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ dirichletVariationalEigenvalue Ω (n + 1) ∧
      dirichletVariationalEigenvalue Ω (n + 1) ≤ e₂ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  obtain ⟨a₁, b₁, L₁, hL₁, hcube₁, hsub₁⟩ := exists_openCube_subset_of_isOpen_nonempty hOmega_ne
  obtain ⟨a₂, b₂, L₂, hL₂, hcube₂, hsub₂⟩ := exists_subset_openCube_of_isBounded hOmega_bdd
  have hQ₁_ne : (openBox a₁ b₁ : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    (nonempty_openBox_iff a₁ b₁).2 fun i ↦ sub_pos.1 (by rw [hcube₁ i]; exact hL₁)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  refine ⟨(Real.pi / L₂) ^ 2, 4 * (d : ℝ) * (Real.pi / L₁) ^ 2,
    sq_pos_of_pos (div_pos Real.pi_pos hL₂),
    mul_pos (mul_pos (by positivity) hd_pos) (sq_pos_of_pos (div_pos Real.pi_pos hL₁)),
    fun n ↦ ?_⟩
  have hlow := (dirichletVariationalEigenvalue_openBox_cube_bounds hL₂ hcube₂ n).1.trans
    (dirichletVariationalEigenvalue_anti_domain hsub₂ hOmega_ne (n + 1))
  have hhigh := (dirichletVariationalEigenvalue_anti_domain hsub₁ hQ₁_ne (n + 1)).trans
    (dirichletVariationalEigenvalue_openBox_cube_bounds hL₁ hcube₁ n).2
  exact ⟨hlow, hhigh⟩

/-- **Global Courant–Hilbert Weyl bounds for any weak Dirichlet eigenbasis**: on any nonempty
bounded open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), any monotone weak $H^1_0(\Omega)$
Dirichlet eigenbasis $(\kappa_n)$ satisfies $e_1 (n + 1)^{2/d} \le \kappa_n \le e_2 (n + 1)^{2/d}$
for all $n \in \mathbb{N}$ with constants $e_1, e_2 > 0$. -/
theorem exists_courantHilbert_bounds_of_hilbertBasis {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hmono : Monotone κ)
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ n : ℕ,
      e₁ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ κ n ∧
      κ n ≤ e₂ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  obtain ⟨e₁, e₂, he₁, he₂, hbounds⟩ :=
    exists_courantHilbert_bounds_dirichletVariationalEigenvalue hOmega_ne hOmega_bdd
  refine ⟨e₁, e₂, he₁, he₂, fun n ↦ ?_⟩
  rw [← dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis basis hmono hval heig n]
  exact hbounds n

/-- **Consecutive eigenvalue ratio bounds**: for any monotone weak $H^1_0(\Omega)$ Dirichlet
eigenbasis on a nonempty bounded open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), there
exist $e_1, e_2 > 0$ such that for every $n \in \mathbb{N}$,
$(e_1/e_2) (1/2)^{2/d} \le (e_1/e_2) ((n+1)/(n+2))^{2/d} \le \kappa_n / \kappa_{n+1} \le 1 \le
e_2/e_1$. -/
theorem exists_courantHilbert_ratio_bounds_of_hilbertBasis {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hmono : Monotone κ)
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ n : ℕ,
      (e₁ / e₂) * (1 / 2 : ℝ) ^ (2 / (d : ℝ)) ≤
        (e₁ / e₂) * (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ))) ∧
      (e₁ / e₂) * (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ))) ≤ κ n / κ (n + 1) ∧
      κ n / κ (n + 1) ≤ 1 ∧
      κ n / κ (n + 1) ≤ e₂ / e₁ := by
  obtain ⟨e₁, e₂, he₁, he₂, hbounds⟩ :=
    exists_courantHilbert_bounds_of_hilbertBasis hOmega_ne hOmega_bdd basis hmono hval heig
  refine ⟨e₁, e₂, he₁, he₂, fun n ↦ ?_⟩
  have hκ_pos : ∀ k : ℕ, 0 < κ k := fun k ↦
    lt_of_lt_of_le (mul_pos he₁ (Real.rpow_pos_of_pos (by positivity) _)) (hbounds k).1
  have hhalf : (1 / 2 : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith
  have hpow_le : (1 / 2 : ℝ) ^ (2 / (d : ℝ)) ≤ ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hhalf (by positivity)
  have h1 : (e₁ / e₂) * (1 / 2 : ℝ) ^ (2 / (d : ℝ)) ≤
      (e₁ / e₂) * (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ))) :=
    mul_le_mul_of_nonneg_left hpow_le (div_pos he₁ he₂).le
  have h2 : (e₁ / e₂) * (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ))) ≤ κ n / κ (n + 1) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      show (e₁ / e₂) * (((n + 1 : ℝ) ^ (2 / (d : ℝ))) / ((n + 2 : ℝ) ^ (2 / (d : ℝ)))) =
        (e₁ * ((n + 1 : ℝ) ^ (2 / (d : ℝ)))) / (e₂ * ((n + 2 : ℝ) ^ (2 / (d : ℝ)))) by ring]
    rw [div_le_div_iff₀ (by positivity) (hκ_pos (n + 1))]
    have hupper_next : κ (n + 1) ≤ e₂ * ((n + 2 : ℝ) ^ (2 / (d : ℝ))) := by
      simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using (hbounds (n + 1)).2
    exact mul_le_mul (hbounds n).1 hupper_next (hκ_pos (n + 1)).le (hκ_pos n).le
  have h3 : κ n / κ (n + 1) ≤ 1 := div_le_one_of_le₀ (hmono (Nat.le_succ n)) (hκ_pos (n + 1)).le
  have h0 := hbounds 0
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
  have he_le : (1 : ℝ) ≤ e₂ / e₁ := (one_le_div he₁).2 (h0.1.trans h0.2)
  exact ⟨h1, h2, h3, h3.trans he_le⟩

/-- **Existence of a weak Dirichlet Laplacian eigenbasis satisfying Courant–Hilbert Weyl bounds**:
combines `TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone` with the
global Courant–Hilbert bounds and variational identification on any nonempty bounded open domain
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem exists_laplacian_hilbertBasis_courantHilbert_bounds {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume Ω 2) (e₁ e₂ : ℝ),
      0 < κ 0 ∧ Monotone κ ∧ Tendsto κ atTop atTop ∧ 0 < e₁ ∧ 0 < e₂ ∧
      (∀ k, W1p.value (u k : W1p volume Ω 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Ω 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
          κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ) ∧
      (∀ n : ℕ, dirichletVariationalEigenvalue Ω (n + 1) = κ n ∧
        e₁ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ κ n ∧
        κ n ≤ e₂ * ((n + 1 : ℝ) ^ (2 / (d : ℝ)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
    hOmega_bdd hOmega_ne).elim fun basis h ↦ h.elim fun κ h ↦ h.elim fun u h ↦ ?_
  have heig' : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ := fun k v ↦ by
    simpa only [h.2.2.2.2.1 k] using h.2.2.2.2.2.1 k v
  obtain ⟨e₁, e₂, he₁, he₂, hbounds⟩ :=
    exists_courantHilbert_bounds_of_hilbertBasis hOmega_ne hOmega_bdd basis
      h.2.1 h.2.2.2.2.1 heig'
  refine ⟨basis, κ, u, e₁, e₂, h.1, h.2.1, h.2.2.1, he₁, he₂,
    h.2.2.2.2.1, heig', fun n ↦ ⟨?_, hbounds n⟩⟩
  exact dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis basis h.2.1 h.2.2.2.2.1 heig' n

end GlobalWeylBounds

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Exact principal variational Dirichlet eigenvalue on `TauCeti.PDE.unitSquareDomain`:
$\lambda_1((0, 1)^2) = 2 \pi^2$. -/
theorem dirichletVariationalEigenvalue_unitSquareDomain_one :
    dirichletVariationalEigenvalue unitSquareDomain 1 = 2 * Real.pi ^ 2 := by
  obtain ⟨hcoeff, hcoercive⟩ := exists_isCoercive_laplacian_of_isBounded (n := 1)
    (isBounded_openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1))
  rw [unitSquareDomain_def,
    dirichletVariationalEigenvalue_one_eq_firstDirichletEigenvalue hcoeff hcoercive
      ((nonempty_openBox_iff _ _).2 fun _ ↦ zero_lt_one),
    firstDirichletEigenvalue_laplacian_openBox (fun _ ↦ zero_lt_one) hcoeff hcoercive,
    Fin.sum_univ_two]
  simp only [sub_zero, div_one]
  ring

private theorem exists_openBox_cube_eigenbasis_bounds {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (hcube : ∀ i, b i - a i = L) :
    ∃ (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict
        (openBox a b : Set (EuclideanSpace ℝ (Fin d))))))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume (openBox a b) 2),
      Monotone κ ∧ Tendsto κ atTop atTop ∧
      (∀ k, W1p.value (u k : W1p volume (openBox a b) 2) = B k) ∧
      (∀ (k : ℕ) (v : W1p0 volume (openBox a b) 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume (openBox a b) 2)
            (v : W1p volume (openBox a b) 2) =
          κ k * ⟪B k, W1p.value (v : W1p volume (openBox a b) 2)⟫_ℝ) ∧
      ∀ n : ℕ,
        dirichletVariationalEigenvalue (openBox a b) (n + 1) = κ n ∧
        (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ κ n ∧
        κ n ≤ 4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  have hab : ∀ i, a i < b i := fun i ↦ sub_pos.1 (by rw [hcube i]; exact hL)
  refine (exists_openBox_dirichletVariationalEigenvalue_eq hab).elim fun e h ↦
    h.elim fun B h ↦ ?_
  have hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e) := h.1
  have htend : Tendsto (openBoxDirichletEigenvalue a b ∘ e) atTop atTop := h.2.1
  have hB : ∀ n, B n = openBoxSineHilbertBasis hab (e n) := h.2.2.1
  have hident : ∀ n : ℕ,
      dirichletVariationalEigenvalue (openBox a b) (n + 1) =
        (openBoxDirichletEigenvalue a b ∘ e) n := h.2.2.2
  have hex : ∀ k : ℕ, ∃ uk : W1p0 volume (openBox a b) 2,
      W1p.value (uk : W1p volume (openBox a b) 2) = B k ∧
      ∀ v : W1p0 volume (openBox a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (uk : W1p volume (openBox a b) 2)
            (v : W1p volume (openBox a b) 2) =
          (openBoxDirichletEigenvalue a b ∘ e) k *
            ⟪B k, W1p.value (v : W1p volume (openBox a b) 2)⟫_ℝ := fun k ↦ by
    obtain ⟨uk, huk_val, huk_eig⟩ := exists_w1p0_openBoxSineHilbertBasis hab (e k)
    exact ⟨uk, huk_val.trans (hB k).symm, fun v ↦ by
      rw [huk_eig v, huk_val, ← hB k]; rfl⟩
  choose u hu_val hu_eig using hex
  refine ⟨B, openBoxDirichletEigenvalue a b ∘ e, u, hmono, htend, hu_val, hu_eig, fun n ↦
    ⟨hident n, openBox_cube_eigenvalue_lower_bound hL hcube hmono n,
      openBox_cube_eigenvalue_upper_bound hL hcube hmono n⟩⟩

/-- **Concrete non-vacuity witness on `(0, 1)^2`**: `TauCeti.PDE.unitSquareDomain` admits a
monotone weak $H^1_0((0, 1)^2)$ Dirichlet eigenbasis $(B, \kappa, u)$ matching
`TauCeti.PDE.dirichletVariationalEigenvalue`, with $\kappa_0 = 2 \pi^2$ and explicit linear
Courant–Hilbert bounds $\pi^2 (n + 1) \le \lambda_{n+1}((0, 1)^2) \le 8 \pi^2 (n + 1)$ for every
$n \in \mathbb{N}$. -/
theorem unitSquareDomain_courantHilbert_witness :
    ∃ (B : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2),
      Monotone κ ∧ Tendsto κ atTop atTop ∧
      (∀ k, W1p.value (u k : W1p volume unitSquareDomain 2) = B k) ∧
      (∀ (k : ℕ) (v : W1p0 volume unitSquareDomain 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume unitSquareDomain 2)
            (v : W1p volume unitSquareDomain 2) =
          κ k * ⟪B k, W1p.value (v : W1p volume unitSquareDomain 2)⟫_ℝ) ∧
      κ 0 = 2 * Real.pi ^ 2 ∧
      ∀ n : ℕ,
        dirichletVariationalEigenvalue unitSquareDomain (n + 1) = κ n ∧
        Real.pi ^ 2 * (n + 1 : ℝ) ≤ κ n ∧
        κ n ≤ 8 * Real.pi ^ 2 * (n + 1 : ℝ) := by
  rw [unitSquareDomain_def]
  refine (exists_openBox_cube_eigenbasis_bounds
    (a := fun _ : Fin 2 ↦ (0 : ℝ)) (b := fun _ ↦ 1) zero_lt_one (fun _ ↦ sub_zero 1)).elim
    fun B h ↦ h.elim fun κ h ↦ h.elim fun u h ↦ ?_
  have hκ0 : κ 0 = 2 * Real.pi ^ 2 := by
    rw [← (h.2.2.2.2 0).1, zero_add, ← unitSquareDomain_def,
      dirichletVariationalEigenvalue_unitSquareDomain_one]
  refine ⟨B, κ, u, h.1, h.2.1, h.2.2.1, h.2.2.2.1, hκ0, fun n ↦ ?_⟩
  obtain ⟨hident, hlow, hhigh⟩ := h.2.2.2.2 n
  have hpow : (n + 1 : ℝ) ^ (2 / ((2 : ℕ) : ℝ)) = (n + 1 : ℝ) := by
    rw [Nat.cast_ofNat, div_self two_ne_zero, Real.rpow_one]
  rw [hpow, div_one] at hlow
  rw [hpow, Nat.cast_ofNat, div_one] at hhigh
  exact ⟨hident, hlow, hhigh.trans_eq (by ring)⟩

/-- **Vanishing of variational eigenvalues on the whole space**: for every $d \ge 1$ and
$n \in \mathbb{N}$, `dirichletVariationalEigenvalue ⊤ (n + 1) = 0`. -/
theorem dirichletVariationalEigenvalue_top_eq_zero {d : ℕ} [NeZero d] (n : ℕ) :
    dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (n + 1) = 0 := by
  refine le_antisymm ?_ (dirichletVariationalEigenvalue_nonneg _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  let C : ℝ := 4 * (d : ℝ) * Real.pi ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ)))
  have hC_pos : 0 < C :=
    mul_pos (mul_pos (mul_pos (by positivity) hd_pos) (sq_pos_of_pos Real.pi_pos))
      (Real.rpow_pos_of_pos (by positivity) _)
  let L : ℝ := Real.sqrt (C / ε) + 1
  have hL_pos : 0 < L := by positivity
  have hL_sq : C / ε < L ^ 2 := by
    have h1 : Real.sqrt (C / ε) < L := lt_add_one _
    have h2 : (Real.sqrt (C / ε)) ^ 2 < L ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_pos hC_pos hε).le] at h2
  have hbound_eps : C / L ^ 2 ≤ ε := by
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
    have := (div_lt_iff₀ hε).1 hL_sq
    linarith
  let Q := openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L)
  have hQ_ne : (Q : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    (nonempty_openBox_iff _ _).2 fun _ ↦ hL_pos
  have hanti := dirichletVariationalEigenvalue_anti_domain (Omega₁ := Q) (Omega₂ := ⊤)
    le_top hQ_ne (n + 1)
  have hcube := (dirichletVariationalEigenvalue_openBox_cube_bounds
    (a := fun _ : Fin d ↦ (0 : ℝ)) (b := fun _ ↦ L) hL_pos (fun _ ↦ sub_zero L) n).2
  have hrew : 4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) = C / L ^ 2 := by
    dsimp only [C]
    rw [div_pow]
    ring
  exact hanti.trans (hcube.trans (hrew ▸ hbound_eps))

/-- **Sharpness of boundedness on `EuclideanSpace ℝ (Fin 1)`**: on $\Omega = \mathbb{R}^1$
(`⊤`), $\lambda_1(\mathbb{R}^1) = 0$, refuting any positive lower Courant–Hilbert bound
$e_1 > 0$. -/
theorem not_exists_courantHilbert_lower_bound_top :
    dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) 1 = 0 ∧
    ¬ ∃ e₁ : ℝ, 0 < e₁ ∧ ∀ n : ℕ,
      e₁ * ((n + 1 : ℝ) ^ (2 / (1 : ℝ))) ≤
        dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) (n + 1) := by
  have hzero : dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) 1 = 0 :=
    dirichletVariationalEigenvalue_top_eq_zero 0
  refine ⟨hzero, fun ⟨e₁, he₁, hlow⟩ ↦ ?_⟩
  have h0 := hlow 0
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, hzero] at h0
  linarith

end Witnesses

end DirichletLaplacian

end
