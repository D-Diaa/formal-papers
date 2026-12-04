module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Cardinal
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.OddRegularity
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Local PHS Cardinal Extensions, Voronoi Blending, and Global RBF-FD Matrices

This module extends the canonical local polyharmonic spline cardinal basis
(`RadialBasis.phsCardinalBasis` from `PolyharmonicSpline.Cardinal`) via nodal interpolant bridges
(`phsCardinalCoeffs_eq_phsNodalCoeffs`, `phsCardinalBasis_eq_phsNodalInterpolant`,
`phsNodalInterpolant_eq_sum_phsCardinalBasis`), global odd-order $C^{k-1}$ regularity
(`contDiff_phsCardinalBasis_of_odd`), and general homothetic scale invariance
(`phsCardinalBasis_homothety`). It then develops nearest-node Voronoi selectors (`nearestNode`)
linked directly to `Metric.voronoiCell`, Voronoi-blended global cardinal functions
(`globalPhsCardinal`), global trial interpolants (`globalPhsInterp`), and sparse global RBF-FD
differentiation matrices (`rbffdMatrix`), concluding with a 4-node planar cubic PHS non-vacuity and
sparsity witness.

## Main declarations

* `RadialBasis.phsCardinalCoeffs_eq_phsNodalCoeffs`,
  `RadialBasis.phsCardinalBasis_eq_phsNodalInterpolant`,
  `RadialBasis.phsNodalInterpolant_eq_sum_phsCardinalBasis`,
  `RadialBasis.contDiff_phsCardinalBasis_of_odd`, `RadialBasis.phsCardinalBasis_homothety`.
* `RadialBasis.nearestNode`, `RadialBasis.norm_sub_nearestNode_le`,
  `RadialBasis.mem_voronoiCell_nearestNode`, `RadialBasis.nearestNode_node_of_injective`,
  `RadialBasis.eventuallyEq_nearestNode_of_injective`.
* `RadialBasis.globalPhsCardinal`, `RadialBasis.globalPhsInterp`, `RadialBasis.rbffdMatrix`,
  `RadialBasis.globalPhsCardinal_node`, `RadialBasis.globalPhsCardinal_evalMatrix_eq_one`,
  `RadialBasis.globalPhsInterp_node`,
  `RadialBasis.globalPhsInterp_eq_polyharmonicInterpolant_of_sigma_eq`,
  `RadialBasis.eventuallyEq_globalPhsCardinal_nhds_node`,
  `RadialBasis.rbffdMatrix_apply_nearestNode_of_local`.
* `RadialBasis.planarSquareNodes`, `RadialBasis.rbffdMatrix_planarSquare_witness`.
-/

public section

open Set Filter Function
open scoped InnerProductSpace Topology Matrix

namespace RadialBasis

/-! ### 1. Nodal Bridges, Odd Regularity, and Homothety for `phsCardinalBasis` -/

section LocalCardinal

/-- `phsCardinalCoeffs` coincides with `phsNodalCoeffs` at the standard unit vector `Pi.single j 1`.
-/
theorem phsCardinalCoeffs_eq_phsNodalCoeffs (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    phsCardinalCoeffs d ℓ deg x j = phsNodalCoeffs d ℓ deg x (Pi.single j 1) := by
  rw [phsCardinalCoeffs_def, phsNodalCoeffs_def]

/-- `phsCardinalBasis` coincides with `phsNodalInterpolant` at the standard unit vector
`Pi.single j 1`. -/
theorem phsCardinalBasis_eq_phsNodalInterpolant (d ℓ deg : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (j : ι)
    (z : EuclideanSpace ℝ (Fin d)) :
    phsCardinalBasis d ℓ deg x j z = phsNodalInterpolant d ℓ deg x (Pi.single j 1) z := by
  rw [phsCardinalBasis_def, phsNodalInterpolant_def, phsCardinalCoeffs_eq_phsNodalCoeffs]

/-- **Lagrange cardinal expansion** for `phsNodalInterpolant` in terms of `phsCardinalBasis`. -/
theorem phsNodalInterpolant_eq_sum_phsCardinalBasis (d ℓ deg : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (u : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    phsNodalInterpolant d ℓ deg x u z = ∑ j, u j * phsCardinalBasis d ℓ deg x j z := by
  let Lnodal : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ phsNodalInterpolant d ℓ deg x v z
      map_add' := fun v₁ v₂ ↦ phsNodalInterpolant_add d ℓ deg x v₁ v₂ z
      map_smul' := fun r v ↦ by simp [phsNodalInterpolant_smul] }
  have hu : u = ∑ j : ι, u j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  simpa only [Lnodal, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul,
    phsCardinalBasis_eq_phsNodalInterpolant] using congrArg Lnodal hu

/-- **Global $C^{k-1}$ regularity** of odd-order local cardinal functions `phsCardinalBasis`. -/
theorem contDiff_phsCardinalBasis_of_odd {d k deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : Odd k) (x : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    ContDiff ℝ (k - 1 : ℕ) (phsCardinalBasis d k deg x j) := by
  rw [show phsCardinalBasis d k deg x j = _ from funext (phsCardinalBasis_def d k deg x j)]
  exact (ContDiff.sum fun i _ ↦
      contDiff_const.mul (contDiff_polyharmonicKernel_of_odd hk (x i))).add
    (ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_euclideanMonomial d α.1 _))

/-- **Homothetic scale invariance** of odd-order `phsCardinalBasis` ($h \ne 0$). -/
theorem phsCardinalBasis_homothety {d k deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : Odd k) {h : ℝ} (hh : h ≠ 0) (x_c : EuclideanSpace ℝ (Fin d))
    {xHat : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k deg xHat))
    (j : ι) (z : EuclideanSpace ℝ (Fin d)) :
    phsCardinalBasis d k deg (fun i ↦ x_c + h • xHat i) j (x_c + h • z) =
      phsCardinalBasis d k deg xHat j z := by
  rw [phsCardinalBasis_eq_phsNodalInterpolant, phsCardinalBasis_eq_phsNodalInterpolant]
  exact phsNodalInterpolant_homothety hk hh x_c hunit (Pi.single j 1) z

end LocalCardinal

/-! ### 2. Nearest-Node Selector, Global Voronoi-Blended Cardinal Functions, and RBF-FD Matrix -/

section GlobalCardinal

/-- Nearest-node Voronoi selector minimizing `‖z - X c‖` over nonempty finite `ν`. -/
noncomputable def nearestNode {d : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) : ν :=
  (Finset.exists_min_image Finset.univ (fun i ↦ ‖z - X i‖) Finset.univ_nonempty).choose

/-- Definitional formula for `RadialBasis.nearestNode`. -/
theorem nearestNode_def {d : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    nearestNode X z =
      (Finset.exists_min_image Finset.univ (fun i ↦ ‖z - X i‖) Finset.univ_nonempty).choose := by
  rfl

/-- Minimality property of `nearestNode`: `‖z - X (nearestNode X z)‖ ≤ ‖z - X i‖`. -/
theorem norm_sub_nearestNode_le {d : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (i : ν) :
    ‖z - X (nearestNode X z)‖ ≤ ‖z - X i‖ :=
  (Finset.exists_min_image Finset.univ (fun r ↦ ‖z - X r‖) Finset.univ_nonempty).choose_spec.2
    i (Finset.mem_univ i)

/-- Every point `z` belongs to the `Metric.voronoiCell` of `X (nearestNode X z)` in `Set.range X`.
-/
theorem mem_voronoiCell_nearestNode {d : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ Metric.voronoiCell (Set.range X) (X (nearestNode X z)) := by
  rw [Metric.mem_voronoiCell_iff]
  rintro _ ⟨i, rfl⟩
  simpa [dist_eq_norm] using norm_sub_nearestNode_le X z i

/-- For injective `X`, `nearestNode X (X j) = j`. -/
theorem nearestNode_node_of_injective {d : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν]
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) (j : ν) :
    nearestNode X (X j) = j := by
  have h := norm_sub_nearestNode_le X (X j) j; rw [sub_self, norm_zero] at h
  exact (hX (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _))))).symm

/-- **Open-neighborhood constancy** of `nearestNode` around distinct nodes `X j`. -/
theorem eventuallyEq_nearestNode_of_injective {d : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν]
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) (j : ν) :
    nearestNode X =ᶠ[𝓝 (X j)] fun _ ↦ j := by
  have hlt : ∀ i : ν, ∀ᶠ z in 𝓝 (X j), i ≠ j → ‖z - X j‖ < ‖z - X i‖ := fun i ↦ by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ (hne hij).elim
    · have hpos : ‖X j - X j‖ < ‖X j - X i‖ := by
        rw [sub_self, norm_zero, norm_sub_pos_iff]; exact fun heq ↦ hij (hX heq.symm)
      filter_upwards [Tendsto.eventually_lt
        (continuous_id.sub continuous_const).norm.continuousAt
        (continuous_id.sub continuous_const).norm.continuousAt hpos] with z hz _
      exact hz
  filter_upwards [eventually_all.mpr hlt] with z hz
  by_contra hne; exact lt_irrefl _ ((norm_sub_nearestNode_le X z j).trans_lt (hz _ hne))

/-- Global Voronoi-blended polyharmonic cardinal function $\Psi_i(z)$. -/
noncomputable def globalPhsCardinal (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (i : ν) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : i ∈ S (σ z) then phsCardinalBasis d ℓ deg (fun r : S (σ z) ↦ X r.1) ⟨i, h⟩ z else 0

/-- Definitional formula for `RadialBasis.globalPhsCardinal`. -/
theorem globalPhsCardinal_def (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (i : ν) (z : EuclideanSpace ℝ (Fin d)) : globalPhsCardinal d ℓ deg X S σ i z =
      if h : i ∈ S (σ z) then
        phsCardinalBasis d ℓ deg (fun r : S (σ z) ↦ X r.1) ⟨i, h⟩ z
      else 0 := by rfl

private lemma globalPhsCardinal_eq_of_sigma_eq (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) {σ : EuclideanSpace ℝ (Fin d) → ν}
    {z : EuclideanSpace ℝ (Fin d)} {c : ν} (hσ : σ z = c) (i : ν) :
    globalPhsCardinal d ℓ deg X S σ i z =
      if hi : i ∈ S c then phsCardinalBasis d ℓ deg (fun r : S c ↦ X r.1) ⟨i, hi⟩ z else 0 := by
  rw [globalPhsCardinal_def]; cases hσ; rfl

private lemma sum_univ_dite_mem_eq_sum_coe {ν : Type*} [Fintype ν] [DecidableEq ν]
    (s : Finset ν) (g : s → ℝ) : (∑ i : ν, if hi : i ∈ s then g ⟨i, hi⟩ else 0) = ∑ r : s, g r := by
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by simp [his], ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]

@[simp, grind =]
theorem globalPhsCardinal_of_mem (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    {i : ν} {z : EuclideanSpace ℝ (Fin d)} (hi : i ∈ S (σ z)) :
    globalPhsCardinal d ℓ deg X S σ i z =
      phsCardinalBasis d ℓ deg (fun r : S (σ z) ↦ X r.1) ⟨i, hi⟩ z := by
  simp [globalPhsCardinal_def, hi]

@[simp, grind =]
theorem globalPhsCardinal_of_notMem (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    {i : ν} {z : EuclideanSpace ℝ (Fin d)} (hi : i ∉ S (σ z)) :
    globalPhsCardinal d ℓ deg X S σ i z = 0 := by simp [globalPhsCardinal_def, hi]

/-- Global Voronoi-blended PHS trial interpolant $(I_X f)(z) = \sum_i \Psi_i(z) f(X_i)$. -/
noncomputable def globalPhsInterp (d ℓ deg : ℕ) {ν : Type*} [Fintype ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, globalPhsCardinal d ℓ deg X S σ i z * f (X i)

/-- Definitional formula for `RadialBasis.globalPhsInterp`. -/
theorem globalPhsInterp_def (d ℓ deg : ℕ) {ν : Type*} [Fintype ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    globalPhsInterp d ℓ deg X S σ f z = ∑ i, globalPhsCardinal d ℓ deg X S σ i z * f (X i) := by
  rfl

/-- Global RBF-FD differentiation matrix $(D^L)_{j, i} = (L \Psi_i)(X_j)$. -/
noncomputable def rbffdMatrix (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) : Matrix ν ν ℝ :=
  Matrix.of fun j i ↦ L (globalPhsCardinal d ℓ deg X S σ i) (X j)

/-- Definitional formula for `RadialBasis.rbffdMatrix`. -/
theorem rbffdMatrix_def (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) :
    rbffdMatrix d ℓ deg X S σ L =
      Matrix.of fun j i ↦ L (globalPhsCardinal d ℓ deg X S σ i) (X j) := by rfl

@[simp, grind =]
theorem rbffdMatrix_apply (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) (j i : ν) :
    rbffdMatrix d ℓ deg X S σ L j i = L (globalPhsCardinal d ℓ deg X S σ i) (X j) := by rfl

/-- **Global Kronecker delta property** for `globalPhsCardinal` at `X j`. -/
theorem globalPhsCardinal_node {d ℓ deg : ℕ} {ν : Type*} [DecidableEq ν]
    {X : ν → EuclideanSpace ℝ (Fin d)} {S : ν → Finset ν} {σ : EuclideanSpace ℝ (Fin d) → ν}
    {j : ν} (hσ : σ (X j) = j) (hj : j ∈ S j)
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg (fun r : S j ↦ X r.1))) (i : ν) :
    globalPhsCardinal d ℓ deg X S σ i (X j) = if j = i then 1 else 0 := by
  rw [globalPhsCardinal_eq_of_sigma_eq d ℓ deg X S hσ i]
  by_cases hi : i ∈ S j
  · simp only [hi, ↓reduceDIte]
    simpa [Subtype.ext_iff, eq_comm] using phsCardinalBasis_node hunit ⟨i, hi⟩ ⟨j, hj⟩
  · simp only [hi, ↓reduceDIte]; have hne : j ≠ i := fun hji ↦ hi (hji ▸ hj); simp [hne]

/-- **Identity nodal evaluation matrix** of `globalPhsCardinal` (`= 1 : Matrix ν ν ℝ`). -/
theorem globalPhsCardinal_evalMatrix_eq_one {d ℓ deg : ℕ} {ν : Type*} [DecidableEq ν]
    {X : ν → EuclideanSpace ℝ (Fin d)} {S : ν → Finset ν} {σ : EuclideanSpace ℝ (Fin d) → ν}
    (hσ : ∀ j, σ (X j) = j) (hS : ∀ j, j ∈ S j)
    (hunit : ∀ j, IsUnit (phsSaddleMatrix d ℓ deg (fun r : S j ↦ X r.1))) :
    Matrix.of (fun j i ↦ globalPhsCardinal d ℓ deg X S σ i (X j)) = (1 : Matrix ν ν ℝ) := by
  ext j i; rw [Matrix.of_apply, globalPhsCardinal_node (hσ j) (hS j) (hunit j) i, Matrix.one_apply]

/-- **Exact nodal interpolation** for `globalPhsInterp` at `X j`. -/
theorem globalPhsInterp_node {d ℓ deg : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]
    {X : ν → EuclideanSpace ℝ (Fin d)} {S : ν → Finset ν} {σ : EuclideanSpace ℝ (Fin d) → ν}
    {j : ν} (hσ : σ (X j) = j) (hj : j ∈ S j)
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg (fun r : S j ↦ X r.1)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : globalPhsInterp d ℓ deg X S σ f (X j) = f (X j) := by
  rw [globalPhsInterp_def]; simp [globalPhsCardinal_node hσ hj hunit]

/-- **Voronoi-region restriction**: when `σ z = c`, `globalPhsInterp` agrees with the local stencil
interpolant on `S c`. -/
theorem globalPhsInterp_eq_polyharmonicInterpolant_of_sigma_eq {d ℓ deg : ℕ} {ν : Type*}
    [Fintype ν] [DecidableEq ν] (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν)
    {σ : EuclideanSpace ℝ (Fin d) → ν} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {z : EuclideanSpace ℝ (Fin d)} {c : ν} (hσ : σ z = c) :
    globalPhsInterp d ℓ deg X S σ f z =
      polyharmonicInterpolant d ℓ deg (fun r : S c ↦ X r.1) f z := by
  rw [globalPhsInterp_def, polyharmonicInterpolant_eq_sum_cardinalBasis]
  have hterm : ∀ i : ν, globalPhsCardinal d ℓ deg X S σ i z * f (X i) =
      if hi : i ∈ S c then
        f (X i) * phsCardinalBasis d ℓ deg (fun r : S c ↦ X r.1) ⟨i, hi⟩ z
      else 0 := fun i ↦ by
    rw [globalPhsCardinal_eq_of_sigma_eq d ℓ deg X S hσ i]; split_ifs <;> simp [mul_comm]
  simp_rw [hterm]
  exact sum_univ_dite_mem_eq_sum_coe (S c)
    (fun r : S c ↦ f (X r.1) * phsCardinalBasis d ℓ deg (fun r' : S c ↦ X r'.1) r z)

/-- **Neighborhood agreement** of global and local cardinal functions around `X j`. -/
theorem eventuallyEq_globalPhsCardinal_nhds_node (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) {σ : EuclideanSpace ℝ (Fin d) → ν}
    {j : ν} (hσ : σ =ᶠ[𝓝 (X j)] fun _ ↦ j) (i : ν) :
    globalPhsCardinal d ℓ deg X S σ i =ᶠ[𝓝 (X j)]
      if hi : i ∈ S j then phsCardinalBasis d ℓ deg (fun r : S j ↦ X r.1) ⟨i, hi⟩ else 0 := by
  filter_upwards [hσ] with z hz
  rw [globalPhsCardinal_eq_of_sigma_eq d ℓ deg X S hz i]; split_ifs <;> rfl

/-- **Local-stencil assembly of `rbffdMatrix` under `nearestNode`** for local operators `L`. -/
theorem rbffdMatrix_apply_nearestNode_of_local {d ℓ deg : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν]
    [DecidableEq ν] {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (S : ν → Finset ν) {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {j : ν} (hloc : ∀ ⦃f g : EuclideanSpace ℝ (Fin d) → ℝ⦄, f =ᶠ[𝓝 (X j)] g → L f (X j) = L g (X j))
    (hzero : L 0 (X j) = 0) (i : ν) :
    rbffdMatrix d ℓ deg X S (nearestNode X) L j i =
      if hi : i ∈ S j then L (phsCardinalBasis d ℓ deg (fun r : S j ↦ X r.1) ⟨i, hi⟩) (X j)
      else 0 := by
  rw [rbffdMatrix_apply, hloc (eventuallyEq_globalPhsCardinal_nhds_node d ℓ deg X S
    (eventuallyEq_nearestNode_of_injective hX j) i)]
  split_ifs with hi
  · rfl
  · exact hzero

end GlobalCardinal

/-! ### 3. Planar Cubic PHS Non-Vacuity and Sparse RBF-FD Witness -/

section PlanarWitness

/-- 4-node planar unit square `(0, 0), (1, 0), (0, 1), (1, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarSquareNodes : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1
  | 3 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

private lemma affine_decomp_of_mem_euclideanPolySubspace_two_one
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ euclideanPolySubspace 2 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    p z = p 0 + (p (EuclideanSpace.single 0 1) - p 0) * z 0 +
      (p (EuclideanSpace.single 1 1) - p 0) * z 1 := by
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    have hdeg : α.1 0 + α.1 1 ≤ 1 := by simpa [Fin.sum_univ_two] using α.2
    rcases (show (α.1 0 = 0 ∧ α.1 1 = 0) ∨ (α.1 0 = 1 ∧ α.1 1 = 0) ∨ (α.1 0 = 0 ∧ α.1 1 = 1) by
      omega) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [euclideanMonomial_def, Fin.prod_univ_two, h0, h1]
  | zero => simp
  | add u v _ _ hu hv => simp only [Pi.add_apply]; linarith [hu, hv]
  | smul c u _ hu => simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hu

/-- **Planar cubic PHS RBF-FD witness**: on the 4-node square in `EuclideanSpace ℝ (Fin 2)` with
proper 3-node stencil `S 0 = {0, 1, 2}` and `∂₀ f x = fderiv ℝ f x e₀`, the local stencil saddle
matrix is invertible, its local cardinal function is $C^2$, and row `0` of `rbffdMatrix` has
off-stencil entry `(0, 3) = 0` while reproducing `∂₀(z ↦ z 0) = 1` at `0`. -/
theorem rbffdMatrix_planarSquare_witness :
    let S : Fin 4 → Finset (Fin 4) := fun c ↦ if c = 0 then {0, 1, 2} else Finset.univ
    let x₀ : S 0 → EuclideanSpace ℝ (Fin 2) := fun r ↦ planarSquareNodes r.1
    let L : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      fun f x ↦ fderiv ℝ f x (EuclideanSpace.single 0 1)
    IsUnit (phsSaddleMatrix 2 3 1 x₀) ∧
      ContDiff ℝ (2 : ℕ) (phsCardinalBasis 2 3 1 x₀ ⟨0, by decide⟩) ∧
      rbffdMatrix 2 3 1 planarSquareNodes S (nearestNode planarSquareNodes) L 0 3 = 0 ∧
      (∑ i : Fin 4, rbffdMatrix 2 3 1 planarSquareNodes S (nearestNode planarSquareNodes) L 0 i *
        planarSquareNodes i 0) = 1 := by
  intro S x₀ L
  have hinj4 : Function.Injective planarSquareNodes := fun i j hij ↦ by
    have h0 : planarSquareNodes i 0 = planarSquareNodes j 0 := congrArg (· 0) hij
    have h1 : planarSquareNodes i 1 = planarSquareNodes j 1 := congrArg (· 1) hij
    fin_cases i <;> fin_cases j <;> simp [planarSquareNodes] at h0 h1 ⊢
  have hloc : ∀ ⦃f g : EuclideanSpace ℝ (Fin 2) → ℝ⦄,
      f =ᶠ[𝓝 (planarSquareNodes 0)] g → L f (planarSquareNodes 0) = L g (planarSquareNodes 0) :=
    fun _ _ hfg ↦ by simp only [L, hfg.fderiv_eq]
  have hzero : L 0 (planarSquareNodes 0) = 0 := by simp [L]
  have hsparse :
      rbffdMatrix 2 3 1 planarSquareNodes S (nearestNode planarSquareNodes) L 0 3 = 0 := by
    rw [rbffdMatrix_apply_nearestNode_of_local hinj4 S hloc hzero 3]
    simp [show (3 : Fin 4) ∉ S 0 by decide]
  have hx₀_uni : IsPolyUnisolventOn 2 1 x₀ := fun p hp hvan ↦ by
    ext z; rw [affine_decomp_of_mem_euclideanPolySubspace_two_one hp z]
    simp [show p 0 = 0 from hvan ⟨0, by decide⟩,
      show p (EuclideanSpace.single 0 1) = 0 from hvan ⟨1, by decide⟩,
      show p (EuclideanSpace.single 1 1) = 0 from hvan ⟨2, by decide⟩]
  have hx₀_unit : IsUnit (phsSaddleMatrix 2 3 1 x₀) :=
    (isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (by decide) (by decide)
      (hinj4.comp Subtype.val_injective)).mpr hx₀_uni
  let p₀ : EuclideanSpace ℝ (Fin 2) → ℝ := euclideanMonomial 2 (Pi.single 0 1)
  have hp₀_repro : (fun z ↦ ∑ r : S 0, p₀ (x₀ r) * phsCardinalBasis 2 3 1 x₀ r z) = p₀ :=
    funext (sum_cardinalBasis_mul_eq_of_mem_euclideanPolySubspace hx₀_unit
      (euclideanMonomial_mem_euclideanPolySubspace (by decide)))
  have hcard_diff : ∀ r : S 0, DifferentiableAt ℝ (phsCardinalBasis 2 3 1 x₀ r) 0 := fun r ↦
    (contDiff_phsCardinalBasis_of_odd (k := 3) ⟨1, rfl⟩ x₀ r).differentiable (by decide) 0
  have hsum_deriv :
      ∑ r : S 0, L (phsCardinalBasis 2 3 1 x₀ r) (planarSquareNodes 0) * p₀ (x₀ r) =
        L p₀ (planarSquareNodes 0) := by
    have hfd := HasFDerivAt.fun_sum (u := Finset.univ) fun r (_ : r ∈ Finset.univ) ↦
      ((hcard_diff r).hasFDerivAt.const_mul (p₀ (x₀ r)))
    change HasFDerivAt (fun z ↦ ∑ r : S 0, p₀ (x₀ r) * phsCardinalBasis 2 3 1 x₀ r z) _ 0 at hfd
    rw [hp₀_repro] at hfd
    simpa [L, planarSquareNodes, sum_apply, mul_comm] using
      congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
        T (EuclideanSpace.single 0 1)) hfd.fderiv.symm
  have hLp₀ : L p₀ (planarSquareNodes 0) = 1 := by
    rw [show p₀ = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) → ℝ) by
      ext z; simp [p₀]]
    dsimp only [L]
    rw [((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := planarSquareNodes 0)).fderiv]
    simp
  have hrow_sum : (∑ i : Fin 4, rbffdMatrix 2 3 1 planarSquareNodes S
      (nearestNode planarSquareNodes) L 0 i * planarSquareNodes i 0) = 1 := by
    have hterm : ∀ i : Fin 4, rbffdMatrix 2 3 1 planarSquareNodes S
        (nearestNode planarSquareNodes) L 0 i * planarSquareNodes i 0 =
        if hi : i ∈ S 0 then
          L (phsCardinalBasis 2 3 1 x₀ ⟨i, hi⟩) (planarSquareNodes 0) * p₀ (x₀ ⟨i, hi⟩)
        else 0 := fun i ↦ by
      rw [rbffdMatrix_apply_nearestNode_of_local hinj4 S hloc hzero i]
      split_ifs with hi <;> simp [p₀, x₀]
    simp_rw [hterm]
    rw [sum_univ_dite_mem_eq_sum_coe (S 0)
      (fun r : S 0 ↦ L (phsCardinalBasis 2 3 1 x₀ r) (planarSquareNodes 0) * p₀ (x₀ r)),
      hsum_deriv, hLp₀]
  exact ⟨hx₀_unit, contDiff_phsCardinalBasis_of_odd (k := 3) ⟨1, rfl⟩ x₀ ⟨0, by decide⟩, hsparse,
    hrow_sum⟩

end PlanarWitness

end RadialBasis
