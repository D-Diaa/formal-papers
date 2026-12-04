/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NeumannBVP.Basic

import PaperLib.Analysis.Fourier.CosineSeries

/-!
# Modal Invertibility and Fredholm Alternative for Linear Neumann BVPs

This module develops the spectral characterization, invertibility, and Fredholm orthogonality
theory on `ODE.C2Interval a b (Fin n → ℝ)` for the second-order constant-coefficient linear
Neumann boundary value operator
`L(u) = (x ↦ (i ↦ D i * u''(x) i + (A *ᵥ u(x)) i), u'(a), u'(b))`,
parametrized by diffusion vector `D : Fin n → ℝ` and coupling matrix
`A : Matrix (Fin n) (Fin n) ℝ`.

## Main declarations

* `ODE.neumannLinearOp`: continuous linear operator
  `C²([a, b], ℝⁿ) →L[ℝ] C([a, b], ℝⁿ) × ℝⁿ × ℝⁿ` evaluating `u ↦ (D * u'' + A *ᵥ u, u'(a), u'(b))`,
  with `_def` and `@[simp, grind =]` `_apply` API.
* `ODE.neumannModeMatrix`: the `m`-th modal matrix
  `-((m * π / (b - a)) ^ 2) • Matrix.diagonal D + A` in `Matrix (Fin n) (Fin n) ℝ`.
* `ODE.neumannLinearOp_cosineMode`, `ODE.neumannLinearOp_cosineMode_of_mulVec_eq_smul`,
  `ODE.neumannLinearOp_cosineMode_eq_zero_of_mulVec_eq_zero`: action of `neumannLinearOp` on
  Fourier cosine modes and modal eigenvectors/nullvectors.
* `ODE.ker_neumannLinearOp_eq_bot_iff`: characterization of trivial kernel
  `LinearMap.ker (neumannLinearOp ...) = ⊥ ↔ ∀ m : ℕ, (neumannModeMatrix a b n D A m).det ≠ 0`.
* `ODE.isInvertible_neumannLinearOp_iff`: continuous linear invertibility
  `(neumannLinearOp ...).IsInvertible ↔ ∀ m : ℕ, (neumannModeMatrix a b n D A m).det ≠ 0`
  whenever `a < b` and `∀ i, D i ≠ 0`, proved via `ContinuousLinearEquiv.ofBijective` and
  Duhamel's variation-of-parameters formula for the first-order exponential ODE.
* `ODE.integral_dotProduct_neumannLinearOp_eq_zero`: Fredholm orthogonality against nullvectors of
  the adjoint Neumann problem with matrix `Aᵀ`.
* `ODE.integral_dotProduct_deriv_eq_zero_of_continuation`: Fredholm necessity along any
  `HasDerivAt` solution branch `θ ↦ u θ` of `D * (u θ)'' + Φ (θ, u θ) = 0` with homogeneous
  Neumann boundary conditions near `θ = 0`.
* `ODE.isInvertible_neumannLinearOp_neg_one_witness` and
  `ODE.not_isInvertible_neumannLinearOp_resonant_witness`: concrete non-vacuity and resonant
  Fredholm-obstruction witnesses on `[0, 1]`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Interval Matrix Real

noncomputable section

namespace ODE

/-! ### 1. The Linear Neumann Operator and Modal Matrices -/

section OperatorAndModes

/-- The continuous linear second-order Neumann boundary value operator
`u ↦ (x ↦ (i ↦ D i * u''(x) i + (A *ᵥ u(x)) i), u'(a), u'(b))` on `C2Interval a b (Fin n → ℝ)`. -/
def neumannLinearOp (a b : ℝ) (hab : a ≤ b) (n : ℕ) (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    C2Interval a b (Fin n → ℝ) →L[ℝ] C(Set.Icc a b, Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  let L : C2Interval a b (Fin n → ℝ) →ₗ[ℝ] C(Set.Icc a b, Fin n → ℝ) :=
    { toFun := fun u ↦
        ⟨fun x i ↦ D i * u.secondDerivMap x i + (A *ᵥ u x) i, continuous_pi fun i ↦
          (continuous_const.mul ((continuous_apply i).comp u.secondDerivMap.continuous)).add
            (continuous_finsetSum Finset.univ fun j _ ↦
              continuous_const.mul ((continuous_apply j).comp u.toContinuousMap.continuous))⟩
      map_add' := fun u v ↦ by
        ext x i
        simp [mul_add, Matrix.mulVec_add]
        ring
      map_smul' := fun c u ↦ by
        ext x i
        simp [Matrix.mulVec_smul]
        ring }
  let C : ℝ := (∑ i : Fin n, ‖D i‖) + ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖
  let diffOp : C2Interval a b (Fin n → ℝ) →L[ℝ] C(Set.Icc a b, Fin n → ℝ) :=
    LinearMap.mkContinuous L C fun u ↦ by
      have hC : 0 ≤ C := by positivity
      rw [ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg u))]
      intro x
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg u))]
      intro i
      have hD_le : ‖D i‖ ≤ ∑ k : Fin n, ‖D k‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hA_le : (∑ j : Fin n, ‖A i j‖) ≤ ∑ k : Fin n, ∑ j : Fin n, ‖A k j‖ :=
        Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i)
      have h1 : ‖D i * u.secondDerivMap x i‖ ≤ (∑ k : Fin n, ‖D k‖) * ‖u‖ := by
        rw [norm_mul]
        exact mul_le_mul hD_le ((norm_le_pi_norm (u.secondDerivMap x) i).trans
          (u.norm_secondDerivMap_apply_le x)) (norm_nonneg _) (by positivity)
      have h2 : ‖(A *ᵥ u x) i‖ ≤ (∑ k : Fin n, ∑ j : Fin n, ‖A k j‖) * ‖u‖ := by
        calc ‖(A *ᵥ u x) i‖ = ‖∑ j : Fin n, A i j * u x j‖ := rfl
          _ ≤ ∑ j : Fin n, ‖A i j * u x j‖ := norm_sum_le _ _
          _ = ∑ j : Fin n, ‖A i j‖ * ‖u x j‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
          _ ≤ ∑ j : Fin n, ‖A i j‖ * ‖u‖ := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left ((norm_le_pi_norm (u x) j).trans (u.norm_apply_le x))
                (norm_nonneg _)
          _ = (∑ j : Fin n, ‖A i j‖) * ‖u‖ := (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ k : Fin n, ∑ j : Fin n, ‖A k j‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)
      calc ‖D i * u.secondDerivMap x i + (A *ᵥ u x) i‖
          ≤ ‖D i * u.secondDerivMap x i‖ + ‖(A *ᵥ u x) i‖ := norm_add_le _ _
        _ ≤ (∑ k : Fin n, ‖D k‖) * ‖u‖ + (∑ k : Fin n, ∑ j : Fin n, ‖A k j‖) * ‖u‖ :=
            add_le_add h1 h2
        _ = C * ‖u‖ := by simp only [C, add_mul]
  diffOp.prod (C2Interval.neumannBCL hab)

/-- Defining formula for `ODE.neumannLinearOp`. -/
theorem neumannLinearOp_def (a b : ℝ) (hab : a ≤ b) (n : ℕ) (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : C2Interval a b (Fin n → ℝ)) :
    neumannLinearOp a b hab n D A u =
      (⟨fun x i ↦ D i * u.secondDerivMap x i + (A *ᵥ u x) i, continuous_pi fun i ↦
          (continuous_const.mul ((continuous_apply i).comp u.secondDerivMap.continuous)).add
            (continuous_finsetSum Finset.univ fun j _ ↦
              continuous_const.mul ((continuous_apply j).comp u.toContinuousMap.continuous))⟩,
        u.derivMap ⟨a, Set.left_mem_Icc.mpr hab⟩,
        u.derivMap ⟨b, Set.right_mem_Icc.mpr hab⟩) := rfl

/-- Tuple evaluation formula for `ODE.neumannLinearOp`. -/
theorem neumannLinearOp_apply (a b : ℝ) (hab : a ≤ b) (n : ℕ) (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : C2Interval a b (Fin n → ℝ)) :
    neumannLinearOp a b hab n D A u =
      (⟨fun x i ↦ D i * u.secondDerivMap x i + (A *ᵥ u x) i, continuous_pi fun i ↦
          (continuous_const.mul ((continuous_apply i).comp u.secondDerivMap.continuous)).add
            (continuous_finsetSum Finset.univ fun j _ ↦
              continuous_const.mul ((continuous_apply j).comp u.toContinuousMap.continuous))⟩,
        u.derivMap ⟨a, Set.left_mem_Icc.mpr hab⟩,
        u.derivMap ⟨b, Set.right_mem_Icc.mpr hab⟩) := rfl

@[simp, grind =]
theorem neumannLinearOp_fst_apply (a b : ℝ) (hab : a ≤ b) (n : ℕ) (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : C2Interval a b (Fin n → ℝ)) (x : Set.Icc a b) :
    (neumannLinearOp a b hab n D A u).1 x =
      fun i ↦ D i * u.secondDerivMap x i + (A *ᵥ u x) i := rfl

/-- Coordinatewise evaluation of the interior differential component of `ODE.neumannLinearOp`. -/
theorem neumannLinearOp_fst_coord_apply (a b : ℝ) (hab : a ≤ b) (n : ℕ) (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : C2Interval a b (Fin n → ℝ)) (x : Set.Icc a b)
    (i : Fin n) :
    (neumannLinearOp a b hab n D A u).1 x i = D i * u.secondDerivMap x i + (A *ᵥ u x) i := rfl

@[simp, grind =]
theorem neumannLinearOp_snd_apply (a b : ℝ) (hab : a ≤ b) (n : ℕ) (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : C2Interval a b (Fin n → ℝ)) :
    (neumannLinearOp a b hab n D A u).2 =
      (u.derivMap ⟨a, Set.left_mem_Icc.mpr hab⟩,
        u.derivMap ⟨b, Set.right_mem_Icc.mpr hab⟩) := rfl

/-- Characterization of `ODE.neumannLinearOp a b hab n D A u = (f, b₀, b₁)`. -/
theorem neumannLinearOp_eq_iff {a b : ℝ} (hab : a ≤ b) {n : ℕ} (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : C2Interval a b (Fin n → ℝ))
    (f : C(Set.Icc a b, Fin n → ℝ)) (b₀ b₁ : Fin n → ℝ) :
    neumannLinearOp a b hab n D A u = (f, b₀, b₁) ↔
      (∀ (x : Set.Icc a b) (i : Fin n), D i * u.secondDerivMap x i + (A *ᵥ u x) i = f x i) ∧
        u.derivMap ⟨a, Set.left_mem_Icc.mpr hab⟩ = b₀ ∧
        u.derivMap ⟨b, Set.right_mem_Icc.mpr hab⟩ = b₁ := by
  simp only [Prod.ext_iff, ContinuousMap.ext_iff, funext_iff, neumannLinearOp_fst_apply,
    neumannLinearOp_snd_apply]

/-- The `m`-th modal matrix `-((m * π / (b - a)) ^ 2) • Matrix.diagonal D + A` associated to
`ODE.neumannLinearOp` on `[a, b]`. -/
def neumannModeMatrix (a b : ℝ) (n : ℕ) (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  -(((m : ℝ) * π / (b - a)) ^ 2) • Matrix.diagonal D + A

/-- Defining formula for `ODE.neumannModeMatrix`. -/
theorem neumannModeMatrix_def (a b : ℝ) (n : ℕ) (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) :
    neumannModeMatrix a b n D A m = -(((m : ℝ) * π / (b - a)) ^ 2) • Matrix.diagonal D + A := rfl

@[simp]
theorem neumannModeMatrix_zero (a b : ℝ) (n : ℕ) (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    neumannModeMatrix a b n D A 0 = A := by
  simp [neumannModeMatrix]

@[simp]
theorem neumannModeMatrix_apply (a b : ℝ) (n : ℕ) (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) (i j : Fin n) :
    neumannModeMatrix a b n D A m i j =
      (if i = j then -(((m : ℝ) * π / (b - a)) ^ 2) * D i else 0) + A i j := by
  by_cases hij : i = j <;> simp [neumannModeMatrix, hij]

@[simp]
theorem neumannModeMatrix_transpose (a b : ℝ) (n : ℕ) (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    (neumannModeMatrix a b n D A m)ᵀ = neumannModeMatrix a b n D Aᵀ m := by
  simp [neumannModeMatrix, Matrix.transpose_add, Matrix.transpose_smul]

/-- Action of `ODE.neumannModeMatrix` on a vector `c : Fin n → ℝ`. -/
theorem neumannModeMatrix_mulVec (a b : ℝ) (n : ℕ) (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) (c : Fin n → ℝ) (i : Fin n) :
    (neumannModeMatrix a b n D A m *ᵥ c) i =
      -(((m : ℝ) * π / (b - a)) ^ 2) * (D i * c i) + (A *ᵥ c) i := by
  rw [neumannModeMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec_diagonal]
  simp [smul_eq_mul]

end OperatorAndModes

/-! ### 2. Cosine Mode Action and Kernel Characterization -/

section KernelCharacterization

/-- Pointwise interior action of `ODE.neumannLinearOp` on a Fourier cosine mode. -/
theorem neumannLinearOp_cosineMode_fst {a b : ℝ} (hab : a < b) (n : ℕ) (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (c : Fin n → ℝ) (x : Set.Icc a b) :
    (neumannLinearOp a b hab.le n D A (C2Interval.cosineMode a b hab m c)).1 x =
      C2Interval.cosineMode a b hab m (neumannModeMatrix a b n D A m *ᵥ c) x := by
  ext i
  simp only [neumannLinearOp_fst_apply, C2Interval.secondDerivMap_cosineMode_apply,
    C2Interval.cosineMode_apply, Pi.smul_apply, smul_eq_mul, neumannModeMatrix_mulVec]
  have hA : (A *ᵥ (Real.cos ((m : ℝ) * π * ((x : ℝ) - a) / (b - a)) • c)) i =
      Real.cos ((m : ℝ) * π * ((x : ℝ) - a) / (b - a)) * (A *ᵥ c) i := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hA]
  ring

/-- Action of `ODE.neumannLinearOp` on a Fourier cosine mode `C2Interval.cosineMode a b hab m c`. -/
theorem neumannLinearOp_cosineMode {a b : ℝ} (hab : a < b) (n : ℕ) (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (c : Fin n → ℝ) :
    neumannLinearOp a b hab.le n D A (C2Interval.cosineMode a b hab m c) =
      ((C2Interval.cosineMode a b hab m (neumannModeMatrix a b n D A m *ᵥ c)).toContinuousMap,
        0, 0) := by
  refine Prod.ext (ContinuousMap.ext fun x ↦ neumannLinearOp_cosineMode_fst hab n D A m c x) ?_
  rw [neumannLinearOp_snd_apply]
  simpa only [C2Interval.neumannBCL_apply] using C2Interval.neumannBCL_cosineMode hab m c

/-- Eigenfunction specialization: if `neumannModeMatrix ... m *ᵥ c = μ • c`, then
`cosineMode ... m c` is an eigenfunction of the differential component with homogeneous Neumann
boundary conditions. -/
theorem neumannLinearOp_cosineMode_of_mulVec_eq_smul {a b : ℝ} (hab : a < b) (n : ℕ)
    (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) {c : Fin n → ℝ} {μ : ℝ}
    (hc : neumannModeMatrix a b n D A m *ᵥ c = μ • c) :
    neumannLinearOp a b hab.le n D A (C2Interval.cosineMode a b hab m c) =
      (μ • (C2Interval.cosineMode a b hab m c).toContinuousMap, 0, 0) := by
  rw [neumannLinearOp_cosineMode hab n D A m c, hc, C2Interval.cosineMode_smul,
    C2Interval.toContinuousMap_smul]

/-- Kernel specialization: any modal nullvector `c` of `neumannModeMatrix ... m` generates a
cosine-mode element in the kernel of `ODE.neumannLinearOp`. -/
theorem neumannLinearOp_cosineMode_eq_zero_of_mulVec_eq_zero {a b : ℝ} (hab : a < b) (n : ℕ)
    (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) {c : Fin n → ℝ}
    (hc : neumannModeMatrix a b n D A m *ᵥ c = 0) :
    neumannLinearOp a b hab.le n D A (C2Interval.cosineMode a b hab m c) = 0 := by
  have h := neumannLinearOp_cosineMode_of_mulVec_eq_smul hab n D A m (μ := 0) (by simpa using hc)
  simpa only [zero_smul, Prod.mk_zero_zero] using h

private lemma eq_zero_of_continuous_ae_zero_Ioc {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : Continuous g) (hae : g =ᵐ[volume.restrict (Set.Ioc a b)] 0) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : g x = 0 := by
  by_contra hne
  have hopen_g : IsOpen {t : ℝ | g t ≠ 0} := hg.isOpen_preimage _ isOpen_compl_singleton
  have hopen : IsOpen (Set.Ioo a b ∩ {t : ℝ | g t ≠ 0}) := isOpen_Ioo.inter hopen_g
  have hne_set : (Set.Ioo a b ∩ {t : ℝ | g t ≠ 0}).Nonempty := by
    have hnhds : {t : ℝ | g t ≠ 0} ∈ 𝓝 x := hg.continuousAt.eventually_ne hne
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let y : ℝ := if x < b then min ((x + b) / 2) (x + δ / 2) else max ((a + x) / 2) (x - δ / 2)
    refine ⟨y, ?_, hball ?_⟩
    · by_cases hxb : x < b
      · have hy : y = min ((x + b) / 2) (x + δ / 2) := by simp [y, hxb]
        rw [hy, Set.mem_Ioo, lt_min_iff, min_lt_iff]
        exact ⟨⟨by linarith [hx.1], by linarith [hx.1]⟩, Or.inl (by linarith)⟩
      · have hxa : a < x := lt_of_lt_of_le hab (not_lt.mp hxb)
        have hy : y = max ((a + x) / 2) (x - δ / 2) := by simp [y, hxb]
        rw [hy, Set.mem_Ioo, lt_max_iff, max_lt_iff]
        exact ⟨Or.inl (by linarith), ⟨by linarith [hx.2], by linarith [hx.2]⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      by_cases hxb : x < b
      · have hy : y = min ((x + b) / 2) (x + δ / 2) := by simp [y, hxb]
        have h1 : x < y := hy ▸ lt_min (by linarith) (by linarith)
        have h2 : y ≤ x + δ / 2 := hy ▸ min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      · have hxa : a < x := lt_of_lt_of_le hab (not_lt.mp hxb)
        have hy : y = max ((a + x) / 2) (x - δ / 2) := by simp [y, hxb]
        have h1 : x - δ / 2 ≤ y := hy ▸ le_max_right _ _
        have h2 : y < x := hy ▸ max_lt (by linarith) (by linarith)
        exact ⟨by linarith, by linarith⟩
  have hpos : 0 < volume (Set.Ioo a b ∩ {t : ℝ | g t ≠ 0}) := hopen.measure_pos volume hne_set
  have hsub : Set.Ioo a b ∩ {t : ℝ | g t ≠ 0} ⊆ Set.Ioc a b ∩ {t : ℝ | g t ≠ 0} :=
    Set.inter_subset_inter_left _ Set.Ioo_subset_Ioc_self
  have hzero : volume (Set.Ioc a b ∩ {t : ℝ | g t ≠ 0}) = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    have hmeas : volume.restrict (Set.Ioc a b) {t : ℝ | g t ≠ 0} = 0 := hae
    rwa [Measure.restrict_apply hopen_g.measurableSet, Set.inter_comm] at hmeas
  exact (hpos.trans_le (measure_mono hsub)).ne' hzero

/-- **Kernel characterization for `ODE.neumannLinearOp`**: for `a < b`, the kernel of
`neumannLinearOp a b hab.le n D A` is trivial if and only if every modal matrix
`neumannModeMatrix a b n D A m` (`m ∈ ℕ`) has nonzero determinant. -/
theorem ker_neumannLinearOp_eq_bot_iff {a b : ℝ} (hab : a < b) (n : ℕ) (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.ker (neumannLinearOp a b hab.le n D A :
        C2Interval a b (Fin n → ℝ) →ₗ[ℝ]
          C(Set.Icc a b, Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) = ⊥ ↔
      ∀ m : ℕ, (neumannModeMatrix a b n D A m).det ≠ 0 := by
  constructor
  · intro hker m hdet
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hu_mem : C2Interval.cosineMode a b hab m c ∈
        LinearMap.ker (neumannLinearOp a b hab.le n D A :
          C2Interval a b (Fin n → ℝ) →ₗ[ℝ]
            C(Set.Icc a b, Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) := by
      rw [LinearMap.mem_ker]
      exact neumannLinearOp_cosineMode_eq_zero_of_mulVec_eq_zero hab n D A m hc_mul
    rw [hker, Submodule.mem_bot] at hu_mem
    have hxa := congrArg (fun u : C2Interval a b (Fin n → ℝ) ↦
      u ⟨a, Set.left_mem_Icc.mpr hab.le⟩) hu_mem
    simp only [C2Interval.cosineMode_apply, sub_self, mul_zero, zero_div, Real.cos_zero, one_smul,
      C2Interval.zero_apply] at hxa
    exact hc_ne hxa
  · intro hdet
    rw [LinearMap.ker_eq_bot']
    intro u hu
    change neumannLinearOp a b hab.le n D A u = 0 at hu
    have hu_eq : (∀ (x : Set.Icc a b) (i : Fin n),
          D i * u.secondDerivMap x i + (A *ᵥ u x) i = 0) ∧
        u.derivMap ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0 ∧
        u.derivMap ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0 :=
      (neumannLinearOp_eq_iff hab.le D A u 0 0 0).mp hu
    rcases hu_eq with ⟨hpde, hda, hdb⟩
    have hmoment : ∀ (m : ℕ) (i : Fin n),
        ∫ x in a..b, u (Set.projIcc a b hab.le x) i *
          Real.cos ((m : ℝ) * π * (x - a) / (b - a)) = 0 := by
      intro m
      let v : Fin n → ℝ := fun j ↦
        ∫ x in a..b, Real.cos ((m : ℝ) * π * (x - a) / (b - a)) * u (Set.projIcc a b hab.le x) j
      have hv_mul : neumannModeMatrix a b n D A m *ᵥ v = 0 := by
        ext i
        have hibp := congrFun (C2Interval.integral_cos_mul_secondDeriv hab u m) i
        have hint_dd : IntervalIntegrable
            (fun x ↦ Real.cos ((m : ℝ) * π * (x - a) / (b - a)) •
              u.secondDerivMap (Set.projIcc a b hab.le x)) volume a b :=
          (Continuous.smul (Real.continuous_cos.comp (by fun_prop))
            (u.secondDerivMap.continuous.comp continuous_projIcc)).intervalIntegrable a b
        have hint_u : IntervalIntegrable
            (fun x ↦ Real.cos ((m : ℝ) * π * (x - a) / (b - a)) •
              u (Set.projIcc a b hab.le x)) volume a b :=
          (Continuous.smul (Real.continuous_cos.comp (by fun_prop))
            (u.toContinuousMap.continuous.comp continuous_projIcc)).intervalIntegrable a b
        have hproj_dd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
          |>.intervalIntegral_comp_comm hint_dd
        have hproj_u := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
          |>.intervalIntegral_comp_comm hint_u
        simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at hproj_dd hproj_u
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hibp
        rw [← hproj_dd, ← hproj_u, hda, hdb, Pi.zero_apply, mul_zero, sub_zero, zero_sub] at hibp
        have hint_pde :
            ∫ x in a..b, Real.cos ((m : ℝ) * π * (x - a) / (b - a)) *
              (D i * u.secondDerivMap (Set.projIcc a b hab.le x) i +
                (A *ᵥ u (Set.projIcc a b hab.le x)) i) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
            (fun x _ ↦ by rw [hpde (Set.projIcc a b hab.le x) i, mul_zero])]
          simp
        have hsplit1 : IntervalIntegrable
            (fun x ↦ D i * (Real.cos ((m : ℝ) * π * (x - a) / (b - a)) *
              u.secondDerivMap (Set.projIcc a b hab.le x) i)) volume a b :=
          (continuous_const.mul ((Real.continuous_cos.comp (by fun_prop)).mul
            (((continuous_apply i).comp u.secondDerivMap.continuous).comp
              continuous_projIcc))).intervalIntegrable a b
        have hterm_cont : ∀ j : Fin n, Continuous
            (fun x ↦ A i j * (Real.cos ((m : ℝ) * π * (x - a) / (b - a)) *
              u (Set.projIcc a b hab.le x) j)) := fun j ↦
          continuous_const.mul ((Real.continuous_cos.comp (by fun_prop)).mul
            (((continuous_apply j).comp u.toContinuousMap.continuous).comp continuous_projIcc))
        have hsplit2 : IntervalIntegrable
            (fun x ↦ ∑ j : Fin n, A i j * (Real.cos ((m : ℝ) * π * (x - a) / (b - a)) *
              u (Set.projIcc a b hab.le x) j)) volume a b :=
          (continuous_finsetSum Finset.univ fun j _ ↦ hterm_cont j).intervalIntegrable a b
        have hcongr :
            ∫ x in a..b, Real.cos ((m : ℝ) * π * (x - a) / (b - a)) *
              (D i * u.secondDerivMap (Set.projIcc a b hab.le x) i +
                (A *ᵥ u (Set.projIcc a b hab.le x)) i) =
              (∫ x in a..b, D i * (Real.cos ((m : ℝ) * π * (x - a) / (b - a)) *
                u.secondDerivMap (Set.projIcc a b hab.le x) i)) +
              ∫ x in a..b, ∑ j : Fin n, A i j * (Real.cos ((m : ℝ) * π * (x - a) / (b - a)) *
                u (Set.projIcc a b hab.le x) j) := by
          rw [← intervalIntegral.integral_add hsplit1 hsplit2]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, mul_add]
          congr 1
          · ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hcongr, intervalIntegral.integral_const_mul, hibp,
          intervalIntegral.integral_finsetSum (f := fun j x ↦
            A i j * (Real.cos ((m : ℝ) * π * (x - a) / (b - a)) *
              u (Set.projIcc a b hab.le x) j))
            fun j _ ↦ (hterm_cont j).intervalIntegrable a b] at hint_pde
        simp only [intervalIntegral.integral_const_mul] at hint_pde
        rw [neumannModeMatrix_mulVec]
        simpa [v, Matrix.mulVec, dotProduct, mul_neg, neg_mul, mul_left_comm (D i)] using hint_pde
      have hv_zero : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero (hdet m) hv_mul
      intro i
      have hvi := congrFun hv_zero i
      simpa only [v, Pi.zero_apply, mul_comm] using hvi
    refine C2Interval.ext_of_lt hab fun x ↦ funext fun i ↦ ?_
    have hg_cont : Continuous (fun t : ℝ ↦ u (Set.projIcc a b hab.le t) i) :=
      ((continuous_apply i).comp u.toContinuousMap.continuous).comp continuous_projIcc
    have hg_sq_int : IntegrableOn (fun t : ℝ ↦ (u (Set.projIcc a b hab.le t) i) ^ 2)
        (Set.Ioc a b) volume :=
      (hg_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hg_L2 : MemLp (fun t : ℝ ↦ u (Set.projIcc a b hab.le t) i) 2
        (volume.restrict (Set.Ioc a b)) :=
      (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).mpr hg_sq_int
    have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hg_L2 (fun m ↦ hmoment m i)
    have hzero := eq_zero_of_continuous_ae_zero_Ioc hab hg_cont hae x.property
    simpa only [Set.projIcc_of_mem hab.le x.property, C2Interval.zero_apply, Pi.zero_apply]
      using hzero

end KernelCharacterization

/-! ### 3. First-Order Exponential ODE Solver and Invertibility -/

section Invertibility

private def firstOrderMatrixOp {n : ℕ} (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).prod
    (ContinuousLinearMap.pi fun i ↦
      -(D i)⁻¹ • (∑ j : Fin n, A i j •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)))))

@[simp]
private lemma firstOrderMatrixOp_apply {n : ℕ} (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (y z : Fin n → ℝ) :
    firstOrderMatrixOp D A (y, z) = (z, fun i ↦ -((A *ᵥ y) i / D i)) := by
  ext i
  · rfl
  · simp [firstOrderMatrixOp, Matrix.mulVec, dotProduct, div_eq_inv_mul, Finset.mul_sum]

private def duhamelState {a b : ℝ} (hab : a ≤ b) {n : ℕ} (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : C(Set.Icc a b, Fin n → ℝ)) (c₀ b₀ : Fin n → ℝ)
    (x : ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  let B := firstOrderMatrixOp D A
  let G : ℝ → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun t ↦ (0, fun i ↦ f (Set.projIcc a b hab t) i / D i)
  NormedSpace.exp ((x - a) • B) (c₀, b₀) +
    NormedSpace.exp (x • B) (∫ t in a..x, NormedSpace.exp (-t • B) (G t))

private lemma continuous_duhamelForcing {a b : ℝ} (hab : a ≤ b) {n : ℕ} (D : Fin n → ℝ)
    (f : C(Set.Icc a b, Fin n → ℝ)) :
    Continuous (fun t : ℝ ↦ ((0 : Fin n → ℝ), fun i : Fin n ↦ f (Set.projIcc a b hab t) i / D i)) :=
  continuous_const.prodMk (continuous_pi fun i ↦
    (((continuous_apply i).comp f.continuous).comp continuous_projIcc).div_const (D i))

private lemma continuous_exp_smul_op {n : ℕ}
    (B : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ))) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • B)) :=
  (differentiable_exp_smul_const ℝ B).continuous

private lemma duhamelState_at_left {a b : ℝ} (hab : a ≤ b) {n : ℕ} (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : C(Set.Icc a b, Fin n → ℝ)) (c₀ b₀ : Fin n → ℝ) :
    duhamelState hab D A f c₀ b₀ a = (c₀, b₀) := by
  simp [duhamelState, NormedSpace.exp_zero]

private lemma hasDerivAt_duhamelState_fst {a b : ℝ} (hab : a ≤ b) {n : ℕ} (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : C(Set.Icc a b, Fin n → ℝ)) (c₀ b₀ : Fin n → ℝ)
    (x : ℝ) :
    HasDerivAt (fun t ↦ (duhamelState hab D A f c₀ b₀ t).1)
      (duhamelState hab D A f c₀ b₀ x).2 x ∧
    HasDerivAt (fun t ↦ (duhamelState hab D A f c₀ b₀ t).2)
      (fun i ↦ -((A *ᵥ (duhamelState hab D A f c₀ b₀ x).1) i / D i) +
        f (Set.projIcc a b hab x) i / D i) x := by
  let B := firstOrderMatrixOp D A
  let G : ℝ → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun t ↦ (0, fun i ↦ f (Set.projIcc a b hab t) i / D i)
  have hG_cont : Continuous G := continuous_duhamelForcing hab D f
  have hI_cont : Continuous (fun t : ℝ ↦ NormedSpace.exp (-t • B) (G t)) :=
    ((continuous_exp_smul_op B).comp continuous_neg).clm_apply hG_cont
  have hlin : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
  have hexp := (hasDerivAt_exp_smul_const' B (x - a)).scomp x hlin
  have h1_raw := hexp.clm_apply (hasDerivAt_const x (c₀, b₀))
  have h1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t - a) • B) (c₀, b₀))
      (B (NormedSpace.exp ((x - a) • B) (c₀, b₀))) x := by
    convert h1_raw using 1
    · rfl
    · dsimp only [Function.comp_apply]
      simp only [one_smul, map_zero, add_zero]
      rfl
  have hI_deriv : HasDerivAt (fun t : ℝ ↦ ∫ s in a..t, NormedSpace.exp (-s • B) (G s))
      (NormedSpace.exp (-x • B) (G x)) x :=
    (hI_cont.integral_hasStrictDerivAt a x).hasDerivAt
  have h2_raw := (hasDerivAt_exp_smul_const' B x).clm_apply hI_deriv
  have hcancel : NormedSpace.exp (x • B) (NormedSpace.exp (-x • B) (G x)) = G x := by
    let Op := ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ))
    have hcomm : Commute (x • B) (-x • B) := ((Commute.refl B).smul_left x).smul_right (-x)
    have hr₁ : x • B ∈ Metric.eball (0 : Op) (NormedSpace.expSeries ℝ Op).radius :=
      (NormedSpace.expSeries_radius_eq_top ℝ Op).symm ▸ edist_lt_top (x • B) 0
    have hr₂ : -x • B ∈ Metric.eball (0 : Op) (NormedSpace.expSeries ℝ Op).radius :=
      (NormedSpace.expSeries_radius_eq_top ℝ Op).symm ▸ edist_lt_top (-x • B) 0
    have hexp' : NormedSpace.exp (x • B) * NormedSpace.exp (-x • B) = 1 := by
      rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm hr₁ hr₂, ← add_smul,
        add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    change (NormedSpace.exp (x • B) * NormedSpace.exp (-x • B)) (G x) = G x
    rw [hexp']
    rfl
  have h2 : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.exp (t • B) (∫ s in a..t, NormedSpace.exp (-s • B) (G s)))
      (B (NormedSpace.exp (x • B) (∫ s in a..x, NormedSpace.exp (-s • B) (G s))) + G x) x := by
    convert h2_raw using 1
    rw [hcancel]
    rfl
  have hY := h1.add h2
  have hfst := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt x hY
  have hsnd := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt x hY
  have hB : B (duhamelState hab D A f c₀ b₀ x) =
      ((duhamelState hab D A f c₀ b₀ x).2,
        fun i ↦ -((A *ᵥ (duhamelState hab D A f c₀ b₀ x).1) i / D i)) := by
    simpa [B] using firstOrderMatrixOp_apply D A
      (duhamelState hab D A f c₀ b₀ x).1 (duhamelState hab D A f c₀ b₀ x).2
  refine ⟨?_, ?_⟩
  · convert hfst using 1
    · rfl
    · have hder : (B (NormedSpace.exp ((x - a) • B) (c₀, b₀)) +
          (B (NormedSpace.exp (x • B) (∫ s in a..x, NormedSpace.exp (-s • B) (G s))) + G x)).1 =
          (duhamelState hab D A f c₀ b₀ x).2 := by
        rw [← add_assoc, ← B.map_add]
        change (B (duhamelState hab D A f c₀ b₀ x) + G x).1 = _
        rw [hB]
        simp [G]
      exact hder.symm
  · convert hsnd using 1
    · rfl
    · have hder : (B (NormedSpace.exp ((x - a) • B) (c₀, b₀)) +
          (B (NormedSpace.exp (x • B) (∫ s in a..x, NormedSpace.exp (-s • B) (G s))) + G x)).2 =
          fun i ↦ -((A *ᵥ (duhamelState hab D A f c₀ b₀ x).1) i / D i) +
            f (Set.projIcc a b hab x) i / D i := by
        rw [← add_assoc, ← B.map_add]
        change (B (duhamelState hab D A f c₀ b₀ x) + G x).2 = _
        rw [hB]
        rfl
      exact hder.symm

private def duhamelC2 {a b : ℝ} (hab : a ≤ b) {n : ℕ} (D : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : C(Set.Icc a b, Fin n → ℝ)) (c₀ b₀ : Fin n → ℝ) :
    C2Interval a b (Fin n → ℝ) :=
  C2Interval.mkOfHasDerivWithinAt
    (f := fun x ↦ (duhamelState hab D A f c₀ b₀ x).1)
    (f' := fun x ↦ (duhamelState hab D A f c₀ b₀ x).2)
    (f'' := fun x i ↦
      -((A *ᵥ (duhamelState hab D A f c₀ b₀ x).1) i / D i) +
        f (Set.projIcc a b hab x) i / D i)
    (fun t _ ↦ (hasDerivAt_duhamelState_fst hab D A f c₀ b₀ t).1.hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_duhamelState_fst hab D A f c₀ b₀ t).2.hasDerivWithinAt)
    (by
      have hY1 : Continuous (fun x ↦ (duhamelState hab D A f c₀ b₀ x).1) :=
        continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_duhamelState_fst hab D A f c₀ b₀ x).1.continuousAt
      refine (continuous_pi fun i ↦ ?_).continuousOn
      refine Continuous.add ?_ ?_
      · refine Continuous.neg (Continuous.div_const ?_ (D i))
        exact continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp hY1)
      · exact (((continuous_apply i).comp f.continuous).comp continuous_projIcc).div_const (D i))

private lemma neumannLinearOp_duhamelC2 {a b : ℝ} (hab : a ≤ b) {n : ℕ} (D : Fin n → ℝ)
    (hD : ∀ i, D i ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ) (f : C(Set.Icc a b, Fin n → ℝ))
    (c₀ b₀ : Fin n → ℝ) :
    (∀ (x : Set.Icc a b) (i : Fin n),
        D i * (duhamelC2 hab D A f c₀ b₀).secondDerivMap x i +
          (A *ᵥ (duhamelC2 hab D A f c₀ b₀) x) i = f x i) ∧
      (duhamelC2 hab D A f c₀ b₀).derivMap ⟨a, Set.left_mem_Icc.mpr hab⟩ = b₀ ∧
      (duhamelC2 hab D A f c₀ b₀).derivMap ⟨b, Set.right_mem_Icc.mpr hab⟩ =
        (duhamelState hab D A f c₀ b₀ b).2 := by
  refine ⟨fun x i ↦ ?_, ?_, rfl⟩
  · simp only [duhamelC2, C2Interval.secondDerivMap_mkOfHasDerivWithinAt_apply,
      C2Interval.mkOfHasDerivWithinAt_apply, Set.projIcc_of_mem hab x.property]
    field_simp [hD i]
    ring
  · simp [duhamelC2, duhamelState_at_left]

/-- **Invertibility characterization for `ODE.neumannLinearOp`**: for `a < b` and nonzero
diffusion entries `∀ i, D i ≠ 0`, the operator `neumannLinearOp a b hab.le n D A` is
continuously invertible if and only if `det (neumannModeMatrix a b n D A m) ≠ 0` for all
`m : ℕ`. -/
theorem isInvertible_neumannLinearOp_iff {a b : ℝ} (hab : a < b) (n : ℕ) (D : Fin n → ℝ)
    (hD : ∀ i, D i ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ) :
    (neumannLinearOp a b hab.le n D A).IsInvertible ↔
      ∀ m : ℕ, (neumannModeMatrix a b n D A m).det ≠ 0 := by
  constructor
  · intro hinv
    have hinj : Function.Injective (neumannLinearOp a b hab.le n D A) := hinv.injective
    have hker : LinearMap.ker (neumannLinearOp a b hab.le n D A :
        C2Interval a b (Fin n → ℝ) →ₗ[ℝ]
          C(Set.Icc a b, Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    exact (ker_neumannLinearOp_eq_bot_iff hab n D A).mp hker
  · intro hdet
    have hker : (neumannLinearOp a b hab.le n D A).ker = ⊥ :=
      (ker_neumannLinearOp_eq_bot_iff hab n D A).mpr hdet
    have hsurj : (neumannLinearOp a b hab.le n D A).range = ⊤ := by
      rw [LinearMap.range_eq_top]
      rintro ⟨f, b₀, b₁⟩
      let B := firstOrderMatrixOp D A
      let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        (LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
          ((NormedSpace.exp ((b - a) • B)).toLinearMap.comp
            (LinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ)))
      have hT_inj : Function.Injective T := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro c₀ hc₀
        let u₀ := duhamelC2 hab.le D A 0 c₀ 0
        have hu₀_sol := neumannLinearOp_duhamelC2 hab.le D hD A 0 c₀ 0
        have hu₀_db : u₀.derivMap ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0 := by
          rw [hu₀_sol.2.2]
          have hI0 : (∫ t in a..b, NormedSpace.exp (-t • firstOrderMatrixOp D A)
              ((0 : Fin n → ℝ), fun i ↦ (0 : C(Set.Icc a b, Fin n → ℝ))
                (Set.projIcc a b hab.le t) i / D i)) = 0 := by
            have hz : ∀ t : ℝ, NormedSpace.exp (-t • firstOrderMatrixOp D A)
                ((0 : Fin n → ℝ), fun i ↦ (0 : C(Set.Icc a b, Fin n → ℝ))
                  (Set.projIcc a b hab.le t) i / D i) = 0 := fun t ↦ by
              simp only [ContinuousMap.zero_apply, Pi.zero_apply, zero_div]
              change NormedSpace.exp (-t • firstOrderMatrixOp D A) 0 = 0
              exact map_zero _
            simp_rw [hz, intervalIntegral.integral_zero]
          have h0 : ((duhamelState hab.le D A 0 c₀ 0 b).2) = T c₀ := by
            dsimp only [duhamelState]
            rw [hI0, map_zero, add_zero]
            rfl
          rw [h0]
          exact hc₀
        have hu₀_ker : u₀ ∈ (neumannLinearOp a b hab.le n D A).ker := by
          change neumannLinearOp a b hab.le n D A u₀ = 0
          exact (neumannLinearOp_eq_iff hab.le D A u₀ 0 0 0).mpr
            ⟨hu₀_sol.1, hu₀_sol.2.1, hu₀_db⟩
        rw [hker, Submodule.mem_bot] at hu₀_ker
        have hval := congrArg (fun u : C2Interval a b (Fin n → ℝ) ↦
          u ⟨a, Set.left_mem_Icc.mpr hab.le⟩) hu₀_ker
        have hleft : u₀ ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = c₀ := by
          simp [u₀, duhamelC2, duhamelState_at_left]
        simpa [hleft] using hval
      have hT_surj : Function.Surjective T :=
        LinearMap.injective_iff_surjective.mp hT_inj
      let rem : Fin n → ℝ := (duhamelState hab.le D A f 0 b₀ b).2
      obtain ⟨c₀, hc₀⟩ := hT_surj (b₁ - rem)
      let u := duhamelC2 hab.le D A f c₀ b₀
      refine ⟨u, (neumannLinearOp_eq_iff hab.le D A u f b₀ b₁).mpr ?_⟩
      have hu_sol := neumannLinearOp_duhamelC2 hab.le D hD A f c₀ b₀
      refine ⟨hu_sol.1, hu_sol.2.1, ?_⟩
      rw [hu_sol.2.2]
      have hdecomp : (duhamelState hab.le D A f c₀ b₀ b).2 = T c₀ + rem := by
        have hsplit : (c₀, b₀) = (c₀, (0 : Fin n → ℝ)) + ((0 : Fin n → ℝ), b₀) := by ext <;> simp
        simp only [duhamelState, rem, T, B, LinearMap.comp_apply, LinearMap.inl_apply,
          ContinuousLinearMap.coe_coe, LinearMap.snd_apply]
        rw [hsplit, map_add]
        simp only [Prod.snd_add]
        abel
      rw [hdecomp, hc₀, sub_add_cancel]
    exact ⟨ContinuousLinearEquiv.ofBijective (neumannLinearOp a b hab.le n D A) hker hsurj,
      ContinuousLinearEquiv.coe_ofBijective (neumannLinearOp a b hab.le n D A) hker hsurj⟩

end Invertibility

/-! ### 4. Fredholm Orthogonality and Continuation Necessity -/

section FredholmOrthogonality

/-- **Fredholm orthogonality**: if `v` solves the homogeneous adjoint Neumann problem
`neumannLinearOp a b hab.le n D Aᵀ v = (0, 0, 0)`, then for every `w` satisfying homogeneous
Neumann boundary conditions `C2Interval.neumannBCL hab.le w = (0, 0)`, `L_{D, A}(w).1` is
`L²`-orthogonal to `v` under the `ℝ^n` dot product on `[a, b]`. -/
theorem integral_dotProduct_neumannLinearOp_eq_zero {a b : ℝ} (hab : a < b) {n : ℕ}
    (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) {v w : C2Interval a b (Fin n → ℝ)}
    (hv : neumannLinearOp a b hab.le n D Aᵀ v = (0, 0, 0))
    (hw : C2Interval.neumannBCL hab.le w = (0, 0)) :
    ∫ x in a..b,
        dotProduct ((neumannLinearOp a b hab.le n D A w).1 (Set.projIcc a b hab.le x))
          (v (Set.projIcc a b hab.le x)) = 0 := by
  have hv_eq := (neumannLinearOp_eq_iff hab.le D Aᵀ v 0 0 0).mp hv
  rcases hv_eq with ⟨hv_pde, hva, hvb⟩
  have hw_eq : w.derivMap ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0 ∧
      w.derivMap ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0 := by
    simpa only [C2Interval.neumannBCL_apply, Prod.mk.injEq] using hw
  rcases hw_eq with ⟨hwa, hwb⟩
  have hibp := C2Interval.integral_dotProduct_secondDeriv hab D w v hwa hwb hva hvb
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ dotProduct (fun i ↦ D i * w.secondDerivMap (Set.projIcc a b hab.le x) i)
        (v (Set.projIcc a b hab.le x))) volume a b :=
    (Continuous.dotProduct (continuous_pi fun i ↦ continuous_const.mul
      (((continuous_apply i).comp w.secondDerivMap.continuous).comp continuous_projIcc))
      (v.toContinuousMap.continuous.comp continuous_projIcc)).intervalIntegrable a b
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ dotProduct (A *ᵥ w (Set.projIcc a b hab.le x))
        (v (Set.projIcc a b hab.le x))) volume a b :=
    (Continuous.dotProduct (continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (((continuous_apply j).comp w.toContinuousMap.continuous).comp
        continuous_projIcc))
      (v.toContinuousMap.continuous.comp continuous_projIcc)).intervalIntegrable a b
  have hsplit :
      ∫ x in a..b,
          dotProduct ((neumannLinearOp a b hab.le n D A w).1 (Set.projIcc a b hab.le x))
            (v (Set.projIcc a b hab.le x)) =
        (∫ x in a..b, dotProduct (fun i ↦ D i * w.secondDerivMap (Set.projIcc a b hab.le x) i)
          (v (Set.projIcc a b hab.le x))) +
        ∫ x in a..b, dotProduct (A *ᵥ w (Set.projIcc a b hab.le x))
          (v (Set.projIcc a b hab.le x)) := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [neumannLinearOp_fst_apply]
    exact add_dotProduct _ _ _
  have hA_adj :
      ∫ x in a..b, dotProduct (A *ᵥ w (Set.projIcc a b hab.le x))
          (v (Set.projIcc a b hab.le x)) =
        ∫ x in a..b, dotProduct (w (Set.projIcc a b hab.le x))
          (Aᵀ *ᵥ v (Set.projIcc a b hab.le x)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
  have hint1' : IntervalIntegrable
      (fun x : ℝ ↦ dotProduct (w (Set.projIcc a b hab.le x))
        (fun i ↦ D i * v.secondDerivMap (Set.projIcc a b hab.le x) i)) volume a b :=
    (Continuous.dotProduct (w.toContinuousMap.continuous.comp continuous_projIcc)
      (continuous_pi fun i ↦ continuous_const.mul
        (((continuous_apply i).comp v.secondDerivMap.continuous).comp
          continuous_projIcc))).intervalIntegrable a b
  have hint2' : IntervalIntegrable
      (fun x : ℝ ↦ dotProduct (w (Set.projIcc a b hab.le x))
        (Aᵀ *ᵥ v (Set.projIcc a b hab.le x))) volume a b :=
    (Continuous.dotProduct (w.toContinuousMap.continuous.comp continuous_projIcc)
      (continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (((continuous_apply j).comp v.toContinuousMap.continuous).comp
          continuous_projIcc))).intervalIntegrable a b
  rw [hsplit, hibp, hA_adj, ← intervalIntegral.integral_add hint1' hint2']
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x _ ↦ ?_]
  · simp
  · rw [← dotProduct_add]
    have hzero : (fun i ↦ D i * v.secondDerivMap (Set.projIcc a b hab.le x) i) +
        Aᵀ *ᵥ v (Set.projIcc a b hab.le x) = 0 :=
      funext fun i ↦ hv_pde (Set.projIcc a b hab.le x) i
    rw [hzero, dotProduct_zero]

/-- **Fredholm continuation necessity**: along any `HasDerivAt` branch
`u : ℝ → C2Interval a b (Fin n → ℝ)` solving `D * (u θ)'' + Φ (θ, (u θ).toContinuousMap) = 0`
with homogeneous Neumann boundary conditions near `θ = 0`, where `Φ` is Fréchet differentiable at
`(0, (u 0).toContinuousMap)` with `u`-derivative `A`, the parameter derivative `DΦ (1, 0)` is
`L²`-orthogonal to every adjoint nullvector `v` solving
`neumannLinearOp a b hab.le n D Aᵀ v = (0, 0, 0)`. -/
theorem integral_dotProduct_deriv_eq_zero_of_continuation {a b : ℝ} (hab : a < b) {n : ℕ}
    (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) {v : C2Interval a b (Fin n → ℝ)}
    (hv : neumannLinearOp a b hab.le n D Aᵀ v = (0, 0, 0))
    {u : ℝ → C2Interval a b (Fin n → ℝ)} {u' : C2Interval a b (Fin n → ℝ)}
    (hu : HasDerivAt u u' 0)
    (hbc : ∀ᶠ θ in 𝓝 (0 : ℝ), C2Interval.neumannBCL hab.le (u θ) = (0, 0))
    {Φ : ℝ × C(Set.Icc a b, Fin n → ℝ) → C(Set.Icc a b, Fin n → ℝ)}
    {DΦ : ℝ × C(Set.Icc a b, Fin n → ℝ) →L[ℝ] C(Set.Icc a b, Fin n → ℝ)}
    (hΦ : HasFDerivAt Φ DΦ (0, (u 0).toContinuousMap))
    (hA : ∀ (δu : C(Set.Icc a b, Fin n → ℝ)) (x : Set.Icc a b), DΦ (0, δu) x = A *ᵥ δu x)
    (hsol : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ (x : Set.Icc a b) (i : Fin n),
      D i * (u θ).secondDerivMap x i + Φ (θ, (u θ).toContinuousMap) x i = 0) :
    ∫ x in a..b,
        dotProduct (DΦ (1, 0) (Set.projIcc a b hab.le x)) (v (Set.projIcc a b hab.le x)) = 0 := by
  have hu'_bc : C2Interval.neumannBCL hab.le u' = (0, 0) := by
    have h1 : HasDerivAt (fun θ ↦ C2Interval.neumannBCL hab.le (u θ))
        (C2Interval.neumannBCL hab.le u') 0 :=
      (C2Interval.neumannBCL (E := Fin n → ℝ) hab.le).hasFDerivAt.comp_hasDerivAt 0 hu
    have h2 : HasDerivAt (fun θ ↦ C2Interval.neumannBCL hab.le (u θ)) (0, 0) 0 :=
      (hasDerivAt_const (0 : ℝ) ((0, 0) : (Fin n → ℝ) × (Fin n → ℝ))).congr_of_eventuallyEq hbc
    exact h1.unique h2
  have hu_map : HasDerivAt (fun θ ↦ (u θ).toContinuousMap) u'.toContinuousMap 0 :=
    (C2Interval.toContinuousMapL (a := a) (b := b) (E := Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt
      0 hu
  have hpair : HasDerivAt (fun θ ↦ (θ, (u θ).toContinuousMap)) ((1 : ℝ), u'.toContinuousMap) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk hu_map
  have hΦ_comp : HasDerivAt (fun θ ↦ Φ (θ, (u θ).toContinuousMap))
      (DΦ ((1 : ℝ), u'.toContinuousMap)) 0 :=
    hΦ.comp_hasDerivAt 0 hpair
  have hu_sol_eq : (neumannLinearOp a b hab.le n D A u').1 = -DΦ (1, 0) := by
    ext x i
    have hdd_eval : HasDerivAt (fun θ ↦ (u θ).secondDerivMap x i) (u'.secondDerivMap x i) 0 :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (ContinuousMap.evalCLM ℝ x)).comp
          (C2Interval.secondDerivL (a := a) (b := b) (E := Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt
            0 hu
    have hΦ_eval : HasDerivAt (fun θ ↦ Φ (θ, (u θ).toContinuousMap) x i)
        (DΦ ((1 : ℝ), u'.toContinuousMap) x i) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (ContinuousMap.evalCLM ℝ x)).hasFDerivAt.comp_hasDerivAt 0 hΦ_comp
    have hsum : HasDerivAt (fun θ ↦ D i * (u θ).secondDerivMap x i +
        Φ (θ, (u θ).toContinuousMap) x i)
        (D i * u'.secondDerivMap x i + DΦ ((1 : ℝ), u'.toContinuousMap) x i) 0 :=
      (hdd_eval.const_mul (D i)).add hΦ_eval
    have hzero_deriv : HasDerivAt (fun θ ↦ D i * (u θ).secondDerivMap x i +
        Φ (θ, (u θ).toContinuousMap) x i) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (hsol.mono fun θ hθ ↦ hθ x i)
    have hid := hsum.unique hzero_deriv
    have hsplit_DΦ : DΦ ((1 : ℝ), u'.toContinuousMap) =
        DΦ (1, 0) + DΦ (0, u'.toContinuousMap) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit_DΦ, ContinuousMap.add_apply, Pi.add_apply, hA u'.toContinuousMap x] at hid
    simp only [neumannLinearOp_fst_apply, ContinuousMap.neg_apply, Pi.neg_apply]
    linarith
  have hfred := integral_dotProduct_neumannLinearOp_eq_zero hab D A hv hu'_bc
  have hcongr :
      ∫ x in a..b,
          dotProduct (DΦ (1, 0) (Set.projIcc a b hab.le x)) (v (Set.projIcc a b hab.le x)) =
        -(∫ x in a..b,
          dotProduct ((neumannLinearOp a b hab.le n D A u').1 (Set.projIcc a b hab.le x))
            (v (Set.projIcc a b hab.le x))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hu_sol_eq, ContinuousMap.neg_apply, neg_dotProduct, neg_neg]
  rw [hcongr, hfred, neg_zero]

end FredholmOrthogonality

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses on `[0, 1]` -/

section Witnesses

/-- Non-vacuity witness on `[0, 1]`: for `n = 2`, diffusion `D = ![1, 1 / 40]`, and negative
identity `A = -1`, the operator `ODE.neumannLinearOp` is continuously invertible. -/
theorem isInvertible_neumannLinearOp_neg_one_witness :
    (neumannLinearOp 0 1 zero_le_one 2 ![1, (1 : ℝ) / 40] (-1)).IsInvertible := by
  have hD : ∀ i : Fin 2, (![1, (1 : ℝ) / 40] : Fin 2 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num
  refine (isInvertible_neumannLinearOp_iff zero_lt_one 2 ![1, (1 : ℝ) / 40] hD (-1)).mpr fun m ↦ ?_
  have hdiag : neumannModeMatrix 0 1 2 ![1, (1 : ℝ) / 40] (-1) m =
      Matrix.diagonal (fun i : Fin 2 ↦
        -(((m : ℝ) * π / (1 - 0)) ^ 2 * (![1, (1 : ℝ) / 40] : Fin 2 → ℝ) i) - 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [sub_eq_add_neg]
    · simp [hij]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]
  have h0 : -(((m : ℝ) * π / (1 - 0)) ^ 2 * (![1, (1 : ℝ) / 40] : Fin 2 → ℝ) 0) - 1 < 0 := by
    have hs : 0 ≤ ((m : ℝ) * π / (1 - 0)) ^ 2 := sq_nonneg _
    simp only [Matrix.cons_val_zero]
    linarith
  have h1 : -(((m : ℝ) * π / (1 - 0)) ^ 2 * (![1, (1 : ℝ) / 40] : Fin 2 → ℝ) 1) - 1 < 0 := by
    have hs : 0 ≤ ((m : ℝ) * π / (1 - 0)) ^ 2 := sq_nonneg _
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  exact mul_ne_zero h0.ne h1.ne

/-- Resonant cosine mode `x ↦ (fun _ ↦ cos (π * x))` on `[0, 1]` in `C2Interval 0 1 (Fin 1 → ℝ)`. -/
def resonantModeWitness : C2Interval 0 1 (Fin 1 → ℝ) :=
  C2Interval.cosineMode 0 1 zero_lt_one 1 (fun _ ↦ 1)

/-- `ODE.resonantModeWitness` is nonzero in `C2Interval 0 1 (Fin 1 → ℝ)`. -/
theorem resonantModeWitness_ne_zero : resonantModeWitness ≠ 0 := by
  intro h
  have hval := congrArg (fun u : C2Interval 0 1 (Fin 1 → ℝ) ↦
    u ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ 0) h
  simp [resonantModeWitness] at hval

/-- `ODE.resonantModeWitness` lies in the kernel of `neumannLinearOp 0 1 zero_le_one 1 ![1]
(Matrix.diagonal ![π ^ 2])` (and hence also in its adjoint kernel). -/
theorem neumannLinearOp_resonantModeWitness :
    neumannLinearOp 0 1 zero_le_one 1 ![1] (Matrix.diagonal ![π ^ 2]) resonantModeWitness = 0 := by
  refine neumannLinearOp_cosineMode_eq_zero_of_mulVec_eq_zero zero_lt_one 1 ![1]
    (Matrix.diagonal ![π ^ 2]) 1 ?_
  ext i
  fin_cases i
  simp [neumannModeMatrix_mulVec, Matrix.mulVec_diagonal]

/-- Sharpness witness on `[0, 1]`: for `n = 1`, `D = ![1]`, and `A = Matrix.diagonal ![π ^ 2]`,
the first modal matrix has zero determinant (`det M₁ = 0`), so `ODE.neumannLinearOp` fails to be
invertible. -/
theorem not_isInvertible_neumannLinearOp_resonant_witness :
    ¬ (neumannLinearOp 0 1 zero_le_one 1 ![1] (Matrix.diagonal ![π ^ 2])).IsInvertible := by
  intro hinv
  have hD : ∀ i : Fin 1, (![1] : Fin 1 → ℝ) i ≠ 0 := by
    intro i; fin_cases i; norm_num
  have hdet := (isInvertible_neumannLinearOp_iff zero_lt_one 1 ![1] hD
    (Matrix.diagonal ![π ^ 2])).mp hinv 1
  have hM1 : neumannModeMatrix 0 1 1 ![1] (Matrix.diagonal ![π ^ 2]) 1 = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [hM1, Matrix.det_zero] at hdet
  exact hdet rfl

/-- Explicit Fredholm pairing witness: `cos (π x)` has inner product `1 / 2 ≠ 0` against the
adjoint nullvector `ODE.resonantModeWitness` on `[0, 1]`, obstructing solvability of
`w'' + π² w = cos (π x)` with homogeneous Neumann boundary conditions. -/
theorem integral_dotProduct_cos_resonantModeWitness :
    ∫ x in (0 : ℝ)..1,
        dotProduct (fun _ : Fin 1 ↦ Real.cos (π * x))
          (resonantModeWitness (Set.projIcc 0 1 zero_le_one x)) = 1 / 2 := by
  have hcongr :
      ∫ x in (0 : ℝ)..1,
          dotProduct (fun _ : Fin 1 ↦ Real.cos (π * x))
            (resonantModeWitness (Set.projIcc 0 1 zero_le_one x)) =
        ∫ x in (0 : ℝ)..1, Real.cos ((1 : ℕ) * π * (x - 0) / (1 - 0)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [resonantModeWitness, C2Interval.cosineMode_apply, Set.projIcc_of_mem zero_le_one hx,
      dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, mul_one, Nat.cast_one, one_mul,
      sub_zero, div_one, sq]
  rw [hcongr, TauCeti.integral_cos_sq_pos (a := 0) (b := 1) one_pos]
  norm_num

/-- Non-existence of a homogeneous Neumann solution for the resonant forcing `cos (π x)`,
illustrating the Fredholm obstruction from `ODE.integral_dotProduct_neumannLinearOp_eq_zero`. -/
theorem not_exists_neumannLinearOp_eq_cos_witness :
    ¬ ∃ w : C2Interval 0 1 (Fin 1 → ℝ),
      C2Interval.neumannBCL zero_le_one w = (0, 0) ∧
        ∀ x : Set.Icc (0 : ℝ) 1,
          (neumannLinearOp 0 1 zero_le_one 1 ![1] (Matrix.diagonal ![π ^ 2]) w).1 x =
            fun _ ↦ Real.cos (π * (x : ℝ)) := by
  rintro ⟨w, hw_bc, hw_eq⟩
  have hadj : neumannLinearOp 0 1 zero_le_one 1 ![1]
      (Matrix.diagonal ![π ^ 2])ᵀ resonantModeWitness = (0, 0, 0) := by
    have h := neumannLinearOp_resonantModeWitness
    simpa only [Matrix.diagonal_transpose, Prod.mk_zero_zero] using h
  have horth := integral_dotProduct_neumannLinearOp_eq_zero zero_lt_one ![1]
    (Matrix.diagonal ![π ^ 2]) hadj hw_bc
  have hpair :
      ∫ x in (0 : ℝ)..1,
          dotProduct (fun _ : Fin 1 ↦ Real.cos (π * x))
            (resonantModeWitness (Set.projIcc 0 1 zero_le_one x)) = 0 := by
    have hcongr :
        ∫ x in (0 : ℝ)..1,
            dotProduct (fun _ : Fin 1 ↦ Real.cos (π * x))
              (resonantModeWitness (Set.projIcc 0 1 zero_le_one x)) =
          ∫ x in (0 : ℝ)..1,
            dotProduct ((neumannLinearOp 0 1 zero_le_one 1 ![1]
              (Matrix.diagonal ![π ^ 2]) w).1 (Set.projIcc 0 1 zero_le_one x))
              (resonantModeWitness (Set.projIcc 0 1 zero_le_one x)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [hw_eq (Set.projIcc 0 1 zero_le_one x), Set.projIcc_of_mem zero_le_one hx]
    rw [hcongr, horth]
  linarith [integral_dotProduct_cos_resonantModeWitness]

end Witnesses

end ODE
