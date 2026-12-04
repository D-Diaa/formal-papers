module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel

/-!
# Odd Homogeneous Calderón–Zygmund Kernels, Riesz Kernels, and Dyadic Wavelets

This module develops vector-valued and coordinate Riesz convolution kernels on finite-dimensional
Euclidean spaces, odd positively $(-n)$-homogeneous Calderón–Zygmund kernels of regularity $C^k$,
$C^2$, and $C^\infty$ on $\mathbb{R}^{n+1} \setminus \{0\}$, Hörmander tail integrability bounds
under polynomial ball-growth conditions via `TauCeti`, and smooth compactly supported odd
Littlewood–Paley wavelet kernels together with their dyadic rescalings.

## Main declarations

- `MeasureTheory.rieszLayerKernel`, `MeasureTheory.rieszCoordKernel`: vector-valued and coordinate
  $d$-dimensional Riesz kernels $\lVert x \rVert^{-d-1} x$ and $\lVert x \rVert^{-d-1} x_j$ on
  $\mathbb{R}^m$, together with oddness, decay, positive $(-d)$-homogeneity, and off-origin
  smoothness.
- `MeasureTheory.IsOddHomogeneousKernelOfOrder`, `MeasureTheory.IsC2OddHomogeneousKernel`,
  `MeasureTheory.IsSmoothOddHomogeneousKernel`: odd positively $(-n)$-homogeneous scalar kernels
  on $\mathbb{R}^{n+1} \setminus \{0\}$, sphere-compactness size bounds for $K$, $D K$, and
  $D^2 K$, off-diagonal Lipschitz estimates for $D K$, half-line constancy at $n = 0$, and Riesz
  and non-tautology witnesses (`MeasureTheory.isOddHomogeneousKernelOfOrder_rieszCoordKernel`,
  `MeasureTheory.not_isOddHomogeneousKernelOfOrder_norm_rpow`,
  `MeasureTheory.not_isOddHomogeneousKernelOfOrder_proj`,
  `MeasureTheory.not_isSmoothOddHomogeneousKernel_norm_rpow`,
  `MeasureTheory.not_isSmoothOddHomogeneousKernel_proj`).
- `MeasureTheory.IsC2OddHomogeneousKernel.exists_norm_sub_le_mul_rpow`,
  `MeasureTheory.setLIntegral_enorm_sub_le_of_norm_sub_le`,
  `MeasureTheory.IsC2OddHomogeneousKernel.exists_setLIntegral_enorm_sub_le`: standard smoothness
  and uniform Hörmander tail $L^1$ bounds via
  `TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow`.
- `MeasureTheory.IsSmoothCompactOddKernel`, `MeasureTheory.dyadicScaledKernel`,
  `MeasureTheory.exists_isSmoothCompactOddKernel_pos_on_Ioo`,
  `MeasureTheory.IsSmoothCompactOddKernel.tsum_dyadicScaledKernel_zero_sq_lt_top`: smooth
  compactly supported odd Littlewood–Paley wavelet kernels, explicit bump wavelet witnesses, and
  pointwise square summability across dyadic scales at dimension $d = 0$.
-/

@[expose] public section

open Set Filter Metric EuclideanSpace
open scoped ENNReal NNReal Topology ContDiff

namespace MeasureTheory

/-! ### Vector and coordinate Riesz kernels -/

section RieszKernels

/-- Vector-valued $d$-dimensional Riesz convolution kernel
$K_d(x) := \lVert x \rVert^{-d - 1} x$ on $\mathbb{R}^m$ (vanishing at $x = 0$). -/
noncomputable def rieszLayerKernel {m : ℕ} (d : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ‖x‖ ^ (-(d : ℝ) - 1) • x

/-- Definitional expansion of `MeasureTheory.rieszLayerKernel`. -/
lemma rieszLayerKernel_def {m d : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    rieszLayerKernel d x = ‖x‖ ^ (-(d : ℝ) - 1) • x := rfl

/-- Coordinate evaluation of `MeasureTheory.rieszLayerKernel`. -/
@[simp, grind =] lemma rieszLayerKernel_coord {m d : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    rieszLayerKernel d x j = ‖x‖ ^ (-(d : ℝ) - 1) * x j := by
  simp [rieszLayerKernel_def]

/-- `MeasureTheory.rieszLayerKernel` vanishes at the origin. -/
@[simp] theorem rieszLayerKernel_zero {m d : ℕ} :
    rieszLayerKernel d (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [rieszLayerKernel_def]

/-- Oddness of `MeasureTheory.rieszLayerKernel`: $K_d(-x) = -K_d(x)$. -/
theorem rieszLayerKernel_neg {m d : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    rieszLayerKernel d (-x) = -rieszLayerKernel d x := by
  simp [rieszLayerKernel_def]

/-- Off-origin norm identity $\lVert K_d(x) \rVert = \lVert x \rVert^{-d}$ for $x \ne 0$ on
$\mathbb{R}^m$. -/
theorem norm_rieszLayerKernel_of_ne_zero {m d : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ‖rieszLayerKernel d x‖ = ‖x‖ ^ (-(d : ℝ)) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [rieszLayerKernel_def, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _),
    ← Real.rpow_add_one hx_pos.ne', sub_add_cancel]

/-- Pointwise norm bound $\lVert K_d(x) \rVert \le \lVert x \rVert^{-d}$ on $\mathbb{R}^m$. -/
theorem norm_rieszLayerKernel_le {m d : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖rieszLayerKernel d x‖ ≤ ‖x‖ ^ (-(d : ℝ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [rieszLayerKernel_zero, norm_zero]
    exact Real.rpow_nonneg (le_refl 0) _
  · exact (norm_rieszLayerKernel_of_ne_zero hx).le

/-- Positive $(-d)$-homogeneity of `MeasureTheory.rieszLayerKernel` on
$\mathbb{R}^m \setminus \{0\}$. -/
theorem rieszLayerKernel_smul_of_pos {m d : ℕ} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    rieszLayerKernel d (r • x) = r ^ (-(d : ℝ)) • rieszLayerKernel d x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_pow : r ^ (-(d : ℝ) - 1) * r = r ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
  rw [rieszLayerKernel_def, rieszLayerKernel_def, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le hx_pos.le, smul_smul, smul_smul]
  congr 1
  calc r ^ (-(d : ℝ) - 1) * ‖x‖ ^ (-(d : ℝ) - 1) * r
      = (r ^ (-(d : ℝ) - 1) * r) * ‖x‖ ^ (-(d : ℝ) - 1) := by ring
    _ = r ^ (-(d : ℝ)) * ‖x‖ ^ (-(d : ℝ) - 1) := by rw [hr_pow]

/-- Coordinate $d$-dimensional Riesz kernel $K_{d, j}(x) := \lVert x \rVert^{-d - 1} x_j$ on
$\mathbb{R}^m$ (vanishing at $x = 0$). -/
noncomputable def rieszCoordKernel {m : ℕ} (d : ℕ) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  rieszLayerKernel d x j

/-- Definitional evaluation of `MeasureTheory.rieszCoordKernel` in terms of
`MeasureTheory.rieszLayerKernel`. -/
@[simp, grind =] lemma rieszCoordKernel_apply {m d : ℕ} (j : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) :
    rieszCoordKernel d j x = rieszLayerKernel d x j := rfl

/-- Explicit scalar formula $K_{d, j}(x) = \lVert x \rVert^{-d - 1} x_j$ for
`MeasureTheory.rieszCoordKernel`. -/
theorem rieszCoordKernel_eq_mul {m d : ℕ} (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    rieszCoordKernel d j x = ‖x‖ ^ (-(d : ℝ) - 1) * x j := by
  rw [rieszCoordKernel_apply, rieszLayerKernel_coord]

/-- `MeasureTheory.rieszCoordKernel` vanishes at the origin. -/
theorem rieszCoordKernel_zero {m d : ℕ} (j : Fin m) :
    rieszCoordKernel d j (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp

/-- Oddness of `MeasureTheory.rieszCoordKernel`: $K_{d, j}(-x) = -K_{d, j}(x)$. -/
theorem rieszCoordKernel_neg {m d : ℕ} (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    rieszCoordKernel d j (-x) = -rieszCoordKernel d j x := by
  simp

/-- Pointwise coordinate bound $|K_{d, j}(x)| \le \lVert K_d(x) \rVert$ on $\mathbb{R}^m$. -/
theorem abs_rieszCoordKernel_le_norm {m d : ℕ} (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    |rieszCoordKernel d j x| ≤ ‖rieszLayerKernel d x‖ := by
  rw [rieszCoordKernel_apply]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (rieszLayerKernel d x) j

/-- Pointwise decay $|K_{d, j}(x)| \le \lVert x \rVert^{-d}$ on $\mathbb{R}^m$. -/
theorem abs_rieszCoordKernel_le {m d : ℕ} (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    |rieszCoordKernel d j x| ≤ ‖x‖ ^ (-(d : ℝ)) :=
  (abs_rieszCoordKernel_le_norm j x).trans (norm_rieszLayerKernel_le x)

/-- Positive $(-d)$-homogeneity of `MeasureTheory.rieszCoordKernel` on
$\mathbb{R}^m \setminus \{0\}$. -/
theorem rieszCoordKernel_smul_of_pos {m d : ℕ} (j : Fin m) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    rieszCoordKernel d j (r • x) = r ^ (-(d : ℝ)) * rieszCoordKernel d j x := by
  have h := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j)
    (rieszLayerKernel_smul_of_pos (d := d) hr hx)
  simpa only [rieszCoordKernel_apply, PiLp.smul_apply, smul_eq_mul] using h

/-- Non-degeneracy of `MeasureTheory.rieszCoordKernel` at the standard basis vector $e_j$. -/
theorem rieszCoordKernel_single_same {m d : ℕ} (j : Fin m) :
    rieszCoordKernel d j (single j 1) = 1 := by
  rw [rieszCoordKernel_eq_mul]
  simp [PiLp.norm_single]

/-- Off-origin $C^k$ smoothness of `MeasureTheory.rieszCoordKernel` on
$\mathbb{R}^m \setminus \{0\}$. -/
theorem contDiffOn_rieszCoordKernel {m d : ℕ} {k : WithTop ℕ∞} (j : Fin m) :
    ContDiffOn ℝ k (rieszCoordKernel d j) ({0}ᶜ) := by
  have hnorm : ContDiffOn ℝ k (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖) ({0}ᶜ) :=
    fun x hx ↦ (contDiffAt_norm ℝ (mem_compl_singleton_iff.mp hx)).contDiffWithinAt
  have hrpow : ContDiffOn ℝ k
      (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ (-(d : ℝ) - 1)) ({0}ᶜ) :=
    hnorm.rpow_const_of_ne fun _ hx ↦ norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hx)
  exact (hrpow.mul
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.contDiffOn).congr
    fun x _ ↦ rieszCoordKernel_eq_mul j x

end RieszKernels

/-! ### Odd positively homogeneous kernels on $\mathbb{R}^{n+1} \setminus \{0\}$ -/

section OddHomogeneousKernels

/-- Odd positively $(-n)$-homogeneous scalar kernel of regularity $C^k$ on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
def IsOddHomogeneousKernelOfOrder {n : ℕ} (k : WithTop ℕ∞)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  ContDiffOn ℝ k K ({0}ᶜ) ∧
    (∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 → K (-x) = -K x) ∧
    ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 →
      K (r • x) = r ^ (-(n : ℝ)) * K x

/-- Definitional characterization of `MeasureTheory.IsOddHomogeneousKernelOfOrder`. -/
@[simp, grind =] lemma isOddHomogeneousKernelOfOrder_iff {n : ℕ} {k : WithTop ℕ∞}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} :
    IsOddHomogeneousKernelOfOrder k K ↔
      ContDiffOn ℝ k K ({0}ᶜ) ∧
        (∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 → K (-x) = -K x) ∧
        ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 →
          K (r • x) = r ^ (-(n : ℝ)) * K x := Iff.rfl

/-- Regularity monotonicity of `MeasureTheory.IsOddHomogeneousKernelOfOrder`. -/
theorem IsOddHomogeneousKernelOfOrder.mono {n : ℕ} {k₁ k₂ : WithTop ℕ∞} (hk : k₁ ≤ k₂)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsOddHomogeneousKernelOfOrder k₂ K) :
    IsOddHomogeneousKernelOfOrder k₁ K :=
  ⟨hK.1.of_le hk, hK.2.1, hK.2.2⟩

private lemma exists_norm_le_rpow_of_smul {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin (n + 1)) → F} {α : ℝ}
    (hcont : ContinuousOn g ({0}ᶜ))
    (hsmul : ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 →
      g (r • x) = r ^ α • g x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 →
      ‖g x‖ ≤ M * ‖x‖ ^ α := by
  have hS_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ⊆ ({0}ᶜ) :=
    fun w hw h0 ↦ by rw [mem_singleton_iff] at h0; subst h0; simp at hw
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    ).exists_bound_of_continuousOn (hcont.mono hS_sub)
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℝ (Fin (n + 1)) := ‖x‖⁻¹ • x
  have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero hx_pos.ne') hx
  have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
  have hx_eq : g x = ‖x‖ ^ α • g u := by
    conv_lhs => rw [show x = ‖x‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']]
    exact hsmul hx_pos hu_ne
  rw [hx_eq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM₀ u hu_sph).trans (le_max_left _ _))
    (Real.rpow_nonneg hx_pos.le _)

/-- Uniform pointwise size bound $|K(x)| \le C_K \lVert x \rVert^{-n}$ on
$\mathbb{R}^{n+1} \setminus \{0\}$ from continuity on the compact unit sphere $S^n$ and
$(-n)$-homogeneity. -/
theorem IsOddHomogeneousKernelOfOrder.exists_abs_le {n : ℕ} {k : WithTop ℕ∞}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsOddHomogeneousKernelOfOrder k K) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 →
      |K x| ≤ C_K * ‖x‖ ^ (-(n : ℝ)) := by
  simpa only [Real.norm_eq_abs] using
    exists_norm_le_rpow_of_smul hK.1.continuousOn fun _ hr _ hx ↦ hK.2.2 hr hx

/-- $C^2$ odd positively $(-n)$-homogeneous convolution kernel on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
def IsC2OddHomogeneousKernel {n : ℕ} (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  IsOddHomogeneousKernelOfOrder 2 K

/-- Definitional expansion of `MeasureTheory.IsC2OddHomogeneousKernel`. -/
lemma isC2OddHomogeneousKernel_def {n : ℕ} (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    IsC2OddHomogeneousKernel K = IsOddHomogeneousKernelOfOrder 2 K := rfl

/-- Definitional characterization of `MeasureTheory.IsC2OddHomogeneousKernel`. -/
@[simp, grind =] lemma isC2OddHomogeneousKernel_iff {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} :
    IsC2OddHomogeneousKernel K ↔
      ContDiffOn ℝ 2 K ({0}ᶜ) ∧
        (∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 → K (-x) = -K x) ∧
        ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 →
          K (r • x) = r ^ (-(n : ℝ)) * K x := Iff.rfl

/-- Smooth ($C^\infty$) odd positively $(-n)$-homogeneous convolution kernel on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
def IsSmoothOddHomogeneousKernel {n : ℕ} (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  IsOddHomogeneousKernelOfOrder ∞ K

/-- Definitional expansion of `MeasureTheory.IsSmoothOddHomogeneousKernel`. -/
lemma isSmoothOddHomogeneousKernel_def {n : ℕ} (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    IsSmoothOddHomogeneousKernel K = IsOddHomogeneousKernelOfOrder ∞ K := rfl

/-- Definitional characterization of `MeasureTheory.IsSmoothOddHomogeneousKernel`. -/
@[simp, grind =] lemma isSmoothOddHomogeneousKernel_iff {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} :
    IsSmoothOddHomogeneousKernel K ↔
      ContDiffOn ℝ ∞ K ({0}ᶜ) ∧
        (∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 → K (-x) = -K x) ∧
        ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 →
          K (r • x) = r ^ (-(n : ℝ)) * K x := Iff.rfl

/-- Every smooth odd $(-n)$-homogeneous kernel is a $C^2$ odd $(-n)$-homogeneous kernel. -/
theorem IsSmoothOddHomogeneousKernel.isC2OddHomogeneousKernel {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsSmoothOddHomogeneousKernel K) :
    IsC2OddHomogeneousKernel K :=
  IsOddHomogeneousKernelOfOrder.mono (by simp) hK

/-- Positive witness: every coordinate Riesz kernel $z \mapsto \lVert z \rVert^{-n-1} z_j$ on
$\mathbb{R}^{n+1}$ is an odd positively $(-n)$-homogeneous kernel of arbitrary regularity $C^k$ on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem isOddHomogeneousKernelOfOrder_rieszCoordKernel (n : ℕ) (k : WithTop ℕ∞)
    (j : Fin (n + 1)) :
    IsOddHomogeneousKernelOfOrder k (rieszCoordKernel n j) :=
  ⟨contDiffOn_rieszCoordKernel (d := n) (k := k) j, fun x _ ↦ rieszCoordKernel_neg j x,
    fun _ hr _ hx ↦ rieszCoordKernel_smul_of_pos j hr hx⟩

/-- Positive witness: every coordinate Riesz kernel $z \mapsto \lVert z \rVert^{-n-1} z_j$ on
$\mathbb{R}^{n+1}$ is smooth, odd, and positively $(-n)$-homogeneous on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem isSmoothOddHomogeneousKernel_rieszCoordKernel (n : ℕ) (j : Fin (n + 1)) :
    IsSmoothOddHomogeneousKernel (rieszCoordKernel n j) :=
  isOddHomogeneousKernelOfOrder_rieszCoordKernel n ∞ j

/-- Positive witness: every coordinate Riesz kernel satisfies
`MeasureTheory.IsC2OddHomogeneousKernel`. -/
theorem isC2OddHomogeneousKernel_rieszCoordKernel (n : ℕ) (j : Fin (n + 1)) :
    IsC2OddHomogeneousKernel (rieszCoordKernel n j) :=
  (isSmoothOddHomogeneousKernel_rieszCoordKernel n j).isC2OddHomogeneousKernel

/-- Non-tautology witness: for every regularity order $k$, the radial $(-n)$-homogeneous kernel
$x \mapsto \lVert x \rVert^{-n}$ on $\mathbb{R}^{n+1}$ fails
`MeasureTheory.IsOddHomogeneousKernelOfOrder` by violating oddness at $e_0$. -/
theorem not_isOddHomogeneousKernelOfOrder_norm_rpow (n : ℕ) (k : WithTop ℕ∞) :
    ¬ IsOddHomogeneousKernelOfOrder k
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ (-(n : ℝ))) := by
  intro h
  have hodd := h.2.1 (by simp : (single (0 : Fin (n + 1)) (1 : ℝ)) ≠ 0)
  simp only [norm_neg, PiLp.norm_single, Real.norm_eq_abs, abs_one, Real.one_rpow] at hodd
  linarith

/-- Non-tautology witness: for every regularity order $k$ and $n \in \mathbb{N}$, the linear
coordinate projection $x \mapsto x_0$ on $\mathbb{R}^{n+1}$ fails
`MeasureTheory.IsOddHomogeneousKernelOfOrder` by violating degree-$(-n)$ homogeneity. -/
theorem not_isOddHomogeneousKernelOfOrder_proj (n : ℕ) (k : WithTop ℕ∞) :
    ¬ IsOddHomogeneousKernelOfOrder k (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) := by
  intro h
  have hhom := h.2.2 (r := 2) zero_lt_two (by simp : (single (0 : Fin (n + 1)) (1 : ℝ)) ≠ 0)
  simp only [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one] at hhom
  have hle : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg n))
  linarith

/-- Non-tautology witness: the smooth radial $(-n)$-homogeneous kernel
$x \mapsto \lVert x \rVert^{-n}$ on $\mathbb{R}^{n+1}$ fails
`MeasureTheory.IsSmoothOddHomogeneousKernel` by violating oddness. -/
theorem not_isSmoothOddHomogeneousKernel_norm_rpow (n : ℕ) :
    ¬ IsSmoothOddHomogeneousKernel
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ (-(n : ℝ))) :=
  not_isOddHomogeneousKernelOfOrder_norm_rpow n ∞

/-- Non-tautology witness: for every $n \in \mathbb{N}$, the smooth odd linear coordinate function
$x \mapsto x_0$ on $\mathbb{R}^{n+1}$ fails `MeasureTheory.IsSmoothOddHomogeneousKernel` by
violating degree-$(-n)$ homogeneity. -/
theorem not_isSmoothOddHomogeneousKernel_proj (n : ℕ) :
    ¬ IsSmoothOddHomogeneousKernel (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) :=
  not_isOddHomogeneousKernelOfOrder_proj n ∞

/-- Non-tautology witness: the smooth radial $(-n)$-homogeneous kernel
$x \mapsto \lVert x \rVert^{-n}$ fails `MeasureTheory.IsC2OddHomogeneousKernel` by violating
oddness. -/
theorem not_isC2OddHomogeneousKernel_norm_rpow (n : ℕ) :
    ¬ IsC2OddHomogeneousKernel
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ (-(n : ℝ))) :=
  not_isOddHomogeneousKernelOfOrder_norm_rpow n 2

/-- Non-tautology witness: for every $n \in \mathbb{N}$, the smooth odd linear coordinate function
$x \mapsto x_0$ fails `MeasureTheory.IsC2OddHomogeneousKernel` by violating degree-$(-n)$
homogeneity. -/
theorem not_isC2OddHomogeneousKernel_proj (n : ℕ) :
    ¬ IsC2OddHomogeneousKernel (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) :=
  not_isOddHomogeneousKernelOfOrder_proj n 2

private lemma continuousOn_fderiv_compl_zero {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin m) → F} {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hg : ContDiffOn ℝ k g ({0}ᶜ)) :
    ContinuousOn (fderiv ℝ g) ({0}ᶜ) := by
  have hopen : IsOpen (({0} : Set (EuclideanSpace ℝ (Fin m)))ᶜ) :=
    isClosed_singleton.isOpen_compl
  exact (hg.continuousOn_fderivWithin hopen.uniqueDiffOn hk).congr
    fun _ hw ↦ (fderivWithin_of_isOpen hopen hw).symm

private lemma fderiv_smul_compl_zero {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin m) → F} {α : ℝ}
    (hsmul : ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ≠ 0 →
      g (r • x) = r ^ α • g x)
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    fderiv ℝ g (r • x) = r ^ (α - 1) • fderiv ℝ g x := by
  have hev : (fun z ↦ g (r • z)) =ᶠ[𝓝 x] fun z ↦ r ^ α • g z := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with z hz using hsmul hr hz
  have heq : r • fderiv ℝ g (r • x) = r ^ α • fderiv ℝ g x := by
    rw [← fderiv_comp_smul]
    exact hev.fderiv_eq.trans (congr_fun (fderiv_const_smul_field (r ^ α)) x)
  calc fderiv ℝ g (r • x)
      = r⁻¹ • r • fderiv ℝ g (r • x) := (inv_smul_smul₀ hr.ne' _).symm
    _ = r⁻¹ • r ^ α • fderiv ℝ g x := by rw [heq]
    _ = r ^ (α - 1) • fderiv ℝ g x := by
        rw [smul_smul, mul_comm, ← Real.rpow_neg_one r, ← Real.rpow_add hr, sub_eq_add_neg]

/-- Off-origin continuity of a $C^2$ odd $(-n)$-homogeneous kernel on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem IsC2OddHomogeneousKernel.continuousOn_compl_zero {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsC2OddHomogeneousKernel K) :
    ContinuousOn K ({0}ᶜ) :=
  hK.1.continuousOn

/-- Off-origin continuity of the Fréchet derivative $D K$ on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem IsC2OddHomogeneousKernel.continuousOn_fderiv {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsC2OddHomogeneousKernel K) :
    ContinuousOn (fderiv ℝ K) ({0}ᶜ) :=
  continuousOn_fderiv_compl_zero (by norm_num) hK.1

/-- Fréchet-derivative $(-n - 1)$-homogeneity $D K(r x) = r^{-n - 1} D K(x)$ for $r > 0$ and
$x \ne 0$. -/
theorem IsC2OddHomogeneousKernel.fderiv_smul_of_pos {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsC2OddHomogeneousKernel K)
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) :
    fderiv ℝ K (r • x) = r ^ (-(n : ℝ) - 1) • fderiv ℝ K x :=
  fderiv_smul_compl_zero (fun _ hr _ hx ↦ hK.2.2 hr hx) hr hx

/-- Uniform gradient decay $\lVert D K(x) \rVert \le M_K \lVert x \rVert^{-n - 1}$ on
$\mathbb{R}^{n+1} \setminus \{0\}$ for any $C^2$ odd $(-n)$-homogeneous kernel. -/
theorem IsC2OddHomogeneousKernel.exists_norm_fderiv_le {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsC2OddHomogeneousKernel K) :
    ∃ M_K : ℝ, 0 ≤ M_K ∧ ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 →
      ‖fderiv ℝ K x‖ ≤ M_K * ‖x‖ ^ (-(n : ℝ) - 1) :=
  exists_norm_le_rpow_of_smul hK.continuousOn_fderiv
    fun _ hr _ hx ↦ hK.fderiv_smul_of_pos hr hx

/-- Continuous differentiability of $D K$ on $\mathbb{R}^{n+1} \setminus \{0\}$ for any $C^2$
odd $(-n)$-homogeneous kernel $K$. -/
theorem IsC2OddHomogeneousKernel.contDiffOn_fderiv {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsC2OddHomogeneousKernel K) :
    ContDiffOn ℝ 1 (fderiv ℝ K) ({0}ᶜ) := by
  have hopen : IsOpen (({0} : Set (EuclideanSpace ℝ (Fin (n + 1))))ᶜ) :=
    isClosed_singleton.isOpen_compl
  exact (hK.1.fderivWithin hopen.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr
    fun _ hw ↦ (fderivWithin_of_isOpen hopen hw).symm

/-- Second-Fréchet-derivative $(-n - 2)$-homogeneity $D(D K)(r x) = r^{-n - 2} D(D K)(x)$ for
$r > 0$ and $x \ne 0$. -/
theorem IsC2OddHomogeneousKernel.fderiv_fderiv_smul_of_pos {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsC2OddHomogeneousKernel K)
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ K) (r • x) = r ^ (-(n : ℝ) - 2) • fderiv ℝ (fderiv ℝ K) x := by
  have h := fderiv_smul_compl_zero (fun _ hr _ hx ↦ hK.fderiv_smul_of_pos hr hx) hr hx
  rwa [show -(n : ℝ) - 1 - 1 = -(n : ℝ) - 2 by ring] at h

/-- Uniform second-derivative decay $\lVert D(D K)(x) \rVert \le M_2 \lVert x \rVert^{-n - 2}$
on $\mathbb{R}^{n+1} \setminus \{0\}$ for any $C^2$ odd $(-n)$-homogeneous kernel. -/
theorem IsC2OddHomogeneousKernel.exists_norm_fderiv_fderiv_le {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsC2OddHomogeneousKernel K) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ≠ 0 →
      ‖fderiv ℝ (fderiv ℝ K) x‖ ≤ M₂ * ‖x‖ ^ (-(n : ℝ) - 2) :=
  exists_norm_le_rpow_of_smul (continuousOn_fderiv_compl_zero le_rfl hK.contDiffOn_fderiv)
    fun _ hr _ hx ↦ hK.fderiv_fderiv_smul_of_pos hr hx

/-- Off-diagonal Calderón–Zygmund Lipschitz regularity of the gradient kernel
$(x, y) \mapsto D K(x - y)$: there exists $C_\theta > 0$ such that whenever $x \ne y$ and
$\lVert y - y' \rVert \le \tfrac{1}{2} \lVert x - y \rVert$,
$\lVert D K(x - y) - D K(x - y') \rVert \le
C_\theta \lVert y - y' \rVert \lVert x - y \rVert^{-n-2}$. -/
theorem IsC2OddHomogeneousKernel.exists_norm_fderiv_sub_le {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsC2OddHomogeneousKernel K) :
    ∃ C_θ : ℝ, 0 < C_θ ∧ ∀ ⦃x y y' : EuclideanSpace ℝ (Fin (n + 1))⦄,
      x ≠ y → ‖y - y'‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ →
        ‖fderiv ℝ K (x - y) - fderiv ℝ K (x - y')‖ ≤
          C_θ * ‖y - y'‖ * ‖x - y‖ ^ (-(n : ℝ) - 2) := by
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hK.exists_norm_fderiv_fderiv_le
  have hopen : IsOpen (({0} : Set (EuclideanSpace ℝ (Fin (n + 1))))ᶜ) :=
    isClosed_singleton.isOpen_compl
  have hc1 := hK.contDiffOn_fderiv
  let C_θ : ℝ := (2 : ℝ) ^ (n + 2) * M₂ + 1
  refine ⟨C_θ, by positivity, fun x y y' hxy hyy' ↦ ?_⟩
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let B : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.closedBall (x - y) ((1 / 2 : ℝ) * ‖x - y‖)
  have hB_norm : ∀ w ∈ B, (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖w‖ := fun w hw ↦ by
    have hdist : ‖w - (x - y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      simpa [B, dist_eq_norm] using Metric.mem_closedBall.mp hw
    have htri : ‖x - y‖ ≤ ‖w‖ + ‖w - (x - y)‖ := norm_le_insert w (x - y)
    linarith
  have hB_sub : B ⊆ ({0}ᶜ) := fun w hw h0 ↦ by
    rw [mem_singleton_iff] at h0; subst h0
    have hle := hB_norm 0 hw; rw [norm_zero] at hle; linarith
  have hbound : ∀ w ∈ B, ‖fderiv ℝ (fderiv ℝ K) w‖ ≤ C_θ * ‖x - y‖ ^ (-(n : ℝ) - 2) :=
    fun w hw ↦ by
      have hw_ge := hB_norm w hw
      have hrpow : ‖w‖ ^ (-(n : ℝ) - 2) ≤ ((1 / 2 : ℝ) * ‖x - y‖) ^ (-(n : ℝ) - 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hw_ge (by linarith)
      have hhalf : ((1 / 2 : ℝ) * ‖x - y‖) ^ (-(n : ℝ) - 2) =
          (2 : ℝ) ^ (n + 2) * ‖x - y‖ ^ (-(n : ℝ) - 2) := by
        rw [Real.mul_rpow (by norm_num) hxy_pos.le]
        congr 1
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          show -(-(n : ℝ) - 2) = ((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      calc ‖fderiv ℝ (fderiv ℝ K) w‖
          ≤ M₂ * ‖w‖ ^ (-(n : ℝ) - 2) := hM₂ (hB_sub hw)
        _ ≤ M₂ * ((2 : ℝ) ^ (n + 2) * ‖x - y‖ ^ (-(n : ℝ) - 2)) :=
            mul_le_mul_of_nonneg_left (hrpow.trans_eq hhalf) hM₂_nn
        _ ≤ C_θ * ‖x - y‖ ^ (-(n : ℝ) - 2) := by
            have hrp_nn : 0 ≤ ‖x - y‖ ^ (-(n : ℝ) - 2) := Real.rpow_nonneg hxy_pos.le _
            dsimp [C_θ]; nlinarith
  have hmem1 : x - y ∈ B := Metric.mem_closedBall_self (by positivity)
  have hmem2 : x - y' ∈ B := by
    rw [Metric.mem_closedBall, dist_eq_norm, show (x - y') - (x - y) = y - y' by abel]
    exact hyy'
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w hw ↦ (hc1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds (hB_sub hw)))
    hbound (convex_closedBall _ _) hmem2 hmem1
  rw [show (x - y) - (x - y') = y' - y by abel, norm_sub_rev y' y] at hmv
  calc ‖fderiv ℝ K (x - y) - fderiv ℝ K (x - y')‖
      ≤ C_θ * ‖x - y‖ ^ (-(n : ℝ) - 2) * ‖y - y'‖ := hmv
    _ = C_θ * ‖y - y'‖ * ‖x - y‖ ^ (-(n : ℝ) - 2) := by ring

/-- On $\mathbb{R}^1$, every $C^2$ odd $0$-homogeneous kernel $K$ is constant on each half-line of
$\mathbb{R}^1 \setminus \{0\}$: whenever $u_0 \cdot v_0 > 0$, $K(u) = K(v)$. -/
theorem IsC2OddHomogeneousKernel.eq_of_same_sign_zero
    {K : EuclideanSpace ℝ (Fin 1) → ℝ} (hK : IsC2OddHomogeneousKernel (n := 0) K)
    {u v : EuclideanSpace ℝ (Fin 1)} (huv : 0 < u 0 * v 0) : K u = K v := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := single 0 (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by simp [e₀]
  have hrep : ∀ w : EuclideanSpace ℝ (Fin 1), w = (w 0) • e₀ := fun w ↦ by
    ext i; rw [Fin.eq_zero i]; simp [e₀]
  have hpos : ∀ w : EuclideanSpace ℝ (Fin 1), 0 < w 0 → K w = K e₀ := fun w hw ↦ by
    rw [hrep w, hK.2.2 hw he₀_ne]; simp
  have hneg : ∀ w : EuclideanSpace ℝ (Fin 1), w 0 < 0 → K w = -K e₀ := fun w hw ↦ by
    have hnw : 0 < (-w) 0 := by simp; linarith
    have hw_ne : -w ≠ 0 := fun h0 ↦ by rw [h0] at hnw; simp at hnw
    calc K w = -K (-w) := by conv_lhs => rw [← neg_neg w, hK.2.1 hw_ne]
      _ = -K e₀ := by rw [hpos (-w) hnw]
  rcases mul_pos_iff.mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hpos u hu, hpos v hv]
  · rw [hneg u hu, hneg v hv]

end OddHomogeneousKernels

/-! ### Hörmander tail integrability bridge -/

section HormanderTail

/-- Standard Calderón–Zygmund smoothness estimate for any $C^2$ odd $(-n)$-homogeneous kernel $K$
on $\mathbb{R}^{n+1}$: there exists $C > 0$ such that whenever
$2 \mathrm{dist}(y, y') < \mathrm{dist}(x, y')$,
$\lVert K(x - y) - K(x - y') \rVert \le
C \mathrm{dist}(y, y')^1 \mathrm{dist}(x, y')^{-(n + 1)}$. -/
theorem IsC2OddHomogeneousKernel.exists_norm_sub_le_mul_rpow {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsC2OddHomogeneousKernel K) :
    ∃ C : ℝ≥0, 0 < (C : ℝ) ∧ ∀ ⦃x y y' : EuclideanSpace ℝ (Fin (n + 1))⦄,
      2 * dist y y' < dist x y' →
        ‖K (x - y) - K (x - y')‖ ≤
          C * (dist y y' ^ (1 : ℝ) * dist x y' ^ (-((n : ℝ) + 1))) := by
  obtain ⟨M_K, hM_nn, hM⟩ := hK.exists_norm_fderiv_le
  have hopen : IsOpen (({0} : Set (EuclideanSpace ℝ (Fin (n + 1))))ᶜ) :=
    isClosed_singleton.isOpen_compl
  have hdiff := hK.1.differentiableOn (by norm_num)
  let c_val : ℝ := (2 : ℝ) ^ (n + 1) * M_K + 1
  have hc_pos : 0 < c_val := by positivity
  let C : ℝ≥0 := ⟨c_val, hc_pos.le⟩
  refine ⟨C, hc_pos, fun x y y' hdist ↦ ?_⟩
  have hxy'_pos : 0 < dist x y' := lt_of_le_of_lt (by positivity) hdist
  let B : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.closedBall (x - y') (dist y y')
  have hB_norm : ∀ w ∈ B, (1 / 2 : ℝ) * dist x y' ≤ ‖w‖ := fun w hw ↦ by
    have hw_dist : ‖w - (x - y')‖ ≤ dist y y' := by
      simpa [B, dist_eq_norm] using Metric.mem_closedBall.mp hw
    have htri : ‖x - y'‖ ≤ ‖w‖ + ‖w - (x - y')‖ := norm_le_insert w (x - y')
    rw [← dist_eq_norm] at htri
    linarith
  have hB_sub : B ⊆ ({0}ᶜ) := fun w hw h0 ↦ by
    rw [mem_singleton_iff] at h0; subst h0
    have hle := hB_norm 0 hw; rw [norm_zero] at hle; linarith
  have hbound : ∀ w ∈ B, ‖fderiv ℝ K w‖ ≤ (C : ℝ) * dist x y' ^ (-((n : ℝ) + 1)) :=
    fun w hw ↦ by
      have hw_ge := hB_norm w hw
      have hrpow : ‖w‖ ^ (-(n : ℝ) - 1) ≤ ((1 / 2 : ℝ) * dist x y') ^ (-(n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hw_ge (by linarith)
      have hhalf : ((1 / 2 : ℝ) * dist x y') ^ (-(n : ℝ) - 1) =
          (2 : ℝ) ^ (n + 1) * dist x y' ^ (-((n : ℝ) + 1)) := by
        rw [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring, Real.mul_rpow (by norm_num) hxy'_pos.le]
        congr 1
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          show -(-((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      calc ‖fderiv ℝ K w‖
          ≤ M_K * ‖w‖ ^ (-(n : ℝ) - 1) := hM (hB_sub hw)
        _ ≤ M_K * ((2 : ℝ) ^ (n + 1) * dist x y' ^ (-((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (hrpow.trans_eq hhalf) hM_nn
        _ ≤ (C : ℝ) * dist x y' ^ (-((n : ℝ) + 1)) := by
            have hrp_nn : 0 ≤ dist x y' ^ (-((n : ℝ) + 1)) :=
              Real.rpow_nonneg hxy'_pos.le _
            change M_K * ((2 : ℝ) ^ (n + 1) * dist x y' ^ (-((n : ℝ) + 1))) ≤
              c_val * dist x y' ^ (-((n : ℝ) + 1))
            dsimp [c_val]; nlinarith
  have hmem1 : x - y' ∈ B := Metric.mem_closedBall_self dist_nonneg
  have hmem2 : x - y ∈ B := by
    rw [Metric.mem_closedBall, dist_eq_norm, show (x - y) - (x - y') = y' - y by abel,
      ← dist_eq_norm, dist_comm]
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w hw ↦ hdiff.differentiableAt (hopen.mem_nhds (hB_sub hw)))
    hbound (convex_closedBall _ _) hmem1 hmem2
  rw [show ‖(x - y) - (x - y')‖ = dist y y' by
    rw [show (x - y) - (x - y') = y' - y by abel, ← dist_eq_norm, dist_comm]] at hmv
  calc ‖K (x - y) - K (x - y')‖
      ≤ (C : ℝ) * dist x y' ^ (-((n : ℝ) + 1)) * dist y y' := hmv
    _ = (C : ℝ) * (dist y y' ^ (1 : ℝ) * dist x y' ^ (-((n : ℝ) + 1))) := by
        rw [Real.rpow_one]; ring

/-- Hörmander tail $L^1$ bound for any scalar kernel $K$ on $\mathbb{R}^{n+1}$ satisfying the
pointwise smoothness bound $|K(x - y) - K(x - y')| \le
C \, \mathrm{dist}(y, y') \, \mathrm{dist}(x, y')^{-n - 1}$ ($C \ge 0$) when
$2 \mathrm{dist}(y, y') < \mathrm{dist}(x, y')$, against any Borel measure $\mu$ with upper
$n$-dimensional closed-ball growth around $y'$. -/
theorem setLIntegral_enorm_sub_le_of_norm_sub_le {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {C : ℝ} (hC_nn : 0 ≤ C)
    (hsm : ∀ ⦃x y y' : EuclideanSpace ℝ (Fin (n + 1))⦄,
      2 * dist y y' < dist x y' →
        |K (x - y) - K (x - y')| ≤ C * dist y y' * dist x y' ^ (-(n : ℝ) - 1))
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (A : ℝ≥0∞)
    {y y' : EuclideanSpace ℝ (Fin (n + 1))}
    (hμ : ∀ r > 0, μ (Metric.closedBall y' r) ≤ A * ENNReal.ofReal (r ^ (n : ℝ))) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K (x - y) - K (x - y')‖ₑ ∂μ ≤
      ENNReal.ofReal C * A * ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ)) := by
  have htail := TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow
    (K := fun x z ↦ K (x - z)) (y := y) (y' := y') (μ := μ) (C := Real.toNNReal C) hμ zero_lt_one
    fun x hx ↦ by
      rw [Real.norm_eq_abs, Real.coe_toNNReal C hC_nn, Real.rpow_one,
        show -((n : ℝ) + 1) = -(n : ℝ) - 1 by ring, ← mul_assoc]
      exact hsm hx
  rwa [Real.rpow_one, show (2 : ℝ) - 1 = 1 by ring, div_one] at htail

/-- Uniform Hörmander tail integrability for any $C^2$ odd $(-n)$-homogeneous kernel $K$ on
$\mathbb{R}^{n+1}$: there exists $C > 0$ bounding the exterior tail $L^1$ integral against any
Borel measure $\mu$ satisfying degree-$n$ polynomial growth of closed balls around $y'$. -/
theorem IsC2OddHomogeneousKernel.exists_setLIntegral_enorm_sub_le {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsC2OddHomogeneousKernel K) :
    ∃ C : ℝ≥0, 0 < (C : ℝ) ∧ ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (A : ℝ≥0∞)
      ⦃y y' : EuclideanSpace ℝ (Fin (n + 1))⦄,
      (∀ r > 0, μ (Metric.closedBall y' r) ≤ A * ENNReal.ofReal (r ^ (n : ℝ))) →
        ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K (x - y) - K (x - y')‖ₑ ∂μ ≤
          C * A * ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := hK.exists_norm_sub_le_mul_rpow
  refine ⟨C, hC_pos, fun μ A y y' hμ ↦ ?_⟩
  simpa only [ENNReal.ofReal_coe_nnreal] using
    setLIntegral_enorm_sub_le_of_norm_sub_le C.coe_nonneg
      (fun x y y' hx ↦ by
        simpa only [Real.norm_eq_abs, Real.rpow_one,
          show -((n : ℝ) + 1) = -(n : ℝ) - 1 by ring, mul_assoc] using hC hx)
      μ A hμ

end HormanderTail

/-! ### Discrete Littlewood–Paley wavelet kernels -/

section WaveletKernels

/-- Smooth compactly supported odd scalar wavelet kernel on $\mathbb{R}^m$. -/
def IsSmoothCompactOddKernel {m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x, ψ (-x) = -ψ x

/-- Definitional characterization of `MeasureTheory.IsSmoothCompactOddKernel`. -/
@[simp, grind =] lemma isSmoothCompactOddKernel_iff {m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsSmoothCompactOddKernel ψ ↔ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x, ψ (-x) = -ψ x :=
  Iff.rfl

/-- Smoothness projection of `MeasureTheory.IsSmoothCompactOddKernel`. -/
theorem IsSmoothCompactOddKernel.contDiff {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : IsSmoothCompactOddKernel ψ) : ContDiff ℝ ∞ ψ :=
  hψ.1

/-- Compact-support projection of `MeasureTheory.IsSmoothCompactOddKernel`. -/
theorem IsSmoothCompactOddKernel.hasCompactSupport {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : IsSmoothCompactOddKernel ψ) : HasCompactSupport ψ :=
  hψ.2.1

/-- Oddness projection of `MeasureTheory.IsSmoothCompactOddKernel`. -/
theorem IsSmoothCompactOddKernel.map_neg {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : IsSmoothCompactOddKernel ψ) (x : EuclideanSpace ℝ (Fin m)) :
    ψ (-x) = -ψ x :=
  hψ.2.2 x

/-- Every odd wavelet kernel vanishes at the origin: $\psi(0) = 0$. -/
theorem IsSmoothCompactOddKernel.map_zero {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : IsSmoothCompactOddKernel ψ) : ψ 0 = 0 := by
  have h := hψ.map_neg 0
  rw [neg_zero] at h
  linarith

/-- Positive witness: on $\mathbb{R}^{m+1}$ there exists a smooth compactly supported odd wavelet
kernel $\psi$ satisfying $\psi(t e_0) \ge t$ for all $t \in (0, 1)$ and
$\mathrm{supp}(\psi) \subseteq \overline{B}_2(0)$. -/
theorem exists_isSmoothCompactOddKernel_pos_on_Ioo (m : ℕ) :
    ∃ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      IsSmoothCompactOddKernel ψ ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≤ ψ (t • single 0 1)) ∧
        tsupport ψ ⊆ Metric.closedBall 0 2 := by
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin (m + 1))) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ x 0 * (f x + f (-x))
  have hf_smooth : ContDiff ℝ ∞ (fun x ↦ f x) := f.contDiff
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.mul
      (hf_smooth.add (hf_smooth.comp contDiff_neg))
  have hf_neg_cpt : HasCompactSupport (fun x ↦ f (-x)) := by
    simpa [Function.comp_def] using f.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
  have hψ_cpt : HasCompactSupport ψ :=
    (f.hasCompactSupport.add hf_neg_cpt).mul_left
  refine ⟨ψ, ⟨hψ_smooth, hψ_cpt, fun x ↦ ?_⟩, fun t ht ↦ ?_, ?_⟩
  · dsimp [ψ]
    rw [neg_neg]
    ring
  · have ht_mem : t • (single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) f.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le,
        PiLp.norm_single, norm_one, mul_one]
      exact ht.2.le
    have hneg_mem : -(t • (single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) f.rIn := by
      rwa [Metric.mem_closedBall, dist_zero_right, norm_neg, ← dist_zero_right,
        ← Metric.mem_closedBall]
    have hf1 : f (t • single 0 1) = 1 := f.one_of_mem_closedBall ht_mem
    have hf2 : f (-(t • single 0 1)) = 1 := f.one_of_mem_closedBall hneg_mem
    dsimp [ψ]
    rw [hf1, hf2, Pi.single_eq_same, mul_one]
    linarith [ht.1]
  · refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    by_contra hx_ball
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_ball
    have hf1 : f x = 0 := f.zero_of_le_dist (by simpa [f] using hx_ball.le)
    have hf2 : f (-x) = 0 := f.zero_of_le_dist (by simpa [f] using hx_ball.le)
    exact hx (by simp [ψ, hf1, hf2])

/-- Non-tautology witness: for every nonzero constant $c \ne 0$, the constant function $c$ on
$\mathbb{R}^m$ fails `MeasureTheory.IsSmoothCompactOddKernel` by violating vanishing at $0$. -/
theorem not_isSmoothCompactOddKernel_const {m : ℕ} {c : ℝ} (hc : c ≠ 0) :
    ¬ IsSmoothCompactOddKernel (Function.const (EuclideanSpace ℝ (Fin m)) c) :=
  fun h ↦ hc h.map_zero

/-- Dyadically rescaled $d$-dimensional wavelet kernel
$\psi_{d, k}(z) := (2^{-k})^d \, \psi(2^{-k} z)$ at scale $2^k$ ($k \in \mathbb{Z}$) on
$\mathbb{R}^m$. -/
noncomputable def dyadicScaledKernel {m : ℕ} (d : ℕ)
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (k : ℤ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ((2 : ℝ) ^ (-k)) ^ d * ψ ((2 : ℝ) ^ (-k) • z)

/-- Definitional evaluation of `MeasureTheory.dyadicScaledKernel`. -/
@[simp, grind =] lemma dyadicScaledKernel_apply {m d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (k : ℤ) (z : EuclideanSpace ℝ (Fin m)) :
    dyadicScaledKernel d ψ k z = ((2 : ℝ) ^ (-k)) ^ d * ψ ((2 : ℝ) ^ (-k) • z) := rfl

/-- At dimension $d = 0$, `MeasureTheory.dyadicScaledKernel` reduces to the pure dilation
$\psi(2^{-k} z)$. -/
@[simp high]
theorem dyadicScaledKernel_zero_dim {m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (k : ℤ)
    (z : EuclideanSpace ℝ (Fin m)) :
    dyadicScaledKernel 0 ψ k z = ψ ((2 : ℝ) ^ (-k) • z) := by
  simp [dyadicScaledKernel_apply]

/-- Oddness of `MeasureTheory.dyadicScaledKernel` for any smooth compactly supported odd wavelet
kernel $\psi$. -/
theorem IsSmoothCompactOddKernel.dyadicScaledKernel_neg {m d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) (k : ℤ)
    (z : EuclideanSpace ℝ (Fin m)) :
    dyadicScaledKernel d ψ k (-z) = -dyadicScaledKernel d ψ k z := by
  rw [dyadicScaledKernel_apply, dyadicScaledKernel_apply, smul_neg, hψ.map_neg, mul_neg]

/-- Vanishing at $z = 0$ of `MeasureTheory.dyadicScaledKernel` for any smooth compactly supported
odd wavelet kernel $\psi$. -/
theorem IsSmoothCompactOddKernel.dyadicScaledKernel_zero_right {m d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) (k : ℤ) :
    dyadicScaledKernel d ψ k 0 = 0 := by
  rw [dyadicScaledKernel_apply, smul_zero, hψ.map_zero, mul_zero]

/-- Pointwise summability across all dyadic scales $k \in \mathbb{Z}$ at dimension $0$: for any
smooth compactly supported odd kernel $\psi$ on $\mathbb{R}^m$ and any vector $z \in \mathbb{R}^m$,
$\sum_{k \in \mathbb{Z}} \psi_{0, k}(z)^2 < \infty$. -/
theorem IsSmoothCompactOddKernel.tsum_dyadicScaledKernel_zero_sq_lt_top {m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    (z : EuclideanSpace ℝ (Fin m)) :
    (∑' k : ℤ, ENNReal.ofReal ((dyadicScaledKernel 0 ψ k z) ^ 2)) < ⊤ := by
  have hψ0 : ψ 0 = 0 := hψ.map_zero
  simp_rw [dyadicScaledKernel_zero_dim]
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hc1 : ContDiff ℝ 1 ψ := hψ.contDiff.of_le (by simp)
    have hcont_fd : Continuous fun w ↦ ‖fderiv ℝ ψ w‖ :=
      continuous_norm.comp (hc1.continuous_fderiv one_ne_zero)
    let K : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 ‖z‖
    have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (norm_nonneg z)⟩
    obtain ⟨w₀, _, hw₀_max⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) ‖z‖).exists_isMaxOn
        hK_ne hcont_fd.continuousOn
    set L : ℝ := ‖fderiv ℝ ψ w₀‖
    have hlip : ∀ w ∈ K, ‖ψ w‖ ≤ L * ‖w‖ := fun w hw ↦ by
      have hsub := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun u _ ↦ hc1.differentiable one_ne_zero u)
        (fun u hu ↦ isMaxOn_iff.mp hw₀_max u hu)
        (convex_closedBall 0 ‖z‖) (Metric.mem_closedBall_self (norm_nonneg z)) hw
      simpa [hψ0] using hsub
    have hterm : ∀ n : ℕ, ENNReal.ofReal ((ψ ((2 : ℝ) ^ (-(n : ℤ)) • z)) ^ 2) ≤
        ENNReal.ofReal ((L * ‖z‖) ^ 2) * (ENNReal.ofReal (1 / 4 : ℝ)) ^ n := fun n ↦ by
      have h2_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have h2_nn : 0 ≤ (2 : ℝ) ^ (-(n : ℤ)) := by positivity
      have hwK : (2 : ℝ) ^ (-(n : ℤ)) • z ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg h2_nn]
        exact mul_le_of_le_one_left (norm_nonneg z) h2_le
      have hb := hlip _ hwK
      rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg h2_nn] at hb
      have hsq : (ψ ((2 : ℝ) ^ (-(n : ℤ)) • z)) ^ 2 ≤
          (L * ‖z‖) ^ 2 * (1 / 4 : ℝ) ^ n := by
        have h1 : (ψ ((2 : ℝ) ^ (-(n : ℤ)) • z)) ^ 2 ≤
            (L * ((2 : ℝ) ^ (-(n : ℤ)) * ‖z‖)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        refine h1.trans_eq ?_
        rw [zpow_neg, zpow_natCast]
        have h4 : (((2 : ℝ) ^ n)⁻¹) ^ 2 = (1 / 4 : ℝ) ^ n := by
          rw [inv_pow, ← pow_mul, mul_comm n 2, pow_mul, ← inv_pow]
          norm_num
        calc (L * (((2 : ℝ) ^ n)⁻¹ * ‖z‖)) ^ 2
            = (L * ‖z‖) ^ 2 * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by ring
          _ = (L * ‖z‖) ^ 2 * (1 / 4 : ℝ) ^ n := by rw [h4]
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hsq
    refine (tsum_le_tsum hterm).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hq : ENNReal.ofReal (1 / 4 : ℝ) < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq))
  · by_cases hz : z = 0
    · subst hz; simp [hψ0]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      obtain ⟨R, hR_sub⟩ :=
        hψ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin m))
      let N : ℕ := Nat.clog 2 (Nat.ceil (max R 1 / ‖z‖) + 1)
      have hvanish : ∀ n : ℕ, n ∉ Finset.range N →
          ENNReal.ofReal ((ψ ((2 : ℝ) ^ (-(-(n : ℤ) + -1)) • z)) ^ 2) = 0 := by
        intro n hn
        have hn_ge : N ≤ n := Finset.mem_range.not.mp hn |> not_lt.mp
        have hexp : -(-(n : ℤ) + -1) = ((n + 1 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_natCast]
        have hout : ((2 : ℝ) ^ (n + 1) • z) ∉ tsupport ψ := by
          intro hmem
          have hlt_R : ‖(2 : ℝ) ^ (n + 1) • z‖ < R := by
            simpa [dist_zero_right] using Metric.mem_ball.mp (hR_sub hmem)
          rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hlt_R
          have hceil_lt : max R 1 / ‖z‖ < (Nat.ceil (max R 1 / ‖z‖) : ℝ) + 1 := by
            linarith [Nat.le_ceil (max R 1 / ‖z‖)]
          have h2N : (Nat.ceil (max R 1 / ‖z‖) : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
            exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (max R 1 / ‖z‖) + 1)
          have h2n : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (n + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hge_R : R < (2 : ℝ) ^ (n + 1) * ‖z‖ := by
            have hq : R / ‖z‖ < (2 : ℝ) ^ (n + 1) :=
              ((div_le_div_of_nonneg_right (le_max_left R 1) hz_pos.le).trans_lt hceil_lt).trans_le
                (h2N.trans h2n)
            rwa [div_lt_iff₀ hz_pos] at hq
          linarith
        rw [image_eq_zero_of_notMem_tsupport hout]; simp
      have hneg_eq : ∀ n : ℕ, -((n : ℤ) + 1) = -(n : ℤ) + -1 := fun n ↦ by ring
      simp_rw [hneg_eq]
      rw [tsum_eq_sum hvanish]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

end WaveletKernels

end MeasureTheory
