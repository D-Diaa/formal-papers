module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.BallInflation
public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.NarrowHyperplane

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Nested Grids, Spatial Bumps, Local Bernstein, and Broad–Narrow Dichotomy

Under standard Lean axioms, building blocks assembling the broad–narrow decoupling step for `(k +
1)`-dimensional
model phases `modelPhase η σ`.

## Main declarations

* `MeasureTheory.boxGridIdx`, `MeasureTheory.boxGridCoord`, `MeasureTheory.boxGrid`,
  `MeasureTheory.isPartialCubeTiling_image_boxGrid`, `MeasureTheory.boxGrid_comp_of_dvd`: exact
  nested `[-2, 2]^m` cube grid with unconditional divisibility nesting.
* `MeasureTheory.parabolicRescale_fiber_decoupling`: exact aperture-preserving parabolic rescaling
  of single-cap fibers.
* `MeasureTheory.exists_spatialCubeBump`, `MeasureTheory.tsupport_fourier_schwartzMul_modelPhase`:
  universal Schwartz spatial bump family and model-phase Fourier support preservation.
* `MeasureTheory.lintegral_cube_rpow_le_weightedCubeAvg`: scale-independent local-constancy
  Bernstein estimate on spatial cubes.
* `MeasureTheory.norm_modelUnitNormal_sub_le`,
  `MeasureTheory.abs_det_of_cols_le_factorial_mul_prod_norm`, `MeasureTheory.abs_det_cols_sub_le`,
  `MeasureTheory.exists_narrow_hyperplane_or_broad_tuple`: Lipschitz stability of model unit
  normals, column-perturbation determinant bound, and greedy Gram–Schmidt broad–narrow dichotomy.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-! ### Section 1: Exact Nested `[-2, 2]^m` Grid and Parabolic Fiber Rescaling -/

section BoxGridAndRescale

/-- 1D index in `{0, ..., 4 * N - 1}` of the `N⁻¹`-subinterval of `[-2, 2]` containing `x`. -/
noncomputable def boxGridIdx (N : ℕ) (x : ℝ) : ℕ :=
  min (4 * N - 1) ⌊(x + 2) * (N : ℝ)⌋₊

/-- 1D center of the `N⁻¹`-subinterval of `[-2, 2]` assigned to `x`. -/
noncomputable def boxGridCoord (N : ℕ) (x : ℝ) : ℝ :=
  -2 + ((boxGridIdx N x : ℝ) + 1 / 2) * (N : ℝ)⁻¹

/-- Exact nested `N⁻¹`-grid projection onto centers inside `[-2, 2]^m`. -/
noncomputable def boxGrid (m N : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ boxGridCoord N (x i)

/-- Coordinate evaluation of the nested `[-2, 2]^m` grid projection `boxGrid m N x`. -/
@[simp]
lemma boxGrid_apply (m N : ℕ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    boxGrid m N x i = boxGridCoord N (x i) := rfl

/-- For `0 < N`, the 1D grid index `boxGridIdx N x` is strictly less than `4 * N`. -/
lemma boxGridIdx_lt {N : ℕ} (hN : 0 < N) (x : ℝ) : boxGridIdx N x < 4 * N := by
  have hle : boxGridIdx N x ≤ 4 * N - 1 := min_le_left _ _
  omega

/-- Every point `x ∈ [-2, 2]` lies within distance `(N : ℝ)⁻¹ / 2` of its assigned 1D grid
center `boxGridCoord N x` (`0 < N`). -/
lemma abs_sub_boxGridCoord_le {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : |x| ≤ 2) :
    |x - boxGridCoord N x| ≤ (N : ℝ)⁻¹ / 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbounds := abs_le.mp hx
  have hy_nn : 0 ≤ (x + 2) * (N : ℝ) := by nlinarith
  have hy_le : (x + 2) * (N : ℝ) ≤ (4 * N : ℕ) := by push_cast; nlinarith
  by_cases hfl : ⌊(x + 2) * (N : ℝ)⌋₊ ≤ 4 * N - 1
  · have hidx : boxGridIdx N x = ⌊(x + 2) * (N : ℝ)⌋₊ := min_eq_right hfl
    have h1 : (boxGridIdx N x : ℝ) ≤ (x + 2) * (N : ℝ) := by
      rw [hidx]; exact Nat.floor_le hy_nn
    have h2 : (x + 2) * (N : ℝ) < (boxGridIdx N x : ℝ) + 1 := by
      rw [hidx]; exact Nat.lt_floor_add_one _
    have h1' : (boxGridIdx N x : ℝ) * (N : ℝ)⁻¹ ≤ x + 2 := by
      rw [mul_inv_le_iff₀ hN_pos]; exact h1
    have h2' : x + 2 < ((boxGridIdx N x : ℝ) + 1) * (N : ℝ)⁻¹ := by
      rw [lt_mul_inv_iff₀ hN_pos]; exact h2
    rw [boxGridCoord, abs_le]
    constructor <;> linarith
  · push Not at hfl
    have hge : 4 * N ≤ ⌊(x + 2) * (N : ℝ)⌋₊ := by omega
    have hge_r : (4 * N : ℕ) ≤ (x + 2) * (N : ℝ) := (Nat.le_floor_iff hy_nn).mp hge
    have hx_eq : x = 2 := by
      have : (x + 2) * (N : ℝ) = 4 * (N : ℝ) :=
        le_antisymm (by simpa using hy_le) (by simpa using hge_r)
      nlinarith
    have hidx : boxGridIdx N x = 4 * N - 1 := min_eq_left (by omega)
    have hsub : (boxGridIdx N x : ℝ) = 4 * (N : ℝ) - 1 := by
      rw [hidx, Nat.cast_sub (by omega : 1 ≤ 4 * N)]; push_cast; ring
    rw [boxGridCoord, hsub, hx_eq]
    have hval : 2 - (-2 + (4 * (N : ℝ) - 1 + 1 / 2) * (N : ℝ)⁻¹) = (N : ℝ)⁻¹ / 2 := by
      field_simp [hN_pos.ne']; ring
    rw [hval, abs_of_pos (by positivity)]

/-- Every point `x ∈ [-2, 2]^m` belongs to the `N⁻¹`-cube centered at `boxGrid m N x`
(`0 < N`). -/
lemma mem_hypersurfaceCube_boxGrid {m N : ℕ} (hN : 0 < N)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ i, |x i| ≤ 2) :
    x ∈ hypersurfaceCube (boxGrid m N x) (N : ℝ)⁻¹ := by
  rw [mem_hypersurfaceCube_iff]
  intro i
  exact abs_sub_boxGridCoord_le hN (hx i)

/-- For `0 < N`, the `N⁻¹`-cube centered at `boxGrid m N x` is contained in `[-2, 2]^m`. -/
lemma boxGrid_cube_subset_two {m N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin m)) :
    hypersurfaceCube (boxGrid m N x) (N : ℝ)⁻¹ ⊆
      {y : EuclideanSpace ℝ (Fin m) | ∀ i, |y i| ≤ 2} := by
  intro y hy i
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hyi := abs_le.mp (mem_hypersurfaceCube_iff.mp hy i)
  have hidx_le : (boxGridIdx N (x i) : ℝ) + 1 ≤ 4 * (N : ℝ) := by
    have hlt := boxGridIdx_lt hN (x i)
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hidx_nn : (0 : ℝ) ≤ (boxGridIdx N (x i) : ℝ) := Nat.cast_nonneg _
  have hlow : -2 ≤ boxGridCoord N (x i) - (N : ℝ)⁻¹ / 2 := by
    rw [boxGridCoord]
    have : -2 + ((boxGridIdx N (x i) : ℝ) + 1 / 2) * (N : ℝ)⁻¹ - (N : ℝ)⁻¹ / 2 =
        -2 + (boxGridIdx N (x i) : ℝ) * (N : ℝ)⁻¹ := by ring
    rw [this]; nlinarith [inv_pos.mpr hN_pos]
  have hhi : boxGridCoord N (x i) + (N : ℝ)⁻¹ / 2 ≤ 2 := by
    rw [boxGridCoord]
    have h1 : -2 + ((boxGridIdx N (x i) : ℝ) + 1 / 2) * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ / 2 =
        -2 + ((boxGridIdx N (x i) : ℝ) + 1) * (N : ℝ)⁻¹ := by ring
    rw [h1]
    have h2 : ((boxGridIdx N (x i) : ℝ) + 1) * (N : ℝ)⁻¹ ≤ 4 := by
      rw [mul_inv_le_iff₀ hN_pos]; exact hidx_le
    linarith
  rw [boxGrid_apply] at hyi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Any finite image of `boxGrid m N` (`0 < N`) is a valid partial `N⁻¹`-cube tiling in
`[-2, 2]^m`. -/
theorem isPartialCubeTiling_image_boxGrid {m N : ℕ} (hN : 0 < N)
    (S : Finset (EuclideanSpace ℝ (Fin m))) :
    IsPartialCubeTiling m (N : ℝ)⁻¹ (S.image (boxGrid m N)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨inv_pos.mpr hN_pos, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact boxGrid_cube_subset_two hN x
  · intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hc₂
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    ext i
    have h1 := abs_sub_lt_half_of_mem_interior_cube hy₁ i
    have h2 := abs_sub_lt_half_of_mem_interior_cube hy₂ i
    rw [boxGrid_apply] at h1 h2 ⊢
    have hdiff : |boxGridCoord N (x₁ i) - boxGridCoord N (x₂ i)| < (N : ℝ)⁻¹ := by
      calc |boxGridCoord N (x₁ i) - boxGridCoord N (x₂ i)|
          = |(boxGridCoord N (x₁ i) - y i) + (y i - boxGridCoord N (x₂ i))| := by congr 1; ring
        _ ≤ |boxGridCoord N (x₁ i) - y i| + |y i - boxGridCoord N (x₂ i)| := abs_add_le _ _
        _ = |y i - boxGridCoord N (x₁ i)| + |y i - boxGridCoord N (x₂ i)| := by
              rw [abs_sub_comm (boxGridCoord N (x₁ i)) (y i)]
        _ < (N : ℝ)⁻¹ / 2 + (N : ℝ)⁻¹ / 2 := add_lt_add h1 h2
        _ = (N : ℝ)⁻¹ := by ring
    have heq_sub : boxGridCoord N (x₁ i) - boxGridCoord N (x₂ i) =
        ((boxGridIdx N (x₁ i) : ℝ) - (boxGridIdx N (x₂ i) : ℝ)) * (N : ℝ)⁻¹ := by
      simp only [boxGridCoord]; ring
    rw [heq_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos),
      mul_lt_iff_lt_one_left (inv_pos.mpr hN_pos)] at hdiff
    have hidx_eq : boxGridIdx N (x₁ i) = boxGridIdx N (x₂ i) := by
      rcases lt_trichotomy (boxGridIdx N (x₁ i)) (boxGridIdx N (x₂ i)) with hlt | heq | hgt
      · have hle : (boxGridIdx N (x₁ i) : ℝ) + 1 ≤ (boxGridIdx N (x₂ i) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_lt] at hdiff; linarith
      · exact heq
      · have hle : (boxGridIdx N (x₂ i) : ℝ) + 1 ≤ (boxGridIdx N (x₁ i) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_lt] at hdiff; linarith
    simp [boxGridCoord, hidx_eq]

private lemma boxGridIdx_comp_mul {N₁ q : ℕ} (hN₁ : 0 < N₁) (hq : 0 < q) (x : ℝ) :
    boxGridIdx N₁ (boxGridCoord (N₁ * q) x) = boxGridIdx N₁ x := by
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hN₂ : 0 < N₁ * q := Nat.mul_pos hN₁ hq
  let j₂ : ℕ := boxGridIdx (N₁ * q) x
  have hj₂_lt : j₂ < 4 * (N₁ * q) := boxGridIdx_lt hN₂ x
  have harg : (boxGridCoord (N₁ * q) x + 2) * (N₁ : ℝ) =
      ((j₂ : ℝ) + 1 / 2) / (q : ℝ) := by
    simp only [boxGridCoord, j₂, Nat.cast_mul]
    field_simp [hN₁_pos.ne', hq_pos.ne']; ring
  have hfl_eq : ⌊((j₂ : ℝ) + 1 / 2) / (q : ℝ)⌋₊ = j₂ / q := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hdiv_le : q * (j₂ / q) ≤ j₂ := Nat.mul_div_le j₂ q
    have hlt_mul : j₂ < q * (j₂ / q + 1) := by
      have h1 := Nat.div_add_mod j₂ q
      have h2 := Nat.mod_lt j₂ hq
      nlinarith
    have h1 : ((j₂ / q : ℕ) : ℝ) * (q : ℝ) ≤ (j₂ : ℝ) + 1 / 2 := by
      have : ((q * (j₂ / q) : ℕ) : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr hdiv_le
      push_cast at this; linarith
    have h2 : (j₂ : ℝ) + 1 / 2 < ((j₂ / q : ℕ) + 1 : ℝ) * (q : ℝ) := by
      have hle : j₂ + 1 ≤ q * (j₂ / q + 1) := Nat.succ_le_of_lt hlt_mul
      have hle_r : ((j₂ + 1 : ℕ) : ℝ) ≤ ((q * (j₂ / q + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hle
      push_cast at hle_r; linarith
    exact ⟨(le_div_iff₀ hq_pos).mpr h1, (div_lt_iff₀ hq_pos).mpr h2⟩
  have hdiv_lt : j₂ / q < 4 * N₁ :=
    Nat.div_lt_of_lt_mul (by linarith : j₂ < q * (4 * N₁))
  have hlhs : boxGridIdx N₁ (boxGridCoord (N₁ * q) x) = j₂ / q := by
    simp only [boxGridIdx, harg, hfl_eq]
    exact min_eq_right (by omega)
  rw [hlhs]
  by_cases hhi : 4 * N₁ ≤ ⌊(x + 2) * (N₁ : ℝ)⌋₊
  · have hrhs : boxGridIdx N₁ x = 4 * N₁ - 1 := min_eq_left (by omega)
    have hx2_nn : 0 ≤ (x + 2) * (N₁ : ℝ) := by
      by_contra hneg
      push Not at hneg
      have h0 : ⌊(x + 2) * (N₁ : ℝ)⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
      omega
    have hge1 : (4 * N₁ : ℕ) ≤ (x + 2) * (N₁ : ℝ) := (Nat.le_floor_iff hx2_nn).mp hhi
    have hge2 : ((4 * (N₁ * q) : ℕ) : ℝ) ≤ (x + 2) * ((N₁ * q : ℕ) : ℝ) := by
      push_cast at hge1 ⊢; nlinarith
    have hfl2 : 4 * (N₁ * q) ≤ ⌊(x + 2) * ((N₁ * q : ℕ) : ℝ)⌋₊ :=
      (Nat.le_floor_iff (by nlinarith)).mpr hge2
    have hj₂_eq : j₂ = 4 * (N₁ * q) - 1 := min_eq_left (by omega)
    rw [hrhs, hj₂_eq]
    have hmul1 : q * (4 * N₁ - 1) ≤ 4 * (N₁ * q) - 1 := by
      have : q * (4 * N₁ - 1) + q = 4 * (N₁ * q) := by
        have h1 : 4 * N₁ - 1 + 1 = 4 * N₁ := by omega
        calc q * (4 * N₁ - 1) + q = q * (4 * N₁ - 1 + 1) := by ring
          _ = q * (4 * N₁) := by rw [h1]
          _ = 4 * (N₁ * q) := by ring
      omega
    have hmul2 : 4 * (N₁ * q) - 1 < q * (4 * N₁) := by
      have : q * (4 * N₁) = 4 * (N₁ * q) := by ring
      omega
    exact le_antisymm (Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul hmul2))
      ((Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hmul1))
  · push Not at hhi
    let a : ℕ := ⌊(x + 2) * (N₁ : ℝ)⌋₊
    have hrhs : boxGridIdx N₁ x = a := min_eq_right (by omega)
    rw [hrhs]
    by_cases hxneg : x + 2 < 0
    · have ha0 : a = 0 := Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hxneg.le hN₁_pos.le)
      have hj₂0 : j₂ = 0 := by
        have hfl0 : ⌊(x + 2) * ((N₁ * q : ℕ) : ℝ)⌋₊ = 0 :=
          Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hxneg.le (Nat.cast_nonneg _))
        simp only [j₂, boxGridIdx, hfl0, min_eq_right (Nat.zero_le _)]
      simp [ha0, hj₂0]
    · push Not at hxneg
      have ha1 : (a : ℝ) ≤ (x + 2) * (N₁ : ℝ) := Nat.floor_le (by nlinarith)
      have ha2 : (x + 2) * (N₁ : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlow2 : ((q * a : ℕ) : ℝ) ≤ (x + 2) * ((N₁ * q : ℕ) : ℝ) := by
        push_cast; nlinarith
      have hhi2 : (x + 2) * ((N₁ * q : ℕ) : ℝ) < ((q * (a + 1) : ℕ) : ℝ) := by
        push_cast; nlinarith
      have hfl_ge : q * a ≤ ⌊(x + 2) * ((N₁ * q : ℕ) : ℝ)⌋₊ :=
        (Nat.le_floor_iff (by push_cast; nlinarith)).mpr hlow2
      have hfl_lt : ⌊(x + 2) * ((N₁ * q : ℕ) : ℝ)⌋₊ < q * (a + 1) :=
        (Nat.floor_lt (by push_cast; nlinarith)).mpr hhi2
      have hqa_le : q * (a + 1) ≤ 4 * (N₁ * q) := by
        have : a + 1 ≤ 4 * N₁ := by omega
        calc q * (a + 1) ≤ q * (4 * N₁) := Nat.mul_le_mul_left q this
          _ = 4 * (N₁ * q) := by ring
      have hj₂_eq : j₂ = ⌊(x + 2) * ((N₁ * q : ℕ) : ℝ)⌋₊ := min_eq_right (by omega)
      rw [hj₂_eq]
      exact le_antisymm (Nat.le_pred_of_lt (Nat.div_lt_of_lt_mul hfl_lt))
        ((Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hfl_ge))

/-- Unconditional exact nesting of `boxGrid`: whenever `N₁ ∣ N₂`, coarsening an `N₂`-grid
center to the `N₁`-grid agrees identically with direct `N₁`-grid projection. -/
theorem boxGrid_comp_of_dvd {m N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hdvd : N₁ ∣ N₂) (x : EuclideanSpace ℝ (Fin m)) :
    boxGrid m N₁ (boxGrid m N₂ x) = boxGrid m N₁ x := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := Nat.pos_of_mul_pos_left hN₂
  ext i
  simp only [boxGrid_apply]
  conv_lhs => rw [boxGridCoord]
  rw [boxGridIdx_comp_mul hN₁ hq (x i)]
  rfl

/-- Exact aperture-preserving parabolic rescaling of a single `N`-cap fiber `S ⊆ Q(β, N⁻¹)`:
if model decoupling with constant `D` holds at scale `N^2 * δ` (with the same `(M, c_eta, A)`),
then `S` decouples at scale `δ` with the exact same constant `D`. -/
theorem parabolicRescale_fiber_decoupling {k N : ℕ} (hN : 0 < N)
    {M c_eta A p δ D : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hN2δ : (N : ℝ) ^ 2 * δ < 1)
    {η : ℝ → ℝ} (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ}
    (hdec : ∀ (η' : ℝ → ℝ), IsModelCurve η' M c_eta →
      ∀ (S' : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
        IsPartialCubeTiling (k + 1) (Real.sqrt ((N : ℝ) ^ 2 * δ)) S' →
        ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
          (∀ c' ∈ S', tsupport (𝓕 (g c' : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
            hypersurfaceVerticalNbhd (modelPhase η' σ) ((N : ℝ) ^ 2 * δ)
              (hypersurfaceCube c' (A * Real.sqrt ((N : ℝ) ^ 2 * δ)))) →
          HypersurfaceDecouplingBound S' g p p D)
    (β : EuclideanSpace ℝ (Fin (k + 1)))
    (S : Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (hS : IsPartialCubeTiling (k + 1) (Real.sqrt δ) S)
    (hS_sub : ∀ c ∈ S, c ∈ hypersurfaceCube β (N : ℝ)⁻¹)
    (f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hsupp : ∀ c ∈ S,
      tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd (modelPhase η σ) δ (hypersurfaceCube c (A * Real.sqrt δ))) :
    HypersurfaceDecouplingBound S f p p D := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let s : ℝ := (N : ℝ)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hN_pos
  have hs_inv : s⁻¹ = (N : ℝ) := inv_inv (N : ℝ)
  let δ' : ℝ := (N : ℝ) ^ 2 * δ
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_eq : δ / s ^ 2 = δ' := by dsimp [s, δ']; field_simp [hN_pos.ne']
  have hsqrt_δ' : Real.sqrt δ' = (N : ℝ) * Real.sqrt δ := by
    dsimp [δ']; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le]
  have hsqrt_lt1 : Real.sqrt δ' < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; simpa using hN2δ
  let L := sepC2ParabRescCLE (modelGrad η σ β) hs_pos.ne'
  let b := graphPoint (modelPhase η σ) β
  let η' := parabolicRescaleCurve η (β 0) s
  have hη' : IsModelCurve η' M c_eta := parabolicRescaleCurve_isModelCurve hη (β 0) hs_pos
  let φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun c ↦ (N : ℝ) • (c - β)
  let φ_inv : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun c' ↦ β + s • c'
  have hφ_left : ∀ c, φ_inv (φ c) = c := fun c ↦ by
    dsimp [φ, φ_inv, s]
    rw [smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul, add_sub_cancel]
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hφ_left
  let S' : Finset (EuclideanSpace ℝ (Fin (k + 1))) := S.image φ
  let g : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ) :=
    fun c' ↦ sepSchFreqAff L b (f (φ_inv c'))
  have hS'_til : IsPartialCubeTiling (k + 1) (Real.sqrt δ') S' := by
    refine ⟨Real.sqrt_pos.mpr hδ'_pos, ?_, ?_⟩
    · intro c' hc' x hx i
      obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hc'
      have h1 := mem_hypersurfaceCube_iff.mp hx i
      have h2 := mem_hypersurfaceCube_iff.mp (hS_sub c hcS) i
      have h3 : |φ c i| ≤ 1 / 2 := by
        simp only [φ, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, abs_mul, abs_of_pos hN_pos]
        calc (N : ℝ) * |c i - β i| ≤ (N : ℝ) * ((N : ℝ)⁻¹ / 2) :=
              mul_le_mul_of_nonneg_left h2 hN_pos.le
          _ = 1 / 2 := by field_simp [hN_pos.ne']
      calc |x i| = |(x i - φ c i) + φ c i| := by congr 1; ring
        _ ≤ |x i - φ c i| + |φ c i| := abs_add_le _ _
        _ ≤ Real.sqrt δ' / 2 + 1 / 2 := add_le_add h1 h3
        _ ≤ 2 := by linarith
    · intro c₁' hc₁' c₂' hc₂' hne
      obtain ⟨c₁, hc₁S, rfl⟩ := Finset.mem_image.mp hc₁'
      obtain ⟨c₂, hc₂S, rfl⟩ := Finset.mem_image.mp hc₂'
      have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congr_arg φ h)
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      have hy_int1 : φ_inv y ∈ interior (hypersurfaceCube c₁ (Real.sqrt δ)) := by
        rw [interior_hypersurfaceCube_eq]
        intro i
        have h1 := abs_sub_lt_half_of_mem_interior_cube hy₁ i
        rw [hsqrt_δ'] at h1
        have heq : φ_inv y i - c₁ i = (y i - φ c₁ i) / (N : ℝ) := by
          simp only [φ_inv, φ, s, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
            Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [hN_pos.ne']; ring
        rw [heq, abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
        linarith
      have hy_int2 : φ_inv y ∈ interior (hypersurfaceCube c₂ (Real.sqrt δ)) := by
        rw [interior_hypersurfaceCube_eq]
        intro i
        have h2 := abs_sub_lt_half_of_mem_interior_cube hy₂ i
        rw [hsqrt_δ'] at h2
        have heq : φ_inv y i - c₂ i = (y i - φ c₂ i) / (N : ℝ) := by
          simp only [φ_inv, φ, s, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
            Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [hN_pos.ne']; ring
        rw [heq, abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
        linarith
      exact Set.disjoint_left.mp (hS.2.2 c₁ hc₁S c₂ hc₂S hc_ne) hy_int1 hy_int2
  have hg_supp : ∀ c' ∈ S',
      tsupport (𝓕 (g c' : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd (modelPhase η' σ) δ'
          (hypersurfaceCube c' (A * Real.sqrt δ')) := by
    intro c' hc'
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hc'
    have h1 := tsupport_fourier_parabolicRescale_subset η σ β c hs_pos (f c) (hsupp c hcS)
    have hrad : A * Real.sqrt δ / s = A * Real.sqrt δ' := by
      rw [hsqrt_δ']; dsimp [s]; field_simp [hN_pos.ne']
    have hcenter : s⁻¹ • (c - β) = φ c := by simp [φ, hs_inv]
    simpa only [g, hφ_left, hδ'_eq, hrad, hcenter] using h1
  have hbound' := hdec η' hη' S' hS'_til g hg_supp
  refine hypersurfaceDecouplingBound_freqAffine L b f hp ?_
  rw [hypersurfaceDecouplingBound_iff] at hbound' ⊢
  have hsum1 : (∑ c' ∈ S', (g c' : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) =
      ∑ c ∈ S, (sepSchFreqAff L b (f c) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [g, hφ_left]
  have hsum2 : ∑ c' ∈ S', eLpNorm (g c' : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
        (ENNReal.ofReal p) volume ^ p =
      ∑ c ∈ S, eLpNorm (sepSchFreqAff L b (f c) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
        (ENNReal.ofReal p) volume ^ p := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [g, hφ_left]
  rwa [hsum1, hsum2] at hbound'

end BoxGridAndRescale

/-! ### Section 2: Spatial Bump Family and Frequency Support Preservation -/

section SpatialBump

/-- Universal spatial bump family on `ℝ^n`: for `E ≥ 0` and `p > 0`, there exists `C_bump > 0`
such that every cube `Q(c, R)` (`R > 0`) admits a Schwartz function `ψ` with `1 ≤ ‖ψ‖` on
`Q(c, R)`, `tsupport (𝓕 ψ) ⊆ B(0, 1 / (4 R))`, and
`‖ψ x‖ₑ ^ p ≤ C_bump * sepPolyWt E c R x`. -/
theorem exists_spatialCubeBump (n : ℕ) {E p : ℝ} (_hE : 0 ≤ E) (hp : 0 < p) :
    ∃ C_bump : ℝ, 0 < C_bump ∧
      ∀ (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
        ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
          (∀ x ∈ hypersurfaceCube c R, 1 ≤ ‖ψ x‖) ∧
          tsupport (𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆
            Metric.ball 0 (1 / (4 * R)) ∧
          ∀ x : EuclideanSpace ℝ (Fin n),
            ‖ψ x‖ₑ ^ p ≤ ENNReal.ofReal C_bump * ENNReal.ofReal (sepPolyWt E c R x) := by
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope n (by positivity : (0 : ℝ) < 1 / 4)
  let ΦS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff
  let ψ₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ ΦS
  let kd : ℕ := ⌈E / p⌉₊
  have hkd : E / p ≤ (kd : ℝ) := Nat.le_ceil (E / p)
  let B : ℝ := 2 ^ kd * (Finset.Iic (kd, 0)).sup
    (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ₀
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (apply_nonneg _ _)
  let C_bump : ℝ := (B + 1) ^ p
  have hCb_pos : 0 < C_bump := Real.rpow_pos_of_pos (by linarith) p
  have hψ₀_decay : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖ψ₀ y‖ ^ p ≤ C_bump * (1 + ‖y‖) ^ (-E) := fun y ↦ by
    have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (kd, 0))
      (k := kd) (n := 0) le_rfl le_rfl ψ₀ y
    rw [norm_iteratedFDeriv_zero] at hsem
    have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have hpow : (1 + ‖y‖) ^ (E / p) ≤ (1 + ‖y‖) ^ kd := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1 hkd
    have hmul : (1 + ‖y‖) ^ (E / p) * ‖ψ₀ y‖ ≤ B + 1 :=
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hsem.trans (by linarith))
    have hrp := Real.rpow_le_rpow (by positivity) hmul hp.le
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ E hp.ne'] at hrp
    have hpos : 0 < (1 + ‖y‖) ^ E := Real.rpow_pos_of_pos (by positivity) E
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hrp
  refine ⟨C_bump, hCb_pos, fun c {R} hR ↦ ?_⟩
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := schwartzAffine L (-(R⁻¹ • c)) ψ₀
  have hψ_apply : ∀ x, ψ x = ψ₀ (R⁻¹ • (x - c)) := fun x ↦ by
    change ψ₀ (L x + -(R⁻¹ • c)) = ψ₀ (R⁻¹ • (x - c))
    congr 1
    simp [L, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, sub_eq_add_neg]
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro x hx
    rw [hψ_apply]
    have hmem : R⁻¹ • (x - c) ∈ unitFreqCube n := by
      rw [mem_unitFreqCube_iff_abs_le]
      intro i
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply,
        abs_mul, abs_inv, abs_of_pos hR]
      calc R⁻¹ * |x i - c i| ≤ R⁻¹ * (R / 2) :=
            mul_le_mul_of_nonneg_left (hx i) (by positivity)
        _ = 1 / 2 := by field_simp [hR.ne']
        _ ≤ 1 := by norm_num
    change 1 ≤ ‖(𝓕⁻ ΦS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (R⁻¹ • (x - c))‖
    rw [SchwartzMap.fourierInv_coe]
    exact hΦ.one_le_norm_fourierInv _ hmem
  · have hLsymm : ∀ ξ, (adjointCLE L).symm ξ = R • ξ := fun ξ ↦ by
      apply (adjointCLE L).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      refine ext_inner_left ℝ fun y ↦ ?_
      rw [adjointCLE_apply, ContinuousLinearMap.adjoint_inner_right]
      simp only [L, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.smulLeft_apply_apply,
        Units.smul_def, Units.val_mk0, real_inner_smul_left, real_inner_smul_right]
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    have hF : ∀ ξ, 𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ) ξ =
        |LinearMap.det L.toLinearMap|⁻¹ •
          (𝐞 (⟪-(R⁻¹ • c), R • ξ⟫) • Φ (R • ξ)) := fun ξ ↦ by
      have hneg : 𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ) ξ =
          𝓕⁻ (fun y ↦ ψ₀ (L y + -(R⁻¹ • c))) (-ξ) := by
        rw [Real.fourier_eq, Real.fourierInv_eq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [inner_neg_right]; rfl
      rw [hneg, fourierInv_affine_apply L (-(R⁻¹ • c)) (ψ₀ : _ → ℂ) (-ξ),
        (adjointCLE L).symm.map_neg, inner_neg_right, neg_neg, hLsymm]
      congr 2
      have hinv : 𝓕⁻ (ψ₀ : EuclideanSpace ℝ (Fin n) → ℂ) (-(R • ξ)) =
          𝓕 (ψ₀ : EuclideanSpace ℝ (Fin n) → ℂ) (R • ξ) := by
        rw [Real.fourierInv_eq, Real.fourier_eq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [inner_neg_right]
      rw [hinv, ← SchwartzMap.fourier_coe]
      change (𝓕 (𝓕⁻ ΦS) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (R • ξ) = Φ (R • ξ)
      rw [FourierTransform.fourier_fourierInv_eq]; rfl
    have hsub : Function.support (𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆
        (fun ξ ↦ R • ξ) ⁻¹' tsupport Φ := fun ξ hξ ↦ by
      rw [Function.mem_support, hF] at hξ
      exact subset_tsupport Φ (fun h0 ↦ hξ (by simp [h0]))
    have hcl : IsClosed ((fun ξ : EuclideanSpace ℝ (Fin n) ↦ R • ξ) ⁻¹' tsupport Φ) :=
      (isClosed_tsupport Φ).preimage (continuous_const_smul R)
    refine (closure_minimal hsub hcl).trans fun ξ hξ ↦ ?_
    have hball : R • ξ ∈ Metric.ball 0 (1 / 4) := hΦ.tsupport_subset_ball hξ
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hball
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * R)]
    linarith
  · intro x
    rw [hψ_apply, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ← ENNReal.ofReal_mul hCb_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm : ‖R⁻¹ • (x - c)‖ = ‖x - c‖ / R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]
    rw [sepPolyWt_apply, ← hnorm]
    exact hψ₀_decay _

/-- Multiplying a `K⁻¹`-cap piece supported in `N_δ(Q(α, (A + 1) K⁻¹))` by a spatial bump
`ψ` whose Fourier support lies in `B(0, 1 / (4 R))` preserves support inside
`N_{K⁻²}(Q(α, (A + 2) K⁻¹))` whenever `δ ≤ K⁻² / 2` and `R ≥ C_grad * K^2`. -/
lemma tsupport_fourier_schwartzMul_modelPhase {k : ℕ} {M c_eta A K δ R : ℝ}
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hδ_le : δ ≤ (1 / 2 : ℝ) * K⁻¹ ^ 2)
    (hR_ge : (2 + (M + 1) * (A + 4) * (k + 1 : ℝ)) * K ^ 2 ≤ R)
    {η : ℝ → ℝ} (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    {α : EuclideanSpace ℝ (Fin (k + 1))} (hα : ∀ i, |α i| ≤ 2)
    (ψ H : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hψ : tsupport (𝓕 (ψ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      Metric.ball 0 (1 / (4 * R)))
    (hH : tsupport (𝓕 (H : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelPhase η σ) δ (hypersurfaceCube α ((A + 1) * K⁻¹))) :
    tsupport (𝓕 (sepSchMul ψ H : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelPhase η σ) (K⁻¹ ^ 2)
        (hypersurfaceCube α ((A + 2) * K⁻¹)) := by
  have hK_pos : 0 < K := by linarith
  have hM : 0 ≤ M := hη.1
  let C_grad : ℝ := 2 + (M + 1) * (A + 4) * (k + 1 : ℝ)
  have hCg_ge2 : 2 ≤ C_grad := by
    have : 0 ≤ (M + 1) * (A + 4) * (k + 1 : ℝ) := by positivity
    dsimp [C_grad]; linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
  have hr_pos : 0 < 1 / (2 * R) := by positivity
  have hthick := tsupp_four_sepSchMul_sub hr_pos ψ H
    (by rw [show (1 / (2 * R)) / 2 = 1 / (4 * R) by ring]; exact hψ)
  intro ξ hξ
  obtain ⟨ζ, hζ_supp, hζ_dist⟩ := Metric.mem_thickening_iff.mp (hthick hξ)
  have hζ := hH hζ_supp
  rw [mem_hypersurfaceVerticalNbhd_iff] at hζ ⊢
  have hdist : ‖ξ - ζ‖ < 1 / (2 * R) := by simpa [dist_eq_norm] using hζ_dist
  have hR_ge_K : K ≤ R := by
    calc K ≤ 2 * K ^ 2 := by nlinarith
      _ ≤ C_grad * K ^ 2 := mul_le_mul_of_nonneg_right hCg_ge2 (sq_nonneg K)
      _ ≤ R := hR_ge
  have hinv_le : 1 / (2 * R) ≤ K⁻¹ / 2 := by
    rw [one_div, mul_inv, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (inv_anti₀ hK_pos hR_ge_K) zero_le_two
  have hCg_inv : C_grad * (1 / (2 * R)) ≤ (1 / 2 : ℝ) * K⁻¹ ^ 2 := by
    have h1 : C_grad / (2 * R) ≤ 1 / (2 * K ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc C_grad * (1 / (2 * R)) = C_grad / (2 * R) := by ring
      _ ≤ 1 / (2 * K ^ 2) := h1
      _ = (1 / 2 : ℝ) * K⁻¹ ^ 2 := by field_simp [hK_pos.ne']
  constructor
  · rw [mem_hypersurfaceCube_iff]
    intro i
    have h1 := mem_hypersurfaceCube_iff.mp hζ.1 i
    have h2 : |ξ i.castSucc - ζ i.castSucc| ≤ ‖ξ - ζ‖ := by
      simpa [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (ξ - ζ) i.castSucc
    simp only [hypersurfaceHorizProj_apply] at h1 ⊢
    calc |ξ i.castSucc - α i| = |(ξ i.castSucc - ζ i.castSucc) + (ζ i.castSucc - α i)| := by
          congr 1; ring
      _ ≤ |ξ i.castSucc - ζ i.castSucc| + |ζ i.castSucc - α i| := abs_add_le _ _
      _ ≤ K⁻¹ / 2 + (A + 1) * K⁻¹ / 2 := add_le_add (h2.trans (hdist.le.trans hinv_le)) h1
      _ = (A + 2) * K⁻¹ / 2 := by ring
  · have hproj_norm :
        ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ≤ ‖ξ - ζ‖ := by
      have hsq :
          ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ^ 2 ≤ ‖ξ - ζ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have hsum_eq :
            ∑ i : Fin (k + 1),
              ‖(hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ) i‖ ^ 2 =
            ∑ i : Fin (k + 1), ‖(ξ - ζ) i.castSucc‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hsum_eq]; linarith [sq_nonneg ‖(ξ - ζ) (Fin.last (k + 1))‖]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
    have hproj_lt1 : ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ≤ 1 := by
      have h1 : 1 / (2 * R) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      exact hproj_norm.trans (hdist.le.trans h1)
    have hζ_coord : ∀ i : Fin (k + 1), |hypersurfaceHorizProj ζ i| ≤ A + 3 := fun i ↦ by
      have h1 := mem_hypersurfaceCube_iff.mp hζ.1 i
      have hK_inv1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
      calc |hypersurfaceHorizProj ζ i|
          = |(hypersurfaceHorizProj ζ i - α i) + α i| := by congr 1; ring
        _ ≤ |hypersurfaceHorizProj ζ i - α i| + |α i| := abs_add_le _ _
        _ ≤ (A + 1) * K⁻¹ / 2 + 2 := add_le_add h1 (hα i)
        _ ≤ (A + 1) * 1 / 2 + 2 := by gcongr
        _ ≤ A + 3 := by linarith
    have hgrad_le : ‖modelGrad η σ (hypersurfaceHorizProj ζ)‖ ≤
        1 + (M + 1) * (A + 3) * (k + 1 : ℝ) := by
      have hle_raw : ‖modelGrad η σ (hypersurfaceHorizProj ζ)‖ ≤
          ‖modelRawNormal η σ (hypersurfaceHorizProj ζ)‖ := by
        have hsq : ‖modelGrad η σ (hypersurfaceHorizProj ζ)‖ ^ 2 ≤
            ‖modelRawNormal η σ (hypersurfaceHorizProj ζ)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          conv_rhs => rw [Fin.sum_univ_castSucc]
          simp only [modelRawNormal_castSucc, modelRawNormal_last]
          linarith [sq_nonneg ‖(-1 : ℝ)‖]
        exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
      exact hle_raw.trans (norm_modelRawNormal_le hη hσ (by linarith) hζ_coord)
    have hφ_diff : |modelPhase η σ (hypersurfaceHorizProj ξ) -
        modelPhase η σ (hypersurfaceHorizProj ζ)| ≤
        (1 + (M + 1) * (A + 3) * (k + 1 : ℝ) + (M + 1) / 2) * ‖ξ - ζ‖ := by
      have htay := abs_modelPhase_taylor_error_le hη hσ
        (hypersurfaceHorizProj ζ) (hypersurfaceHorizProj ξ)
      have hlin : |⟪modelGrad η σ (hypersurfaceHorizProj ζ),
          hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ⟫| ≤
          (1 + (M + 1) * (A + 3) * (k + 1 : ℝ)) * ‖ξ - ζ‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hgrad_le hproj_norm (norm_nonneg _) (by positivity))
      have hquad : ((M + 1) / 2) * ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ^ 2 ≤
          ((M + 1) / 2) * ‖ξ - ζ‖ := by
        have hsq :
            ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ^ 2 ≤ ‖ξ - ζ‖ := by
          calc ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ^ 2
              = ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ *
                  ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ := sq _
            _ ≤ 1 * ‖ξ - ζ‖ := mul_le_mul hproj_lt1 hproj_norm (norm_nonneg _) zero_le_one
            _ = ‖ξ - ζ‖ := one_mul _
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      calc |modelPhase η σ (hypersurfaceHorizProj ξ) -
              modelPhase η σ (hypersurfaceHorizProj ζ)|
          = |(modelPhase η σ (hypersurfaceHorizProj ξ) -
                modelPhase η σ (hypersurfaceHorizProj ζ) -
              ⟪modelGrad η σ (hypersurfaceHorizProj ζ),
                hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ⟫) +
              ⟪modelGrad η σ (hypersurfaceHorizProj ζ),
                hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ⟫| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ ((M + 1) / 2) * ‖ξ - ζ‖ +
              (1 + (M + 1) * (A + 3) * (k + 1 : ℝ)) * ‖ξ - ζ‖ :=
            add_le_add (htay.trans hquad) hlin
        _ = (1 + (M + 1) * (A + 3) * (k + 1 : ℝ) + (M + 1) / 2) * ‖ξ - ζ‖ := by ring
    have hlast_le : |ξ (Fin.last (k + 1)) - ζ (Fin.last (k + 1))| ≤ ‖ξ - ζ‖ := by
      simpa [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (ξ - ζ) (Fin.last (k + 1))
    have hcoef_le : 1 + (1 + (M + 1) * (A + 3) * (k + 1 : ℝ) + (M + 1) / 2) ≤ C_grad := by
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      dsimp [C_grad]; nlinarith
    calc |ξ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ξ)|
        = |(ξ (Fin.last (k + 1)) - ζ (Fin.last (k + 1))) +
            (ζ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ζ)) -
            (modelPhase η σ (hypersurfaceHorizProj ξ) -
              modelPhase η σ (hypersurfaceHorizProj ζ))| := by congr 1; ring
      _ ≤ |ξ (Fin.last (k + 1)) - ζ (Fin.last (k + 1))| +
            |ζ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ζ)| +
            |modelPhase η σ (hypersurfaceHorizProj ξ) -
              modelPhase η σ (hypersurfaceHorizProj ζ)| :=
            (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ ‖ξ - ζ‖ + δ +
            (1 + (M + 1) * (A + 3) * (k + 1 : ℝ) + (M + 1) / 2) * ‖ξ - ζ‖ :=
            add_le_add (add_le_add hlast_le hζ.2) hφ_diff
      _ = δ +
            (1 + (1 + (M + 1) * (A + 3) * (k + 1 : ℝ) + (M + 1) / 2)) * ‖ξ - ζ‖ := by ring
      _ ≤ (1 / 2 : ℝ) * K⁻¹ ^ 2 + C_grad * (1 / (2 * R)) :=
            add_le_add hδ_le (mul_le_mul hcoef_le hdist.le (norm_nonneg _) (by linarith))
      _ ≤ (1 / 2 : ℝ) * K⁻¹ ^ 2 + (1 / 2 : ℝ) * K⁻¹ ^ 2 := add_le_add_right hCg_inv _
      _ = K⁻¹ ^ 2 := by ring

end SpatialBump

/-! ### Section 3: Scale-Independent Local Bernstein Estimate -/

section LocalBernstein

/-- Local-constancy Bernstein estimate: for `f` Fourier-supported in the `R⁻¹`-cap
`N_{R⁻²}(Q(β, A R⁻¹))` (`R ≥ 1`, `β ∈ [-2, 2]^{k+1}`), the `L^p` energy on `Q(c_Q, R)` is
bounded by `C_B * R^{k+2} * weightedCubeAvg E c_Q R q f ^ p` with `C_B` independent of `R`. -/
theorem lintegral_cube_rpow_le_weightedCubeAvg (k : ℕ) {M c_eta A q p E : ℝ}
    (hM : 0 ≤ M) (hA : 1 ≤ A) (hq : 1 ≤ q) (hqp : q ≤ p) (hE : 0 ≤ E) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ {R : ℝ}, 1 ≤ R →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin k → ℝ), IsSignTuple σ →
            ∀ (β : EuclideanSpace ℝ (Fin (k + 1))), (∀ i, |β i| ≤ 2) →
              ∀ (f : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                  hypersurfaceVerticalNbhd (modelPhase η σ) (R⁻¹ ^ 2)
                    (hypersurfaceCube β (A * R⁻¹)) →
                ∀ (c_Q : EuclideanSpace ℝ (Fin (k + 2))),
                  ∫⁻ x in hypersurfaceCube c_Q R, ‖f x‖ₑ ^ p ≤
                    ENNReal.ofReal (C_B * R ^ (k + 2)) *
                      weightedCubeAvg E c_Q R q f ^ p := by
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  obtain ⟨C_lc, hC_lc, hlc⟩ := norm_rpow_le_tsum_box_average (n := k + 2) hq hE
  let C_f : ℝ := max A (2 + 2 * (1 + (M + 1) * 2 * (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) * A +
    (M + 1) * (k + 1 : ℝ) * A ^ 2)
  have hCf_ge1 : 1 ≤ C_f := hA.trans (le_max_left _ _)
  have hCf_pos : 0 < C_f := by linarith
  let C_pt : ℝ := C_lc * C_f ^ (k + 2) * (1 + Real.sqrt (k + 2 : ℕ)) ^ E
  have hCpt_pos : 0 < C_pt := by positivity
  let C_B : ℝ := C_pt ^ (p / q)
  have hCB_pos : 0 < C_B := Real.rpow_pos_of_pos hCpt_pos _
  refine ⟨C_B, hCB_pos, fun {R} hR η hη σ hσ β hβ f hsupp c_Q ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  let r_freq : ℝ := C_f * R⁻¹
  have hrf_pos : 0 < r_freq := by positivity
  let L : EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r_freq⁻¹ (inv_ne_zero hrf_pos.ne'))
  let b : EuclideanSpace ℝ (Fin (k + 2)) := -(r_freq⁻¹ • graphPoint (modelPhase η σ) β)
  have hdetL :
      |LinearMap.det L.toLinearMap|⁻¹ = C_f ^ (k + 2) * R ^ (-((k + 2 : ℕ) : ℝ)) := by
    have hL_eq : L.toLinearMap = r_freq⁻¹ • LinearMap.id := by
      ext x i
      simp [L, Units.smul_def]
    rw [hL_eq, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_pow, abs_of_pos (inv_pos.mpr hrf_pos), inv_pow, inv_inv]
    dsimp [r_freq]
    rw [mul_pow, inv_pow, Real.rpow_neg hR_pos.le, Real.rpow_natCast]
  have hadjL : ∀ w : EuclideanSpace ℝ (Fin (k + 2)),
      adjointCLE L w = r_freq⁻¹ • w := fun w ↦ by
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [adjointCLE_apply, ContinuousLinearMap.adjoint_inner_right]
    simp only [L, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.smulLeft_apply_apply,
      Units.smul_def, Units.val_mk0, real_inner_smul_left, real_inner_smul_right]
  -- Fourier support lies in `{ξ | L ξ + b ∈ Q(0, 1)}`.
  have haff_supp : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      {ξ | L ξ + b ∈ hypersurfaceCube 0 1} := by
    intro ξ hξ
    have hmem := hsupp hξ
    rw [mem_hypersurfaceVerticalNbhd_iff] at hmem
    have hLξ : L ξ + b = r_freq⁻¹ • (ξ - graphPoint (modelPhase η σ) β) := by
      simp [L, b, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, sub_eq_add_neg]
    rw [Set.mem_ofPred_eq, hLξ, mem_hypersurfaceCube_iff]
    intro i
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hrf_pos),
      inv_mul_le_iff₀ hrf_pos]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [graphPoint_last]
      have hhoriz_norm : ‖hypersurfaceHorizProj ξ - β‖ ≤
          Real.sqrt (k + 1 : ℝ) * (A * R⁻¹ / 2) := by
        have hsq : ‖hypersurfaceHorizProj ξ - β‖ ^ 2 ≤
            (Real.sqrt (k + 1 : ℝ) * (A * R⁻¹ / 2)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
          calc ∑ j : Fin (k + 1), ‖(hypersurfaceHorizProj ξ - β) j‖ ^ 2
              ≤ ∑ _ : Fin (k + 1), (A * R⁻¹ / 2) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (mem_hypersurfaceCube_iff.mp hmem.1 j) 2
            _ = (k + 1 : ℝ) * (A * R⁻¹ / 2) ^ 2 := by simp
        exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
      have hgrad_le : ‖modelGrad η σ β‖ ≤ 1 + (M + 1) * 2 * (k + 1 : ℝ) := by
        have hle_raw : ‖modelGrad η σ β‖ ≤ ‖modelRawNormal η σ β‖ := by
          have hsq : ‖modelGrad η σ β‖ ^ 2 ≤ ‖modelRawNormal η σ β‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            conv_rhs => rw [Fin.sum_univ_castSucc]
            simp only [modelRawNormal_castSucc, modelRawNormal_last]
            linarith [sq_nonneg ‖(-1 : ℝ)‖]
          exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
        exact hle_raw.trans (norm_modelRawNormal_le hη hσ zero_le_two hβ)
      have hRinv_le1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
      have hRinv_sq : R⁻¹ ^ 2 ≤ R⁻¹ := by nlinarith [inv_pos.mpr hR_pos]
      have hlin : |⟪modelGrad η σ β, hypersurfaceHorizProj ξ - β⟫| ≤
          (1 + (M + 1) * 2 * (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) * (A * R⁻¹ / 2) :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [mul_assoc]
          exact mul_le_mul hgrad_le hhoriz_norm (norm_nonneg _) (by positivity))
      have htay : |modelPhase η σ (hypersurfaceHorizProj ξ) - modelPhase η σ β -
          ⟪modelGrad η σ β, hypersurfaceHorizProj ξ - β⟫| ≤
          ((M + 1) / 2) * (k + 1 : ℝ) * A ^ 2 * R⁻¹ / 2 := by
        refine (abs_modelPhase_taylor_error_le hη hσ β (hypersurfaceHorizProj ξ)).trans ?_
        have hsq : ‖hypersurfaceHorizProj ξ - β‖ ^ 2 ≤
            (k + 1 : ℝ) * (A * R⁻¹ / 2) ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hhoriz_norm 2
          rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
        calc ((M + 1) / 2) * ‖hypersurfaceHorizProj ξ - β‖ ^ 2
            ≤ ((M + 1) / 2) * ((k + 1 : ℝ) * (A * R⁻¹ / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((M + 1) / 2) * (k + 1 : ℝ) * A ^ 2 * (R⁻¹ ^ 2) / 4 := by ring
          _ ≤ ((M + 1) / 2) * (k + 1 : ℝ) * A ^ 2 * R⁻¹ / 2 := by
              have hnn : 0 ≤ ((M + 1) / 2) * (k + 1 : ℝ) * A ^ 2 := by positivity
              nlinarith [inv_pos.mpr hR_pos]
      have hCf_ge2 : 2 + 2 * (1 + (M + 1) * 2 * (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) * A +
          (M + 1) * (k + 1 : ℝ) * A ^ 2 ≤ C_f := le_max_right _ _
      calc |ξ (Fin.last (k + 1)) - modelPhase η σ β|
          = |(ξ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ξ)) +
              (modelPhase η σ (hypersurfaceHorizProj ξ) - modelPhase η σ β -
                ⟪modelGrad η σ β, hypersurfaceHorizProj ξ - β⟫) +
              ⟪modelGrad η σ β, hypersurfaceHorizProj ξ - β⟫| := by congr 1; ring
        _ ≤ |ξ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ξ)| +
              |modelPhase η σ (hypersurfaceHorizProj ξ) - modelPhase η σ β -
                ⟪modelGrad η σ β, hypersurfaceHorizProj ξ - β⟫| +
              |⟪modelGrad η σ β, hypersurfaceHorizProj ξ - β⟫| :=
              (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ R⁻¹ + ((M + 1) / 2) * (k + 1 : ℝ) * A ^ 2 * R⁻¹ / 2 +
              (1 + (M + 1) * 2 * (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) * (A * R⁻¹ / 2) :=
              add_le_add (add_le_add (hmem.2.trans hRinv_sq) htay) hlin
        _ ≤ (2 + 2 * (1 + (M + 1) * 2 * (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) * A +
              (M + 1) * (k + 1 : ℝ) * A ^ 2) * R⁻¹ * (1 / 2) := by
              have hdiff_nn : 0 ≤
                  (2 + 2 * (1 + (M + 1) * 2 * (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) * A +
                    (M + 1) * (k + 1 : ℝ) * A ^ 2) * R⁻¹ * (1 / 2) -
                  (R⁻¹ + ((M + 1) / 2) * (k + 1 : ℝ) * A ^ 2 * R⁻¹ / 2 +
                    (1 + (M + 1) * 2 * (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) *
                      (A * R⁻¹ / 2)) := by
                rw [show (2 + 2 * (1 + (M + 1) * 2 * (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) * A +
                      (M + 1) * (k + 1 : ℝ) * A ^ 2) * R⁻¹ * (1 / 2) -
                    (R⁻¹ + ((M + 1) / 2) * (k + 1 : ℝ) * A ^ 2 * R⁻¹ / 2 +
                      (1 + (M + 1) * 2 * (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) * (A * R⁻¹ / 2)) =
                    (M + 1) * (k + 1 : ℝ) * A ^ 2 * R⁻¹ / 4 +
                      (1 + (M + 1) * 2 * (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) * (A * R⁻¹ / 2)
                    by ring]
                positivity
              linarith
        _ ≤ r_freq * (1 / 2) := by
              dsimp [r_freq]; nlinarith [inv_pos.mpr hR_pos]
    · rw [graphPoint_castSucc]
      have hj := mem_hypersurfaceCube_iff.mp hmem.1 j
      have hA_le : A ≤ C_f := le_max_left _ _
      calc |ξ j.castSucc - β j| ≤ A * R⁻¹ / 2 := hj
        _ ≤ r_freq * (1 / 2) := by dsimp [r_freq]; nlinarith [inv_pos.mpr hR_pos]
  -- Pointwise bound on `x ∈ hypersurfaceCube c_Q R`.
  have hpt : ∀ x ∈ hypersurfaceCube c_Q R,
      ‖f x‖ₑ ^ p ≤ ENNReal.ofReal C_B * weightedCubeAvg E c_Q R q f ^ p := by
    intro x hx
    have hx_mem : x ∈ (fun w ↦ x + adjointCLE L w) '' hypersurfaceCube 0 1 :=
      ⟨0, mem_hypersurfaceCube_iff.mpr fun _ ↦ by simp, by simp⟩
    have hlc_x := hlc L b f haff_supp x x hx_mem
    have hweight_box : ∀ (m : Fin (k + 2) → ℤ) (y : EuclideanSpace ℝ (Fin (k + 2))),
        y ∈ (fun w ↦ x + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1 →
        ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) ≤
          ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) *
            ENNReal.ofReal (sepPolyWt E c_Q R y) := by
      intro m y ⟨w, hw, hy⟩
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sepPolyWt_apply]
      have hx_norm : ‖x - c_Q‖ / R ≤ Real.sqrt (k + 2 : ℕ) / 2 := by
        have hsq : ‖x - c_Q‖ ^ 2 ≤ (Real.sqrt (k + 2 : ℕ) * (R / 2)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          calc ∑ i : Fin (k + 2), ‖(x - c_Q) i‖ ^ 2
              ≤ ∑ _ : Fin (k + 2), (R / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (mem_hypersurfaceCube_iff.mp hx i) 2
            _ = ((k + 2 : ℕ) : ℝ) * (R / 2) ^ 2 := by simp
        have h1 : ‖x - c_Q‖ ≤ Real.sqrt (k + 2 : ℕ) * (R / 2) :=
          nonneg_le_nonneg_of_sq_le_sq
            (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (by simpa only [sq] using hsq)
        rw [div_le_iff₀ hR_pos]; linarith
      have hw_norm : ‖w - sepIV m‖ ≤ Real.sqrt (k + 2 : ℕ) / 2 := by
        have hsq : ‖w - sepIV m‖ ^ 2 ≤ (Real.sqrt (k + 2 : ℕ) / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          calc ∑ i : Fin (k + 2), ‖(w - sepIV m) i‖ ^ 2
              ≤ ∑ _ : Fin (k + 2), (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (mem_hypersurfaceCube_iff.mp hw i) 2
            _ = ((k + 2 : ℕ) : ℝ) / 2 ^ 2 := by simp; ring
        exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
      have hy_sub : ‖y - x‖ / R ≤ ‖w‖ := by
        rw [← hy, add_sub_cancel_left, hadjL, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hrf_pos)]
        have hrat : r_freq⁻¹ / R = C_f⁻¹ := by
          dsimp [r_freq]; field_simp [hCf_pos.ne', hR_pos.ne']
        rw [mul_div_right_comm, hrat]
        exact mul_le_of_le_one_left (norm_nonneg w) (inv_le_one_of_one_le₀ hCf_ge1)
      have htri :
          1 + ‖y - c_Q‖ / R ≤ (1 + Real.sqrt (k + 2 : ℕ)) * (1 + ‖sepIV m‖) := by
        have h1 : ‖y - c_Q‖ ≤ ‖y - x‖ + ‖x - c_Q‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - c_Q)
        have h2 : ‖w‖ ≤ ‖w - sepIV m‖ + ‖sepIV m‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - sepIV m) (sepIV m)
        have hdiv : ‖y - c_Q‖ / R ≤ ‖y - x‖ / R + ‖x - c_Q‖ / R := by
          rw [← add_div]; exact div_le_div_of_nonneg_right h1 hR_pos.le
        nlinarith [norm_nonneg (sepIV m), Real.sqrt_nonneg (k + 2 : ℕ)]
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) htri (neg_nonpos.mpr hE)
      rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
      have hpos : 0 < (1 + Real.sqrt (k + 2 : ℕ)) ^ E := Real.rpow_pos_of_pos (by positivity) E
      calc (1 + ‖sepIV m‖) ^ (-E)
          = (1 + Real.sqrt (k + 2 : ℕ)) ^ E *
              ((1 + Real.sqrt (k + 2 : ℕ)) ^ (-E) * (1 + ‖sepIV m‖) ^ (-E)) := by
            rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
              one_mul]
        _ ≤ (1 + Real.sqrt (k + 2 : ℕ)) ^ E * (1 + ‖y - c_Q‖ / R) ^ (-E) :=
            mul_le_mul_of_nonneg_left hpow hpos.le
    have htsum_le :
        ∑' m : Fin (k + 2) → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
          ∫⁻ y in (fun w ↦ x + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1,
            ‖f y‖ₑ ^ q ≤
        ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) *
          ∫⁻ y, ‖f y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q R y) := by
      have hterm : ∀ m : Fin (k + 2) → ℤ,
          ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
            ∫⁻ y in (fun w ↦ x + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1,
              ‖f y‖ₑ ^ q ≤
          ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) *
            ∫⁻ y in (fun w ↦ x + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1,
              ‖f y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q R y) := fun m ↦ by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae (ae_restrict_of_forall_mem ?_ fun y hy ↦ ?_)
        · exact ((adjointCLE L).toHomeomorph.trans
            (Homeomorph.addLeft x)).measurableEmbedding.measurableSet_image.mpr
            (isClosed_hypersurfaceCube _ _).measurableSet
        · calc ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) * ‖f y‖ₑ ^ q
              ≤ (ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) *
                  ENNReal.ofReal (sepPolyWt E c_Q R y)) * ‖f y‖ₑ ^ q :=
                mul_le_mul_left (hweight_box m y hy) _
            _ = ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) *
                  (‖f y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q R y)) := by ring
      refine (tsum_le_tsum hterm).trans ?_
      rw [ENNReal.tsum_mul_left]
      refine mul_le_mul_right ?_ _
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun M ↦ ?_
      have hmeas :
          Measurable (fun y ↦ ‖f y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q R y)) :=
        (f.continuous.eNorm.measurable.pow_const q).mul (measurable_ofReal_polyWeight hR_pos c_Q)
      simpa only [add_zero] using sum_setLIntegral_affine_intCubes_le L x M 0 hmeas
    have hq_pt : ‖f x‖ₑ ^ q ≤ ENNReal.ofReal C_pt * weightedCubeAvg E c_Q R q f ^ q := by
      rw [weightedCubeAvg_rpow E c_Q R hq_pos]
      calc ‖f x‖ₑ ^ q
          ≤ ENNReal.ofReal C_lc *
              ∑' m : Fin (k + 2) → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
                (ENNReal.ofReal (C_f ^ (k + 2) * R ^ (-((k + 2 : ℕ) : ℝ))) *
                  ∫⁻ y in (fun w ↦ x + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1,
                    ‖f y‖ₑ ^ q) := by simpa only [hdetL] using hlc_x
        _ = ENNReal.ofReal (C_lc * C_f ^ (k + 2)) * ENNReal.ofReal (R ^ (-((k + 2 : ℕ) : ℝ))) *
              ∑' m : Fin (k + 2) → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
                ∫⁻ y in (fun w ↦ x + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1,
                  ‖f y‖ₑ ^ q := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC_lc.le,
                ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun m ↦ by ring
        _ ≤ ENNReal.ofReal (C_lc * C_f ^ (k + 2)) *
              ENNReal.ofReal (R ^ (-((k + 2 : ℕ) : ℝ))) *
              (ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) *
                ∫⁻ y, ‖f y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q R y)) :=
              mul_le_mul_right htsum_le _
        _ = ENNReal.ofReal C_pt *
              (ENNReal.ofReal (R ^ (-((k + 2 : ℕ) : ℝ))) *
                ∫⁻ y, ‖f y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_Q R y)) := by
              have hCpt_eq : ENNReal.ofReal C_pt =
                  ENNReal.ofReal (C_lc * C_f ^ (k + 2)) *
                    ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) := by
                dsimp only [C_pt]
                rw [ENNReal.ofReal_mul (by positivity)]
              rw [hCpt_eq]; ring
    have hpow := ENNReal.rpow_le_rpow hq_pt (by positivity : (0 : ℝ) ≤ p / q)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_div_cancel₀ p hq_pos.ne',
      ENNReal.ofReal_rpow_of_pos hCpt_pos] at hpow
    exact hpow
  calc ∫⁻ x in hypersurfaceCube c_Q R, ‖f x‖ₑ ^ p
      ≤ ∫⁻ _ in hypersurfaceCube c_Q R,
          ENNReal.ofReal C_B * weightedCubeAvg E c_Q R q f ^ p :=
        lintegral_mono_ae
          (ae_restrict_of_forall_mem (isClosed_hypersurfaceCube _ _).measurableSet hpt)
    _ = ENNReal.ofReal C_B * weightedCubeAvg E c_Q R q f ^ p * volume (hypersurfaceCube c_Q R) := by
        rw [setLIntegral_const]
    _ = ENNReal.ofReal (C_B * R ^ (k + 2)) * weightedCubeAvg E c_Q R q f ^ p := by
        rw [volume_hypersurfaceCube c_Q hR_pos.le, ENNReal.ofReal_mul hCB_pos.le]; ring

end LocalBernstein

/-! ### Section 4: Lipschitz Normals, Determinant Perturbation, and Broad–Narrow Dichotomy -/

section BroadNarrowGeometry

/-- Global Lipschitz bound for `modelUnitNormal η σ`:
`‖ν(x) - ν(y)‖ ≤ 2 * (M + 1) * ‖x - y‖`. -/
lemma norm_modelUnitNormal_sub_le {k : ℕ} {η : ℝ → ℝ} {M c_eta : ℝ}
    (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    (x y : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖modelUnitNormal η σ x - modelUnitNormal η σ y‖ ≤ 2 * (M + 1) * ‖x - y‖ := by
  have hM : 0 ≤ M := hη.1
  have hraw : ‖modelRawNormal η σ x - modelRawNormal η σ y‖ ≤ (M + 1) * ‖x - y‖ := by
    have hsq :
        ‖modelRawNormal η σ x - modelRawNormal η σ y‖ ^ 2 ≤ ((M + 1) * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_succ, mul_pow,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, modelRawNormal_castSucc, modelRawNormal_last,
        sub_self, norm_zero, zero_pow two_ne_zero, add_zero, modelGrad_zero, modelGrad_succ,
        Real.norm_eq_abs, sq_abs]
      have h0 : (deriv η (x 0) - deriv η (y 0)) ^ 2 ≤ M ^ 2 * (x 0 - y 0) ^ 2 := by
        have hd := (modelCurve_deriv_bounds hη (y 0) (x 0)).2
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hd 2
        simpa [mul_pow, sq_abs] using h1
      have htail : ∑ j : Fin k, (σ j * x j.succ - σ j * y j.succ) ^ 2 =
          ∑ j : Fin k, (x j.succ - y j.succ) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_sub, mul_pow, hσ.sq j, one_mul]
      rw [htail]
      have hsum_nn : 0 ≤ ∑ j : Fin k, (x j.succ - y j.succ) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [sq_nonneg (x 0 - y 0)]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
  let u := modelRawNormal η σ x
  let v := modelRawNormal η σ y
  have hu1 : 1 ≤ ‖u‖ := one_le_norm_modelRawNormal η σ x
  have hv1 : 1 ≤ ‖v‖ := one_le_norm_modelRawNormal η σ y
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu1
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv1
  have hsplit : modelUnitNormal η σ x - modelUnitNormal η σ y =
      ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    change ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v
    simp only [smul_sub, sub_smul]; abel
  rw [hsplit]
  have hterm1 : ‖‖u‖⁻¹ • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu1)
  have hterm2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have heq : ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hu_pos hv_pos), div_mul_eq_mul_div,
      mul_div_mul_right _ _ hv_pos.ne']
    calc |‖v‖ - ‖u‖| / ‖u‖ ≤ |‖v‖ - ‖u‖| := div_le_self (abs_nonneg _) hu1
      _ ≤ ‖v - u‖ := abs_norm_sub_norm_le v u
      _ = ‖u - v‖ := norm_sub_rev v u
  calc ‖‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ :=
        norm_add_le _ _
    _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add hterm1 hterm2
    _ = 2 * ‖u - v‖ := by ring
    _ ≤ 2 * ((M + 1) * ‖x - y‖) := mul_le_mul_of_nonneg_left hraw zero_le_two
    _ = 2 * (M + 1) * ‖x - y‖ := by ring

/-- Elementary Leibniz upper bound on the determinant of a column matrix:
`|det (col w)| ≤ n! * ∏ j, ‖w j‖`. -/
lemma abs_det_of_cols_le_factorial_mul_prod_norm {n : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin n)) :
    |(Matrix.of fun i j ↦ w j i).det| ≤ (n.factorial : ℝ) * ∏ j : Fin n, ‖w j‖ := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin n),
        |Equiv.Perm.sign σ • ∏ j : Fin n, (Matrix.of fun i j ↦ w j i) (σ j) j|
      ≤ ∑ _ : Equiv.Perm (Fin n), ∏ j : Fin n, ‖w j‖ := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul,
          show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
          one_mul, Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
          simpa [Matrix.of_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w j) (σ j)
    _ = (n.factorial : ℝ) * ∏ j : Fin n, ‖w j‖ := by
        simp [Fintype.card_perm, Fintype.card_fin]

/-- Column perturbation bound for determinants of matrices with columns of norm at most `1`:
`|det(u) - det(v)| ≤ n * n! * η` whenever `‖u j - v j‖ ≤ η` for all `j`. -/
theorem abs_det_cols_sub_le {n : ℕ} (u v : Fin n → EuclideanSpace ℝ (Fin n))
    (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (hdiff : ∀ j, ‖u j - v j‖ ≤ η) :
    |(Matrix.of fun i j ↦ u j i).det - (Matrix.of fun i j ↦ v j i).det| ≤
      (n : ℝ) * (n.factorial : ℝ) * η := by
  let mix : ℕ → Fin n → EuclideanSpace ℝ (Fin n) :=
    fun r j ↦ if j.val < r then v j else u j
  let D : ℕ → ℝ := fun r ↦ (Matrix.of fun i j ↦ mix r j i).det
  have hD0 : D 0 = (Matrix.of fun i j ↦ u j i).det := by simp [D, mix]
  have hDn : D n = (Matrix.of fun i j ↦ v j i).det := by
    simp only [D, mix]
    congr 1; ext i j; simp
  have hstep : ∀ r : ℕ, (hr : r < n) → |D r - D (r + 1)| ≤ (n.factorial : ℝ) * η := by
    intro r hr
    let j₀ : Fin n := ⟨r, hr⟩
    let M₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ mix r j i
    have hMr : M₀.updateCol j₀ (fun i ↦ u j₀ i) = M₀ := by
      ext i j
      by_cases h : j = j₀
      · subst h; simp [M₀, mix, j₀]
      · simp [Matrix.updateCol_ne h]
    have hMr1 :
        M₀.updateCol j₀ (fun i ↦ v j₀ i) = Matrix.of fun i j ↦ mix (r + 1) j i := by
      ext i j
      by_cases h : j = j₀
      · subst h; simp [M₀, mix, j₀]
      · have hne : j.val ≠ r := fun heq ↦ h (Fin.ext heq)
        have hiff : j.val < r + 1 ↔ j.val < r := by omega
        simp only [Matrix.updateCol_ne h, M₀, mix, Matrix.of_apply, hiff]
    have hsub_det : D r - D (r + 1) =
        (M₀.updateCol j₀ (fun i ↦ (u j₀ - v j₀) i)).det := by
      dsimp only [D]
      have h1 : (M₀.updateCol j₀ (fun i ↦ u j₀ i)).det = M₀.det := by rw [hMr]
      have h2 : (M₀.updateCol j₀ (fun i ↦ v j₀ i)).det =
          (Matrix.of fun i j ↦ mix (r + 1) j i).det := by rw [hMr1]
      rw [← h1, ← h2]
      have hsub : (fun i ↦ (u j₀ - v j₀) i) =
          (fun i ↦ u j₀ i) + (-1 : ℝ) • (fun i ↦ v j₀ i) := by
        ext i; simp [sub_eq_add_neg]
      rw [hsub, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]; ring
    let w : Fin n → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ if j = j₀ then u j₀ - v j₀ else mix r j
    have hmat_eq : M₀.updateCol j₀ (fun i ↦ (u j₀ - v j₀) i) =
        Matrix.of fun i j ↦ w j i := by
      ext i j
      by_cases h : j = j₀
      · subst h; simp [w]
      · simp only [Matrix.updateCol_ne h, M₀, w, Matrix.of_apply, h, ↓reduceIte]
    rw [hsub_det, hmat_eq]
    refine (abs_det_of_cols_le_factorial_mul_prod_norm w).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hrest : ∏ j ∈ Finset.univ.erase j₀, ‖w j‖ ≤ 1 := by
      calc ∏ j ∈ Finset.univ.erase j₀, ‖w j‖
          ≤ ∏ _ ∈ Finset.univ.erase j₀, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ by
              have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
              simp only [w, hne, ↓reduceIte, mix]
              split_ifs
              · exact hv j
              · exact hu j
        _ = 1 := by simp
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    calc ‖w j₀‖ * ∏ j ∈ Finset.univ.erase j₀, ‖w j‖
        ≤ η * 1 := mul_le_mul (by simpa [w] using hdiff j₀) hrest
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hη
      _ = η := mul_one η
  have htele : ∀ k : ℕ, D 0 - D k = ∑ r ∈ Finset.range k, (D r - D (r + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]; ring
  rw [← hD0, ← hDn, htele n]
  calc |∑ r ∈ Finset.range n, (D r - D (r + 1))|
      ≤ ∑ r ∈ Finset.range n, |D r - D (r + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range n, (n.factorial : ℝ) * η :=
        Finset.sum_le_sum fun r hr ↦ hstep r (Finset.mem_range.mp hr)
    _ = (n : ℝ) * (n.factorial : ℝ) * η := by simp [mul_assoc]

private lemma greedy_orthonormal_select {n : ℕ} {ι : Type*} (S : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin n)) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    {K : ℝ} (hK : 1 ≤ K)
    (hnot_nar : ∀ H : EuclideanSpace ℝ (Fin n), ‖H‖ = 1 →
      ∃ i ∈ S, K⁻¹ < |⟪v i, H⟫|) :
    ∀ m : ℕ, m ≤ n →
      ∃ (β : Fin m → ι) (e : Fin m → EuclideanSpace ℝ (Fin n)),
        (∀ j, β j ∈ S) ∧ Orthonormal ℝ e ∧
        (∀ j : Fin m,
          v (β j) = ∑ l : Fin m, if l ≤ j then ⟪e l, v (β j)⟫ • e l else 0) ∧
        (∀ j : Fin m, (if j.val = 0 then (1 : ℝ) else K⁻¹) ≤ |⟪e j, v (β j)⟫|) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, ?_, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    rw [orthonormal_iff_ite]; intro j; exact j.elim0
  | succ m ih =>
    intro hm1
    obtain ⟨β, e, hβS, he_on, hspan, hdiag⟩ := ih (by omega)
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range e)
    have hfinU : Module.finrank ℝ U < n := by
      have hle : Module.finrank ℝ U ≤ m := by
        have h1 := finrank_span_le_card (R := ℝ) (Set.range e)
        have h2 : (Set.range e).toFinset.card ≤ m := by
          calc (Set.range e).toFinset.card
              = (Finset.univ.image e).card := by congr 1; ext x; simp
            _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
            _ = m := by simp
        exact h1.trans (by simpa [Set.ncard_eq_toFinset_card'] using h2)
      omega
    have hU_ne_top : U ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfinU; omega
    have hUperp_ne_bot : Uᗮ ≠ ⊥ := fun hbot ↦ hU_ne_top (by
      have h1 := Submodule.orthogonal_orthogonal U
      rw [hbot, Submodule.bot_orthogonal_eq_top] at h1; exact h1.symm)
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUperp_ne_bot
    let H : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
    have hH_norm : ‖H‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw_ne),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hH_orth : ∀ j : Fin m, ⟪e j, H⟫ = 0 := fun j ↦ by
      have h1 : ⟪e j, w⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self j)) hw_mem
      simp [H, inner_smul_right, h1]
    obtain ⟨i₀, hi₀S, hi₀_gt⟩ := hnot_nar H hH_norm
    let u : EuclideanSpace ℝ (Fin n) := v i₀ - ∑ j : Fin m, ⟪e j, v i₀⟫ • e j
    have hu_orth : ∀ j : Fin m, ⟪e j, u⟫ = 0 := fun j ↦ by
      simp only [u, inner_sub_right, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single j]
      · rw [(orthonormal_iff_ite.mp he_on) j j]; simp
      · intro b _ hbj
        rw [(orthonormal_iff_ite.mp he_on) j b]; simp [hbj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hu_norm_ge : (if m = 0 then (1 : ℝ) else K⁻¹) ≤ ‖u‖ := by
      split_ifs with hm0
      · subst hm0
        simp only [u, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hv i₀ hi₀S, le_refl]
      · have hinner_eq : ⟪u, H⟫ = ⟪v i₀, H⟫ := by
          simp only [u, inner_sub_left, sum_inner, inner_smul_left]
          have h0 : ∑ j : Fin m, (starRingEnd ℝ) ⟪e j, v i₀⟫ * ⟪e j, H⟫ = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [hH_orth j, mul_zero]
          rw [h0, sub_zero]
        have hle : |⟪v i₀, H⟫| ≤ ‖u‖ := by
          rw [← hinner_eq]
          simpa [hH_norm] using abs_real_inner_le_norm u H
        exact hi₀_gt.le.trans hle
    have hu_pos : 0 < ‖u‖ := by
      have hpos : (0 : ℝ) < if m = 0 then (1 : ℝ) else K⁻¹ := by
        split_ifs
        · exact zero_lt_one
        · exact inv_pos.mpr (by linarith)
      exact lt_of_lt_of_le hpos hu_norm_ge
    let e_new : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    have he_new_norm : ‖e_new‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    have he_new_orth : ∀ j : Fin m, ⟪e j, e_new⟫ = 0 := fun j ↦ by
      simp [e_new, inner_smul_right, hu_orth j]
    have hinner_last : ⟪e_new, v i₀⟫ = ‖u‖ := by
      have hu_v : ⟪u, v i₀⟫ = ⟪u, u⟫ := by
        have h0 : ⟪u, ∑ j : Fin m, ⟪e j, v i₀⟫ • e j⟫ = 0 := by
          rw [inner_sum]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [inner_smul_right, real_inner_comm (e j) u, hu_orth j, mul_zero]
        calc ⟪u, v i₀⟫ = ⟪u, u + ∑ j : Fin m, ⟪e j, v i₀⟫ • e j⟫ := by simp [u]
          _ = ⟪u, u⟫ + ⟪u, ∑ j : Fin m, ⟪e j, v i₀⟫ • e j⟫ :=
              inner_add_right _ _ _
          _ = ⟪u, u⟫ := by rw [h0, add_zero]
      rw [show e_new = ‖u‖⁻¹ • u from rfl, real_inner_smul_left, hu_v,
        real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul]
    let β' : Fin (m + 1) → ι := Fin.snoc β i₀
    let e' : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := Fin.snoc e e_new
    refine ⟨β', e', ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun a ↦ ?_) j
      · simpa [β'] using hi₀S
      · simpa [β'] using hβS a
    · rw [orthonormal_iff_ite]
      intro a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · simp [e', he_new_norm]
      · simp only [e', Fin.snoc_last, Fin.snoc_castSucc,
          (Fin.castSucc_lt_last b').ne', ↓reduceIte]
        rw [real_inner_comm]; exact he_new_orth b'
      · simp only [e', Fin.snoc_last, Fin.snoc_castSucc,
          (Fin.castSucc_lt_last a').ne, ↓reduceIte]
        exact he_new_orth a'
      · simp only [e', Fin.snoc_castSucc, Fin.castSucc_inj]
        exact (orthonormal_iff_ite.mp he_on) a' b'
    · intro j
      refine Fin.lastCases ?_ (fun a ↦ ?_) j
      · simp only [β', e', Fin.snoc_last, Fin.le_last, ↓reduceIte, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, hinner_last]
        have hu_rec : ‖u‖ • e_new = u := by
          rw [show e_new = ‖u‖⁻¹ • u from rfl, smul_smul,
            mul_inv_cancel₀ hu_pos.ne', one_smul]
        rw [hu_rec]; simp [u]
      · simp only [β', e', Fin.snoc_castSucc, Fin.sum_univ_castSucc,
          not_le.mpr (Fin.castSucc_lt_last a), ↓reduceIte, add_zero, Fin.castSucc_le_castSucc_iff]
        exact hspan a
    · intro j
      refine Fin.lastCases ?_ (fun a ↦ ?_) j
      · simp only [β', e', Fin.snoc_last, Fin.val_last, hinner_last, abs_of_pos hu_pos]
        exact hu_norm_ge
      · simpa [β', e'] using hdiag a

/-- **Broad–narrow dichotomy** for unit vectors in `ℝ^n`: given a finite set `S` of unit vectors
and `K ≥ 1`, either all vectors lie in a `K⁻¹`-neighborhood of a hyperplane
(`|⟪v i, H⟫| ≤ K⁻¹` for some unit `H`), or there is an `n`-tuple `β : Fin n → ι` in `S`
whose column determinant satisfies `|det (v ∘ β)| ≥ K ^ (-(n - 1))`. -/
theorem exists_narrow_hyperplane_or_broad_tuple {n : ℕ} {ι : Type*} (S : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin n)) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    {K : ℝ} (hK : 1 ≤ K) :
    (∃ H : EuclideanSpace ℝ (Fin n), ‖H‖ = 1 ∧ ∀ i ∈ S, |⟪v i, H⟫| ≤ K⁻¹) ∨
    (∃ β : Fin n → ι, (∀ j, β j ∈ S) ∧
      K ^ (-((n - 1 : ℕ) : ℝ)) ≤
        |Matrix.det (Matrix.of fun i j : Fin n ↦ v (β j) i)|) := by
  by_cases hnar :
      ∃ H : EuclideanSpace ℝ (Fin n), ‖H‖ = 1 ∧ ∀ i ∈ S, |⟪v i, H⟫| ≤ K⁻¹
  · exact Or.inl hnar
  · right
    push Not at hnar
    obtain ⟨β, e, hβS, he_on, hspan, hdiag⟩ :=
      greedy_orthonormal_select S v hv hK hnar n le_rfl
    refine ⟨β, hβS, ?_⟩
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i l ↦ e l i
    let R : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun l j ↦ if l ≤ j then ⟪e l, v (β j)⟫ else 0
    have hM_eq : (Matrix.of fun i j : Fin n ↦ v (β j) i) = Q * R := by
      ext i j
      rw [Matrix.of_apply, Matrix.mul_apply, hspan j]
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Q, R, Matrix.of_apply]
      split_ifs
      · simp [mul_comm]
      · simp
    have hQTQ : Q.transpose * Q = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner : ⟪e a, e b⟫ = ∑ i : Fin n, Q.transpose a i * Q i b := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Q, RCLike.inner_apply, mul_comm]
      rw [← hinner]
      exact (orthonormal_iff_ite.mp he_on) a b
    have hQdet_abs : |Q.det| = 1 := by
      have hsq : Q.det ^ 2 = 1 := by
        calc Q.det ^ 2 = Q.transpose.det * Q.det := by rw [Matrix.det_transpose, sq]
          _ = (Q.transpose * Q).det := (Matrix.det_mul _ _).symm
          _ = (1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [hQTQ]
          _ = 1 := Matrix.det_one
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg Q.det]
    have hR_tri : R.IsUpperTriangular := fun l j hlj ↦ by
      simp [R, not_le.mpr (show j < l from hlj)]
    have hRdet : R.det = ∏ j : Fin n, ⟪e j, v (β j)⟫ := by
      rw [Matrix.det_of_isUpperTriangular hR_tri]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [R]
    rw [hM_eq, Matrix.det_mul, abs_mul, hQdet_abs, one_mul, hRdet, Finset.abs_prod]
    have hprod_ge : ∏ j : Fin n, (if j.val = 0 then (1 : ℝ) else K⁻¹) ≤
        ∏ j : Fin n, |⟪e j, v (β j)⟫| :=
      Finset.prod_le_prod₀ (fun j _ ↦ by split_ifs <;> positivity) fun j _ ↦ hdiag j
    refine le_trans ?_ hprod_ge
    cases n with
    | zero => simp
    | succ m =>
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, one_mul, Fin.val_succ, Nat.succ_ne_zero,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      rw [Real.rpow_neg (by linarith), Real.rpow_natCast, inv_pow]

end BroadNarrowGeometry

end MeasureTheory
