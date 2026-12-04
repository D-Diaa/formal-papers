module

public import PaperLib.Analysis.Fourier.OrthogonalSeries.Basic
public import PaperLib.Analysis.Fourier.OrthogonalSeries.Cesaro

/-!
# Cesàro Means of General Orthogonal Series on the Unit Interval

This module defines the order-$\alpha$ Cesàro means $\sigma_n^\alpha(x, f)$ of the Fourier series of
$f : [0, 1] \to \mathbb{R}$ with respect to a general system $\varphi : \mathbb{N} \to [0, 1] \to
\mathbb{R}$ on `(unitInterval, volume)` and establishes their algebraic, linearity, $L^2$
regularity, and almost-everywhere congruence properties.

## Main declarations

* `PaperLib.MeasureTheory.orthCesaroMean`: the order-$\alpha$ Cesàro mean
  $\sum_{k = 0}^{n - 1} D_{n, k}^\alpha C_k(f) \varphi_k(x)$, where
  $D_{n, k}^\alpha = A_{n - k}^\alpha / A_n^\alpha$.
* `PaperLib.MeasureTheory.orthCesaroMean_zero`, `PaperLib.MeasureTheory.orthCesaroMean_zero_fun`,
  `PaperLib.MeasureTheory.orthCesaroMean_zero_order`, `PaperLib.MeasureTheory.orthCesaroMean_neg`,
  `PaperLib.MeasureTheory.orthCesaroMean_const_mul`, `PaperLib.MeasureTheory.orthCesaroMean_smul`,
  `PaperLib.MeasureTheory.orthCesaroMean_add`, `PaperLib.MeasureTheory.orthCesaroMean_sub`,
  `PaperLib.MeasureTheory.orthCesaroMean_congr_ae`: algebraic and linearity calculus of Cesàro
  means.
* `PaperLib.unitInterval.IsOrthonormalSystem.memLp_orthCesaroMean`,
  `PaperLib.unitInterval.IsOrthonormalSystem.integrable_orthCesaroMean`: $L^2$ and $L^1$ regularity
  of Cesàro means.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLib.MeasureTheory

/-- The order-$\alpha$ Cesàro mean $\sigma_n^\alpha(x, f) =
\sum_{k = 0}^{n - 1} D_{n, k}^\alpha C_k(f) \varphi_k(x)$ of a function $f : [0, 1] \to \mathbb{R}$
with respect to a family $\varphi : \mathbb{N} \to [0, 1] \to \mathbb{R}$ on `unitInterval`. -/
noncomputable def orthCesaroMean (φ : ℕ → unitInterval → ℝ) (α : ℝ) (f : unitInterval → ℝ)
    (n : ℕ) (x : unitInterval) : ℝ :=
  ∑ k ∈ Finset.range n, Real.cesaroWeight α n k * orthFourierCoeff φ f k * φ k x

theorem orthCesaroMean_def (φ : ℕ → unitInterval → ℝ) (α : ℝ) (f : unitInterval → ℝ)
    (n : ℕ) (x : unitInterval) :
    orthCesaroMean φ α f n x =
      ∑ k ∈ Finset.range n, Real.cesaroWeight α n k * orthFourierCoeff φ f k * φ k x := by
  rfl

@[simp, grind =]
theorem orthCesaroMean_zero (φ : ℕ → unitInterval → ℝ) (α : ℝ) (f : unitInterval → ℝ)
    (x : unitInterval) :
    orthCesaroMean φ α f 0 x = 0 := by
  simp [orthCesaroMean]

@[simp, grind =]
theorem orthCesaroMean_zero_fun (φ : ℕ → unitInterval → ℝ) (α : ℝ) (n : ℕ) (x : unitInterval) :
    orthCesaroMean φ α 0 n x = 0 := by
  simp [orthCesaroMean]

/-- At order $\alpha = 0$, the Cesàro mean coincides with the ordinary partial sum. -/
@[simp, grind =]
theorem orthCesaroMean_zero_order (φ : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ)
    (n : ℕ) (x : unitInterval) :
    orthCesaroMean φ 0 f n x = orthPartialSum φ f n x := by
  simp [orthCesaroMean, orthPartialSum_def]

@[simp, grind =]
theorem orthCesaroMean_neg (φ : ℕ → unitInterval → ℝ) (α : ℝ) (f : unitInterval → ℝ)
    (n : ℕ) (x : unitInterval) :
    orthCesaroMean φ α (-f) n x = -orthCesaroMean φ α f n x := by
  simp [orthCesaroMean, Finset.sum_neg_distrib]

@[simp]
theorem orthCesaroMean_const_mul (φ : ℕ → unitInterval → ℝ) (α c : ℝ) (f : unitInterval → ℝ)
    (n : ℕ) (x : unitInterval) :
    orthCesaroMean φ α (fun y ↦ c * f y) n x = c * orthCesaroMean φ α f n x := by
  simp only [orthCesaroMean, orthFourierCoeff_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

@[simp, grind =]
theorem orthCesaroMean_smul (φ : ℕ → unitInterval → ℝ) (α c : ℝ) (f : unitInterval → ℝ)
    (n : ℕ) (x : unitInterval) :
    orthCesaroMean φ α (c • f) n x = c * orthCesaroMean φ α f n x :=
  orthCesaroMean_const_mul φ α c f n x

/-- Additivity of the order-$\alpha$ Cesàro mean for integrable Fourier integrands. -/
theorem orthCesaroMean_add {φ : ℕ → unitInterval → ℝ} {α : ℝ} {f g : unitInterval → ℝ} {n : ℕ}
    (hf : ∀ k < n, Integrable (fun y ↦ f y * φ k y) (volume : Measure unitInterval))
    (hg : ∀ k < n, Integrable (fun y ↦ g y * φ k y) (volume : Measure unitInterval))
    (x : unitInterval) :
    orthCesaroMean φ α (f + g) n x =
      orthCesaroMean φ α f n x + orthCesaroMean φ α g n x := by
  simp only [orthCesaroMean, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [orthFourierCoeff_add (hf k hk) (hg k hk)]
  ring

/-- Subtractivity of the order-$\alpha$ Cesàro mean for integrable Fourier integrands. -/
theorem orthCesaroMean_sub {φ : ℕ → unitInterval → ℝ} {α : ℝ} {f g : unitInterval → ℝ} {n : ℕ}
    (hf : ∀ k < n, Integrable (fun y ↦ f y * φ k y) (volume : Measure unitInterval))
    (hg : ∀ k < n, Integrable (fun y ↦ g y * φ k y) (volume : Measure unitInterval))
    (x : unitInterval) :
    orthCesaroMean φ α (f - g) n x =
      orthCesaroMean φ α f n x - orthCesaroMean φ α g n x := by
  simp only [orthCesaroMean, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [orthFourierCoeff_sub (hf k hk) (hg k hk)]
  ring

/-- Almost-everywhere equal functions have identical Cesàro means everywhere. -/
theorem orthCesaroMean_congr_ae {φ : ℕ → unitInterval → ℝ} {f g : unitInterval → ℝ}
    (hfg : f =ᵐ[volume] g) (α : ℝ) (n : ℕ) (x : unitInterval) :
    orthCesaroMean φ α f n x = orthCesaroMean φ α g n x := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [orthFourierCoeff_congr_ae hfg k]

/-- Evaluating the Cesàro mean against basis coefficients $c_k = \langle u, \varphi_k \rangle$
agrees with the finite weighted sum when $\langle u, \varphi_k \rangle = c_k$ for all $k < n$. -/
theorem orthCesaroMean_eq_sum_of_orthFourierCoeff_eq {φ : ℕ → unitInterval → ℝ} {α : ℝ}
    {u : unitInterval → ℝ} {c : ℕ → ℝ} {n : ℕ}
    (hc : ∀ k < n, orthFourierCoeff φ u k = c k) (x : unitInterval) :
    orthCesaroMean φ α u n x =
      ∑ k ∈ Finset.range n, Real.cesaroWeight α n k * c k * φ k x := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hc k (Finset.mem_range.mp hk)]

end PaperLib.MeasureTheory

namespace PaperLib.unitInterval

open PaperLib.MeasureTheory

/-- Every order-$\alpha$ Cesàro mean with respect to an orthonormal system belongs to
$L^2([0, 1])$. -/
theorem IsOrthonormalSystem.memLp_orthCesaroMean {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (α : ℝ) (f : unitInterval → ℝ) (n : ℕ) :
    MemLp (orthCesaroMean φ α f n) 2 (volume : Measure unitInterval) := by
  suffices h : ∀ s : Finset ℕ,
      MemLp (fun x ↦ ∑ k ∈ s, Real.cesaroWeight α n k * orthFourierCoeff φ f k * φ k x) 2
        (volume : Measure unitInterval) from h (Finset.range n)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    have hEq : (fun x ↦ ∑ j ∈ insert k s,
          Real.cesaroWeight α n j * orthFourierCoeff φ f j * φ j x) =
        (fun x ↦ (Real.cesaroWeight α n k * orthFourierCoeff φ f k) * φ k x) +
          (fun x ↦ ∑ j ∈ s, Real.cesaroWeight α n j * orthFourierCoeff φ f j * φ j x) := by
      ext x
      simp [Finset.sum_insert hks]
    rw [hEq]
    exact ((hφ.memLp k).const_mul _).add ih

/-- Every order-$\alpha$ Cesàro mean with respect to an orthonormal system is integrable on
$[0, 1]$. -/
theorem IsOrthonormalSystem.integrable_orthCesaroMean {φ : ℕ → unitInterval → ℝ}
    (hφ : IsOrthonormalSystem φ) (α : ℝ) (f : unitInterval → ℝ) (n : ℕ) :
    Integrable (orthCesaroMean φ α f n) (volume : Measure unitInterval) :=
  (hφ.memLp_orthCesaroMean α f n).integrable one_le_two

end PaperLib.unitInterval
