/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HeisenbergHeat.HeatKernelPositivity
public import PaperLib.Analysis.HeisenbergHeat.HeatKernelSemigroup

/-!
# Unconditional Two-Sided Gaussian–Korányi Bounds and Heat-Semigroup Bridge

This module combines `HeatKernelSemigroup` (nonnegativity and semigroup convolution of the
Gaveau–Hulanicki kernel `HeisenbergGroupN.heisenbergHeatKernel`) with `HeatKernelPositivity`
(Carnot–Carathéodory horizontal ball-chaining) to export the unconditional strict positivity,
two-sided Gaussian–Korányi bounds, and `MeasureTheory.HasGaussianKernelUpperBound` instance for
`HeisenbergGroupN n` ($n \ge 1$).

## Main declarations

- `HeisenbergGroupN.exists_heisenbergHeatKernel_lower_bound`
- `HeisenbergGroupN.heisenbergHeatKernel_pos`
- `HeisenbergGroupN.exists_heisenbergHeatKernel_two_sided_bounds`
- `HeisenbergGroupN.exists_heisenbergHeatKernel_two_sided_rpow_bounds`
- `HeisenbergGroupN.exists_hasGaussianKernelUpperBound`
-/

@[expose] public section

open MeasureTheory

namespace HeisenbergGroupN

/-- Unconditional **Gaussian–Korányi lower bound** for the Gaveau–Hulanicki heat kernel on
`HeisenbergGroupN n` ($n \ge 1$): there exist $c, C > 0$ such that
$$c\, t^{-(n + 1)} \exp\!\left(-\frac{C |\eta|_{\mathbf{H}_n}^2}{t}\right) \le h_t(\eta)$$
for all $t > 0$ and $\eta \in \mathbf{H}_n$. -/
theorem exists_heisenbergHeatKernel_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n,
        c * t ^ (-(n + 1 : ℤ)) * Real.exp (-C * koranyiNorm η ^ 2 / t) ≤
          heisenbergHeatKernel n t η :=
  exists_heisenbergHeatKernel_lower_bound_of_conv hn
    (fun {_} _ η ↦ heisenbergHeatKernel_nonneg hn _ η)
    (fun {_ _} hs ht η ↦ heisenbergHeatKernel_conv hn hs ht η)

/-- Unconditional **strict positivity** of the Gaveau–Hulanicki heat kernel on
$(0, \infty) \times \mathbf{H}_n$ ($n \ge 1$). -/
theorem heisenbergHeatKernel_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) : 0 < heisenbergHeatKernel n t η :=
  heisenbergHeatKernel_pos_of_conv hn
    (fun {_} _ η ↦ heisenbergHeatKernel_nonneg hn _ η)
    (fun {_ _} hs ht η ↦ heisenbergHeatKernel_conv hn hs ht η) ht η

/-- Unconditional **two-sided Gaussian–Korányi bounds** (`t ^ (-(n + 1 : ℤ))` form) for the
Gaveau–Hulanicki heat kernel on $(0, \infty) \times \mathbf{H}_n$ ($n \ge 1$). -/
theorem exists_heisenbergHeatKernel_two_sided_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n,
        c * t ^ (-(n + 1 : ℤ)) * Real.exp (-C * koranyiNorm η ^ 2 / t) ≤
          heisenbergHeatKernel n t η ∧
        heisenbergHeatKernel n t η ≤
          C * t ^ (-(n + 1 : ℤ)) * Real.exp (-c * koranyiNorm η ^ 2 / t) :=
  exists_heisenbergHeatKernel_two_sided_bounds_of_conv hn
    (fun {_} _ η ↦ heisenbergHeatKernel_nonneg hn _ η)
    (fun {_ _} hs ht η ↦ heisenbergHeatKernel_conv hn hs ht η)

/-- Unconditional **two-sided Gaussian–Korányi bounds** (`t ^ (-homDim n / 2)` form) for the
Gaveau–Hulanicki heat kernel on $(0, \infty) \times \mathbf{H}_n$ ($n \ge 1$). -/
theorem exists_heisenbergHeatKernel_two_sided_rpow_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n,
        c * t ^ (-homDim n / 2) * Real.exp (-C * koranyiNorm η ^ 2 / t) ≤
          heisenbergHeatKernel n t η ∧
        heisenbergHeatKernel n t η ≤
          C * t ^ (-homDim n / 2) * Real.exp (-c * koranyiNorm η ^ 2 / t) :=
  exists_heisenbergHeatKernel_two_sided_rpow_bounds_of_conv hn
    (fun {_} _ η ↦ heisenbergHeatKernel_nonneg hn _ η)
    (fun {_ _} hs ht η ↦ heisenbergHeatKernel_conv hn hs ht η)

/-- Unconditional **`MeasureTheory.HasGaussianKernelUpperBound`** for the right-convolution
Gaveau–Hulanicki heat kernel `(t, η, ζ) ↦ heisenbergHeatKernel n t (ζ⁻¹ * η)` on
`HeisenbergGroupN n` ($n \ge 1$) with homogeneous dimension `homDim n = 2 * n + 2` and exact
unit mass `M₁ = 1`. -/
theorem exists_hasGaussianKernelUpperBound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_K c_K : ℝ,
      MeasureTheory.HasGaussianKernelUpperBound (homDim n) 1 C_K c_K volume
        (fun t η ζ ↦ heisenbergHeatKernel n t (ζ⁻¹ * η)) :=
  exists_hasGaussianKernelUpperBound_of_nonneg hn
    (fun {t} _ η ↦ heisenbergHeatKernel_nonneg hn t η)

end HeisenbergGroupN
