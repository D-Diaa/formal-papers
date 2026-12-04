module

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Ultra-Bee Anti-Dissipative Finite-Volume Scheme

Formalization of the Ultra-Bee (`UB`) anti-dissipative finite-volume scheme
(Després–Lagoutière 2001; Bokanowski–Zidani 2007) on uniform one-dimensional grids `ℤ → ℝ`:

1. **Positive- and negative-CFL Ultra-Bee numerical fluxes**: lower/upper limiter bounds
   `ubLowerPos`, `ubUpperPos`, `ubLowerNeg`, `ubUpperNeg`, clamped interface fluxes `ubFluxPos`
   (at $x_{j+1/2}$ for $\nu \ge 0$) and `ubFluxNeg` (at $x_{j-1/2}$ for $\nu < 0$), exact
   spatial reflection duality `ubFluxNeg_eq_ubFluxPos_reflect`, and the Després–Lagoutière flux
   limiter bridge `ubFluxLimiter`.
2. **Flux consistency and local/global $L^\infty$-stability**: proof that for all $|\nu| \le 1$,
   each interface flux lies in the closed interval between its two adjacent cell averages
   (`ubFluxPos_mem_Icc_adj`, `ubFluxNeg_mem_Icc_adj`), and both the scalar advection step
   `ubAdvectStep` and the two-speed Hamilton–Jacobi step `ubHJStep` preserve adjacent cell
   min-max intervals (`ubAdvectStep_mem_Icc`, `ubHJStep_mem_Icc`) and uniform $L^\infty$ bounds
   (`abs_ubAdvectStep_le`).
3. **Harten incremental form and unconditional TVD**: explicit nonnegative backward/forward
   incremental coefficients (`ubAdvectStep_eq_hartenIncremental_pos`,
   `ubAdvectStep_eq_hartenIncremental_neg`) yielding summability
   (`hasBoundedDiscreteTV_ubAdvectStep`) and total variation diminution
   (`discreteTotalVariation_ubAdvectStep_le`) via
   `discreteTotalVariation_le_of_hartenIncremental`.
4. **Exact step-function transport and CFL sharpness**: concrete witness of exact propagation of a
   discrete step function at $\nu = 1/2$ (`ubAdvectStep_unitStep_half_exact`) and a CFL $> 1$
   instability counterexample (`not_ubAdvectStep_mem_Icc_of_two`).

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `ubLowerPos`, `ubUpperPos`, `ubFluxPos`, `ubLowerNeg`,
  `ubUpperNeg`, `ubFluxNeg`, `ubAdvectStep`, `ubHJStep`, `ubFluxLimiter`,
  `ubLowerPos_le_self`, `self_le_ubUpperPos`, `ubLowerPos_le_ubUpperPos`,
  `ubFluxPos_mem_Icc_bounds`, `ubFluxPos_mem_Icc_adj`, `ubFluxPos_const`,
  `ubFluxNeg_eq_ubFluxPos_reflect`, `ubFluxNeg_mem_Icc_adj`, `ubFluxNeg_const`,
  `ubAdvectStep_eq_reflect`, `ubAdvectStep_const`, `ubAdvectStep_mem_Icc`,
  `ubAdvectStep_mem_Icc_global`, `abs_ubAdvectStep_le`, `ubHJStep_mem_Icc`,
  `ubAdvectStep_eq_hartenIncremental_pos`, `ubAdvectStep_eq_hartenIncremental_neg`,
  `hasBoundedDiscreteTV_ubAdvectStep`, `discreteTotalVariation_ubAdvectStep_le`,
  `ubFluxLimiter_eq_ubFluxPos`, `ubAdvectStep_unitStep_half_exact`,
  `not_ubAdvectStep_mem_Icc_of_two`.
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Ultra-Bee Limiter Bounds, Fluxes, and Updates -/

section Definitions

/-- Lower Ultra-Bee flux bound
$b_j^+(\nu) = \max(u_j, u_{j-1}) + \nu^{-1}(u_j - \max(u_j, u_{j-1}))$ at $x_{j+1/2}$. -/
noncomputable def ubLowerPos (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  max (u j) (u (j - 1)) + ν⁻¹ * (u j - max (u j) (u (j - 1)))

lemma ubLowerPos_def (ν : ℝ) (u : ℤ → ℝ) :
    ubLowerPos ν u =
      fun j ↦ max (u j) (u (j - 1)) + ν⁻¹ * (u j - max (u j) (u (j - 1))) := by rfl

@[simp, grind =] lemma ubLowerPos_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubLowerPos ν u j = max (u j) (u (j - 1)) + ν⁻¹ * (u j - max (u j) (u (j - 1))) := by rfl

/-- Upper Ultra-Bee flux bound
$B_j^+(\nu) = \min(u_j, u_{j-1}) + \nu^{-1}(u_j - \min(u_j, u_{j-1}))$ at $x_{j+1/2}$. -/
noncomputable def ubUpperPos (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (u j) (u (j - 1)) + ν⁻¹ * (u j - min (u j) (u (j - 1)))

lemma ubUpperPos_def (ν : ℝ) (u : ℤ → ℝ) :
    ubUpperPos ν u =
      fun j ↦ min (u j) (u (j - 1)) + ν⁻¹ * (u j - min (u j) (u (j - 1))) := by rfl

@[simp, grind =] lemma ubUpperPos_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubUpperPos ν u j = min (u j) (u (j - 1)) + ν⁻¹ * (u j - min (u j) (u (j - 1))) := by rfl

/-- Positive-CFL Ultra-Bee numerical flux $u^{L}_{j+1/2}(\nu)$ at interface $x_{j+1/2}$ for
$\nu \ge 0$. -/
noncomputable def ubFluxPos (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  if 0 < ν then min (max (u (j + 1)) (ubLowerPos ν u j)) (ubUpperPos ν u j)
  else if u j ≠ u (j - 1) then u (j + 1) else u j

lemma ubFluxPos_def (ν : ℝ) (u : ℤ → ℝ) :
    ubFluxPos ν u = fun j ↦
      if 0 < ν then min (max (u (j + 1)) (ubLowerPos ν u j)) (ubUpperPos ν u j)
      else if u j ≠ u (j - 1) then u (j + 1) else u j := by rfl

@[simp, grind =] lemma ubFluxPos_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubFluxPos ν u j =
      if 0 < ν then min (max (u (j + 1)) (ubLowerPos ν u j)) (ubUpperPos ν u j)
      else if u j ≠ u (j - 1) then u (j + 1) else u j := by rfl

/-- Lower Ultra-Bee flux bound
$b_j^-(\nu) = \max(u_j, u_{j+1}) + (-\nu)^{-1}(u_j - \max(u_j, u_{j+1}))$ at $x_{j-1/2}$. -/
noncomputable def ubLowerNeg (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  max (u j) (u (j + 1)) + (-ν)⁻¹ * (u j - max (u j) (u (j + 1)))

lemma ubLowerNeg_def (ν : ℝ) (u : ℤ → ℝ) :
    ubLowerNeg ν u =
      fun j ↦ max (u j) (u (j + 1)) + (-ν)⁻¹ * (u j - max (u j) (u (j + 1))) := by rfl

@[simp, grind =] lemma ubLowerNeg_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubLowerNeg ν u j = max (u j) (u (j + 1)) + (-ν)⁻¹ * (u j - max (u j) (u (j + 1))) := by rfl

/-- Upper Ultra-Bee flux bound
$B_j^-(\nu) = \min(u_j, u_{j+1}) + (-\nu)^{-1}(u_j - \min(u_j, u_{j+1}))$ at $x_{j-1/2}$. -/
noncomputable def ubUpperNeg (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (u j) (u (j + 1)) + (-ν)⁻¹ * (u j - min (u j) (u (j + 1)))

lemma ubUpperNeg_def (ν : ℝ) (u : ℤ → ℝ) :
    ubUpperNeg ν u =
      fun j ↦ min (u j) (u (j + 1)) + (-ν)⁻¹ * (u j - min (u j) (u (j + 1))) := by rfl

@[simp, grind =] lemma ubUpperNeg_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubUpperNeg ν u j = min (u j) (u (j + 1)) + (-ν)⁻¹ * (u j - min (u j) (u (j + 1))) := by rfl

/-- Negative-CFL Ultra-Bee numerical flux $u^{R}_{j-1/2}(\nu)$ at interface $x_{j-1/2}$ for
$\nu < 0$ (and $\nu = 0$). -/
noncomputable def ubFluxNeg (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  if ν < 0 then min (max (u (j - 1)) (ubLowerNeg ν u j)) (ubUpperNeg ν u j)
  else if u j ≠ u (j + 1) then u (j - 1) else u j

lemma ubFluxNeg_def (ν : ℝ) (u : ℤ → ℝ) :
    ubFluxNeg ν u = fun j ↦
      if ν < 0 then min (max (u (j - 1)) (ubLowerNeg ν u j)) (ubUpperNeg ν u j)
      else if u j ≠ u (j + 1) then u (j - 1) else u j := by rfl

@[simp, grind =] lemma ubFluxNeg_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubFluxNeg ν u j =
      if ν < 0 then min (max (u (j - 1)) (ubLowerNeg ν u j)) (ubUpperNeg ν u j)
      else if u j ≠ u (j + 1) then u (j - 1) else u j := by rfl

/-- One-step Ultra-Bee finite-volume update for linear advection at signed Courant number `ν`. -/
noncomputable def ubAdvectStep (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ ν then u j - ν * (ubFluxPos ν u j - ubFluxPos ν u (j - 1))
  else u j - ν * (ubFluxNeg ν u (j + 1) - ubFluxNeg ν u j)

lemma ubAdvectStep_def (ν : ℝ) (u : ℤ → ℝ) :
    ubAdvectStep ν u = fun j ↦
      if 0 ≤ ν then u j - ν * (ubFluxPos ν u j - ubFluxPos ν u (j - 1))
      else u j - ν * (ubFluxNeg ν u (j + 1) - ubFluxNeg ν u j) := by rfl

@[simp, grind =] lemma ubAdvectStep_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubAdvectStep ν u j =
      if 0 ≤ ν then u j - ν * (ubFluxPos ν u j - ubFluxPos ν u (j - 1))
      else u j - ν * (ubFluxNeg ν u (j + 1) - ubFluxNeg ν u j) := by rfl

/-- One-step Ultra-Bee update for the two-speed Hamilton–Jacobi equation
$u_t + \max(f_m u_x, f_M u_x) = 0$ with cell Courant numbers `νm j` and `νM j`. -/
noncomputable def ubHJStep (νm νM : ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (ubAdvectStep (νm j) u j) (ubAdvectStep (νM j) u j)

lemma ubHJStep_def (νm νM : ℤ → ℝ) (u : ℤ → ℝ) :
    ubHJStep νm νM u =
      fun j ↦ min (ubAdvectStep (νm j) u j) (ubAdvectStep (νM j) u j) := by rfl

@[simp, grind =] lemma ubHJStep_apply (νm νM : ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubHJStep νm νM u j = min (ubAdvectStep (νm j) u j) (ubAdvectStep (νM j) u j) := by rfl

/-- Després–Lagoutière flux-limiter form of the positive-CFL Ultra-Bee interface flux
$u_{j+1/2} = u_j + \frac{1-\nu}{2}\phi_j (u_{j+1}-u_j)$ for $\nu \in (0, 1)$. -/
noncomputable def ubFluxLimiter (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  let r := (u j - u (j - 1)) / (u (j + 1) - u j)
  let φ := if u (j + 1) ≠ u j ∧ ν ≠ 1 then max 0 (min (2 * r / ν) (2 / (1 - ν))) else 0
  u j + ((1 - ν) / 2) * φ * (u (j + 1) - u j)

lemma ubFluxLimiter_def (ν : ℝ) (u : ℤ → ℝ) :
    ubFluxLimiter ν u = fun j ↦
      let r := (u j - u (j - 1)) / (u (j + 1) - u j)
      let φ := if u (j + 1) ≠ u j ∧ ν ≠ 1 then max 0 (min (2 * r / ν) (2 / (1 - ν))) else 0
      u j + ((1 - ν) / 2) * φ * (u (j + 1) - u j) := by rfl

@[simp, grind =] lemma ubFluxLimiter_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubFluxLimiter ν u j =
      let r := (u j - u (j - 1)) / (u (j + 1) - u j)
      let φ := if u (j + 1) ≠ u j ∧ ν ≠ 1 then max 0 (min (2 * r / ν) (2 / (1 - ν))) else 0
      u j + ((1 - ν) / 2) * φ * (u (j + 1) - u j) := by rfl

end Definitions

/-! ### 2. Spatial Reflection Duality and Flux Bounds -/

section ReflectionAndFluxBounds

private lemma ubLowerPos_reflect (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubLowerPos (-ν) (fun k ↦ u (-k)) (-j) = ubLowerNeg ν u j := by
  simp only [ubLowerPos_apply, ubLowerNeg_apply, show -j - 1 = -(j + 1) by omega, neg_neg]

private lemma ubUpperPos_reflect (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubUpperPos (-ν) (fun k ↦ u (-k)) (-j) = ubUpperNeg ν u j := by
  simp only [ubUpperPos_apply, ubUpperNeg_apply, show -j - 1 = -(j + 1) by omega, neg_neg]

/-- Spatial reflection duality between negative- and positive-CFL Ultra-Bee fluxes:
`ubFluxNeg ν u j = ubFluxPos (-ν) (fun k ↦ u (-k)) (-j)`. -/
theorem ubFluxNeg_eq_ubFluxPos_reflect (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ubFluxNeg ν u j = ubFluxPos (-ν) (fun k ↦ u (-k)) (-j) := by
  simp only [ubFluxNeg_apply, ubFluxPos_apply, ubLowerPos_reflect, ubUpperPos_reflect,
    show -j + 1 = -(j - 1) by omega, show -j - 1 = -(j + 1) by omega, neg_neg, Left.neg_pos_iff]

/-- Spatial reflection duality for the Ultra-Bee advection step when `ν < 0`:
`ubAdvectStep ν u j = ubAdvectStep (-ν) (fun k ↦ u (-k)) (-j)`. -/
theorem ubAdvectStep_eq_reflect {ν : ℝ} (hν : ν < 0) (u : ℤ → ℝ) (j : ℤ) :
    ubAdvectStep ν u j = ubAdvectStep (-ν) (fun k ↦ u (-k)) (-j) := by
  have h1 : ¬ 0 ≤ ν := not_le.mpr hν
  have h2 : 0 ≤ -ν := (neg_pos.mpr hν).le
  simp only [ubAdvectStep_apply, h1, h2, ↓reduceIte, ubFluxNeg_eq_ubFluxPos_reflect,
    show -(j + 1) = -j - 1 by omega, neg_neg]
  ring

/-- For `0 < ν ≤ 1`, the lower Ultra-Bee flux bound satisfies `ubLowerPos ν u j ≤ u j`. -/
theorem ubLowerPos_le_self {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (u : ℤ → ℝ) (j : ℤ) :
    ubLowerPos ν u j ≤ u j := by
  rw [ubLowerPos_apply]
  have hinv : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν1
  have hle : u j - max (u j) (u (j - 1)) ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
  have hmul : ν⁻¹ * (u j - max (u j) (u (j - 1))) ≤ 1 * (u j - max (u j) (u (j - 1))) :=
    mul_le_mul_of_nonpos_right hinv hle
  linarith

/-- For `0 < ν ≤ 1`, the upper Ultra-Bee flux bound satisfies `u j ≤ ubUpperPos ν u j`. -/
theorem self_le_ubUpperPos {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (u : ℤ → ℝ) (j : ℤ) :
    u j ≤ ubUpperPos ν u j := by
  rw [ubUpperPos_apply]
  have hinv : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν1
  have hge : 0 ≤ u j - min (u j) (u (j - 1)) := sub_nonneg.mpr (min_le_left _ _)
  have hmul : 1 * (u j - min (u j) (u (j - 1))) ≤ ν⁻¹ * (u j - min (u j) (u (j - 1))) :=
    mul_le_mul_of_nonneg_right hinv hge
  linarith

/-- Ordering of the positive-CFL Ultra-Bee flux bounds for `0 < ν ≤ 1`:
`ubLowerPos ν u j ≤ ubUpperPos ν u j`. -/
theorem ubLowerPos_le_ubUpperPos {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (u : ℤ → ℝ) (j : ℤ) :
    ubLowerPos ν u j ≤ ubUpperPos ν u j :=
  (ubLowerPos_le_self hν0 hν1 u j).trans (self_le_ubUpperPos hν0 hν1 u j)

/-- For `0 < ν ≤ 1`, the positive-CFL flux `ubFluxPos ν u j` lies in
`Set.Icc (ubLowerPos ν u j) (ubUpperPos ν u j)`. -/
theorem ubFluxPos_mem_Icc_bounds {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (u : ℤ → ℝ) (j : ℤ) :
    ubFluxPos ν u j ∈ Set.Icc (ubLowerPos ν u j) (ubUpperPos ν u j) := by
  simp only [ubFluxPos_apply, hν0, ↓reduceIte]
  have hle := ubLowerPos_le_ubUpperPos hν0 hν1 u j
  exact ⟨le_min (le_max_right _ _) hle, min_le_right _ _⟩

/-- **Flux-interval consistency (`ubFluxPos`)**: for all `0 ≤ ν ≤ 1`, `ubFluxPos ν u j` lies in
`Set.Icc (min (u j) (u (j + 1))) (max (u j) (u (j + 1)))`. -/
theorem ubFluxPos_mem_Icc_adj {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (u : ℤ → ℝ) (j : ℤ) :
    ubFluxPos ν u j ∈ Set.Icc (min (u j) (u (j + 1))) (max (u j) (u (j + 1))) := by
  rcases eq_or_lt_of_le hν0 with rfl | hpos
  · simp only [ubFluxPos_apply, lt_irrefl (0 : ℝ), ↓reduceIte]
    split_ifs
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · simp only [ubFluxPos_apply, hpos, ↓reduceIte]
    have hlo : ubLowerPos ν u j ≤ u j := ubLowerPos_le_self hpos hν1 u j
    have bhi : u j ≤ ubUpperPos ν u j := self_le_ubUpperPos hpos hν1 u j
    refine ⟨?_, ?_⟩
    · exact le_min (le_trans (min_le_right _ _) (le_max_left _ _)) (le_trans (min_le_left _ _) bhi)
    · rcases le_total (u (j + 1)) (ubLowerPos ν u j) with h1 | h1
      · rw [max_eq_right h1, min_eq_left (ubLowerPos_le_ubUpperPos hpos hν1 u j)]
        exact hlo.trans (le_max_left _ _)
      · exact (min_le_left _ _).trans (by rw [max_eq_left h1]; exact le_max_right _ _)

/-- **Flux-interval consistency (`ubFluxNeg`)**: for all `-1 ≤ ν ≤ 0`, `ubFluxNeg ν u j` lies in
`Set.Icc (min (u (j - 1)) (u j)) (max (u (j - 1)) (u j))`. -/
theorem ubFluxNeg_mem_Icc_adj {ν : ℝ} (hνm : -1 ≤ ν) (hν0 : ν ≤ 0) (u : ℤ → ℝ) (j : ℤ) :
    ubFluxNeg ν u j ∈ Set.Icc (min (u (j - 1)) (u j)) (max (u (j - 1)) (u j)) := by
  rw [ubFluxNeg_eq_ubFluxPos_reflect]
  have h := ubFluxPos_mem_Icc_adj (ν := -ν) (by linarith) (by linarith) (fun k ↦ u (-k)) (-j)
  simpa only [show -j + 1 = -(j - 1) by omega, neg_neg, min_comm, max_comm] using h

/-- Constant-state consistency of `ubFluxPos`: `ubFluxPos ν (fun _ ↦ c) j = c` for `0 ≤ ν ≤ 1`. -/
theorem ubFluxPos_const {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (c : ℝ) (j : ℤ) :
    ubFluxPos ν (fun _ ↦ c) j = c := by
  have h := ubFluxPos_mem_Icc_adj hν0 hν1 (fun _ ↦ c) j
  simp only [Set.mem_Icc, min_self, max_self] at h
  exact le_antisymm h.2 h.1

/-- Constant-state consistency of `ubFluxNeg`: `ubFluxNeg ν (fun _ ↦ c) j = c` for `-1 ≤ ν ≤ 0`. -/
theorem ubFluxNeg_const {ν : ℝ} (hνm : -1 ≤ ν) (hν0 : ν ≤ 0) (c : ℝ) (j : ℤ) :
    ubFluxNeg ν (fun _ ↦ c) j = c := by
  have h := ubFluxNeg_mem_Icc_adj hνm hν0 (fun _ ↦ c) j
  simp only [Set.mem_Icc, min_self, max_self] at h
  exact le_antisymm h.2 h.1

end ReflectionAndFluxBounds

/-! ### 3. Local $L^\infty$-Stability and Harten Incremental TVD -/

section StabilityAndTVD

private lemma ubAdvectStep_pos_mem_Icc {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (u : ℤ → ℝ) (j : ℤ) :
    ubAdvectStep ν u j ∈ Set.Icc (min (u j) (u (j - 1))) (max (u j) (u (j - 1))) := by
  simp only [ubAdvectStep_apply, hν0, ↓reduceIte]
  rcases eq_or_lt_of_le hν0 with rfl | hpos
  · simp
  · have hR := ubFluxPos_mem_Icc_bounds hpos hν1 u j
    have hL := ubFluxPos_mem_Icc_adj hpos.le hν1 u (j - 1)
    simp only [sub_add_cancel] at hL
    have hR_lo : (1 - ν) * min (u j) (u (j - 1)) ≤ u j - ν * ubFluxPos ν u j := by
      have h1 : ubFluxPos ν u j ≤ min (u j) (u (j - 1)) +
          ν⁻¹ * (u j - min (u j) (u (j - 1))) := by
        simpa [ubUpperPos_apply] using hR.2
      have h2 : ν * ubFluxPos ν u j ≤ ν * min (u j) (u (j - 1)) +
          (u j - min (u j) (u (j - 1))) := by
        have hm := mul_le_mul_of_nonneg_left h1 hpos.le
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hm
        exact hm
      linarith
    have hR_hi : u j - ν * ubFluxPos ν u j ≤ (1 - ν) * max (u j) (u (j - 1)) := by
      have h1 : max (u j) (u (j - 1)) + ν⁻¹ * (u j - max (u j) (u (j - 1))) ≤
          ubFluxPos ν u j := by
        simpa [ubLowerPos_apply] using hR.1
      have h2 : ν * max (u j) (u (j - 1)) + (u j - max (u j) (u (j - 1))) ≤
          ν * ubFluxPos ν u j := by
        have hm := mul_le_mul_of_nonneg_left h1 hpos.le
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hm
        exact hm
      linarith
    have hL_lo : ν * min (u j) (u (j - 1)) ≤ ν * ubFluxPos ν u (j - 1) := by
      rw [min_comm]
      exact mul_le_mul_of_nonneg_left hL.1 hpos.le
    have hL_hi : ν * ubFluxPos ν u (j - 1) ≤ ν * max (u j) (u (j - 1)) := by
      rw [max_comm]
      exact mul_le_mul_of_nonneg_left hL.2 hpos.le
    constructor <;> linarith

/-- **Local $L^\infty$-stability of `ubAdvectStep`**: under the CFL condition `|ν| ≤ 1`,
`ubAdvectStep ν u j` lies between `u j` and the upwind neighbor (`u (j - 1)` for `0 ≤ ν`,
`u (j + 1)` for `ν < 0`). -/
theorem ubAdvectStep_mem_Icc {ν : ℝ} (hν : |ν| ≤ 1) (u : ℤ → ℝ) (j : ℤ) :
    if 0 ≤ ν then ubAdvectStep ν u j ∈ Set.Icc (min (u j) (u (j - 1))) (max (u j) (u (j - 1)))
    else ubAdvectStep ν u j ∈ Set.Icc (min (u j) (u (j + 1))) (max (u j) (u (j + 1))) := by
  have hν_abs := abs_le.mp hν
  split_ifs with h0
  · exact ubAdvectStep_pos_mem_Icc h0 hν_abs.2 u j
  · have hneg : ν < 0 := lt_of_not_ge h0
    rw [ubAdvectStep_eq_reflect hneg]
    have hpos := ubAdvectStep_pos_mem_Icc (ν := -ν) (by linarith) (by linarith)
      (fun k ↦ u (-k)) (-j)
    simpa only [show -j - 1 = -(j + 1) by omega, neg_neg] using hpos

/-- Constant preservation of `ubAdvectStep`: `ubAdvectStep ν (fun _ ↦ c) j = c`. -/
theorem ubAdvectStep_const (ν c : ℝ) (j : ℤ) :
    ubAdvectStep ν (fun _ ↦ c) j = c := by
  rw [ubAdvectStep_apply]
  split_ifs <;> simp

/-- Global $L^\infty$ bound for `ubAdvectStep`: if `|ν| ≤ 1` and `m ≤ u k ≤ M` for all `k : ℤ`,
then `m ≤ ubAdvectStep ν u j ≤ M`. -/
theorem ubAdvectStep_mem_Icc_global {ν m M : ℝ} (hν : |ν| ≤ 1) {u : ℤ → ℝ}
    (hu : ∀ k : ℤ, u k ∈ Set.Icc m M) (j : ℤ) : ubAdvectStep ν u j ∈ Set.Icc m M := by
  have hloc := ubAdvectStep_mem_Icc hν u j
  split_ifs at hloc
  · exact ⟨le_trans (le_min (hu j).1 (hu (j - 1)).1) hloc.1,
      le_trans hloc.2 (max_le (hu j).2 (hu (j - 1)).2)⟩
  · exact ⟨le_trans (le_min (hu j).1 (hu (j + 1)).1) hloc.1,
      le_trans hloc.2 (max_le (hu j).2 (hu (j + 1)).2)⟩

/-- Norm bound for `ubAdvectStep`: if `|ν| ≤ 1` and `∀ k, |u k| ≤ M`, then
`|ubAdvectStep ν u j| ≤ M`. -/
theorem abs_ubAdvectStep_le {ν M : ℝ} (hν : |ν| ≤ 1) {u : ℤ → ℝ}
    (hu : ∀ k : ℤ, |u k| ≤ M) (j : ℤ) : |ubAdvectStep ν u j| ≤ M :=
  abs_le.mpr (ubAdvectStep_mem_Icc_global hν (fun k ↦ abs_le.mp (hu k)) j)

/-- Interval preservation for the two-speed Hamilton–Jacobi Ultra-Bee update `ubHJStep`: under
`|νm j| ≤ 1` and `|νM j| ≤ 1`, if `m ≤ u k ≤ M` globally then `m ≤ ubHJStep νm νM u j ≤ M`. -/
theorem ubHJStep_mem_Icc {νm νM : ℤ → ℝ} {m M : ℝ}
    (hm : ∀ j : ℤ, |νm j| ≤ 1) (hM : ∀ j : ℤ, |νM j| ≤ 1)
    {u : ℤ → ℝ} (hu : ∀ k : ℤ, u k ∈ Set.Icc m M) (j : ℤ) :
    ubHJStep νm νM u j ∈ Set.Icc m M := by
  rw [ubHJStep_apply]
  have h1 := ubAdvectStep_mem_Icc_global (hm j) hu j
  have h2 := ubAdvectStep_mem_Icc_global (hM j) hu j
  exact ⟨le_min h1.1 h2.1, (min_le_left _ _).trans h1.2⟩

/-- **Harten incremental representation (`0 ≤ ν ≤ 1`)**: `ubAdvectStep ν u` has nonnegative backward
incremental coefficients `D j ∈ [0, 1]` with zero forward coefficient (`C = 0`). -/
theorem ubAdvectStep_eq_hartenIncremental_pos {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (u : ℤ → ℝ) :
    ∃ D : ℤ → ℝ, (∀ j : ℤ, 0 ≤ D j ∧ D j ≤ 1) ∧
      ∀ j : ℤ, ubAdvectStep ν u j = u j - D (j - 1) * (u j - u (j - 1)) := by
  refine ⟨fun k ↦ if u (k + 1) = u k then 0 else
      (u (k + 1) - ubAdvectStep ν u (k + 1)) / (u (k + 1) - u k), fun k ↦ ?_, fun j ↦ ?_⟩
  · by_cases heq : u (k + 1) = u k
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      have hmem := ubAdvectStep_pos_mem_Icc hν0 hν1 u (k + 1)
      simp only [add_sub_cancel_right] at hmem
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hneg : u (k + 1) - u k < 0 := sub_neg.mpr hlt
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hmem
        exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hmem.1) hneg.le,
          (div_le_iff_of_neg hneg).mpr (by linarith [hmem.2])⟩
      · have hpos : 0 < u (k + 1) - u k := sub_pos.mpr hgt
        rw [min_eq_right hgt.le, max_eq_left hgt.le] at hmem
        exact ⟨div_nonneg (sub_nonneg.mpr hmem.2) hpos.le,
          (div_le_one hpos).mpr (by linarith [hmem.1])⟩
  · have heval := ubAdvectStep_pos_mem_Icc hν0 hν1 u j
    simp only [sub_add_cancel]
    by_cases heq : u j = u (j - 1)
    · rw [heq, min_self, max_self] at heval
      have hstep : ubAdvectStep ν u j = u (j - 1) := le_antisymm heval.2 heval.1
      rw [hstep, heq]
      simp
    · simp only [heq, ↓reduceIte]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr heq)]
      ring

/-- **Harten incremental representation (`-1 ≤ ν < 0`)**: `ubAdvectStep ν u` has nonnegative forward
incremental coefficients `C j ∈ [0, 1]` with zero backward coefficient (`D = 0`). -/
theorem ubAdvectStep_eq_hartenIncremental_neg {ν : ℝ} (hνm : -1 ≤ ν) (hν0 : ν < 0) (u : ℤ → ℝ) :
    ∃ C : ℤ → ℝ, (∀ j : ℤ, 0 ≤ C j ∧ C j ≤ 1) ∧
      ∀ j : ℤ, ubAdvectStep ν u j = u j + C j * (u (j + 1) - u j) := by
  obtain ⟨D, hD, hinc⟩ := ubAdvectStep_eq_hartenIncremental_pos (ν := -ν) (by linarith)
    (by linarith) (fun k ↦ u (-k))
  refine ⟨fun j ↦ D (-j - 1), fun j ↦ hD (-j - 1), fun j ↦ ?_⟩
  rw [ubAdvectStep_eq_reflect hν0, hinc (-j)]
  simp only [show -j - 1 = -(j + 1) by omega, neg_neg]
  ring

/-- `ubAdvectStep ν u` preserves `HasBoundedDiscreteTV` whenever `|ν| ≤ 1`. -/
theorem hasBoundedDiscreteTV_ubAdvectStep {ν : ℝ} (hν : |ν| ≤ 1) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) : HasBoundedDiscreteTV (ubAdvectStep ν u) := by
  have hν_abs := abs_le.mp hν
  rcases le_or_gt 0 ν with h0 | hneg
  · obtain ⟨D, hD, hinc⟩ := ubAdvectStep_eq_hartenIncremental_pos h0 hν_abs.2 u
    exact hasBoundedDiscreteTV_of_hartenIncremental (C := fun _ ↦ 0) (D := D) hu
      (fun j ↦ by rw [hinc j]; ring) (fun _ ↦ le_rfl) (fun j ↦ (hD j).1)
      (fun j ↦ by simp [(hD j).2])
  · obtain ⟨C, hC, hinc⟩ := ubAdvectStep_eq_hartenIncremental_neg hν_abs.1 hneg u
    exact hasBoundedDiscreteTV_of_hartenIncremental (C := C) (D := fun _ ↦ 0) hu
      (fun j ↦ by rw [hinc j]; ring) (fun j ↦ (hC j).1) (fun _ ↦ le_rfl)
      (fun j ↦ by simp [(hC j).2])

/-- **Unconditional TVD property of Ultra-Bee**: under `|ν| ≤ 1`,
`discreteTotalVariation (ubAdvectStep ν u) ≤ discreteTotalVariation u`. -/
theorem discreteTotalVariation_ubAdvectStep_le {ν : ℝ} (hν : |ν| ≤ 1) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (ubAdvectStep ν u) ≤ discreteTotalVariation u := by
  have hν_abs := abs_le.mp hν
  rcases le_or_gt 0 ν with h0 | hneg
  · obtain ⟨D, hD, hinc⟩ := ubAdvectStep_eq_hartenIncremental_pos h0 hν_abs.2 u
    exact discreteTotalVariation_le_of_hartenIncremental (C := fun _ ↦ 0) (D := D) hu
      (fun j ↦ by rw [hinc j]; ring) (fun _ ↦ le_rfl) (fun j ↦ (hD j).1)
      (fun j ↦ by simp [(hD j).2])
  · obtain ⟨C, hC, hinc⟩ := ubAdvectStep_eq_hartenIncremental_neg hν_abs.1 hneg u
    exact discreteTotalVariation_le_of_hartenIncremental (C := C) (D := fun _ ↦ 0) hu
      (fun j ↦ by rw [hinc j]; ring) (fun j ↦ (hC j).1) (fun _ ↦ le_rfl)
      (fun j ↦ by simp [(hC j).2])

/-- Equivalence between the Després–Lagoutière limiter form `ubFluxLimiter` and `ubFluxPos` for
`0 < ν < 1` when `u (j + 1) ≠ u j`. -/
theorem ubFluxLimiter_eq_ubFluxPos {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {u : ℤ → ℝ} {j : ℤ}
    (hne : u (j + 1) ≠ u j) : ubFluxLimiter ν u j = ubFluxPos ν u j := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  have hne1 : ν ≠ 1 := hν1.ne
  rw [ubFluxLimiter_apply, ubFluxPos_apply]
  dsimp only
  simp only [hν0, hne, hne1, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  set d := u (j + 1) - u j
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_eq : u (j + 1) = u j + d := by dsimp [d]; ring
  set r := (u j - u (j - 1)) / d
  have hdiv : u j - u (j - 1) = r * d := (div_mul_cancel₀ _ hd_ne).symm
  have hmul : ((1 - ν) / 2) *
      max 0 (min (2 * r / ν) (2 / (1 - ν))) = max 0 (min ((1 - ν) / ν * r) 1) := by
    have hcoeff : 0 ≤ (1 - ν) / 2 := by positivity
    rw [mul_max_of_nonneg _ _ hcoeff, mul_zero, mul_min_of_nonneg _ _ hcoeff]
    congr 2
    · field_simp
    · field_simp
  rw [hmul]
  rcases lt_or_gt_of_ne hd_ne with hd_lt | hd_gt
  · have hstep1 : u j + max 0 (min ((1 - ν) / ν * r) 1) * d =
        min (u j) (max (u (j + 1)) (u j + (1 - ν) / ν * (u j - u (j - 1)))) := by
      have hanti : Antitone (fun t : ℝ ↦ t * d) :=
        fun _ _ h ↦ mul_le_mul_of_nonpos_right h hd_lt.le
      have hm : max 0 (min ((1 - ν) / ν * r) 1) * d =
          min 0 (max ((1 - ν) / ν * (u j - u (j - 1))) d) := by
        calc max 0 (min ((1 - ν) / ν * r) 1) * d
            = min (0 * d) (max (((1 - ν) / ν * r) * d) (1 * d)) := by
                rw [hanti.map_max, hanti.map_min]
          _ = min 0 (max ((1 - ν) / ν * (u j - u (j - 1))) d) := by
                rw [zero_mul, one_mul, mul_assoc, hdiv]
      rw [hm, add_min, add_max, add_zero, ← hd_eq, max_comm (u j + _)]
    rcases le_or_gt (u j) (u (j - 1)) with hle | hgt
    · have hb : ubLowerPos ν u j = u j + (1 - ν) / ν * (u j - u (j - 1)) := by
        rw [ubLowerPos_apply, max_eq_right hle]; field_simp; ring
      have hB : ubUpperPos ν u j = u j := by
        rw [ubUpperPos_apply, min_eq_left hle, sub_self, mul_zero, add_zero]
      rw [hstep1, hb, hB, min_comm]
    · have hb : ubLowerPos ν u j = u j := by
        rw [ubLowerPos_apply, max_eq_left hgt.le, sub_self, mul_zero, add_zero]
      have hB : ubUpperPos ν u j = u j + (1 - ν) / ν * (u j - u (j - 1)) := by
        rw [ubUpperPos_apply, min_eq_right hgt.le]; field_simp; ring
      have hup_ge : u j ≤ ubUpperPos ν u j := self_le_ubUpperPos hν0 hν1.le u j
      rw [hB] at hup_ge
      have hmax_lt : max (u (j + 1)) (u j) = u j :=
        max_eq_right (by linarith [hd_lt, hd_eq])
      rw [hstep1, hb, hB]
      have hlhs :
          min (u j) (max (u (j + 1)) (u j + (1 - ν) / ν * (u j - u (j - 1)))) = u j :=
        min_eq_left (le_max_of_le_right hup_ge)
      rw [hlhs, hmax_lt, min_eq_left hup_ge]
  · have hstep1 : u j + max 0 (min ((1 - ν) / ν * r) 1) * d =
        max (u j) (min (u (j + 1)) (u j + (1 - ν) / ν * (u j - u (j - 1)))) := by
      have hmono : Monotone (fun t : ℝ ↦ t * d) :=
        fun _ _ h ↦ mul_le_mul_of_nonneg_right h hd_gt.le
      have hm : max 0 (min ((1 - ν) / ν * r) 1) * d =
          max 0 (min ((1 - ν) / ν * (u j - u (j - 1))) d) := by
        calc max 0 (min ((1 - ν) / ν * r) 1) * d
            = max (0 * d) (min (((1 - ν) / ν * r) * d) (1 * d)) := by
                rw [hmono.map_max, hmono.map_min]
          _ = max 0 (min ((1 - ν) / ν * (u j - u (j - 1))) d) := by
                rw [zero_mul, one_mul, mul_assoc, hdiv]
      rw [hm, add_max, add_min, add_zero, ← hd_eq, min_comm (u j + _)]
    rcases le_or_gt (u j) (u (j - 1)) with hle | hgt
    · have hb : ubLowerPos ν u j = u j + (1 - ν) / ν * (u j - u (j - 1)) := by
        rw [ubLowerPos_apply, max_eq_right hle]; field_simp; ring
      have hB : ubUpperPos ν u j = u j := by
        rw [ubUpperPos_apply, min_eq_left hle, sub_self, mul_zero, add_zero]
      have hlo_le : ubLowerPos ν u j ≤ u j := ubLowerPos_le_self hν0 hν1.le u j
      rw [hb] at hlo_le
      have hlhs :
          max (u j) (min (u (j + 1)) (u j + (1 - ν) / ν * (u j - u (j - 1)))) = u j :=
        max_eq_left (min_le_of_right_le hlo_le)
      rw [hstep1, hb, hB, hlhs]
      exact (min_eq_right (le_max_of_le_left (by linarith [hd_gt, hd_eq]))).symm
    · have hb : ubLowerPos ν u j = u j := by
        rw [ubLowerPos_apply, max_eq_left hgt.le, sub_self, mul_zero, add_zero]
      have hB : ubUpperPos ν u j = u j + (1 - ν) / ν * (u j - u (j - 1)) := by
        rw [ubUpperPos_apply, min_eq_right hgt.le]; field_simp; ring
      have hup_ge : u j ≤ ubUpperPos ν u j := self_le_ubUpperPos hν0 hν1.le u j
      rw [hB] at hup_ge
      rw [hstep1, hb, hB, max_min_distrib_left, max_comm (u j) (u (j + 1)), max_eq_right hup_ge]

end StabilityAndTVD

/-! ### 4. Concrete Witnesses: Exact Step Transport and CFL Sharpness -/

section Witnesses

private lemma ubAdvectStep_half_const_region {u : ℤ → ℝ} {k : ℤ} {c : ℝ}
    (hm2 : u (k - 2) = c) (hm1 : u (k - 1) = c) (h0 : u k = c) (hp1 : u (k + 1) = c) :
    ubAdvectStep (1 / 2) u k = c := by
  simp only [ubAdvectStep_apply, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
    ubFluxPos_apply, show (0 : ℝ) < 1 / 2 by norm_num, ubLowerPos_apply, ubUpperPos_apply,
    show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega, hm2, hm1, h0, hp1]
  norm_num

/-- Positive witness: at Courant number `ν = 1 / 2`, two iterations of `ubAdvectStep` propagate
the discrete unit step `u₀ j = if 0 ≤ j then 1 else 0` by exact translation `j ↦ u₀ (j - 1)`
without diffusion. -/
theorem ubAdvectStep_unitStep_half_exact :
    let u₀ : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    ∀ j : ℤ, ubAdvectStep (1 / 2) (ubAdvectStep (1 / 2) u₀) j = u₀ (j - 1) := by
  intro u₀ j
  have hu0_neg : ∀ {m : ℤ}, m < 0 → u₀ m = 0 := fun hm ↦ by simp [u₀, not_le.mpr hm]
  have hu0_pos : ∀ {m : ℤ}, 0 ≤ m → u₀ m = 1 := fun hm ↦ by simp [u₀, hm]
  have h1 : ∀ k : ℤ, ubAdvectStep (1 / 2) u₀ k =
      if k < 0 then 0 else if k = 0 then 1 / 2 else 1 := fun k ↦ by
    have hk : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    rcases hk with h | rfl | rfl | rfl | h
    · simp only [show k < 0 by omega, ↓reduceIte]
      exact ubAdvectStep_half_const_region
        (hu0_neg (by omega)) (hu0_neg (by omega)) (hu0_neg (by omega)) (hu0_neg (by omega))
    · simp only [ubAdvectStep_apply, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
        ubFluxPos_apply, show (0 : ℝ) < 1 / 2 by norm_num, ubLowerPos_apply, ubUpperPos_apply, u₀]
      norm_num
    · simp only [ubAdvectStep_apply, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
        ubFluxPos_apply, show (0 : ℝ) < 1 / 2 by norm_num, ubLowerPos_apply, ubUpperPos_apply, u₀]
      norm_num
    · simp only [ubAdvectStep_apply, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
        ubFluxPos_apply, show (0 : ℝ) < 1 / 2 by norm_num, ubLowerPos_apply, ubUpperPos_apply, u₀]
      norm_num
    · simp only [show ¬ k < 0 by omega, show k ≠ 0 by omega, ↓reduceIte]
      exact ubAdvectStep_half_const_region
        (hu0_pos (by omega)) (hu0_pos (by omega)) (hu0_pos (by omega)) (hu0_pos (by omega))
  let v : ℤ → ℝ := fun k ↦ if k < 0 then 0 else if k = 0 then 1 / 2 else 1
  have hv_neg : ∀ {m : ℤ}, m < 0 → v m = 0 := fun hm ↦ by simp [v, hm]
  have hv_pos : ∀ {m : ℤ}, 0 < m → v m = 1 := fun hm ↦ by
    simp [v, not_lt.mpr hm.le, hm.ne']
  rw [show ubAdvectStep (1 / 2) u₀ = v from funext h1]
  have hj : j ≤ -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
  rcases hj with h | rfl | rfl | rfl | rfl | h
  · rw [hu0_neg (by omega)]
    exact ubAdvectStep_half_const_region
      (hv_neg (by omega)) (hv_neg (by omega)) (hv_neg (by omega)) (hv_neg (by omega))
  · simp only [ubAdvectStep_apply, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
      ubFluxPos_apply, show (0 : ℝ) < 1 / 2 by norm_num, ubLowerPos_apply, ubUpperPos_apply, v, u₀]
    norm_num
  · simp only [ubAdvectStep_apply, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
      ubFluxPos_apply, show (0 : ℝ) < 1 / 2 by norm_num, ubLowerPos_apply, ubUpperPos_apply, v, u₀]
    norm_num
  · simp only [ubAdvectStep_apply, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
      ubFluxPos_apply, show (0 : ℝ) < 1 / 2 by norm_num, ubLowerPos_apply, ubUpperPos_apply, v, u₀]
    norm_num
  · simp only [ubAdvectStep_apply, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
      ubFluxPos_apply, show (0 : ℝ) < 1 / 2 by norm_num, ubLowerPos_apply, ubUpperPos_apply, v, u₀]
    norm_num
  · rw [hu0_pos (by omega)]
    exact ubAdvectStep_half_const_region
      (hv_pos (by omega)) (hv_pos (by omega)) (hv_pos (by omega)) (hv_pos (by omega))

/-- CFL sharpness counterexample: when `ν = 2 > 1`, `ubAdvectStep` fails local $L^\infty$ stability
on `u j = if j ≤ 0 then 1 else 0` at `j = 1` (`ubAdvectStep 2 u 1 = 2 ∉ [0, 1]`). -/
theorem not_ubAdvectStep_mem_Icc_of_two :
    let u : ℤ → ℝ := fun j ↦ if j ≤ 0 then 1 else 0
    ubAdvectStep 2 u 1 ∉ Set.Icc (min (u 1) (u 0)) (max (u 1) (u 0)) := by
  intro u
  have hval : ubAdvectStep 2 u 1 = 2 := by
    simp only [ubAdvectStep_apply, show (0 : ℝ) ≤ 2 by norm_num, ↓reduceIte,
      ubFluxPos_apply, show (0 : ℝ) < 2 by norm_num, ubLowerPos_apply, ubUpperPos_apply, u]
    norm_num
  rw [hval]
  simp [u]

end Witnesses

end NumericalAnalysis.FiniteVolume
