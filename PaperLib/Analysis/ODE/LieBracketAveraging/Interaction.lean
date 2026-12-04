module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillatory Control Inputs, Anchored Antiderivatives, and Iterated Interaction Integrals

Analytical foundations for high-frequency oscillatory input-affine control systems on real normed
spaces, covering:

1. **Oscillatory controls and input-affine vector fields**:
   `PaperLib.ODE.oscillatoryControl`, `PaperLib.ODE.oscillatoryAffineField`, and
   `PaperLib.ODE.homOscillatoryAffineField`, modeling
   $u_i^\varepsilon(t) = \bar{u}_i(t) + \varepsilon^{-1/2} \tilde{u}_i(t, t/\varepsilon)$ and
   $F_\varepsilon(t, x) = \sum_i u_i^\varepsilon(t) b_i(x)$ together with the driftless
   time-homogeneous specialization $F_\varepsilon^{\mathrm{hom}}(t, x)$.
2. **Anchored fast antiderivatives and iterated periodic interactions**:
   `PaperLib.ODE.anchoredAntideriv` ($U(\theta) = \int_0^\theta \tilde{u}(\tau)\,d\tau$) and
   `PaperLib.ODE.iteratedInteraction` ($\nu(\tilde{u}_1, \tilde{u}_2; T) = \int_0^T U_1(\theta)
   \tilde{u}_2(\theta)\,d\theta$), including periodicity, uniform compact-period sup bounds,
   diagonal vanishing ($\nu(u, u; T) = 0$), and skew-symmetry ($\nu(u_2, u_1; T) = -\nu(u_1, u_2;
   T)$).
3. **Harmonic interaction table over $[0, 2\pi]$**:
   exact evaluations of `PaperLib.ODE.iteratedInteraction (2 * Real.pi)` across all sine and
   cosine harmonic pairs $n_1, n_2 \ge 1$.

## Main declarations

- `PaperLib.ODE.oscillatoryControl`, `PaperLib.ODE.oscillatoryAffineField`,
  `PaperLib.ODE.homOscillatoryAffineField`,
  `PaperLib.ODE.oscillatoryAffineField_driftless_eq_homOscillatoryAffineField`.
- `PaperLib.ODE.anchoredAntideriv`, `PaperLib.ODE.iteratedInteraction`,
  `PaperLib.ODE.hasDerivAt_anchoredAntideriv`, `PaperLib.ODE.periodic_anchoredAntideriv`,
  `PaperLib.ODE.abs_anchoredAntideriv_le_sSup`, `PaperLib.ODE.exists_abs_anchoredAntideriv_le`,
  `PaperLib.ODE.iteratedInteraction_self`, `PaperLib.ODE.iteratedInteraction_swap`.
- `PaperLib.ODE.iteratedInteraction_sin_sin`, `PaperLib.ODE.iteratedInteraction_cos_cos`,
  `PaperLib.ODE.iteratedInteraction_sin_cos`, `PaperLib.ODE.iteratedInteraction_cos_sin`.

## References

- J. A. Sanders, F. Verhulst, and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  Springer, 2007, `doi:10.1007/978-0-387-48918-6`.
- J.-M. Coron, *Control and Nonlinearity*, American Mathematical Society, 2009,
  `doi:10.1090/surv/136`.
- L. Moreau and D. Aeyels, *Practical stability and stabilization*, IEEE Trans. Automat. Control
  **45** (2000), no. 8, 1554–1558, `doi:10.1109/9.871771`.
- H.-B. Dürr, M. S. Stanković, C. Ebenbauer, and K. H. Johansson, *Lie bracket approximation of
  extremum seeking systems*, Automatica **49** (2013), no. 6, 1538–1552,
  `doi:10.1016/j.automatica.2013.02.016`.
- V. Grushkovskaya, A. Zuyev, and C. Ebenbauer, *On a class of generating vector fields for the
  extremum seeking problem: Lie bracket approximation and stability properties*, Automatica **94**
  (2018), 151–160, `doi:10.1016/j.automatica.2018.04.024`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.ODE

section OscillatoryControl

/-- High-frequency oscillatory control input
$u^\varepsilon(t) = \bar{u}(t) + \varepsilon^{-1/2} \tilde{u}(t, t/\varepsilon)$. -/
@[expose]
noncomputable def oscillatoryControl (uBar : ℝ → ℝ) (uTilde : ℝ → ℝ → ℝ) (ε t : ℝ) : ℝ :=
  uBar t + (Real.sqrt ε)⁻¹ * uTilde t (t / ε)

/-- Pointwise evaluation of `PaperLib.ODE.oscillatoryControl`. -/
@[grind =]
theorem oscillatoryControl_apply (uBar : ℝ → ℝ) (uTilde : ℝ → ℝ → ℝ) (ε t : ℝ) :
    oscillatoryControl uBar uTilde ε t = uBar t + (Real.sqrt ε)⁻¹ * uTilde t (t / ε) :=
  rfl

/-- Driftless specialization of `PaperLib.ODE.oscillatoryControl` when $\bar{u} \equiv 0$. -/
@[simp, grind =]
theorem oscillatoryControl_zero_slow (uTilde : ℝ → ℝ → ℝ) (ε t : ℝ) :
    oscillatoryControl (fun _ ↦ 0) uTilde ε t = (Real.sqrt ε)⁻¹ * uTilde t (t / ε) := by
  simp [oscillatoryControl_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Oscillatory input-affine vector field
$F_\varepsilon(t, x) = \sum_{i=0}^{m-1} u_i^\varepsilon(t) b_i(x)$ on a real normed space. -/
@[expose]
noncomputable def oscillatoryAffineField {m : ℕ} (b : Fin m → E → E) (uBar : Fin m → ℝ → ℝ)
    (uTilde : Fin m → ℝ → ℝ → ℝ) (ε t : ℝ) (x : E) : E :=
  ∑ i : Fin m, oscillatoryControl (uBar i) (uTilde i) ε t • b i x

/-- Pointwise evaluation of `PaperLib.ODE.oscillatoryAffineField`. -/
@[grind =]
theorem oscillatoryAffineField_apply {m : ℕ} (b : Fin m → E → E) (uBar : Fin m → ℝ → ℝ)
    (uTilde : Fin m → ℝ → ℝ → ℝ) (ε t : ℝ) (x : E) :
    oscillatoryAffineField b uBar uTilde ε t x =
      ∑ i : Fin m, oscillatoryControl (uBar i) (uTilde i) ε t • b i x :=
  rfl

/-- Driftless time-homogeneous specialization
$F_\varepsilon^{\mathrm{hom}}(t, x) = \varepsilon^{-1/2} \sum_{i=0}^{m-1} \tilde{u}_i(t/\varepsilon)
b_i(x)$. -/
@[expose]
noncomputable def homOscillatoryAffineField {m : ℕ} (b : Fin m → E → E)
    (uTilde : Fin m → ℝ → ℝ) (ε t : ℝ) (x : E) : E :=
  (Real.sqrt ε)⁻¹ • ∑ i : Fin m, uTilde i (t / ε) • b i x

/-- Pointwise evaluation of `PaperLib.ODE.homOscillatoryAffineField`. -/
@[grind =]
theorem homOscillatoryAffineField_apply {m : ℕ} (b : Fin m → E → E) (uTilde : Fin m → ℝ → ℝ)
    (ε t : ℝ) (x : E) :
    homOscillatoryAffineField b uTilde ε t x =
      (Real.sqrt ε)⁻¹ • ∑ i : Fin m, uTilde i (t / ε) • b i x :=
  rfl

/-- When slow controls vanish and fast profiles are independent of slow time,
`PaperLib.ODE.oscillatoryAffineField` equals `PaperLib.ODE.homOscillatoryAffineField`. -/
theorem oscillatoryAffineField_driftless_eq_homOscillatoryAffineField {m : ℕ}
    (b : Fin m → E → E) (uTilde : Fin m → ℝ → ℝ) (ε t : ℝ) (x : E) :
    oscillatoryAffineField b (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ) ε t x =
      homOscillatoryAffineField b uTilde ε t x := by
  simp only [oscillatoryAffineField_apply, oscillatoryControl_zero_slow,
    homOscillatoryAffineField_apply, Finset.smul_sum, smul_smul]

end OscillatoryControl

section AnchoredAntiderivAndInteraction

/-- Anchored fast antiderivative $U(\theta) = \int_0^\theta u(\tau)\,d\tau$. -/
@[expose]
noncomputable def anchoredAntideriv (u : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..θ, u τ

/-- Pointwise evaluation of `PaperLib.ODE.anchoredAntideriv`. -/
@[grind =]
theorem anchoredAntideriv_apply (u : ℝ → ℝ) (θ : ℝ) :
    anchoredAntideriv u θ = ∫ τ in (0 : ℝ)..θ, u τ :=
  rfl

/-- The anchored antiderivative vanishes at $\theta = 0$. -/
@[simp, grind =]
theorem anchoredAntideriv_zero (u : ℝ → ℝ) : anchoredAntideriv u 0 = 0 := by
  simp [anchoredAntideriv_apply]

/-- Evaluation of `PaperLib.ODE.anchoredAntideriv u` at $T$ when
$\int_0^T u(\tau)\,d\tau = 0$. -/
theorem anchoredAntideriv_period_eq_zero {u : ℝ → ℝ} {T : ℝ}
    (hmean : ∫ τ in (0 : ℝ)..T, u τ = 0) :
    anchoredAntideriv u T = 0 :=
  hmean

/-- Differentiability of `PaperLib.ODE.anchoredAntideriv u` for continuous $u$:
$U'(\theta) = u(\theta)$. -/
theorem hasDerivAt_anchoredAntideriv {u : ℝ → ℝ} (hu : Continuous u) (θ : ℝ) :
    HasDerivAt (anchoredAntideriv u) (u θ) θ :=
  intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 θ)
    hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt

/-- Periodicity of `PaperLib.ODE.anchoredAntideriv u` whenever $u$ is continuous, $T$-periodic,
and has zero mean on $[0, T]$. -/
theorem periodic_anchoredAntideriv {u : ℝ → ℝ} {T : ℝ} (hu : Continuous u)
    (hper : Function.Periodic u T) (hmean : ∫ τ in (0 : ℝ)..T, u τ = 0) :
    Function.Periodic (anchoredAntideriv u) T := by
  intro θ
  have h0T : IntervalIntegrable u volume 0 T := hu.intervalIntegrable 0 T
  have hTθ : IntervalIntegrable u volume T (θ + T) := hu.intervalIntegrable T (θ + T)
  have hshift : ∫ τ in T..(θ + T), u τ = ∫ τ in (0 : ℝ)..θ, u τ := by
    have hcomp : ∫ τ in T..(θ + T), u τ = ∫ τ in (0 : ℝ)..θ, u (τ + T) := by
      simpa only [zero_add, add_comm θ T] using
        (intervalIntegral.integral_comp_add_right u T (a := 0) (b := θ)).symm
    have hcongr : ∫ τ in (0 : ℝ)..θ, u (τ + T) = ∫ τ in (0 : ℝ)..θ, u τ :=
      intervalIntegral.integral_congr fun τ _ ↦ hper τ
    exact hcomp.trans hcongr
  rw [anchoredAntideriv_apply, anchoredAntideriv_apply,
    ← intervalIntegral.integral_add_adjacent_intervals h0T hTθ, hmean, zero_add, hshift]

/-- Uniform compact-period supremum bound for `PaperLib.ODE.anchoredAntideriv u` when $T > 0$,
$u$ is continuous, $T$-periodic, and zero-mean on $[0, T]$. -/
theorem abs_anchoredAntideriv_le_sSup {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu : Continuous u)
    (hper : Function.Periodic u T) (hmean : ∫ τ in (0 : ℝ)..T, u τ = 0) (θ : ℝ) :
    |anchoredAntideriv u θ| ≤ sSup ((fun ξ ↦ |anchoredAntideriv u ξ|) '' Set.Icc 0 T) := by
  let U := anchoredAntideriv u
  have hU_cont : Continuous U := continuous_iff_continuousAt.mpr fun ξ ↦
    (hasDerivAt_anchoredAntideriv hu ξ).continuousAt
  have hU_per : Function.Periodic U T := periodic_anchoredAntideriv hu hper hmean
  let q : ℤ := ⌊θ / T⌋
  have hq_mem : θ - (q : ℝ) * T ∈ Set.Icc 0 T := by
    have hle : (q : ℝ) ≤ θ / T := Int.floor_le (θ / T)
    have hlt : θ / T < (q : ℝ) + 1 := Int.lt_floor_add_one (θ / T)
    constructor
    · have := (le_div_iff₀ hT).mp hle
      linarith
    · have := (div_lt_iff₀ hT).mp hlt
      linarith
  have hU_shift : U (θ - (q : ℝ) * T) = U θ := by
    simpa [zsmul_eq_mul] using hU_per.sub_zsmul_eq (x := θ) q
  change |U θ| ≤ sSup ((fun ξ ↦ |U ξ|) '' Set.Icc 0 T)
  rw [← hU_shift]
  have hbdd : BddAbove ((fun ξ ↦ |U ξ|) '' Set.Icc 0 T) :=
    (isCompact_Icc.image hU_cont.abs).bddAbove
  exact le_csSup hbdd ⟨θ - (q : ℝ) * T, hq_mem, rfl⟩

/-- Existence of a uniform global bound $M \ge 0$ on $|U(\theta)|$ for continuous, $T$-periodic,
zero-mean $u$ ($T > 0$). -/
theorem exists_abs_anchoredAntideriv_le {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu : Continuous u)
    (hper : Function.Periodic u T) (hmean : ∫ τ in (0 : ℝ)..T, u τ = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, |anchoredAntideriv u θ| ≤ M :=
  ⟨sSup ((fun ξ ↦ |anchoredAntideriv u ξ|) '' Set.Icc 0 T),
    (abs_nonneg _).trans (abs_anchoredAntideriv_le_sSup hT hu hper hmean 0),
    abs_anchoredAntideriv_le_sSup hT hu hper hmean⟩

/-- Iterated periodic interaction coefficient
$\nu(u_1, u_2; T) = \int_0^T \bigl(\int_0^\theta u_1(\tau)\,d\tau\bigr) u_2(\theta)\,d\theta$. -/
@[expose]
noncomputable def iteratedInteraction (T : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..T, anchoredAntideriv u₁ θ * u₂ θ

/-- Pointwise evaluation of `PaperLib.ODE.iteratedInteraction`. -/
@[grind =]
theorem iteratedInteraction_apply (T : ℝ) (u₁ u₂ : ℝ → ℝ) :
    iteratedInteraction T u₁ u₂ = ∫ θ in (0 : ℝ)..T, anchoredAntideriv u₁ θ * u₂ θ :=
  rfl

/-- Explicit double-integral form of `PaperLib.ODE.iteratedInteraction`. -/
theorem iteratedInteraction_eq (T : ℝ) (u₁ u₂ : ℝ → ℝ) :
    iteratedInteraction T u₁ u₂ = ∫ θ in (0 : ℝ)..T, (∫ τ in (0 : ℝ)..θ, u₁ τ) * u₂ θ :=
  rfl

/-- Diagonal vanishing of the iterated interaction integral: for any continuous observable $u$ with
$\int_0^T u(\tau)\,d\tau = 0$, $\nu(u, u; T) = 0$. -/
theorem iteratedInteraction_self {u : ℝ → ℝ} {T : ℝ} (hu : Continuous u)
    (hmean : ∫ τ in (0 : ℝ)..T, u τ = 0) :
    iteratedInteraction T u u = 0 := by
  let U := anchoredAntideriv u
  have hU_cont : Continuous U := continuous_iff_continuousAt.mpr fun θ ↦
    (hasDerivAt_anchoredAntideriv hu θ).continuousAt
  have hderiv : ∀ θ ∈ Set.uIcc 0 T,
      HasDerivAt (fun ξ ↦ (1 / 2 : ℝ) * (U ξ) ^ 2) (U θ * u θ) θ := fun θ _ ↦ by
    have hp := ((hasDerivAt_anchoredAntideriv hu θ).pow 2).const_mul (1 / 2 : ℝ)
    refine hp.congr_deriv ?_
    change (1 / 2 : ℝ) * (2 * U θ ^ (2 - 1) * u θ) = U θ * u θ
    ring
  have hint : IntervalIntegrable (fun θ ↦ U θ * u θ) volume 0 T :=
    (hU_cont.mul hu).intervalIntegrable 0 T
  rw [iteratedInteraction_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [U]
  rw [anchoredAntideriv_period_eq_zero hmean, anchoredAntideriv_zero]
  ring

/-- Skew-symmetry of the iterated interaction integral: whenever $u_1, u_2$ are continuous with zero
mean on $[0, T]$, $\nu(u_2, u_1; T) = -\nu(u_1, u_2; T)$. -/
theorem iteratedInteraction_swap {u₁ u₂ : ℝ → ℝ} {T : ℝ} (hu₁ : Continuous u₁)
    (hu₂ : Continuous u₂) (hmean₁ : ∫ τ in (0 : ℝ)..T, u₁ τ = 0)
    (hmean₂ : ∫ τ in (0 : ℝ)..T, u₂ τ = 0) :
    iteratedInteraction T u₂ u₁ = -iteratedInteraction T u₁ u₂ := by
  let U₁ := anchoredAntideriv u₁
  let U₂ := anchoredAntideriv u₂
  have hU₁_cont : Continuous U₁ := continuous_iff_continuousAt.mpr fun θ ↦
    (hasDerivAt_anchoredAntideriv hu₁ θ).continuousAt
  have hU₂_cont : Continuous U₂ := continuous_iff_continuousAt.mpr fun θ ↦
    (hasDerivAt_anchoredAntideriv hu₂ θ).continuousAt
  have hderiv : ∀ θ ∈ Set.uIcc 0 T,
      HasDerivAt (fun ξ ↦ U₁ ξ * U₂ ξ) (u₁ θ * U₂ θ + U₁ θ * u₂ θ) θ := fun θ _ ↦
    (hasDerivAt_anchoredAntideriv hu₁ θ).mul (hasDerivAt_anchoredAntideriv hu₂ θ)
  have hint₁ : IntervalIntegrable (fun θ ↦ u₁ θ * U₂ θ) volume 0 T :=
    (hu₁.mul hU₂_cont).intervalIntegrable 0 T
  have hint₂ : IntervalIntegrable (fun θ ↦ U₁ θ * u₂ θ) volume 0 T :=
    (hU₁_cont.mul hu₂).intervalIntegrable 0 T
  have hint_sum : IntervalIntegrable (fun θ ↦ u₁ θ * U₂ θ + U₁ θ * u₂ θ) volume 0 T :=
    ((hu₁.mul hU₂_cont).add (hU₁_cont.mul hu₂)).intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sum
  have h0T : U₁ T * U₂ T - U₁ 0 * U₂ 0 = 0 := by
    dsimp [U₁, U₂]
    rw [anchoredAntideriv_period_eq_zero hmean₁, anchoredAntideriv_period_eq_zero hmean₂,
      anchoredAntideriv_zero, anchoredAntideriv_zero]
    ring
  rw [h0T] at hftc
  have hsplit : (∫ θ in (0 : ℝ)..T, u₁ θ * U₂ θ + U₁ θ * u₂ θ) =
      iteratedInteraction T u₂ u₁ + iteratedInteraction T u₁ u₂ := by
    rw [iteratedInteraction_apply, iteratedInteraction_apply,
      intervalIntegral.integral_add hint₁ hint₂]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
  linarith

end AnchoredAntiderivAndInteraction

section HarmonicInteractionTable

/-- $2\pi$-periodicity of $\theta \mapsto \sin(n \theta)$ for $n \in \mathbb{N}$. -/
theorem periodic_sin_nat_mul (n : ℕ) :
    Function.Periodic (fun θ : ℝ ↦ Real.sin ((n : ℝ) * θ)) (2 * Real.pi) := fun θ ↦ by
  dsimp only
  rw [mul_add, Real.sin_add_nat_mul_two_pi]

/-- $2\pi$-periodicity of $\theta \mapsto \cos(n \theta)$ for $n \in \mathbb{N}$. -/
theorem periodic_cos_nat_mul (n : ℕ) :
    Function.Periodic (fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ)) (2 * Real.pi) := fun θ ↦ by
  dsimp only
  rw [mul_add, Real.cos_add_nat_mul_two_pi]

/-- Zero mean of $\theta \mapsto \sin(m \theta)$ over $[0, 2\pi]$ for every integer $m \neq 0$. -/
theorem integral_sin_int_mul_two_pi {m : ℤ} (hm : m ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * θ) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [intervalIntegral.integral_comp_mul_left Real.sin hm', mul_zero, integral_sin,
    Real.cos_zero, show (m : ℝ) * (2 * Real.pi) = 0 + m * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_zero, sub_self, smul_zero]

/-- Zero mean of $\theta \mapsto \cos(m \theta)$ over $[0, 2\pi]$ for every integer $m \neq 0$. -/
theorem integral_cos_int_mul_two_pi {m : ℤ} (hm : m ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [intervalIntegral.integral_comp_mul_left Real.cos hm', mul_zero, integral_cos,
    Real.sin_zero, show (m : ℝ) * (2 * Real.pi) = 0 + m * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_zero, sub_self, smul_zero]

/-- Zero mean of $\theta \mapsto \sin(n \theta)$ over $[0, 2\pi]$ for every $n \in \mathbb{N}$
($n = 0$ vanishes identically as well). -/
theorem integral_sin_nat_mul_two_pi (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * θ) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact integral_sin_int_mul_two_pi (Int.natCast_ne_zero.mpr hn)

/-- Zero mean of $\theta \mapsto \cos(n \theta)$ over $[0, 2\pi]$ for $n \neq 0$. -/
theorem integral_cos_nat_mul_two_pi {n : ℕ} (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) = 0 :=
  integral_cos_int_mul_two_pi (Int.natCast_ne_zero.mpr hn)

/-- Closed-form anchored antiderivative of $\sin(n \tau)$ for $n \neq 0$. -/
theorem anchoredAntideriv_sin_nat_mul {n : ℕ} (hn : n ≠ 0) (θ : ℝ) :
    anchoredAntideriv (fun τ ↦ Real.sin ((n : ℝ) * τ)) θ =
      (1 - Real.cos ((n : ℝ) * θ)) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [anchoredAntideriv_apply, intervalIntegral.integral_comp_mul_left Real.sin hn',
    mul_zero, integral_sin, Real.cos_zero, smul_eq_mul, inv_mul_eq_div]

/-- Closed-form anchored antiderivative of $\cos(n \tau)$ for $n \neq 0$. -/
theorem anchoredAntideriv_cos_nat_mul {n : ℕ} (hn : n ≠ 0) (θ : ℝ) :
    anchoredAntideriv (fun τ ↦ Real.cos ((n : ℝ) * τ)) θ =
      Real.sin ((n : ℝ) * θ) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [anchoredAntideriv_apply, intervalIntegral.integral_comp_mul_left Real.cos hn',
    mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]

private lemma integral_cos_nat_mul_sin_nat_mul_two_pi (n₁ n₂ : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n₁ : ℝ) * θ) * Real.sin ((n₂ : ℝ) * θ) = 0 := by
  let kAdd : ℤ := (n₂ : ℤ) + n₁
  let kSub : ℤ := (n₂ : ℤ) - n₁
  have hfun : (fun θ : ℝ ↦ Real.cos ((n₁ : ℝ) * θ) * Real.sin ((n₂ : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * (Real.sin ((kAdd : ℝ) * θ) + Real.sin ((kSub : ℝ) * θ)) := by
    funext θ
    have hkAdd : (kAdd : ℝ) * θ = (n₂ : ℝ) * θ + (n₁ : ℝ) * θ := by
      dsimp [kAdd]; push_cast; ring
    have hkSub : (kSub : ℝ) * θ = (n₂ : ℝ) * θ - (n₁ : ℝ) * θ := by
      dsimp [kSub]; push_cast; ring
    rw [hkAdd, hkSub, Real.sin_add, Real.sin_sub]
    ring
  have hi_add : IntervalIntegrable (fun θ ↦ Real.sin ((kAdd : ℝ) * θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_sub : IntervalIntegrable (fun θ ↦ Real.sin ((kSub : ℝ) * θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hz_add : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((kAdd : ℝ) * θ) = 0 := by
    by_cases hm : kAdd = 0
    · simp [hm]
    · exact integral_sin_int_mul_two_pi hm
  have hz_sub : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((kSub : ℝ) * θ) = 0 := by
    by_cases hm : kSub = 0
    · simp [hm]
    · exact integral_sin_int_mul_two_pi hm
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_add hi_sub,
    hz_add, hz_sub, add_zero, mul_zero]

private lemma integral_cos_nat_mul_cos_nat_mul_two_pi (n₁ : ℕ) {n₂ : ℕ} (hn₂ : n₂ ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n₁ : ℝ) * θ) * Real.cos ((n₂ : ℝ) * θ) =
      if n₁ = n₂ then Real.pi else 0 := by
  let kSub : ℤ := (n₁ : ℤ) - n₂
  let kAdd : ℤ := (n₁ : ℤ) + n₂
  have hfun : (fun θ : ℝ ↦ Real.cos ((n₁ : ℝ) * θ) * Real.cos ((n₂ : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * (Real.cos ((kSub : ℝ) * θ) + Real.cos ((kAdd : ℝ) * θ)) := by
    funext θ
    have hkSub : (kSub : ℝ) * θ = (n₁ : ℝ) * θ - (n₂ : ℝ) * θ := by
      dsimp [kSub]; push_cast; ring
    have hkAdd : (kAdd : ℝ) * θ = (n₁ : ℝ) * θ + (n₂ : ℝ) * θ := by
      dsimp [kAdd]; push_cast; ring
    rw [hkSub, hkAdd, Real.cos_sub, Real.cos_add]
    ring
  have hsum_ne : kAdd ≠ 0 := by dsimp [kAdd]; omega
  have hz_add : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((kAdd : ℝ) * θ) = 0 :=
    integral_cos_int_mul_two_pi hsum_ne
  have hi_sub : IntervalIntegrable (fun θ ↦ Real.cos ((kSub : ℝ) * θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_add : IntervalIntegrable (fun θ ↦ Real.cos ((kAdd : ℝ) * θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_sub hi_add,
    hz_add, add_zero]
  split_ifs with heq
  · have hk0 : kSub = 0 := by dsimp [kSub]; omega
    simp [hk0]
  · have hsub_ne : kSub ≠ 0 := by dsimp [kSub]; omega
    rw [integral_cos_int_mul_two_pi hsub_ne, mul_zero]

private lemma integral_sin_nat_mul_sin_nat_mul_two_pi (n₁ : ℕ) {n₂ : ℕ} (hn₂ : n₂ ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n₁ : ℝ) * θ) * Real.sin ((n₂ : ℝ) * θ) =
      if n₁ = n₂ then Real.pi else 0 := by
  let kSub : ℤ := (n₁ : ℤ) - n₂
  let kAdd : ℤ := (n₁ : ℤ) + n₂
  have hfun : (fun θ : ℝ ↦ Real.sin ((n₁ : ℝ) * θ) * Real.sin ((n₂ : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * (Real.cos ((kSub : ℝ) * θ) - Real.cos ((kAdd : ℝ) * θ)) := by
    funext θ
    have hkSub : (kSub : ℝ) * θ = (n₁ : ℝ) * θ - (n₂ : ℝ) * θ := by
      dsimp [kSub]; push_cast; ring
    have hkAdd : (kAdd : ℝ) * θ = (n₁ : ℝ) * θ + (n₂ : ℝ) * θ := by
      dsimp [kAdd]; push_cast; ring
    rw [hkSub, hkAdd, Real.cos_sub, Real.cos_add]
    ring
  have hsum_ne : kAdd ≠ 0 := by dsimp [kAdd]; omega
  have hz_add : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((kAdd : ℝ) * θ) = 0 :=
    integral_cos_int_mul_two_pi hsum_ne
  have hi_sub : IntervalIntegrable (fun θ ↦ Real.cos ((kSub : ℝ) * θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_add : IntervalIntegrable (fun θ ↦ Real.cos ((kAdd : ℝ) * θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi_sub hi_add,
    hz_add, sub_zero]
  split_ifs with heq
  · have hk0 : kSub = 0 := by dsimp [kSub]; omega
    simp [hk0]
  · have hsub_ne : kSub ≠ 0 := by dsimp [kSub]; omega
    rw [integral_cos_int_mul_two_pi hsub_ne, mul_zero]

/-- Harmonic interaction of two sine harmonics over $[0, 2\pi]$ vanishes identically. -/
theorem iteratedInteraction_sin_sin {n₁ : ℕ} (hn₁ : n₁ ≠ 0) (n₂ : ℕ) :
    iteratedInteraction (2 * Real.pi)
      (fun θ ↦ Real.sin ((n₁ : ℝ) * θ)) (fun θ ↦ Real.sin ((n₂ : ℝ) * θ)) = 0 := by
  have hfun : (fun θ : ℝ ↦ anchoredAntideriv (fun τ ↦ Real.sin ((n₁ : ℝ) * τ)) θ *
      Real.sin ((n₂ : ℝ) * θ)) =
      fun θ ↦ (n₁ : ℝ)⁻¹ * Real.sin ((n₂ : ℝ) * θ) -
        (n₁ : ℝ)⁻¹ * (Real.cos ((n₁ : ℝ) * θ) * Real.sin ((n₂ : ℝ) * θ)) := by
    funext θ
    rw [anchoredAntideriv_sin_nat_mul hn₁]
    ring
  have hi₁ : IntervalIntegrable (fun θ ↦ (n₁ : ℝ)⁻¹ * Real.sin ((n₂ : ℝ) * θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun θ ↦ (n₁ : ℝ)⁻¹ *
      (Real.cos ((n₁ : ℝ) * θ) * Real.sin ((n₂ : ℝ) * θ)))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [iteratedInteraction_apply]
  rw [hfun, intervalIntegral.integral_sub hi₁ hi₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_nat_mul_two_pi n₂, integral_cos_nat_mul_sin_nat_mul_two_pi n₁ n₂]
  ring

/-- Harmonic interaction of two cosine harmonics over $[0, 2\pi]$ vanishes identically. -/
theorem iteratedInteraction_cos_cos {n₁ : ℕ} (hn₁ : n₁ ≠ 0) (n₂ : ℕ) :
    iteratedInteraction (2 * Real.pi)
      (fun θ ↦ Real.cos ((n₁ : ℝ) * θ)) (fun θ ↦ Real.cos ((n₂ : ℝ) * θ)) = 0 := by
  have hfun : (fun θ : ℝ ↦ anchoredAntideriv (fun τ ↦ Real.cos ((n₁ : ℝ) * τ)) θ *
      Real.cos ((n₂ : ℝ) * θ)) =
      fun θ ↦ (n₁ : ℝ)⁻¹ * (Real.cos ((n₂ : ℝ) * θ) * Real.sin ((n₁ : ℝ) * θ)) := by
    funext θ
    rw [anchoredAntideriv_cos_nat_mul hn₁]
    ring
  rw [iteratedInteraction_apply]
  rw [hfun, intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_sin_nat_mul_two_pi n₂ n₁, mul_zero]

/-- Harmonic interaction of $\sin(n_1 \cdot)$ followed by $\cos(n_2 \cdot)$ over $[0, 2\pi]$:
$-\pi / n_1$ when $n_1 = n_2$ and $0$ when $n_1 \neq n_2$. -/
theorem iteratedInteraction_sin_cos {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    iteratedInteraction (2 * Real.pi)
      (fun θ ↦ Real.sin ((n₁ : ℝ) * θ)) (fun θ ↦ Real.cos ((n₂ : ℝ) * θ)) =
      if n₁ = n₂ then -(Real.pi / (n₁ : ℝ)) else 0 := by
  have hfun : (fun θ : ℝ ↦ anchoredAntideriv (fun τ ↦ Real.sin ((n₁ : ℝ) * τ)) θ *
      Real.cos ((n₂ : ℝ) * θ)) =
      fun θ ↦ (n₁ : ℝ)⁻¹ * Real.cos ((n₂ : ℝ) * θ) -
        (n₁ : ℝ)⁻¹ * (Real.cos ((n₁ : ℝ) * θ) * Real.cos ((n₂ : ℝ) * θ)) := by
    funext θ
    rw [anchoredAntideriv_sin_nat_mul hn₁]
    ring
  have hi₁ : IntervalIntegrable (fun θ ↦ (n₁ : ℝ)⁻¹ * Real.cos ((n₂ : ℝ) * θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun θ ↦ (n₁ : ℝ)⁻¹ *
      (Real.cos ((n₁ : ℝ) * θ) * Real.cos ((n₂ : ℝ) * θ)))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [iteratedInteraction_apply]
  rw [hfun, intervalIntegral.integral_sub hi₁ hi₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_two_pi hn₂, integral_cos_nat_mul_cos_nat_mul_two_pi n₁ hn₂]
  split_ifs <;> ring

/-- Harmonic interaction of $\cos(n_1 \cdot)$ followed by $\sin(n_2 \cdot)$ over $[0, 2\pi]$:
$\pi / n_1$ when $n_1 = n_2$ and $0$ when $n_1 \neq n_2$. -/
theorem iteratedInteraction_cos_sin {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    iteratedInteraction (2 * Real.pi)
      (fun θ ↦ Real.cos ((n₁ : ℝ) * θ)) (fun θ ↦ Real.sin ((n₂ : ℝ) * θ)) =
      if n₁ = n₂ then Real.pi / (n₁ : ℝ) else 0 := by
  have hfun : (fun θ : ℝ ↦ anchoredAntideriv (fun τ ↦ Real.cos ((n₁ : ℝ) * τ)) θ *
      Real.sin ((n₂ : ℝ) * θ)) =
      fun θ ↦ (n₁ : ℝ)⁻¹ * (Real.sin ((n₁ : ℝ) * θ) * Real.sin ((n₂ : ℝ) * θ)) := by
    funext θ
    rw [anchoredAntideriv_cos_nat_mul hn₁]
    ring
  rw [iteratedInteraction_apply]
  rw [hfun, intervalIntegral.integral_const_mul,
    integral_sin_nat_mul_sin_nat_mul_two_pi n₁ hn₂]
  split_ifs <;> ring

end HarmonicInteractionTable

end PaperLib.ODE
