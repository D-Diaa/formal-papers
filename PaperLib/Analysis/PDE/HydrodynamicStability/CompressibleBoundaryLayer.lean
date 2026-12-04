module

public import PaperLib.Analysis.Sobolev.WeightedHalfLine
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Linearized Compressible Boundary Layer Stability

This module formalizes the foundational objects and exact normal-mode reduction for the
two-dimensional linearized compressible Navier--Stokes (LCNS) equations around a steady
subsonic boundary layer shear flow profile $U_s(Y)$ on the half-line $Y \in [0, \infty)$:

1. **Boundary layer shear flow profile** (`IsBoundaryLayerProfile`): a $C^4$ shear profile
   $U_s \colon [0, \infty) \to [0, 1]$ with $U_s(0) = 0$, $U_s'(0) > 0$, $0 < U_s(Y) < 1$
   for $Y > 0$, $\lim_{Y \to +\infty} U_s(Y) = 1$, and exponential convergence of $U_s - 1$
   and its first four derivatives in $L^\infty_{\eta_0}(\mathbb{R}_+)$, witnessed by the
   asymptotic suction profile $U_s(Y) = 1 - e^{-Y}$ (`isBoundaryLayerProfile_one_sub_exp`).
2. **Subsonic compressibility coefficient and spectral parameters** (`machCoeff`, `machCoeffInf`,
   `viscousParam`, `farFieldDecayRate`): the compressibility factor
   $A(Y) = 1 - m^2 (U_s(Y) - c)^2$, its far-field limit $A_\infty = 1 - m^2 (1 - c)^2$, the
   viscous parameter $\varepsilon = \sqrt{\nu}/(i\alpha)$, and the far-field decay rate
   $\beta = \alpha A_\infty^{1/2}$, together with uniform subsonic lower and upper bounds in
   the spectral neighborhood of $c = 0$ and exponential decay of $A - A_\infty$.
3. **Linearized compressible Navier--Stokes operator and normal-mode reduction** (`divAlpha`,
   `lcnsOp`, `SatisfiesLCNSMode`, `SatisfiesNoSlipBC`, `normalModePhase`, `normalModeWave`,
   `SatisfiesLCNSPDE`, `normalModeWave_satisfiesLCNSPDE`): proof that any regular normal-mode
   solution $(\rho, u, v)$ of the steady LCNS ODE system with no-slip boundary conditions yields
   an exact real-valued space-time solution of the full linearized compressible Navier--Stokes
   PDE via
   $W_f(t, x, y) = 2\,\mathrm{Re}\bigl(f(y/\sqrt{\nu}) e^{i\alpha(x - ct)/\sqrt{\nu}}\bigr)$.

All results are proved under standard Lean axioms.

## Main declarations

* `HydrodynamicStability.IsBoundaryLayerProfile`,
  `HydrodynamicStability.isBoundaryLayerProfile_one_sub_exp`: boundary layer shear flow
  profile predicate, field accessors, and explicit exponential suction profile witness.
* `HydrodynamicStability.machCoeff`, `HydrodynamicStability.machCoeffInf`,
  `HydrodynamicStability.viscousParam`, `HydrodynamicStability.farFieldDecayRate`:
  compressibility coefficient, far-field limit, viscous parameter, and far-field decay rate.
* `HydrodynamicStability.machCoeff_real_bounds`,
  `HydrodynamicStability.exists_machCoeff_uniform_bounds`,
  `HydrodynamicStability.memExpWeightedLinfty_machCoeff_sub_inf`,
  `HydrodynamicStability.machCoeffInf_re_pos_and_im_nonneg`,
  `HydrodynamicStability.exists_farFieldDecayRate_bounds`: uniform subsonic estimates and
  far-field spectral decay bounds.
* `HydrodynamicStability.divAlpha`, `HydrodynamicStability.lcnsOp`,
  `HydrodynamicStability.SatisfiesLCNSMode`, `HydrodynamicStability.SatisfiesNoSlipBC`:
  Fourier-mode divergence, linearized compressible Navier--Stokes ODE operator, and no-slip
  boundary conditions.
* `HydrodynamicStability.normalModePhase`, `HydrodynamicStability.normalModeWave`,
  `HydrodynamicStability.SatisfiesLCNSPDE`,
  `HydrodynamicStability.normalModeWave_satisfiesLCNSPDE`: real space-time normal-mode ansatz
  and exact reduction from the LCNS normal-mode system to the linearized compressible
  Navier--Stokes PDE.
-/

namespace HydrodynamicStability

open ExpWeightedHalfLine

public section

/-! ### Boundary layer shear flow profile -/

/-- A steady boundary layer shear flow profile `U_s : ℝ → ℝ` with exponential convergence rate
`η₀ > 0` on the half-line `[0, ∞)`: `U_s(0) = 0`, `U_s(Y) ∈ (0, 1)` for `Y > 0`,
`U_s(Y) → 1` as `Y → +∞`, `U_s'(0) > 0`, `U_s` is `C^4` on `[0, ∞)`, and every derivative of
`U_s - 1` up to order `4` lies in $L^\infty_{\eta_0}(\mathbb{R}_+)$. -/
def IsBoundaryLayerProfile (η₀ : ℝ) (U_s : ℝ → ℝ) : Prop :=
  0 < η₀ ∧
  U_s 0 = 0 ∧
  Filter.Tendsto U_s Filter.atTop (nhds 1) ∧
  (∀ Y : ℝ, 0 < Y → 0 < U_s Y ∧ U_s Y < 1) ∧
  0 < deriv U_s 0 ∧
  ContDiffOn ℝ 4 U_s (Set.Ici (0 : ℝ)) ∧
  (∀ k : ℕ, k ≤ 4 →
    ExpWeightedHalfLine.MemExpWeightedLinfty η₀ (iteratedDeriv k (fun Y ↦ U_s Y - 1)))

theorem isBoundaryLayerProfile_def (η₀ : ℝ) (U_s : ℝ → ℝ) :
    IsBoundaryLayerProfile η₀ U_s =
      (0 < η₀ ∧
        U_s 0 = 0 ∧
        Filter.Tendsto U_s Filter.atTop (nhds 1) ∧
        (∀ Y : ℝ, 0 < Y → 0 < U_s Y ∧ U_s Y < 1) ∧
        0 < deriv U_s 0 ∧
        ContDiffOn ℝ 4 U_s (Set.Ici (0 : ℝ)) ∧
        (∀ k : ℕ, k ≤ 4 →
          ExpWeightedHalfLine.MemExpWeightedLinfty η₀ (iteratedDeriv k (fun Y ↦ U_s Y - 1)))) := by
  rfl

@[simp]
theorem isBoundaryLayerProfile_iff (η₀ : ℝ) (U_s : ℝ → ℝ) :
    IsBoundaryLayerProfile η₀ U_s ↔
      0 < η₀ ∧
      U_s 0 = 0 ∧
      Filter.Tendsto U_s Filter.atTop (nhds 1) ∧
      (∀ Y : ℝ, 0 < Y → 0 < U_s Y ∧ U_s Y < 1) ∧
      0 < deriv U_s 0 ∧
      ContDiffOn ℝ 4 U_s (Set.Ici (0 : ℝ)) ∧
      (∀ k : ℕ, k ≤ 4 →
        ExpWeightedHalfLine.MemExpWeightedLinfty η₀ (iteratedDeriv k (fun Y ↦ U_s Y - 1))) := by
  rfl

/-- The exponential decay rate `η₀` of a boundary layer profile is strictly positive. -/
theorem IsBoundaryLayerProfile.eta_pos {η₀ : ℝ} {U_s : ℝ → ℝ}
    (h : IsBoundaryLayerProfile η₀ U_s) : 0 < η₀ :=
  h.1

/-- A boundary layer profile satisfies the no-slip wall condition `U_s 0 = 0`. -/
theorem IsBoundaryLayerProfile.zero {η₀ : ℝ} {U_s : ℝ → ℝ}
    (h : IsBoundaryLayerProfile η₀ U_s) : U_s 0 = 0 :=
  h.2.1

/-- A boundary layer profile tends to the normalized free-stream velocity `1` at `+∞`. -/
theorem IsBoundaryLayerProfile.tendsto_one {η₀ : ℝ} {U_s : ℝ → ℝ}
    (h : IsBoundaryLayerProfile η₀ U_s) : Filter.Tendsto U_s Filter.atTop (nhds 1) :=
  h.2.2.1

/-- A boundary layer profile takes values strictly in `(0, 1)` on `(0, ∞)`. -/
theorem IsBoundaryLayerProfile.mem_Ioo {η₀ : ℝ} {U_s : ℝ → ℝ}
    (h : IsBoundaryLayerProfile η₀ U_s) {Y : ℝ} (hY : 0 < Y) : 0 < U_s Y ∧ U_s Y < 1 :=
  h.2.2.2.1 Y hY

/-- A boundary layer profile is nonnegative on `[0, ∞)`. -/
theorem IsBoundaryLayerProfile.nonneg {η₀ : ℝ} {U_s : ℝ → ℝ}
    (h : IsBoundaryLayerProfile η₀ U_s) {Y : ℝ} (hY : 0 ≤ Y) : 0 ≤ U_s Y := by
  rcases eq_or_lt_of_le hY with rfl | hpos
  · exact le_of_eq h.zero.symm
  · exact (h.mem_Ioo hpos).1.le

/-- A boundary layer profile is bounded above by `1` on `[0, ∞)`. -/
theorem IsBoundaryLayerProfile.le_one {η₀ : ℝ} {U_s : ℝ → ℝ}
    (h : IsBoundaryLayerProfile η₀ U_s) {Y : ℝ} (hY : 0 ≤ Y) : U_s Y ≤ 1 := by
  rcases eq_or_lt_of_le hY with rfl | hpos
  · rw [h.zero]; norm_num
  · exact (h.mem_Ioo hpos).2.le

/-- A boundary layer profile has strictly positive wall shear `U_s'(0) > 0`. -/
theorem IsBoundaryLayerProfile.deriv_zero_pos {η₀ : ℝ} {U_s : ℝ → ℝ}
    (h : IsBoundaryLayerProfile η₀ U_s) : 0 < deriv U_s 0 :=
  h.2.2.2.2.1

/-- A boundary layer profile is `C^4` on `[0, ∞)`. -/
theorem IsBoundaryLayerProfile.contDiffOn {η₀ : ℝ} {U_s : ℝ → ℝ}
    (h : IsBoundaryLayerProfile η₀ U_s) : ContDiffOn ℝ 4 U_s (Set.Ici (0 : ℝ)) :=
  h.2.2.2.2.2.1

/-- Every derivative of `U_s - 1` up to order `4` lies in $L^\infty_{\eta_0}(\mathbb{R}_+)$. -/
theorem IsBoundaryLayerProfile.memExpWeightedLinfty_sub_one {η₀ : ℝ} {U_s : ℝ → ℝ}
    (h : IsBoundaryLayerProfile η₀ U_s) {k : ℕ} (hk : k ≤ 4) :
    ExpWeightedHalfLine.MemExpWeightedLinfty η₀ (iteratedDeriv k (fun Y ↦ U_s Y - 1)) :=
  h.2.2.2.2.2.2 k hk

private theorem iteratedDeriv_neg_exp_neg :
    ∀ k : ℕ,
      iteratedDeriv k (fun Y : ℝ ↦ -Real.exp (-Y)) =
        fun Y : ℝ ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (-Y)
  | 0 => by
    ext Y
    simp [iteratedDeriv_zero]
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_neg_exp_neg k]
    ext Y
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-Y) * (-1)) Y := by
      simpa using (hasDerivAt_id Y).neg.exp
    have hprod :
        HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (-t))
          ((-1 : ℝ) ^ (k + 1) * (Real.exp (-Y) * (-1))) Y :=
      hexp.const_mul _
    rw [hprod.deriv, pow_succ]
    ring

/-- The asymptotic suction profile `Y ↦ 1 - Real.exp (-Y)` is a boundary layer shear flow
profile with decay rate `η₀ = 1`. -/
theorem isBoundaryLayerProfile_one_sub_exp :
    IsBoundaryLayerProfile 1 (fun Y ↦ 1 - Real.exp (-Y)) := by
  refine ⟨by norm_num, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · have hexp : Filter.Tendsto (fun Y : ℝ ↦ Real.exp (-Y)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    simpa using tendsto_const_nhds.sub hexp
  · intro Y hY
    have hlt : Real.exp (-Y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hY)
    have hpos : 0 < Real.exp (-Y) := Real.exp_pos (-Y)
    constructor <;> linarith
  · have hderiv : HasDerivAt (fun Y : ℝ ↦ 1 - Real.exp (-Y)) 1 0 := by
      have hexp : HasDerivAt (fun Y : ℝ ↦ Real.exp (-Y)) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
      simpa using hexp.const_sub (1 : ℝ)
    rw [hderiv.deriv]
    norm_num
  · exact (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  · intro k _
    have hsub : (fun Y : ℝ ↦ 1 - Real.exp (-Y) - 1) = fun Y : ℝ ↦ -Real.exp (-Y) := by
      ext Y; ring
    rw [hsub, iteratedDeriv_neg_exp_neg k]
    have hsmul :
        (fun Y : ℝ ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (-Y)) =
          ((-1 : ℝ) ^ (k + 1)) • (fun Y : ℝ ↦ Real.exp (-1 * Y)) := by
      ext Y; simp [smul_eq_mul]
    rw [hsmul]
    exact memExpWeightedLinfty_smul _ (memExpWeightedLinfty_exp_neg_real (le_refl 1))

/-! ### Subsonic compressibility coefficient and spectral parameters -/

/-- The subsonic compressibility coefficient $A(Y) = 1 - m^2 (U_s(Y) - c)^2$ associated with
Mach number `m`, shear profile `U_s`, and complex phase speed `c`. -/
def machCoeff (m : ℝ) (U_s : ℝ → ℝ) (c : ℂ) (Y : ℝ) : ℂ :=
  1 - (m : ℂ) ^ 2 * ((U_s Y : ℂ) - c) ^ 2

theorem machCoeff_def (m : ℝ) (U_s : ℝ → ℝ) (c : ℂ) :
    machCoeff m U_s c = fun Y ↦ 1 - (m : ℂ) ^ 2 * ((U_s Y : ℂ) - c) ^ 2 := by
  rfl

@[simp]
theorem machCoeff_apply (m : ℝ) (U_s : ℝ → ℝ) (c : ℂ) (Y : ℝ) :
    machCoeff m U_s c Y = 1 - (m : ℂ) ^ 2 * ((U_s Y : ℂ) - c) ^ 2 := by
  rfl

/-- At zero Mach number `m = 0`, the compressibility coefficient reduces identically to `1`. -/
theorem machCoeff_zero_mach (U_s : ℝ → ℝ) (c : ℂ) (Y : ℝ) :
    machCoeff 0 U_s c Y = 1 := by
  simp [machCoeff_apply]

/-- The far-field compressibility coefficient $A_\infty = 1 - m^2 (1 - c)^2$. -/
def machCoeffInf (m : ℝ) (c : ℂ) : ℂ :=
  1 - (m : ℂ) ^ 2 * (1 - c) ^ 2

theorem machCoeffInf_def (m : ℝ) :
    machCoeffInf m = fun c ↦ 1 - (m : ℂ) ^ 2 * (1 - c) ^ 2 := by
  rfl

@[simp]
theorem machCoeffInf_apply (m : ℝ) (c : ℂ) :
    machCoeffInf m c = 1 - (m : ℂ) ^ 2 * (1 - c) ^ 2 := by
  rfl

/-- At zero Mach number `m = 0`, the far-field compressibility coefficient equals `1`. -/
theorem machCoeffInf_zero_mach (c : ℂ) : machCoeffInf 0 c = 1 := by
  simp [machCoeffInf_apply]

/-- The viscous perturbation parameter $\varepsilon = \sqrt{\nu} / (i \alpha)$. -/
noncomputable def viscousParam (ν : ℝ) (α : ℂ) : ℂ :=
  (Real.sqrt ν : ℂ) / (Complex.I * α)

theorem viscousParam_def (ν : ℝ) :
    viscousParam ν = fun α ↦ (Real.sqrt ν : ℂ) / (Complex.I * α) := by
  rfl

@[simp]
theorem viscousParam_apply (ν : ℝ) (α : ℂ) :
    viscousParam ν α = (Real.sqrt ν : ℂ) / (Complex.I * α) := by
  rfl

/-- Multiplying the viscous parameter by `i * α` recovers `√ν` for every nonzero `α`. -/
theorem viscousParam_mul_I_mul_alpha {ν : ℝ} {α : ℂ} (hα : α ≠ 0) :
    viscousParam ν α * (Complex.I * α) = (Real.sqrt ν : ℂ) := by
  rw [viscousParam_apply, div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero hα)]

/-- The modulus of the viscous parameter equals `√ν / ‖α‖`. -/
theorem norm_viscousParam (ν : ℝ) (α : ℂ) :
    ‖viscousParam ν α‖ = Real.sqrt ν / ‖α‖ := by
  rw [viscousParam_apply, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ν)]

/-- The far-field exponential decay rate $\beta = \alpha A_\infty^{1/2}$ using the principal
complex square root. -/
noncomputable def farFieldDecayRate (m : ℝ) (α c : ℂ) : ℂ :=
  α * (machCoeffInf m c) ^ ((1 : ℂ) / 2)

theorem farFieldDecayRate_def (m : ℝ) (α : ℂ) :
    farFieldDecayRate m α = fun c ↦ α * (machCoeffInf m c) ^ ((1 : ℂ) / 2) := by
  rfl

@[simp]
theorem farFieldDecayRate_apply (m : ℝ) (α c : ℂ) :
    farFieldDecayRate m α c = α * (machCoeffInf m c) ^ ((1 : ℂ) / 2) := by
  rfl

/-- The square of the far-field decay rate satisfies $\beta^2 = \alpha^2 A_\infty$. -/
theorem farFieldDecayRate_sq (m : ℝ) (α c : ℂ) :
    (farFieldDecayRate m α c) ^ 2 = α ^ 2 * machCoeffInf m c := by
  rw [farFieldDecayRate_apply, mul_pow]
  congr 1
  set z : ℂ := machCoeffInf m c
  by_cases hz : z = 0
  · rw [hz, Complex.zero_cpow (by norm_num), zero_pow (by norm_num)]
  · rw [Complex.cpow_def_of_ne_zero hz, sq, ← Complex.exp_add]
    have hexp : Complex.log z * ((1 : ℂ) / 2) + Complex.log z * ((1 : ℂ) / 2) = Complex.log z := by
      ring
    rw [hexp, Complex.exp_log hz]

/-- At zero phase speed `c = 0`, the subsonic compressibility coefficient is real and lies in
`[1 - m^2, 1]` with `0 < 1 - m^2` whenever `0 ≤ m < 1` and `0 ≤ U_s Y ≤ 1`. -/
theorem machCoeff_real_bounds {m : ℝ} {U_s : ℝ → ℝ} {Y : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hU0 : 0 ≤ U_s Y) (hU1 : U_s Y ≤ 1) :
    0 < 1 - m ^ 2 ∧
      1 - m ^ 2 ≤ (machCoeff m U_s 0 Y).re ∧
      (machCoeff m U_s 0 Y).re ≤ 1 ∧
      (machCoeff m U_s 0 Y).im = 0 := by
  have hm_pos : 0 < 1 - m ^ 2 := by nlinarith
  have hval : machCoeff m U_s 0 Y = ((1 - m ^ 2 * (U_s Y) ^ 2 : ℝ) : ℂ) := by
    rw [machCoeff_apply]
    push_cast
    ring
  rw [hval, Complex.ofReal_re, Complex.ofReal_im]
  have hUsq0 : 0 ≤ (U_s Y) ^ 2 := sq_nonneg _
  have hUsq1 : (U_s Y) ^ 2 ≤ 1 := by nlinarith
  have hmsq : 0 ≤ m ^ 2 := sq_nonneg m
  refine ⟨hm_pos, by nlinarith, by nlinarith, rfl⟩

/-- Uniform subsonic lower and upper bounds on `machCoeff m U_s c Y` and its inverse in a small
spectral disk `‖c‖ ≤ δ` around `c = 0`. -/
theorem exists_machCoeff_uniform_bounds {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ∃ δ > 0, ∃ C > 1,
      ∀ (U_s : ℝ → ℝ), (∀ Y : ℝ, 0 ≤ Y → 0 ≤ U_s Y ∧ U_s Y ≤ 1) →
      ∀ (c : ℂ), ‖c‖ ≤ δ → ∀ (Y : ℝ), 0 ≤ Y →
        C⁻¹ ≤ (machCoeff m U_s c Y).re ∧
        C⁻¹ ≤ ‖machCoeff m U_s c Y‖ ∧
        ‖machCoeff m U_s c Y‖ ≤ C ∧
        machCoeff m U_s c Y ≠ 0 ∧
        ‖(machCoeff m U_s c Y)⁻¹‖ ≤ C := by
  have hm_pos : 0 < 1 - m ^ 2 := by nlinarith
  refine ⟨min 1 ((1 - m ^ 2) / 6), lt_min zero_lt_one (by linarith),
    max 2 (2 / (1 - m ^ 2)), lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro U_s hU c hc Y hY
  have hc1 : ‖c‖ ≤ 1 := hc.trans (min_le_left _ _)
  have hc6 : ‖c‖ ≤ (1 - m ^ 2) / 6 := hc.trans (min_le_right _ _)
  have hUY := hU Y hY
  have ⟨_, hreal_lo, hreal_hi, hreal_im⟩ := machCoeff_real_bounds hm0 hm1 hUY.1 hUY.2
  have hdiff_eq :
      machCoeff m U_s c Y - machCoeff m U_s 0 Y =
        (m : ℂ) ^ 2 * c * (2 * (U_s Y : ℂ) - c) := by
    simp only [machCoeff_apply]
    ring
  have hmsq_le : m ^ 2 ≤ 1 := by nlinarith
  have hdiff_norm : ‖machCoeff m U_s c Y - machCoeff m U_s 0 Y‖ ≤ (1 - m ^ 2) / 2 := by
    rw [hdiff_eq, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm0]
    have h2u : ‖2 * (U_s Y : ℂ) - c‖ ≤ 3 := by
      calc
        ‖2 * (U_s Y : ℂ) - c‖ ≤ ‖2 * (U_s Y : ℂ)‖ + ‖c‖ := norm_sub_le _ _
        _ = 2 * U_s Y + ‖c‖ := by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hUY.1]
        _ ≤ 3 := by linarith
    calc
      m ^ 2 * ‖c‖ * ‖2 * (U_s Y : ℂ) - c‖ ≤ 1 * ((1 - m ^ 2) / 6) * 3 := by
        gcongr
      _ = (1 - m ^ 2) / 2 := by ring
  have hre_diff :
      |(machCoeff m U_s c Y).re - (machCoeff m U_s 0 Y).re| ≤ (1 - m ^ 2) / 2 := by
    have hsub : (machCoeff m U_s c Y - machCoeff m U_s 0 Y).re =
        (machCoeff m U_s c Y).re - (machCoeff m U_s 0 Y).re := Complex.sub_re _ _
    rw [← hsub]
    exact (Complex.abs_re_le_norm _).trans hdiff_norm
  have hre_lb : (1 - m ^ 2) / 2 ≤ (machCoeff m U_s c Y).re := by
    have habs := abs_le.mp hre_diff
    linarith [hreal_lo]
  have hC_inv : (max 2 (2 / (1 - m ^ 2)))⁻¹ ≤ (1 - m ^ 2) / 2 := by
    have hle : 2 / (1 - m ^ 2) ≤ max 2 (2 / (1 - m ^ 2)) := le_max_right _ _
    have hpos : 0 < 2 / (1 - m ^ 2) := div_pos zero_lt_two hm_pos
    calc
      (max 2 (2 / (1 - m ^ 2)))⁻¹ ≤ (2 / (1 - m ^ 2))⁻¹ :=
        inv_anti₀ hpos hle
      _ = (1 - m ^ 2) / 2 := by field_simp
  have hre_ge : (max 2 (2 / (1 - m ^ 2)))⁻¹ ≤ (machCoeff m U_s c Y).re :=
    hC_inv.trans hre_lb
  have hnorm_ge : (max 2 (2 / (1 - m ^ 2)))⁻¹ ≤ ‖machCoeff m U_s c Y‖ :=
    hre_ge.trans (Complex.re_le_norm _)
  have hnorm0 : ‖machCoeff m U_s 0 Y‖ ≤ 1 := by
    have hval : machCoeff m U_s 0 Y = ((machCoeff m U_s 0 Y).re : ℂ) :=
      Complex.ext rfl (by simpa using hreal_im)
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by linarith [hreal_lo])]
    exact hreal_hi
  have hnorm_le : ‖machCoeff m U_s c Y‖ ≤ max 2 (2 / (1 - m ^ 2)) := by
    calc
      ‖machCoeff m U_s c Y‖
          = ‖(machCoeff m U_s c Y - machCoeff m U_s 0 Y) + machCoeff m U_s 0 Y‖ := by ring_nf
      _ ≤ ‖machCoeff m U_s c Y - machCoeff m U_s 0 Y‖ + ‖machCoeff m U_s 0 Y‖ :=
        norm_add_le _ _
      _ ≤ (1 - m ^ 2) / 2 + 1 := add_le_add hdiff_norm hnorm0
      _ ≤ 2 := by nlinarith
      _ ≤ max 2 (2 / (1 - m ^ 2)) := le_max_left _ _
  have hC_pos : 0 < max 2 (2 / (1 - m ^ 2)) := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hne : machCoeff m U_s c Y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_ge
    linarith [inv_pos.mpr hC_pos]
  have hinv_le : ‖(machCoeff m U_s c Y)⁻¹‖ ≤ max 2 (2 / (1 - m ^ 2)) := by
    rw [norm_inv]
    have := inv_anti₀ (inv_pos.mpr hC_pos) hnorm_ge
    rwa [inv_inv] at this
  exact ⟨hre_ge, hnorm_ge, hnorm_le, hne, hinv_le⟩

/-- For any boundary layer profile `U_s`, the difference `A(Y) - A_∞` decays exponentially in
$L^\infty_{\eta_0}(\mathbb{R}_+; \mathbb{C})$. -/
theorem memExpWeightedLinfty_machCoeff_sub_inf {η₀ m : ℝ} {U_s : ℝ → ℝ} {c : ℂ}
    (hU : IsBoundaryLayerProfile η₀ U_s) :
    ExpWeightedHalfLine.MemExpWeightedLinfty η₀
      (fun Y : ℝ ↦ machCoeff m U_s c Y - machCoeffInf m c) := by
  have hsub : ExpWeightedHalfLine.MemExpWeightedLinfty η₀ (fun Y : ℝ ↦ U_s Y - 1) := by
    simpa [iteratedDeriv_zero] using hU.memExpWeightedLinfty_sub_one (Nat.zero_le 4)
  rw [memExpWeightedLinfty_iff]
  refine ⟨m ^ 2 * (2 + 2 * ‖c‖) * expWeightedLinftyNorm η₀ (fun Y ↦ U_s Y - 1), fun Y hY ↦ ?_⟩
  have hfac :
      machCoeff m U_s c Y - machCoeffInf m c =
        -((m : ℂ) ^ 2) * ((U_s Y - 1 : ℝ) : ℂ) * ((U_s Y : ℂ) + 1 - 2 * c) := by
    simp only [machCoeff_apply, machCoeffInf_apply]
    push_cast
    ring
  have hU0 := hU.nonneg hY
  have hU1 := hU.le_one hY
  have hbd_mid : ‖(U_s Y : ℂ) + 1 - 2 * c‖ ≤ 2 + 2 * ‖c‖ := by
    calc
      ‖(U_s Y : ℂ) + 1 - 2 * c‖ ≤ ‖(U_s Y : ℂ) + 1‖ + ‖2 * c‖ := norm_sub_le _ _
      _ ≤ (‖(U_s Y : ℂ)‖ + ‖(1 : ℂ)‖) + ‖2 * c‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = U_s Y + 1 + 2 * ‖c‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hU0, norm_one, norm_mul, Complex.norm_ofNat]
      _ ≤ 2 + 2 * ‖c‖ := by linarith
  have hnorm_eq :
      ‖machCoeff m U_s c Y - machCoeffInf m c‖ =
        m ^ 2 * ‖U_s Y - 1‖ * ‖(U_s Y : ℂ) + 1 - 2 * c‖ := by
    rw [hfac, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hwt := mul_norm_le_expWeightedLinftyNorm hsub hY
  calc
    Real.exp (η₀ * Y) * ‖machCoeff m U_s c Y - machCoeffInf m c‖
        = m ^ 2 * ‖(U_s Y : ℂ) + 1 - 2 * c‖ * (Real.exp (η₀ * Y) * ‖U_s Y - 1‖) := by
      rw [hnorm_eq]; ring
    _ ≤ m ^ 2 * (2 + 2 * ‖c‖) * expWeightedLinftyNorm η₀ (fun Y ↦ U_s Y - 1) := by
      have hnonneg1 : 0 ≤ m ^ 2 * ‖(U_s Y : ℂ) + 1 - 2 * c‖ :=
        mul_nonneg (sq_nonneg m) (norm_nonneg _)
      have hnonneg2 : 0 ≤ Real.exp (η₀ * Y) * ‖U_s Y - 1‖ :=
        mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hbd_mid (sq_nonneg m)) hwt hnonneg2
        (mul_nonneg (sq_nonneg m) (by linarith [norm_nonneg c]))

/-- For subsonic `0 ≤ m < 1`, in a small disk `‖c‖ ≤ δ` intersected with the upper half-plane
`0 < c.im`, the far-field compressibility coefficient satisfies
`(1 - m^2) / 2 ≤ (machCoeffInf m c).re` and `0 ≤ (machCoeffInf m c).im` (with strict positivity
when `0 < m`). -/
theorem machCoeffInf_re_pos_and_im_nonneg {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ∃ δ > 0, ∀ c : ℂ, ‖c‖ ≤ δ → 0 < c.im →
      (1 - m ^ 2) / 2 ≤ (machCoeffInf m c).re ∧
      0 ≤ (machCoeffInf m c).im ∧
      (0 < m → 0 < (machCoeffInf m c).im) := by
  have hm_pos : 0 < 1 - m ^ 2 := by nlinarith
  refine ⟨min (1 / 2) ((1 - m ^ 2) / 6), lt_min (by norm_num) (by linarith), ?_⟩
  intro c hc hcim
  have hchalf : ‖c‖ ≤ 1 / 2 := hc.trans (min_le_left _ _)
  have hc6 : ‖c‖ ≤ (1 - m ^ 2) / 6 := hc.trans (min_le_right _ _)
  have hre_abs : |c.re| ≤ 1 / 2 := (Complex.abs_re_le_norm c).trans hchalf
  have h1sub : 1 / 2 ≤ 1 - c.re := by linarith [(abs_le.mp hre_abs).2]
  have hre_eq :
      (machCoeffInf m c).re = 1 - m ^ 2 * ((1 - c.re) ^ 2 - c.im ^ 2) := by
    simp only [machCoeffInf_apply, sq, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im]
    ring
  have him_eq : (machCoeffInf m c).im = 2 * m ^ 2 * (1 - c.re) * c.im := by
    simp only [machCoeffInf_apply, sq, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re]
    ring
  have hcre_le6 : |c.re| ≤ (1 - m ^ 2) / 6 := (Complex.abs_re_le_norm c).trans hc6
  have hcre_abs_le1 : |c.re| ≤ 1 := hre_abs.trans (by norm_num)
  have hsq_bound : (1 - c.re) ^ 2 ≤ 1 + 3 * |c.re| := by
    have h1 : -c.re ≤ |c.re| := neg_le_abs c.re
    have h2 : c.re ^ 2 ≤ |c.re| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg c.re]
    nlinarith
  have hre_ge : (1 - m ^ 2) / 2 ≤ (machCoeffInf m c).re := by
    rw [hre_eq]
    have hmsq : 0 ≤ m ^ 2 := sq_nonneg m
    have hmsq1 : m ^ 2 ≤ 1 := by nlinarith
    have h1 : m ^ 2 * (1 - c.re) ^ 2 ≤ m ^ 2 * (1 + 3 * |c.re|) :=
      mul_le_mul_of_nonneg_left hsq_bound hmsq
    have h2 : m ^ 2 * (3 * |c.re|) ≤ 3 * |c.re| := by nlinarith [abs_nonneg c.re]
    nlinarith [sq_nonneg c.im]
  refine ⟨hre_ge, ?_, ?_⟩
  · rw [him_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg m)) (by linarith)) hcim.le
  · intro hm_strict
    rw [him_eq]
    exact mul_pos (mul_pos (mul_pos zero_lt_two (pow_pos hm_strict 2)) (by linarith)) hcim

/-- Sectorial real-part lower bound and modulus comparability for the far-field decay rate
`β = α * A_∞^{1/2}` at subsonic Mach numbers `0 ≤ m < 1`. -/
theorem exists_farFieldDecayRate_bounds {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ∃ δ > 0, ∃ C₀ > 0, ∃ C > 1,
      ∀ α c : ℂ, ‖c‖ ≤ δ → 0 < c.im → 0 < α.re → C₀ * |α.im| ≤ α.re →
        C⁻¹ * ‖α‖ ≤ (farFieldDecayRate m α c).re ∧
        (farFieldDecayRate m α c).re ≤ ‖farFieldDecayRate m α c‖ ∧
        ‖farFieldDecayRate m α c‖ ≤ C * ‖α‖ := by
  have hm_pos : 0 < 1 - m ^ 2 := by nlinarith
  set δ : ℝ := min (1 / 2) ((1 - m ^ 2) / 6)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  set r₀ : ℝ := Real.sqrt ((1 - m ^ 2) / 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
  set C : ℝ := max 2 (8 / r₀)
  have hC_gt1 : 1 < C := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  refine ⟨δ, hδ_pos, 4, by norm_num, C, hC_gt1, ?_⟩
  intro α c hc hcim hαre hsector
  have hchalf : ‖c‖ ≤ 1 / 2 := hc.trans (min_le_left _ _)
  have hc6 : ‖c‖ ≤ (1 - m ^ 2) / 6 := hc.trans (min_le_right _ _)
  set A : ℂ := machCoeffInf m c
  set w : ℂ := A ^ ((1 : ℂ) / 2)
  have hA_re_ge : (1 - m ^ 2) / 2 ≤ A.re := by
    have hre_abs : |c.re| ≤ 1 / 2 := (Complex.abs_re_le_norm c).trans hchalf
    have hcre_le6 : |c.re| ≤ (1 - m ^ 2) / 6 := (Complex.abs_re_le_norm c).trans hc6
    have hre_eq : A.re = 1 - m ^ 2 * ((1 - c.re) ^ 2 - c.im ^ 2) := by
      simp only [A, machCoeffInf_apply, sq, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im]
      ring
    have hsq_bound : (1 - c.re) ^ 2 ≤ 1 + 3 * |c.re| := by
      have h1 : -c.re ≤ |c.re| := neg_le_abs c.re
      have h2 : c.re ^ 2 ≤ |c.re| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg c.re]
      nlinarith
    rw [hre_eq]
    have hmsq : 0 ≤ m ^ 2 := sq_nonneg m
    have hmsq1 : m ^ 2 ≤ 1 := by nlinarith
    have h1 : m ^ 2 * (1 - c.re) ^ 2 ≤ m ^ 2 * (1 + 3 * |c.re|) :=
      mul_le_mul_of_nonneg_left hsq_bound hmsq
    have h2 : m ^ 2 * (3 * |c.re|) ≤ 3 * |c.re| := by nlinarith [abs_nonneg c.re]
    nlinarith [sq_nonneg c.im]
  have hA_re_pos : 0 < A.re := lt_of_lt_of_le (by linarith) hA_re_ge
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hA_re_pos
    exact lt_irrefl 0 hA_re_pos
  have hA_norm_ge : (1 - m ^ 2) / 2 ≤ ‖A‖ := hA_re_ge.trans (Complex.re_le_norm A)
  have hA_norm_le : ‖A‖ ≤ 4 := by
    have h1mc : ‖1 - c‖ ≤ 3 / 2 := by
      calc
        ‖1 - c‖ ≤ ‖(1 : ℂ)‖ + ‖c‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith
        _ = 3 / 2 := by norm_num
    have hmsq1 : m ^ 2 ≤ 1 := by nlinarith
    calc
      ‖A‖ = ‖1 - (m : ℂ) ^ 2 * (1 - c) ^ 2‖ := rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖(m : ℂ) ^ 2 * (1 - c) ^ 2‖ := norm_sub_le _ _
      _ = 1 + m ^ 2 * ‖1 - c‖ ^ 2 := by
        rw [norm_one, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm0]
      _ ≤ 1 + 1 * (3 / 2) ^ 2 := by gcongr
      _ ≤ 4 := by norm_num
  have hw_sq : w ^ 2 = A := by
    rw [show w = A ^ ((1 : ℂ) / 2) from rfl, Complex.cpow_def_of_ne_zero hA_ne, sq,
      ← Complex.exp_add]
    have hexp : Complex.log A * ((1 : ℂ) / 2) + Complex.log A * ((1 : ℂ) / 2) = Complex.log A := by
      ring
    rw [hexp, Complex.exp_log hA_ne]
  have hw_norm_sq : ‖w‖ ^ 2 = ‖A‖ := by
    rw [← norm_pow, hw_sq]
  have hw_norm_eq : ‖w‖ = Real.sqrt ‖A‖ := by
    rw [← Real.sqrt_sq (norm_nonneg w), hw_norm_sq]
  have hw_norm_ge : r₀ ≤ ‖w‖ := by
    rw [hw_norm_eq]
    exact Real.sqrt_le_sqrt hA_norm_ge
  have hw_norm_le : ‖w‖ ≤ 2 := by
    rw [hw_norm_eq]
    calc
      Real.sqrt ‖A‖ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hA_norm_le
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw_re_eq : w.re = ‖w‖ * Real.cos (A.arg / 2) := by
    have hw_def : w = Complex.exp (Complex.log A * ((1 : ℂ) / 2)) :=
      Complex.cpow_def_of_ne_zero hA_ne ((1 : ℂ) / 2)
    have hlog_re : (Complex.log A * ((1 : ℂ) / 2)).re = Real.log ‖A‖ / 2 := by
      rw [Complex.mul_re, Complex.log_re, Complex.log_im]
      norm_num
      ring
    have hlog_im : (Complex.log A * ((1 : ℂ) / 2)).im = A.arg / 2 := by
      rw [Complex.mul_im, Complex.log_re, Complex.log_im]
      norm_num
      ring
    have hexp_norm : Real.exp (Real.log ‖A‖ / 2) = ‖w‖ := by
      rw [hw_def, Complex.norm_exp, hlog_re]
    calc
      w.re = (Complex.exp (Complex.log A * ((1 : ℂ) / 2))).re := by rw [hw_def]
      _ = Real.exp (Real.log ‖A‖ / 2) * Real.cos (A.arg / 2) := by
        rw [Complex.exp_re, hlog_re, hlog_im]
      _ = ‖w‖ * Real.cos (A.arg / 2) := by rw [hexp_norm]
  have harg_bd : |A.arg / 2| ≤ Real.pi / 3 := by
    have hlt : |A.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hA_re_pos)
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [Real.pi_pos]
  have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos (A.arg / 2) := by
    rw [← Real.cos_abs (A.arg / 2), ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg_bd
  have hw_re_ge : (1 / 2) * ‖w‖ ≤ w.re := by
    rw [hw_re_eq]
    nlinarith [norm_nonneg w]
  have hw_im_le : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hα_norm_le : ‖α‖ ≤ 2 * α.re := by
    calc
      ‖α‖ ≤ |α.re| + |α.im| := Complex.norm_le_abs_re_add_abs_im α
      _ = α.re + |α.im| := by rw [abs_of_pos hαre]
      _ ≤ 2 * α.re := by linarith
  have hprod_re : (1 / 8) * r₀ * ‖α‖ ≤ (α * w).re := by
    rw [Complex.mul_re]
    have h1 : α.im * w.im ≤ |α.im| * ‖w‖ := by
      calc
        α.im * w.im ≤ |α.im * w.im| := le_abs_self _
        _ = |α.im| * |w.im| := abs_mul _ _
        _ ≤ |α.im| * ‖w‖ := mul_le_mul_of_nonneg_left hw_im_le (abs_nonneg _)
    have h2 : α.re * ((1 / 2) * ‖w‖) ≤ α.re * w.re :=
      mul_le_mul_of_nonneg_left hw_re_ge hαre.le
    have h3 : (1 / 4) * α.re * ‖w‖ ≤ α.re * w.re - α.im * w.im := by
      nlinarith [norm_nonneg w]
    have h4 : (1 / 8) * r₀ * ‖α‖ ≤ (1 / 4) * α.re * ‖w‖ := by
      have hα_half : (1 / 2) * ‖α‖ ≤ α.re := by linarith
      calc
        (1 / 8) * r₀ * ‖α‖ = (1 / 4) * ((1 / 2) * ‖α‖) * r₀ := by ring
        _ ≤ (1 / 4) * α.re * ‖w‖ := by gcongr
    exact h4.trans h3
  have hC_inv : C⁻¹ ≤ (1 / 8) * r₀ := by
    have hle : 8 / r₀ ≤ C := le_max_right _ _
    have hpos : 0 < 8 / r₀ := div_pos (by norm_num) hr₀_pos
    calc
      C⁻¹ ≤ (8 / r₀)⁻¹ := inv_anti₀ hpos hle
      _ = (1 / 8) * r₀ := by field_simp
  refine ⟨?_, Complex.re_le_norm _, ?_⟩
  · rw [farFieldDecayRate_apply]
    exact (mul_le_mul_of_nonneg_right hC_inv (norm_nonneg α)).trans hprod_re
  · rw [farFieldDecayRate_apply, norm_mul]
    calc
      ‖α‖ * ‖w‖ ≤ ‖α‖ * 2 := mul_le_mul_of_nonneg_left hw_norm_le (norm_nonneg α)
      _ = 2 * ‖α‖ := mul_comm _ _
      _ ≤ C * ‖α‖ := mul_le_mul_of_nonneg_right (le_max_left 2 (8 / r₀)) (norm_nonneg α)

/-! ### Linearized compressible Navier--Stokes normal-mode operator and PDE reduction -/

/-- The Fourier-mode divergence $\mathrm{div}_\alpha(u, v)(Y) = i \alpha u(Y) + v'(Y)$. -/
noncomputable def divAlpha (α : ℂ) (u v : ℝ → ℂ) (Y : ℝ) : ℂ :=
  Complex.I * α * u Y + deriv v Y

theorem divAlpha_def (α : ℂ) (u v : ℝ → ℂ) :
    divAlpha α u v = fun Y ↦ Complex.I * α * u Y + deriv v Y := by
  rfl

@[simp]
theorem divAlpha_apply (α : ℂ) (u v : ℝ → ℂ) (Y : ℝ) :
    divAlpha α u v Y = Complex.I * α * u Y + deriv v Y := by
  rfl

/-- Additivity of the Fourier-mode divergence at points where `v₁` and `v₂` are differentiable. -/
theorem divAlpha_add (α : ℂ) {u₁ u₂ v₁ v₂ : ℝ → ℂ} {Y : ℝ}
    (hv₁ : DifferentiableAt ℝ v₁ Y) (hv₂ : DifferentiableAt ℝ v₂ Y) :
    divAlpha α (u₁ + u₂) (v₁ + v₂) Y = divAlpha α u₁ v₁ Y + divAlpha α u₂ v₂ Y := by
  simp only [divAlpha_apply, Pi.add_apply]
  rw [deriv_add hv₁ hv₂]
  ring

private theorem deriv_const_mul_complex (k : ℂ) (f : ℝ → ℂ) (Y : ℝ) :
    deriv (fun Z : ℝ ↦ k * f Z) Y = k * deriv f Y := by
  by_cases hk : k = 0
  · subst hk
    simp
  · by_cases hf : DifferentiableAt ℝ f Y
    · exact (hf.hasDerivAt.const_mul k).deriv
    · have hkf : ¬ DifferentiableAt ℝ (fun Z : ℝ ↦ k * f Z) Y := by
        intro h
        apply hf
        have hinv := h.const_mul k⁻¹
        have heq : (fun Z : ℝ ↦ k⁻¹ * (k * f Z)) = f := by
          ext Z
          rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
        rwa [heq] at hinv
      rw [deriv_zero_of_not_differentiableAt hkf, deriv_zero_of_not_differentiableAt hf, mul_zero]

/-- Complex linearity of the Fourier-mode divergence under scalar multiplication. -/
theorem divAlpha_smul (α k : ℂ) (u v : ℝ → ℂ) (Y : ℝ) :
    divAlpha α (k • u) (k • v) Y = k • divAlpha α u v Y := by
  simp only [divAlpha_apply, Pi.smul_apply, smul_eq_mul]
  have h : (fun Z : ℝ ↦ k * v Z) = k • v := rfl
  rw [← h, deriv_const_mul_complex]
  ring

/-- The steady normal-mode linearized compressible Navier--Stokes (LCNS) differential operator
acting on density and velocity perturbations `(ρ, u, v)` at rescaled wall-normal coordinate `Y`.
Its three components correspond to continuity, streamwise momentum, and normal momentum. -/
noncomputable def lcnsOp (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    (ρ u v : ℝ → ℂ) (Y : ℝ) : ℂ × ℂ × ℂ :=
  (Complex.I * α * ((U_s Y : ℂ) - c) * ρ Y + divAlpha α u v Y,
   (Real.sqrt ν : ℂ) * (deriv (deriv u) Y - α ^ 2 * u Y) +
     Complex.I * α * (lam : ℂ) * (Real.sqrt ν : ℂ) * divAlpha α u v Y -
     Complex.I * α * ((U_s Y : ℂ) - c) * u Y -
     (Complex.I * α * ((m : ℂ) ^ 2)⁻¹ +
       (Real.sqrt ν : ℂ) * ((deriv (deriv U_s) Y : ℝ) : ℂ)) * ρ Y -
     v Y * ((deriv U_s Y : ℝ) : ℂ),
   (Real.sqrt ν : ℂ) * (deriv (deriv v) Y - α ^ 2 * v Y) +
     (lam : ℂ) * (Real.sqrt ν : ℂ) * deriv (divAlpha α u v) Y -
     Complex.I * α * ((U_s Y : ℂ) - c) * v Y -
     ((m : ℂ) ^ 2)⁻¹ * deriv ρ Y)

theorem lcnsOp_def (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ u v : ℝ → ℂ) :
    lcnsOp m lam ν U_s α c ρ u v = fun Y ↦
      (Complex.I * α * ((U_s Y : ℂ) - c) * ρ Y + divAlpha α u v Y,
       (Real.sqrt ν : ℂ) * (deriv (deriv u) Y - α ^ 2 * u Y) +
         Complex.I * α * (lam : ℂ) * (Real.sqrt ν : ℂ) * divAlpha α u v Y -
         Complex.I * α * ((U_s Y : ℂ) - c) * u Y -
         (Complex.I * α * ((m : ℂ) ^ 2)⁻¹ +
           (Real.sqrt ν : ℂ) * ((deriv (deriv U_s) Y : ℝ) : ℂ)) * ρ Y -
         v Y * ((deriv U_s Y : ℝ) : ℂ),
       (Real.sqrt ν : ℂ) * (deriv (deriv v) Y - α ^ 2 * v Y) +
         (lam : ℂ) * (Real.sqrt ν : ℂ) * deriv (divAlpha α u v) Y -
         Complex.I * α * ((U_s Y : ℂ) - c) * v Y -
         ((m : ℂ) ^ 2)⁻¹ * deriv ρ Y) := by
  rfl

@[simp]
theorem lcnsOp_apply (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ u v : ℝ → ℂ) (Y : ℝ) :
    lcnsOp m lam ν U_s α c ρ u v Y =
      (Complex.I * α * ((U_s Y : ℂ) - c) * ρ Y + divAlpha α u v Y,
       (Real.sqrt ν : ℂ) * (deriv (deriv u) Y - α ^ 2 * u Y) +
         Complex.I * α * (lam : ℂ) * (Real.sqrt ν : ℂ) * divAlpha α u v Y -
         Complex.I * α * ((U_s Y : ℂ) - c) * u Y -
         (Complex.I * α * ((m : ℂ) ^ 2)⁻¹ +
           (Real.sqrt ν : ℂ) * ((deriv (deriv U_s) Y : ℝ) : ℂ)) * ρ Y -
         v Y * ((deriv U_s Y : ℝ) : ℂ),
       (Real.sqrt ν : ℂ) * (deriv (deriv v) Y - α ^ 2 * v Y) +
         (lam : ℂ) * (Real.sqrt ν : ℂ) * deriv (divAlpha α u v) Y -
         Complex.I * α * ((U_s Y : ℂ) - c) * v Y -
         ((m : ℂ) ^ 2)⁻¹ * deriv ρ Y) := by
  rfl

/-- The LCNS operator vanishes on the zero perturbation `(0, 0, 0)`. -/
theorem lcnsOp_zero (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (Y : ℝ) :
    lcnsOp m lam ν U_s α c 0 0 0 Y = 0 := by
  have hdiv0 : divAlpha α 0 0 = 0 := by
    ext Z
    simp [divAlpha_apply]
  simp [lcnsOp_apply, hdiv0]

private theorem eventually_differentiableAt_of_contDiffAt_two {f : ℝ → ℂ} {Y : ℝ}
    (hf : ContDiffAt ℝ 2 f Y) :
    (∀ᶠ Z in nhds Y, DifferentiableAt ℝ f Z) ∧ DifferentiableAt ℝ (deriv f) Y := by
  have h1 : ContDiffAt ℝ 1 f Y := hf.of_le (by norm_num)
  have hev : ∀ᶠ Z in nhds Y, ContDiffAt ℝ 1 f Z := h1.eventually (by decide)
  have hdiff_ev : ∀ᶠ Z in nhds Y, DifferentiableAt ℝ f Z :=
    hev.mono fun Z hZ ↦ hZ.differentiableAt (by norm_num)
  have hcd_deriv : ContDiffAt ℝ 1 (deriv f) Y := hf.derivWithin (by norm_num)
  exact ⟨hdiff_ev, hcd_deriv.differentiableAt (by norm_num)⟩

private theorem deriv_deriv_add_of_contDiffAt_two {f₁ f₂ : ℝ → ℂ} {Y : ℝ}
    (hf₁ : ContDiffAt ℝ 2 f₁ Y) (hf₂ : ContDiffAt ℝ 2 f₂ Y) :
    deriv (deriv (f₁ + f₂)) Y = deriv (deriv f₁) Y + deriv (deriv f₂) Y := by
  have ⟨hev₁, hd₁⟩ := eventually_differentiableAt_of_contDiffAt_two hf₁
  have ⟨hev₂, hd₂⟩ := eventually_differentiableAt_of_contDiffAt_two hf₂
  have heq : deriv (f₁ + f₂) =ᶠ[nhds Y] deriv f₁ + deriv f₂ := by
    filter_upwards [hev₁, hev₂] with Z hZ₁ hZ₂
    exact deriv_add hZ₁ hZ₂
  rw [heq.deriv_eq, deriv_add hd₁ hd₂]

/-- Additivity of the LCNS operator for `C^2` velocity fields and differentiable densities. -/
theorem lcnsOp_add (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    {ρ₁ ρ₂ u₁ u₂ v₁ v₂ : ℝ → ℂ} {Y : ℝ}
    (hρ₁ : DifferentiableAt ℝ ρ₁ Y) (hρ₂ : DifferentiableAt ℝ ρ₂ Y)
    (hu₁ : ContDiffAt ℝ 2 u₁ Y) (hu₂ : ContDiffAt ℝ 2 u₂ Y)
    (hv₁ : ContDiffAt ℝ 2 v₁ Y) (hv₂ : ContDiffAt ℝ 2 v₂ Y) :
    lcnsOp m lam ν U_s α c (ρ₁ + ρ₂) (u₁ + u₂) (v₁ + v₂) Y =
      lcnsOp m lam ν U_s α c ρ₁ u₁ v₁ Y + lcnsOp m lam ν U_s α c ρ₂ u₂ v₂ Y := by
  have ⟨hv₁_ev, hdv₁⟩ := eventually_differentiableAt_of_contDiffAt_two hv₁
  have ⟨hv₂_ev, hdv₂⟩ := eventually_differentiableAt_of_contDiffAt_two hv₂
  have hv₁_at : DifferentiableAt ℝ v₁ Y := hv₁_ev.self_of_nhds
  have hv₂_at : DifferentiableAt ℝ v₂ Y := hv₂_ev.self_of_nhds
  have hu₁_at : DifferentiableAt ℝ u₁ Y := hu₁.differentiableAt (by norm_num)
  have hu₂_at : DifferentiableAt ℝ u₂ Y := hu₂.differentiableAt (by norm_num)
  have hdiv_ev : divAlpha α (u₁ + u₂) (v₁ + v₂) =ᶠ[nhds Y] divAlpha α u₁ v₁ + divAlpha α u₂ v₂ := by
    filter_upwards [hv₁_ev, hv₂_ev] with Z hZ₁ hZ₂
    exact divAlpha_add α hZ₁ hZ₂
  have hdiv₁_at : DifferentiableAt ℝ (divAlpha α u₁ v₁) Y :=
    (hu₁_at.const_mul (Complex.I * α)).add hdv₁
  have hdiv₂_at : DifferentiableAt ℝ (divAlpha α u₂ v₂) Y :=
    (hu₂_at.const_mul (Complex.I * α)).add hdv₂
  have hdiv_deriv :
      deriv (divAlpha α (u₁ + u₂) (v₁ + v₂)) Y =
        deriv (divAlpha α u₁ v₁) Y + deriv (divAlpha α u₂ v₂) Y := by
    rw [hdiv_ev.deriv_eq, deriv_add hdiv₁_at hdiv₂_at]
  apply Prod.ext
  · simp only [lcnsOp_apply, Prod.fst_add, Pi.add_apply]
    rw [divAlpha_add α hv₁_at hv₂_at]
    ring
  · apply Prod.ext
    · simp only [lcnsOp_apply, Prod.snd_add, Prod.fst_add, Pi.add_apply]
      rw [deriv_deriv_add_of_contDiffAt_two hu₁ hu₂, divAlpha_add α hv₁_at hv₂_at]
      ring
    · simp only [lcnsOp_apply, Prod.snd_add, Pi.add_apply]
      rw [deriv_deriv_add_of_contDiffAt_two hv₁ hv₂, hdiv_deriv, deriv_add hρ₁ hρ₂]
      ring

/-- Complex homogeneity of the LCNS operator under scalar multiplication. -/
theorem lcnsOp_smul (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c k : ℂ) (ρ u v : ℝ → ℂ) (Y : ℝ) :
    lcnsOp m lam ν U_s α c (k • ρ) (k • u) (k • v) Y =
      k • lcnsOp m lam ν U_s α c ρ u v Y := by
  have hderiv_smul : ∀ (f : ℝ → ℂ), deriv (k • f) = fun Z ↦ k * deriv f Z := fun f ↦ by
    ext Z
    exact deriv_const_mul_complex k f Z
  have hderiv2_smul : ∀ (f : ℝ → ℂ), deriv (deriv (k • f)) Y = k * deriv (deriv f) Y := fun f ↦ by
    rw [hderiv_smul f]
    exact deriv_const_mul_complex k (deriv f) Y
  have hdiv_eq : divAlpha α (k • u) (k • v) = fun Z ↦ k * divAlpha α u v Z := by
    ext Z
    simpa [smul_eq_mul] using divAlpha_smul α k u v Z
  have hdiv_deriv : deriv (divAlpha α (k • u) (k • v)) Y = k * deriv (divAlpha α u v) Y := by
    rw [hdiv_eq]
    exact deriv_const_mul_complex k (divAlpha α u v) Y
  apply Prod.ext
  · simp only [lcnsOp_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    rw [divAlpha_smul, smul_eq_mul]
    ring
  · apply Prod.ext
    · simp only [lcnsOp_apply, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      rw [hderiv2_smul u, divAlpha_smul, smul_eq_mul]
      ring
    · simp only [lcnsOp_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [hderiv2_smul v, hdiv_deriv, hderiv_smul ρ]
      ring

/-- A normal-mode triple `(ρ, u, v)` satisfies the steady LCNS ODE system on `(0, ∞)`. -/
def SatisfiesLCNSMode (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ u v : ℝ → ℂ) : Prop :=
  ∀ Y : ℝ, 0 < Y → lcnsOp m lam ν U_s α c ρ u v Y = 0

theorem satisfiesLCNSMode_def (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ u v : ℝ → ℂ) :
    SatisfiesLCNSMode m lam ν U_s α c ρ u v =
      (∀ Y : ℝ, 0 < Y → lcnsOp m lam ν U_s α c ρ u v Y = 0) := by
  rfl

@[simp]
theorem satisfiesLCNSMode_iff (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ u v : ℝ → ℂ) :
    SatisfiesLCNSMode m lam ν U_s α c ρ u v ↔
      ∀ Y : ℝ, 0 < Y → lcnsOp m lam ν U_s α c ρ u v Y = 0 := by
  rfl

/-- No-slip wall boundary condition at `Y = 0` and far-field decay as `Y → +∞` for a velocity
perturbation `(u, v)`. -/
def SatisfiesNoSlipBC (u v : ℝ → ℂ) : Prop :=
  u 0 = 0 ∧ v 0 = 0 ∧
    Filter.Tendsto u Filter.atTop (nhds 0) ∧ Filter.Tendsto v Filter.atTop (nhds 0)

theorem satisfiesNoSlipBC_def (u v : ℝ → ℂ) :
    SatisfiesNoSlipBC u v =
      (u 0 = 0 ∧ v 0 = 0 ∧
        Filter.Tendsto u Filter.atTop (nhds 0) ∧ Filter.Tendsto v Filter.atTop (nhds 0)) := by
  rfl

@[simp]
theorem satisfiesNoSlipBC_iff (u v : ℝ → ℂ) :
    SatisfiesNoSlipBC u v ↔
      u 0 = 0 ∧ v 0 = 0 ∧
        Filter.Tendsto u Filter.atTop (nhds 0) ∧ Filter.Tendsto v Filter.atTop (nhds 0) := by
  rfl

/-- The space-time normal-mode phase factor
$E(t, x) = \exp\bigl(i \alpha (x - c t) / \sqrt{\nu}\bigr)$. -/
noncomputable def normalModePhase (ν : ℝ) (α c : ℂ) (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * α * ((x : ℂ) - c * (t : ℂ)) / (Real.sqrt ν : ℂ))

theorem normalModePhase_def (ν : ℝ) (α c : ℂ) (t : ℝ) :
    normalModePhase ν α c t =
      fun (x : ℝ) ↦ Complex.exp (Complex.I * α * ((x : ℂ) - c * (t : ℂ)) / (Real.sqrt ν : ℂ)) := by
  rfl

@[simp]
theorem normalModePhase_apply (ν : ℝ) (α c : ℂ) (t x : ℝ) :
    normalModePhase ν α c t x =
      Complex.exp (Complex.I * α * ((x : ℂ) - c * (t : ℂ)) / (Real.sqrt ν : ℂ)) := by
  rfl

/-- The real-valued space-time normal-mode wave
$W_f(t, x, y) = 2\,\mathrm{Re}\bigl(f(y / \sqrt{\nu}) E(t, x)\bigr)
= f(y / \sqrt{\nu}) E(t, x) + \overline{f(y / \sqrt{\nu}) E(t, x)}$. -/
noncomputable def normalModeWave (ν : ℝ) (α c : ℂ) (f : ℝ → ℂ) (t x y : ℝ) : ℝ :=
  2 * (f (y / Real.sqrt ν) * normalModePhase ν α c t x).re

theorem normalModeWave_def (ν : ℝ) (α c : ℂ) (f : ℝ → ℂ) (t x : ℝ) :
    normalModeWave ν α c f t x =
      fun y ↦ 2 * (f (y / Real.sqrt ν) * normalModePhase ν α c t x).re := by
  rfl

@[simp]
theorem normalModeWave_apply (ν : ℝ) (α c : ℂ) (f : ℝ → ℂ) (t x y : ℝ) :
    normalModeWave ν α c f t x y =
      2 * (f (y / Real.sqrt ν) * normalModePhase ν α c t x).re := by
  rfl

/-- Real space-time linearized compressible Navier--Stokes (LCNS) PDE around the boundary layer
shear flow `U_s(y / √ν)` on `t ∈ ℝ`, `x ∈ ℝ`, `y > 0`, together with no-slip boundary conditions
at `y = 0` and velocity decay as `y → +∞`. -/
def SatisfiesLCNSPDE (m lam ν : ℝ) (U_s : ℝ → ℝ) (ϱ U₁ U₂ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x y : ℝ, 0 < y →
    deriv (fun τ ↦ ϱ τ x y) t +
      U_s (y / Real.sqrt ν) * deriv (fun ξ ↦ ϱ t ξ y) x +
      deriv (fun ξ ↦ U₁ t ξ y) x +
      deriv (fun η ↦ U₂ t x η) y = 0) ∧
  (∀ t x y : ℝ, 0 < y →
    deriv (fun τ ↦ U₁ τ x y) t +
      U_s (y / Real.sqrt ν) * deriv (fun ξ ↦ U₁ t ξ y) x +
      (m ^ 2)⁻¹ * deriv (fun ξ ↦ ϱ t ξ y) x +
      (Real.sqrt ν)⁻¹ * deriv U_s (y / Real.sqrt ν) * U₂ t x y -
      ν * (deriv (fun ξ ↦ deriv (fun ξ' ↦ U₁ t ξ' y) ξ) x +
        deriv (fun η ↦ deriv (fun η' ↦ U₁ t x η') η) y) -
      lam * ν * deriv (fun ξ ↦
        deriv (fun ξ' ↦ U₁ t ξ' y) ξ + deriv (fun η ↦ U₂ t ξ η) y) x +
      ϱ t x y * deriv (deriv U_s) (y / Real.sqrt ν) = 0) ∧
  (∀ t x y : ℝ, 0 < y →
    deriv (fun τ ↦ U₂ τ x y) t +
      U_s (y / Real.sqrt ν) * deriv (fun ξ ↦ U₂ t ξ y) x +
      (m ^ 2)⁻¹ * deriv (fun η ↦ ϱ t x η) y -
      ν * (deriv (fun ξ ↦ deriv (fun ξ' ↦ U₂ t ξ' y) ξ) x +
        deriv (fun η ↦ deriv (fun η' ↦ U₂ t x η') η) y) -
      lam * ν * deriv (fun η ↦
        deriv (fun ξ ↦ U₁ t ξ η) x + deriv (fun η' ↦ U₂ t x η') η) y = 0) ∧
  (∀ t x : ℝ,
    U₁ t x 0 = 0 ∧ U₂ t x 0 = 0 ∧
      Filter.Tendsto (U₁ t x) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (U₂ t x) Filter.atTop (nhds 0))

theorem satisfiesLCNSPDE_def (m lam ν : ℝ) (U_s : ℝ → ℝ) (ϱ U₁ U₂ : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesLCNSPDE m lam ν U_s ϱ U₁ U₂ =
      ((∀ t x y : ℝ, 0 < y →
        deriv (fun τ ↦ ϱ τ x y) t +
          U_s (y / Real.sqrt ν) * deriv (fun ξ ↦ ϱ t ξ y) x +
          deriv (fun ξ ↦ U₁ t ξ y) x +
          deriv (fun η ↦ U₂ t x η) y = 0) ∧
      (∀ t x y : ℝ, 0 < y →
        deriv (fun τ ↦ U₁ τ x y) t +
          U_s (y / Real.sqrt ν) * deriv (fun ξ ↦ U₁ t ξ y) x +
          (m ^ 2)⁻¹ * deriv (fun ξ ↦ ϱ t ξ y) x +
          (Real.sqrt ν)⁻¹ * deriv U_s (y / Real.sqrt ν) * U₂ t x y -
          ν * (deriv (fun ξ ↦ deriv (fun ξ' ↦ U₁ t ξ' y) ξ) x +
            deriv (fun η ↦ deriv (fun η' ↦ U₁ t x η') η) y) -
          lam * ν * deriv (fun ξ ↦
            deriv (fun ξ' ↦ U₁ t ξ' y) ξ + deriv (fun η ↦ U₂ t ξ η) y) x +
          ϱ t x y * deriv (deriv U_s) (y / Real.sqrt ν) = 0) ∧
      (∀ t x y : ℝ, 0 < y →
        deriv (fun τ ↦ U₂ τ x y) t +
          U_s (y / Real.sqrt ν) * deriv (fun ξ ↦ U₂ t ξ y) x +
          (m ^ 2)⁻¹ * deriv (fun η ↦ ϱ t x η) y -
          ν * (deriv (fun ξ ↦ deriv (fun ξ' ↦ U₂ t ξ' y) ξ) x +
            deriv (fun η ↦ deriv (fun η' ↦ U₂ t x η') η) y) -
          lam * ν * deriv (fun η ↦
            deriv (fun ξ ↦ U₁ t ξ η) x + deriv (fun η' ↦ U₂ t x η') η) y = 0) ∧
      (∀ t x : ℝ,
        U₁ t x 0 = 0 ∧ U₂ t x 0 = 0 ∧
          Filter.Tendsto (U₁ t x) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (U₂ t x) Filter.atTop (nhds 0))) := by
  rfl

@[simp]
theorem satisfiesLCNSPDE_iff (m lam ν : ℝ) (U_s : ℝ → ℝ) (ϱ U₁ U₂ : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesLCNSPDE m lam ν U_s ϱ U₁ U₂ ↔
      (∀ t x y : ℝ, 0 < y →
        deriv (fun τ ↦ ϱ τ x y) t +
          U_s (y / Real.sqrt ν) * deriv (fun ξ ↦ ϱ t ξ y) x +
          deriv (fun ξ ↦ U₁ t ξ y) x +
          deriv (fun η ↦ U₂ t x η) y = 0) ∧
      (∀ t x y : ℝ, 0 < y →
        deriv (fun τ ↦ U₁ τ x y) t +
          U_s (y / Real.sqrt ν) * deriv (fun ξ ↦ U₁ t ξ y) x +
          (m ^ 2)⁻¹ * deriv (fun ξ ↦ ϱ t ξ y) x +
          (Real.sqrt ν)⁻¹ * deriv U_s (y / Real.sqrt ν) * U₂ t x y -
          ν * (deriv (fun ξ ↦ deriv (fun ξ' ↦ U₁ t ξ' y) ξ) x +
            deriv (fun η ↦ deriv (fun η' ↦ U₁ t x η') η) y) -
          lam * ν * deriv (fun ξ ↦
            deriv (fun ξ' ↦ U₁ t ξ' y) ξ + deriv (fun η ↦ U₂ t ξ η) y) x +
          ϱ t x y * deriv (deriv U_s) (y / Real.sqrt ν) = 0) ∧
      (∀ t x y : ℝ, 0 < y →
        deriv (fun τ ↦ U₂ τ x y) t +
          U_s (y / Real.sqrt ν) * deriv (fun ξ ↦ U₂ t ξ y) x +
          (m ^ 2)⁻¹ * deriv (fun η ↦ ϱ t x η) y -
          ν * (deriv (fun ξ ↦ deriv (fun ξ' ↦ U₂ t ξ' y) ξ) x +
            deriv (fun η ↦ deriv (fun η' ↦ U₂ t x η') η) y) -
          lam * ν * deriv (fun η ↦
            deriv (fun ξ ↦ U₁ t ξ η) x + deriv (fun η' ↦ U₂ t x η') η) y = 0) ∧
      (∀ t x : ℝ,
        U₁ t x 0 = 0 ∧ U₂ t x 0 = 0 ∧
          Filter.Tendsto (U₁ t x) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (U₂ t x) Filter.atTop (nhds 0)) := by
  rfl

private theorem hasDerivAt_two_re_comp {g : ℝ → ℂ} {g' : ℂ} {s : ℝ}
    (hg : HasDerivAt g g' s) :
    HasDerivAt (fun r : ℝ ↦ 2 * (g r).re) (2 * g'.re) s := by
  simpa using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hg).const_mul (2 : ℝ)

private theorem hasDerivAt_normalModePhase_t (ν : ℝ) (α c : ℂ) (t x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ normalModePhase ν α c τ x)
      ((-(Complex.I * α * c / (Real.sqrt ν : ℂ))) * normalModePhase ν α c t x) t := by
  have hlin :
      HasDerivAt (fun τ : ℝ ↦ Complex.I * α * ((x : ℂ) - c * (τ : ℂ)) / (Real.sqrt ν : ℂ))
        (-(Complex.I * α * c / (Real.sqrt ν : ℂ))) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (x : ℂ) - c * (τ : ℂ)) (-c) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul c).const_sub (x : ℂ)
    have h2 := (h1.const_mul (Complex.I * α)).div_const (Real.sqrt ν : ℂ)
    convert h2 using 1
    ring
  simpa [normalModePhase_apply, mul_comm] using hlin.cexp

private theorem hasDerivAt_normalModePhase_x (ν : ℝ) (α c : ℂ) (t x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ normalModePhase ν α c t ξ)
      ((Complex.I * α / (Real.sqrt ν : ℂ)) * normalModePhase ν α c t x) x := by
  have hlin :
      HasDerivAt (fun ξ : ℝ ↦ Complex.I * α * ((ξ : ℂ) - c * (t : ℂ)) / (Real.sqrt ν : ℂ))
        (Complex.I * α / (Real.sqrt ν : ℂ)) x := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ (ξ : ℂ) - c * (t : ℂ)) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt.sub_const (c * (t : ℂ))
    have h2 := (h1.const_mul (Complex.I * α)).div_const (Real.sqrt ν : ℂ)
    convert h2 using 1
    ring
  simpa [normalModePhase_apply, mul_comm] using hlin.cexp

private theorem deriv_normalModeWave_t (ν : ℝ) (α c : ℂ) (f : ℝ → ℂ) (t x y : ℝ) :
    deriv (fun τ : ℝ ↦ normalModeWave ν α c f τ x y) t =
      2 * ((-(Complex.I * α * c / (Real.sqrt ν : ℂ))) *
        f (y / Real.sqrt ν) * normalModePhase ν α c t x).re := by
  have h := hasDerivAt_two_re_comp
    ((hasDerivAt_normalModePhase_t ν α c t x).const_mul (f (y / Real.sqrt ν)))
  rw [show (fun τ : ℝ ↦ normalModeWave ν α c f τ x y) =
      fun τ : ℝ ↦ 2 * (f (y / Real.sqrt ν) * normalModePhase ν α c τ x).re from rfl, h.deriv]
  congr 2
  ring

private theorem deriv_normalModeWave_x (ν : ℝ) (α c : ℂ) (f : ℝ → ℂ) (t x y : ℝ) :
    deriv (fun ξ : ℝ ↦ normalModeWave ν α c f t ξ y) x =
      2 * ((Complex.I * α / (Real.sqrt ν : ℂ)) *
        f (y / Real.sqrt ν) * normalModePhase ν α c t x).re := by
  have h := hasDerivAt_two_re_comp
    ((hasDerivAt_normalModePhase_x ν α c t x).const_mul (f (y / Real.sqrt ν)))
  rw [show (fun ξ : ℝ ↦ normalModeWave ν α c f t ξ y) =
      fun ξ : ℝ ↦ 2 * (f (y / Real.sqrt ν) * normalModePhase ν α c t ξ).re from rfl, h.deriv]
  congr 2
  ring

private theorem deriv2_normalModeWave_x (ν : ℝ) (α c : ℂ) (f : ℝ → ℂ) (t x y : ℝ) :
    deriv (fun ξ : ℝ ↦ deriv (fun ξ' : ℝ ↦ normalModeWave ν α c f t ξ' y) ξ) x =
      2 * ((Complex.I * α / (Real.sqrt ν : ℂ)) ^ 2 *
        f (y / Real.sqrt ν) * normalModePhase ν α c t x).re := by
  have heq :
      (fun ξ : ℝ ↦ deriv (fun ξ' : ℝ ↦ normalModeWave ν α c f t ξ' y) ξ) =
        fun ξ : ℝ ↦ 2 * (((Complex.I * α / (Real.sqrt ν : ℂ)) * f (y / Real.sqrt ν)) *
          normalModePhase ν α c t ξ).re := by
    ext ξ
    exact deriv_normalModeWave_x ν α c f t ξ y
  rw [heq]
  have h := hasDerivAt_two_re_comp
    ((hasDerivAt_normalModePhase_x ν α c t x).const_mul
      ((Complex.I * α / (Real.sqrt ν : ℂ)) * f (y / Real.sqrt ν)))
  rw [h.deriv]
  congr 2
  ring

private theorem deriv_normalModeWave_y {ν : ℝ} (α c : ℂ) {f : ℝ → ℂ} {t x y : ℝ}
    (hf : DifferentiableAt ℝ f (y / Real.sqrt ν)) :
    deriv (fun η : ℝ ↦ normalModeWave ν α c f t x η) y =
      2 * (((Real.sqrt ν : ℂ)⁻¹ * deriv f (y / Real.sqrt ν)) *
        normalModePhase ν α c t x).re := by
  have hlin : HasDerivAt (fun η : ℝ ↦ η / Real.sqrt ν) (Real.sqrt ν)⁻¹ y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const (Real.sqrt ν)
  have hcomp : HasDerivAt (fun η : ℝ ↦ f (η / Real.sqrt ν))
      ((Real.sqrt ν)⁻¹ • deriv f (y / Real.sqrt ν)) y :=
    hf.hasDerivAt.scomp y hlin
  have hmul : HasDerivAt (fun η : ℝ ↦ f (η / Real.sqrt ν) * normalModePhase ν α c t x)
      (((Real.sqrt ν : ℂ)⁻¹ * deriv f (y / Real.sqrt ν)) * normalModePhase ν α c t x) y := by
    simpa [Complex.real_smul, Complex.ofReal_inv] using hcomp.mul_const (normalModePhase ν α c t x)
  exact (hasDerivAt_two_re_comp hmul).deriv

private theorem deriv2_normalModeWave_y {ν : ℝ} (hν : 0 < ν) (α c : ℂ) {f : ℝ → ℂ} {t x y : ℝ}
    (hy : 0 < y) (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    (hdf : DifferentiableOn ℝ (deriv f) (Set.Ioi 0)) :
    deriv (fun η : ℝ ↦ deriv (fun η' : ℝ ↦ normalModeWave ν α c f t x η') η) y =
      2 * ((((Real.sqrt ν : ℂ)⁻¹) ^ 2 * deriv (deriv f) (y / Real.sqrt ν)) *
        normalModePhase ν α c t x).re := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hev :
      (fun η : ℝ ↦ deriv (fun η' : ℝ ↦ normalModeWave ν α c f t x η') η) =ᶠ[nhds y]
        fun η : ℝ ↦ 2 * (((Real.sqrt ν : ℂ)⁻¹ * deriv f (η / Real.sqrt ν)) *
          normalModePhase ν α c t x).re := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with η hη
    exact deriv_normalModeWave_y α c (hf.differentiableAt (isOpen_Ioi.mem_nhds (div_pos hη hs)))
  rw [hev.deriv_eq]
  have hdf_at : DifferentiableAt ℝ (deriv f) (y / Real.sqrt ν) :=
    hdf.differentiableAt (isOpen_Ioi.mem_nhds (div_pos hy hs))
  have hlin : HasDerivAt (fun η : ℝ ↦ η / Real.sqrt ν) (Real.sqrt ν)⁻¹ y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const (Real.sqrt ν)
  have hcomp : HasDerivAt (fun η : ℝ ↦ deriv f (η / Real.sqrt ν))
      ((Real.sqrt ν)⁻¹ • deriv (deriv f) (y / Real.sqrt ν)) y := by
    have hcomp' := hdf_at.hasDerivAt.scomp y hlin
    exact hcomp'
  have hmul :
      HasDerivAt
        (fun η : ℝ ↦ ((Real.sqrt ν : ℂ)⁻¹ * deriv f (η / Real.sqrt ν)) *
          normalModePhase ν α c t x)
        ((((Real.sqrt ν : ℂ)⁻¹) ^ 2 * deriv (deriv f) (y / Real.sqrt ν)) *
          normalModePhase ν α c t x) y := by
    have h1 := (hcomp.const_mul (Real.sqrt ν : ℂ)⁻¹).mul_const (normalModePhase ν α c t x)
    convert h1 using 1
    simp only [Complex.real_smul, Complex.ofReal_inv]
    ring
  exact (hasDerivAt_two_re_comp hmul).deriv

private theorem real_mul_two_re (r : ℝ) (z : ℂ) :
    r * (2 * z.re) = 2 * ((r : ℂ) * z).re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Any regular normal-mode solution `(ρ, u, v)` of the steady LCNS ODE system with no-slip
boundary conditions generates an exact real-valued space-time solution of the linearized
compressible Navier--Stokes PDE via `normalModeWave`. -/
theorem normalModeWave_satisfiesLCNSPDE {m lam ν : ℝ} {U_s : ℝ → ℝ} {α c : ℂ}
    {ρ u v : ℝ → ℂ} (hν : 0 < ν)
    (hρ : DifferentiableOn ℝ ρ (Set.Ioi 0))
    (hu : DifferentiableOn ℝ u (Set.Ioi 0))
    (hdu : DifferentiableOn ℝ (deriv u) (Set.Ioi 0))
    (hv : DifferentiableOn ℝ v (Set.Ioi 0))
    (hdv : DifferentiableOn ℝ (deriv v) (Set.Ioi 0))
    (hmode : SatisfiesLCNSMode m lam ν U_s α c ρ u v)
    (hbc : SatisfiesNoSlipBC u v) :
    SatisfiesLCNSPDE m lam ν U_s
      (normalModeWave ν α c ρ) (normalModeWave ν α c u) (normalModeWave ν α c v) := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hsC : (Real.sqrt ν : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hs_sq : (Real.sqrt ν : ℂ) ^ 2 = (ν : ℂ) := by
    exact_mod_cast Real.sq_sqrt hν.le
  have hdiv_eval :
      ∀ (t ξ η : ℝ), 0 < η →
        deriv (fun ξ' ↦ normalModeWave ν α c u t ξ' η) ξ +
          deriv (fun η' ↦ normalModeWave ν α c v t ξ η') η =
        2 * (((Real.sqrt ν : ℂ)⁻¹ * divAlpha α u v (η / Real.sqrt ν)) *
          normalModePhase ν α c t ξ).re := by
    intro t ξ η hη
    have hv_at : DifferentiableAt ℝ v (η / Real.sqrt ν) :=
      hv.differentiableAt (isOpen_Ioi.mem_nhds (div_pos hη hs))
    rw [deriv_normalModeWave_x, deriv_normalModeWave_y α c hv_at, ← mul_add, ← Complex.add_re]
    congr 2
    simp only [divAlpha_apply, div_eq_mul_inv]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x y hy
    set Y : ℝ := y / Real.sqrt ν
    have hY : 0 < Y := div_pos hy hs
    have hcomp1 : (lcnsOp m lam ν U_s α c ρ u v Y).1 = 0 := by
      rw [hmode Y hY]; rfl
    have hv_at : DifferentiableAt ℝ v Y := hv.differentiableAt (isOpen_Ioi.mem_nhds hY)
    rw [deriv_normalModeWave_t, deriv_normalModeWave_x, deriv_normalModeWave_x,
      deriv_normalModeWave_y α c hv_at, real_mul_two_re]
    have hcomb :
        2 * ((-(Complex.I * α * c / (Real.sqrt ν : ℂ))) * ρ Y * normalModePhase ν α c t x).re +
          2 * ((U_s Y : ℂ) * ((Complex.I * α / (Real.sqrt ν : ℂ)) * ρ Y *
            normalModePhase ν α c t x)).re +
          2 * ((Complex.I * α / (Real.sqrt ν : ℂ)) * u Y * normalModePhase ν α c t x).re +
          2 * (((Real.sqrt ν : ℂ)⁻¹ * deriv v Y) * normalModePhase ν α c t x).re =
        2 * (((Real.sqrt ν : ℂ)⁻¹ * (lcnsOp m lam ν U_s α c ρ u v Y).1) *
          normalModePhase ν α c t x).re := by
      rw [← mul_add, ← mul_add, ← mul_add, ← Complex.add_re, ← Complex.add_re, ← Complex.add_re]
      congr 2
      simp only [lcnsOp_apply, divAlpha_apply]
      field_simp [hsC]
      ring
    rw [hcomb, hcomp1]
    simp
  · intro t x y hy
    set Y : ℝ := y / Real.sqrt ν
    have hY : 0 < Y := div_pos hy hs
    have hcomp2 : (lcnsOp m lam ν U_s α c ρ u v Y).2.1 = 0 := by
      rw [hmode Y hY]; rfl
    have hdiv_x :
        deriv (fun ξ ↦
          deriv (fun ξ' ↦ normalModeWave ν α c u t ξ' y) ξ +
            deriv (fun η ↦ normalModeWave ν α c v t ξ η) y) x =
        2 * (((Complex.I * α / (Real.sqrt ν : ℂ)) *
          ((Real.sqrt ν : ℂ)⁻¹ * divAlpha α u v Y)) * normalModePhase ν α c t x).re := by
      have heq :
          (fun ξ ↦ deriv (fun ξ' ↦ normalModeWave ν α c u t ξ' y) ξ +
            deriv (fun η ↦ normalModeWave ν α c v t ξ η) y) =
          fun ξ ↦ 2 * (((Real.sqrt ν : ℂ)⁻¹ * divAlpha α u v Y) *
            normalModePhase ν α c t ξ).re := by
        ext ξ
        exact hdiv_eval t ξ y hy
      rw [heq]
      have h := hasDerivAt_two_re_comp
        ((hasDerivAt_normalModePhase_x ν α c t x).const_mul
          ((Real.sqrt ν : ℂ)⁻¹ * divAlpha α u v Y))
      rw [h.deriv]
      congr 2
      ring
    rw [deriv_normalModeWave_t, deriv_normalModeWave_x, deriv_normalModeWave_x,
      deriv2_normalModeWave_x, deriv2_normalModeWave_y hν α c hy hu hdu, hdiv_x]
    simp only [normalModeWave_apply]
    have hsum :
        2 * ((-(Complex.I * α * c / (Real.sqrt ν : ℂ))) * u Y * normalModePhase ν α c t x).re +
          U_s Y * (2 * ((Complex.I * α / (Real.sqrt ν : ℂ)) * u Y *
            normalModePhase ν α c t x).re) +
          (m ^ 2)⁻¹ * (2 * ((Complex.I * α / (Real.sqrt ν : ℂ)) * ρ Y *
            normalModePhase ν α c t x).re) +
          (Real.sqrt ν)⁻¹ * deriv U_s Y * (2 * (v Y * normalModePhase ν α c t x).re) -
          ν * (2 * ((Complex.I * α / (Real.sqrt ν : ℂ)) ^ 2 * u Y *
            normalModePhase ν α c t x).re +
            2 * (((Real.sqrt ν : ℂ)⁻¹ ^ 2 * deriv (deriv u) Y) *
              normalModePhase ν α c t x).re) -
          lam * ν * (2 * (((Complex.I * α / (Real.sqrt ν : ℂ)) *
            ((Real.sqrt ν : ℂ)⁻¹ * divAlpha α u v Y)) * normalModePhase ν α c t x).re) +
          2 * (ρ Y * normalModePhase ν α c t x).re * deriv (deriv U_s) Y =
        2 * ((-(Real.sqrt ν : ℂ)⁻¹ * (lcnsOp m lam ν U_s α c ρ u v Y).2.1) *
          normalModePhase ν α c t x).re := by
      rw [mul_comm (2 * (ρ Y * normalModePhase ν α c t x).re) (deriv (deriv U_s) Y),
        mul_add ν, real_mul_two_re, real_mul_two_re, real_mul_two_re, real_mul_two_re,
        real_mul_two_re, real_mul_two_re, real_mul_two_re]
      have hlin : ∀ a b c d e f g h : ℂ,
          2 * a.re + 2 * b.re + 2 * c.re + 2 * d.re - (2 * e.re + 2 * f.re) -
            2 * g.re + 2 * h.re =
          2 * (a + b + c + d - (e + f) - g + h).re := by
        intro a b c d e f g h
        simp only [Complex.add_re, Complex.sub_re]
        ring
      rw [hlin]
      congr 2
      simp only [lcnsOp_apply]
      push_cast
      rw [← hs_sq]
      have hI : (Complex.I * α / (Real.sqrt ν : ℂ)) ^ 2 = -(α ^ 2 / (Real.sqrt ν : ℂ) ^ 2) := by
        rw [div_pow, mul_pow, Complex.I_sq]
        ring
      rw [hI]
      field_simp [hsC]
      ring
    rw [hsum, hcomp2]
    simp
  · intro t x y hy
    set Y : ℝ := y / Real.sqrt ν
    have hY : 0 < Y := div_pos hy hs
    have hcomp3 : (lcnsOp m lam ν U_s α c ρ u v Y).2.2 = 0 := by
      rw [hmode Y hY]; rfl
    have hρ_at : DifferentiableAt ℝ ρ Y := hρ.differentiableAt (isOpen_Ioi.mem_nhds hY)
    have hdiv_y :
        deriv (fun η ↦
          deriv (fun ξ ↦ normalModeWave ν α c u t ξ η) x +
            deriv (fun η' ↦ normalModeWave ν α c v t x η') η) y =
        2 * (((Real.sqrt ν : ℂ)⁻¹ ^ 2 * deriv (divAlpha α u v) Y) *
          normalModePhase ν α c t x).re := by
      have hev :
          (fun η ↦ deriv (fun ξ ↦ normalModeWave ν α c u t ξ η) x +
            deriv (fun η' ↦ normalModeWave ν α c v t x η') η) =ᶠ[nhds y]
          fun η ↦ 2 * (((Real.sqrt ν : ℂ)⁻¹ * divAlpha α u v (η / Real.sqrt ν)) *
            normalModePhase ν α c t x).re := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with η hη
        exact hdiv_eval t x η hη
      rw [hev.deriv_eq]
      have hu_at : DifferentiableAt ℝ u Y := hu.differentiableAt (isOpen_Ioi.mem_nhds hY)
      have hdv_at : DifferentiableAt ℝ (deriv v) Y := hdv.differentiableAt (isOpen_Ioi.mem_nhds hY)
      have hdiv_at : DifferentiableAt ℝ (divAlpha α u v) Y :=
        (hu_at.const_mul (Complex.I * α)).add hdv_at
      have hlin : HasDerivAt (fun η : ℝ ↦ η / Real.sqrt ν) (Real.sqrt ν)⁻¹ y := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const (Real.sqrt ν)
      have hcomp : HasDerivAt (fun η : ℝ ↦ divAlpha α u v (η / Real.sqrt ν))
          ((Real.sqrt ν)⁻¹ • deriv (divAlpha α u v) Y) y := by
        have hcomp' := hdiv_at.hasDerivAt.scomp y hlin
        exact hcomp'
      have hmul :
          HasDerivAt
            (fun η : ℝ ↦ ((Real.sqrt ν : ℂ)⁻¹ * divAlpha α u v (η / Real.sqrt ν)) *
              normalModePhase ν α c t x)
            (((Real.sqrt ν : ℂ)⁻¹ ^ 2 * deriv (divAlpha α u v) Y) *
              normalModePhase ν α c t x) y := by
        have h1 := (hcomp.const_mul (Real.sqrt ν : ℂ)⁻¹).mul_const (normalModePhase ν α c t x)
        convert h1 using 1
        simp only [Complex.real_smul, Complex.ofReal_inv]
        ring
      exact (hasDerivAt_two_re_comp hmul).deriv
    rw [deriv_normalModeWave_t, deriv_normalModeWave_x, deriv_normalModeWave_y α c hρ_at,
      deriv2_normalModeWave_x, deriv2_normalModeWave_y hν α c hy hv hdv, hdiv_y]
    have hsum :
        2 * ((-(Complex.I * α * c / (Real.sqrt ν : ℂ))) * v Y * normalModePhase ν α c t x).re +
          U_s Y * (2 * ((Complex.I * α / (Real.sqrt ν : ℂ)) * v Y *
            normalModePhase ν α c t x).re) +
          (m ^ 2)⁻¹ * (2 * (((Real.sqrt ν : ℂ)⁻¹ * deriv ρ Y) *
            normalModePhase ν α c t x).re) -
          ν * (2 * ((Complex.I * α / (Real.sqrt ν : ℂ)) ^ 2 * v Y *
            normalModePhase ν α c t x).re +
            2 * (((Real.sqrt ν : ℂ)⁻¹ ^ 2 * deriv (deriv v) Y) *
              normalModePhase ν α c t x).re) -
          lam * ν * (2 * (((Real.sqrt ν : ℂ)⁻¹ ^ 2 * deriv (divAlpha α u v) Y) *
            normalModePhase ν α c t x).re) =
        2 * ((-(Real.sqrt ν : ℂ)⁻¹ * (lcnsOp m lam ν U_s α c ρ u v Y).2.2) *
          normalModePhase ν α c t x).re := by
      rw [mul_add ν, real_mul_two_re, real_mul_two_re, real_mul_two_re, real_mul_two_re,
        real_mul_two_re]
      have hlin : ∀ a b c d e f : ℂ,
          2 * a.re + 2 * b.re + 2 * c.re - (2 * d.re + 2 * e.re) - 2 * f.re =
          2 * (a + b + c - (d + e) - f).re := by
        intro a b c d e f
        simp only [Complex.add_re, Complex.sub_re]
        ring
      rw [hlin]
      congr 2
      simp only [lcnsOp_apply]
      push_cast
      rw [← hs_sq]
      have hI : (Complex.I * α / (Real.sqrt ν : ℂ)) ^ 2 = -(α ^ 2 / (Real.sqrt ν : ℂ) ^ 2) := by
        rw [div_pow, mul_pow, Complex.I_sq]
        ring
      rw [hI]
      field_simp [hsC]
      ring
    rw [hsum, hcomp3]
    simp
  · intro t x
    have hdiv_tend : Filter.Tendsto (fun y : ℝ ↦ y / Real.sqrt ν) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hs Filter.tendsto_id
    have hwave_tend : ∀ {f : ℝ → ℂ}, Filter.Tendsto f Filter.atTop (nhds 0) →
        Filter.Tendsto (normalModeWave ν α c f t x) Filter.atTop (nhds 0) := by
      intro f hf
      have h1 : Filter.Tendsto (fun y : ℝ ↦ f (y / Real.sqrt ν) * normalModePhase ν α c t x)
          Filter.atTop (nhds 0) := by
        simpa using (hf.comp hdiv_tend).mul_const (normalModePhase ν α c t x)
      have h2 : Filter.Tendsto
          (fun y : ℝ ↦ 2 * (f (y / Real.sqrt ν) * normalModePhase ν α c t x).re)
          Filter.atTop (nhds 0) := by
        simpa using (Complex.continuous_re.continuousAt.tendsto.comp h1).const_mul (2 : ℝ)
      exact h2
    refine ⟨?_, ?_, hwave_tend hbc.2.2.1, hwave_tend hbc.2.2.2⟩
    · simp [normalModeWave_apply, hbc.1]
    · simp [normalModeWave_apply, hbc.2.1]

end

end HydrodynamicStability
