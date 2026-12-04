module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Statistics.HighDimensional.SoftThresholding

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# Generalized Averaged Nonexpansive Operators

This module introduces $(\gamma, \mu)$-generalized averaged nonexpansive (GAN) operators on
seminormed and normed additive commutative groups under standard Lean axioms, along with
fixed-point contractive operators, the exponent-ratio function
$\psi_\gamma(\alpha) = (1 - \alpha^\gamma)/(1 - \alpha)^\gamma$, inclusion and
exponent-monotonicity theorems, composition bounds, and concrete separation witnesses.

A map $T : E \to E$ is *$(\gamma, \mu)$-generalized averaged* (`IsGeneralizedAveraged γ μ T`) if
$\gamma > 0$, $\mu > 0$, and
$$\|T(x) - T(y)\|^\gamma + \mu \|(x - T(x)) - (y - T(y))\|^\gamma \le \|x - y\|^\gamma$$
for all $x, y \in E$. When $\gamma = 2$ on a real inner product space, this recovers
$\alpha$-averaged operators with $\mu = (1 - \alpha)/\alpha$ and firmly nonexpansive operators at
$\mu = 1$.

## Main declarations

- `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged`,
  `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_def`,
  `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_iff`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.pos_exp`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.pos_const`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.ineq`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.fixedPt_ineq`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.mono_const`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.lipschitzWith_one`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.continuous`,
  `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_id`,
  `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_const`: definition and basic API for
  $(\gamma, \mu)$-generalized averaged operators.
- `PaperLib.GeneralizedAveraged.ganSet`, `PaperLib.GeneralizedAveraged.ganSet_def`,
  `PaperLib.GeneralizedAveraged.mem_ganSet_iff`: set of $(\gamma, \mu)$-generalized averaged
  operators admitting at least one fixed point.
- `PaperLib.GeneralizedAveraged.IsFPContractive`,
  `PaperLib.GeneralizedAveraged.isFPContractive_def`,
  `PaperLib.GeneralizedAveraged.isFPContractive_iff`,
  `PaperLib.GeneralizedAveraged.isFPContractive_id`,
  `PaperLib.GeneralizedAveraged.lipschitzWith_isFPContractive`: fixed-point contractive maps and
  strict Lipschitz inclusions.
- `PaperLib.GeneralizedAveraged.add_rpow_le_rpow_add`,
  `PaperLib.GeneralizedAveraged.rpow_add_le_rpow_of_le`: power monotonicity inequalities for
  nonnegative reals.
- `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.mono_exponent`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.mono_exponent_of_one_le`: exponent
  monotonicity for GAN operators.
- `PaperLib.GeneralizedAveraged.lipschitzWith_isGeneralizedAveraged`,
  `PaperLib.GeneralizedAveraged.isAveraged_iff_isGeneralizedAveraged_two`,
  `PaperLib.GeneralizedAveraged.isFirmlyNonexpansive_iff_isGeneralizedAveraged_two_one`:
  inclusions from strict contractions and exact inner-product equivalences with $\alpha$-averaged
  and firmly nonexpansive operators.
- `PaperLib.GeneralizedAveraged.ganRatioPsi`, `PaperLib.GeneralizedAveraged.ganRatioPsi_def`,
  `PaperLib.GeneralizedAveraged.strictAntiOn_ganRatioPsi`,
  `PaperLib.GeneralizedAveraged.tendsto_ganRatioPsi_nhdsLT_one_zero`,
  `PaperLib.GeneralizedAveraged.strictMonoOn_ganRatioPsi`,
  `PaperLib.GeneralizedAveraged.tendsto_ganRatioPsi_nhdsLT_one_atTop`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.isFPContractive`: monotonicity and boundary
  limits of $\psi_\gamma$ and the fixed-point contraction theorem for $0 < \gamma < 1$.
- `PaperLib.GeneralizedAveraged.monotone_isGeneralizedAveraged_one`,
  `PaperLib.GeneralizedAveraged.exists_isGeneralizedAveraged_ne_id_iff`,
  `PaperLib.GeneralizedAveraged.exists_isGeneralizedAveraged_ne_id_of_one_lt`: one-dimensional
  monotone $1$-Lipschitz maps and exact nontriviality criteria for
  `PaperLib.GeneralizedAveraged.ganSet`.
- `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.comp`,
  `PaperLib.GeneralizedAveraged.comp_mem_ganSet`,
  `PaperLib.GeneralizedAveraged.id_sub_smul_isGeneralizedAveraged_one`: composition stability for
  $\gamma \ge 1$ and forward-step GAN property.
- `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_one_softThreshold`,
  `PaperLib.GeneralizedAveraged.isFirmlyNonexpansive_chebyshevProj`,
  `PaperLib.GeneralizedAveraged.exists_mem_ganSet_comp_fixedPoints_empty`: soft-thresholding and
  alternating-projection separation witnesses.

## References

* P. L. Combettes, *Solving monotone inclusions via compositions of nonexpansive averaged
  operators*, Optimization **53** (2004), 475–504, `doi:10.1080/02331930412331327157`.
* P. L. Combettes and I. Yamada, *Compositions and convex combinations of averaged nonexpansive
  operators*, J. Math. Anal. Appl. **425** (2015), 55–70, `doi:10.1016/j.jmaa.2014.11.044`.
* Hong-Kun Xu, *Averaged mappings and the gradient-projection algorithm*, J. Optim. Theory Appl.
  **150** (2011), 360–378, `doi:10.1007/s10957-011-9837-z`.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer, 2017, `doi:10.1007/978-3-319-48311-5`.
* Kazimierz Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University
  Press, 1990, `doi:10.1017/cbo9780511526152`.
-/

public section

namespace PaperLib.GeneralizedAveraged

open Filter Topology
open scoped InnerProductSpace NNReal

/-! ### Definitions: Generalized Averaged and Fixed-Point Contractive Operators -/

section Defs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A map $T : E \to E$ on a seminormed additive commutative group is
*$(\gamma, \mu)$-generalized averaged* if $\gamma > 0$, $\mu > 0$, and
$\|T(x) - T(y)\|^\gamma + \mu \|(x - T(x)) - (y - T(y))\|^\gamma \le \|x - y\|^\gamma$ for all
$x, y \in E$. -/
@[expose] def IsGeneralizedAveraged (γ μ : ℝ) (T : E → E) : Prop :=
  0 < γ ∧ 0 < μ ∧
    ∀ x y : E, ‖T x - T y‖ ^ γ + μ * ‖(x - T x) - (y - T y)‖ ^ γ ≤ ‖x - y‖ ^ γ

/-- Definitional equality for `IsGeneralizedAveraged`. -/
theorem isGeneralizedAveraged_def (γ μ : ℝ) (T : E → E) :
    IsGeneralizedAveraged γ μ T =
      (0 < γ ∧ 0 < μ ∧
        ∀ x y : E, ‖T x - T y‖ ^ γ + μ * ‖(x - T x) - (y - T y)‖ ^ γ ≤ ‖x - y‖ ^ γ) :=
  rfl

/-- Characterization of `IsGeneralizedAveraged` by positivity of $\gamma, \mu$ and the defining
power inequality. -/
@[grind =]
theorem isGeneralizedAveraged_iff {γ μ : ℝ} {T : E → E} :
    IsGeneralizedAveraged γ μ T ↔
      0 < γ ∧ 0 < μ ∧
        ∀ x y : E, ‖T x - T y‖ ^ γ + μ * ‖(x - T x) - (y - T y)‖ ^ γ ≤ ‖x - y‖ ^ γ :=
  Iff.rfl

/-- The exponent $\gamma$ of a $(\gamma, \mu)$-generalized averaged operator is strictly
positive. -/
theorem IsGeneralizedAveraged.pos_exp {γ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ μ T) :
    0 < γ :=
  hT.1

/-- The averaging weight $\mu$ of a $(\gamma, \mu)$-generalized averaged operator is strictly
positive. -/
theorem IsGeneralizedAveraged.pos_const {γ μ : ℝ} {T : E → E}
    (hT : IsGeneralizedAveraged γ μ T) : 0 < μ :=
  hT.2.1

/-- Pointwise defining inequality of a $(\gamma, \mu)$-generalized averaged operator. -/
theorem IsGeneralizedAveraged.ineq {γ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ μ T)
    (x y : E) :
    ‖T x - T y‖ ^ γ + μ * ‖(x - T x) - (y - T y)‖ ^ γ ≤ ‖x - y‖ ^ γ :=
  hT.2.2 x y

/-- Fixed-point specialization of the GAN inequality: if $\bar{x} \in \mathrm{Fix}(T)$, then
$\|T(x) - \bar{x}\|^\gamma + \mu \|x - T(x)\|^\gamma \le \|x - \bar{x}\|^\gamma$. -/
theorem IsGeneralizedAveraged.fixedPt_ineq {γ μ : ℝ} {T : E → E}
    (hT : IsGeneralizedAveraged γ μ T) (x : E) {xBar : E}
    (hxBar : xBar ∈ Function.fixedPoints T) :
    ‖T x - xBar‖ ^ γ + μ * ‖x - T x‖ ^ γ ≤ ‖x - xBar‖ ^ γ := by
  have hxBar_eq : T xBar = xBar := hxBar
  have h := hT.ineq x xBar
  simpa only [hxBar_eq, sub_self, sub_zero] using h

/-- Monotonicity of `IsGeneralizedAveraged` in the weight $\mu$: any smaller positive weight
$0 < \mu' \le \mu$ remains valid. -/
theorem IsGeneralizedAveraged.mono_const {γ μ μ' : ℝ} {T : E → E}
    (hT : IsGeneralizedAveraged γ μ T) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    IsGeneralizedAveraged γ μ' T := by
  refine ⟨hT.pos_exp, hμ', fun x y ↦ ?_⟩
  have hnonneg : 0 ≤ ‖(x - T x) - (y - T y)‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  have hmul : μ' * ‖(x - T x) - (y - T y)‖ ^ γ ≤ μ * ‖(x - T x) - (y - T y)‖ ^ γ :=
    mul_le_mul_of_nonneg_right hle hnonneg
  linarith [hT.ineq x y]

/-- Every $(\gamma, \mu)$-generalized averaged operator is $1$-Lipschitz (nonexpansive). -/
theorem IsGeneralizedAveraged.lipschitzWith_one {γ μ : ℝ} {T : E → E}
    (hT : IsGeneralizedAveraged γ μ T) : LipschitzWith 1 T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hnonneg : 0 ≤ μ * ‖(x - T x) - (y - T y)‖ ^ γ :=
    mul_nonneg hT.pos_const.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hpow : ‖T x - T y‖ ^ γ ≤ ‖x - y‖ ^ γ := by linarith [hT.ineq x y]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hT.pos_exp).mp hpow

/-- Every $(\gamma, \mu)$-generalized averaged operator is continuous. -/
theorem IsGeneralizedAveraged.continuous {γ μ : ℝ} {T : E → E}
    (hT : IsGeneralizedAveraged γ μ T) : Continuous T :=
  hT.lipschitzWith_one.continuous

/-- The identity map is $(\gamma, \mu)$-generalized averaged for all $\gamma > 0$ and $\mu > 0$. -/
theorem isGeneralizedAveraged_id {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    IsGeneralizedAveraged γ μ (id : E → E) := by
  refine ⟨hγ, hμ, fun x y ↦ ?_⟩
  simp [Real.zero_rpow hγ.ne']

/-- Any constant map is $(\gamma, \mu)$-generalized averaged whenever $\gamma > 0$ and
$0 < \mu \le 1$. -/
theorem isGeneralizedAveraged_const {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (c : E) : IsGeneralizedAveraged γ μ (fun _ : E ↦ c) := by
  refine ⟨hγ, hμ0, fun x y ↦ ?_⟩
  have hsub : (x - c) - (y - c) = x - y := by abel
  rw [sub_self, norm_zero, Real.zero_rpow hγ.ne', zero_add, hsub]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hμ1

/-- The set of $(\gamma, \mu)$-generalized averaged operators on $E$ with nonempty fixed-point
set. -/
@[expose] def ganSet (γ μ : ℝ) : Set (E → E) :=
  {T | (Function.fixedPoints T).Nonempty ∧ IsGeneralizedAveraged γ μ T}

/-- Definitional equality for `ganSet`. -/
theorem ganSet_def (γ μ : ℝ) :
    (ganSet γ μ : Set (E → E)) =
      {T | (Function.fixedPoints T).Nonempty ∧ IsGeneralizedAveraged γ μ T} :=
  rfl

/-- Membership characterization for `ganSet`. -/
@[grind =]
theorem mem_ganSet_iff {γ μ : ℝ} {T : E → E} :
    T ∈ ganSet γ μ ↔ (Function.fixedPoints T).Nonempty ∧ IsGeneralizedAveraged γ μ T :=
  Iff.rfl

/-- A map $T : E \to E$ is *fixed-point $\rho$-contractive* if $\rho \in (0, 1)$,
$\mathrm{Fix}(T)$ is nonempty, and $\|T(x) - \bar{x}\| \le \rho \|x - \bar{x}\|$ for all
$x \notin \mathrm{Fix}(T)$ and $\bar{x} \in \mathrm{Fix}(T)$. -/
@[expose] def IsFPContractive (ρ : ℝ) (T : E → E) : Prop :=
  ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ (Function.fixedPoints T).Nonempty ∧
    ∀ x ∉ Function.fixedPoints T, ∀ xBar ∈ Function.fixedPoints T, ‖T x - xBar‖ ≤ ρ * ‖x - xBar‖

/-- Definitional equality for `IsFPContractive`. -/
theorem isFPContractive_def (ρ : ℝ) (T : E → E) :
    IsFPContractive ρ T =
      (ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ (Function.fixedPoints T).Nonempty ∧
        ∀ x ∉ Function.fixedPoints T, ∀ xBar ∈ Function.fixedPoints T,
          ‖T x - xBar‖ ≤ ρ * ‖x - xBar‖) :=
  rfl

/-- Characterization of `IsFPContractive`. -/
@[grind =]
theorem isFPContractive_iff {ρ : ℝ} {T : E → E} :
    IsFPContractive ρ T ↔
      ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ (Function.fixedPoints T).Nonempty ∧
        ∀ x ∉ Function.fixedPoints T, ∀ xBar ∈ Function.fixedPoints T,
          ‖T x - xBar‖ ≤ ρ * ‖x - xBar‖ :=
  Iff.rfl

/-- The identity map is vacuously fixed-point $\rho$-contractive for any $\rho \in (0, 1)$. -/
theorem isFPContractive_id {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    IsFPContractive ρ (id : E → E) :=
  ⟨hρ, ⟨0, rfl⟩, fun _ hx ↦ False.elim (hx rfl)⟩

/-- Any $\rho$-Lipschitz contraction with $\rho \in (0, 1)$ and a nonempty fixed-point set is
fixed-point $\rho$-contractive. -/
theorem lipschitzWith_isFPContractive {T : E → E} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hT : LipschitzWith ⟨ρ, hρ.1.le⟩ T) (hfix : (Function.fixedPoints T).Nonempty) :
    IsFPContractive ρ T := by
  refine ⟨hρ, hfix, fun x _ xBar hxBar ↦ ?_⟩
  have hxBar_eq : T xBar = xBar := hxBar
  have hdist : ‖T x - T xBar‖ ≤ ρ * ‖x - xBar‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hT.dist_le_mul x xBar
  rwa [hxBar_eq] at hdist

end Defs

/-! ### Power Inequalities and Exponent Monotonicity -/

section PowerInequalities

/-- Superadditivity of $t \mapsto t^\gamma$ on $[0, \infty)$ for $\gamma \ge 1$:
$a^\gamma + b^\gamma \le (a + b)^\gamma$. -/
theorem add_rpow_le_rpow_add {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 1 ≤ γ) :
    a ^ γ + b ^ γ ≤ (a + b) ^ γ :=
  Real.add_rpow_le_rpow_add ha hb hγ

/-- Monotonicity of power-sum domination in the exponent: if $0 \le a, b, c$,
$0 < \gamma < \gamma'$, and $a^\gamma + b^\gamma \le c^\gamma$, then
$a^{\gamma'} + b^{\gamma'} \le c^{\gamma'}$. -/
theorem rpow_add_le_rpow_of_le {a b c γ γ' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hγ : 0 < γ) (hγγ' : γ < γ') (hle : a ^ γ + b ^ γ ≤ c ^ γ) :
    a ^ γ' + b ^ γ' ≤ c ^ γ' := by
  have hγ' : 0 < γ' := hγ.trans hγγ'
  have hnorm : (a ^ γ' + b ^ γ') ^ (1 / γ') ≤ (a ^ γ + b ^ γ) ^ (1 / γ) :=
    Real.rpow_add_rpow_le ha hb hγ hγγ'.le
  have hrhs : (a ^ γ + b ^ γ) ^ (1 / γ) ≤ c := by
    calc (a ^ γ + b ^ γ) ^ (1 / γ)
        ≤ (c ^ γ) ^ (1 / γ) := Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = c := by rw [one_div]; exact Real.rpow_rpow_inv hc hγ.ne'
  have hpow : ((a ^ γ' + b ^ γ') ^ (1 / γ')) ^ γ' ≤ c ^ γ' :=
    Real.rpow_le_rpow (by positivity) (hnorm.trans hrhs) hγ'.le
  rwa [one_div, Real.rpow_inv_rpow (by positivity) hγ'.ne'] at hpow

/-- Increasing the exponent of a $(\gamma_1, \mu)$-generalized averaged operator from $\gamma_1$ to
$\gamma_2 > \gamma_1$ yields a $(\gamma_2, \mu^{\gamma_2/\gamma_1})$-generalized averaged
operator. -/
theorem IsGeneralizedAveraged.mono_exponent {E : Type*} [SeminormedAddCommGroup E]
    {γ₁ γ₂ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ₁ μ T) (hγ : γ₁ < γ₂) :
    IsGeneralizedAveraged γ₂ (μ ^ (γ₂ / γ₁)) T := by
  have hγ₁ : 0 < γ₁ := hT.pos_exp
  have hμ : 0 < μ := hT.pos_const
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ
  refine ⟨hγ₂, Real.rpow_pos_of_pos hμ _, fun x y ↦ ?_⟩
  let a : ℝ := ‖T x - T y‖
  let b : ℝ := μ ^ (1 / γ₁) * ‖(x - T x) - (y - T y)‖
  let c : ℝ := ‖x - y‖
  have hb₁ : b ^ γ₁ = μ * ‖(x - T x) - (y - T y)‖ ^ γ₁ := by
    dsimp only [b]
    rw [Real.mul_rpow (Real.rpow_nonneg hμ.le _) (norm_nonneg _), one_div,
      Real.rpow_inv_rpow hμ.le hγ₁.ne']
  have hb₂ : b ^ γ₂ = μ ^ (γ₂ / γ₁) * ‖(x - T x) - (y - T y)‖ ^ γ₂ := by
    dsimp only [b]
    rw [Real.mul_rpow (Real.rpow_nonneg hμ.le _) (norm_nonneg _), ← Real.rpow_mul hμ.le,
      one_div_mul_eq_div]
  have hle : a ^ γ₁ + b ^ γ₁ ≤ c ^ γ₁ := by rw [hb₁]; exact hT.ineq x y
  have hres := rpow_add_le_rpow_of_le (norm_nonneg _) (by positivity) (norm_nonneg _) hγ₁ hγ hle
  rwa [hb₂] at hres

/-- When $\mu \ge 1$, increasing the exponent from $\gamma_1$ to $\gamma_2 > \gamma_1$ preserves
the same weight $\mu$. -/
theorem IsGeneralizedAveraged.mono_exponent_of_one_le {E : Type*} [SeminormedAddCommGroup E]
    {γ₁ γ₂ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ₁ μ T) (hγ : γ₁ < γ₂)
    (hμ : 1 ≤ μ) : IsGeneralizedAveraged γ₂ μ T := by
  have hmono := hT.mono_exponent hγ
  have hratio : 1 ≤ γ₂ / γ₁ := (one_le_div hT.pos_exp).mpr hγ.le
  have hle : μ ≤ μ ^ (γ₂ / γ₁) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hμ hratio
  exact hmono.mono_const hT.pos_const hle

end PowerInequalities

/-! ### Inclusions from Strict Contractions and Inner-Product Equivalences -/

section InclusionsAndEquivalences

/-- Every $\rho$-Lipschitz strict contraction ($\rho \in (0, 1)$) on a seminormed group is
$(\gamma, (1 - \rho^\gamma)/(1 + \rho)^\gamma)$-generalized averaged for every $\gamma > 0$. -/
theorem lipschitzWith_isGeneralizedAveraged {E : Type*} [SeminormedAddCommGroup E] {T : E → E}
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hT : LipschitzWith ⟨ρ, hρ.1.le⟩ T)
    {γ : ℝ} (hγ : 0 < γ) :
    IsGeneralizedAveraged γ ((1 - ρ ^ γ) / (1 + ρ) ^ γ) T := by
  have hρ_pow : ρ ^ γ < 1 := Real.rpow_lt_one hρ.1.le hρ.2 hγ
  have h1ρ_pos : 0 < 1 + ρ := by linarith [hρ.1]
  have hμ_pos : 0 < (1 - ρ ^ γ) / (1 + ρ) ^ γ :=
    div_pos (sub_pos.mpr hρ_pow) (Real.rpow_pos_of_pos h1ρ_pos _)
  refine ⟨hγ, hμ_pos, fun x y ↦ ?_⟩
  have hLip : ‖T x - T y‖ ≤ ρ * ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hT.dist_le_mul x y
  have hres_le : ‖(x - T x) - (y - T y)‖ ≤ (1 + ρ) * ‖x - y‖ := by
    have hsub : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by abel
    rw [hsub]
    calc ‖(x - y) - (T x - T y)‖
        ≤ ‖x - y‖ + ‖T x - T y‖ := _root_.norm_sub_le _ _
      _ ≤ ‖x - y‖ + ρ * ‖x - y‖ := add_le_add_right hLip _
      _ = (1 + ρ) * ‖x - y‖ := by ring
  have hterm1 : ‖T x - T y‖ ^ γ ≤ ρ ^ γ * ‖x - y‖ ^ γ := by
    calc ‖T x - T y‖ ^ γ
        ≤ (ρ * ‖x - y‖) ^ γ := Real.rpow_le_rpow (norm_nonneg _) hLip hγ.le
      _ = ρ ^ γ * ‖x - y‖ ^ γ := Real.mul_rpow hρ.1.le (norm_nonneg _)
  have hterm2 :
      (1 - ρ ^ γ) / (1 + ρ) ^ γ * ‖(x - T x) - (y - T y)‖ ^ γ ≤
        (1 - ρ ^ γ) * ‖x - y‖ ^ γ := by
    have hpow2 : ‖(x - T x) - (y - T y)‖ ^ γ ≤ (1 + ρ) ^ γ * ‖x - y‖ ^ γ := by
      calc ‖(x - T x) - (y - T y)‖ ^ γ
          ≤ ((1 + ρ) * ‖x - y‖) ^ γ := Real.rpow_le_rpow (norm_nonneg _) hres_le hγ.le
        _ = (1 + ρ) ^ γ * ‖x - y‖ ^ γ := Real.mul_rpow h1ρ_pos.le (norm_nonneg _)
    calc (1 - ρ ^ γ) / (1 + ρ) ^ γ * ‖(x - T x) - (y - T y)‖ ^ γ
        ≤ (1 - ρ ^ γ) / (1 + ρ) ^ γ * ((1 + ρ) ^ γ * ‖x - y‖ ^ γ) :=
          mul_le_mul_of_nonneg_left hpow2 hμ_pos.le
      _ = (1 - ρ ^ γ) * ‖x - y‖ ^ γ := by
          field_simp [(Real.rpow_pos_of_pos h1ρ_pos γ).ne']
  linarith

/-- On a real inner product space, $\alpha$-averagedness ($\alpha \in (0, 1)$) is equivalent to
$(2, (1 - \alpha)/\alpha)$-generalized averagedness. -/
theorem isAveraged_iff_isGeneralizedAveraged_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {T : E → E} :
    IsAveraged α T ↔ IsGeneralizedAveraged 2 ((1 - α) / α) T := by
  constructor
  · intro hT
    refine ⟨by norm_num, div_pos (sub_pos.mpr hα.2) hα.1, fun x y ↦ ?_⟩
    simpa only [Real.rpow_two] using hT.norm_sub_sq_add_div_le x y
  · intro hT
    rw [isAveraged_iff]
    let N : E → E := fun z ↦ (1 - α⁻¹) • z + α⁻¹ • T z
    have hN : ∀ z : E, (1 - α) • z + α • N z = T z := fun z ↦ by
      dsimp only [N]
      rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ hα.1.ne', one_smul,
        ← add_assoc, ← add_smul]
      simp
    refine ⟨hα, N, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun z ↦ (hN z).symm⟩
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsubT : T x - T y = (1 - α) • (x - y) + α • (N x - N y) := by
      rw [← hN x, ← hN y, smul_sub, smul_sub]; abel
    have hsubI : (x - T x) - (y - T y) = α • ((x - y) - (N x - N y)) := by
      rw [← hN x, ← hN y, sub_smul, sub_smul, one_smul, one_smul, smul_sub, smul_sub, smul_sub]
      abel
    have hineq := hT.ineq x y
    simp only [Real.rpow_two] at hineq
    rw [hsubT, norm_one_sub_smul_add_smul_sq, hsubI, norm_smul, Real.norm_of_nonneg hα.1.le,
      mul_pow] at hineq
    have hdiv_eq :
        (1 - α) / α * (α ^ 2 * ‖(x - y) - (N x - N y)‖ ^ 2) =
          α * (1 - α) * ‖(x - y) - (N x - N y)‖ ^ 2 := by field_simp [hα.1.ne']
    rw [hdiv_eq] at hineq
    have hsq : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
      le_of_mul_le_mul_left (by linarith) hα.1
    nlinarith [norm_nonneg (N x - N y), norm_nonneg (x - y)]

/-- Firm nonexpansiveness coincides with $(2, 1)$-generalized averagedness on any seminormed
additive commutative group. -/
theorem isFirmlyNonexpansive_iff_isGeneralizedAveraged_two_one {E : Type*}
    [SeminormedAddCommGroup E] {T : E → E} :
    IsFirmlyNonexpansive T ↔ IsGeneralizedAveraged 2 1 T := by
  simp [isFirmlyNonexpansive_iff, isGeneralizedAveraged_iff]

end InclusionsAndEquivalences

/-! ### The Ratio Function $\psi_\gamma$ and Fixed-Point Contraction for $\gamma \in (0, 1)$ -/

section RatioPsiAndFPContraction

/-- The ratio function $\psi_\gamma(\alpha) = (1 - \alpha^\gamma) / (1 - \alpha)^\gamma$
governing the transition between $(\gamma, \mu)$-generalized averagedness and fixed-point
contraction. -/
@[expose] noncomputable def ganRatioPsi (γ α : ℝ) : ℝ :=
  (1 - α ^ γ) / (1 - α) ^ γ

/-- Definitional equality for `ganRatioPsi`. -/
theorem ganRatioPsi_def (γ α : ℝ) :
    ganRatioPsi γ α = (1 - α ^ γ) / (1 - α) ^ γ :=
  rfl

private lemma continuousOn_ganRatioPsi {γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (ganRatioPsi γ) (Set.Ico 0 1) := by
  refine ContinuousOn.div ?_ ?_ fun α hα ↦ ?_
  · exact continuousOn_const.sub (Real.continuous_rpow_const hγ.le).continuousOn
  · exact ((Real.continuous_rpow_const hγ.le).comp (continuous_const.sub continuous_id)
      ).continuousOn
  · exact (Real.rpow_pos_of_pos (sub_pos.mpr hα.2) γ).ne'

private lemma hasDerivAt_ganRatioPsi {γ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (ganRatioPsi γ) (γ * (1 - α ^ (γ - 1)) / (1 - α) ^ (γ + 1)) α := by
  have hα_pos : 0 < α := hα.1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hf : HasDerivAt (fun x : ℝ ↦ 1 - x ^ γ) (-(γ * α ^ (γ - 1))) α := by
    simpa only [zero_sub] using (Real.hasDerivAt_rpow_const (Or.inl hα_pos.ne')).const_sub 1
  have hg : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ γ) (-(γ * (1 - α) ^ (γ - 1))) α := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) α := by
      simpa only [id_eq, zero_sub] using (hasDerivAt_id' α).const_sub 1
    have hc := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl h1α_pos.ne')).comp α hsub
    simpa only [Function.comp_def, mul_neg, mul_one] using hc
  have hdiv := hf.div hg (Real.rpow_pos_of_pos h1α_pos γ).ne'
  refine hdiv.congr_deriv ?_
  have h1α_split : (1 - α) ^ γ = (1 - α) ^ (γ - 1) * (1 - α) := by
    rw [← Real.rpow_add_one h1α_pos.ne', sub_add_cancel]
  have hα_split : α ^ γ = α ^ (γ - 1) * α := by
    rw [← Real.rpow_add_one hα_pos.ne', sub_add_cancel]
  have h1α_sq : ((1 - α) ^ γ) ^ 2 = (1 - α) ^ (γ - 1) * (1 - α) ^ (γ + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1α_pos.le, ← Real.rpow_add h1α_pos]
    congr 1; push_cast; ring
  have hne_pow : (1 - α) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos h1α_pos _).ne'
  have hne_pow1 : (1 - α) ^ (γ + 1) ≠ 0 := (Real.rpow_pos_of_pos h1α_pos _).ne'
  rw [h1α_sq]
  calc (-(γ * α ^ (γ - 1)) * (1 - α) ^ γ - (1 - α ^ γ) * -(γ * (1 - α) ^ (γ - 1))) /
        ((1 - α) ^ (γ - 1) * (1 - α) ^ (γ + 1))
      = (γ * (1 - α) ^ (γ - 1) * ((1 - α ^ γ) - α ^ (γ - 1) * (1 - α))) /
          ((1 - α) ^ (γ - 1) * (1 - α) ^ (γ + 1)) := by rw [h1α_split]; ring
    _ = (γ * (1 - α) ^ (γ - 1) * (1 - α ^ (γ - 1))) /
          ((1 - α) ^ (γ - 1) * (1 - α) ^ (γ + 1)) := by
          rw [mul_one_sub, ← hα_split]; ring_nf
    _ = γ * (1 - α ^ (γ - 1)) / (1 - α) ^ (γ + 1) := by field_simp [hne_pow, hne_pow1]

/-- For $0 < \gamma < 1$, $\psi_\gamma$ is strictly antitone on $[0, 1)$. -/
theorem strictAntiOn_ganRatioPsi {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictAntiOn (ganRatioPsi γ) (Set.Ico 0 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico 0 1) (continuousOn_ganRatioPsi hγ0)
    (f' := fun α ↦ γ * (1 - α ^ (γ - 1)) / (1 - α) ^ (γ + 1)) ?_ ?_
  · intro α hα; rw [interior_Ico] at hα; exact (hasDerivAt_ganRatioPsi hα).hasDerivWithinAt
  · intro α hα; rw [interior_Ico] at hα
    have hpow : 1 < α ^ (γ - 1) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_lt_rpow_of_exponent_gt hα.1 hα.2 (sub_neg.mpr hγ1)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hγ0 (sub_neg.mpr hpow))
      (Real.rpow_pos_of_pos (sub_pos.mpr hα.2) _)

private lemma tendsto_one_sub_rpow_div_one_sub (γ : ℝ) :
    Tendsto (fun α : ℝ ↦ (1 - α ^ γ) / (1 - α)) (𝓝[<] 1) (𝓝 γ) := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ γ) γ 1 := by
    simpa only [Real.one_rpow, mul_one] using Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hts : Tendsto (slope (fun x : ℝ ↦ x ^ γ) 1) (𝓝[<] 1) (𝓝 γ) :=
    hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
  refine hts.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hne : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hα)
  have hne' : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
  rw [slope_def_field, Real.one_rpow]
  field_simp [hne, hne']
  ring

/-- For $\gamma < 1$, $\psi_\gamma(\alpha) \to 0$ as $\alpha \to 1^-$. -/
theorem tendsto_ganRatioPsi_nhdsLT_one_zero {γ : ℝ} (hγ1 : γ < 1) :
    Tendsto (ganRatioPsi γ) (𝓝[<] 1) (𝓝 0) := by
  have hpow : Tendsto (fun α : ℝ ↦ (1 - α) ^ (1 - γ)) (𝓝[<] 1) (𝓝 0) := by
    have hcont : Continuous (fun α : ℝ ↦ (1 - α) ^ (1 - γ)) :=
      (Real.continuous_rpow_const (sub_nonneg.mpr hγ1.le)).comp (continuous_const.sub continuous_id)
    have hlim : Tendsto (fun α : ℝ ↦ (1 - α) ^ (1 - γ)) (𝓝[<] 1)
        (𝓝 ((1 - 1) ^ (1 - γ))) :=
      (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa only [sub_self, Real.zero_rpow (sub_pos.mpr hγ1).ne'] using hlim
  have hprod : Tendsto (fun α : ℝ ↦ ((1 - α ^ γ) / (1 - α)) * (1 - α) ^ (1 - γ))
      (𝓝[<] 1) (𝓝 (γ * 0)) := (tendsto_one_sub_rpow_div_one_sub γ).mul hpow
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hdiv_pow : (1 - α) ^ (1 - γ) = (1 - α) / (1 - α) ^ γ := by
    rw [Real.rpow_sub h1α, Real.rpow_one]
  rw [ganRatioPsi_def, hdiv_pow, div_mul_div_cancel₀ h1α.ne']

/-- For $\gamma > 1$, $\psi_\gamma$ is strictly monotone on $[0, 1)$. -/
theorem strictMonoOn_ganRatioPsi {γ : ℝ} (hγ : 1 < γ) :
    StrictMonoOn (ganRatioPsi γ) (Set.Ico 0 1) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 1) (continuousOn_ganRatioPsi hγ0)
    (f' := fun α ↦ γ * (1 - α ^ (γ - 1)) / (1 - α) ^ (γ + 1)) ?_ ?_
  · intro α hα; rw [interior_Ico] at hα; exact (hasDerivAt_ganRatioPsi hα).hasDerivWithinAt
  · intro α hα; rw [interior_Ico] at hα
    have hpow : α ^ (γ - 1) < 1 := Real.rpow_lt_one hα.1.le hα.2 (sub_pos.mpr hγ)
    exact div_pos (mul_pos hγ0 (sub_pos.mpr hpow)) (Real.rpow_pos_of_pos (sub_pos.mpr hα.2) _)

/-- For $\gamma > 1$, $\psi_\gamma(\alpha) \to +\infty$ as $\alpha \to 1^-$. -/
theorem tendsto_ganRatioPsi_nhdsLT_one_atTop {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (ganRatioPsi γ) (𝓝[<] 1) atTop := by
  have hden_pos : Tendsto (fun α : ℝ ↦ (1 - α) ^ (γ - 1)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun α : ℝ ↦ (1 - α) ^ (γ - 1)) :=
        (Real.continuous_rpow_const (sub_nonneg.mpr hγ.le)).comp
          (continuous_const.sub continuous_id)
      have hlim : Tendsto (fun α : ℝ ↦ (1 - α) ^ (γ - 1)) (𝓝[<] 1)
          (𝓝 ((1 - 1) ^ (γ - 1))) :=
        (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa only [sub_self, Real.zero_rpow (sub_pos.mpr hγ).ne'] using hlim
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact Real.rpow_pos_of_pos (sub_pos.mpr hα) _
  have hinv : Tendsto (fun α : ℝ ↦ ((1 - α) ^ (γ - 1))⁻¹) (𝓝[<] 1) atTop :=
    hden_pos.inv_tendsto_nhdsGT_zero
  have hprod := (tendsto_one_sub_rpow_div_one_sub γ).pos_mul_atTop (zero_lt_one.trans hγ) hinv
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hsplit : (1 - α) ^ γ = (1 - α) * (1 - α) ^ (γ - 1) := by
    rw [← Real.rpow_one_add' h1α.le (by linarith : (1 : ℝ) + (γ - 1) ≠ 0)]
    congr 1
    ring
  rw [ganRatioPsi_def, hsplit, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

/-- **Fixed-point contraction theorem for $0 < \gamma < 1$**: any $(\gamma, \mu)$-generalized
averaged operator on a normed additive commutative group with $0 < \gamma < 1$ and nonempty
fixed-point set is fixed-point $\rho$-contractive for some $\rho \in (0, 1)$. -/
theorem IsGeneralizedAveraged.isFPContractive {E : Type*} [NormedAddCommGroup E] {γ μ : ℝ}
    {T : E → E} (hT : IsGeneralizedAveraged γ μ T) (hγ : γ < 1)
    (hfix : (Function.fixedPoints T).Nonempty) : ∃ ρ : ℝ, IsFPContractive ρ T := by
  have hγ0 : 0 < γ := hT.pos_exp
  have hμ : 0 < μ := hT.pos_const
  have hev : ∀ᶠ ρ in 𝓝[<] 1, ganRatioPsi γ ρ < μ ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 :=
    ((tendsto_ganRatioPsi_nhdsLT_one_zero hγ).eventually (gt_mem_nhds hμ)).and
      (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨ρ, hψρ, hρ⟩ := hev.exists
  refine ⟨ρ, hρ, hfix, fun x hx xBar hxBar ↦ ?_⟩
  have hTx_ne : T x ≠ x := fun h ↦ hx h
  have hx_ne : x ≠ xBar := fun h ↦ hx (h ▸ hxBar)
  have hres_pos : 0 < ‖x - T x‖ := norm_sub_pos_iff.mpr hTx_ne.symm
  have hdist_pos : 0 < ‖x - xBar‖ := norm_sub_pos_iff.mpr hx_ne
  let α : ℝ := ‖T x - xBar‖ / ‖x - xBar‖
  have hα_nonneg : 0 ≤ α := div_nonneg (norm_nonneg _) hdist_pos.le
  have hLip : ‖T x - xBar‖ ≤ ‖x - xBar‖ := by
    have hxBar_eq : T xBar = xBar := hxBar
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, hxBar_eq] using
      hT.lipschitzWith_one.dist_le_mul x xBar
  have hα_lt_one : α < 1 := by
    refine lt_of_le_of_ne ((div_le_one hdist_pos).mpr hLip) fun h_eq ↦ ?_
    have heq_norm : ‖T x - xBar‖ = ‖x - xBar‖ := (div_eq_one_iff_eq hdist_pos.ne').mp h_eq
    have hfp := hT.fixedPt_ineq x hxBar
    rw [heq_norm] at hfp
    have hmul_pos : 0 < μ * ‖x - T x‖ ^ γ := mul_pos hμ (Real.rpow_pos_of_pos hres_pos _)
    linarith
  have hlower : (1 - α) * ‖x - xBar‖ ≤ ‖x - T x‖ := by
    have htri : ‖x - xBar‖ ≤ ‖x - T x‖ + ‖T x - xBar‖ := by
      have hsplit : x - xBar = (x - T x) + (T x - xBar) := by abel
      rw [hsplit]; exact norm_add_le _ _
    have hmul : α * ‖x - xBar‖ = ‖T x - xBar‖ := div_mul_cancel₀ _ hdist_pos.ne'
    linarith
  have hfp := hT.fixedPt_ineq x hxBar
  have hT_eq : ‖T x - xBar‖ = α * ‖x - xBar‖ := (div_mul_cancel₀ _ hdist_pos.ne').symm
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt_one
  have hpow_lower : (1 - α) ^ γ * ‖x - xBar‖ ^ γ ≤ ‖x - T x‖ ^ γ := by
    calc (1 - α) ^ γ * ‖x - xBar‖ ^ γ
        = ((1 - α) * ‖x - xBar‖) ^ γ := (Real.mul_rpow h1α_pos.le hdist_pos.le).symm
      _ ≤ ‖x - T x‖ ^ γ := Real.rpow_le_rpow (by positivity) hlower hγ0.le
  have hcomb : (α ^ γ + μ * (1 - α) ^ γ) * ‖x - xBar‖ ^ γ ≤ 1 * ‖x - xBar‖ ^ γ := by
    have hTpow : ‖T x - xBar‖ ^ γ = α ^ γ * ‖x - xBar‖ ^ γ := by
      rw [hT_eq, Real.mul_rpow hα_nonneg hdist_pos.le]
    nlinarith
  have hcancel : α ^ γ + μ * (1 - α) ^ γ ≤ 1 :=
    le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hdist_pos _)
  have hμ_le_psi : μ ≤ ganRatioPsi γ α := by
    rw [ganRatioPsi_def, le_div_iff₀ (Real.rpow_pos_of_pos h1α_pos _)]; linarith
  have hα_le_ρ : α ≤ ρ := by
    by_contra hlt; push Not at hlt
    have hanti := strictAntiOn_ganRatioPsi hγ0 hγ ⟨hρ.1.le, hρ.2⟩ ⟨hα_nonneg, hα_lt_one⟩ hlt
    linarith
  rw [hT_eq]
  exact mul_le_mul_of_nonneg_right hα_le_ρ hdist_pos.le

end RatioPsiAndFPContraction

/-! ### 1D Monotone Operators, Nontriviality, Composition, and Forward Steps -/

section StructureAndComposition

/-- Every monotone $1$-Lipschitz map on $\mathbb{R}$ is $(1, 1)$-generalized averaged. -/
theorem monotone_isGeneralizedAveraged_one {T : ℝ → ℝ} (hMono : Monotone T)
    (hLip : LipschitzWith 1 T) : IsGeneralizedAveraged 1 1 T := by
  refine ⟨zero_lt_one, zero_lt_one, fun x y ↦ ?_⟩
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs]
  have hle : ∀ u v : ℝ, v ≤ u → |T u - T v| + |(u - T u) - (v - T v)| ≤ |u - v| := by
    intro u v hvu
    have hTu : 0 ≤ T u - T v := sub_nonneg.mpr (hMono hvu)
    have hdist : |T u - T v| ≤ |u - v| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hLip.dist_le_mul u v
    have hsub : T u - T v ≤ u - v := by
      rwa [abs_of_nonneg hTu, abs_of_nonneg (sub_nonneg.mpr hvu)] at hdist
    have hres : 0 ≤ (u - T u) - (v - T v) := by linarith
    rw [abs_of_nonneg hTu, abs_of_nonneg hres, abs_of_nonneg (sub_nonneg.mpr hvu)]
    linarith
  rcases le_total y x with hyx | hxy
  · exact hle x y hyx
  · rw [abs_sub_comm (T x) (T y), abs_sub_comm (x - T x) (y - T y), abs_sub_comm x y]
    exact hle y x hxy

/-- On any nontrivial normed additive commutative group, for $0 < \gamma \le 1$, there exists a
non-identity operator in `ganSet γ μ` if and only if $0 < \mu \le 1$. -/
theorem exists_isGeneralizedAveraged_ne_id_iff (E : Type*) [NormedAddCommGroup E]
    [Nontrivial E] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (μ : ℝ) :
    (∃ T : E → E, T ∈ ganSet γ μ ∧ T ≠ id) ↔ 0 < μ ∧ μ ≤ 1 := by
  constructor
  · rintro ⟨T, hT, hne⟩
    obtain ⟨hfix, hgan⟩ := mem_ganSet_iff.mp hT
    refine ⟨hgan.pos_const, ?_⟩
    obtain ⟨xBar, hxBar⟩ := hfix
    have hx_ne : ∃ x : E, T x ≠ x := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨x, hx⟩ := hx_ne
    have hres_pos : 0 < ‖x - T x‖ := norm_sub_pos_iff.mpr hx.symm
    have htri : ‖x - xBar‖ ≤ ‖T x - xBar‖ + ‖x - T x‖ := by
      have hsplit : x - xBar = (T x - xBar) + (x - T x) := by abel
      rw [hsplit]; exact norm_add_le _ _
    have hsubadd : ‖x - xBar‖ ^ γ ≤ ‖T x - xBar‖ ^ γ + ‖x - T x‖ ^ γ := by
      calc ‖x - xBar‖ ^ γ
          ≤ (‖T x - xBar‖ + ‖x - T x‖) ^ γ := Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le
        _ ≤ ‖T x - xBar‖ ^ γ + ‖x - T x‖ ^ γ :=
            Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hγ0.le hγ1
    have hfp := hgan.fixedPt_ineq x hxBar
    have hmul : μ * ‖x - T x‖ ^ γ ≤ 1 * ‖x - T x‖ ^ γ := by linarith
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hres_pos _)
  · rintro ⟨hμ0, hμ1⟩
    refine ⟨fun _ ↦ 0, mem_ganSet_iff.mpr ⟨⟨0, rfl⟩, isGeneralizedAveraged_const hγ0 hμ0 hμ1 0⟩,
      ?_⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    intro hid
    exact hv (congrFun hid v).symm

/-- On any nontrivial real normed space, for $\gamma > 1$ and any $\mu > 0$, there exists a
non-identity operator in `ganSet γ μ`. -/
theorem exists_isGeneralizedAveraged_ne_id_of_one_lt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {γ μ : ℝ} (hγ : 1 < γ) (hμ : 0 < μ) :
    ∃ T : E → E, T ∈ ganSet γ μ ∧ T ≠ id := by
  have hev : ∀ᶠ α in 𝓝[<] 1, μ < ganRatioPsi γ α ∧ α ∈ Set.Ioo (0 : ℝ) 1 :=
    ((tendsto_ganRatioPsi_nhdsLT_one_atTop hγ).eventually (eventually_gt_atTop μ)).and
      (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨α, hμα, hα⟩ := hev.exists
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hcoef : α ^ γ + μ * (1 - α) ^ γ ≤ 1 := by
    have hlt := (lt_div_iff₀ (Real.rpow_pos_of_pos h1α γ)).mp hμα
    linarith
  refine ⟨fun x ↦ α • x, mem_ganSet_iff.mpr ⟨⟨0, smul_zero α⟩, ⟨hγ0, hμ, fun x y ↦ ?_⟩⟩, ?_⟩
  · have h1 : ‖α • x - α • y‖ ^ γ = α ^ γ * ‖x - y‖ ^ γ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hα.1.le, Real.mul_rpow hα.1.le (norm_nonneg _)]
    have h2 : ‖(x - α • x) - (y - α • y)‖ ^ γ = (1 - α) ^ γ * ‖x - y‖ ^ γ := by
      have hsub : (x - α • x) - (y - α • y) = (1 - α) • (x - y) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg h1α.le, Real.mul_rpow h1α.le (norm_nonneg _)]
    rw [h1, h2]
    nlinarith [Real.rpow_nonneg (norm_nonneg (x - y)) γ]
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    intro hid
    have hsub : (α - 1) • v = 0 := by
      rw [sub_smul, one_smul, congrFun hid v, id_eq, sub_self]
    exact hv ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hα.2.ne))

/-- Composition stability of `IsGeneralizedAveraged` for $\gamma \ge 1$: if $T_1$ and $T_2$ are
$(\gamma, \mu_1)$- and $(\gamma, \mu_2)$-generalized averaged with $\gamma \ge 1$, then $T_1 \circ
T_2$ is $(\gamma, 2^{1 - \gamma} \min(\mu_1, \mu_2))$-generalized averaged. -/
theorem IsGeneralizedAveraged.comp {E : Type*} [SeminormedAddCommGroup E] {γ μ₁ μ₂ : ℝ}
    {T₁ T₂ : E → E} (hT₁ : IsGeneralizedAveraged γ μ₁ T₁)
    (hT₂ : IsGeneralizedAveraged γ μ₂ T₂) (hγ : 1 ≤ γ) :
    IsGeneralizedAveraged γ (2 ^ (1 - γ) * min μ₁ μ₂) (T₁ ∘ T₂) := by
  have hγ0 : 0 < γ := hT₁.pos_exp
  have hμ_pos : 0 < 2 ^ (1 - γ) * min μ₁ μ₂ :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (lt_min hT₁.pos_const hT₂.pos_const)
  refine ⟨hγ0, hμ_pos, fun x y ↦ ?_⟩
  let u : E := (x - T₂ x) - (y - T₂ y)
  let v : E := (T₂ x - T₁ (T₂ x)) - (T₂ y - T₁ (T₂ y))
  have huv : (x - (T₁ ∘ T₂) x) - (y - (T₁ ∘ T₂) y) = u + v := by
    dsimp only [u, v, Function.comp_apply]; abel
  have hpow_add : (‖u‖ + ‖v‖) ^ γ ≤ (2 : ℝ) ^ (γ - 1) * (‖u‖ ^ γ + ‖v‖ ^ γ) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖u‖₊ ‖v‖₊ hγ
  have hnorm_pow : ‖u + v‖ ^ γ ≤ (2 : ℝ) ^ (γ - 1) * (‖u‖ ^ γ + ‖v‖ ^ γ) :=
    (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le u v) hγ0.le).trans hpow_add
  have h2_cancel : (2 : ℝ) ^ (1 - γ) * (2 : ℝ) ^ (γ - 1) = 1 := by
    rw [← Real.rpow_add zero_lt_two]; ring_nf; exact Real.rpow_zero 2
  have hres_bound :
      (2 : ℝ) ^ (1 - γ) * min μ₁ μ₂ * ‖(x - (T₁ ∘ T₂) x) - (y - (T₁ ∘ T₂) y)‖ ^ γ ≤
        μ₁ * ‖v‖ ^ γ + μ₂ * ‖u‖ ^ γ := by
    rw [huv]
    calc (2 : ℝ) ^ (1 - γ) * min μ₁ μ₂ * ‖u + v‖ ^ γ
        ≤ (2 : ℝ) ^ (1 - γ) * min μ₁ μ₂ * ((2 : ℝ) ^ (γ - 1) * (‖u‖ ^ γ + ‖v‖ ^ γ)) :=
          mul_le_mul_of_nonneg_left hnorm_pow hμ_pos.le
      _ = min μ₁ μ₂ * ‖v‖ ^ γ + min μ₁ μ₂ * ‖u‖ ^ γ := by
          have hrearr :
              (2 : ℝ) ^ (1 - γ) * min μ₁ μ₂ * ((2 : ℝ) ^ (γ - 1) * (‖u‖ ^ γ + ‖v‖ ^ γ)) =
                ((2 : ℝ) ^ (1 - γ) * (2 : ℝ) ^ (γ - 1)) * (min μ₁ μ₂ * (‖v‖ ^ γ + ‖u‖ ^ γ)) := by
            ring
          rw [hrearr, h2_cancel, one_mul, mul_add]
      _ ≤ μ₁ * ‖v‖ ^ γ + μ₂ * ‖u‖ ^ γ := add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have h1 := hT₁.ineq (T₂ x) (T₂ y)
  have h2 := hT₂.ineq x y
  dsimp only [v, u] at hres_bound
  dsimp only [Function.comp_apply] at hres_bound ⊢
  linarith

/-- Composition of two operators in `ganSet` with $\gamma \ge 1$ belongs to `ganSet` provided the
composition has at least one fixed point. -/
theorem comp_mem_ganSet {E : Type*} [SeminormedAddCommGroup E] {γ μ₁ μ₂ : ℝ} {T₁ T₂ : E → E}
    (hγ : 1 ≤ γ) (hT₁ : T₁ ∈ ganSet γ μ₁) (hT₂ : T₂ ∈ ganSet γ μ₂)
    (hfix : (Function.fixedPoints (T₁ ∘ T₂)).Nonempty) :
    T₁ ∘ T₂ ∈ ganSet γ (2 ^ (1 - γ) * min μ₁ μ₂) :=
  ⟨hfix, (mem_ganSet_iff.mp hT₁).2.comp (mem_ganSet_iff.mp hT₂).2 hγ⟩

/-- If $T : E \to E$ on a real inner product space is firmly nonexpansive and satisfies the linear
lower bound $\alpha \|x - y\| \le \|T(x) - T(y)\|$ for some $\alpha \in (0, 1]$, then for every
$\beta \in (0, 2)$ the forward-step operator $x \mapsto x - \beta T(x)$ is $(1, \mu)$-generalized
averaged for some $\mu > 0$. -/
theorem id_sub_smul_isGeneralizedAveraged_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E → E} (hT : IsFirmlyNonexpansive T)
    {α β : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hlb : ∀ x y : E, α * ‖x - y‖ ≤ ‖T x - T y‖) (hβ : β ∈ Set.Ioo (0 : ℝ) 2) :
    ∃ μ > 0, IsGeneralizedAveraged 1 μ (fun x ↦ x - β • T x) := by
  let c : ℝ := 1 - α ^ 2 * β * (2 - β)
  have hα_sq_le : α ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2]
  have hβ_prod_pos : 0 < β * (2 - β) := mul_pos hβ.1 (sub_pos.mpr hβ.2)
  have hβ_prod_le : β * (2 - β) ≤ 1 := by nlinarith [sq_nonneg (β - 1)]
  have hc_nonneg : 0 ≤ c := by dsimp only [c]; nlinarith [sq_nonneg α]
  have hc_lt_one : c < 1 := by dsimp only [c]; nlinarith [sq_pos_of_pos hα.1]
  let ρ : ℝ := Real.sqrt c
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg c
  have hρ_sq : ρ ^ 2 = c := Real.sq_sqrt hc_nonneg
  have hρ_lt_one : ρ < 1 := by nlinarith
  let μ : ℝ := (1 - ρ) / β
  have hμ_pos : 0 < μ := div_pos (sub_pos.mpr hρ_lt_one) hβ.1
  refine ⟨μ, hμ_pos, zero_lt_one, hμ_pos, fun x y ↦ ?_⟩
  simp only [Real.rpow_one]
  let S : E → E := fun z ↦ z - β • T z
  have hS_sub : S x - S y = (x - y) - β • (T x - T y) := by dsimp only [S]; rw [smul_sub]; abel
  have hres_sub : (x - S x) - (y - S y) = β • (T x - T y) := by dsimp only [S]; rw [smul_sub]; abel
  have hcoco : ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := by
    simpa only [one_mul] using isFirmlyNonexpansive_iff_isCocoercive_one.mp hT x y
  have hS_sq : ‖S x - S y‖ ^ 2 ≤ (ρ * ‖x - y‖) ^ 2 := by
    rw [hS_sub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (T x - T y) (x - y),
      norm_smul, Real.norm_of_nonneg hβ.1.le, mul_pow]
    have hlb_sq : α ^ 2 * ‖x - y‖ ^ 2 ≤ ‖T x - T y‖ ^ 2 := by
      nlinarith [hlb x y, mul_nonneg hα.1.le (norm_nonneg (x - y))]
    have hineq1 :
        ‖x - y‖ ^ 2 - 2 * (β * ⟪T x - T y, x - y⟫_ℝ) + β ^ 2 * ‖T x - T y‖ ^ 2 ≤
          ‖x - y‖ ^ 2 - β * (2 - β) * ‖T x - T y‖ ^ 2 := by nlinarith [hβ.1]
    have hineq2 :
        ‖x - y‖ ^ 2 - β * (2 - β) * ‖T x - T y‖ ^ 2 ≤
          ‖x - y‖ ^ 2 - β * (2 - β) * (α ^ 2 * ‖x - y‖ ^ 2) := by nlinarith [hβ_prod_pos]
    rw [mul_pow, hρ_sq]
    dsimp only [c]
    linarith
  have hS_le : ‖S x - S y‖ ≤ ρ * ‖x - y‖ := by
    nlinarith [norm_nonneg (S x - S y), mul_nonneg hρ_nonneg (norm_nonneg (x - y))]
  have hLipT : ‖T x - T y‖ ≤ ‖x - y‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hT.lipschitzWith_one.dist_le_mul x y
  have hres_le : μ * ‖(x - S x) - (y - S y)‖ ≤ (1 - ρ) * ‖x - y‖ := by
    rw [hres_sub, norm_smul, Real.norm_of_nonneg hβ.1.le]
    have hmul_eq : μ * (β * ‖T x - T y‖) = (1 - ρ) * ‖T x - T y‖ := by
      dsimp only [μ]; field_simp [hβ.1.ne']
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_left hLipT (sub_nonneg.mpr hρ_lt_one.le)
  linarith

end StructureAndComposition

/-! ### Separation Witnesses: Soft Thresholding and Alternating Projections -/

section Witnesses

/-- **Soft-thresholding separation witness**: for every threshold $\lambda > 0$, scalar soft
thresholding $S_\lambda$ is $(1, 1)$-generalized averaged, yet fails to be
$(\gamma, \mu)$-generalized averaged for all $\gamma \in (0, 1)$ and $\mu > 0$, fails to be
fixed-point $\rho$-contractive for all $\rho \in \mathbb{R}$, and fails to be $\rho$-Lipschitz
for all $\rho \in (0, 1)$. -/
theorem isGeneralizedAveraged_one_softThreshold {lam : ℝ} (hlam : 0 < lam) :
    IsGeneralizedAveraged 1 1 (Real.softThreshold lam) ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ μ > 0,
        ¬ IsGeneralizedAveraged γ μ (Real.softThreshold lam)) ∧
      (∀ ρ : ℝ, ¬ IsFPContractive ρ (Real.softThreshold lam)) ∧
      (∀ ρ : ℝ, ∀ hρ : ρ ∈ Set.Ioo (0 : ℝ) 1,
        ¬ LipschitzWith ⟨ρ, hρ.1.le⟩ (Real.softThreshold lam)) := by
  have hgan11 : IsGeneralizedAveraged 1 1 (Real.softThreshold lam) :=
    monotone_isGeneralizedAveraged_one (Real.monotone_softThreshold lam)
      (Real.lipschitzWith_softThreshold hlam.le)
  have h0fix : (0 : ℝ) ∈ Function.fixedPoints (Real.softThreshold lam) :=
    Real.softThreshold_of_abs_le (by simpa only [abs_zero] using hlam.le)
  have hfix : (Function.fixedPoints (Real.softThreshold lam)).Nonempty := ⟨0, h0fix⟩
  have hnot_fp : ∀ ρ : ℝ, ¬ IsFPContractive ρ (Real.softThreshold lam) := by
    intro ρ hfp
    obtain ⟨hρ, -, hcontr⟩ := isFPContractive_iff.mp hfp
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
    let x : ℝ := 2 * lam / (1 - ρ)
    have hx_gt : lam < x := by dsimp only [x]; rw [lt_div_iff₀ h1ρ]; nlinarith [hρ.1]
    have hx_val : Real.softThreshold lam x = x - lam := Real.softThreshold_of_ge hlam.le hx_gt.le
    have hx_not_fix : x ∉ Function.fixedPoints (Real.softThreshold lam) := by
      intro hmem; have heq : Real.softThreshold lam x = x := hmem; linarith
    have hbound := hcontr x hx_not_fix 0 h0fix
    simp only [sub_zero, Real.norm_eq_abs, hx_val] at hbound
    rw [abs_of_pos (sub_pos.mpr hx_gt), abs_of_pos (hlam.trans hx_gt)] at hbound
    have hcancel : (1 - ρ) * x = 2 * lam := by dsimp only [x]; field_simp [h1ρ.ne']
    linarith
  refine ⟨hgan11, ?_, hnot_fp,
    fun ρ hρ hLip ↦ hnot_fp ρ (lipschitzWith_isFPContractive hρ hLip hfix)⟩
  intro γ hγ μ _ hgan
  obtain ⟨ρ, hfp⟩ := hgan.isFPContractive hγ.2 hfix
  exact hnot_fp ρ hfp

private lemma chebyshevProj_inner_le_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} (hs : NormedSpace.IsChebyshev s) (hs_conv : Convex ℝ s) (z : E) {w : E}
    (hw : w ∈ s) :
    ⟪z - NormedSpace.chebyshevProj hs z, w - NormedSpace.chebyshevProj hs z⟫_ℝ ≤ 0 := by
  have hinf : ‖z - NormedSpace.chebyshevProj hs z‖ = ⨅ u : s, ‖z - (u : E)‖ := by
    rw [NormedSpace.norm_sub_chebyshevProj_eq_infDist, Metric.infDist_eq_iInf]
    simp [dist_eq_norm]
  exact (norm_eq_iInf_iff_real_inner_le_zero hs_conv
    (NormedSpace.chebyshevProj_mem hs z)).mp hinf w hw

/-- On any real inner product space, the Chebyshev metric projection onto a convex Chebyshev subset
is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_chebyshevProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} (hs : NormedSpace.IsChebyshev s)
    (hs_conv : Convex ℝ s) :
    IsFirmlyNonexpansive (NormedSpace.chebyshevProj hs) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y
  set p := NormedSpace.chebyshevProj hs x
  set q := NormedSpace.chebyshevProj hs y
  have h1 : ⟪x - p, q - p⟫_ℝ ≤ 0 :=
    chebyshevProj_inner_le_zero hs hs_conv x (NormedSpace.chebyshevProj_mem hs y)
  have h2 : ⟪y - q, p - q⟫_ℝ ≤ 0 :=
    chebyshevProj_inner_le_zero hs hs_conv y (NormedSpace.chebyshevProj_mem hs x)
  have hneg : q - p = -(p - q) := by abel
  rw [hneg, inner_neg_right] at h1
  have hsplit : (x - p) - (y - q) = (x - y) - (p - q) := by abel
  have hdiff : 0 ≤ ⟪(x - p) - (y - q), p - q⟫_ℝ := by rw [inner_sub_left]; linarith
  rw [hsplit, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at hdiff
  linarith

private lemma isClosed_hyperbola_epigraph :
    IsClosed {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 1 ≤ z 0 * z 1} := by
  have heq : {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 1 ≤ z 0 * z 1} =
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ⁻¹' Set.Ici 0) ∩
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ⁻¹' Set.Ici 0) ∩
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1) ⁻¹' Set.Ici 1) := by
    ext z; simp [Set.mem_Ici, and_assoc]
  rw [heq]
  exact ((isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 1))).inter
    (isClosed_Ici.preimage ((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1)))

private lemma convex_hyperbola_epigraph :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 1 ≤ z 0 * z 1} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hxprod⟩ := hx
  obtain ⟨hy0, hy1, hyprod⟩ := hy
  refine ⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0),
    add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1), ?_⟩
  have hxy_nonneg : 0 ≤ x 0 * y 1 + y 0 * x 1 := by positivity
  have hxy_sq : (2 : ℝ) ^ 2 ≤ (x 0 * y 1 + y 0 * x 1) ^ 2 := by
    have hid : (x 0 * y 1 + y 0 * x 1) ^ 2 =
        (x 0 * y 1 - y 0 * x 1) ^ 2 + 4 * (x 0 * x 1) * (y 0 * y 1) := by ring
    nlinarith [sq_nonneg (x 0 * y 1 - y 0 * x 1), hid]
  have hxy_ge : 2 ≤ x 0 * y 1 + y 0 * x 1 := by nlinarith
  have hexp : (a * x 0 + b * y 0) * (a * x 1 + b * y 1) =
      a ^ 2 * (x 0 * x 1) + b ^ 2 * (y 0 * y 1) + a * b * (x 0 * y 1 + y 0 * x 1) := by ring
  change 1 ≤ (a * x 0 + b * y 0) * (a * x 1 + b * y 1)
  rw [hexp]
  nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

/-- **Alternating-projection composition witness**: in `EuclideanSpace ℝ (Fin 2)`, the metric
projections $T_1, T_2$ onto the disjoint closed convex sets
$C_1 = \{z \mid z_1 = 0\}$ and $C_2 = \{z \mid 0 \le z_0 \land 0 \le z_1 \land 1 \le z_0 z_1\}$
both belong to `ganSet 2 1`, and their composition $T_1 \circ T_2$ is $(2, 1/2)$-generalized
averaged, yet $\mathrm{Fix}(T_1 \circ T_2) = \emptyset$ and hence $T_1 \circ T_2 \notin
\mathrm{ganSet}(2, 1/2)$. -/
theorem exists_mem_ganSet_comp_fixedPoints_empty :
    ∃ T₁ T₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      T₁ ∈ ganSet 2 1 ∧ T₂ ∈ ganSet 2 1 ∧
        IsGeneralizedAveraged 2 (1 / 2) (T₁ ∘ T₂) ∧
        Function.fixedPoints (T₁ ∘ T₂) = ∅ ∧
        T₁ ∘ T₂ ∉ ganSet 2 (1 / 2) := by
  let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 1 = 0}
  let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 1 ≤ z 0 * z 1}
  have hC₁_closed : IsClosed C₁ := by
    have heq : C₁ = (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ⁻¹' {(0 : ℝ)} := by ext z; rfl
    rw [heq]; exact isClosed_singleton.preimage (PiLp.continuous_apply 2 _ 1)
  have hC₁_conv : Convex ℝ C₁ := by
    intro x hx y hy a b _ _ _
    have hx1 : x 1 = 0 := hx
    have hy1 : y 1 = 0 := hy
    change a * x 1 + b * y 1 = 0
    rw [hx1, hy1]; ring
  have hC₂_ne : C₂.Nonempty := ⟨WithLp.toLp 2 ![1, 1], by simp [C₂]⟩
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hC₁_cheb : NormedSpace.IsChebyshev C₁ :=
    NormedSpace.isChebyshev_of_surjective_inclusionInDoubleDual hrefl ⟨0, rfl⟩ hC₁_closed hC₁_conv
  have hC₂_cheb : NormedSpace.IsChebyshev C₂ :=
    NormedSpace.isChebyshev_of_surjective_inclusionInDoubleDual hrefl hC₂_ne
      isClosed_hyperbola_epigraph convex_hyperbola_epigraph
  let T₁ := NormedSpace.chebyshevProj hC₁_cheb
  let T₂ := NormedSpace.chebyshevProj hC₂_cheb
  have hT₁_gan : IsGeneralizedAveraged 2 1 T₁ :=
    isFirmlyNonexpansive_iff_isGeneralizedAveraged_two_one.mp
      (isFirmlyNonexpansive_chebyshevProj hC₁_cheb hC₁_conv)
  have hT₂_gan : IsGeneralizedAveraged 2 1 T₂ :=
    isFirmlyNonexpansive_iff_isGeneralizedAveraged_two_one.mp
      (isFirmlyNonexpansive_chebyshevProj hC₂_cheb convex_hyperbola_epigraph)
  have hcomp_gan : IsGeneralizedAveraged 2 (1 / 2) (T₁ ∘ T₂) := by
    have hcomp := hT₁_gan.comp hT₂_gan (by norm_num : (1 : ℝ) ≤ 2)
    rwa [show (2 : ℝ) ^ (1 - (2 : ℝ)) * min 1 1 = 1 / 2 by norm_num [Real.rpow_neg_one]] at hcomp
  have hfix_empty : Function.fixedPoints (T₁ ∘ T₂) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hx_eq : T₁ (T₂ x) = x := hx
    set y : EuclideanSpace ℝ (Fin 2) := T₂ x
    have hx1 : x 1 = 0 := by rw [← hx_eq]; exact NormedSpace.chebyshevProj_mem hC₁_cheb y
    have hyC₂ : y ∈ C₂ := NormedSpace.chebyshevProj_mem hC₂_cheb x
    have ⟨hy0, hy1, hyprod⟩ := hyC₂
    have hy1_pos : 0 < y 1 := by
      by_contra hle; push Not at hle
      rw [le_antisymm hle hy1, mul_zero] at hyprod; linarith
    have hx0_eq_y0 : x 0 = y 0 := by
      let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0, 0]
      have hinner₁ : ⟪y - x, z - x⟫_ℝ ≤ 0 := by
        rw [← hx_eq]
        exact chebyshevProj_inner_le_zero hC₁_cheb hC₁_conv y (by simp [C₁, z])
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hinner₁
      have hzx1 : (z - x).ofLp 1 = 0 := by change 0 - x 1 = 0; rw [hx1, sub_zero]
      have hzx0 : (z - x).ofLp 0 = y 0 - x 0 := rfl
      have hyx0 : (y - x).ofLp 0 = y 0 - x 0 := rfl
      simp only [star_trivial, hzx1, hzx0, hyx0, zero_mul, add_zero] at hinner₁
      nlinarith
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * y 0, y 1 / 2]
    have hwC₂ : w ∈ C₂ := ⟨mul_nonneg (by norm_num) hy0, div_nonneg hy1 (by norm_num),
      by change 1 ≤ (2 * y 0) * (y 1 / 2); linarith⟩
    have hinner₂ : ⟪x - y, w - y⟫_ℝ ≤ 0 :=
      chebyshevProj_inner_le_zero hC₂_cheb convex_hyperbola_epigraph x hwC₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hinner₂
    have hxy0 : (x - y).ofLp 0 = 0 := by change x 0 - y 0 = 0; rw [hx0_eq_y0, sub_self]
    have hxy1 : (x - y).ofLp 1 = -y 1 := by change x 1 - y 1 = -y 1; rw [hx1, zero_sub]
    have hwy1 : (w - y).ofLp 1 = -(y 1 / 2) := by change y 1 / 2 - y 1 = -(y 1 / 2); ring
    simp only [star_trivial, hxy0, hxy1, hwy1, mul_zero, zero_add] at hinner₂
    nlinarith [sq_pos_of_pos hy1_pos]
  obtain ⟨w₂, hw₂⟩ := hC₂_ne
  refine ⟨T₁, T₂,
    mem_ganSet_iff.mpr ⟨⟨0, NormedSpace.chebyshevProj_eq_self_of_mem hC₁_cheb rfl⟩, hT₁_gan⟩,
    mem_ganSet_iff.mpr ⟨⟨w₂, NormedSpace.chebyshevProj_eq_self_of_mem hC₂_cheb hw₂⟩, hT₂_gan⟩,
    hcomp_gan, hfix_empty, fun hmem ↦ ?_⟩
  obtain ⟨hne, -⟩ := mem_ganSet_iff.mp hmem
  exact hne.ne_empty hfix_empty

end Witnesses

end PaperLib.GeneralizedAveraged
