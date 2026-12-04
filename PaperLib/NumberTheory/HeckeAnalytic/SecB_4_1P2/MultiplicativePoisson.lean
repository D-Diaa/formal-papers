module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P2.PiecewisePoisson
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units

/-!
# Twisted Multiplicative Poisson Summation on $\mathbb{R}_{>0}$

This module builds on `PiecewisePoisson` to establish the twisted multiplicative Poisson summation
formulas on $\mathbb{R}_{>0}$ with finitely many jump discontinuities and unitary characters on
$e^{\mathbb{Z}}$:

1. **Characters of $e^{\mathbb{Z}} \subset \mathbb{R}_{>0}$ and smooth lifts**:
   `Real.expZSubgroup`, canonical angle representatives `Circle.negArgIco` in $[0, 2\pi)$, and
   smooth multiplicative lifts `Real.expSubgroupLift`.
2. **Fourier–Mellin identity and base-$\theta$ scaling**:
   `Real.fourier_expSubgroupLift_mul_comp_exp` and `Real.fourier_comp_rpow_eq_mellin`.
3. **Twisted multiplicative Poisson summation and invariance**:
   untwisted (`Real.tendsto_symmSum_fourier_comp_exp`), shifted, and basepoint twisted
   multiplicative Poisson summation formulas (`Real.tendsto_symmSum_mellin_exp_sub`,
   `Real.tendsto_symmSum_mellin_twisted`, and their character-bundled forms), continuous
   base-$\theta$ Poisson summation (`Real.tsum_comp_rpow_eq_tsum_mellin`), invariance under
   $m \mapsto -m$ and $2\pi i \mathbb{Z}$-shifts (`Complex.symmSum_neg_eq`,
   `Complex.tendsto_symmSum_add_int_of_tendsto_cofinite`,
   `Complex.tendsto_symmSum_mellin_shift_two_pi_mul_int`,
   `Complex.tendsto_mellin_vertical_cofinite`), and an explicit discontinuous non-vacuity witness
   (`Real.tendsto_symmSum_inv_one_add_two_pi_I_mul`).

## Main declarations

* `Real.expZUnit`, `Real.expZSubgroup`, `Real.expZGen`, `Real.expZPow`,
  `Real.instDiscreteTopologyExpZSubgroup`
* `Circle.negArgIco`, `Circle.existsUnique_mem_Ico_exp_neg`
* `Real.expSubgroupLift`, `Real.existsUnique_mem_Ico_character_exp`, `Real.expSubgroupLift_expZPow`
* `Real.fourier_expSubgroupLift_mul_comp_exp`, `Real.fourier_comp_rpow_eq_mellin`
* `Real.tendsto_symmSum_fourier_comp_exp`, `Real.tendsto_symmSum_mellin_exp_sub`,
  `Real.tendsto_symmSum_mellin_exp_sub_of_char`, `Real.tendsto_symmSum_mellin_twisted`,
  `Real.tendsto_symmSum_mellin_twisted_of_char`, `Real.tsum_comp_rpow_eq_tsum_mellin`
* `Complex.symmSum_neg_eq`, `Complex.tendsto_symmSum_add_int_of_tendsto_cofinite`,
  `Complex.tendsto_symmSum_mellin_shift_two_pi_mul_int`,
  `Complex.tendsto_mellin_vertical_cofinite`
* `Real.discontinuousInvWitness`, `Real.mellin_discontinuousInvWitness`,
  `Real.tendsto_symmSum_inv_one_add_two_pi_I_mul`
-/

@[expose] public section

open Complex MeasureTheory Set Filter Asymptotics TopologicalSpace
open scoped Real Topology FourierTransform Interval

namespace Real

/-! ### 1. Characters of `e^ℤ ⊂ ℝ_{>0}` and smooth lifts -/

section ExpCharacters

/-- The unit `e = Real.exp 1` in `ℝˣ`. -/
noncomputable def expZUnit : ℝˣ := Units.mk0 (Real.exp 1) (Real.exp_pos 1).ne'

/-- Definitional unfolding of `Real.expZUnit`. -/
theorem expZUnit_def : expZUnit = Units.mk0 (Real.exp 1) (Real.exp_pos 1).ne' := rfl

/-- The coerced real value of `Real.expZUnit` is `Real.exp 1`. -/
@[simp] theorem expZUnit_val : ((expZUnit : ℝˣ) : ℝ) = Real.exp 1 := rfl

/-- The multiplicative subgroup $e^{\mathbb{Z}} \subset \mathbb{R}^\times$. -/
noncomputable def expZSubgroup : Subgroup ℝˣ := Subgroup.zpowers expZUnit

/-- Definitional unfolding of `Real.expZSubgroup`. -/
theorem expZSubgroup_def : expZSubgroup = Subgroup.zpowers expZUnit := rfl

/-- The generator $e = \exp(1)$ of `Real.expZSubgroup`. -/
noncomputable def expZGen : expZSubgroup := ⟨expZUnit, Subgroup.mem_zpowers expZUnit⟩

/-- Definitional unfolding of `Real.expZGen`. -/
theorem expZGen_def : expZGen = ⟨expZUnit, Subgroup.mem_zpowers expZUnit⟩ := rfl

/-- The $m$-th power $e^m$ inside `Real.expZSubgroup`. -/
noncomputable def expZPow (m : ℤ) : expZSubgroup := expZGen ^ m

/-- Definitional unfolding of `Real.expZPow`. -/
theorem expZPow_def (m : ℤ) : expZPow m = expZGen ^ m := rfl

/-- At `m = 1`, `expZPow 1 = expZGen`. -/
@[simp] theorem expZPow_one : expZPow 1 = expZGen := zpow_one expZGen

/-- Multiplicativity of `expZPow`: `expZPow (m + n) = expZPow m * expZPow n`. -/
@[simp] theorem expZPow_add (m n : ℤ) : expZPow (m + n) = expZPow m * expZPow n :=
  zpow_add expZGen m n

/-- Coerced real value of `expZPow m`: `((expZPow m : ℝˣ) : ℝ) = Real.exp m`. -/
@[simp]
theorem expZPow_val (m : ℤ) : (((expZPow m : expZSubgroup) : ℝˣ) : ℝ) = Real.exp m := by
  change ((expZUnit ^ m : ℝˣ) : ℝ) = Real.exp m
  rw [Units.val_zpow_eq_zpow_val, expZUnit_val, ← Real.rpow_intCast,
    Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]

private lemma mem_expZSubgroup_iff (u : ℝˣ) :
    u ∈ expZSubgroup ↔ ∃ m : ℤ, u = expZUnit ^ m := by
  rw [expZSubgroup_def, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩

/-- The discrete multiplicative subgroup $e^{\mathbb{Z}} \subset \mathbb{R}^\times$ carries the
discrete topology. -/
instance instDiscreteTopologyExpZSubgroup : DiscreteTopology expZSubgroup := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  let U : Set ℝˣ := Units.val ⁻¹' Set.Ioo (Real.exp (-1)) (Real.exp 1)
  have hU_open : IsOpen U := isOpen_Ioo.preimage Units.continuous_val
  have hpre : ((↑) : expZSubgroup → ℝˣ) ⁻¹' U = {1} := by
    ext ⟨u, hu⟩
    simp only [Set.mem_preimage, U, Set.mem_Ioo, Set.mem_singleton_iff, Subtype.ext_iff,
      OneMemClass.coe_one]
    obtain ⟨m, rfl⟩ := (mem_expZSubgroup_iff u).mp hu
    have hval : ((expZUnit ^ m : ℝˣ) : ℝ) = Real.exp m := by
      simpa [expZPow_def, expZGen_def] using expZPow_val m
    rw [hval, Real.exp_lt_exp, Real.exp_lt_exp]
    constructor
    · rintro ⟨h1, h2⟩
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast h1
      have hm2 : m < (1 : ℤ) := by exact_mod_cast h2
      have hm0 : m = 0 := by omega
      simp [hm0]
    · intro h
      have hval1 : Real.exp m = 1 := by
        have := congrArg (fun x : ℝˣ ↦ (x : ℝ)) h
        simpa [hval] using this
      have hm0 : (m : ℝ) = 0 := Real.exp_injective (by simpa [Real.exp_zero] using hval1)
      rw [hm0]
      constructor <;> norm_num
  rw [← hpre]
  exact hU_open.preimage continuous_subtype_val

end ExpCharacters

end Real

namespace Circle

/-- Canonical representative `u₀ ∈ [0, 2π)` satisfying `Circle.exp (-u₀) = z`. -/
noncomputable def negArgIco (z : Circle) : ℝ :=
  if Complex.arg z ≤ 0 then -Complex.arg z else 2 * π - Complex.arg z

/-- Definitional unfolding of `Circle.negArgIco`. -/
theorem negArgIco_def (z : Circle) :
    z.negArgIco = if Complex.arg z ≤ 0 then -Complex.arg z else 2 * π - Complex.arg z := rfl

/-- `Circle.negArgIco z` always lies in `[0, 2π)`. -/
theorem negArgIco_mem_Ico (z : Circle) : z.negArgIco ∈ Set.Ico (0 : ℝ) (2 * π) := by
  rw [negArgIco_def]
  have hlo : -π < Complex.arg (z : ℂ) := Complex.neg_pi_lt_arg z
  have hhi : Complex.arg (z : ℂ) ≤ π := Complex.arg_le_pi z
  split_ifs with h
  · exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  · push Not at h; exact ⟨by linarith, by linarith⟩

/-- Applying `Circle.exp` to `z.negArgIco` gives `z⁻¹`. -/
@[simp]
theorem exp_negArgIco (z : Circle) : Circle.exp z.negArgIco = z⁻¹ := by
  rw [negArgIco_def]
  split_ifs with h
  · rw [Circle.exp_neg, Circle.exp_arg]
  · rw [Circle.exp_sub, Circle.exp_two_pi, one_div, Circle.exp_arg]

/-- Applying `Circle.exp (-·)` to `z.negArgIco` recovers `z`. -/
theorem exp_neg_negArgIco (z : Circle) : Circle.exp (-z.negArgIco) = z := by
  rw [Circle.exp_neg, exp_negArgIco, inv_inv]

/-- Unique existence of `u₀ ∈ [0, 2π)` with `Circle.exp (-u₀) = z`. -/
theorem existsUnique_mem_Ico_exp_neg (z : Circle) :
    ∃! u₀ : ℝ, u₀ ∈ Set.Ico (0 : ℝ) (2 * π) ∧ Circle.exp (-u₀) = z := by
  refine ⟨z.negArgIco, ⟨negArgIco_mem_Ico z, exp_neg_negArgIco z⟩, fun u ⟨hu, hxu⟩ ↦ ?_⟩
  have h1 : Circle.exp u = Circle.exp z.negArgIco := by
    calc Circle.exp u = (Circle.exp (-u))⁻¹ := by rw [Circle.exp_neg, inv_inv]
      _ = (Circle.exp (-z.negArgIco))⁻¹ := by rw [hxu, exp_neg_negArgIco]
      _ = Circle.exp z.negArgIco := by rw [Circle.exp_neg, inv_inv]
  exact Circle.exp_injOn_Ico (by linarith) hu (negArgIco_mem_Ico z) h1

end Circle

namespace Real

section ExpLift

/-- The smooth multiplicative lift $\tilde{\chi}(t) = t^{-i u_0}$ to $\mathbb{R}_{>0}$ associated
to a real phase parameter `u₀ : ℝ`. -/
noncomputable def expSubgroupLift (u₀ : ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-Complex.I * (u₀ : ℂ))

/-- Definitional unfolding of `Real.expSubgroupLift`. -/
theorem expSubgroupLift_def (u₀ t : ℝ) :
    expSubgroupLift u₀ t = (t : ℂ) ^ (-Complex.I * (u₀ : ℂ)) := rfl

/-- Evaluation of `Real.expSubgroupLift` at `Real.exp x`:
`(Real.exp x : ℂ) ^ (-I * u₀) = Complex.exp (-I * u₀ * x)`. -/
@[simp]
theorem expSubgroupLift_exp (u₀ x : ℝ) :
    expSubgroupLift u₀ (Real.exp x) = Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ)) := by
  rw [expSubgroupLift_def, Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_nonneg]), mul_comm (x : ℂ)]

/-- Multiplicativity of `Real.expSubgroupLift` on `ℝ_{>0}`. -/
theorem expSubgroupLift_mul {u₀ t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    expSubgroupLift u₀ (t₁ * t₂) = expSubgroupLift u₀ t₁ * expSubgroupLift u₀ t₂ := by
  simp only [expSubgroupLift_def, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg ht₁.le ht₂.le _

/-- Norm of `Real.expSubgroupLift` on `ℝ_{>0}` is `1`. -/
@[simp]
theorem norm_expSubgroupLift (u₀ : ℝ) {t : ℝ} (ht : 0 < t) : ‖expSubgroupLift u₀ t‖ = 1 := by
  rw [← Real.exp_log ht, expSubgroupLift_exp, Complex.norm_exp]; simp

/-- Uniqueness of the phase `u₀ ∈ [0, 2π)` characterizing a continuous character `χ` of
$e^{\mathbb{Z}}$. -/
theorem existsUnique_mem_Ico_character_exp (χ : PontryaginDual expZSubgroup) :
    ∃! u₀ : ℝ, u₀ ∈ Set.Ico (0 : ℝ) (2 * π) ∧ Circle.exp (-u₀) = χ expZGen :=
  Circle.existsUnique_mem_Ico_exp_neg (χ expZGen)

/-- `Real.expSubgroupLift (χ expZGen).negArgIco` agrees with `χ` on every
$e^m \in e^{\mathbb{Z}}$. -/
theorem expSubgroupLift_expZPow (χ : PontryaginDual expZSubgroup) (m : ℤ) :
    expSubgroupLift (χ expZGen).negArgIco (Real.exp m) = (χ (expZPow m) : ℂ) := by
  rw [expSubgroupLift_exp, expZPow_def, map_zpow, Circle.coe_zpow]
  conv_rhs => rw [← Circle.exp_neg_negArgIco (χ expZGen), Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

end ExpLift

/-! ### 2. The Fourier–Mellin identity and base-`θ` scaling -/

section FourierMellin

/-- **Fourier–Mellin identity**: for `ϕ₀(t) = t^{-i u₀} * ϕ(t)` on `ℝ_{>0}`,
$\mathcal{F}(x \mapsto \phi_0(e^x))(y) = \mathcal{M}\phi(-i u_0 - 2\pi i y)$. -/
theorem fourier_expSubgroupLift_mul_comp_exp (ϕ : ℝ → ℂ) (u₀ y : ℝ) :
    𝓕 (fun x : ℝ ↦ expSubgroupLift u₀ (Real.exp x) * ϕ (Real.exp x)) y =
      mellin ϕ (-Complex.I * (u₀ : ℂ) - 2 * (π : ℂ) * I * (y : ℂ)) := by
  have hm := mellin_eq_fourier ϕ (s := -Complex.I * (u₀ : ℂ) - 2 * (π : ℂ) * I * (y : ℂ))
  have hs_re : (-Complex.I * (u₀ : ℂ) - 2 * (π : ℂ) * I * (y : ℂ)).re = 0 := by simp
  have hs_im : (-Complex.I * (u₀ : ℂ) - 2 * (π : ℂ) * I * (y : ℂ)).im = -(u₀ + 2 * π * y) := by
    simp [mul_comm]; ring
  rw [hm, hs_re, hs_im]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, expSubgroupLift_exp]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Base-$\theta$ logarithmic Fourier–Mellin identity for $\theta > 1$:
$\mathcal{F}(x \mapsto \phi(\theta^x))(y) =
(\log \theta)^{-1} \mathcal{M}\phi(-2\pi i y / \log \theta)$. -/
theorem fourier_comp_rpow_eq_mellin (ϕ : ℝ → ℂ) {θ : ℝ} (hθ : 1 < θ) (y : ℝ) :
    𝓕 (fun x : ℝ ↦ ϕ (θ ^ x)) y =
      ((Real.log θ : ℂ)⁻¹) * mellin ϕ (-2 * (π : ℂ) * I * (y : ℂ) / (Real.log θ : ℂ)) := by
  have hlog_pos : 0 < Real.log θ := Real.log_pos hθ
  have hlog_ne : Real.log θ ≠ 0 := hlog_pos.ne'
  rw [show (fun x : ℝ ↦ ϕ (θ ^ x)) = fun x : ℝ ↦ ϕ (Real.exp (x * Real.log θ)) from
      funext fun x ↦ by rw [Real.rpow_def_of_pos (zero_lt_one.trans hθ), mul_comm],
    Real.fourier_real_eq_integral_exp_smul]
  have hsub := Measure.integral_comp_mul_right
    (fun u : ℝ ↦ Complex.exp (↑(-2 * π * (u * (y / Real.log θ))) * I) * ϕ (Real.exp u))
    (Real.log θ)
  have hfm := fourier_expSubgroupLift_mul_comp_exp ϕ 0 (y / Real.log θ)
  simp only [expSubgroupLift_exp, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    zero_sub, ofReal_div] at hfm
  rw [Real.fourier_real_eq_integral_exp_smul] at hfm
  have hint_eq : (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * y) * I) • ϕ (Real.exp (x * Real.log θ))) =
      fun x : ℝ ↦ Complex.exp (↑(-2 * π * ((x * Real.log θ) * (y / Real.log θ))) * I) *
        ϕ (Real.exp (x * Real.log θ)) := by
    ext x; simp only [smul_eq_mul]; congr 2; field_simp [hlog_ne]
  rw [hint_eq, hsub, abs_of_pos (inv_pos.mpr hlog_pos), Complex.real_smul, Complex.ofReal_inv]
  congr 1
  have harg : -(2 * (π : ℂ) * I * ((y : ℂ) / (Real.log θ : ℂ))) =
      -2 * (π : ℂ) * I * (y : ℂ) / (Real.log θ : ℂ) := by ring
  rw [← harg, ← hfm]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp [smul_eq_mul, mul_assoc]

end FourierMellin

/-! ### 3. Twisted multiplicative Poisson summation and $2\pi i \mathbb{Z}$ invariance -/

section TwistedPoisson

private lemma tendsto_exp_nhdsGT (x : ℝ) :
    Tendsto Real.exp (𝓝[>] x) (𝓝[>] (Real.exp x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Real.continuous_exp.continuousAt.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with y hy; exact Real.exp_lt_exp.2 hy)

private lemma tendsto_exp_nhdsLT (x : ℝ) :
    Tendsto Real.exp (𝓝[<] x) (𝓝[<] (Real.exp x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Real.continuous_exp.continuousAt.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with y hy; exact Real.exp_lt_exp.2 hy)

private lemma piecewise_pullback_from_pos
    {ϕ ϕ' : ℝ → ℂ} {T : Finset ℝ} {b : ℝ} (u₀ : ℝ)
    (hlimR : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ (𝓝[>] t) (𝓝 L))
    (hlimL : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ (𝓝[<] t) (𝓝 L))
    (hcont : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ t)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → HasDerivAt ϕ (ϕ' t) t)
    (hcont' : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ' t)
    (hϕ_decay : (fun x : ℝ ↦ ϕ (Real.exp x)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ'_decay : (fun x : ℝ ↦ Real.exp x * ϕ' (Real.exp x)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ'_bdd : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi (0 : ℝ) →
      BddAbove ((fun t ↦ ‖ϕ' t‖) '' K)) :
    let f : ℝ → ℂ := fun x ↦ expSubgroupLift u₀ (Real.exp x) * ϕ (Real.exp x)
    let f' : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ)) *
      ((Real.exp x : ℂ) * ϕ' (Real.exp x) - Complex.I * (u₀ : ℂ) * ϕ (Real.exp x))
    let T' : Finset ℝ := (T.filter (0 < ·)).image Real.log
    (∀ x : ℝ, ∃ L, Tendsto f (𝓝[>] x) (𝓝 L)) ∧
    (∀ x : ℝ, ∃ L, Tendsto f (𝓝[<] x) (𝓝 L)) ∧
    (∀ x : ℝ, x ∉ T' → ContinuousAt f x) ∧
    (∀ x : ℝ, x ∉ T' → HasDerivAt f (f' x) x) ∧
    (∀ x : ℝ, x ∉ T' → ContinuousAt f' x) ∧
    (f =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b))) ∧
    (f' =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b))) ∧
    (∀ K : Set ℝ, IsCompact K → BddAbove ((fun x ↦ ‖f' x‖) '' K)) ∧
    (∀ x : ℝ, x ∉ T' ↔ Real.exp x ∉ T) := by
  intro f f' T'
  have hT'_iff : ∀ x : ℝ, x ∉ T' ↔ Real.exp x ∉ T := fun x ↦ by
    simp only [T', Finset.mem_image, Finset.mem_filter, not_exists, not_and]
    exact ⟨fun h hxT ↦ h (Real.exp x) ⟨hxT, Real.exp_pos x⟩ (Real.log_exp x),
      fun h t ⟨hxT, ht⟩ hlog ↦ h (by rwa [← hlog, Real.exp_log ht])⟩
  have hchi_cont : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ))) := by
    fun_prop
  have hchi_deriv : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ ↦ Complex.exp (-Complex.I * (u₀ : ℂ) * (y : ℂ)))
      (-Complex.I * (u₀ : ℂ) * Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ))) x := fun x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ -Complex.I * (u₀ : ℂ) * (y : ℂ))
        (-Complex.I * (u₀ : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (u₀ : ℂ))
    simpa [mul_comm] using hd.cexp
  have hchi_norm : ∀ x : ℝ, ‖Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ))‖ = 1 := fun x ↦ by
    have harg : -Complex.I * (u₀ : ℂ) * (x : ℂ) = ((-(u₀ * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hf_eq : ∀ x : ℝ, f x = Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ)) * ϕ (Real.exp x) :=
    fun x ↦ by simp [f, expSubgroupLift_exp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hT'_iff⟩
  · intro x; obtain ⟨L, hL⟩ := hlimR (Real.exp x) (Real.exp_pos x)
    refine ⟨Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ)) * L, ?_⟩
    exact ((hchi_cont.continuousAt.mono_left nhdsWithin_le_nhds).mul
      (hL.comp (tendsto_exp_nhdsGT x))).congr (fun z ↦ (hf_eq z).symm)
  · intro x; obtain ⟨L, hL⟩ := hlimL (Real.exp x) (Real.exp_pos x)
    refine ⟨Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ)) * L, ?_⟩
    exact ((hchi_cont.continuousAt.mono_left nhdsWithin_le_nhds).mul
      (hL.comp (tendsto_exp_nhdsLT x))).congr (fun z ↦ (hf_eq z).symm)
  · intro x hx
    have hfc : ContinuousAt (fun z : ℝ ↦ Complex.exp (-Complex.I * (u₀ : ℂ) * (z : ℂ)) *
        ϕ (Real.exp z)) x :=
      hchi_cont.continuousAt.mul
        ((hcont (Real.exp x) (Real.exp_pos x) ((hT'_iff x).1 hx)).comp
          Real.continuous_exp.continuousAt)
    exact hfc.congr (Eventually.of_forall fun z ↦ (hf_eq z).symm)
  · intro x hx
    have hcomp_deriv : HasDerivAt (fun y : ℝ ↦ ϕ (Real.exp y))
        ((Real.exp x : ℂ) * ϕ' (Real.exp x)) x := by
      have hd := (hderiv (Real.exp x) (Real.exp_pos x) ((hT'_iff x).1 hx)).scomp x
        (Real.hasDerivAt_exp x)
      simpa [Function.comp_def, mul_comm, Complex.real_smul] using hd
    have hmul_d := (hchi_deriv x).mul hcomp_deriv
    rw [show (-Complex.I * (u₀ : ℂ) * Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ)) *
        ϕ (Real.exp x) + Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ)) *
          ((Real.exp x : ℂ) * ϕ' (Real.exp x))) = f' x from by dsimp only [f']; ring] at hmul_d
    exact hmul_d.congr_of_eventuallyEq (Eventually.of_forall hf_eq)
  · intro x hx
    have hcϕ := (hcont (Real.exp x) (Real.exp_pos x) ((hT'_iff x).1 hx)).comp
      Real.continuous_exp.continuousAt
    have hcϕ' := (hcont' (Real.exp x) (Real.exp_pos x) ((hT'_iff x).1 hx)).comp
      Real.continuous_exp.continuousAt
    exact hchi_cont.continuousAt.mul
      (((Complex.continuous_ofReal.continuousAt.comp Real.continuous_exp.continuousAt).mul hcϕ').sub
        (continuousAt_const.mul hcϕ))
  · obtain ⟨c, hc⟩ := hϕ_decay.bound
    refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [hc] with x hx
    rwa [hf_eq, norm_mul, hchi_norm, one_mul]
  · refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans
      (hϕ'_decay.sub (hϕ_decay.const_mul_left (Complex.I * (u₀ : ℂ))))
    dsimp only [f']; rw [norm_mul, hchi_norm, one_mul]
  · intro K hK
    have hK_sub : Real.exp '' K ⊆ Ioi (0 : ℝ) := by rintro _ ⟨x, _, rfl⟩; exact Real.exp_pos x
    obtain ⟨M₁, hM₁⟩ := hϕ'_bdd (Real.exp '' K) (hK.image Real.continuous_exp) hK_sub
    have hϕ_bdd_K : BddAbove ((fun x : ℝ ↦ ‖ϕ (Real.exp x)‖) '' K) := by
      rcases hK.bddAbove_image continuousOn_id with ⟨B, hB⟩
      rcases hK.bddBelow_image continuousOn_id with ⟨A, hA⟩
      have hR_exp : ∀ x : ℝ, ∃ L, Tendsto (fun z : ℝ ↦ ϕ (Real.exp z)) (𝓝[>] x) (𝓝 L) := fun x ↦
        let ⟨L, hL⟩ := hlimR (Real.exp x) (Real.exp_pos x)
        ⟨L, hL.comp (tendsto_exp_nhdsGT x)⟩
      have hL_exp : ∀ x : ℝ, ∃ L, Tendsto (fun z : ℝ ↦ ϕ (Real.exp z)) (𝓝[<] x) (𝓝 L) := fun x ↦
        let ⟨L, hL⟩ := hlimL (Real.exp x) (Real.exp_pos x)
        ⟨L, hL.comp (tendsto_exp_nhdsLT x)⟩
      obtain ⟨M₂, hM₂⟩ := bddAbove_norm_Icc_of_limits hR_exp hL_exp A B
      refine ⟨M₂, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hM₂ (mem_image_of_mem _ ⟨hA (mem_image_of_mem _ hx), hB (mem_image_of_mem _ hx)⟩)
    obtain ⟨M₂, hM₂⟩ := hϕ_bdd_K
    obtain ⟨M₃, hM₃⟩ := (hK.image Real.continuous_exp).bddAbove_image continuousOn_id
    refine ⟨max M₃ 0 * max M₁ 0 + ‖(u₀ : ℂ)‖ * max M₂ 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [f']; rw [norm_mul, hchi_norm, one_mul]
    have h1 := norm_sub_le ((Real.exp x : ℂ) * ϕ' (Real.exp x))
      (Complex.I * (u₀ : ℂ) * ϕ (Real.exp x))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos x).le,
      norm_mul, norm_mul, Complex.norm_I, one_mul] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · exact mul_le_mul ((hM₃ (mem_image_of_mem _ (mem_image_of_mem _ hx))).trans (le_max_left _ _))
        ((hM₁ (mem_image_of_mem _ (mem_image_of_mem _ hx))).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_left
        ((hM₂ (mem_image_of_mem _ hx)).trans (le_max_left _ _)) (norm_nonneg _)

/-- **Shifted twisted multiplicative Poisson summation**:
for `ϕ : ℝ → ℂ` piecewise-$C^1$ on `(0, ∞)` with finite jump set `T` and `O(|x| ^ (-b))`
logarithmic decay (`1 < b`) for both `ϕ(e^x)` and `e^x ϕ'(e^x)`, for every `x : ℝ` and `u₀ : ℝ`,
the symmetric Mellin series converges to the twisted jump-averaged sum over `e^{x + ℤ}`. -/
theorem tendsto_symmSum_mellin_exp_sub
    {ϕ ϕ' : ℝ → ℂ} {T : Finset ℝ} {b : ℝ} (hb : 1 < b) (u₀ : ℝ)
    (hlimR : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ (𝓝[>] t) (𝓝 L))
    (hlimL : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ (𝓝[<] t) (𝓝 L))
    (hcont : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ t)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → HasDerivAt ϕ (ϕ' t) t)
    (hcont' : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ' t)
    (hϕ_decay : (fun x : ℝ ↦ ϕ (Real.exp x)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ'_decay : (fun x : ℝ ↦ Real.exp x * ϕ' (Real.exp x)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ'_bdd : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi (0 : ℝ) →
      BddAbove ((fun t ↦ ‖ϕ' t‖) '' K))
    (x : ℝ) {N₀ : ℕ} (hN₀ : ∀ m : ℤ, (N₀ : ℤ) < |m| → Real.exp (x + m) ∉ T) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        mellin ϕ (-Complex.I * (u₀ : ℂ) - 2 * (π : ℂ) * I * m) *
          Complex.exp (2 * (π : ℂ) * I * m * x))
      atTop
      (𝓝 (Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ)) *
        ((∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
            Complex.exp (-Complex.I * (u₀ : ℂ) * m) *
              (Function.rightLim ϕ (Real.exp (x + m)) +
                Function.leftLim ϕ (Real.exp (x + m))) / 2) +
          ∑' m : {m : ℤ // (N₀ : ℤ) < |m|},
            Complex.exp (-Complex.I * (u₀ : ℂ) * m) * ϕ (Real.exp (x + m.1))))) := by
  obtain ⟨hf_limR, hf_limL, hf_cont, hf_deriv, hf'_cont, hf_dec, hf'_dec, hf'_b, hT'_iff⟩ :=
    piecewise_pullback_from_pos u₀ hlimR hlimL hcont hderiv hcont' hϕ_decay hϕ'_decay hϕ'_bdd
  have hps := tendsto_symmSum_fourier_of_piecewiseC1 hb hf_limR hf_limL hf_cont hf_deriv hf'_cont
    hf_dec hf'_dec hf'_b x (fun m hm ↦ (hT'_iff (x + m)).2 (hN₀ m hm))
  simp_rw [fourier_expSubgroupLift_mul_comp_exp] at hps
  have hchi_cont : Continuous (fun y : ℝ ↦ Complex.exp (-Complex.I * (u₀ : ℂ) * (y : ℂ))) := by
    fun_prop
  have hlim_mul_R : ∀ y : ℝ,
      Function.rightLim (fun z : ℝ ↦ expSubgroupLift u₀ (Real.exp z) * ϕ (Real.exp z)) y =
        Complex.exp (-Complex.I * (u₀ : ℂ) * (y : ℂ)) * Function.rightLim ϕ (Real.exp y) :=
    fun y ↦ by
      obtain ⟨L, hL⟩ := hlimR (Real.exp y) (Real.exp_pos y)
      have hcomp : Tendsto (fun z : ℝ ↦ expSubgroupLift u₀ (Real.exp z) * ϕ (Real.exp z))
          (𝓝[>] y) (𝓝 (Complex.exp (-Complex.I * (u₀ : ℂ) * (y : ℂ)) * L)) :=
        ((hchi_cont.continuousAt.mono_left nhdsWithin_le_nhds).mul
          (hL.comp (tendsto_exp_nhdsGT y))).congr (fun z ↦ by simp [expSubgroupLift_exp])
      rw [rightLim_eq_of_tendsto hcomp, rightLim_eq_of_tendsto hL]
  have hlim_mul_L : ∀ y : ℝ,
      Function.leftLim (fun z : ℝ ↦ expSubgroupLift u₀ (Real.exp z) * ϕ (Real.exp z)) y =
        Complex.exp (-Complex.I * (u₀ : ℂ) * (y : ℂ)) * Function.leftLim ϕ (Real.exp y) :=
    fun y ↦ by
      obtain ⟨L, hL⟩ := hlimL (Real.exp y) (Real.exp_pos y)
      have hcomp : Tendsto (fun z : ℝ ↦ expSubgroupLift u₀ (Real.exp z) * ϕ (Real.exp z))
          (𝓝[<] y) (𝓝 (Complex.exp (-Complex.I * (u₀ : ℂ) * (y : ℂ)) * L)) :=
        ((hchi_cont.continuousAt.mono_left nhdsWithin_le_nhds).mul
          (hL.comp (tendsto_exp_nhdsLT y))).congr (fun z ↦ by simp [expSubgroupLift_exp])
      rw [leftLim_eq_of_tendsto hcomp, leftLim_eq_of_tendsto hL]
  have hfactor : ∀ y : ℝ, Complex.exp (-Complex.I * (u₀ : ℂ) * ((x + y : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (u₀ : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (u₀ : ℂ) * (y : ℂ)) := fun y ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hps_rew : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        mellin ϕ (-Complex.I * (u₀ : ℂ) - 2 * (π : ℂ) * I * m) *
          Complex.exp (2 * (π : ℂ) * I * m * x))
      atTop
      (𝓝 ((∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
            (Function.rightLim (fun z : ℝ ↦ expSubgroupLift u₀ (Real.exp z) * ϕ (Real.exp z))
                (x + m) +
              Function.leftLim (fun z : ℝ ↦ expSubgroupLift u₀ (Real.exp z) * ϕ (Real.exp z))
                (x + m)) / 2) +
          ∑' m : {m : ℤ // (N₀ : ℤ) < |m|},
            expSubgroupLift u₀ (Real.exp (x + m.1)) * ϕ (Real.exp (x + m.1)))) := by
    refine hps.congr fun M ↦ Finset.sum_congr rfl fun m _ ↦ by push_cast; rfl
  convert hps_rew using 2
  rw [mul_add, Finset.mul_sum, ← tsum_mul_left]; congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hlim_mul_R (x + m), hlim_mul_L (x + m), hfactor m, Complex.ofReal_intCast]; ring
  · refine tsum_congr fun m ↦ ?_
    rw [expSubgroupLift_exp, hfactor m.1, Complex.ofReal_intCast]; ring

/-- **Untwisted multiplicative Poisson summation on $\mathbb{R}_{>0}$**:
for `ϕ₀ : ℝ → ℂ` piecewise-$C^1$ on `(0, ∞)` with finite jump set `T` and `O(|x| ^ (-b))`
logarithmic decay (`1 < b`) for both `ϕ₀(e^x)` and `e^x ϕ₀'(e^x)`, the symmetric Fourier series
of `y ↦ ϕ₀(e^y)` converges at every `x : ℝ` to the jump-averaged sum over `e^{x + ℤ}`. -/
theorem tendsto_symmSum_fourier_comp_exp
    {ϕ₀ ϕ₀' : ℝ → ℂ} {T : Finset ℝ} {b : ℝ} (hb : 1 < b)
    (hlimR : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ₀ (𝓝[>] t) (𝓝 L))
    (hlimL : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ₀ (𝓝[<] t) (𝓝 L))
    (hcont : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ₀ t)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → HasDerivAt ϕ₀ (ϕ₀' t) t)
    (hcont' : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ₀' t)
    (hϕ₀_decay : (fun x : ℝ ↦ ϕ₀ (Real.exp x)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ₀'_decay : (fun x : ℝ ↦ Real.exp x * ϕ₀' (Real.exp x)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ₀'_bdd : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi (0 : ℝ) →
      BddAbove ((fun t ↦ ‖ϕ₀' t‖) '' K))
    (x : ℝ) {N₀ : ℕ} (hN₀ : ∀ m : ℤ, (N₀ : ℤ) < |m| → Real.exp (x + m) ∉ T) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        𝓕 (fun y : ℝ ↦ ϕ₀ (Real.exp y)) m * Complex.exp (2 * (π : ℂ) * I * m * x))
      atTop
      (𝓝 ((∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
            (Function.rightLim ϕ₀ (Real.exp (x + m)) +
              Function.leftLim ϕ₀ (Real.exp (x + m))) / 2) +
          ∑' m : {m : ℤ // (N₀ : ℤ) < |m|}, ϕ₀ (Real.exp (x + m.1)))) := by
  have hps := tendsto_symmSum_mellin_exp_sub hb 0 hlimR hlimL hcont hderiv hcont'
    hϕ₀_decay hϕ₀'_decay hϕ₀'_bdd x hN₀
  have hfm : ∀ m : ℤ,
      mellin ϕ₀ (-Complex.I * ((0 : ℝ) : ℂ) - 2 * (π : ℂ) * I * m) =
        𝓕 (fun y : ℝ ↦ ϕ₀ (Real.exp y)) m := fun m ↦ by
    have h1 := (fourier_expSubgroupLift_mul_comp_exp ϕ₀ 0 (m : ℝ)).symm
    have hfn : (fun x : ℝ ↦ expSubgroupLift 0 (Real.exp x) * ϕ₀ (Real.exp x)) =
        fun y : ℝ ↦ ϕ₀ (Real.exp y) := funext fun y ↦ by simp [expSubgroupLift_exp]
    rw [Complex.ofReal_intCast] at h1
    rw [h1, hfn]
  have hps' := hps.congr fun M ↦ Finset.sum_congr rfl fun m _ ↦ by rw [hfm m]
  simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] using hps'

/-- Character-bundled shifted twisted multiplicative Poisson summation for
`χ : PontryaginDual expZSubgroup`. -/
theorem tendsto_symmSum_mellin_exp_sub_of_char
    (χ : PontryaginDual expZSubgroup) {ϕ ϕ' : ℝ → ℂ} {T : Finset ℝ} {b : ℝ} (hb : 1 < b)
    (hlimR : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ (𝓝[>] t) (𝓝 L))
    (hlimL : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ (𝓝[<] t) (𝓝 L))
    (hcont : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ t)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → HasDerivAt ϕ (ϕ' t) t)
    (hcont' : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ' t)
    (hϕ_decay : (fun x : ℝ ↦ ϕ (Real.exp x)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ'_decay : (fun x : ℝ ↦ Real.exp x * ϕ' (Real.exp x)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ'_bdd : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi (0 : ℝ) →
      BddAbove ((fun t ↦ ‖ϕ' t‖) '' K))
    (x : ℝ) {N₀ : ℕ} (hN₀ : ∀ m : ℤ, (N₀ : ℤ) < |m| → Real.exp (x + m) ∉ T) :
    let u₀ : ℝ := (χ expZGen).negArgIco
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        mellin ϕ (-Complex.I * (u₀ : ℂ) - 2 * (π : ℂ) * I * m) *
          Complex.exp (2 * (π : ℂ) * I * m * x))
      atTop
      (𝓝 (expSubgroupLift u₀ (Real.exp x) *
        ((∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
            (χ (expZPow m) : ℂ) *
              (Function.rightLim ϕ (Real.exp (x + m)) +
                Function.leftLim ϕ (Real.exp (x + m))) / 2) +
          ∑' m : {m : ℤ // (N₀ : ℤ) < |m|},
            (χ (expZPow m.1) : ℂ) * ϕ (Real.exp (x + m.1))))) := by
  intro u₀
  have hχ : ∀ m : ℤ, Complex.exp (-Complex.I * (u₀ : ℂ) * (m : ℂ)) = (χ (expZPow m) : ℂ) :=
    fun m ↦ by
      have h1 := expSubgroupLift_expZPow χ m
      rw [expSubgroupLift_exp, Complex.ofReal_intCast] at h1
      exact h1
  have h := tendsto_symmSum_mellin_exp_sub hb u₀ hlimR hlimL hcont hderiv hcont' hϕ_decay
    hϕ'_decay hϕ'_bdd x hN₀
  convert h using 2
  rw [expSubgroupLift_exp]; congr 2
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [hχ m]
  · exact tsum_congr fun m ↦ by rw [hχ m.1]

/-- **Twisted multiplicative Poisson summation formula** at $e^0 = 1$:
$\lim_{M \to \infty} \sum_{m=-M}^M \mathcal{M}\phi(-i u_0 - 2\pi i m) =
\sum_{|m| \le N_0} e^{-i u_0 m} \frac{\phi((e^m)^+) + \phi((e^m)^-)}{2} +
\sum_{|m| > N_0} e^{-i u_0 m} \phi(e^m)$. -/
theorem tendsto_symmSum_mellin_twisted
    {ϕ ϕ' : ℝ → ℂ} {T : Finset ℝ} {b : ℝ} (hb : 1 < b) (u₀ : ℝ)
    (hlimR : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ (𝓝[>] t) (𝓝 L))
    (hlimL : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ (𝓝[<] t) (𝓝 L))
    (hcont : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ t)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → HasDerivAt ϕ (ϕ' t) t)
    (hcont' : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ' t)
    (hϕ_decay : (fun x : ℝ ↦ ϕ (Real.exp x)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ'_decay : (fun x : ℝ ↦ Real.exp x * ϕ' (Real.exp x)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ'_bdd : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi (0 : ℝ) →
      BddAbove ((fun t ↦ ‖ϕ' t‖) '' K))
    {N₀ : ℕ} (hN₀ : ∀ m : ℤ, (N₀ : ℤ) < |m| → Real.exp m ∉ T) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        mellin ϕ (-Complex.I * (u₀ : ℂ) - 2 * (π : ℂ) * I * m))
      atTop
      (𝓝 ((∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
            Complex.exp (-Complex.I * (u₀ : ℂ) * m) *
              (Function.rightLim ϕ (Real.exp m) + Function.leftLim ϕ (Real.exp m)) / 2) +
          ∑' m : {m : ℤ // (N₀ : ℤ) < |m|},
            Complex.exp (-Complex.I * (u₀ : ℂ) * m) * ϕ (Real.exp m.1))) := by
  simpa using tendsto_symmSum_mellin_exp_sub hb u₀ hlimR hlimL hcont hderiv hcont' hϕ_decay
    hϕ'_decay hϕ'_bdd 0 (by simpa using hN₀)

/-- Character-bundled twisted multiplicative Poisson summation at `e^0 = 1` for
`χ : PontryaginDual expZSubgroup`. -/
theorem tendsto_symmSum_mellin_twisted_of_char
    (χ : PontryaginDual expZSubgroup) {ϕ ϕ' : ℝ → ℂ} {T : Finset ℝ} {b : ℝ} (hb : 1 < b)
    (hlimR : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ (𝓝[>] t) (𝓝 L))
    (hlimL : ∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto ϕ (𝓝[<] t) (𝓝 L))
    (hcont : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ t)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → HasDerivAt ϕ (ϕ' t) t)
    (hcont' : ∀ t ∈ Ioi (0 : ℝ), t ∉ T → ContinuousAt ϕ' t)
    (hϕ_decay : (fun x : ℝ ↦ ϕ (Real.exp x)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ'_decay : (fun x : ℝ ↦ Real.exp x * ϕ' (Real.exp x)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-b)))
    (hϕ'_bdd : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi (0 : ℝ) →
      BddAbove ((fun t ↦ ‖ϕ' t‖) '' K))
    {N₀ : ℕ} (hN₀ : ∀ m : ℤ, (N₀ : ℤ) < |m| → Real.exp m ∉ T) :
    let u₀ : ℝ := (χ expZGen).negArgIco
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        mellin ϕ (-Complex.I * (u₀ : ℂ) - 2 * (π : ℂ) * I * m))
      atTop
      (𝓝 ((∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
            (χ (expZPow m) : ℂ) *
              (Function.rightLim ϕ (Real.exp m) + Function.leftLim ϕ (Real.exp m)) / 2) +
          ∑' m : {m : ℤ // (N₀ : ℤ) < |m|},
            (χ (expZPow m.1) : ℂ) * ϕ (Real.exp m.1))) := by
  intro u₀
  have h := tendsto_symmSum_mellin_exp_sub_of_char χ hb hlimR hlimL hcont hderiv hcont' hϕ_decay
    hϕ'_decay hϕ'_bdd 0 (by simpa using hN₀)
  simpa [expSubgroupLift_def, Complex.one_cpow] using h

/-- Continuous multiplicative Poisson summation for arbitrary base $\theta > 1$ and trivial
character, corresponding to rescaling by $a = 2\pi / \log \theta$:
$\sum_{m \in \mathbb{Z}} \phi(\theta^m) = (\log \theta)^{-1} \sum_{m \in \mathbb{Z}}
\mathcal{M}\phi(-2\pi i m / \log \theta)$. -/
theorem tsum_comp_rpow_eq_tsum_mellin {ϕ : ℝ → ℂ} {θ b : ℝ} (hθ : 1 < θ) (hb : 1 < b)
    (hcont : Continuous (fun x : ℝ ↦ ϕ (θ ^ x)))
    (hϕ_decay : (fun x : ℝ ↦ ϕ (θ ^ x)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)))
    (hM_sum : Summable (fun m : ℤ ↦ mellin ϕ (-2 * (π : ℂ) * I * m / (Real.log θ : ℂ)))) :
    ∑' m : ℤ, ϕ (θ ^ m) =
      ((Real.log θ : ℂ)⁻¹) *
        ∑' m : ℤ, mellin ϕ (-2 * (π : ℂ) * I * m / (Real.log θ : ℂ)) := by
  have hF_sum : Summable (fun m : ℤ ↦ 𝓕 (fun x : ℝ ↦ ϕ (θ ^ x)) m) := by
    simp_rw [fourier_comp_rpow_eq_mellin ϕ hθ]; exact hM_sum.mul_left _
  have hps := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcont hb hϕ_decay hF_sum 0
  have h0 : ∀ m : ℤ, (0 : ℝ) + m = (m : ℝ) := fun m ↦ zero_add _
  have hpow : ∀ m : ℤ, θ ^ (m : ℝ) = θ ^ m := fun m ↦ Real.rpow_intCast θ m
  simp only [h0, hpow, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hps
  rw [hps]; simp_rw [fourier_comp_rpow_eq_mellin ϕ hθ, tsum_mul_left]; rfl

end TwistedPoisson

end Real

namespace Complex

section Invariance

/-- **Sign-exchange invariance**: for any `g : ℤ → ℂ` and `M : ℕ`,
$\sum_{m = -M}^{M} g(-m) = \sum_{m = -M}^{M} g(m)$. -/
theorem symmSum_neg_eq (g : ℤ → ℂ) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g (-m) = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g m := by
  refine Finset.sum_bij (fun m _ ↦ -m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  · intro _ _ _ _ h; omega
  · intro m hm; exact ⟨-m, Finset.mem_Icc.2 (by rw [Finset.mem_Icc] at hm; omega), by ring⟩

/-- **Shift invariance of convergent symmetric sums**: if `g : ℤ → ℂ` satisfies `g m → 0` along
`cofinite` and the symmetric partial sums $\sum_{m = -M}^M g(m)$ tend to `L`, then for every
`k : ℤ`, the shifted symmetric partial sums $\sum_{m = -M}^M g(m + k)$ also tend to `L`. -/
theorem tendsto_symmSum_add_int_of_tendsto_cofinite {g : ℤ → ℂ} {L : ℂ}
    (hg0 : Tendsto g cofinite (𝓝 0))
    (hsum : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g m) atTop (𝓝 L)) (k : ℤ) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g (m + k)) atTop (𝓝 L) := by
  have hdiff : Tendsto (fun M : ℕ ↦
      (∑ m ∈ Finset.Icc (-(M : ℤ)) M, g (m + k)) - ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g m)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    by_cases hk : k = 0
    · subst hk; exact Eventually.of_forall fun M ↦ by simpa using hε
    · have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
      have hε' : 0 < ε / (5 * (k.natAbs : ℝ)) := by positivity
      have hev := (Metric.tendsto_nhds.mp hg0) _ hε'
      rw [eventually_cofinite] at hev
      let S_bad : Finset ℤ := hev.toFinset
      let B₀ : ℕ := S_bad.sup Int.natAbs
      refine Filter.eventually_atTop.mpr ⟨B₀ + k.natAbs + 1, fun M hM ↦ ?_⟩
      let A : Finset ℤ := Finset.Icc (-(M : ℤ) + k) ((M : ℤ) + k)
      let B : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
      have hA_eq : ∑ m ∈ B, g (m + k) = ∑ n ∈ A, g n :=
        Finset.sum_bij (fun m _ ↦ m + k)
          (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun n hn ↦ ⟨n - k, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hn; omega), by ring⟩)
          (fun _ _ ↦ rfl)
      have hsplit : (∑ n ∈ A, g n) - ∑ n ∈ B, g n =
          (∑ n ∈ A \ B, g n) - ∑ n ∈ B \ A, g n := by
        rw [← Finset.sum_inter_add_sum_sdiff A B g, ← Finset.sum_inter_add_sum_sdiff B A g,
          Finset.inter_comm B A]; ring
      have hAB_sub : A \ B ⊆ Finset.Icc (-(M : ℤ) - k.natAbs) (-(M : ℤ) - 1) ∪
          Finset.Icc ((M : ℤ) + 1) ((M : ℤ) + k.natAbs) := fun n hn ↦ by
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
      have hBA_sub : B \ A ⊆ Finset.Icc (-(M : ℤ)) (-(M : ℤ) + k.natAbs - 1) ∪
          Finset.Icc ((M : ℤ) + 1 - k.natAbs) (M : ℤ) := fun n hn ↦ by
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
      have hsmall : ∀ n : ℤ, B₀ < n.natAbs → ‖g n‖ < ε / (5 * (k.natAbs : ℝ)) := fun n hn ↦ by
        have hn_not : n ∉ S_bad := fun hmem ↦ by
          have := Finset.le_sup (f := Int.natAbs) hmem; omega
        simpa [S_bad, dist_zero_right] using hn_not
      have hnorm_sdiff : ∀ (S₁ : Finset ℤ), S₁.card ≤ 2 * k.natAbs →
          (∀ n ∈ S₁, B₀ < n.natAbs) →
          ‖∑ n ∈ S₁, g n‖ ≤ 2 * (k.natAbs : ℝ) * (ε / (5 * (k.natAbs : ℝ))) :=
        fun S₁ hcard hgt ↦
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦ (hsmall n (hgt n hn)).le).trans
            (by
              have hcardR : (S₁.card : ℝ) ≤ 2 * (k.natAbs : ℝ) := by exact_mod_cast hcard
              simpa [Finset.sum_const, nsmul_eq_mul] using
                mul_le_mul_of_nonneg_right hcardR hε'.le))
      have hAB_norm := hnorm_sdiff (A \ B)
        ((Finset.card_le_card hAB_sub).trans ((Finset.card_union_le _ _).trans
          (by simp only [Int.card_Icc]; omega)))
        (fun n hn ↦ by
          have := hAB_sub hn; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at this; omega)
      have hBA_norm := hnorm_sdiff (B \ A)
        ((Finset.card_le_card hBA_sub).trans ((Finset.card_union_le _ _).trans
          (by simp only [Int.card_Icc]; omega)))
        (fun n hn ↦ by
          have := hBA_sub hn; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at this; omega)
      rw [dist_zero_right, hA_eq, hsplit]
      have hk_ne : (k.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
      have hbound_lt : 2 * (k.natAbs : ℝ) * (ε / (5 * (k.natAbs : ℝ))) +
          2 * (k.natAbs : ℝ) * (ε / (5 * (k.natAbs : ℝ))) < ε := by
        rw [show 2 * (k.natAbs : ℝ) * (ε / (5 * (k.natAbs : ℝ))) +
            2 * (k.natAbs : ℝ) * (ε / (5 * (k.natAbs : ℝ))) = (4 / 5 : ℝ) * ε by
          field_simp [hk_ne]; ring]; linarith
      exact ((norm_sub_le _ _).trans (add_le_add hAB_norm hBA_norm)).trans_lt hbound_lt
  simpa using hsum.add hdiff

/-- **Translation invariance modulo $2\pi i \mathbb{Z}$ for Mellin symmetric series**:
if `Φ : ℂ → ℂ` vanishes along `m ↦ Φ (-I * u₀ - 2πi m)` as `|m| → ∞` and its symmetric partial
sums converge to `L`, then shifting `u₀ ↦ u₀ + 2π k` (`k : ℤ`) gives the same limit `L`. -/
theorem tendsto_symmSum_mellin_shift_two_pi_mul_int {Φ : ℂ → ℂ} {u₀ : ℝ} {L : ℂ}
    (h0 : Tendsto (fun m : ℤ ↦ Φ (-I * (u₀ : ℂ) - 2 * (π : ℂ) * I * m)) cofinite (𝓝 0))
    (hsum : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        Φ (-I * (u₀ : ℂ) - 2 * (π : ℂ) * I * m)) atTop (𝓝 L)) (k : ℤ) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        Φ (-I * ((u₀ + 2 * π * k : ℝ) : ℂ) - 2 * (π : ℂ) * I * m)) atTop (𝓝 L) := by
  refine (tendsto_symmSum_add_int_of_tendsto_cofinite h0 hsum k).congr fun M ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1; push_cast; ring

/-- For any function `ϕ : ℝ → ℂ` and phase `u₀ : ℝ`, `mellin ϕ (-I * u₀ - 2πi m) → 0` as
`|m| → ∞` by the Riemann–Lebesgue lemma applied to `x ↦ t^{-i u₀} ϕ(e^x)`. -/
theorem tendsto_mellin_vertical_cofinite (ϕ : ℝ → ℂ) (u₀ : ℝ) :
    Tendsto (fun m : ℤ ↦ mellin ϕ (-I * (u₀ : ℂ) - 2 * (π : ℂ) * I * m)) cofinite (𝓝 0) :=
  ((Real.zero_at_infty_fourier
    (fun x : ℝ ↦ Real.expSubgroupLift u₀ (Real.exp x) * ϕ (Real.exp x))).comp
    Int.tendsto_coe_cofinite).congr fun m ↦
      Real.fourier_expSubgroupLift_mul_comp_exp ϕ u₀ m

end Invariance

end Complex

namespace Real

/-! ### 4. Concrete discontinuous non-vacuity witness -/

section Witness

/-- Concrete discontinuous test function $\phi(t) = \mathbf{1}_{[1, \infty)}(t)\, t^{-1}$ on
$\mathbb{R}_{>0}$, having a jump discontinuity of size $1$ at $t = 1$ and exponential decay in
$\log t$. -/
noncomputable def discontinuousInvWitness (t : ℝ) : ℂ :=
  if 1 ≤ t then (t : ℂ)⁻¹ else 0

/-- Definitional unfolding of `Real.discontinuousInvWitness`. -/
theorem discontinuousInvWitness_def (t : ℝ) :
    discontinuousInvWitness t = if 1 ≤ t then (t : ℂ)⁻¹ else 0 := rfl

/-- Evaluation of `Real.discontinuousInvWitness` for `1 ≤ t`. -/
@[simp] theorem discontinuousInvWitness_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    discontinuousInvWitness t = (t : ℂ)⁻¹ := by simp [discontinuousInvWitness, ht]

/-- Evaluation of `Real.discontinuousInvWitness` for `t < 1`. -/
@[simp] theorem discontinuousInvWitness_of_lt_one {t : ℝ} (ht : t < 1) :
    discontinuousInvWitness t = 0 := by simp [discontinuousInvWitness, ht.not_ge]

/-- Exact Mellin transform of `Real.discontinuousInvWitness` in the half-plane `Re s < 1`:
$\mathcal{M}\phi(s) = \int_1^\infty t^{s - 2}\,dt = (1 - s)^{-1}$. -/
theorem mellin_discontinuousInvWitness {s : ℂ} (hs : s.re < 1) :
    mellin discontinuousInvWitness s = (1 - s)⁻¹ := by
  rw [mellin]
  have hs2 : (s - 2).re < -1 := by simp only [sub_re, re_ofNat]; linarith
  have hint_Ici : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • discontinuousInvWitness t)
      (Ici 1) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_Ioi_cpow_of_lt hs2 zero_lt_one).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioi
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    rw [discontinuousInvWitness_of_one_le ht.le, smul_eq_mul, ← Complex.cpow_neg_one,
      ← Complex.cpow_add _ _ ht0, show s - 1 + -1 = s - 2 by ring]
  have hint_Ioo : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • discontinuousInvWitness t)
      (Ioo 0 1) volume :=
    (integrableOn_zero (μ := volume) (s := Ioo 0 1)).congr_fun
      (fun t ht ↦ by simp [discontinuousInvWitness_of_lt_one ht.2]) measurableSet_Ioo
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one,
    setIntegral_union (by simp [Set.disjoint_left])
      measurableSet_Ici hint_Ioo hint_Ici,
    setIntegral_eq_zero_of_forall_eq_zero
      (fun t ht ↦ by simp [discontinuousInvWitness_of_lt_one ht.2]),
    zero_add, integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      rw [discontinuousInvWitness_of_one_le ht.le, smul_eq_mul, ← Complex.cpow_neg_one,
        ← Complex.cpow_add _ _ ht0, show s - 1 + -1 = s - 2 by ring]),
    integral_Ioi_cpow_of_lt hs2 zero_lt_one]
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [sub_re, one_re, zero_re] at this; linarith
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.2 fun h ↦ hs1 (by rw [h, sub_self])
  simp only [ofReal_one, Complex.one_cpow, show s - 2 + 1 = s - 1 by ring]
  field_simp [hs1, hs1']
  ring

private lemma discontinuousInvWitness_limits_and_deriv :
    let ϕ' : ℝ → ℂ := fun t ↦ if 1 < t then -((t : ℂ) ^ 2)⁻¹ else 0
    (∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto discontinuousInvWitness (𝓝[>] t) (𝓝 L)) ∧
    (∀ t ∈ Ioi (0 : ℝ), ∃ L, Tendsto discontinuousInvWitness (𝓝[<] t) (𝓝 L)) ∧
    (∀ t ∈ Ioi (0 : ℝ), t ∉ ({1} : Finset ℝ) → ContinuousAt discontinuousInvWitness t) ∧
    (∀ t ∈ Ioi (0 : ℝ), t ∉ ({1} : Finset ℝ) → HasDerivAt discontinuousInvWitness (ϕ' t) t) ∧
    (∀ t ∈ Ioi (0 : ℝ), t ∉ ({1} : Finset ℝ) → ContinuousAt ϕ' t) := by
  intro ϕ'
  have hinv_cont : ∀ {t : ℝ}, 0 < t → ContinuousAt (fun u : ℝ ↦ (u : ℂ)⁻¹) t := fun ht ↦
    Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr ht.ne')
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · exact ⟨0, tendsto_const_nhds.congr' (by
        filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht1))]
          with u hu using (discontinuousInvWitness_of_lt_one hu.2).symm)⟩
    · exact ⟨1, by simpa using ((hinv_cont one_pos).mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (discontinuousInvWitness_of_one_le hu.le).symm)⟩
    · exact ⟨(t : ℂ)⁻¹, ((hinv_cont ht).mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht1)] with u hu
        exact (discontinuousInvWitness_of_one_le hu.le).symm)⟩
  · intro t ht
    rcases le_or_gt t 1 with ht1 | ht1
    · exact ⟨0, tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (discontinuousInvWitness_of_lt_one (lt_of_lt_of_le hu ht1)).symm)⟩
    · exact ⟨(t : ℂ)⁻¹, ((hinv_cont ht).mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht1)] with u hu
        exact (discontinuousInvWitness_of_one_le hu.le).symm)⟩
  · intro t ht hne
    rcases lt_or_gt_of_ne (Finset.mem_singleton.not.1 hne) with ht1 | ht1
    · exact continuousAt_const.congr (by
        filter_upwards [Iio_mem_nhds ht1] with u hu
        exact (discontinuousInvWitness_of_lt_one hu).symm)
    · exact (hinv_cont ht).congr (by
        filter_upwards [Ioi_mem_nhds ht1] with u hu
        exact (discontinuousInvWitness_of_one_le hu.le).symm)
  · intro t ht hne
    rcases lt_or_gt_of_ne (Finset.mem_singleton.not.1 hne) with ht1 | ht1
    · have h0 : ϕ' t = 0 := by simp [ϕ', ht1.asymm]
      rw [h0]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds ht1] with u hu; exact discontinuousInvWitness_of_lt_one hu)
    · have h1 : ϕ' t = -((t : ℂ) ^ 2)⁻¹ := by simp [ϕ', ht1]
      rw [h1]
      have hd_inv : HasDerivAt (fun u : ℝ ↦ (u : ℂ)⁻¹) (-((t : ℂ) ^ 2)⁻¹) t := by
        simpa [Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_pow] using
          (hasDerivAt_inv ht.ne').ofReal_comp
      exact hd_inv.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds ht1] with u hu
        exact discontinuousInvWitness_of_one_le hu.le)
  · intro t ht hne
    rcases lt_or_gt_of_ne (Finset.mem_singleton.not.1 hne) with ht1 | ht1
    · exact (continuousAt_const (y := (0 : ℂ))).congr (by
        filter_upwards [Iio_mem_nhds ht1] with u hu
        have hu' : ¬ 1 < u := (mem_Iio.mp hu).asymm
        simp [ϕ', hu'])
    · exact (((Complex.continuous_ofReal.continuousAt.pow 2).inv₀
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.ne'))).neg).congr (by
        filter_upwards [Ioi_mem_nhds ht1] with u hu
        have hu' : 1 < u := mem_Ioi.mp hu
        simp [ϕ', hu'])

private lemma discontinuousInvWitness_decay_and_bdd :
    let ϕ' : ℝ → ℂ := fun t ↦ if 1 < t then -((t : ℂ) ^ 2)⁻¹ else 0
    ((fun x : ℝ ↦ discontinuousInvWitness (Real.exp x)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-(2 : ℝ)))) ∧
    ((fun x : ℝ ↦ Real.exp x * ϕ' (Real.exp x)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-(2 : ℝ)))) ∧
    (∀ K : Set ℝ, IsCompact K → K ⊆ Ioi (0 : ℝ) → BddAbove ((fun t ↦ ‖ϕ' t‖) '' K)) := by
  intro ϕ'
  have h_exp_decay : (fun x : ℝ ↦ if 0 ≤ x then (Real.exp (-x) : ℂ) else 0) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
    rw [cocompact_eq_atBot_atTop, isBigO_sup]
    refine ⟨Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      simp only [hx.not_ge, ↓reduceIte, norm_zero, one_mul]; exact norm_nonneg _),
      Asymptotics.IsBigO.of_bound 2 (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      simp only [hx0, ↓reduceIte]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg hx0,
        Real.rpow_neg hx0, Real.rpow_two, ← div_eq_mul_inv, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
      have hsum := Real.sum_le_exp_of_nonneg hx0 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith)⟩
  refine ⟨?_, ?_, ?_⟩
  · exact h_exp_decay.congr' (Eventually.of_forall fun x ↦ by
      by_cases hx : 0 ≤ x
      · simp only [hx, ↓reduceIte]
        rw [show discontinuousInvWitness (Real.exp x) = (Real.exp x : ℂ)⁻¹ from
          discontinuousInvWitness_of_one_le (Real.one_le_exp hx), Real.exp_neg, Complex.ofReal_inv]
      · simp only [hx, ↓reduceIte]
        exact (discontinuousInvWitness_of_lt_one
          (Real.exp_lt_one_iff.2 (lt_of_not_ge hx))).symm)
      (Eventually.of_forall fun _ ↦ rfl)
  · exact h_exp_decay.neg_left.congr' (by
      filter_upwards [isCompact_singleton (x := (0 : ℝ)) |>.compl_mem_cocompact] with x hx0
      rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
      · have hnot : ¬ 1 < Real.exp x := fun h ↦ hx_neg.not_gt (Real.one_lt_exp_iff.1 h)
        simp [ϕ', hx_neg.not_ge, hnot]
      · have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.2 hx_pos
        have hexp0 : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
        simp only [hx_pos.le, hexp_gt, ↓reduceIte, ϕ']
        rw [Real.exp_neg, Complex.ofReal_inv]
        field_simp [hexp0]) (Eventually.of_forall fun _ ↦ rfl)
  · intro K _ hK
    refine ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩; dsimp only [ϕ']; split_ifs with ht1
    · rw [norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hK ht).le]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ ht1.le)
    · norm_num

private lemma discontinuousInvWitness_tail_tsum :
    ∑' m : {m : ℤ // ((0 : ℕ) : ℤ) < |m|},
      Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * m.1) *
        discontinuousInvWitness (Real.exp m.1) =
      (((Real.exp 1 - 1)⁻¹ : ℝ) : ℂ) := by
  have hsimp : (fun m : {m : ℤ // ((0 : ℕ) : ℤ) < |m|} ↦
      Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * m.1) *
        discontinuousInvWitness (Real.exp m.1)) =
      fun m ↦ if 0 < m.1 then ((Real.exp (-1) : ℝ) : ℂ) ^ m.1.natAbs else 0 := by
    ext m; simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    split_ifs with hm
    · rw [show discontinuousInvWitness (Real.exp m.1) = (Real.exp m.1 : ℂ)⁻¹ from
        discontinuousInvWitness_of_one_le (Real.one_le_exp (by exact_mod_cast hm.le)),
        ← Complex.ofReal_inv, ← Real.exp_neg,
        show -(m.1 : ℝ) = ((m.1.natAbs : ℝ) * (-1)) by
          have hnat : (m.1.natAbs : ℝ) = (m.1 : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm.le]
          rw [hnat]; ring,
        Real.exp_nat_mul, Complex.ofReal_pow]
    · exact discontinuousInvWitness_of_lt_one (Real.exp_lt_one_iff.2 (by
        exact_mod_cast lt_of_le_of_ne (not_lt.1 hm)
          (abs_pos.1 (by have := m.2; simpa using this))))
  rw [hsimp]
  let e_nat : ℕ ≃ {m : {m : ℤ // ((0 : ℕ) : ℤ) < |m|} // 0 < m.1} :=
    ⟨fun n ↦ ⟨⟨((n + 1 : ℕ) : ℤ), by
        have hn : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
        rw [Nat.cast_zero, abs_of_pos hn]; exact hn⟩, by positivity⟩,
     fun m ↦ m.1.1.natAbs - 1,
     fun n ↦ by
       have hna : ((n + 1 : ℕ) : ℤ).natAbs = n + 1 := Int.natAbs_natCast (n + 1)
       dsimp only; rw [hna]; omega,
     fun ⟨⟨m, _⟩, hm0⟩ ↦ by
       apply Subtype.ext; apply Subtype.ext
       have hm0' : (0 : ℤ) < m := hm0
       have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm0'.le
       have hpos : 1 ≤ m.natAbs := by omega
       change ((m.natAbs - 1 + 1 : ℕ) : ℤ) = m
       rw [Nat.sub_add_cancel hpos, hnat]⟩
  have hgeom_r : HasSum (fun n : ℕ ↦ (Real.exp (-1)) ^ (n + 1))
      (Real.exp (-1) / (1 - Real.exp (-1))) := by
    have h0 := (hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.2 (by norm_num))).mul_left (Real.exp (-1))
    simpa [pow_succ', div_eq_mul_inv] using h0
  have hgeom : HasSum (fun n : ℕ ↦ ((Real.exp (-1) : ℝ) : ℂ) ^ (n + 1))
      (((Real.exp (-1) / (1 - Real.exp (-1)) : ℝ) : ℂ)) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using
      Complex.ofRealCLM.hasSum hgeom_r
  have hsub : HasSum
      (fun m : {m : {m : ℤ // ((0 : ℕ) : ℤ) < |m|} // 0 < m.1} ↦
        ((Real.exp (-1) : ℝ) : ℂ) ^ m.1.1.natAbs)
      (((Real.exp (-1) / (1 - Real.exp (-1)) : ℝ) : ℂ)) :=
    e_nat.hasSum_iff.mp (hgeom.congr_fun fun n ↦ by
      change ((Real.exp (-1) : ℝ) : ℂ) ^ (n + 1) =
        ((Real.exp (-1) : ℝ) : ℂ) ^ ((n + 1 : ℕ) : ℤ).natAbs
      rw [Int.natAbs_natCast])
  have hsupp : Function.support (fun m : {m : ℤ // ((0 : ℕ) : ℤ) < |m|} ↦
      if 0 < m.1 then ((Real.exp (-1) : ℝ) : ℂ) ^ m.1.natAbs else 0) ⊆
      {m : {m : ℤ // ((0 : ℕ) : ℤ) < |m|} | 0 < m.1} := by
    intro m hm
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hm
    exact hm.1
  rw [((hasSum_subtype_iff_of_support_subset hsupp).mp
    (hsub.congr_fun fun m ↦ by simp [m.2])).tsum_eq]
  congr 1
  have hne : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.2 (Real.one_lt_exp_iff.2 one_pos).ne'
  have hne' : 1 - Real.exp (-1) ≠ 0 := sub_ne_zero.2 (Real.exp_lt_one_iff.2 (by norm_num)).ne'
  rw [Real.exp_neg]; field_simp [hne, hne', (Real.exp_pos 1).ne']

/-- **Concrete discontinuous non-vacuity witness**: applying `Real.tendsto_symmSum_mellin_twisted`
to `Real.discontinuousInvWitness` with jump at `1` and `u₀ = 0` yields the classical series
evaluation $\lim_{M \to \infty} \sum_{m=-M}^{M} \frac{1}{1 + 2\pi i m} = \frac{e + 1}{2(e - 1)}$. -/
theorem tendsto_symmSum_inv_one_add_two_pi_I_mul :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (1 + 2 * (π : ℂ) * I * m)⁻¹)
      atTop (𝓝 (((Real.exp 1 + 1) / (2 * (Real.exp 1 - 1)) : ℝ) : ℂ)) := by
  obtain ⟨hlimR, hlimL, hcont, hderiv, hcont'⟩ := discontinuousInvWitness_limits_and_deriv
  obtain ⟨hϕ_decay, hϕ'_decay, hϕ'_bdd⟩ := discontinuousInvWitness_decay_and_bdd
  have hps := tendsto_symmSum_mellin_twisted one_lt_two 0 hlimR hlimL hcont hderiv hcont' hϕ_decay
    hϕ'_decay hϕ'_bdd (N₀ := 0) (fun m hm ↦ by
      rw [Finset.mem_singleton]
      intro h
      rw [Real.exp_eq_one_iff] at h
      exact Int.cast_ne_zero.2 (abs_pos.1 (by simpa using hm)) h)
  have hmellin : ∀ m : ℤ,
      mellin discontinuousInvWitness (-Complex.I * ((0 : ℝ) : ℂ) - 2 * (π : ℂ) * I * m) =
        (1 + 2 * (π : ℂ) * I * m)⁻¹ := fun m ↦ by
    rw [mellin_discontinuousInvWitness (by simp)]; congr 1; simp [sub_eq_add_neg]
  have hinv_cont : ContinuousAt (fun u : ℝ ↦ (u : ℂ)⁻¹) 1 :=
    Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr one_ne_zero)
  have hR1 : Function.rightLim discontinuousInvWitness (Real.exp (0 : ℤ)) = 1 := by
    rw [Int.cast_zero, Real.exp_zero]
    exact rightLim_eq_of_tendsto (by
      simpa using (hinv_cont.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [self_mem_nhdsWithin] with u hu
            exact (discontinuousInvWitness_of_one_le hu.le).symm))
  have hL1 : Function.leftLim discontinuousInvWitness (Real.exp (0 : ℤ)) = 0 := by
    rw [Int.cast_zero, Real.exp_zero]
    exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (discontinuousInvWitness_of_lt_one hu).symm))
  have hps' := hps.congr fun M ↦ Finset.sum_congr rfl fun m _ ↦ by rw [hmellin m]
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton] at hps'
  rw [hR1, hL1, discontinuousInvWitness_tail_tsum] at hps'
  simp only [Int.cast_zero, ofReal_zero, mul_zero, Complex.exp_zero, one_mul, add_zero] at hps'
  convert hps' using 2
  have hne : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.2 (Real.one_lt_exp_iff.2 one_pos).ne'
  have hr : (Real.exp 1 + 1) / (2 * (Real.exp 1 - 1)) = 1 / 2 + (Real.exp 1 - 1)⁻¹ := by
    field_simp [hne]; ring
  rw [hr]; push_cast; rfl

end Witness

end Real
