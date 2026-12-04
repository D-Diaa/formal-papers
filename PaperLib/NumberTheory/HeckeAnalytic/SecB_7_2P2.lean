/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.LogDerivLimit
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.AbelTail
import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.UniformNewman

/-!
# Euler Products of Finite Hecke `L`-Functions on the `1`-Line

For any number field `K : Type*` and any unitary Hecke character `χ : HeckeCharacter K`
(`χ.shift = 0`), this module establishes the theory of partial prime sums and partial Euler
products on the boundary line `Re s = 1`, proved using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Locally uniform convergence of partial prime sums**:
   `LFunctions.tendstoLocallyUniformlyOn_partialPrimeSum_of_nontrivial` on `ℝ` when `χ|_{C_K¹} ≠ 1`,
   and `LFunctions.tendstoLocallyUniformlyOn_partialPrimeSum_of_normPow` on `ℝ \ {t₀}` when
   `χ = |·|^{-i t₀}`.
2. **Exponential factorization of `E_{f, x}(1 + it, χ) * L_f(1 + it, χ)`**:
   - `LFunctions.partialEulerFactorInv_mul_L_eq_exp_of_normPow`: on any compact `S ⊆ ℝ \ {t₀}`
     when `χ = |·|^{-i t₀}`, for every `ε > 0` there exists `x₀ > 2` and for each `x ≥ x₀` a
     continuous function `F_x` on `S` with `‖F_x(t)‖ ≤ 2 * ε / log x` such that
     `E_{f, x}(1 + it, χ) * L_f(1 + it, χ) = exp (F_x(t) + G_x(t) + H_x(1 + it))`, where
     `G_x(t) = oscillatoryTail t₀ x t` and `H_x` is the higher-prime-power tail;
   - `LFunctions.partialEulerFactorInv_mul_L_eq_exp_of_nontrivial`: on any compact `S ⊆ ℝ` when
     `χ|_{C_K¹} ≠ 1`, `E_{f, x}(1 + it, χ) * L_f(1 + it, χ) = exp (F_x(t) + H_x(1 + it))` with
     `‖F_x(t)‖ ≤ 2 * ε / log x`.
3. **Uniform and locally uniform convergence of partial Euler products**:
   `LFunctions.tendstoUniformlyOn_partialEulerFactorInv_mul_L_of_nontrivial`,
   `LFunctions.tendstoUniformlyOn_partialEulerFactorInv_mul_L_of_normPow`,
   `LFunctions.tendstoLocallyUniformlyOn_partialEulerFactorInv_of_nontrivial`,
   `LFunctions.tendstoLocallyUniformlyOn_partialEulerProd_of_nontrivial`,
   `LFunctions.tendstoLocallyUniformlyOn_partialEulerFactorInv_of_normPow`, and
   `LFunctions.tendstoLocallyUniformlyOn_partialEulerProd_of_normPow`.
4. **Mertens' product theorem for `K` with strict `< x` cutoff**:
   `LFunctions.partialEulerFactorInv_at_pole_eq_real_prod`,
   `LFunctions.mertens_partialEulerFactorInv_normPow`
   (`E_{f, x}(1 + i t₀, |·|^{-i t₀}) * (exp γ * κ_K * log x) → 1`), and
   `LFunctions.tendsto_partialEulerFactorInv_at_pole_zero`.
5. **Pointwise convergence on `1 + iℝ` and non-uniformity near `t₀`**:
   `LFunctions.tendsto_partialEulerFactorInv_pointwise_of_normPow`,
   `LFunctions.not_tendstoUniformlyOn_partialEulerFactorInv_mul_L_near_pole`, and
   `LFunctions.not_tendstoUniformlyOn_partialEulerProd_near_pole`.
6. **Concrete witnesses over `ℚ`**:
   `LFunctions.witness_trivial_rat` and `LFunctions.witness_nontrivial_chi4_rat`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain NumberField PaperLib.LSeries Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions TauCeti.LSeries Topology
open scoped BigOperators NumberField Real nonZeroDivisors

namespace LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Locally Uniform Convergence of Partial Prime Sums -/

/-- Continuity in `t : ℝ` of `partialPrimeSum w x (1 + I * t)`. -/
private lemma continuous_partialPrimeSum_one_add_mul_I (w : UnitaryIdealWeight K) (x : ℝ) :
    Continuous fun t : ℝ ↦ partialPrimeSum w x (1 + Complex.I * (t : ℂ)) := by
  classical
  simp_rw [partialPrimeSum_def]
  refine Finset.induction_on (primesLT K x) continuous_const fun v T hv ih ↦ ?_
  simp_rw [Finset.sum_insert hv]
  have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by linarith [two_le_absNorm_asIdeal_real v]
  have hcpow : Continuous fun t : ℝ ↦
      (Ideal.absNorm v.asIdeal : ℂ) ^ (1 + Complex.I * (t : ℂ)) :=
    continuous_const.cpow (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      (fun _ ↦ Or.inl (by simpa using hpos))
  have hne : ∀ t : ℝ, (Ideal.absNorm v.asIdeal : ℂ) ^ (1 + Complex.I * (t : ℂ)) ≠ 0 :=
    fun t ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
  exact (continuous_const.div hcpow hne).add ih

/-- **Locally uniform convergence of partial prime sums (`χ|_{C_K¹} ≠ 1`)**:
for a unitary Hecke character `χ` nontrivial on `C_K¹`, the strict-cutoff partial prime sums
`∑_{N(𝔭) < x} χ(𝔭) / N(𝔭)^{1 + it}` converge locally uniformly on `ℝ` as `x → ∞` to a
continuous limit function. -/
theorem tendstoLocallyUniformlyOn_partialPrimeSum_of_nontrivial
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ))) :
    ∃ g : ℝ → ℂ, Continuous g ∧
      TendstoLocallyUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦
          partialPrimeSum (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
        g atTop Set.univ := by
  set w := unitaryHeckeWeight χ hχ
  obtain ⟨Ω, P, hΩ, hcov, hPd, -, hPser⟩ :=
    exists_differentiableOn_exp_eq_unitaryHeckeLFunction_of_nontrivial hχ hnt
  let g : ℝ → ℂ := fun t ↦
    P (1 + Complex.I * (t : ℂ)) - higherPrimePowerLogSum w (1 + Complex.I * (t : ℂ))
  have hconv_compact : ∀ S : Set ℝ, IsCompact S →
      TendstoUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦ partialPrimeSum w x (1 + Complex.I * (t : ℂ)))
        g atTop S := by
    intro S hS
    have hunif_nat := tendstoUniformlyOn_boundedDirichlet_ordered_one_add_mul_I
      (a := unitaryEulerLogCoeff w) (M := (Module.finrank ℚ K : ℝ))
      (fun n _ ↦ norm_unitaryEulerLogCoeff_le w n) hΩ hcov hPd hPser hS
    have hceil_sub : Tendsto (fun x : ℝ ↦ ⌈x⌉₊ - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨((b + 1 : ℕ) : ℝ), fun x hx ↦ ?_⟩
      have hle : b + 1 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil x)
      omega
    have hpp : TendstoUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦ partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)))
        (fun t : ℝ ↦ P (1 + Complex.I * (t : ℂ))) atTop S := by
      have h1 : TendstoUniformlyOn
          (fun (x : ℝ) (t : ℝ) ↦ ∑ n ∈ Finset.Icc 1 (⌈x⌉₊ - 1),
            unitaryEulerLogCoeff w n / (n : ℂ) ^ (1 + Complex.I * (t : ℂ)))
          (fun t : ℝ ↦ P (1 + Complex.I * (t : ℂ))) atTop S := by
        rw [Metric.tendstoUniformlyOn_iff] at hunif_nat ⊢
        intro ε hε
        exact hceil_sub.eventually (hunif_nat ε hε)
      refine h1.congr ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx t _
      exact (partialPrimePowerLogSum_eq_sum_Icc w hx (1 + Complex.I * (t : ℂ))).symm
    have hhigh : TendstoUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦ partialHigherPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)))
        (fun t : ℝ ↦ higherPrimePowerLogSum w (1 + Complex.I * (t : ℂ))) atTop S := by
      have h0 := tendstoUniformlyOn_partialHigherPrimePowerLogSum w
      rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
      intro ε hε
      filter_upwards [h0 ε hε] with x hx t _
      exact hx (1 + Complex.I * (t : ℂ)) (by simp)
    exact (hpp.sub hhigh).congr (Eventually.of_forall fun x t _ ↦
      (partialPrimeSum_eq_sub_higher w x (1 + Complex.I * (t : ℂ))).symm)
  have hloc : TendstoLocallyUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ partialPrimeSum w x (1 + Complex.I * (t : ℂ)))
      g atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro S _ hS
    exact hconv_compact S hS
  have hg_cont : Continuous g := by
    rw [← continuousOn_univ]
    exact hloc.continuousOn (Eventually.of_forall fun x ↦
      (continuous_partialPrimeSum_one_add_mul_I w x).continuousOn).frequently
  exact ⟨g, hg_cont, hloc⟩

/-- **Locally uniform convergence of partial prime sums (`χ = |·|^{-i t₀}`)**:
for `χ = HeckeCharacter.normPow K (-(I * t₀))`, the strict-cutoff partial prime sums
`∑_{N(𝔭) < x} χ(𝔭) / N(𝔭)^{1 + it}` converge locally uniformly on `ℝ \ {t₀}` as `x → ∞` to a
function continuous on `{t | t ≠ t₀}`. -/
theorem tendstoLocallyUniformlyOn_partialPrimeSum_of_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) :
    ∃ g : ℝ → ℂ, ContinuousOn g {t : ℝ | t ≠ t₀} ∧
      TendstoLocallyUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦
          partialPrimeSum (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
        g atTop {t : ℝ | t ≠ t₀} := by
  set w := unitaryHeckeWeight χ hχ
  have hex_compact (S : Set ℝ) (hS : IsCompact S) (hSt₀ : t₀ ∉ S) :
      ∃ P : ℝ → ℂ, ContinuousOn P S ∧
        TendstoUniformlyOn
          (fun (x : ℝ) (t : ℝ) ↦ partialPrimeSum w x (1 + Complex.I * (t : ℂ)))
          P atTop S := by
    obtain ⟨P₀, -, -, hP₀_lim⟩ :=
      tendstoUniformlyOn_partialPrimePowerLogSum_of_normPow hχ ht₀ hS hSt₀
    have hhigh : TendstoUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦ partialHigherPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)))
        (fun t : ℝ ↦ higherPrimePowerLogSum w (1 + Complex.I * (t : ℂ))) atTop S := by
      have h0 := tendstoUniformlyOn_partialHigherPrimePowerLogSum w
      rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
      intro ε hε
      filter_upwards [h0 ε hε] with x hx t _
      exact hx (1 + Complex.I * (t : ℂ)) (by simp)
    have hlim := (hP₀_lim.sub hhigh).congr (Eventually.of_forall fun x t _ ↦
      (partialPrimeSum_eq_sub_higher w x (1 + Complex.I * (t : ℂ))).symm)
    exact ⟨fun t ↦ P₀ t - higherPrimePowerLogSum w (1 + Complex.I * (t : ℂ)),
      hlim.continuousOn (Eventually.of_forall fun x ↦
        (continuous_partialPrimeSum_one_add_mul_I w x).continuousOn).frequently, hlim⟩
  let g : ℝ → ℂ := fun t ↦
    if ht : t ≠ t₀ then
      (hex_compact {t} isCompact_singleton (by simpa using ht.symm)).choose t
    else 0
  have hg_pt (t : ℝ) (ht : t ≠ t₀) :
      Tendsto (fun x : ℝ ↦ partialPrimeSum w x (1 + Complex.I * (t : ℂ))) atTop (𝓝 (g t)) := by
    have hspec := (hex_compact {t} isCompact_singleton (by simpa using ht.symm)).choose_spec.2
    have h1 := hspec.tendsto_at (Set.mem_singleton t)
    simpa only [g, dite_eq_left ht] using h1
  have hloc : TendstoLocallyUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ partialPrimeSum w x (1 + Complex.I * (t : ℂ)))
      g atTop {t : ℝ | t ≠ t₀} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ne]
    intro S hS_sub hS
    have hSt₀ : t₀ ∉ S := fun h ↦ hS_sub h rfl
    obtain ⟨P, -, hP_lim⟩ := hex_compact S hS hSt₀
    refine hP_lim.congr_right fun t ht ↦ ?_
    exact tendsto_nhds_unique (hP_lim.tendsto_at ht) (hg_pt t (hS_sub ht))
  exact ⟨g, hloc.continuousOn (Eventually.of_forall fun x ↦
    (continuous_partialPrimeSum_one_add_mul_I w x).continuousOn).frequently, hloc⟩

/-! ### 2. Partial Euler Product Factorization on the 1-Line -/

/-- **Partial Euler product factorization (`χ = |·|^{-i t₀}`)**:
for every compact subset `S ⊆ ℝ` with `t₀ ∉ S` and every `ε > 0`, there exists `x₀ > 2` and for
every `x ≥ x₀` a continuous function `F : ℝ → ℂ` on `S` satisfying `‖F t‖ ≤ 2 * ε / Real.log x`
for all `t ∈ S`, such that
`partialEulerFactorInv w x (1 + it) * unitaryHeckeLFunction hχ (1 + it)`
`  = exp (F t + oscillatoryTail t₀ x t + higherPrimePowerLogTail w x (1 + it))`
for all `t ∈ S` (where `w = unitaryHeckeWeight χ hχ`). -/
theorem partialEulerFactorInv_mul_L_eq_exp_of_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
    {S : Set ℝ} (hS : IsCompact S) (hSt₀ : t₀ ∉ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 2 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∃ F : ℝ → ℂ, ContinuousOn F S ∧
        (∀ t ∈ S, ‖F t‖ ≤ 2 * ε / Real.log x) ∧
        ∀ t ∈ S,
          partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)) *
              unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)) =
            Complex.exp (F t + oscillatoryTail t₀ x t +
              higherPrimePowerLogTail (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ))) := by
  set w := unitaryHeckeWeight χ hχ
  obtain ⟨P, -, hP_exp, hP_lim⟩ :=
    tendstoUniformlyOn_partialPrimePowerLogSum_of_normPow hχ ht₀ hS hSt₀
  obtain ⟨x₀, hx₀, htail⟩ :=
    exists_tail_partialPrimePowerLogSum_of_normPow hχ ht₀ hS hSt₀ hε
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨F, hF_cont, hF_bd, hF_lim⟩ := htail x hx
  refine ⟨F, hF_cont, hF_bd, fun t ht ↦ ?_⟩
  have hpt_P : Tendsto (fun N : ℕ ↦
      partialPrimePowerLogSum w (N : ℝ) (1 + Complex.I * (t : ℂ)) -
        partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)))
      atTop (𝓝 (P t - partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)))) :=
    ((hP_lim.tendsto_at ht).comp tendsto_natCast_atTop_atTop).sub tendsto_const_nhds
  have hpt_FG : Tendsto (fun N : ℕ ↦
      partialPrimePowerLogSum w (N : ℝ) (1 + Complex.I * (t : ℂ)) -
        partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)))
      atTop (𝓝 (F t + oscillatoryTail t₀ x t)) :=
    hF_lim.tendsto_at ht
  have hdiff_eq : P t - partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)) =
      F t + oscillatoryTail t₀ x t :=
    tendsto_nhds_unique hpt_P hpt_FG
  rw [partialEulerFactorInv_eq_exp w x (by simp), ← hP_exp t ht, ← Complex.exp_add]
  congr 1
  linear_combination hdiff_eq

/-- **Partial Euler product factorization (`χ|_{C_K¹} ≠ 1`)**:
for a unitary Hecke character `χ` nontrivial on `C_K¹`, every compact subset `S ⊆ ℝ`, and every
`ε > 0`, there exists `x₀ > 2` and for every `x ≥ x₀` a continuous function `F : ℝ → ℂ` on `S`
satisfying `‖F t‖ ≤ 2 * ε / Real.log x` for all `t ∈ S`, such that
`partialEulerFactorInv w x (1 + it) * unitaryHeckeLFunction hχ (1 + it)`
`  = exp (F t + higherPrimePowerLogTail w x (1 + it))`
for all `t ∈ S` (where `w = unitaryHeckeWeight χ hχ`). -/
theorem partialEulerFactorInv_mul_L_eq_exp_of_nontrivial
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)))
    {S : Set ℝ} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 2 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∃ F : ℝ → ℂ, ContinuousOn F S ∧
        (∀ t ∈ S, ‖F t‖ ≤ 2 * ε / Real.log x) ∧
        ∀ t ∈ S,
          partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)) *
              unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)) =
            Complex.exp (F t +
              higherPrimePowerLogTail (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ))) := by
  set w := unitaryHeckeWeight χ hχ
  obtain ⟨P, -, hP_exp, hP_lim⟩ :=
    tendstoUniformlyOn_partialPrimePowerLogSum_of_nontrivial hχ hnt hS
  obtain ⟨x₀, hx₀, htail⟩ :=
    exists_tail_partialPrimePowerLogSum_of_nontrivial hχ hnt hS hε
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨F, hF_cont, hF_bd, hF_lim⟩ := htail x hx
  refine ⟨F, hF_cont, hF_bd, fun t ht ↦ ?_⟩
  have hpt_P : Tendsto (fun N : ℕ ↦
      partialPrimePowerLogSum w (N : ℝ) (1 + Complex.I * (t : ℂ)) -
        partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)))
      atTop (𝓝 (P (1 + Complex.I * (t : ℂ)) -
        partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)))) :=
    ((hP_lim.tendsto_at ht).comp tendsto_natCast_atTop_atTop).sub tendsto_const_nhds
  have hpt_F : Tendsto (fun N : ℕ ↦
      partialPrimePowerLogSum w (N : ℝ) (1 + Complex.I * (t : ℂ)) -
        partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)))
      atTop (𝓝 (F t)) :=
    hF_lim.tendsto_at ht
  have hdiff_eq : P (1 + Complex.I * (t : ℂ)) -
      partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)) = F t :=
    tendsto_nhds_unique hpt_P hpt_F
  rw [partialEulerFactorInv_eq_exp w x (by simp), ← hP_exp _ (by simp), ← Complex.exp_add]
  congr 1
  linear_combination hdiff_eq

/-! ### 3. Locally Uniform Convergence of Partial Euler Products -/

/-- Helper: if `E_x(t) * L(t) → 1` uniformly on compact `S` and `L` is continuous and nowhere zero
on `S`, then `E_x(t) → (L t)⁻¹` and `(E_x t)⁻¹ → L t` uniformly on `S`. -/
private lemma tendstoUniformlyOn_inv_and_prod_of_mul_tendsto_one
    {E : ℝ → ℝ → ℂ} {L : ℝ → ℂ} {S : Set ℝ} (hS : IsCompact S)
    (hL_cont : ContinuousOn L S) (hL_ne : ∀ t ∈ S, L t ≠ 0)
    (hmul : TendstoUniformlyOn (fun x t ↦ E x t * L t) (fun _ ↦ (1 : ℂ)) atTop S) :
    TendstoUniformlyOn E (fun t ↦ (L t)⁻¹) atTop S ∧
      TendstoUniformlyOn (fun x t ↦ (E x t)⁻¹) L atTop S := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ S, ‖L t‖ ≤ M := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨1, one_pos, fun t ht ↦ (by rw [hSe] at ht; exact ht.elim)⟩
    · obtain ⟨t₁, -, ht₁⟩ := hS.exists_isMaxOn hSne hL_cont.norm
      exact ⟨‖L t₁‖ + 1, by positivity, fun t ht ↦ (ht₁ ht).trans (by linarith)⟩
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ S, m ≤ ‖L t‖ := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨1, one_pos, fun t ht ↦ (by rw [hSe] at ht; exact ht.elim)⟩
    · obtain ⟨t₁, ht₁, hmin⟩ := hS.exists_isMinOn hSne hL_cont.norm
      exact ⟨‖L t₁‖, norm_pos_iff.mpr (hL_ne t₁ ht₁), fun t ht ↦ hmin ht⟩
  rw [Metric.tendstoUniformlyOn_iff] at hmul
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hmul (ε * m) (mul_pos hε hm0)] with x hx t ht
    have hlt := hx t ht
    rw [dist_eq_norm] at hlt ⊢
    have hdiff : (L t)⁻¹ - E x t = (1 - E x t * L t) / L t := by
      have hne := hL_ne t ht
      field_simp [hne]
    rw [hdiff, norm_div]
    calc ‖1 - E x t * L t‖ / ‖L t‖ ≤ ‖1 - E x t * L t‖ / m :=
          div_le_div_of_nonneg_left (norm_nonneg _) hm0 (hm t ht)
      _ < (ε * m) / m := div_lt_div_of_pos_right hlt hm0
      _ = ε := mul_div_cancel_right₀ ε hm0.ne'
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set δ : ℝ := min (1 / 2) (ε / (2 * M))
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    filter_upwards [hmul δ hδ] with x hx t ht
    have hlt := hx t ht
    rw [dist_eq_norm] at hlt ⊢
    have hhalf : ‖1 - E x t * L t‖ < 1 / 2 := hlt.trans_le (min_le_left _ _)
    have hEL_ge : 1 / 2 ≤ ‖E x t * L t‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (E x t * L t)
      rw [norm_one] at htri
      linarith
    have hEL_ne : E x t * L t ≠ 0 := norm_pos_iff.mp (by linarith)
    have hE_ne : E x t ≠ 0 := left_ne_zero_of_mul hEL_ne
    have hdiff : L t - (E x t)⁻¹ = L t * (E x t * L t - 1) / (E x t * L t) := by
      field_simp [hE_ne, hL_ne t ht]
    rw [hdiff, norm_div, norm_mul, norm_sub_rev]
    calc ‖L t‖ * ‖1 - E x t * L t‖ / ‖E x t * L t‖
        ≤ M * ‖1 - E x t * L t‖ / (1 / 2) := by
          gcongr
          exact hM t ht
      _ = 2 * M * ‖1 - E x t * L t‖ := by ring
      _ < 2 * M * δ := mul_lt_mul_of_pos_left hlt (by positivity)
      _ ≤ 2 * M * (ε / (2 * M)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Uniform convergence `E_{f, x}(1 + it, χ) * L_f(1 + it, χ) → 1` on compact `S ⊆ ℝ` when
`χ|_{C_K¹} ≠ 1`. -/
theorem tendstoUniformlyOn_partialEulerFactorInv_mul_L_of_nontrivial
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)))
    {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)) *
          unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))
      (fun _ ↦ (1 : ℂ)) atTop S := by
  set w := unitaryHeckeWeight χ hχ
  obtain ⟨x₀, hx₀, hfact⟩ := partialEulerFactorInv_mul_L_eq_exp_of_nontrivial hχ hnt hS one_pos
  have hH_zero : TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ higherPrimePowerLogTail w x (1 + Complex.I * (t : ℂ)))
      (fun _ ↦ (0 : ℂ)) atTop S := by
    have h0 := tendstoUniformlyOn_higherPrimePowerLogTail w
    rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
    intro ε hε
    filter_upwards [h0 ε hε] with x hx t _
    exact hx (1 + Complex.I * (t : ℂ)) (by simp)
  rw [Metric.tendstoUniformlyOn_iff] at hH_zero ⊢
  intro ε hε
  obtain ⟨δ, hδ, hcexp⟩ := Metric.continuousAt_iff.mp (Complex.continuous_exp.continuousAt (x := 0))
    ε hε
  rw [Complex.exp_zero] at hcexp
  have hlog_inv : Tendsto (fun x : ℝ ↦ 2 / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (2 : ℝ)
  filter_upwards [eventually_ge_atTop x₀, (tendsto_order.1 hlog_inv).2 (δ / 2) (half_pos hδ),
    hH_zero (δ / 2) (half_pos hδ)] with x hx hlog hH t ht
  obtain ⟨F, -, hF_bd, hF_eq⟩ := hfact x hx
  rw [hF_eq t ht, dist_comm]
  refine hcexp ?_
  rw [dist_zero_right]
  have h1 : ‖F t‖ < δ / 2 := by
    have hbd := hF_bd t ht
    rw [mul_one] at hbd
    exact hbd.trans_lt hlog
  have h2 : ‖higherPrimePowerLogTail w x (1 + Complex.I * (t : ℂ))‖ < δ / 2 := by
    have := hH t ht
    rwa [dist_zero_left] at this
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Uniform convergence `E_{f, x}(1 + it, χ) * L_f(1 + it, χ) → 1` on compact `S ⊆ ℝ \ {t₀}` when
`χ = |·|^{-i t₀}`. -/
theorem tendstoUniformlyOn_partialEulerFactorInv_mul_L_of_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
    {S : Set ℝ} (hS : IsCompact S) (hSt₀ : t₀ ∉ S) :
    TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)) *
          unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))
      (fun _ ↦ (1 : ℂ)) atTop S := by
  set w := unitaryHeckeWeight χ hχ
  obtain ⟨x₀, hx₀, hfact⟩ :=
    partialEulerFactorInv_mul_L_eq_exp_of_normPow hχ ht₀ hS hSt₀ one_pos
  have hG_zero := tendstoUniformlyOn_oscillatoryTail_zero t₀ hS hSt₀
  have hH_zero : TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ higherPrimePowerLogTail w x (1 + Complex.I * (t : ℂ)))
      (fun _ ↦ (0 : ℂ)) atTop S := by
    have h0 := tendstoUniformlyOn_higherPrimePowerLogTail w
    rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
    intro ε hε
    filter_upwards [h0 ε hε] with x hx t _
    exact hx (1 + Complex.I * (t : ℂ)) (by simp)
  rw [Metric.tendstoUniformlyOn_iff] at hG_zero hH_zero ⊢
  intro ε hε
  obtain ⟨δ, hδ, hcexp⟩ := Metric.continuousAt_iff.mp (Complex.continuous_exp.continuousAt (x := 0))
    ε hε
  rw [Complex.exp_zero] at hcexp
  have hlog_inv : Tendsto (fun x : ℝ ↦ 2 / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (2 : ℝ)
  filter_upwards [eventually_ge_atTop x₀,
    (tendsto_order.1 hlog_inv).2 (δ / 3) (by positivity),
    hG_zero (δ / 3) (by positivity),
    hH_zero (δ / 3) (by positivity)] with x hx hlog hG hH t ht
  obtain ⟨F, -, hF_bd, hF_eq⟩ := hfact x hx
  rw [hF_eq t ht, dist_comm]
  refine hcexp ?_
  rw [dist_zero_right]
  have h1 : ‖F t‖ < δ / 3 := by
    have hbd := hF_bd t ht
    rw [mul_one] at hbd
    exact hbd.trans_lt hlog
  have h2 : ‖oscillatoryTail t₀ x t‖ < δ / 3 := by
    have := hG t ht; rwa [dist_zero_left] at this
  have h3 : ‖higherPrimePowerLogTail w x (1 + Complex.I * (t : ℂ))‖ < δ / 3 := by
    have := hH t ht; rwa [dist_zero_left] at this
  have htri : ‖F t + oscillatoryTail t₀ x t +
      higherPrimePowerLogTail w x (1 + Complex.I * (t : ℂ))‖ ≤
      ‖F t‖ + ‖oscillatoryTail t₀ x t‖ +
        ‖higherPrimePowerLogTail w x (1 + Complex.I * (t : ℂ))‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  linarith

/-- **Locally uniform convergence of reciprocal Euler products (`χ|_{C_K¹} ≠ 1`)**:
`E_{f, x}(1 + it, χ) → (L_f(1 + it, χ))⁻¹` locally uniformly on `ℝ`. -/
theorem tendstoLocallyUniformlyOn_partialEulerFactorInv_of_nontrivial
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ))) :
    TendstoLocallyUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
      (fun t : ℝ ↦ (unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))⁻¹)
      atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro S _ hS
  have hL_cont : ContinuousOn (fun t : ℝ ↦ unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ))) S :=
    (analyticOnNhd_unitaryHeckeLFunction_of_nontrivial hχ hnt).continuousOn.comp
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      (fun t _ ↦ by simp)
  exact (tendstoUniformlyOn_inv_and_prod_of_mul_tendsto_one hS hL_cont
    (fun t _ ↦ unitaryHeckeLFunction_ne_zero_of_nontrivial hχ hnt (by simp))
    (tendstoUniformlyOn_partialEulerFactorInv_mul_L_of_nontrivial hχ hnt hS)).1

/-- **Locally uniform convergence of partial Euler products (`χ|_{C_K¹} ≠ 1`)**:
`∏_{N(𝔭) < x} (1 - χ(𝔭) N(𝔭)^{-(1 + it)})⁻¹ → L_f(1 + it, χ)` locally uniformly on `ℝ`. -/
theorem tendstoLocallyUniformlyOn_partialEulerProd_of_nontrivial
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ))) :
    TendstoLocallyUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        partialEulerProd (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
      (fun t : ℝ ↦ unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))
      atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro S _ hS
  have hL_cont : ContinuousOn (fun t : ℝ ↦ unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ))) S :=
    (analyticOnNhd_unitaryHeckeLFunction_of_nontrivial hχ hnt).continuousOn.comp
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      (fun t _ ↦ by simp)
  have h := (tendstoUniformlyOn_inv_and_prod_of_mul_tendsto_one hS hL_cont
    (fun t _ ↦ unitaryHeckeLFunction_ne_zero_of_nontrivial hχ hnt (by simp))
    (tendstoUniformlyOn_partialEulerFactorInv_mul_L_of_nontrivial hχ hnt hS)).2
  exact h.congr (Eventually.of_forall fun x t _ ↦ (partialEulerProd_eq_inv _ x _).symm)

/-- **Locally uniform convergence of reciprocal Euler products (`χ = |·|^{-i t₀}`)**:
`E_{f, x}(1 + it, χ) → (L_f(1 + it, χ))⁻¹` locally uniformly on `ℝ \ {t₀}`. -/
theorem tendstoLocallyUniformlyOn_partialEulerFactorInv_of_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) :
    TendstoLocallyUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
      (fun t : ℝ ↦ (unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))⁻¹)
      atTop {t : ℝ | t ≠ t₀} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ne]
  intro S hS_sub hS
  have hSt₀ : t₀ ∉ S := fun h ↦ hS_sub h rfl
  obtain ⟨hdiff, hne⟩ := differentiableOn_and_ne_zero_unitaryHeckeLFunction_of_normPow hχ ht₀
  have hL_cont : ContinuousOn (fun t : ℝ ↦ unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ))) S :=
    hdiff.continuousOn.comp
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      fun t ht ↦ ⟨setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by simp), by
        intro h
        have him : t = t₀ := by simpa using congrArg Complex.im h
        exact hSt₀ (him ▸ ht)⟩
  have hL_ne : ∀ t ∈ S, unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)) ≠ 0 := fun t ht ↦
    hne _ (by simp) fun h ↦ by
      have him : t = t₀ := by simpa using congrArg Complex.im h
      exact hSt₀ (him ▸ ht)
  exact (tendstoUniformlyOn_inv_and_prod_of_mul_tendsto_one hS hL_cont hL_ne
    (tendstoUniformlyOn_partialEulerFactorInv_mul_L_of_normPow hχ ht₀ hS hSt₀)).1

/-- **Locally uniform convergence of partial Euler products (`χ = |·|^{-i t₀}`)**:
`∏_{N(𝔭) < x} (1 - χ(𝔭) N(𝔭)^{-(1 + it)})⁻¹ → L_f(1 + it, χ)` locally uniformly on
`ℝ \ {t₀}`. -/
theorem tendstoLocallyUniformlyOn_partialEulerProd_of_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) :
    TendstoLocallyUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        partialEulerProd (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
      (fun t : ℝ ↦ unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))
      atTop {t : ℝ | t ≠ t₀} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ne]
  intro S hS_sub hS
  have hSt₀ : t₀ ∉ S := fun h ↦ hS_sub h rfl
  obtain ⟨hdiff, hne⟩ := differentiableOn_and_ne_zero_unitaryHeckeLFunction_of_normPow hχ ht₀
  have hL_cont : ContinuousOn (fun t : ℝ ↦ unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ))) S :=
    hdiff.continuousOn.comp
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      fun t ht ↦ ⟨setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by simp), by
        intro h
        have him : t = t₀ := by simpa using congrArg Complex.im h
        exact hSt₀ (him ▸ ht)⟩
  have hL_ne : ∀ t ∈ S, unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)) ≠ 0 := fun t ht ↦
    hne _ (by simp) fun h ↦ by
      have him : t = t₀ := by simpa using congrArg Complex.im h
      exact hSt₀ (him ▸ ht)
  have h := (tendstoUniformlyOn_inv_and_prod_of_mul_tendsto_one hS hL_cont hL_ne
    (tendstoUniformlyOn_partialEulerFactorInv_mul_L_of_normPow hχ ht₀ hS hSt₀)).2
  exact h.congr (Eventually.of_forall fun x t _ ↦ (partialEulerProd_eq_inv _ x _).symm)

/-! ### 4. Mertens' Product Theorem for `K` -/

/-- At `s = 1 + i t₀`, for `χ = |·|^{-i t₀}`, every prime factor in `E_{f, x}(1 + i t₀, χ)`
simplifies to the real factor `1 - N(𝔭)⁻¹`. -/
theorem partialEulerFactorInv_at_pole_eq_real_prod
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) (x : ℝ) :
    partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t₀ : ℂ)) =
      ((∏ v ∈ primesLT K x, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) : ℝ) : ℂ) := by
  rw [partialEulerFactorInv_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by linarith [two_le_absNorm_asIdeal_real v]
  have hv_ne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hw_eq : unitaryHeckeWeight χ hχ =
      UnitaryIdealWeight.normTwist (-(Complex.I * (t₀ : ℂ))) (by simp) 1 := by
    subst ht₀
    exact unitaryHeckeWeight_normPow_neg_I_mul t₀
  rw [hw_eq, UnitaryIdealWeight.val_normTwist, MultiplicativeIdealWeight.normTwist_apply,
    neg_neg, UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply,
    ite_eq_right v.ne_bot, one_mul, Complex.cpow_add _ _ hv_ne, Complex.cpow_one,
    mul_comm (Ideal.absNorm v.asIdeal : ℂ),
    div_mul_cancel_left₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hv_ne))]
  push_cast
  rfl

/-- **Mertens' product theorem for `K` with strict `< x` cutoff**:
for `χ = |·|^{-i t₀}`,
`E_{f, x}(1 + i t₀, χ) * (e^γ * κ_K * log x) → 1` as `x → ∞`,
where `γ = Real.eulerMascheroniConstant` and `κ_K = dedekindZeta_residue K`. -/
theorem mertens_partialEulerFactorInv_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) :
    Tendsto (fun x : ℝ ↦
        partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t₀ : ℂ)) *
          ((Real.exp Real.eulerMascheroniConstant * dedekindZeta_residue K * Real.log x : ℝ) : ℂ))
      atTop (𝓝 1) := by
  have hm := tendsto_prod_one_sub_inv_absNorm_div_log K
  have hm_inv : Tendsto (fun y : ℝ ↦
      (Real.exp Real.eulerMascheroniConstant * dedekindZeta_residue K * Real.log y) *
        (∏ v ∈ primesLE K y, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹))) atTop (𝓝 1) := by
    have h1 := hm.inv₀ one_ne_zero
    rw [inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    rw [inv_div, finprod_eq_prod_of_mulSupport_subset (s := primesLE K y)]
    · have hprod : ∏ v ∈ primesLE K y, (if (Ideal.absNorm v.asIdeal : ℝ) ≤ y then
          (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)⁻¹ else 1) =
          (∏ v ∈ primesLE K y, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        rw [ite_eq_left (mem_normLE _ |>.mp hv)]
      rw [hprod, div_inv_eq_mul]
    · intro v hv
      rw [Finset.mem_coe, mem_normLE]
      by_contra hvy
      exact hv (ite_eq_right hvy)
  let yfn : ℝ → ℝ := fun x ↦ ((⌈x⌉₊ - 1 : ℕ) : ℝ)
  have hy_top : Tendsto yfn atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max 2 (b + 1), fun x hx ↦ ?_⟩
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxb : b + 1 ≤ x := (le_max_right _ _).trans hx
    have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    dsimp only [yfn]
    rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith [Nat.le_ceil x]
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log x / Real.log (yfn x)) atTop (𝓝 1) := by
    have hlog_diff : Tendsto (fun x : ℝ ↦ Real.log x - Real.log (yfn x)) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun x : ℝ ↦ Real.log (1 + 2 / (x - 2))) ?_ ?_ ?_
      · filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
        have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
        have hy_pos : 0 < yfn x := by
          dsimp only [yfn]; rw [Nat.cast_sub hc1, Nat.cast_one]; linarith [Nat.le_ceil x]
        have hy_le : yfn x ≤ x := by
          dsimp only [yfn]; rw [Nat.cast_sub hc1, Nat.cast_one]
          linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
        exact sub_nonneg.mpr (Real.log_le_log hy_pos hy_le)
      · filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
        have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
        have hy_ge : x - 2 ≤ yfn x := by
          dsimp only [yfn]; rw [Nat.cast_sub hc1, Nat.cast_one]; linarith [Nat.le_ceil x]
        have hx2_pos : 0 < x - 2 := by linarith
        have hy_pos : 0 < yfn x := lt_of_lt_of_le hx2_pos hy_ge
        rw [← Real.log_div (by linarith) hy_pos.ne']
        refine Real.log_le_log (div_pos (by linarith) hy_pos) ?_
        calc x / yfn x ≤ x / (x - 2) := div_le_div_of_nonneg_left (by linarith) hx2_pos hy_ge
          _ = 1 + 2 / (x - 2) := by field_simp; ring
      · have h0 : Tendsto (fun x : ℝ ↦ 1 + 2 / (x - 2)) atTop (𝓝 1) := by
          have hsub : Tendsto (fun x : ℝ ↦ x - 2) atTop atTop :=
            tendsto_atTop_add_const_right atTop (-2) tendsto_id
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := (1 : ℝ))).add (hsub.inv_tendsto_atTop.const_mul 2)
        have hlog0 := (Real.continuousAt_log one_ne_zero).tendsto.comp h0
        rw [Real.log_one] at hlog0
        exact hlog0
    have hdiv0 : Tendsto (fun x : ℝ ↦ (Real.log x - Real.log (yfn x)) / Real.log (yfn x))
        atTop (𝓝 0) := by
      have hinv0 : Tendsto (fun x : ℝ ↦ (Real.log (yfn x))⁻¹) atTop (𝓝 0) :=
        (Real.tendsto_log_atTop.comp hy_top).inv_tendsto_atTop
      simpa [div_eq_mul_inv] using hlog_diff.mul hinv0
    have hadd := hdiv0.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [hy_top.eventually (eventually_gt_atTop (1 : ℝ))] with x hx
    have hlog_ne : Real.log (yfn x) ≠ 0 := (Real.log_pos hx).ne'
    field_simp [hlog_ne]
    ring
  have hreal : Tendsto (fun x : ℝ ↦
      (∏ v ∈ primesLT K x, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)) *
        (Real.exp Real.eulerMascheroniConstant * dedekindZeta_residue K * Real.log x))
      atTop (𝓝 1) := by
    have hprod := (hm_inv.comp hy_top).mul hlog_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ),
      hy_top.eventually (eventually_gt_atTop (1 : ℝ))] with x hx hy1
    have hlog_ne : Real.log (yfn x) ≠ 0 := (Real.log_pos hy1).ne'
    have hset : primesLE K (yfn x) = primesLT K x := by
      have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      ext v
      simp only [mem_normLE, mem_primesLT_iff, yfn]
      constructor
      · intro h
        have hnat : Ideal.absNorm v.asIdeal ≤ ⌈x⌉₊ - 1 := by exact_mod_cast h
        exact Nat.lt_ceil.mp (by omega)
      · intro h
        have hnat : Ideal.absNorm v.asIdeal < ⌈x⌉₊ := Nat.lt_ceil.mpr h
        exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≤ ⌈x⌉₊ - 1)
    simp only [Function.comp_apply, hset]
    field_simp [hlog_ne]
  have hcomplex := (Complex.continuous_ofReal.tendsto 1).comp hreal
  rw [Complex.ofReal_one] at hcomplex
  refine hcomplex.congr fun x ↦ ?_
  simp only [Function.comp_apply, Complex.ofReal_mul,
    partialEulerFactorInv_at_pole_eq_real_prod hχ ht₀ x]

/-- As a direct consequence of Mertens' theorem (`mertens_partialEulerFactorInv_normPow`), at the
polar point `s = 1 + i t₀`, `E_{f, x}(1 + i t₀, |·|^{-i t₀}) → 0` as `x → ∞`. -/
theorem tendsto_partialEulerFactorInv_at_pole_zero
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) :
    Tendsto (fun x : ℝ ↦
        partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t₀ : ℂ)))
      atTop (𝓝 0) := by
  have hm := mertens_partialEulerFactorInv_normPow hχ ht₀
  have hinv_zero : Tendsto (fun x : ℝ ↦
      ((Real.exp Real.eulerMascheroniConstant * dedekindZeta_residue K * Real.log x : ℝ) : ℂ)⁻¹)
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ ↦
        (Real.exp Real.eulerMascheroniConstant * dedekindZeta_residue K * Real.log x)⁻¹)
        atTop (𝓝 0) := by
      have hpos : 0 < Real.exp Real.eulerMascheroniConstant * dedekindZeta_residue K :=
        mul_pos (Real.exp_pos _) (dedekindZeta_residue_pos K)
      exact (Real.tendsto_log_atTop.const_mul_atTop hpos).inv_tendsto_atTop
    have h0 := (Complex.continuous_ofReal.tendsto 0).comp hreal
    rw [Complex.ofReal_zero] at h0
    exact h0.congr fun x ↦ by simp
  have hmul := hm.mul hinv_zero
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hpos : 0 < Real.exp Real.eulerMascheroniConstant * dedekindZeta_residue K * Real.log x :=
    mul_pos (mul_pos (Real.exp_pos _) (dedekindZeta_residue_pos K)) (Real.log_pos hx)
  exact mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr hpos.ne') _

/-! ### 5. Pointwise Convergence on `1 + iℝ` and Non-Uniformity Near `t₀` -/

/-- **Pointwise convergence of reciprocal partial Euler products on `1 + iℝ`**:
for `χ = |·|^{-i t₀}`, the reciprocal partial Euler products `E_{f, x}(1 + it, χ)` converge
pointwise for every `t ∈ ℝ` to `if t = t₀ then 0 else (L_f(1 + it, χ))⁻¹` (and locally
uniformly on `ℝ \ {t₀}` by
`LFunctions.tendstoLocallyUniformlyOn_partialEulerFactorInv_of_normPow`). -/
theorem tendsto_partialEulerFactorInv_pointwise_of_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) (t : ℝ) :
    Tendsto (fun x : ℝ ↦
        partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
      atTop (𝓝 (if t = t₀ then 0 else
        (unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))⁻¹)) := by
  by_cases ht : t = t₀
  · subst ht
    rw [ite_eq_left rfl]
    exact tendsto_partialEulerFactorInv_at_pole_zero hχ ht₀
  · rw [ite_eq_right ht]
    have hloc := tendstoLocallyUniformlyOn_partialEulerFactorInv_of_normPow hχ ht₀
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ne] at hloc
    exact (hloc {t} (Set.singleton_subset_iff.mpr ht) isCompact_singleton).tendsto_at
      (Set.mem_singleton t)

/-- Helper: continuity of `t ↦ partialEulerFactorInv w x (1 + I * t)`. -/
private lemma continuous_partialEulerFactorInv_one_add_mul_I (w : UnitaryIdealWeight K) (x : ℝ) :
    Continuous fun t : ℝ ↦ partialEulerFactorInv w x (1 + Complex.I * (t : ℂ)) := by
  classical
  simp_rw [partialEulerFactorInv_def]
  refine Finset.induction_on (primesLT K x) continuous_const fun v T hv ih ↦ ?_
  simp_rw [Finset.prod_insert hv]
  have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by linarith [two_le_absNorm_asIdeal_real v]
  have hcpow : Continuous fun t : ℝ ↦
      (Ideal.absNorm v.asIdeal : ℂ) ^ (1 + Complex.I * (t : ℂ)) :=
    continuous_const.cpow (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      (fun _ ↦ Or.inl (by simpa using hpos))
  have hne : ∀ t : ℝ, (Ideal.absNorm v.asIdeal : ℂ) ^ (1 + Complex.I * (t : ℂ)) ≠ 0 :=
    fun t ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
  exact (continuous_const.sub (continuous_const.div hcpow hne)).mul ih

/-- Helper: continuity of `t ↦ partialEulerProd w x (1 + I * t)`. -/
private lemma continuous_partialEulerProd_one_add_mul_I (w : UnitaryIdealWeight K) (x : ℝ) :
    Continuous fun t : ℝ ↦ partialEulerProd w x (1 + Complex.I * (t : ℂ)) := by
  simp_rw [partialEulerProd_eq_inv]
  refine (continuous_partialEulerFactorInv_one_add_mul_I w x).inv₀ fun t ↦ ?_
  rw [partialEulerFactorInv_def, Finset.prod_ne_zero_iff]
  intro v _
  exact one_sub_unitary_div_cpow_ne_zero w (by simp) v

/-- Helper: `‖unitaryHeckeLFunction hχ (1 + I * (t₀ + η))‖` blows up as `η → 0⁺`: for every `C`
and `δ > 0` there exists `t ∈ (t₀ - δ, t₀ + δ) \ {t₀}` with `C ≤ ‖L_f(1 + it, χ)‖` and
`dist t t₀ < r`. -/
private lemma exists_large_norm_unitaryHeckeLFunction_near_pole
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
    {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ t : ℝ, t ≠ t₀ ∧ |t - t₀| < r ∧
      C ≤ ‖unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ))‖ := by
  set G := (exists_differentiableOn_eq_dedekindZeta_sub K).choose
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
    (exists_differentiableOn_eq_dedekindZeta_sub K).choose_spec.1
  have hU : IsOpen {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h1mem : (1 : ℂ) ∈ {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
    setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by simp)
  have hG1 : ContinuousAt G 1 := (hG_diff.differentiableAt (hU.mem_nhds h1mem)).continuousAt
  obtain ⟨ρ, hρ, hG_near⟩ := Metric.continuousAt_iff.mp hG1 1 one_pos
  set κ : ℝ := dedekindZeta_residue K
  have hκ : 0 < κ := dedekindZeta_residue_pos K
  set M_G : ℝ := ‖G 1‖ + 1
  set B : ℝ := max 1 (C + M_G + 1)
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  set η : ℝ := min (min (r / 2) (ρ / 2)) (κ / B)
  have hη : 0 < η := lt_min (lt_min (half_pos hr) (half_pos hρ)) (div_pos hκ hB)
  refine ⟨t₀ + η, by linarith, ?_, ?_⟩
  · rw [show t₀ + η - t₀ = η by ring, abs_of_pos hη]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  · have hdist_G : dist ((1 : ℂ) + Complex.I * (η : ℂ)) 1 < ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hη]
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
    have hG_ub : ‖G (1 + Complex.I * (η : ℂ))‖ ≤ M_G := by
      have h1 := hG_near hdist_G
      rw [dist_eq_norm] at h1
      have htri := norm_sub_norm_le (G (1 + Complex.I * (η : ℂ))) (G 1)
      linarith
    rw [unitaryHeckeLFunction_eq_dedekindZeta_shift hχ ht₀]
    have hsub1 : (1 : ℂ) + Complex.I * ((t₀ + η : ℝ) : ℂ) - Complex.I * (t₀ : ℂ) =
        1 + Complex.I * (η : ℂ) := by push_cast; ring
    rw [hsub1, add_sub_cancel_left]
    have hnorm_pole : ‖(κ : ℂ) / (Complex.I * (η : ℂ))‖ = κ / η := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hκ, abs_of_pos hη]
    have htri := norm_sub_norm_le ((κ : ℂ) / (Complex.I * (η : ℂ)))
      (-G (1 + Complex.I * (η : ℂ)))
    rw [sub_neg_eq_add, norm_neg, hnorm_pole] at htri
    have hcomm : (κ : ℂ) / (Complex.I * (η : ℂ)) + G (1 + Complex.I * (η : ℂ)) =
        G (1 + Complex.I * (η : ℂ)) + (κ : ℂ) / (Complex.I * (η : ℂ)) := add_comm _ _
    rw [hcomm] at htri
    have hκ_div : B ≤ κ / η := by
      rw [le_div_iff₀ hη]
      have hη_le : η ≤ κ / B := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hη_le hB.le
      rwa [mul_div_cancel₀ _ hB.ne'] at hmul
    have hBC : C + M_G + 1 ≤ B := le_max_right _ _
    linarith

/-- **Non-uniformity of `E_{f, x} * L_f` near the pole `t₀`**:
for `χ = |·|^{-i t₀}` and every `δ > 0`, the multiplicative product
`E_{f, x}(1 + it, χ) * L_f(1 + it, χ)` does not converge uniformly to `1` on the punctured
neighborhood `(t₀ - δ, t₀ + δ) \ {t₀}`. -/
theorem not_tendstoUniformlyOn_partialEulerFactorInv_mul_L_near_pole
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ TendstoUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦
          partialEulerFactorInv (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)) *
            unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))
        (fun _ ↦ (1 : ℂ)) atTop (Set.Ioo (t₀ - δ) (t₀ + δ) \ {t₀}) := by
  intro hunif
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hunif 1 one_pos)
  set w := unitaryHeckeWeight χ hχ
  set x : ℝ := max X 2
  have hxX : X ≤ x := le_max_left _ _
  have hE_ne : partialEulerFactorInv w x (1 + Complex.I * (t₀ : ℂ)) ≠ 0 := by
    rw [partialEulerFactorInv_def, Finset.prod_ne_zero_iff]
    intro v _
    exact one_sub_unitary_div_cpow_ne_zero w (by simp) v
  have hE_pos : 0 < ‖partialEulerFactorInv w x (1 + Complex.I * (t₀ : ℂ))‖ :=
    norm_pos_iff.mpr hE_ne
  set M_E : ℝ := ‖partialEulerFactorInv w x (1 + Complex.I * (t₀ : ℂ))‖ / 2
  have hME_pos : 0 < M_E := half_pos hE_pos
  obtain ⟨r₁, hr₁, hE_near⟩ := Metric.continuousAt_iff.mp
    (continuous_partialEulerFactorInv_one_add_mul_I w x).continuousAt M_E hME_pos
  obtain ⟨t, ht_ne, ht_abs, hL_ge⟩ :=
    exists_large_norm_unitaryHeckeLFunction_near_pole hχ ht₀ (lt_min hδ hr₁) (3 / M_E)
  have ht_mem : t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) \ {t₀} := by
    have hlt_δ : |t - t₀| < δ := ht_abs.trans_le (min_le_left _ _)
    rw [abs_lt] at hlt_δ
    exact ⟨⟨by linarith, by linarith⟩, ht_ne⟩
  have hE_lb : M_E ≤ ‖partialEulerFactorInv w x (1 + Complex.I * (t : ℂ))‖ := by
    have h1 := hE_near (by
      rw [Real.dist_eq]
      exact ht_abs.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h1
    have htri := norm_sub_norm_le
      (partialEulerFactorInv w x (1 + Complex.I * (t₀ : ℂ)))
      (partialEulerFactorInv w x (1 + Complex.I * (t : ℂ)))
    rw [norm_sub_rev] at htri
    dsimp only [M_E] at h1 ⊢
    linarith
  have hprod_ge : 3 ≤ ‖partialEulerFactorInv w x (1 + Complex.I * (t : ℂ)) *
      unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ))‖ := by
    rw [norm_mul]
    have hmul := mul_le_mul hE_lb hL_ge (by positivity) (norm_nonneg _)
    rwa [mul_div_cancel₀ _ hME_pos.ne'] at hmul
  have hclose := hX x hxX t ht_mem
  rw [dist_eq_norm] at hclose
  have htri := norm_sub_norm_le
    (partialEulerFactorInv w x (1 + Complex.I * (t : ℂ)) *
      unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ))) 1
  rw [norm_one, norm_sub_rev] at htri
  linarith

/-- **Non-uniformity of the uninverted partial Euler product near `t₀`**:
for `χ = |·|^{-i t₀}` and every `δ > 0`, the partial Euler products
`∏_{N(𝔭) < x} (1 - χ(𝔭) N(𝔭)^{-(1 + it)})⁻¹` do not converge uniformly to `L_f(1 + it, χ)`
on `(t₀ - δ, t₀ + δ) \ {t₀}`. -/
theorem not_tendstoUniformlyOn_partialEulerProd_near_pole
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ TendstoUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦
          partialEulerProd (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
        (fun t : ℝ ↦ unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))
        atTop (Set.Ioo (t₀ - δ) (t₀ + δ) \ {t₀}) := by
  intro hunif
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hunif 1 one_pos)
  set w := unitaryHeckeWeight χ hχ
  set x : ℝ := max X 2
  have hxX : X ≤ x := le_max_left _ _
  obtain ⟨t_max, -, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : t₀ - δ ≤ t₀ + δ))
      (continuous_partialEulerProd_one_add_mul_I w x).norm.continuousOn
  set B_P : ℝ := ‖partialEulerProd w x (1 + Complex.I * (t_max : ℂ))‖
  obtain ⟨t, ht_ne, ht_abs, hL_ge⟩ :=
    exists_large_norm_unitaryHeckeLFunction_near_pole hχ ht₀ hδ (B_P + 2)
  have ht_Ioo : t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := by
    rw [abs_lt] at ht_abs; exact ⟨by linarith, by linarith⟩
  have hP_le : ‖partialEulerProd w x (1 + Complex.I * (t : ℂ))‖ ≤ B_P :=
    ht_max ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
  have hclose := hX x hxX t ⟨ht_Ioo, ht_ne⟩
  rw [dist_eq_norm] at hclose
  have htri := norm_sub_norm_le
    (unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))
    (partialEulerProd w x (1 + Complex.I * (t : ℂ)))
  linarith

/-! ### 6. Concrete Witnesses over `ℚ` -/

/-- **Concrete witness (trivial-on-`C_ℚ¹` branch)**: for `K = ℚ` and the trivial Hecke character
`χ = 1 = normPow ℚ (-(I * 0))`, the partial Euler product `∏_{N(𝔭) < x} (1 - N(𝔭)^{-(1+it)})⁻¹`
converges locally uniformly on `ℝ \ {0}` to `unitaryHeckeLFunction shift_one (1 + it)`, satisfies
Mertens' product theorem at `t₀ = 0`, and fails uniform convergence near `t₀ = 0`. -/
theorem witness_trivial_rat :
    TendstoLocallyUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        partialEulerProd (unitaryHeckeWeight (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one) x
          (1 + Complex.I * (t : ℂ)))
      (fun t : ℝ ↦ unitaryHeckeLFunction (K := ℚ) HeckeCharacter.shift_one
        (1 + Complex.I * (t : ℂ)))
      atTop {t : ℝ | t ≠ 0} ∧
    Tendsto (fun x : ℝ ↦
        partialEulerFactorInv (unitaryHeckeWeight (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one)
          x (1 + Complex.I * ((0 : ℝ) : ℂ)) *
          ((Real.exp Real.eulerMascheroniConstant * dedekindZeta_residue ℚ * Real.log x : ℝ) : ℂ))
      atTop (𝓝 1) ∧
    ¬ TendstoUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦
          partialEulerFactorInv
            (unitaryHeckeWeight (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one)
            x (1 + Complex.I * (t : ℂ)) *
            unitaryHeckeLFunction (K := ℚ) HeckeCharacter.shift_one (1 + Complex.I * (t : ℂ)))
        (fun _ ↦ (1 : ℂ)) atTop (Set.Ioo (-1 : ℝ) 1 \ {0}) := by
  have h1 : (1 : HeckeCharacter ℚ) =
      HeckeCharacter.normPow ℚ (-(Complex.I * ((0 : ℝ) : ℂ))) := by
    simp [HeckeCharacter.normPow_zero]
  refine ⟨tendstoLocallyUniformlyOn_partialEulerProd_of_normPow HeckeCharacter.shift_one h1,
    mertens_partialEulerFactorInv_normPow HeckeCharacter.shift_one h1, ?_⟩
  simpa using not_tendstoUniformlyOn_partialEulerFactorInv_mul_L_near_pole
    HeckeCharacter.shift_one h1 one_pos

/-- **Concrete witness (nontrivial-on-`C_ℚ¹` branch)**: for `K = ℚ` and the quadratic Dirichlet
Hecke character `χ₄` of conductor `4`, `χ₄` is unitary and nontrivial on `C_ℚ¹`, and its partial
Euler products `∏_{N(𝔭) < x} (1 - χ₄(𝔭) N(𝔭)^{-(1 + it)})⁻¹` converge locally uniformly on **all
of `ℝ`** to `unitaryHeckeLFunction hχ (1 + it)`. -/
theorem witness_nontrivial_chi4_rat :
    ∃ (χ : HeckeCharacter ℚ) (hχ : χ.shift = 0),
      (¬ ∀ c ∈ IdeleClassGroup.normOne ℚ, χ c = 1) ∧
      TendstoLocallyUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦
          partialEulerProd (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
        (fun t : ℝ ↦ unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))
        atTop Set.univ := by
  have h4 : (4 : ℕ) ≠ 0 := by decide
  let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let χ : HeckeCharacter ℚ := HeckeCharacter.ofDirichletCharacter 4 h4 χ₄
  have hfin : χ.IsFiniteOrder := HeckeCharacter.isFiniteOrder_ofDirichletCharacter χ₄
  have hshift : χ.shift = 0 := by
    rw [show χ = HeckeCharacter.ofRayClassCharacter (ratModulus 4 h4)
        ((ratDirichletEquiv 4 h4).symm χ₄) from
      HeckeCharacter.ofDirichletCharacter_eq_ofRayClassCharacter χ₄]
    exact HeckeCharacter.shift_ofRayClassCharacter _
  have hne_one : χ ≠ 1 := by
    intro h1
    have hχ₄ : χ₄ = 1 := HeckeCharacter.ofDirichletCharacter_injective (by simpa [χ] using h1)
    have hval := DFunLike.congr_fun hχ₄ (-1 : ZMod 4)
    have hneg : ZMod.χ₄ (-1 : ZMod 4) = -1 := by
      simpa using ZMod.χ₄_int_three_mod_four (n := -1) (by decide)
    have hcontra : (-1 : ℂ) = 1 := by
      simpa [χ₄, hneg, MulChar.one_apply isUnit_one.neg] using hval
    norm_num at hcontra
  have hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow ℚ (Complex.I * (t : ℂ)) := by
    intro t ht
    have hfin_np : (HeckeCharacter.normPow ℚ (Complex.I * (t : ℂ))).IsFiniteOrder := ht ▸ hfin
    have hIt0 : Complex.I * (t : ℂ) = 0 := HeckeCharacter.isFiniteOrder_normPow_iff.mp hfin_np
    rw [hIt0, HeckeCharacter.normPow_zero] at ht
    exact hne_one ht
  refine ⟨χ, hshift, (not_trivial_on_normOne_iff_forall_ne_normPow hshift).mpr hnt,
    tendstoLocallyUniformlyOn_partialEulerProd_of_nontrivial hshift hnt⟩

end LFunctions
