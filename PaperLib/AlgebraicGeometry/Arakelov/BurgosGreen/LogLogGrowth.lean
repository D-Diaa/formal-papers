module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Iterated Logarithmic Weights and Normal-Crossing Log-Log Growth

Real- and complex-analytic foundations of iterated logarithmic weights, multi-branch log-log and
moderate logarithmic growth filtrations on normal-crossing punctured polydiscs, filtered
commutative $*$-algebra stability, and differential pre-log-log radial estimates.

## Main declarations

* `llThreshold`, `logInvWeight`, `logLogInvWeight`,
  `tendsto_logLogInvWeight_pow_div_logInvWeight_rpow_nhdsGT_zero`: radial threshold
  $r_{\mathrm{ll}} = \exp(-\exp 1)$, iterated weights $\ell_1, \ell_2$, and sub-logarithmic
  domination $\lim_{t \to 0^+} \ell_2(t)^N / \ell_1(t)^\varepsilon = 0$.
* `PuncturedPolydisc`, `boundaryIndices`, `multiLogLogWeight`, `multiLogWeight`: punctured polydisc
  $\Delta_\rho^{*r} \times \Delta_\rho^{d-r} \subset \mathbb{C}^d$ and multi-branch weights.
* `HasLogLogGrowth`, `HasLogGrowth`, `LogLogFunctionElem`, `logLogSubalgebra`, `logSubalgebra`,
  `IsPreLogLogRadialProfile`: filtered growth algebras and differential pre-log-log radial profiles.
* `hasLogLogGrowth_mvPolynomial_eval`, `hasLogLogGrowth_logLogBranchSum`,
  `hasLogLogGrowth_logLogSquaredProd`, `not_hasLogLogGrowth_pureLogPotential`,
  `logLogSubalgebra_lt_logSubalgebra`: explicit witnesses ($N = 0, 1, 2$) and sharpness separation.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.BurgosGreen.LogLogGrowth

open Filter Set
open scoped Topology

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hs_sub : ∀ i ∈ s, i ∈ insert a s := fun i hi ↦ Finset.mem_insert_of_mem hi
    exact mul_le_mul (hfg a ha_mem)
      (ih (fun i hi ↦ hf i (hs_sub i hi)) (fun i hi ↦ hfg i (hs_sub i hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (hs_sub i hi))
      ((hf a ha_mem).trans (hfg a ha_mem))

private lemma finset_one_le_prod_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  have h1 : (1 : ℝ) = ∏ i ∈ s, (fun _ ↦ (1 : ℝ)) i := by simp
  rw [h1]
  exact finset_prod_le_prod_real s (fun _ _ ↦ zero_le_one) hf

/-! ### 1. Iterated Logarithmic Weights on `(0, exp(-exp 1)]` -/

/-- The Burgos–Kramer–Kühn radial shrink threshold `r_ll = exp(-exp 1) ∈ (0, 1)`
(`def:burgos-ll-threshold`). -/
public noncomputable def llThreshold : ℝ := Real.exp (-Real.exp 1)

/-- The first logarithmic weight `ℓ₁(t) = log(1 / t)` (`def:burgos-ll-threshold`). -/
public noncomputable def logInvWeight (t : ℝ) : ℝ := Real.log (1 / t)

/-- The second iterated logarithmic weight `ℓ₂(t) = log(log(1 / t))`
(`def:burgos-ll-threshold`). -/
public noncomputable def logLogInvWeight (t : ℝ) : ℝ := Real.log (logInvWeight t)

/-- Strict positivity `0 < llThreshold`. -/
public theorem llThreshold_pos : 0 < llThreshold := Real.exp_pos (-Real.exp 1)

/-- Strict upper bound `llThreshold < 1`. -/
public theorem llThreshold_lt_one : llThreshold < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos 1))

/-- The radial shrink threshold lies in `Set.Ioo 0 1` (`lem:burgos-ll-threshold-bounds`). -/
public theorem llThreshold_mem_Ioo : llThreshold ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨llThreshold_pos, llThreshold_lt_one⟩

/-- Rewrite `logInvWeight t` as `-Real.log t`. -/
public theorem logInvWeight_eq_neg_log (t : ℝ) : logInvWeight t = -Real.log t := by
  rw [logInvWeight, one_div, Real.log_inv]

@[scoped simp] public theorem logInvWeight_one : logInvWeight 1 = 0 := by
  rw [logInvWeight_eq_neg_log, Real.log_one, neg_zero]

/-- Exact normalization `ℓ₁(r_ll) = exp 1` (`lem:burgos-ll-threshold-bounds`). -/
@[scoped simp] public theorem logInvWeight_llThreshold : logInvWeight llThreshold = Real.exp 1 := by
  rw [logInvWeight_eq_neg_log, llThreshold, Real.log_exp, neg_neg]

/-- Exact normalization `ℓ₂(r_ll) = 1` (`lem:burgos-ll-threshold-bounds`). -/
@[scoped simp] public theorem logLogInvWeight_llThreshold : logLogInvWeight llThreshold = 1 := by
  rw [logLogInvWeight, logInvWeight_llThreshold, Real.log_exp]

/-- Strict positivity of `ℓ₁(t)` on `(0, 1)`. -/
public theorem logInvWeight_pos_of_lt_one {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    0 < logInvWeight t := by
  rw [logInvWeight_eq_neg_log, neg_pos]
  exact Real.log_neg ht₀ ht₁

/-- Strict antitonicity of `ℓ₁` on `(0, +∞)`. -/
public theorem strictAntiOn_logInvWeight_Ioi : StrictAntiOn logInvWeight (Set.Ioi 0) := by
  intro a ha b _ hab
  rw [logInvWeight_eq_neg_log, logInvWeight_eq_neg_log, neg_lt_neg_iff]
  exact Real.log_lt_log ha hab

/-- Strict antitonicity of `ℓ₁` on `(0, r_ll]` (`prop:burgos-iterated-log-monotonicity`). -/
public theorem strictAntiOn_logInvWeight : StrictAntiOn logInvWeight (Set.Ioc 0 llThreshold) :=
  strictAntiOn_logInvWeight_Ioi.mono fun _ hx ↦ hx.1

/-- Uniform lower bound `exp 1 ≤ ℓ₁(t)` on `(0, r_ll]`
(`prop:burgos-iterated-log-monotonicity`). -/
public theorem exp_one_le_logInvWeight {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ llThreshold) :
    Real.exp 1 ≤ logInvWeight t := by
  rw [← logInvWeight_llThreshold]
  exact strictAntiOn_logInvWeight.antitoneOn ⟨ht₀, ht₁⟩ ⟨llThreshold_pos, le_rfl⟩ ht₁

/-- Strict lower bound `1 < ℓ₁(t)` on `(0, r_ll]`. -/
public theorem one_lt_logInvWeight {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ llThreshold) :
    1 < logInvWeight t :=
  (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (exp_one_le_logInvWeight ht₀ ht₁)

/-- Strict positivity `0 < ℓ₁(t)` on `(0, r_ll]`. -/
public theorem logInvWeight_pos {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ llThreshold) :
    0 < logInvWeight t :=
  zero_lt_one.trans (one_lt_logInvWeight ht₀ ht₁)

/-- Key smooth-to-Poincaré bound `t * ℓ₁(t) ≤ 1` for every `t > 0`. -/
public theorem mul_logInvWeight_le_one {t : ℝ} (ht₀ : 0 < t) : t * logInvWeight t ≤ 1 := by
  have hlog : Real.log (1 / t) ≤ 1 / t - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht₀)
  have hmul : t * Real.log (1 / t) ≤ t * (1 / t - 1) := mul_le_mul_of_nonneg_left hlog ht₀.le
  have hsimp : t * (1 / t - 1) = 1 - t := by field_simp [ht₀.ne']
  rw [logInvWeight]
  linarith

/-- Strict antitonicity of `ℓ₂` on `(0, r_ll]` (`prop:burgos-iterated-log-monotonicity`). -/
public theorem strictAntiOn_logLogInvWeight :
    StrictAntiOn logLogInvWeight (Set.Ioc 0 llThreshold) := by
  intro a ha b hb hab
  exact Real.log_lt_log (logInvWeight_pos hb.1 hb.2) (strictAntiOn_logInvWeight ha hb hab)

/-- Uniform lower bound `1 ≤ ℓ₂(t)` on `(0, r_ll]` (`prop:burgos-iterated-log-monotonicity`). -/
public theorem one_le_logLogInvWeight {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ llThreshold) :
    1 ≤ logLogInvWeight t := by
  rw [← logLogInvWeight_llThreshold]
  exact strictAntiOn_logLogInvWeight.antitoneOn ⟨ht₀, ht₁⟩ ⟨llThreshold_pos, le_rfl⟩ ht₁

/-- Strict positivity `0 < ℓ₂(t)` on `(0, r_ll]`. -/
public theorem logLogInvWeight_pos {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ llThreshold) :
    0 < logLogInvWeight t := zero_lt_one.trans_le (one_le_logLogInvWeight ht₀ ht₁)

/-- Nonnegativity `0 ≤ ℓ₂(t)` on `(0, r_ll]`. -/
public theorem logLogInvWeight_nonneg {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ llThreshold) :
    0 ≤ logLogInvWeight t := (logLogInvWeight_pos ht₀ ht₁).le

/-- Uniform lower bound `1 ≤ ℓ₂(t)^N` on `(0, r_ll]`. -/
public theorem one_le_logLogInvWeight_pow {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ llThreshold)
    (N : ℕ) : 1 ≤ logLogInvWeight t ^ N := one_le_pow₀ (one_le_logLogInvWeight ht₀ ht₁)

/-- Exponent monotonicity `ℓ₂(t)^{N₁} ≤ ℓ₂(t)^{N₂}` when `N₁ ≤ N₂` on `(0, r_ll]`. -/
public theorem logLogInvWeight_pow_mono {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ llThreshold)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) : logLogInvWeight t ^ N₁ ≤ logLogInvWeight t ^ N₂ :=
  pow_le_pow_right₀ (one_le_logLogInvWeight ht₀ ht₁) hN

/-- Pointwise domination `ℓ₂(t) ≤ ℓ₁(t)` on `(0, r_ll]`. -/
public theorem logLogInvWeight_le_logInvWeight {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ llThreshold) :
    logLogInvWeight t ≤ logInvWeight t := by
  have hsub := Real.log_le_sub_one_of_pos (logInvWeight_pos ht₀ ht₁)
  rw [logLogInvWeight]
  linarith

/-- Pointwise power domination `ℓ₂(t)^N ≤ ℓ₁(t)^N` on `(0, r_ll]`
(`prop:burgos-iterated-log-monotonicity`). -/
public theorem logLogInvWeight_pow_le_logInvWeight_pow {t : ℝ} (ht₀ : 0 < t)
    (ht₁ : t ≤ llThreshold) (N : ℕ) :
    logLogInvWeight t ^ N ≤ logInvWeight t ^ N :=
  pow_le_pow_left₀ (logLogInvWeight_nonneg ht₀ ht₁) (logLogInvWeight_le_logInvWeight ht₀ ht₁) N

/-- Exact real derivative `ℓ₁'(t) = -t⁻¹` for `t ≠ 0` (`prop:burgos-iterated-log-deriv`). -/
public theorem hasDerivAt_logInvWeight {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt logInvWeight (-t⁻¹) t := by
  have heq : logInvWeight = fun s ↦ -Real.log s := funext logInvWeight_eq_neg_log
  rw [heq]
  exact (Real.hasDerivAt_log ht).neg

/-- Exact real derivative `ℓ₂'(t) = -(t * ℓ₁(t))⁻¹` for `t ∈ (0, 1)`
(`prop:burgos-iterated-log-deriv`). -/
public theorem hasDerivAt_logLogInvWeight {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt logLogInvWeight (-(t * logInvWeight t)⁻¹) t := by
  have hlpos : 0 < logInvWeight t := logInvWeight_pos_of_lt_one ht₀ ht₁
  have hraw := (hasDerivAt_logInvWeight ht₀.ne').log hlpos.ne'
  have hval : -t⁻¹ / logInvWeight t = -(t * logInvWeight t)⁻¹ := by
    field_simp [ht₀.ne', hlpos.ne']
  rw [← hval]
  exact hraw

/-- Exact real derivative of `ℓ₂(t)^N` for `t ∈ (0, 1)` (`prop:burgos-iterated-log-deriv`). -/
public theorem hasDerivAt_logLogInvWeight_pow {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (N : ℕ) :
    HasDerivAt (fun s ↦ logLogInvWeight s ^ N)
      (-(N : ℝ) * logLogInvWeight t ^ (N - 1) / (t * logInvWeight t)) t := by
  have hlpos : 0 < logInvWeight t := logInvWeight_pos_of_lt_one ht₀ ht₁
  have hpow := (hasDerivAt_logLogInvWeight ht₀ ht₁).pow N
  have hval :
      (N : ℝ) * logLogInvWeight t ^ (N - 1) * (-(t * logInvWeight t)⁻¹) =
        -(N : ℝ) * logLogInvWeight t ^ (N - 1) / (t * logInvWeight t) := by
    field_simp [ht₀.ne', hlpos.ne']
  rw [← hval]
  exact hpow

/-- Divergence `lim_{t → 0⁺} ℓ₁(t) = +∞`. -/
public theorem tendsto_logInvWeight_nhdsGT_zero :
    Tendsto logInvWeight (𝓝[>] (0 : ℝ)) atTop := by
  refine (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards with t
  simp only [Function.comp_apply, logInvWeight, one_div]

/-- Divergence `lim_{t → 0⁺} ℓ₂(t) = +∞`. -/
public theorem tendsto_logLogInvWeight_nhdsGT_zero :
    Tendsto logLogInvWeight (𝓝[>] (0 : ℝ)) atTop :=
  Real.tendsto_log_atTop.comp tendsto_logInvWeight_nhdsGT_zero

/-- Real-exponent sub-logarithmic domination: `lim_{t → 0⁺} ℓ₂(t)^s / ℓ₁(t)^ε = 0` (`ε > 0`). -/
public theorem tendsto_logLogInvWeight_rpow_div_logInvWeight_rpow_nhdsGT_zero
    (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ logLogInvWeight t ^ s / logInvWeight t ^ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcomp :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s ε hε).comp tendsto_logLogInvWeight_nhdsGT_zero
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlt] with t ht₀ ht₁
  have hexp : logInvWeight t ^ ε = Real.exp (ε * logLogInvWeight t) := by
    rw [Real.rpow_def_of_pos (logInvWeight_pos_of_lt_one ht₀ ht₁), logLogInvWeight]
    ring_nf
  simp only [Function.comp_apply]
  rw [div_eq_mul_inv, hexp, ← Real.exp_neg]
  ring_nf

/-- **Asymptotic Sub-Logarithmic Domination** (`thm:burgos-sub-logarithmic-domination`):
for every `N : ℕ` and `ε > 0`, `lim_{t → 0⁺} ℓ₂(t)^N / ℓ₁(t)^ε = 0`. -/
public theorem tendsto_logLogInvWeight_pow_div_logInvWeight_rpow_nhdsGT_zero
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ logLogInvWeight t ^ N / logInvWeight t ^ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine (tendsto_logLogInvWeight_rpow_div_logInvWeight_rpow_nhdsGT_zero (N : ℝ) hε).congr' ?_
  filter_upwards with t
  rw [Real.rpow_natCast]

/-- Unit-exponent specialization `lim_{t → 0⁺} ℓ₂(t)^N / ℓ₁(t) = 0`. -/
public theorem tendsto_logLogInvWeight_pow_div_logInvWeight_nhdsGT_zero (N : ℕ) :
    Tendsto (fun t ↦ logLogInvWeight t ^ N / logInvWeight t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine (tendsto_logLogInvWeight_pow_div_logInvWeight_rpow_nhdsGT_zero N zero_lt_one).congr' ?_
  filter_upwards with t
  rw [Real.rpow_one]

/-! ### 2. Normal-Crossing Punctured Polydiscs and Multi-Branch Weights -/

/-- The normal-crossing punctured polydisc `Δ_ρ^{*r} × Δ_ρ^{d-r} ⊂ ℂ^d`
(`def:burgos-punctured-polydisc`). -/
public def PuncturedPolydisc (d r : ℕ) (ρ : ℝ) : Set (Fin d → ℂ) :=
  {z : Fin d → ℂ |
    (∀ j : Fin d, j.1 < r → 0 < ‖z j‖ ∧ ‖z j‖ ≤ ρ) ∧
      (∀ j : Fin d, r ≤ j.1 → ‖z j‖ ≤ ρ)}

/-- The finite set of boundary coordinate indices `B_{d,r} = {j : Fin d | j.1 < r}`
(`def:burgos-punctured-polydisc`). -/
public def boundaryIndices (d r : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d ↦ j.1 < r

/-- Membership characterization for `PuncturedPolydisc`. -/
public theorem mem_puncturedPolydisc_iff {d r : ℕ} {ρ : ℝ} {z : Fin d → ℂ} :
    z ∈ PuncturedPolydisc d r ρ ↔
      (∀ j : Fin d, j.1 < r → 0 < ‖z j‖ ∧ ‖z j‖ ≤ ρ) ∧
        (∀ j : Fin d, r ≤ j.1 → ‖z j‖ ≤ ρ) := Iff.rfl

@[scoped simp] public theorem mem_boundaryIndices_iff {d r : ℕ} {j : Fin d} :
    j ∈ boundaryIndices d r ↔ j.1 < r := by simp [boundaryIndices]

@[scoped simp] public theorem boundaryIndices_zero (d : ℕ) : boundaryIndices d 0 = ∅ := by
  ext j
  simp

/-- When `d ≤ r`, every coordinate belongs to `boundaryIndices d r`. -/
public theorem boundaryIndices_of_le {d r : ℕ} (hdr : d ≤ r) :
    boundaryIndices d r = Finset.univ := by
  ext j
  simp only [mem_boundaryIndices_iff, Finset.mem_univ, iff_true]
  exact j.isLt.trans_le hdr

/-- Strict positivity `0 < ‖z j‖` on punctured coordinates `j.1 < r`. -/
public theorem norm_pos_of_mem_puncturedPolydisc {d r : ℕ} {ρ : ℝ} {z : Fin d → ℂ}
    (hz : z ∈ PuncturedPolydisc d r ρ) {j : Fin d} (hj : j.1 < r) : 0 < ‖z j‖ := (hz.1 j hj).1

/-- Uniform coordinate norm bound `‖z j‖ ≤ ρ` across all `j : Fin d`. -/
public theorem norm_le_of_mem_puncturedPolydisc {d r : ℕ} {ρ : ℝ} {z : Fin d → ℂ}
    (hz : z ∈ PuncturedPolydisc d r ρ) (j : Fin d) : ‖z j‖ ≤ ρ := by
  by_cases hj : j.1 < r
  · exact (hz.1 j hj).2
  · exact hz.2 j (Nat.le_of_not_lt hj)

/-- Radial monotonicity of `PuncturedPolydisc` (`lem:burgos-punctured-polydisc-geometry`). -/
public theorem puncturedPolydisc_mono_radius {d r : ℕ} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    PuncturedPolydisc d r ρ₁ ⊆ PuncturedPolydisc d r ρ₂ := by
  intro z hz
  exact ⟨fun j hj ↦ ⟨(hz.1 j hj).1, (hz.1 j hj).2.trans hρ⟩, fun j hj ↦ (hz.2 j hj).trans hρ⟩

/-- Antitonicity of `PuncturedPolydisc` in branch count `r`
(`lem:burgos-punctured-polydisc-geometry`). -/
public theorem puncturedPolydisc_anti_codim {d r₁ r₂ : ℕ} {ρ : ℝ} (hr : r₁ ≤ r₂) :
    PuncturedPolydisc d r₂ ρ ⊆ PuncturedPolydisc d r₁ ρ := by
  intro z hz
  exact ⟨fun j hj ↦ hz.1 j (hj.trans_le hr), fun j _ ↦ norm_le_of_mem_puncturedPolydisc hz j⟩

/-- Canonical boundary corner point `z_j = ρ` in `ℂ^d`. -/
public def boundaryCornerPoint (d : ℕ) (ρ : ℝ) : Fin d → ℂ := fun _ ↦ (ρ : ℂ)

/-- Canonical mixed interior point `z_j = ρ / 2` for `j < r` and `0` for `j ≥ r`. -/
public noncomputable def mixedInteriorPoint (d r : ℕ) (ρ : ℝ) : Fin d → ℂ :=
  fun j ↦ if j.1 < r then ((ρ / 2 : ℝ) : ℂ) else 0

/-- Non-vacuity witness 1 for `PuncturedPolydisc` (`lem:burgos-punctured-polydisc-geometry`). -/
public theorem boundaryCornerPoint_mem_puncturedPolydisc (d r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    boundaryCornerPoint d ρ ∈ PuncturedPolydisc d r ρ := by
  have hnorm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩
  · rw [boundaryCornerPoint, hnorm]
    exact ⟨hρ, le_rfl⟩
  · rw [boundaryCornerPoint, hnorm]

/-- Non-vacuity witness 2 for `PuncturedPolydisc` (`lem:burgos-punctured-polydisc-geometry`). -/
public theorem mixedInteriorPoint_mem_puncturedPolydisc (d r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    mixedInteriorPoint d r ρ ∈ PuncturedPolydisc d r ρ := by
  have hhalf : 0 < ρ / 2 := half_pos hρ
  have hnorm : ‖((ρ / 2 : ℝ) : ℂ)‖ = ρ / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hhalf.le]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [mixedInteriorPoint, hj, ↓reduceIte]
    rw [hnorm]
    exact ⟨hhalf, by linarith⟩
  · have hnot : ¬ j.1 < r := Nat.not_lt.mpr hj
    simp only [mixedInteriorPoint, hnot, ↓reduceIte, norm_zero]
    exact hρ.le

/-- Multi-branch log-log weight `Λ_{d,r,N}(z) = ∏_{j ∈ B_{d,r}} ℓ₂(‖z_j‖)^N`
(`def:burgos-multi-branch-weights`). -/
public noncomputable def multiLogLogWeight (d r N : ℕ) (z : Fin d → ℂ) : ℝ :=
  ∏ j ∈ boundaryIndices d r, logLogInvWeight ‖z j‖ ^ N

/-- Multi-branch moderate logarithmic weight `L_{d,r,M}(z) = ∏_{j ∈ B_{d,r}} ℓ₁(‖z_j‖)^M`
(`def:burgos-multi-branch-weights`). -/
public noncomputable def multiLogWeight (d r M : ℕ) (z : Fin d → ℂ) : ℝ :=
  ∏ j ∈ boundaryIndices d r, logInvWeight ‖z j‖ ^ M

@[scoped simp]
public theorem multiLogLogWeight_zero_order (d r : ℕ) (z : Fin d → ℂ) :
    multiLogLogWeight d r 0 z = 1 := by simp [multiLogLogWeight]

@[scoped simp]
public theorem multiLogLogWeight_zero_branches (d N : ℕ) (z : Fin d → ℂ) :
    multiLogLogWeight d 0 N z = 1 := by simp [multiLogLogWeight]

@[scoped simp]
public theorem multiLogWeight_zero_order (d r : ℕ) (z : Fin d → ℂ) :
    multiLogWeight d r 0 z = 1 := by simp [multiLogWeight]

@[scoped simp]
public theorem multiLogWeight_zero_branches (d M : ℕ) (z : Fin d → ℂ) :
    multiLogWeight d 0 M z = 1 := by simp [multiLogWeight]

/-- Multiplicative grading `Λ_{d,r,N₁+N₂}(z) = Λ_{d,r,N₁}(z) * Λ_{d,r,N₂}(z)`
(`prop:burgos-multi-weight-grading`). -/
public theorem multiLogLogWeight_add (d r N₁ N₂ : ℕ) (z : Fin d → ℂ) :
    multiLogLogWeight d r (N₁ + N₂) z =
      multiLogLogWeight d r N₁ z * multiLogLogWeight d r N₂ z := by
  simp only [multiLogLogWeight, pow_add, Finset.prod_mul_distrib]

/-- Multiplicative grading `L_{d,r,M₁+M₂}(z) = L_{d,r,M₁}(z) * L_{d,r,M₂}(z)`. -/
public theorem multiLogWeight_add (d r M₁ M₂ : ℕ) (z : Fin d → ℂ) :
    multiLogWeight d r (M₁ + M₂) z =
      multiLogWeight d r M₁ z * multiLogWeight d r M₂ z := by
  simp only [multiLogWeight, pow_add, Finset.prod_mul_distrib]

/-- Uniform lower bound `1 ≤ Λ_{d,r,N}(z)` on `PuncturedPolydisc d r ρ` (`ρ ≤ r_ll`)
(`prop:burgos-multi-weight-grading`). -/
public theorem one_le_multiLogLogWeight {d r : ℕ} {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold)
    {z : Fin d → ℂ} (hz : z ∈ PuncturedPolydisc d r ρ) (N : ℕ) :
    1 ≤ multiLogLogWeight d r N z := by
  refine finset_one_le_prod_real (boundaryIndices d r) fun j hj ↦ ?_
  rw [mem_boundaryIndices_iff] at hj
  exact one_le_logLogInvWeight_pow (norm_pos_of_mem_puncturedPolydisc hz hj)
    ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁) N

/-- Uniform lower bound `1 ≤ L_{d,r,M}(z)` on `PuncturedPolydisc d r ρ` (`ρ ≤ r_ll`). -/
public theorem one_le_multiLogWeight {d r : ℕ} {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold)
    {z : Fin d → ℂ} (hz : z ∈ PuncturedPolydisc d r ρ) (M : ℕ) :
    1 ≤ multiLogWeight d r M z := by
  refine finset_one_le_prod_real (boundaryIndices d r) fun j hj ↦ ?_
  rw [mem_boundaryIndices_iff] at hj
  exact one_le_pow₀ (one_lt_logInvWeight (norm_pos_of_mem_puncturedPolydisc hz hj)
    ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁)).le

/-- Single-branch domination `ℓ₂(‖z_j‖)^N ≤ Λ_{d,r,N}(z)` for `j.1 < r`
(`prop:burgos-multi-weight-grading`). -/
public theorem logLogInvWeight_pow_le_multiLogLogWeight {d r : ℕ} {ρ : ℝ}
    (hρ₁ : ρ ≤ llThreshold) {z : Fin d → ℂ} (hz : z ∈ PuncturedPolydisc d r ρ)
    {j : Fin d} (hj : j.1 < r) (N : ℕ) :
    logLogInvWeight ‖z j‖ ^ N ≤ multiLogLogWeight d r N z := by
  have hjmem : j ∈ boundaryIndices d r := mem_boundaryIndices_iff.mpr hj
  rw [multiLogLogWeight, ← Finset.mul_prod_erase (boundaryIndices d r) _ hjmem]
  have hrest : 1 ≤ ∏ i ∈ (boundaryIndices d r).erase j, logLogInvWeight ‖z i‖ ^ N := by
    refine finset_one_le_prod_real _ fun i hi ↦ ?_
    have himem : i.1 < r := mem_boundaryIndices_iff.mp (Finset.mem_of_mem_erase hi)
    exact one_le_logLogInvWeight_pow (norm_pos_of_mem_puncturedPolydisc hz himem)
      ((norm_le_of_mem_puncturedPolydisc hz i).trans hρ₁) N
  have hjnn : 0 ≤ logLogInvWeight ‖z j‖ ^ N :=
    zero_le_one.trans (one_le_logLogInvWeight_pow (norm_pos_of_mem_puncturedPolydisc hz hj)
      ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁) N)
  exact le_mul_of_one_le_right hjnn hrest

/-- Single-branch domination `ℓ₁(‖z_j‖)^M ≤ L_{d,r,M}(z)` for `j.1 < r`. -/
public theorem logInvWeight_pow_le_multiLogWeight {d r : ℕ} {ρ : ℝ}
    (hρ₁ : ρ ≤ llThreshold) {z : Fin d → ℂ} (hz : z ∈ PuncturedPolydisc d r ρ)
    {j : Fin d} (hj : j.1 < r) (M : ℕ) :
    logInvWeight ‖z j‖ ^ M ≤ multiLogWeight d r M z := by
  have hjmem : j ∈ boundaryIndices d r := mem_boundaryIndices_iff.mpr hj
  rw [multiLogWeight, ← Finset.mul_prod_erase (boundaryIndices d r) _ hjmem]
  have hrest : 1 ≤ ∏ i ∈ (boundaryIndices d r).erase j, logInvWeight ‖z i‖ ^ M := by
    refine finset_one_le_prod_real _ fun i hi ↦ ?_
    have himem : i.1 < r := mem_boundaryIndices_iff.mp (Finset.mem_of_mem_erase hi)
    exact one_le_pow₀ (one_lt_logInvWeight (norm_pos_of_mem_puncturedPolydisc hz himem)
      ((norm_le_of_mem_puncturedPolydisc hz i).trans hρ₁)).le
  have hjnn : 0 ≤ logInvWeight ‖z j‖ ^ M :=
    pow_nonneg (logInvWeight_pos (norm_pos_of_mem_puncturedPolydisc hz hj)
      ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁)).le M
  exact le_mul_of_one_le_right hjnn hrest

/-- Order monotonicity `Λ_{d,r,N₁}(z) ≤ Λ_{d,r,N₂}(z)` for `N₁ ≤ N₂`
(`prop:burgos-multi-weight-grading`). -/
public theorem multiLogLogWeight_mono_order {d r N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {ρ : ℝ}
    (hρ₁ : ρ ≤ llThreshold) {z : Fin d → ℂ} (hz : z ∈ PuncturedPolydisc d r ρ) :
    multiLogLogWeight d r N₁ z ≤ multiLogLogWeight d r N₂ z := by
  refine finset_prod_le_prod_real (boundaryIndices d r) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [mem_boundaryIndices_iff] at hj
    exact zero_le_one.trans (one_le_logLogInvWeight_pow (norm_pos_of_mem_puncturedPolydisc hz hj)
      ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁) N₁)
  · rw [mem_boundaryIndices_iff] at hj
    exact logLogInvWeight_pow_mono (norm_pos_of_mem_puncturedPolydisc hz hj)
      ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁) hN

/-- Order monotonicity `L_{d,r,M₁}(z) ≤ L_{d,r,M₂}(z)` for `M₁ ≤ M₂`. -/
public theorem multiLogWeight_mono_order {d r M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) {ρ : ℝ}
    (hρ₁ : ρ ≤ llThreshold) {z : Fin d → ℂ} (hz : z ∈ PuncturedPolydisc d r ρ) :
    multiLogWeight d r M₁ z ≤ multiLogWeight d r M₂ z := by
  refine finset_prod_le_prod_real (boundaryIndices d r) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [mem_boundaryIndices_iff] at hj
    exact pow_nonneg (logInvWeight_pos (norm_pos_of_mem_puncturedPolydisc hz hj)
      ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁)).le M₁
  · rw [mem_boundaryIndices_iff] at hj
    exact pow_le_pow_right₀ (one_lt_logInvWeight (norm_pos_of_mem_puncturedPolydisc hz hj)
      ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁)).le hM

/-- Pointwise comparison `Λ_{d,r,N}(z) ≤ L_{d,r,N}(z)` on `PuncturedPolydisc d r ρ`
(`prop:burgos-multi-weight-grading`). -/
public theorem multiLogLogWeight_le_multiLogWeight {d r : ℕ} {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold)
    {z : Fin d → ℂ} (hz : z ∈ PuncturedPolydisc d r ρ) (N : ℕ) :
    multiLogLogWeight d r N z ≤ multiLogWeight d r N z := by
  refine finset_prod_le_prod_real (boundaryIndices d r) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [mem_boundaryIndices_iff] at hj
    exact zero_le_one.trans (one_le_logLogInvWeight_pow (norm_pos_of_mem_puncturedPolydisc hz hj)
      ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁) N)
  · rw [mem_boundaryIndices_iff] at hj
    exact logLogInvWeight_pow_le_logInvWeight_pow (norm_pos_of_mem_puncturedPolydisc hz hj)
      ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁) N

/-! ### 3. Filtered Log-Log Growth Algebra & Subalgebras -/

/-- A function `f : (Fin d → ℂ) → ℂ` has **log-log growth of order `N`** on
`PuncturedPolydisc d r ρ` if `‖f(z)‖ ≤ C * Λ_{d,r,N}(z)` for some `C ≥ 0`
(Burgos Gil–Kramer–Kühn §7.1, Definition 7.1, `def:burgos-has-log-log-growth`). -/
public def HasLogLogGrowth (d r : ℕ) (ρ : ℝ) (N : ℕ) (f : (Fin d → ℂ) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ PuncturedPolydisc d r ρ, ‖f z‖ ≤ C * multiLogLogWeight d r N z

/-- A function `f : (Fin d → ℂ) → ℂ` has **moderate logarithmic growth of order `M`** on
`PuncturedPolydisc d r ρ` if `‖f(z)‖ ≤ C * L_{d,r,M}(z)` for some `C ≥ 0`
(`def:burgos-has-log-log-growth`). -/
public def HasLogGrowth (d r : ℕ) (ρ : ℝ) (M : ℕ) (f : (Fin d → ℂ) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ PuncturedPolydisc d r ρ, ‖f z‖ ≤ C * multiLogWeight d r M z

/-- Order-zero characterization: `HasLogLogGrowth` at `N = 0` iff uniformly bounded
(`prop:burgos-bounded-characterization`). -/
public theorem hasLogLogGrowth_zero_iff_bounded (d r : ℕ) (ρ : ℝ) (f : (Fin d → ℂ) → ℂ) :
    HasLogLogGrowth d r ρ 0 f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ PuncturedPolydisc d r ρ, ‖f z‖ ≤ C := by
  simp [HasLogLogGrowth]

/-- Order-zero characterization for `HasLogGrowth`. -/
public theorem hasLogGrowth_zero_iff_bounded (d r : ℕ) (ρ : ℝ) (f : (Fin d → ℂ) → ℂ) :
    HasLogGrowth d r ρ 0 f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ PuncturedPolydisc d r ρ, ‖f z‖ ≤ C := by
  simp [HasLogGrowth]

/-- Filtration monotonicity `N₁ ≤ N₂` for `HasLogLogGrowth` when `ρ ≤ r_ll`
(`prop:burgos-bounded-characterization`). -/
public theorem HasLogLogGrowth.mono_order {d r N₁ N₂ : ℕ} {ρ : ℝ} {f : (Fin d → ℂ) → ℂ}
    (hN : N₁ ≤ N₂) (hρ₁ : ρ ≤ llThreshold) (hf : HasLogLogGrowth d r ρ N₁ f) :
    HasLogLogGrowth d r ρ N₂ f := by
  rcases hf with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun z hz ↦
    (hbound z hz).trans (mul_le_mul_of_nonneg_left (multiLogLogWeight_mono_order hN hρ₁ hz) hC)⟩

/-- Filtration monotonicity `M₁ ≤ M₂` for `HasLogGrowth` when `ρ ≤ r_ll`. -/
public theorem HasLogGrowth.mono_order {d r M₁ M₂ : ℕ} {ρ : ℝ} {f : (Fin d → ℂ) → ℂ}
    (hM : M₁ ≤ M₂) (hρ₁ : ρ ≤ llThreshold) (hf : HasLogGrowth d r ρ M₁ f) :
    HasLogGrowth d r ρ M₂ f := by
  rcases hf with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun z hz ↦
    (hbound z hz).trans (mul_le_mul_of_nonneg_left (multiLogWeight_mono_order hM hρ₁ hz) hC)⟩

/-- Zero function has log-log growth of every order `N` (`thm:burgos-filtered-algebra-closure`). -/
public theorem hasLogLogGrowth_zero (d r : ℕ) (ρ : ℝ) (N : ℕ) : HasLogLogGrowth d r ρ N 0 :=
  ⟨0, le_rfl, fun _ _ ↦ by simp⟩

/-- Every constant function `z ↦ c` has order-zero log-log growth unconditionally in `ρ`. -/
public theorem hasLogLogGrowth_const_zero (d r : ℕ) (ρ : ℝ) (c : ℂ) :
    HasLogLogGrowth d r ρ 0 (fun _ ↦ c) :=
  (hasLogLogGrowth_zero_iff_bounded d r ρ _).mpr ⟨‖c‖, norm_nonneg c, fun _ _ ↦ le_rfl⟩

/-- Constant function `1` has order-zero log-log growth unconditionally in `ρ`. -/
public theorem hasLogLogGrowth_one_zero (d r : ℕ) (ρ : ℝ) : HasLogLogGrowth d r ρ 0 1 :=
  (hasLogLogGrowth_zero_iff_bounded d r ρ 1).mpr ⟨1, zero_le_one, fun _ _ ↦ by simp⟩

/-- Constant function `1` has log-log growth of every order `N` when `ρ ≤ r_ll`
(`thm:burgos-filtered-algebra-closure`). -/
public theorem hasLogLogGrowth_one (d r : ℕ) {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold) (N : ℕ) :
    HasLogLogGrowth d r ρ N 1 :=
  (hasLogLogGrowth_one_zero d r ρ).mono_order (Nat.zero_le N) hρ₁

/-- Negation stability of `HasLogLogGrowth` (`thm:burgos-filtered-algebra-closure`). -/
public theorem HasLogLogGrowth.neg {d r N : ℕ} {ρ : ℝ} {f : (Fin d → ℂ) → ℂ}
    (hf : HasLogLogGrowth d r ρ N f) : HasLogLogGrowth d r ρ N (-f) := by
  rcases hf with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun z hz ↦ by simpa using hbound z hz⟩

/-- Complex scalar multiplication stability of `HasLogLogGrowth`
(`thm:burgos-filtered-algebra-closure`). -/
public theorem HasLogLogGrowth.smul {d r N : ℕ} {ρ : ℝ} {f : (Fin d → ℂ) → ℂ}
    (c : ℂ) (hf : HasLogLogGrowth d r ρ N f) : HasLogLogGrowth d r ρ N (c • f) := by
  rcases hf with ⟨C, hC, hbound⟩
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun z hz ↦ ?_⟩
  calc
    ‖(c • f) z‖ = ‖c‖ * ‖f z‖ := by simp [Pi.smul_apply]
    _ ≤ ‖c‖ * (C * multiLogLogWeight d r N z) :=
      mul_le_mul_of_nonneg_left (hbound z hz) (norm_nonneg c)
    _ = (‖c‖ * C) * multiLogLogWeight d r N z := by ring

/-- Pointwise complex conjugation stability of `HasLogLogGrowth`
(`thm:burgos-filtered-algebra-closure`). -/
public theorem HasLogLogGrowth.conj {d r N : ℕ} {ρ : ℝ} {f : (Fin d → ℂ) → ℂ}
    (hf : HasLogLogGrowth d r ρ N f) :
    HasLogLogGrowth d r ρ N (fun z ↦ starRingEnd ℂ (f z)) := by
  rcases hf with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  rw [RCLike.norm_conj]
  exact hbound z hz

/-- Same-order additive closure of `HasLogLogGrowth` (unconditional in `ρ`). -/
public theorem HasLogLogGrowth.add_same {d r N : ℕ} {ρ : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (hf : HasLogLogGrowth d r ρ N f) (hg : HasLogLogGrowth d r ρ N g) :
    HasLogLogGrowth d r ρ N (f + g) := by
  rcases hf with ⟨C₁, hC₁, hb₁⟩
  rcases hg with ⟨C₂, hC₂, hb₂⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun z hz ↦ ?_⟩
  calc
    ‖(f + g) z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le (f z) (g z)
    _ ≤ C₁ * multiLogLogWeight d r N z + C₂ * multiLogLogWeight d r N z :=
      add_le_add (hb₁ z hz) (hb₂ z hz)
    _ = (C₁ + C₂) * multiLogLogWeight d r N z := by ring

/-- Filtered additive closure at order `max N₁ N₂` (`thm:burgos-filtered-algebra-closure`). -/
public theorem HasLogLogGrowth.add {d r N₁ N₂ : ℕ} {ρ : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (hρ₁ : ρ ≤ llThreshold)
    (hf : HasLogLogGrowth d r ρ N₁ f) (hg : HasLogLogGrowth d r ρ N₂ g) :
    HasLogLogGrowth d r ρ (max N₁ N₂) (f + g) :=
  (hf.mono_order (le_max_left N₁ N₂) hρ₁).add_same (hg.mono_order (le_max_right N₁ N₂) hρ₁)

/-- Filtered subtractive closure at order `max N₁ N₂`. -/
public theorem HasLogLogGrowth.sub {d r N₁ N₂ : ℕ} {ρ : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (hρ₁ : ρ ≤ llThreshold)
    (hf : HasLogLogGrowth d r ρ N₁ f) (hg : HasLogLogGrowth d r ρ N₂ g) :
    HasLogLogGrowth d r ρ (max N₁ N₂) (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hρ₁ hg.neg

/-- **Filtered Multiplicative Closure** (`thm:burgos-filtered-algebra-closure`):
`HasLogLogGrowth ... N₁ f → HasLogLogGrowth ... N₂ g → HasLogLogGrowth ... (N₁ + N₂) (f * g)`. -/
public theorem HasLogLogGrowth.mul {d r N₁ N₂ : ℕ} {ρ : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (hf : HasLogLogGrowth d r ρ N₁ f) (hg : HasLogLogGrowth d r ρ N₂ g) :
    HasLogLogGrowth d r ρ (N₁ + N₂) (f * g) := by
  rcases hf with ⟨C₁, hC₁, hb₁⟩
  rcases hg with ⟨C₂, hC₂, hb₂⟩
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun z hz ↦ ?_⟩
  have h1 : 0 ≤ C₁ * multiLogLogWeight d r N₁ z := (norm_nonneg (f z)).trans (hb₁ z hz)
  calc
    ‖(f * g) z‖ = ‖f z‖ * ‖g z‖ := by simp [Pi.mul_apply]
    _ ≤ (C₁ * multiLogLogWeight d r N₁ z) * (C₂ * multiLogLogWeight d r N₂ z) :=
      mul_le_mul (hb₁ z hz) (hb₂ z hz) (norm_nonneg (g z)) h1
    _ = (C₁ * C₂) * multiLogLogWeight d r (N₁ + N₂) z := by
      rw [multiLogLogWeight_add]
      ring

/-- Filtered power closure: `f ^ k` has log-log growth of order `k * N`. -/
public theorem HasLogLogGrowth.pow {d r N : ℕ} {ρ : ℝ} {f : (Fin d → ℂ) → ℂ}
    (hf : HasLogLogGrowth d r ρ N f) (k : ℕ) : HasLogLogGrowth d r ρ (k * N) (f ^ k) := by
  induction k with
  | zero => simpa using hasLogLogGrowth_one_zero d r ρ
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hf

/-- **Log-Log to Moderate Log Inclusion** (`thm:burgos-filtered-algebra-closure`):
`HasLogLogGrowth d r ρ N f → HasLogGrowth d r ρ N f` when `ρ ≤ r_ll`. -/
public theorem HasLogLogGrowth.to_hasLogGrowth {d r N : ℕ} {ρ : ℝ} {f : (Fin d → ℂ) → ℂ}
    (hρ₁ : ρ ≤ llThreshold) (hf : HasLogLogGrowth d r ρ N f) : HasLogGrowth d r ρ N f := by
  rcases hf with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun z hz ↦ (hbound z hz).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (multiLogLogWeight_le_multiLogWeight hρ₁ hz N) hC

/-- Zero function has moderate logarithmic growth of every order `M`. -/
public theorem hasLogGrowth_zero (d r : ℕ) (ρ : ℝ) (M : ℕ) : HasLogGrowth d r ρ M 0 :=
  ⟨0, le_rfl, fun _ _ ↦ by simp⟩

/-- Constant function `z ↦ c` has order-zero moderate logarithmic growth unconditionally. -/
public theorem hasLogGrowth_const_zero (d r : ℕ) (ρ : ℝ) (c : ℂ) :
    HasLogGrowth d r ρ 0 (fun _ ↦ c) :=
  (hasLogGrowth_zero_iff_bounded d r ρ _).mpr ⟨‖c‖, norm_nonneg c, fun _ _ ↦ le_rfl⟩

/-- Filtered additive closure of `HasLogGrowth` at order `max M₁ M₂` when `ρ ≤ r_ll`. -/
public theorem HasLogGrowth.add {d r M₁ M₂ : ℕ} {ρ : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (hρ₁ : ρ ≤ llThreshold)
    (hf : HasLogGrowth d r ρ M₁ f) (hg : HasLogGrowth d r ρ M₂ g) :
    HasLogGrowth d r ρ (max M₁ M₂) (f + g) := by
  rcases hf.mono_order (le_max_left M₁ M₂) hρ₁ with ⟨C₁, hC₁, hb₁⟩
  rcases hg.mono_order (le_max_right M₁ M₂) hρ₁ with ⟨C₂, hC₂, hb₂⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun z hz ↦ ?_⟩
  calc
    ‖(f + g) z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le (f z) (g z)
    _ ≤ C₁ * multiLogWeight d r (max M₁ M₂) z + C₂ * multiLogWeight d r (max M₁ M₂) z :=
      add_le_add (hb₁ z hz) (hb₂ z hz)
    _ = (C₁ + C₂) * multiLogWeight d r (max M₁ M₂) z := by ring

/-- Filtered multiplicative closure of `HasLogGrowth` at order `M₁ + M₂`. -/
public theorem HasLogGrowth.mul {d r M₁ M₂ : ℕ} {ρ : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (hf : HasLogGrowth d r ρ M₁ f) (hg : HasLogGrowth d r ρ M₂ g) :
    HasLogGrowth d r ρ (M₁ + M₂) (f * g) := by
  rcases hf with ⟨C₁, hC₁, hb₁⟩
  rcases hg with ⟨C₂, hC₂, hb₂⟩
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun z hz ↦ ?_⟩
  have h1 : 0 ≤ C₁ * multiLogWeight d r M₁ z := (norm_nonneg (f z)).trans (hb₁ z hz)
  calc
    ‖(f * g) z‖ = ‖f z‖ * ‖g z‖ := by simp [Pi.mul_apply]
    _ ≤ (C₁ * multiLogWeight d r M₁ z) * (C₂ * multiLogWeight d r M₂ z) :=
      mul_le_mul (hb₁ z hz) (hb₂ z hz) (norm_nonneg (g z)) h1
    _ = (C₁ * C₂) * multiLogWeight d r (M₁ + M₂) z := by
      rw [multiLogWeight_add]
      ring

/-- Concrete element structure packaging `val` with existential log-log growth order
(`def:burgos-log-log-function-elem`). -/
public structure LogLogFunctionElem (d r : ℕ) (ρ : ℝ) where
  /-- Underlying complex-valued function on `Fin d → ℂ`. -/
  val : (Fin d → ℂ) → ℂ
  /-- Existence of a finite log-log growth order on `PuncturedPolydisc d r ρ`. -/
  exists_hasLogLogGrowth : ∃ N : ℕ, HasLogLogGrowth d r ρ N val

/-- Extensionality for `LogLogFunctionElem`. -/
public theorem LogLogFunctionElem.ext {d r : ℕ} {ρ : ℝ}
    {f g : LogLogFunctionElem d r ρ} (h : f.val = g.val) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Zero element of `LogLogFunctionElem d r ρ`. -/
public instance instZeroLogLogFunctionElem (d r : ℕ) (ρ : ℝ) :
    Zero (LogLogFunctionElem d r ρ) := ⟨⟨0, ⟨0, hasLogLogGrowth_zero d r ρ 0⟩⟩⟩

/-- Multiplicative identity element of `LogLogFunctionElem d r ρ`. -/
public instance instOneLogLogFunctionElem (d r : ℕ) (ρ : ℝ) :
    One (LogLogFunctionElem d r ρ) := ⟨⟨1, ⟨0, hasLogLogGrowth_one_zero d r ρ⟩⟩⟩

/-- Negation on `LogLogFunctionElem d r ρ`. -/
public instance instNegLogLogFunctionElem (d r : ℕ) (ρ : ℝ) :
    Neg (LogLogFunctionElem d r ρ) :=
  ⟨fun f ↦ ⟨-f.val, let ⟨N, hN⟩ := f.exists_hasLogLogGrowth
    ⟨N, hN.neg⟩⟩⟩

/-- Multiplication on `LogLogFunctionElem d r ρ` via filtered order addition `N₁ + N₂`. -/
public instance instMulLogLogFunctionElem (d r : ℕ) (ρ : ℝ) :
    Mul (LogLogFunctionElem d r ρ) :=
  ⟨fun f g ↦ ⟨f.val * g.val,
    let ⟨N₁, hN₁⟩ := f.exists_hasLogLogGrowth
    let ⟨N₂, hN₂⟩ := g.exists_hasLogLogGrowth
    ⟨N₁ + N₂, hN₁.mul hN₂⟩⟩⟩

/-- Complex scalar multiplication on `LogLogFunctionElem d r ρ`. -/
public instance instSMulComplexLogLogFunctionElem (d r : ℕ) (ρ : ℝ) :
    SMul ℂ (LogLogFunctionElem d r ρ) :=
  ⟨fun c f ↦ ⟨c • f.val, let ⟨N, hN⟩ := f.exists_hasLogLogGrowth
    ⟨N, hN.smul c⟩⟩⟩

/-- Complex conjugation (`Star`) on `LogLogFunctionElem d r ρ`. -/
public instance instStarLogLogFunctionElem (d r : ℕ) (ρ : ℝ) :
    Star (LogLogFunctionElem d r ρ) :=
  ⟨fun f ↦ ⟨fun z ↦ starRingEnd ℂ (f.val z),
    let ⟨N, hN⟩ := f.exists_hasLogLogGrowth
    ⟨N, hN.conj⟩⟩⟩

@[scoped simp]
public theorem LogLogFunctionElem.val_zero (d r : ℕ) (ρ : ℝ) :
    (0 : LogLogFunctionElem d r ρ).val = 0 := rfl

@[scoped simp]
public theorem LogLogFunctionElem.val_one (d r : ℕ) (ρ : ℝ) :
    (1 : LogLogFunctionElem d r ρ).val = 1 := rfl

@[scoped simp]
public theorem LogLogFunctionElem.val_mul {d r : ℕ} {ρ : ℝ}
    (f g : LogLogFunctionElem d r ρ) : (f * g).val = f.val * g.val := rfl

/-- Unital commutative `ℂ`-subalgebra `𝒪_ll(d, r, ρ)` of log-log growth functions
(`def:burgos-log-log-function-elem`). -/
public def logLogSubalgebra (d r : ℕ) {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold) :
    Subalgebra ℂ ((Fin d → ℂ) → ℂ) where
  carrier := {f | ∃ N : ℕ, HasLogLogGrowth d r ρ N f}
  mul_mem' := fun ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ ↦ ⟨N₁ + N₂, hN₁.mul hN₂⟩
  one_mem' := ⟨0, hasLogLogGrowth_one_zero d r ρ⟩
  add_mem' := fun ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ ↦ ⟨max N₁ N₂, hN₁.add hρ₁ hN₂⟩
  zero_mem' := ⟨0, hasLogLogGrowth_zero d r ρ 0⟩
  algebraMap_mem' c := ⟨0, hasLogLogGrowth_const_zero d r ρ c⟩

/-- Unital commutative `ℂ`-subalgebra `𝒪_log(d, r, ρ)` of moderate logarithmic growth functions
(`def:burgos-log-log-function-elem`). -/
public def logSubalgebra (d r : ℕ) {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold) :
    Subalgebra ℂ ((Fin d → ℂ) → ℂ) where
  carrier := {f | ∃ M : ℕ, HasLogGrowth d r ρ M f}
  mul_mem' := fun ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ ↦ ⟨M₁ + M₂, hM₁.mul hM₂⟩
  one_mem' := ⟨0, hasLogGrowth_const_zero d r ρ 1⟩
  add_mem' := fun ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ ↦ ⟨max M₁ M₂, hM₁.add hρ₁ hM₂⟩
  zero_mem' := ⟨0, hasLogGrowth_zero d r ρ 0⟩
  algebraMap_mem' c := ⟨0, hasLogGrowth_const_zero d r ρ c⟩

@[scoped simp]
public theorem mem_logLogSubalgebra_iff {d r : ℕ} {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold)
    {f : (Fin d → ℂ) → ℂ} :
    f ∈ logLogSubalgebra d r hρ₁ ↔ ∃ N : ℕ, HasLogLogGrowth d r ρ N f := Iff.rfl

@[scoped simp]
public theorem mem_logSubalgebra_iff {d r : ℕ} {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold)
    {f : (Fin d → ℂ) → ℂ} :
    f ∈ logSubalgebra d r hρ₁ ↔ ∃ M : ℕ, HasLogGrowth d r ρ M f := Iff.rfl

/-- Subalgebra inclusion `𝒪_ll(d, r, ρ) ≤ 𝒪_log(d, r, ρ)` (`cor:burgos-subalgebra-inclusion`). -/
public theorem logLogSubalgebra_le_logSubalgebra (d r : ℕ) {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold) :
    logLogSubalgebra d r hρ₁ ≤ logSubalgebra d r hρ₁ := by
  rintro f ⟨N, hN⟩
  exact ⟨N, hN.to_hasLogGrowth hρ₁⟩

/-! ### 4. Differential Pre-Log-Log Radial Profiles and Leibniz Stability -/

/-- A function `u : ℝ → ℝ` is a **pre-log-log radial profile of bidegree `(N, N')`** on `(0, ρ]`
if `|u(t)| ≤ C * ℓ₂(t)^N` and `u` has derivative `u'` at every `t ∈ (0, ρ]` satisfying
`|u'| ≤ C' * ℓ₂(t)^{N'} / (t * ℓ₁(t))` (`def:burgos-pre-log-log-radial`). -/
public def IsPreLogLogRadialProfile (ρ : ℝ) (N N' : ℕ) (u : ℝ → ℝ) : Prop :=
  ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧
    ∀ t ∈ Set.Ioc 0 ρ,
      |u t| ≤ C * logLogInvWeight t ^ N ∧
      ∃ u' : ℝ, HasDerivAt u u' t ∧
        |u'| ≤ C' * logLogInvWeight t ^ N' / (t * logInvWeight t)

/-- Bidegree monotonicity of `IsPreLogLogRadialProfile` when `ρ ≤ r_ll`. -/
public theorem IsPreLogLogRadialProfile.mono {ρ : ℝ} {N₁ N₁' N₂ N₂' : ℕ} {u : ℝ → ℝ}
    (hN : N₁ ≤ N₂) (hN' : N₁' ≤ N₂') (hρ₁ : ρ ≤ llThreshold)
    (hu : IsPreLogLogRadialProfile ρ N₁ N₁' u) :
    IsPreLogLogRadialProfile ρ N₂ N₂' u := by
  rcases hu with ⟨C, C', hC, hC', hbound⟩
  refine ⟨C, C', hC, hC', fun t ht ↦ ?_⟩
  rcases hbound t ht with ⟨hval, u', hderiv, hdu⟩
  have ht₁ : t ≤ llThreshold := ht.2.trans hρ₁
  have hdenom : 0 < t * logInvWeight t := mul_pos ht.1 (logInvWeight_pos ht.1 ht₁)
  refine ⟨hval.trans (mul_le_mul_of_nonneg_left (logLogInvWeight_pow_mono ht.1 ht₁ hN) hC),
    u', hderiv, hdu.trans ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (logLogInvWeight_pow_mono ht.1 ht₁ hN') hC') hdenom.le

/-- Real scalar multiplication closure (`thm:burgos-pre-log-log-leibniz`). -/
public theorem IsPreLogLogRadialProfile.smul {ρ : ℝ} {N N' : ℕ} {u : ℝ → ℝ}
    (c : ℝ) (hu : IsPreLogLogRadialProfile ρ N N' u) :
    IsPreLogLogRadialProfile ρ N N' (fun t ↦ c * u t) := by
  rcases hu with ⟨C, C', hC, hC', hbound⟩
  refine ⟨|c| * C, |c| * C', mul_nonneg (abs_nonneg c) hC, mul_nonneg (abs_nonneg c) hC',
    fun t ht ↦ ?_⟩
  rcases hbound t ht with ⟨hval, u', hderiv, hdu⟩
  refine ⟨?_, c * u', hderiv.const_mul c, ?_⟩
  · calc
      |c * u t| = |c| * |u t| := abs_mul c (u t)
      _ ≤ |c| * (C * logLogInvWeight t ^ N) := mul_le_mul_of_nonneg_left hval (abs_nonneg c)
      _ = (|c| * C) * logLogInvWeight t ^ N := by ring
  · calc
      |c * u'| = |c| * |u'| := abs_mul c u'
      _ ≤ |c| * (C' * logLogInvWeight t ^ N' / (t * logInvWeight t)) :=
        mul_le_mul_of_nonneg_left hdu (abs_nonneg c)
      _ = (|c| * C') * logLogInvWeight t ^ N' / (t * logInvWeight t) := by ring

/-- Additive closure at bidegree `(max N₁ N₂, max N₁' N₂')` (`thm:burgos-pre-log-log-leibniz`). -/
public theorem IsPreLogLogRadialProfile.add {ρ : ℝ} {N₁ N₁' N₂ N₂' : ℕ} {u v : ℝ → ℝ}
    (hρ₁ : ρ ≤ llThreshold)
    (hu : IsPreLogLogRadialProfile ρ N₁ N₁' u) (hv : IsPreLogLogRadialProfile ρ N₂ N₂' v) :
    IsPreLogLogRadialProfile ρ (max N₁ N₂) (max N₁' N₂') (fun t ↦ u t + v t) := by
  rcases hu.mono (le_max_left N₁ N₂) (le_max_left N₁' N₂') hρ₁ with ⟨C₁, C₁', hC₁, hC₁', hb₁⟩
  rcases hv.mono (le_max_right N₁ N₂) (le_max_right N₁' N₂') hρ₁ with ⟨C₂, C₂', hC₂, hC₂', hb₂⟩
  refine ⟨C₁ + C₂, C₁' + C₂', add_nonneg hC₁ hC₂, add_nonneg hC₁' hC₂', fun t ht ↦ ?_⟩
  rcases hb₁ t ht with ⟨hu_val, u', hu_der, hu_d⟩
  rcases hb₂ t ht with ⟨hv_val, v', hv_der, hv_d⟩
  refine ⟨?_, u' + v', hu_der.add hv_der, ?_⟩
  · calc
      |u t + v t| ≤ |u t| + |v t| := abs_add_le (u t) (v t)
      _ ≤ C₁ * logLogInvWeight t ^ max N₁ N₂ + C₂ * logLogInvWeight t ^ max N₁ N₂ :=
        add_le_add hu_val hv_val
      _ = (C₁ + C₂) * logLogInvWeight t ^ max N₁ N₂ := by ring
  · calc
      |u' + v'| ≤ |u'| + |v'| := abs_add_le u' v'
      _ ≤ C₁' * logLogInvWeight t ^ max N₁' N₂' / (t * logInvWeight t) +
            C₂' * logLogInvWeight t ^ max N₁' N₂' / (t * logInvWeight t) :=
        add_le_add hu_d hv_d
      _ = (C₁' + C₂') * logLogInvWeight t ^ max N₁' N₂' / (t * logInvWeight t) := by ring

/-- **Leibniz Product Closure** (`thm:burgos-pre-log-log-leibniz`):
`u * v` has bidegree `(N₁ + N₂, max (N₁' + N₂) (N₁ + N₂'))` when `ρ ≤ r_ll`. -/
public theorem IsPreLogLogRadialProfile.mul {ρ : ℝ} {N₁ N₁' N₂ N₂' : ℕ} {u v : ℝ → ℝ}
    (hρ₁ : ρ ≤ llThreshold)
    (hu : IsPreLogLogRadialProfile ρ N₁ N₁' u) (hv : IsPreLogLogRadialProfile ρ N₂ N₂' v) :
    IsPreLogLogRadialProfile ρ (N₁ + N₂) (max (N₁' + N₂) (N₁ + N₂')) (fun t ↦ u t * v t) := by
  rcases hu with ⟨C₁, C₁', hC₁, hC₁', hb₁⟩
  rcases hv with ⟨C₂, C₂', hC₂, hC₂', hb₂⟩
  refine ⟨C₁ * C₂, C₁' * C₂ + C₁ * C₂', mul_nonneg hC₁ hC₂,
    add_nonneg (mul_nonneg hC₁' hC₂) (mul_nonneg hC₁ hC₂'), fun t ht ↦ ?_⟩
  rcases hb₁ t ht with ⟨hu_val, u', hu_der, hu_d⟩
  rcases hb₂ t ht with ⟨hv_val, v', hv_der, hv_d⟩
  have ht₁ : t ≤ llThreshold := ht.2.trans hρ₁
  have hdenom : 0 < t * logInvWeight t := mul_pos ht.1 (logInvWeight_pos ht.1 ht₁)
  refine ⟨?_, u' * v t + u t * v', hu_der.mul hv_der, ?_⟩
  · have h1 : 0 ≤ C₁ * logLogInvWeight t ^ N₁ := (abs_nonneg (u t)).trans hu_val
    calc
      |u t * v t| = |u t| * |v t| := abs_mul (u t) (v t)
      _ ≤ (C₁ * logLogInvWeight t ^ N₁) * (C₂ * logLogInvWeight t ^ N₂) :=
        mul_le_mul hu_val hv_val (abs_nonneg (v t)) h1
      _ = (C₁ * C₂) * logLogInvWeight t ^ (N₁ + N₂) := by
        rw [pow_add]
        ring
  · set K := max (N₁' + N₂) (N₁ + N₂')
    have hK₁ := logLogInvWeight_pow_mono ht.1 ht₁ (le_max_left (N₁' + N₂) (N₁ + N₂'))
    have hK₂ := logLogInvWeight_pow_mono ht.1 ht₁ (le_max_right (N₁' + N₂) (N₁ + N₂'))
    have hterm₁ : |u' * v t| ≤ (C₁' * C₂) * logLogInvWeight t ^ K / (t * logInvWeight t) := by
      have hd₁_nn : 0 ≤ C₁' * logLogInvWeight t ^ N₁' / (t * logInvWeight t) :=
        (abs_nonneg u').trans hu_d
      calc
        |u' * v t| = |u'| * |v t| := abs_mul u' (v t)
        _ ≤ (C₁' * logLogInvWeight t ^ N₁' / (t * logInvWeight t)) *
              (C₂ * logLogInvWeight t ^ N₂) :=
          mul_le_mul hu_d hv_val (abs_nonneg (v t)) hd₁_nn
        _ = (C₁' * C₂) * logLogInvWeight t ^ (N₁' + N₂) / (t * logInvWeight t) := by
          rw [pow_add]
          ring
        _ ≤ (C₁' * C₂) * logLogInvWeight t ^ K / (t * logInvWeight t) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK₁ (mul_nonneg hC₁' hC₂)) hdenom.le
    have hterm₂ : |u t * v'| ≤ (C₁ * C₂') * logLogInvWeight t ^ K / (t * logInvWeight t) := by
      have hv₁_nn : 0 ≤ C₁ * logLogInvWeight t ^ N₁ := (abs_nonneg (u t)).trans hu_val
      calc
        |u t * v'| = |u t| * |v'| := abs_mul (u t) v'
        _ ≤ (C₁ * logLogInvWeight t ^ N₁) *
              (C₂' * logLogInvWeight t ^ N₂' / (t * logInvWeight t)) :=
          mul_le_mul hu_val hv_d (abs_nonneg v') hv₁_nn
        _ = (C₁ * C₂') * logLogInvWeight t ^ (N₁ + N₂') / (t * logInvWeight t) := by
          rw [pow_add]
          ring
        _ ≤ (C₁ * C₂') * logLogInvWeight t ^ K / (t * logInvWeight t) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK₂ (mul_nonneg hC₁ hC₂')) hdenom.le
    calc
      |u' * v t + u t * v'| ≤ |u' * v t| + |u t * v'| := abs_add_le (u' * v t) (u t * v')
      _ ≤ (C₁' * C₂) * logLogInvWeight t ^ K / (t * logInvWeight t) +
            (C₁ * C₂') * logLogInvWeight t ^ K / (t * logInvWeight t) :=
        add_le_add hterm₁ hterm₂
      _ = (C₁' * C₂ + C₁ * C₂') * logLogInvWeight t ^ K / (t * logInvWeight t) := by ring

/-- Constant radial profiles `t ↦ c` satisfy `IsPreLogLogRadialProfile ρ 0 0`. -/
public theorem isPreLogLogRadialProfile_const (ρ c : ℝ) :
    IsPreLogLogRadialProfile ρ 0 0 (fun _ ↦ c) :=
  ⟨|c|, 0, abs_nonneg c, le_rfl, fun t _ ↦ ⟨by simp, 0, hasDerivAt_const t c, by simp⟩⟩

/-- Producer 1 (`prop:burgos-pre-log-log-witnesses`): smooth monomials `t ↦ t^k` have
bidegree `(0, 0)` on `(0, ρ]` (`0 < ρ ≤ r_ll`). -/
public theorem isPreLogLogRadialProfile_pow_id {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ llThreshold) (k : ℕ) :
    IsPreLogLogRadialProfile ρ 0 0 (fun t ↦ t ^ k) := by
  cases k with
  | zero => simpa using isPreLogLogRadialProfile_const ρ 1
  | succ m =>
    refine ⟨ρ ^ (m + 1), ((m + 1 : ℕ) : ℝ) * ρ ^ m,
      pow_nonneg hρ₀.le (m + 1), by positivity, fun t ht ↦ ?_⟩
    have ht₁ : t ≤ llThreshold := ht.2.trans hρ₁
    have hdenom : 0 < t * logInvWeight t := mul_pos ht.1 (logInvWeight_pos ht.1 ht₁)
    have hderiv_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * t ^ m :=
      mul_nonneg (Nat.cast_nonneg (m + 1)) (pow_nonneg ht.1.le m)
    refine ⟨?_, ((m + 1 : ℕ) : ℝ) * t ^ m, ?_, ?_⟩
    · rw [pow_zero, mul_one, abs_of_nonneg (pow_nonneg ht.1.le (m + 1))]
      exact pow_le_pow_left₀ ht.1.le ht.2 (m + 1)
    · simpa using hasDerivAt_pow (m + 1) t
    · rw [pow_zero, mul_one, abs_of_nonneg hderiv_nn, le_div_iff₀ hdenom]
      calc
        ((m + 1 : ℕ) : ℝ) * t ^ m * (t * logInvWeight t)
          ≤ ((m + 1 : ℕ) : ℝ) * t ^ m * 1 :=
            mul_le_mul_of_nonneg_left (mul_logInvWeight_le_one ht.1) hderiv_nn
        _ = ((m + 1 : ℕ) : ℝ) * t ^ m := mul_one _
        _ ≤ ((m + 1 : ℕ) : ℝ) * ρ ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 m) (Nat.cast_nonneg (m + 1))

/-- Producer 2 (`prop:burgos-pre-log-log-witnesses`): `t ↦ ℓ₂(t)^N` has bidegree `(N, N - 1)`. -/
public theorem isPreLogLogRadialProfile_logLogInvWeight_pow {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold)
    (N : ℕ) : IsPreLogLogRadialProfile ρ N (N - 1) (fun t ↦ logLogInvWeight t ^ N) := by
  refine ⟨1, (N : ℝ), zero_le_one, Nat.cast_nonneg N, fun t ht ↦ ?_⟩
  have ht₁ : t ≤ llThreshold := ht.2.trans hρ₁
  have hdenom : 0 < t * logInvWeight t := mul_pos ht.1 (logInvWeight_pos ht.1 ht₁)
  have hll_nn : 0 ≤ logLogInvWeight t := logLogInvWeight_nonneg ht.1 ht₁
  refine ⟨?_, -(N : ℝ) * logLogInvWeight t ^ (N - 1) / (t * logInvWeight t),
    hasDerivAt_logLogInvWeight_pow ht.1 (ht₁.trans_lt llThreshold_lt_one) N, ?_⟩
  · rw [one_mul, abs_of_nonneg (pow_nonneg hll_nn N)]
  · have hnum_nn : 0 ≤ (N : ℝ) * logLogInvWeight t ^ (N - 1) :=
      mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hll_nn (N - 1))
    have heq :
        -(N : ℝ) * logLogInvWeight t ^ (N - 1) / (t * logInvWeight t) =
          -((N : ℝ) * logLogInvWeight t ^ (N - 1) / (t * logInvWeight t)) := by ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hnum_nn hdenom.le)]

/-- Producer 3 (`prop:burgos-pre-log-log-witnesses`): Poincaré hyperbolic metric factor
`t ↦ (ℓ₁(t))⁻¹` has bidegree `(0, 0)` on `(0, ρ]` (`ρ ≤ r_ll`). -/
public theorem isPreLogLogRadialProfile_inv_logInvWeight {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold) :
    IsPreLogLogRadialProfile ρ 0 0 (fun t ↦ (logInvWeight t)⁻¹) := by
  refine ⟨1, 1, zero_le_one, zero_le_one, fun t ht ↦ ?_⟩
  have ht₁ : t ≤ llThreshold := ht.2.trans hρ₁
  have hl1 : 1 < logInvWeight t := one_lt_logInvWeight ht.1 ht₁
  have hlpos : 0 < logInvWeight t := zero_lt_one.trans hl1
  have hinv_le : (logInvWeight t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1.le
  refine ⟨?_, -(-t⁻¹) / logInvWeight t ^ 2,
    (hasDerivAt_logInvWeight ht.1.ne').inv hlpos.ne', ?_⟩
  · rw [pow_zero, mul_one, abs_of_nonneg (inv_nonneg.mpr hlpos.le)]
    exact hinv_le
  · rw [pow_zero, mul_one]
    have hval : -(-t⁻¹) / logInvWeight t ^ 2 = (logInvWeight t)⁻¹ / (t * logInvWeight t) := by
      field_simp [ht.1.ne', hlpos.ne']
    have hdenom : 0 < t * logInvWeight t := mul_pos ht.1 hlpos
    rw [hval, abs_of_nonneg (div_nonneg (inv_nonneg.mpr hlpos.le) hdenom.le)]
    exact div_le_div_of_nonneg_right hinv_le hdenom.le

/-- Single-branch coordinate pullback of a pre-log-log radial profile (`j.1 < r`)
(`prop:burgos-radial-multi-branch-pullback`). -/
public theorem hasLogLogGrowth_of_isPreLogLogRadialProfile {d r N N' : ℕ} {ρ : ℝ}
    (hρ₁ : ρ ≤ llThreshold) {j : Fin d} (hj : j.1 < r) {u : ℝ → ℝ}
    (hu : IsPreLogLogRadialProfile ρ N N' u) :
    HasLogLogGrowth d r ρ N (fun z ↦ (u ‖z j‖ : ℂ)) := by
  rcases hu with ⟨C, _, hC, _, hbound⟩
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hmem : ‖z j‖ ∈ Set.Ioc 0 ρ :=
    ⟨norm_pos_of_mem_puncturedPolydisc hz hj, norm_le_of_mem_puncturedPolydisc hz j⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact ((hbound ‖z j‖ hmem).1).trans
    (mul_le_mul_of_nonneg_left (logLogInvWeight_pow_le_multiLogLogWeight hρ₁ hz hj N) hC)

/-- Multi-branch radial product `z ↦ ∏_{j ∈ B_{d,r}} u_j(‖z_j‖)` has log-log growth of order `N`
(`prop:burgos-radial-multi-branch-pullback`). -/
public theorem hasLogLogGrowth_prod_radialProfile {d r N N' : ℕ} {ρ : ℝ}
    (u : Fin d → ℝ → ℝ)
    (hu : ∀ j ∈ boundaryIndices d r, IsPreLogLogRadialProfile ρ N N' (u j)) :
    HasLogLogGrowth d r ρ N (fun z ↦ ∏ j ∈ boundaryIndices d r, (u j ‖z j‖ : ℂ)) := by
  classical
  have hex : ∀ j : Fin d, ∃ Cj : ℝ, 0 ≤ Cj ∧
      (j ∈ boundaryIndices d r → ∀ t ∈ Set.Ioc 0 ρ, |u j t| ≤ Cj * logLogInvWeight t ^ N) := by
    intro j
    by_cases hj : j ∈ boundaryIndices d r
    · rcases hu j hj with ⟨Cj, _, hCj, _, hbj⟩
      exact ⟨Cj, hCj, fun _ t ht ↦ (hbj t ht).1⟩
    · exact ⟨0, le_rfl, fun hmem ↦ False.elim (hj hmem)⟩
  choose C hC_nn hC_bound using hex
  refine ⟨∏ j ∈ boundaryIndices d r, C j, Finset.prod_nonneg (fun j _ ↦ hC_nn j), fun z hz ↦ ?_⟩
  rw [norm_prod]
  have hprod :
      (∏ j ∈ boundaryIndices d r, ‖(u j ‖z j‖ : ℂ)‖) ≤
        ∏ j ∈ boundaryIndices d r, (C j * logLogInvWeight ‖z j‖ ^ N) := by
    refine finset_prod_le_prod_real _ (fun j _ ↦ norm_nonneg _) (fun j hj ↦ ?_)
    have hjlt : j.1 < r := mem_boundaryIndices_iff.mp hj
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hC_bound j hj ‖z j‖
      ⟨norm_pos_of_mem_puncturedPolydisc hz hjlt, norm_le_of_mem_puncturedPolydisc hz j⟩
  calc
    (∏ j ∈ boundaryIndices d r, ‖(u j ‖z j‖ : ℂ)‖)
      ≤ ∏ j ∈ boundaryIndices d r, (C j * logLogInvWeight ‖z j‖ ^ N) := hprod
    _ = (∏ j ∈ boundaryIndices d r, C j) * multiLogLogWeight d r N z := by
      rw [Finset.prod_mul_distrib, multiLogLogWeight]

/-- **Multi-Index Radial Partial-Derivative Estimate**
(`prop:burgos-radial-multi-branch-pullback`, Burgos Gil–Kramer–Kühn §7.1 Definition 7.2). -/
public theorem multiBranchRadialDeriv_bound {d r N N' : ℕ} {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold)
    (u : Fin d → ℝ → ℝ)
    (hu : ∀ j ∈ boundaryIndices d r, IsPreLogLogRadialProfile ρ N N' (u j))
    (J : Finset (Fin d)) (hJ : J ⊆ boundaryIndices d r) :
    ∃ C_J : ℝ, 0 ≤ C_J ∧ ∀ z ∈ PuncturedPolydisc d r ρ, ∃ u' : Fin d → ℝ,
      (∀ j ∈ J, HasDerivAt (u j) (u' j) ‖z j‖) ∧
      |(∏ j ∈ boundaryIndices d r \ J, u j ‖z j‖) * (∏ j ∈ J, u' j)| ≤
        C_J * multiLogLogWeight d r (max N N') z /
          ∏ j ∈ J, (‖z j‖ * logInvWeight ‖z j‖) := by
  classical
  set K := max N N'
  have hex : ∀ j : Fin d, ∃ Cj Cj' : ℝ, 0 ≤ Cj ∧ 0 ≤ Cj' ∧
      (j ∈ boundaryIndices d r → ∀ t ∈ Set.Ioc 0 ρ,
        |u j t| ≤ Cj * logLogInvWeight t ^ K ∧
        ∃ djt : ℝ, HasDerivAt (u j) djt t ∧
          |djt| ≤ Cj' * logLogInvWeight t ^ K / (t * logInvWeight t)) := by
    intro j
    by_cases hj : j ∈ boundaryIndices d r
    · rcases (hu j hj).mono (le_max_left N N') (le_max_right N N') hρ₁ with
        ⟨Cj, Cj', hCj, hCj', hbj⟩
      exact ⟨Cj, Cj', hCj, hCj', fun _ ↦ hbj⟩
    · exact ⟨0, 0, le_rfl, le_rfl, fun hmem ↦ False.elim (hj hmem)⟩
  choose C C' hC_nn hC'_nn hbound using hex
  refine ⟨(∏ j ∈ boundaryIndices d r \ J, C j) * (∏ j ∈ J, C' j),
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ hC_nn j) (Finset.prod_nonneg fun j _ ↦ hC'_nn j),
    fun z hz ↦ ?_⟩
  have hex_der : ∀ j : Fin d, ∃ djt : ℝ, j ∈ J →
      HasDerivAt (u j) djt ‖z j‖ ∧
      |djt| ≤ C' j * logLogInvWeight ‖z j‖ ^ K / (‖z j‖ * logInvWeight ‖z j‖) := by
    intro j
    by_cases hjJ : j ∈ J
    · have hjB : j ∈ boundaryIndices d r := hJ hjJ
      have hjlt : j.1 < r := mem_boundaryIndices_iff.mp hjB
      rcases (hbound j hjB ‖z j‖
        ⟨norm_pos_of_mem_puncturedPolydisc hz hjlt, norm_le_of_mem_puncturedPolydisc hz j⟩).2
        with ⟨djt, hd_at, hd_le⟩
      exact ⟨djt, fun _ ↦ ⟨hd_at, hd_le⟩⟩
    · exact ⟨0, fun hmem ↦ False.elim (hjJ hmem)⟩
  choose u' hu' using hex_der
  refine ⟨u', fun j hjJ ↦ (hu' j hjJ).1, ?_⟩
  have hprod_undiff :
      |∏ j ∈ boundaryIndices d r \ J, u j ‖z j‖| ≤
        (∏ j ∈ boundaryIndices d r \ J, C j) *
          (∏ j ∈ boundaryIndices d r \ J, logLogInvWeight ‖z j‖ ^ K) := by
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
    refine finset_prod_le_prod_real _ (fun j _ ↦ abs_nonneg _) (fun j hj ↦ ?_)
    have hjB : j ∈ boundaryIndices d r := (Finset.mem_sdiff.mp hj).1
    have hjlt : j.1 < r := mem_boundaryIndices_iff.mp hjB
    exact (hbound j hjB ‖z j‖
      ⟨norm_pos_of_mem_puncturedPolydisc hz hjlt, norm_le_of_mem_puncturedPolydisc hz j⟩).1
  have hprod_diff :
      |∏ j ∈ J, u' j| ≤
        ((∏ j ∈ J, C' j) * (∏ j ∈ J, logLogInvWeight ‖z j‖ ^ K)) /
          ∏ j ∈ J, (‖z j‖ * logInvWeight ‖z j‖) := by
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    exact finset_prod_le_prod_real _ (fun j _ ↦ abs_nonneg _) (fun j hjJ ↦ (hu' j hjJ).2)
  have hsplit :
      (∏ j ∈ boundaryIndices d r \ J, logLogInvWeight ‖z j‖ ^ K) *
          (∏ j ∈ J, logLogInvWeight ‖z j‖ ^ K) = multiLogLogWeight d r K z := by
    rw [multiLogLogWeight, Finset.prod_sdiff hJ]
  have hundiff_nn := (abs_nonneg _).trans hprod_undiff
  calc
    |(∏ j ∈ boundaryIndices d r \ J, u j ‖z j‖) * (∏ j ∈ J, u' j)|
      = |∏ j ∈ boundaryIndices d r \ J, u j ‖z j‖| * |∏ j ∈ J, u' j| := abs_mul _ _
    _ ≤ ((∏ j ∈ boundaryIndices d r \ J, C j) *
            (∏ j ∈ boundaryIndices d r \ J, logLogInvWeight ‖z j‖ ^ K)) *
          (((∏ j ∈ J, C' j) * (∏ j ∈ J, logLogInvWeight ‖z j‖ ^ K)) /
            ∏ j ∈ J, (‖z j‖ * logInvWeight ‖z j‖)) :=
        mul_le_mul hprod_undiff hprod_diff (abs_nonneg _) hundiff_nn
    _ = ((∏ j ∈ boundaryIndices d r \ J, C j) * (∏ j ∈ J, C' j)) *
          ((∏ j ∈ boundaryIndices d r \ J, logLogInvWeight ‖z j‖ ^ K) *
            (∏ j ∈ J, logLogInvWeight ‖z j‖ ^ K)) /
          ∏ j ∈ J, (‖z j‖ * logInvWeight ‖z j‖) := by ring
    _ = ((∏ j ∈ boundaryIndices d r \ J, C j) * (∏ j ∈ J, C' j)) *
          multiLogLogWeight d r K z /
          ∏ j ∈ J, (‖z j‖ * logInvWeight ‖z j‖) := by rw [hsplit]

/-! ### 5. Concrete Unconditional Witnesses (`N = 0, 1, 2`) and `d = 2` Evaluations -/

/-- Every coordinate projection `z ↦ z_j` has order-zero log-log growth. -/
public theorem hasLogLogGrowth_coord (d r : ℕ) (ρ : ℝ) (j : Fin d) :
    HasLogLogGrowth d r ρ 0 (fun z : Fin d → ℂ ↦ z j) :=
  (hasLogLogGrowth_zero_iff_bounded d r ρ _).mpr
    ⟨max ρ 0, le_max_right ρ 0, fun _ hz ↦
      (norm_le_of_mem_puncturedPolydisc hz j).trans (le_max_left ρ 0)⟩

/-- **Order-Zero Holomorphic Polynomial Witness** (`prop:burgos-holomorphic-polynomial-witness`):
every multivariate polynomial `P : MvPolynomial (Fin d) ℂ` has log-log growth of order `N = 0`. -/
public theorem hasLogLogGrowth_mvPolynomial_eval (d r : ℕ) (ρ : ℝ)
    (P : MvPolynomial (Fin d) ℂ) :
    HasLogLogGrowth d r ρ 0 (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.eval_C] using hasLogLogGrowth_const_zero d r ρ c
  | add p q hp hq =>
    have heq : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z (p + q)) =
        (fun z ↦ MvPolynomial.eval z p) + (fun z ↦ MvPolynomial.eval z q) := by
      ext z
      simp
    rw [heq]
    exact hp.add_same hq
  | mul_X p j hp =>
    have heq : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z (p * MvPolynomial.X j)) =
        (fun z ↦ MvPolynomial.eval z p) * (fun z ↦ z j) := by
      ext z
      simp
    rw [heq]
    simpa using hp.mul (hasLogLogGrowth_coord d r ρ j)

/-- Canonical `LogLogFunctionElem` attached to `P : MvPolynomial (Fin d) ℂ`
(`prop:burgos-holomorphic-polynomial-witness`). -/
public def LogLogFunctionElem.ofMvPolynomial (d r : ℕ) (ρ : ℝ)
    (P : MvPolynomial (Fin d) ℂ) : LogLogFunctionElem d r ρ :=
  ⟨fun z ↦ MvPolynomial.eval z P, ⟨0, hasLogLogGrowth_mvPolynomial_eval d r ρ P⟩⟩

/-- Poincaré boundary sum `S_{d,r}(z) = ∑_{j ∈ B_{d,r}} ℓ₂(‖z_j‖)` (`N = 1`). -/
public noncomputable def logLogBranchSum (d r : ℕ) (z : Fin d → ℂ) : ℂ :=
  ∑ j ∈ boundaryIndices d r, (logLogInvWeight ‖z j‖ : ℂ)

/-- Multi-branch squared product `Q_{d,r}(z) = ∏_{j ∈ B_{d,r}} ℓ₂(‖z_j‖)^2` (`N = 2`). -/
public noncomputable def logLogSquaredProd (d r : ℕ) (z : Fin d → ℂ) : ℂ :=
  ∏ j ∈ boundaryIndices d r, ((logLogInvWeight ‖z j‖ : ℂ) ^ 2)

/-- **Order-One Branch Sum Witness** (`prop:burgos-branch-sum-and-squared-prod-witnesses`). -/
public theorem hasLogLogGrowth_logLogBranchSum (d r : ℕ) {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold) :
    HasLogLogGrowth d r ρ 1 (logLogBranchSum d r) := by
  refine ⟨((boundaryIndices d r).card : ℝ), Nat.cast_nonneg _, fun z hz ↦ ?_⟩
  calc
    ‖logLogBranchSum d r z‖
      ≤ ∑ j ∈ boundaryIndices d r, ‖(logLogInvWeight ‖z j‖ : ℂ)‖ :=
        norm_sum_le (boundaryIndices d r) _
    _ ≤ ∑ j ∈ boundaryIndices d r, (fun _ ↦ multiLogLogWeight d r 1 z) j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjlt : j.1 < r := mem_boundaryIndices_iff.mp hj
        have hnn := logLogInvWeight_nonneg (norm_pos_of_mem_puncturedPolydisc hz hjlt)
          ((norm_le_of_mem_puncturedPolydisc hz j).trans hρ₁)
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        simpa using logLogInvWeight_pow_le_multiLogLogWeight hρ₁ hz hjlt 1
    _ = ((boundaryIndices d r).card : ℝ) * multiLogLogWeight d r 1 z := by simp

/-- Canonical `LogLogFunctionElem` for the order-one Poincaré branch sum (`ρ ≤ r_ll`). -/
public noncomputable def LogLogFunctionElem.branchSum (d r : ℕ) {ρ : ℝ}
    (hρ₁ : ρ ≤ llThreshold) : LogLogFunctionElem d r ρ :=
  ⟨logLogBranchSum d r, ⟨1, hasLogLogGrowth_logLogBranchSum d r hρ₁⟩⟩

/-- **Order-Two Squared Product Witness** (`prop:burgos-branch-sum-and-squared-prod-witnesses`). -/
public theorem hasLogLogGrowth_logLogSquaredProd (d r : ℕ) (ρ : ℝ) :
    HasLogLogGrowth d r ρ 2 (logLogSquaredProd d r) := by
  refine ⟨1, zero_le_one, fun z _ ↦ ?_⟩
  rw [one_mul, logLogSquaredProd, norm_prod, multiLogLogWeight]
  have heq : (∏ j ∈ boundaryIndices d r, ‖(logLogInvWeight ‖z j‖ : ℂ) ^ 2‖) =
      ∏ j ∈ boundaryIndices d r, logLogInvWeight ‖z j‖ ^ 2 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [heq]

/-- Canonical `LogLogFunctionElem` for the order-two multi-branch squared product. -/
public noncomputable def LogLogFunctionElem.squaredProd (d r : ℕ) (ρ : ℝ) :
    LogLogFunctionElem d r ρ :=
  ⟨logLogSquaredProd d r, ⟨2, hasLogLogGrowth_logLogSquaredProd d r ρ⟩⟩

/-- Deep interior test radius `r₂ = exp(-exp 2) < r_ll` where `ℓ₂(r₂) = 2`. -/
public noncomputable def secondLevelRadius : ℝ := Real.exp (-Real.exp 2)

/-- Strict positivity `0 < secondLevelRadius`. -/
public theorem secondLevelRadius_pos : 0 < secondLevelRadius := Real.exp_pos (-Real.exp 2)

/-- Strict inequality `secondLevelRadius < llThreshold`. -/
public theorem secondLevelRadius_lt_llThreshold : secondLevelRadius < llThreshold := by
  rw [secondLevelRadius, llThreshold, Real.exp_lt_exp, neg_lt_neg_iff, Real.exp_lt_exp]
  norm_num

@[scoped simp]
public theorem logLogInvWeight_secondLevelRadius : logLogInvWeight secondLevelRadius = 2 := by
  rw [logLogInvWeight, logInvWeight_eq_neg_log, secondLevelRadius, Real.log_exp, neg_neg]
  rw [Real.log_exp]

private lemma boundaryIndices_two_one : boundaryIndices 2 1 = {(0 : Fin 2)} := by
  ext j
  fin_cases j
  · simp
  · simp

/-- Concrete evaluation at `d = 2, r = 1`: `logLogBranchSum 2 1 (z^{(2)}) = 2`
(`prop:burgos-branch-sum-and-squared-prod-witnesses`). -/
public theorem logLogBranchSum_eval_two_one :
    logLogBranchSum 2 1 (boundaryCornerPoint 2 secondLevelRadius) = 2 := by
  have hnorm : ‖(secondLevelRadius : ℂ)‖ = secondLevelRadius := by
    rw [Complex.norm_real, Real.norm_of_nonneg secondLevelRadius_pos.le]
  rw [logLogBranchSum, boundaryIndices_two_one, Finset.sum_singleton, boundaryCornerPoint, hnorm]
  norm_cast
  exact logLogInvWeight_secondLevelRadius

/-- Concrete evaluation at `d = 2, r = 2`: `logLogBranchSum 2 2 (z^{(2)}) = 4`
(`prop:burgos-branch-sum-and-squared-prod-witnesses`). -/
public theorem logLogBranchSum_eval_two_two :
    logLogBranchSum 2 2 (boundaryCornerPoint 2 secondLevelRadius) = 4 := by
  have hnorm : ‖(secondLevelRadius : ℂ)‖ = secondLevelRadius := by
    rw [Complex.norm_real, Real.norm_of_nonneg secondLevelRadius_pos.le]
  rw [logLogBranchSum, boundaryIndices_of_le le_rfl, Fin.sum_univ_two]
  simp only [boundaryCornerPoint, hnorm, logLogInvWeight_secondLevelRadius]
  norm_num

/-- Concrete evaluation at `d = 2, r = 1`: `logLogSquaredProd 2 1 (z^{(2)}) = 4`
(`prop:burgos-branch-sum-and-squared-prod-witnesses`). -/
public theorem logLogSquaredProd_eval_two_one :
    logLogSquaredProd 2 1 (boundaryCornerPoint 2 secondLevelRadius) = 4 := by
  have hnorm : ‖(secondLevelRadius : ℂ)‖ = secondLevelRadius := by
    rw [Complex.norm_real, Real.norm_of_nonneg secondLevelRadius_pos.le]
  rw [logLogSquaredProd, boundaryIndices_two_one, Finset.prod_singleton, boundaryCornerPoint,
    hnorm, logLogInvWeight_secondLevelRadius]
  norm_num

/-- Concrete evaluation at `d = 2, r = 2`: `logLogSquaredProd 2 2 (z^{(2)}) = 16`
(`prop:burgos-branch-sum-and-squared-prod-witnesses`). -/
public theorem logLogSquaredProd_eval_two_two :
    logLogSquaredProd 2 2 (boundaryCornerPoint 2 secondLevelRadius) = 16 := by
  have hnorm : ‖(secondLevelRadius : ℂ)‖ = secondLevelRadius := by
    rw [Complex.norm_real, Real.norm_of_nonneg secondLevelRadius_pos.le]
  rw [logLogSquaredProd, boundaryIndices_of_le le_rfl, Fin.prod_univ_two]
  simp only [boundaryCornerPoint, hnorm, logLogInvWeight_secondLevelRadius]
  norm_num

/-! ### 6. Sharpness Theorem: Pure Logarithmic Potential Separates `𝒪_ll` from `𝒪_log` -/

/-- Pure logarithmic potential `f_log(z) = log(1 / ‖z_0‖)` (`thm:burgos-pure-log-sharpness`). -/
public noncomputable def pureLogPotential {d : ℕ} (hd : 1 ≤ d) (z : Fin d → ℂ) : ℂ :=
  (logInvWeight ‖z ⟨0, hd⟩‖ : ℂ)

/-- **Positive Part of Sharpness** (`thm:burgos-pure-log-sharpness`):
`pureLogPotential hd` satisfies `HasLogGrowth d r ρ 1` for `d ≥ 1, r ≥ 1, ρ ≤ r_ll`. -/
public theorem hasLogGrowth_pureLogPotential {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold) :
    HasLogGrowth d r ρ 1 (pureLogPotential hd) := by
  refine ⟨1, zero_le_one, fun z hz ↦ ?_⟩
  have hj0 : (⟨0, hd⟩ : Fin d).1 < r := hr
  have hlpos := logInvWeight_pos (norm_pos_of_mem_puncturedPolydisc hz hj0)
    ((norm_le_of_mem_puncturedPolydisc hz ⟨0, hd⟩).trans hρ₁)
  rw [one_mul, pureLogPotential, Complex.norm_real, Real.norm_of_nonneg hlpos.le]
  simpa using logInvWeight_pow_le_multiLogWeight hρ₁ hz hj0 1

private noncomputable def radialTestCurve (d r : ℕ) (t : ℝ) : Fin d → ℂ :=
  fun j ↦ if j.1 = 0 then (t : ℂ) else if j.1 < r then (llThreshold : ℂ) else 0

private lemma radialTestCurve_mem {d r : ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ llThreshold) :
    radialTestCurve d r t ∈ PuncturedPolydisc d r llThreshold := by
  have hnorm_t : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht₀.le]
  have hnorm_ll : ‖(llThreshold : ℂ)‖ = llThreshold := by
    rw [Complex.norm_real, Real.norm_of_nonneg llThreshold_pos.le]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hj0 : j.1 = 0
    · simp only [radialTestCurve, hj0, ↓reduceIte]
      rw [hnorm_t]
      exact ⟨ht₀, ht₁⟩
    · simp only [radialTestCurve, hj0, hj, ↓reduceIte]
      rw [hnorm_ll]
      exact ⟨llThreshold_pos, le_rfl⟩
  · by_cases hj0 : j.1 = 0
    · simp only [radialTestCurve, hj0, ↓reduceIte]
      rw [hnorm_t]
      exact ht₁
    · have hnot : ¬ j.1 < r := Nat.not_lt.mpr hj
      simp only [radialTestCurve, hj0, hnot, ↓reduceIte, norm_zero]
      exact llThreshold_pos.le

private lemma multiLogLogWeight_radialTestCurve {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {t : ℝ} (ht₀ : 0 < t) (N : ℕ) :
    multiLogLogWeight d r N (radialTestCurve d r t) = logLogInvWeight t ^ N := by
  have hnorm_t : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht₀.le]
  have hnorm_ll : ‖(llThreshold : ℂ)‖ = llThreshold := by
    rw [Complex.norm_real, Real.norm_of_nonneg llThreshold_pos.le]
  let j0 : Fin d := ⟨0, hd⟩
  have hj0_mem : j0 ∈ boundaryIndices d r := mem_boundaryIndices_iff.mpr hr
  rw [multiLogLogWeight, ← Finset.mul_prod_erase (boundaryIndices d r) _ hj0_mem]
  have hrest :
      (∏ j ∈ (boundaryIndices d r).erase j0,
          logLogInvWeight ‖radialTestCurve d r t j‖ ^ N) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj_ne : j ≠ j0 := (Finset.mem_erase.mp hj).1
    have hj_val_ne : j.1 ≠ 0 := fun h0 ↦ hj_ne (Fin.ext h0)
    have hj_lt : j.1 < r := mem_boundaryIndices_iff.mp (Finset.mem_of_mem_erase hj)
    simp only [radialTestCurve, hj_val_ne, hj_lt, ↓reduceIte]
    rw [hnorm_ll, logLogInvWeight_llThreshold, one_pow]
  rw [hrest, mul_one]
  simp only [j0, radialTestCurve, ↓reduceIte]
  rw [hnorm_t]

/-- **Sharpness Theorem** (`thm:burgos-pure-log-sharpness`):
for all `d ≥ 1` and `r ≥ 1`, `pureLogPotential hd` violates `HasLogLogGrowth` for every `N`. -/
public theorem not_hasLogLogGrowth_pureLogPotential {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∀ N : ℕ, ¬ HasLogLogGrowth d r llThreshold N (pureLogPotential hd) := by
  intro N ⟨C, _, hbound⟩
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < llThreshold :=
    Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds llThreshold_pos)
  have hle_ev :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ C * (logLogInvWeight t ^ N / logInvWeight t) := by
    filter_upwards [self_mem_nhdsWithin, hlt] with t ht₀ ht₁
    have hval := hbound (radialTestCurve d r t) (radialTestCurve_mem ht₀ ht₁.le)
    rw [multiLogLogWeight_radialTestCurve hd hr ht₀ N] at hval
    have hnorm_t : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht₀.le]
    have hlpos : 0 < logInvWeight t := logInvWeight_pos ht₀ ht₁.le
    have hpure : ‖pureLogPotential hd (radialTestCurve d r t)‖ = logInvWeight t := by
      simp only [pureLogPotential, radialTestCurve, ↓reduceIte]
      rw [hnorm_t, Complex.norm_real, Real.norm_of_nonneg hlpos.le]
    rw [hpure] at hval
    have hdiv := div_le_div_of_nonneg_right hval hlpos.le
    rw [div_self hlpos.ne', mul_div_assoc] at hdiv
    exact hdiv
  have htend :
      Tendsto (fun t : ℝ ↦ C * (logLogInvWeight t ^ N / logInvWeight t))
        (𝓝[>] (0 : ℝ)) (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_logLogInvWeight_pow_div_logInvWeight_nhdsGT_zero N)
  rw [mul_zero] at htend
  have h1le0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend hle_ev
  linarith

/-- **Strict Subalgebra Separation** (`thm:burgos-pure-log-sharpness`):
`𝒪_ll(d, r, r_ll) < 𝒪_log(d, r, r_ll)` for `d ≥ 1` and `r ≥ 1`. -/
public theorem logLogSubalgebra_lt_logSubalgebra {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    logLogSubalgebra d r le_rfl < logSubalgebra d r le_rfl := by
  refine lt_of_le_not_ge (logLogSubalgebra_le_logSubalgebra d r le_rfl) fun hge ↦ ?_
  have hmem_log : pureLogPotential hd ∈ logSubalgebra d r le_rfl :=
    ⟨1, hasLogGrowth_pureLogPotential hd hr le_rfl⟩
  rcases hge hmem_log with ⟨N, hN⟩
  exact not_hasLogLogGrowth_pureLogPotential hd hr N hN

/-- **Radial Pre-Log-Log Sharpness** (`thm:burgos-pure-log-sharpness`):
`ℓ₁(t) = log(1 / t)` fails `IsPreLogLogRadialProfile` on `(0, r_ll]` for every `(N, N')`. -/
public theorem not_isPreLogLogRadialProfile_logInvWeight :
    ∀ N N' : ℕ, ¬ IsPreLogLogRadialProfile llThreshold N N' logInvWeight := by
  intro N N' hprof
  have h1 : (1 : ℕ) ≤ 1 := le_rfl
  exact not_hasLogLogGrowth_pureLogPotential h1 h1 N
    (hasLogLogGrowth_of_isPreLogLogRadialProfile (d := 1) (r := 1) le_rfl (j := (0 : Fin 1)) h1
      hprof)

/-- Ground `LogLogFunctionElem` witness 1 (`d = 2, r = 2`): order-1 Poincaré branch sum. -/
public noncomputable def bidiscBranchSumElem : LogLogFunctionElem 2 2 llThreshold :=
  LogLogFunctionElem.branchSum 2 2 le_rfl

/-- Ground `LogLogFunctionElem` witness 2 (`d = 2, r = 2`): order-2 squared product. -/
public noncomputable def bidiscSquaredProdElem : LogLogFunctionElem 2 2 llThreshold :=
  LogLogFunctionElem.squaredProd 2 2 llThreshold

/-- Ground `HasLogLogGrowth` witness 1 (`d = 2, r = 2, N = 1`). -/
public theorem hasLogLogGrowth_bidiscBranchSum :
    HasLogLogGrowth 2 2 llThreshold 1 (logLogBranchSum 2 2) :=
  hasLogLogGrowth_logLogBranchSum 2 2 le_rfl

/-- Ground `HasLogLogGrowth` witness 2 (`d = 2, r = 2, N = 2`). -/
public theorem hasLogLogGrowth_bidiscSquaredProd :
    HasLogLogGrowth 2 2 llThreshold 2 (logLogSquaredProd 2 2) :=
  hasLogLogGrowth_logLogSquaredProd 2 2 llThreshold

/-- Ground `HasLogGrowth` witness 1 (`d = 2, r = 2, M = 1`): pure logarithmic potential. -/
public theorem hasLogGrowth_bidiscPureLog :
    HasLogGrowth 2 2 llThreshold 1 (pureLogPotential (by decide : 1 ≤ 2)) :=
  hasLogGrowth_pureLogPotential (by decide) (by decide) le_rfl

/-- Ground `HasLogGrowth` witness 2 (`d = 2, r = 2, M = 1`): Poincaré branch sum. -/
public theorem hasLogGrowth_bidiscBranchSum :
    HasLogGrowth 2 2 llThreshold 1 (logLogBranchSum 2 2) :=
  (hasLogLogGrowth_logLogBranchSum 2 2 le_rfl).to_hasLogGrowth le_rfl

/-- Ground `IsPreLogLogRadialProfile` witness 1: iterated logarithm `t ↦ ℓ₂(t)^1`. -/
public theorem isPreLogLogRadialProfile_iterLogOne :
    IsPreLogLogRadialProfile llThreshold 1 0 (fun t ↦ logLogInvWeight t ^ 1) :=
  isPreLogLogRadialProfile_logLogInvWeight_pow le_rfl 1

/-- Ground `IsPreLogLogRadialProfile` witness 2: Poincaré factor `t ↦ (ℓ₁(t))⁻¹`. -/
public theorem isPreLogLogRadialProfile_poincareFactor :
    IsPreLogLogRadialProfile llThreshold 0 0 (fun t ↦ (logInvWeight t)⁻¹) :=
  isPreLogLogRadialProfile_inv_logInvWeight le_rfl

end AlgebraicGeometry.Arakelov.BurgosGreen.LogLogGrowth

end
