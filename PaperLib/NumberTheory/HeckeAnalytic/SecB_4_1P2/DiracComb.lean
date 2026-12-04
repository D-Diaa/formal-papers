module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.UnitsDecomposition
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Local Dirac Combs and Logarithmic Derivatives of Local Euler Factors

This module formalizes geometric and local Hecke Dirac combs as tempered distributions in
`𝓢'(ℝ, ℂ)` together with the analytic properties of local Euler factors and their logarithmic
derivatives.

## Main declarations

* `TemperedDistribution.geometricDiracComb`: the tempered distribution
  `f ↦ ∑' m : ℕ, c ^ (m + 1) * (q ^ (m + 1)) ^ σ * f (q ^ (m + 1))` for `1 < q`, `‖c‖ ≤ 1`,
  and `σ : ℝ`.
* `TemperedDistribution.norm_geometricDiracComb_apply_le_of_decay`: the decay bound
  `‖geometricDiracComb q hq c hc σ f‖ ≤ A / (q ^ 2 - 1)` when `‖f x‖ ≤ A * |x| ^ (-(σ + 2))` for
  `|x| ≥ 1`.
* `TemperedDistribution.norm_geometricDiracComb_apply_le_seminorm`: explicit bound in terms of
  `SchwartzMap.seminorm ℝ ⌈max 0 (σ + 2)⌉₊ 0 f / (q ^ 2 - 1)`.
* `TemperedDistribution.hasSum_geometricDiracComb_delta`: unconditional convergence of the Dirac
  delta series in the pointwise-convergence topology on `𝓢'(ℝ, ℂ)`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.localHeckeCharVal`: local value of a Hecke character
  at an unramified finite place (independent of uniformizer).
* `HeckeAnalytic.localDiracComb`: specialization of `geometricDiracComb` to a unitary Hecke
  character `χ` and an unramified height-one prime `v`.
* `HeckeAnalytic.localEulerFactor`: the local Euler factor `(1 - c * q ^ (-s))⁻¹`.
* `HeckeAnalytic.logDeriv_localEulerFactor_eq`,
  `HeckeAnalytic.logDeriv_localEulerFactor_eq_one_sub_inv`,
  `HeckeAnalytic.logDeriv_localEulerFactor_exp_eq`: closed forms for `L_v'/L_v` and the
  bridge to `(1 - exp (2πiz))⁻¹`.
* `HeckeAnalytic.hasSum_logDeriv_localEulerFactor`: Dirichlet-series expansion of `L_v'/L_v`
  on `Re s > 0`.
* `HeckeAnalytic.residue_mul_logDeriv_localEulerFactor`: simple-pole residue `-Φ s₀` of
  `Φ * logDeriv (localEulerFactor q c)` at a pole `c * q ^ (-s₀) = 1`.
-/

public section
noncomputable section

open scoped SchwartzMap

/-! ### Part A: General Geometric Dirac Combs in `𝓢'(ℝ, ℂ)` -/

namespace TemperedDistribution

open Filter Topology

private lemma norm_le_seminorm_rpow (σ : ℝ) (f : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ |x|) :
    ‖f x‖ ≤ SchwartzMap.seminorm ℝ ⌈max 0 (σ + 2)⌉₊ 0 f * |x| ^ (-(σ + 2)) := by
  set k := ⌈max 0 (σ + 2)⌉₊
  have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℝ f k x
  rw [Real.norm_eq_abs] at hsem
  have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
  have hxpow_pos : 0 < |x| ^ k := pow_pos hxpos k
  have h1 : ‖f x‖ ≤ SchwartzMap.seminorm ℝ k 0 f * |x| ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hxpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hxpow_pos,
      mul_comm]
    exact hsem
  have hk : σ + 2 ≤ (k : ℝ) := (le_max_right 0 (σ + 2)).trans (Nat.le_ceil _)
  have hrpow : |x| ^ (-(k : ℝ)) ≤ |x| ^ (-(σ + 2)) :=
    Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hk)
  exact h1.trans (mul_le_mul_of_nonneg_left hrpow (apply_nonneg _ _))

private lemma seminorm_complex_eq_real (k n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k n f = SchwartzMap.seminorm ℝ k n f := by
  rw [SchwartzMap.seminorm_apply, SchwartzMap.seminorm_apply]

private lemma norm_geometricDiracComb_term_le_of_decay {q : ℝ} (hq : 1 < q)
    {c : ℂ} (hc : ‖c‖ ≤ 1) (σ A : ℝ) {f : 𝓢(ℝ, ℂ)}
    (hf : ∀ x : ℝ, 1 ≤ |x| → ‖f x‖ ≤ A * |x| ^ (-(σ + 2))) (m : ℕ) :
    ‖c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1))‖ ≤
      A * ((q ^ 2)⁻¹) ^ (m + 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqm_pos : 0 < q ^ (m + 1) := pow_pos hq0 (m + 1)
  have hqm_ge : 1 ≤ q ^ (m + 1) := one_le_pow₀ hq.le
  have hqm_abs : 1 ≤ |q ^ (m + 1)| := by
    rw [abs_of_pos hqm_pos]
    exact hqm_ge
  have hfx : ‖f (q ^ (m + 1))‖ ≤ A * (q ^ (m + 1)) ^ (-(σ + 2)) := by
    simpa [abs_of_pos hqm_pos] using hf (q ^ (m + 1)) hqm_abs
  have hcpow : ‖c ^ (m + 1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg c) hc
  have hqs : ‖(((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ)‖ = (q ^ (m + 1)) ^ σ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hqm_pos.le σ)]
  have hpow : (q ^ (m + 1)) ^ σ * (q ^ (m + 1)) ^ (-(σ + 2)) = ((q ^ 2)⁻¹) ^ (m + 1) := by
    rw [← Real.rpow_add hqm_pos, show σ + -(σ + 2) = ((-2 : ℤ) : ℝ) by ring,
      Real.rpow_intCast, zpow_neg, zpow_two, ← sq, ← pow_mul, mul_comm (m + 1) 2, pow_mul,
      inv_pow]
  calc
    ‖c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1))‖
        = ‖c ^ (m + 1)‖ * ‖(((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ)‖ * ‖f (q ^ (m + 1))‖ := by
          simp only [norm_mul]
    _ ≤ 1 * (q ^ (m + 1)) ^ σ * (A * (q ^ (m + 1)) ^ (-(σ + 2))) := by
          rw [hqs]
          gcongr
    _ = A * ((q ^ (m + 1)) ^ σ * (q ^ (m + 1)) ^ (-(σ + 2))) := by ring
    _ = A * ((q ^ 2)⁻¹) ^ (m + 1) := by rw [hpow]

private lemma hasSum_inv_sq_pow_succ {q : ℝ} (hq : 1 < q) :
    HasSum (fun m : ℕ ↦ ((q ^ 2)⁻¹) ^ (m + 1)) (q ^ 2 - 1)⁻¹ := by
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq (by decide)
  have hq2_pos : 0 < q ^ 2 := zero_lt_one.trans hq2
  have hq2_sub : 0 < q ^ 2 - 1 := sub_pos.mpr hq2
  have hr0 : 0 ≤ (q ^ 2)⁻¹ := inv_nonneg.mpr hq2_pos.le
  have hr1 : (q ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq2
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((q ^ 2)⁻¹)
  have hval : (q ^ 2)⁻¹ * (1 - (q ^ 2)⁻¹)⁻¹ = (q ^ 2 - 1)⁻¹ := by
    field_simp [hq2_pos.ne', hq2_sub.ne']
  rw [hval] at hgeom
  refine hgeom.congr_fun fun m ↦ ?_
  rw [pow_succ']

/-- For `1 < q`, `‖c‖ ≤ 1`, `σ : ℝ`, and any Schwartz function `f : 𝓢(ℝ, ℂ)`, the norms of the
geometric Dirac comb terms are summable. -/
theorem summable_norm_geometricDiracComb_term {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (σ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    Summable fun m : ℕ ↦
      ‖c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1))‖ := by
  set k := ⌈max 0 (σ + 2)⌉₊
  have hmaj : Summable fun m : ℕ ↦ SchwartzMap.seminorm ℝ k 0 f * ((q ^ 2)⁻¹) ^ (m + 1) :=
    ((hasSum_inv_sq_pow_succ hq).mul_left (SchwartzMap.seminorm ℝ k 0 f)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
  exact norm_geometricDiracComb_term_le_of_decay hq hc σ (SchwartzMap.seminorm ℝ k 0 f)
    (fun _ hx ↦ norm_le_seminorm_rpow σ f hx) m

/-- For `1 < q`, `‖c‖ ≤ 1`, `σ : ℝ`, and any Schwartz function `f : 𝓢(ℝ, ℂ)`, the geometric
Dirac comb series converges unconditionally in `ℂ`. -/
theorem summable_geometricDiracComb_term {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (σ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    Summable fun m : ℕ ↦
      c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1)) :=
  (summable_norm_geometricDiracComb_term hq hc σ f).of_norm

private def geometricDiracCombCLM (q : ℝ) (hq : 1 < q) (c : ℂ) (hc : ‖c‖ ≤ 1) (σ : ℝ) :
    𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace
    (fun f ↦
      ∑' m : ℕ, c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1)))
    (fun f g ↦ by
      have hf := summable_geometricDiracComb_term hq hc σ f
      have hg := summable_geometricDiracComb_term hq hc σ g
      simpa only [add_apply, mul_add] using hf.tsum_add hg)
    (fun a f ↦ by
      have hf := summable_geometricDiracComb_term hq hc σ f
      simpa only [smul_apply, smul_eq_mul, mul_left_comm, RingHom.id_apply] using
        hf.tsum_const_smul a)
    (by
      set k := ⌈max 0 (σ + 2)⌉₊
      have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq (by decide)
      refine ⟨{(k, 0)}, (q ^ 2 - 1)⁻¹, inv_nonneg.mpr (sub_pos.mpr hq2).le, fun f ↦ ?_⟩
      simp only [Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply,
        seminorm_complex_eq_real]
      have hnorm : Summable fun m : ℕ ↦
          ‖c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1))‖ :=
        summable_norm_geometricDiracComb_term hq hc σ f
      have hmaj : HasSum (fun m : ℕ ↦ SchwartzMap.seminorm ℝ k 0 f * ((q ^ 2)⁻¹) ^ (m + 1))
          (SchwartzMap.seminorm ℝ k 0 f * (q ^ 2 - 1)⁻¹) :=
        (hasSum_inv_sq_pow_succ hq).mul_left (SchwartzMap.seminorm ℝ k 0 f)
      calc
        ‖∑' m : ℕ, c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1))‖
            ≤ ∑' m : ℕ,
                ‖c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1))‖ :=
              norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' m : ℕ, SchwartzMap.seminorm ℝ k 0 f * ((q ^ 2)⁻¹) ^ (m + 1) :=
              hnorm.tsum_le_tsum (fun m ↦ norm_geometricDiracComb_term_le_of_decay hq hc σ
                (SchwartzMap.seminorm ℝ k 0 f)
                (fun _ hx ↦ norm_le_seminorm_rpow σ f hx) m) hmaj.summable
        _ = (q ^ 2 - 1)⁻¹ * SchwartzMap.seminorm ℝ k 0 f := by rw [hmaj.tsum_eq, mul_comm])

/-- The geometric Dirac comb `∑' m : ℕ, c ^ (m + 1) * (q ^ (m + 1)) ^ σ • δ_{q ^ (m + 1)}`
as a tempered distribution in `𝓢'(ℝ, ℂ)` for `1 < q`, `‖c‖ ≤ 1`, and `σ : ℝ`. -/
def geometricDiracComb (q : ℝ) (hq : 1 < q) (c : ℂ) (hc : ‖c‖ ≤ 1) (σ : ℝ) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ
    (geometricDiracCombCLM q hq c hc σ)

/-- Evaluation of `geometricDiracComb` on a Schwartz function `f : 𝓢(ℝ, ℂ)`. -/
@[simp, grind =]
theorem geometricDiracComb_apply (q : ℝ) (hq : 1 < q) (c : ℂ) (hc : ‖c‖ ≤ 1) (σ : ℝ)
    (f : 𝓢(ℝ, ℂ)) :
    geometricDiracComb q hq c hc σ f =
      ∑' m : ℕ, c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1)) := by
  rfl

/-- Decay estimate for `geometricDiracComb`: if `‖f x‖ ≤ A * |x| ^ (-(σ + 2))` for `|x| ≥ 1`,
then `‖geometricDiracComb q hq c hc σ f‖ ≤ A / (q ^ 2 - 1)`. -/
theorem norm_geometricDiracComb_apply_le_of_decay {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {σ A : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hf : ∀ x : ℝ, 1 ≤ |x| → ‖f x‖ ≤ A * |x| ^ (-(σ + 2))) :
    ‖geometricDiracComb q hq c hc σ f‖ ≤ A / (q ^ 2 - 1) := by
  rw [geometricDiracComb_apply]
  have hnorm : Summable fun m : ℕ ↦
      ‖c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1))‖ :=
    summable_norm_geometricDiracComb_term hq hc σ f
  have hmaj : HasSum (fun m : ℕ ↦ A * ((q ^ 2)⁻¹) ^ (m + 1)) (A * (q ^ 2 - 1)⁻¹) :=
    (hasSum_inv_sq_pow_succ hq).mul_left A
  calc
    ‖∑' m : ℕ, c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1))‖
        ≤ ∑' m : ℕ, ‖c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1))‖ :=
          norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ, A * ((q ^ 2)⁻¹) ^ (m + 1) :=
          hnorm.tsum_le_tsum (fun m ↦ norm_geometricDiracComb_term_le_of_decay hq hc σ A hf m)
            hmaj.summable
    _ = A / (q ^ 2 - 1) := by rw [hmaj.tsum_eq, div_eq_mul_inv]

/-- Explicit Schwartz-seminorm bound for `geometricDiracComb`:
`‖geometricDiracComb q hq c hc σ f‖ ≤ SchwartzMap.seminorm ℝ ⌈max 0 (σ + 2)⌉₊ 0 f / (q ^ 2 - 1)`. -/
theorem norm_geometricDiracComb_apply_le_seminorm {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (σ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ‖geometricDiracComb q hq c hc σ f‖ ≤
      SchwartzMap.seminorm ℝ ⌈max 0 (σ + 2)⌉₊ 0 f / (q ^ 2 - 1) :=
  norm_geometricDiracComb_apply_le_of_decay hq hc
    (fun _ hx ↦ norm_le_seminorm_rpow σ f hx)

/-- Unconditional convergence of the formal Dirac delta series to `geometricDiracComb` in the
pointwise-convergence topology on `𝓢'(ℝ, ℂ)`. -/
theorem hasSum_geometricDiracComb_delta (q : ℝ) (hq : 1 < q) (c : ℂ) (hc : ‖c‖ ≤ 1) (σ : ℝ) :
    HasSum
      (fun m : ℕ ↦
        (c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ)) • delta (q ^ (m + 1)))
      (geometricDiracComb q hq c hc σ) := by
  rw [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro f
  have hsum := (summable_geometricDiracComb_term hq hc σ f).hasSum
  rw [HasSum] at hsum
  refine hsum.congr fun s ↦ ?_
  simp only [sum_apply, smul_apply, delta_apply, smul_eq_mul]

/-- The `tsum` of the weighted Dirac deltas in `𝓢'(ℝ, ℂ)` equals `geometricDiracComb`. -/
theorem tsum_geometricDiracComb_delta (q : ℝ) (hq : 1 < q) (c : ℂ) (hc : ‖c‖ ≤ 1) (σ : ℝ) :
    ∑' m : ℕ, (c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ)) • delta (q ^ (m + 1)) =
      geometricDiracComb q hq c hc σ :=
  (hasSum_geometricDiracComb_delta q hq c hc σ).tsum_eq

/-- Non-vacuity witness: for `c = 1`, `geometricDiracComb` takes a strictly positive real value on
the standard real Gaussian Schwartz function. -/
theorem geometricDiracComb_gaussian_re_pos {q : ℝ} (hq : 1 < q) (σ : ℝ) :
    0 < (geometricDiracComb q hq 1 (by norm_num) σ
      (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num))).re := by
  set g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  let a : ℕ → ℝ := fun m ↦ (q ^ (m + 1)) ^ σ * Real.exp (-(q ^ (m + 1)) ^ 2)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have ha_eq (m : ℕ) :
      (1 : ℂ) ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * g (q ^ (m + 1)) = (a m : ℂ) := by
    simp only [g, SchwartzMap.gaussian_apply, one_pow, one_mul, neg_mul, Real.norm_eq_abs,
      sq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, a]
    push_cast
    rfl
  have hsum_c : Summable fun m : ℕ ↦ (a m : ℂ) := by
    simpa only [ha_eq] using summable_geometricDiracComb_term hq (c := 1) (by norm_num) σ g
  have hsum_r : Summable a := Complex.summable_ofReal.mp hsum_c
  have hpos : 0 < ∑' m : ℕ, a m :=
    hsum_r.tsum_pos (fun m ↦ mul_nonneg (Real.rpow_nonneg (pow_pos hq0 _).le σ)
      (Real.exp_pos _).le) 0 (mul_pos (Real.rpow_pos_of_pos (pow_pos hq0 1) σ) (Real.exp_pos _))
  rw [geometricDiracComb_apply]
  simp_rw [ha_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact hpos

/-- Concrete non-vacuity witness at `q = 2`, `c = 1`, `σ = 0`: `geometricDiracComb` is nonzero. -/
theorem geometricDiracComb_two_one_zero_ne_zero :
    geometricDiracComb 2 (by norm_num) 1 (by norm_num) 0 ≠ 0 := by
  intro h
  have hpos := geometricDiracComb_gaussian_re_pos (q := 2) (by norm_num) 0
  have hzero := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦
    (T (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num))).re) h
  simp only [zero_apply, Complex.zero_re] at hzero
  linarith

end TemperedDistribution

/-! ### Part B: Local Hecke Character Values and Local Dirac Combs -/

namespace TauCeti.GlobalNumberFields.HeckeCharacter

open IsDedekindDomain NumberField
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- The local value of a Hecke character `χ` at a finite place `v`: at an unramified place
(`χ.conductorExponent v = 0`), the value of `χ.finiteComponent v` at any uniformizer of `K_v`
(independent of the choice of uniformizer); at a ramified place, `0`. -/
def localHeckeCharVal (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) : ℂ :=
  if χ.conductorExponent v = 0 then
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    (χ.finiteComponent v (TauCeti.exists_isUniformizer (v.adicCompletion K)).choose : ℂ)
  else 0

/-- Definitional expansion of `localHeckeCharVal`. -/
theorem localHeckeCharVal_def (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    χ.localHeckeCharVal v =
      if χ.conductorExponent v = 0 then
        have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
        (χ.finiteComponent v (TauCeti.exists_isUniformizer (v.adicCompletion K)).choose : ℂ)
      else 0 := by
  rfl

/-- At a ramified finite place (`χ.conductorExponent v ≠ 0`), `localHeckeCharVal` is `0`. -/
@[simp]
theorem localHeckeCharVal_of_conductorExponent_ne_zero {χ : HeckeCharacter K}
    {v : HeightOneSpectrum (𝓞 K)} (hv : χ.conductorExponent v ≠ 0) :
    χ.localHeckeCharVal v = 0 := by
  rw [localHeckeCharVal_def, ite_eq_right]
  intro h
  exact absurd h hv

/-- At an unramified finite place (`χ.conductorExponent v = 0`), `localHeckeCharVal` equals the
evaluation of `χ.finiteComponent v` at any uniformizer `u` of `K_v`. -/
theorem localHeckeCharVal_eq_finiteComponent {χ : HeckeCharacter K}
    {v : HeightOneSpectrum (𝓞 K)} (hv : χ.conductorExponent v = 0)
    {u : (v.adicCompletion K)ˣ} (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    χ.localHeckeCharVal v = (χ.finiteComponent v u : ℂ) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  simp only [localHeckeCharVal_def, hv, ↓reduceIte]
  set ϖ := (TauCeti.exists_isUniformizer (v.adicCompletion K)).choose
  have hϖ : TauCeti.IsUniformizer (v.adicCompletion K) ϖ :=
    (TauCeti.exists_isUniformizer (v.adicCompletion K)).choose_spec
  have hu' : TauCeti.IsUniformizer (v.adicCompletion K) u :=
    (v.isUniformizer_iff_valued_eq_exp_neg_one).mpr hu
  have hmem : ϖ * u⁻¹ ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 :=
    TauCeti.mul_inv_mem_unitFiltration_zero
      ((TauCeti.isUniformizer_def ϖ).mp hϖ) ((TauCeti.isUniformizer_def u).mp hu')
  have h1 : χ.finiteComponent v (ϖ * u⁻¹) = 1 :=
    (χ.conductorExponent_eq_zero_iff v).mp hv _ hmem
  exact congrArg Units.val (by
    calc
      χ.finiteComponent v ϖ = χ.finiteComponent v ((ϖ * u⁻¹) * u) := by simp
      _ = χ.finiteComponent v (ϖ * u⁻¹) * χ.finiteComponent v u := map_mul _ _ _
      _ = χ.finiteComponent v u := by rw [h1, one_mul])

/-- Agreement of `localHeckeCharVal` with `HeckeCharacter.idealCharacter` on prime ideals
coprime to the finite conductor of `χ`. -/
theorem localHeckeCharVal_eq_idealCharacter (χ : HeckeCharacter K)
    (I : idealsPrimeTo ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩)
    (v : HeightOneSpectrum (𝓞 K))
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = v.asIdeal) :
    χ.localHeckeCharVal v = (χ.idealCharacter I : ℂ) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hv_not : v ∉ (⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩ : Modulus K).support :=
    NumberFieldArithmetic.notMem_of_coe_eq_asIdeal I.property hI
  have hv_ndvd : ¬ v.asIdeal ∣ χ.finiteConductor := by
    intro hdvd
    exact hv_not ((Modulus.mem_support_iff _ v).mpr hdvd)
  have hv : χ.conductorExponent v = 0 :=
    not_not.mp ((χ.dvd_finiteConductor_iff v).not.mp hv_ndvd)
  obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hu' : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1) :=
    (v.isUniformizer_iff_valued_eq_exp_neg_one).mp hu
  rw [localHeckeCharVal_eq_finiteComponent hv hu', χ.idealCharacter_apply_prime I v hI u hu']

/-- A unitary Hecke character (`χ.shift = 0`) has `‖χ.localHeckeCharVal v‖ = 1` at every
unramified finite place `v`. -/
theorem norm_localHeckeCharVal_eq_one {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {v : HeightOneSpectrum (𝓞 K)} (hv : χ.conductorExponent v = 0) :
    ‖χ.localHeckeCharVal v‖ = 1 := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hu' := (v.isUniformizer_iff_valued_eq_exp_neg_one).mp hu
  rw [localHeckeCharVal_eq_finiteComponent hv hu', finiteComponent_apply]
  exact (shift_eq_zero_iff χ).mp hχ _

/-- A unitary Hecke character (`χ.shift = 0`) satisfies `‖χ.localHeckeCharVal v‖ ≤ 1` at every
finite place `v`. -/
theorem norm_localHeckeCharVal_le_one {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) :
    ‖χ.localHeckeCharVal v‖ ≤ 1 := by
  by_cases hv : χ.conductorExponent v = 0
  · exact (norm_localHeckeCharVal_eq_one hχ hv).le
  · simp [hv]

/-- The trivial Hecke character has `localHeckeCharVal 1 v = 1` at every finite place `v`. -/
@[simp]
theorem localHeckeCharVal_one (v : HeightOneSpectrum (𝓞 K)) :
    (1 : HeckeCharacter K).localHeckeCharVal v = 1 := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hu' := (v.isUniformizer_iff_valued_eq_exp_neg_one).mp hu
  rw [localHeckeCharVal_eq_finiteComponent (conductorExponent_one v) hu', finiteComponent_one]
  rfl

/-- At an unramified finite place `v`, inverting a Hecke character inverts its local value. -/
@[simp]
theorem localHeckeCharVal_inv (χ : HeckeCharacter K) {v : HeightOneSpectrum (𝓞 K)}
    (hv : χ.conductorExponent v = 0) :
    χ⁻¹.localHeckeCharVal v = (χ.localHeckeCharVal v)⁻¹ := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hu' := (v.isUniformizer_iff_valued_eq_exp_neg_one).mp hu
  have hv' : χ⁻¹.conductorExponent v = 0 := by rw [conductorExponent_inv, hv]
  rw [localHeckeCharVal_eq_finiteComponent hv hu',
    localHeckeCharVal_eq_finiteComponent hv' hu', finiteComponent_apply, finiteComponent_apply]
  have hmul := congrArg
    (fun f : HeckeCharacter K ↦ (f (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) : ℂ))
    (inv_mul_cancel χ)
  rw [ContinuousMonoidHom.mul_apply, Units.val_mul, ContinuousMonoidHom.coe_one, Pi.one_apply,
    Units.val_one] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

/-- At a finite place unramified for both `χ` and `ψ`, `localHeckeCharVal` is multiplicative. -/
theorem localHeckeCharVal_mul {χ ψ : HeckeCharacter K} {v : HeightOneSpectrum (𝓞 K)}
    (hχ : χ.conductorExponent v = 0) (hψ : ψ.conductorExponent v = 0) :
    (χ * ψ).localHeckeCharVal v = χ.localHeckeCharVal v * ψ.localHeckeCharVal v := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hu' := (v.isUniformizer_iff_valued_eq_exp_neg_one).mp hu
  have hmul : (χ * ψ).conductorExponent v = 0 := by
    have hle := conductorExponent_mul_le χ ψ v
    rw [hχ, hψ, max_self] at hle
    exact Nat.le_zero.mp hle
  rw [localHeckeCharVal_eq_finiteComponent hmul hu',
    localHeckeCharVal_eq_finiteComponent hχ hu',
    localHeckeCharVal_eq_finiteComponent hψ hu', finiteComponent_mul]
  simp

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace HeckeAnalytic

open TauCeti.GlobalNumberFields IsDedekindDomain TemperedDistribution
open scoped NumberField nonZeroDivisors

section LocalDiracComb

variable {K : Type*} [Field K] [NumberField K]

/-- The local Dirac comb `D_{χ,𝔭}` attached to a unitary Hecke character `χ` (`χ.shift = 0`),
an unramified finite prime `v` (`χ.conductorExponent v = 0`), and a real shift `σ : ℝ`, as a
tempered distribution in `𝓢'(ℝ, ℂ)`. -/
def localDiracComb (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0) (σ : ℝ) : 𝓢'(ℝ, ℂ) :=
  geometricDiracComb (Ideal.absNorm v.asIdeal : ℝ)
    (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    (χ.localHeckeCharVal v)
    (HeckeCharacter.norm_localHeckeCharVal_eq_one hχ hv).le
    σ

/-- Definitional identification of `localDiracComb` with `geometricDiracComb`. -/
theorem localDiracComb_def (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0) (σ : ℝ) :
    localDiracComb χ hχ v hv σ =
      geometricDiracComb (Ideal.absNorm v.asIdeal : ℝ)
        (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
        (χ.localHeckeCharVal v)
        (HeckeCharacter.norm_localHeckeCharVal_eq_one hχ hv).le
        σ := by
  rfl

/-- Evaluation of the local Dirac comb `localDiracComb` on a Schwartz function `f : 𝓢(ℝ, ℂ)`. -/
@[simp, grind =]
theorem localDiracComb_apply (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0) (σ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    localDiracComb χ hχ v hv σ f =
      ∑' m : ℕ, (χ.localHeckeCharVal v) ^ (m + 1) *
        (((Ideal.absNorm v.asIdeal : ℝ) ^ (((m + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) *
        f ((Ideal.absNorm v.asIdeal : ℝ) ^ (m + 1)) := by
  rw [localDiracComb_def, geometricDiracComb_apply]
  refine tsum_congr fun m ↦ ?_
  rw [← Real.rpow_natCast (Ideal.absNorm v.asIdeal : ℝ) (m + 1),
    ← Real.rpow_mul (Nat.cast_nonneg _)]

/-- Evaluation of `localDiracComb` expressed directly via any uniformizer `u` of `K_v`. -/
theorem localDiracComb_apply_of_uniformizer (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0) (σ : ℝ)
    {u : (v.adicCompletion K)ˣ} (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1))
    (f : 𝓢(ℝ, ℂ)) :
    localDiracComb χ hχ v hv σ f =
      ∑' m : ℕ, (χ.finiteComponent v u : ℂ) ^ (m + 1) *
        (((Ideal.absNorm v.asIdeal : ℝ) ^ (((m + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) *
        f ((Ideal.absNorm v.asIdeal : ℝ) ^ (m + 1)) := by
  rw [localDiracComb_apply, HeckeCharacter.localHeckeCharVal_eq_finiteComponent hv hu]

/-- Evaluation of `localDiracComb` expressed via `HeckeCharacter.idealCharacter`. -/
theorem localDiracComb_apply_idealCharacter (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0)
    (I : idealsPrimeTo ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = v.asIdeal)
    (σ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    localDiracComb χ hχ v hv σ f =
      ∑' m : ℕ, (χ.idealCharacter I : ℂ) ^ (m + 1) *
        (((Ideal.absNorm v.asIdeal : ℝ) ^ (((m + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) *
        f ((Ideal.absNorm v.asIdeal : ℝ) ^ (m + 1)) := by
  rw [localDiracComb_apply, HeckeCharacter.localHeckeCharVal_eq_idealCharacter χ I v hI]

/-- Decay estimate for `localDiracComb`: if `‖f x‖ ≤ A * |x| ^ (-(σ + 2))` for `|x| ≥ 1`, then
`‖localDiracComb χ hχ v hv σ f‖ ≤ A / ((Ideal.absNorm v.asIdeal : ℝ) ^ 2 - 1)`. -/
theorem norm_localDiracComb_apply_le_of_decay {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {v : HeightOneSpectrum (𝓞 K)} (hv : χ.conductorExponent v = 0) {σ A : ℝ}
    {f : 𝓢(ℝ, ℂ)} (hf : ∀ x : ℝ, 1 ≤ |x| → ‖f x‖ ≤ A * |x| ^ (-(σ + 2))) :
    ‖localDiracComb χ hχ v hv σ f‖ ≤ A / ((Ideal.absNorm v.asIdeal : ℝ) ^ 2 - 1) :=
  norm_geometricDiracComb_apply_le_of_decay
    (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    (HeckeCharacter.norm_localHeckeCharVal_eq_one hχ hv).le hf

/-- Explicit Schwartz-seminorm bound for `localDiracComb`. -/
theorem norm_localDiracComb_apply_le_seminorm (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0) (σ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ‖localDiracComb χ hχ v hv σ f‖ ≤
      SchwartzMap.seminorm ℝ ⌈max 0 (σ + 2)⌉₊ 0 f /
        ((Ideal.absNorm v.asIdeal : ℝ) ^ 2 - 1) :=
  norm_geometricDiracComb_apply_le_seminorm
    (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    (HeckeCharacter.norm_localHeckeCharVal_eq_one hχ hv).le σ f

/-- Unconditional convergence of the formal Dirac delta series to `localDiracComb` in the
pointwise-convergence topology on `𝓢'(ℝ, ℂ)`. -/
theorem hasSum_localDiracComb_delta (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0) (σ : ℝ) :
    HasSum
      (fun m : ℕ ↦
        ((χ.localHeckeCharVal v) ^ (m + 1) *
          (((Ideal.absNorm v.asIdeal : ℝ) ^ (((m + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ)) •
          delta ((Ideal.absNorm v.asIdeal : ℝ) ^ (m + 1)))
      (localDiracComb χ hχ v hv σ) := by
  have hsum := hasSum_geometricDiracComb_delta (Ideal.absNorm v.asIdeal : ℝ)
    (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    (χ.localHeckeCharVal v)
    (HeckeCharacter.norm_localHeckeCharVal_eq_one hχ hv).le
    σ
  refine hsum.congr_fun fun m ↦ ?_
  rw [← Real.rpow_natCast (Ideal.absNorm v.asIdeal : ℝ) (m + 1),
    ← Real.rpow_mul (Nat.cast_nonneg _)]

end LocalDiracComb

/-- Non-vacuity witness over `ℚ`: for the trivial Hecke character `χ = 1` and the prime `v` of
`𝓞 ℚ` above `2`, `localDiracComb` is nonzero. -/
theorem localDiracComb_rat_one_two_ne_zero :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (1 : HeckeCharacter ℚ).conductorExponent v = 0),
      Ideal.absNorm v.asIdeal = 2 ∧
      localDiracComb (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one v hv 0 =
        geometricDiracComb 2 (by norm_num) 1 (by norm_num) 0 ∧
      localDiracComb (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one v hv 0 ≠ 0 := by
  obtain ⟨v, hv_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  have h_eq : localDiracComb (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one v
      (HeckeCharacter.conductorExponent_one v) 0 =
      geometricDiracComb 2 (by norm_num) 1 (by norm_num) 0 := by
    ext f
    simp [localDiracComb_apply, geometricDiracComb_apply, hv_norm]
  refine ⟨v, HeckeCharacter.conductorExponent_one v, hv_norm, h_eq, ?_⟩
  rw [h_eq]
  exact geometricDiracComb_two_one_zero_ne_zero

/-! ### Part C: Local Euler Factor, Logarithmic Derivative, Series, and Residues -/

open Filter Topology

/-- The local Euler factor `(1 - c * q ^ (-s))⁻¹` at `s : ℂ` for a base `q : ℝ` and unitary/sub-unit
parameter `c : ℂ`. -/
def localEulerFactor (q : ℝ) (c : ℂ) (s : ℂ) : ℂ :=
  (1 - c * (q : ℂ) ^ (-s))⁻¹

/-- Definitional formula for `localEulerFactor`. -/
theorem localEulerFactor_def (q : ℝ) (c : ℂ) (s : ℂ) :
    localEulerFactor q c s = (1 - c * (q : ℂ) ^ (-s))⁻¹ := by
  rfl

/-- For `1 < q`, `‖c‖ ≤ 1`, and `0 < s.re`, the local ratio `c * q ^ (-s)` lies strictly inside
the unit disc. -/
theorem norm_mul_cpow_neg_lt_one {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖c * (q : ℂ) ^ (-s)‖ < 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
  have hpow_lt : q ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)
  have hpow_nn : 0 ≤ q ^ (-s.re) := Real.rpow_nonneg hq0.le _
  exact (mul_le_mul_of_nonneg_right hc hpow_nn).trans_lt (by simpa using hpow_lt)

/-- On `0 < s.re`, `1 - c * q ^ (-s)` is nonzero whenever `1 < q` and `‖c‖ ≤ 1`. -/
theorem one_sub_mul_cpow_neg_ne_zero {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    1 - c * (q : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have hlt := norm_mul_cpow_neg_lt_one hq hc hs
  rw [sub_eq_zero] at h
  rw [← h, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- On `0 < s.re`, `localEulerFactor q c s` is nonzero whenever `1 < q` and `‖c‖ ≤ 1`. -/
theorem localEulerFactor_ne_zero {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    localEulerFactor q c s ≠ 0 := by
  rw [localEulerFactor_def]
  exact inv_ne_zero (one_sub_mul_cpow_neg_ne_zero hq hc hs)

/-- Geometric series expansion of `localEulerFactor q c s` on `0 < s.re`. -/
theorem hasSum_localEulerFactor {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun m : ℕ ↦ (c * (q : ℂ) ^ (-s)) ^ m) (localEulerFactor q c s) := by
  rw [localEulerFactor_def]
  exact hasSum_geometric_of_norm_lt_one (norm_mul_cpow_neg_lt_one hq hc hs)

private lemma hasDerivAt_one_sub_mul_cpow_neg {q : ℝ} (hq : 1 < q) (c : ℂ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ 1 - c * (q : ℂ) ^ (-z))
      ((Real.log q : ℂ) * c * (q : ℂ) ^ (-s)) s := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hpow := (hasDerivAt_neg s).const_cpow (Or.inl hqc)
  have hmul := (hpow.const_mul c).const_sub (1 : ℂ)
  refine hmul.congr_deriv ?_
  rw [← Complex.ofReal_log hq0.le]
  ring

private lemma analyticAt_one_sub_mul_cpow_neg {q : ℝ} (hq : 1 < q) (c : ℂ) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ 1 - c * (q : ℂ) ^ (-z)) s := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ 1 - c * (q : ℂ) ^ (-z)) :=
    fun z ↦ (hasDerivAt_one_sub_mul_cpow_neg hq c z).differentiableAt
  exact hdiff.analyticAt s

/-- `localEulerFactor q c` is analytic wherever `1 - c * q ^ (-s) ≠ 0`. -/
theorem analyticAt_localEulerFactor {q : ℝ} (hq : 1 < q) (c : ℂ) {s : ℂ}
    (hden : 1 - c * (q : ℂ) ^ (-s) ≠ 0) :
    AnalyticAt ℂ (localEulerFactor q c) s := by
  have hfun : localEulerFactor q c = fun z : ℂ ↦ (1 - c * (q : ℂ) ^ (-z))⁻¹ :=
    funext (localEulerFactor_def q c)
  rw [hfun]
  exact (analyticAt_one_sub_mul_cpow_neg hq c s).inv hden

/-- Exact closed form for the logarithmic derivative of `localEulerFactor q c`:
`L_v'(s) / L_v(s) = -(Real.log q : ℂ) * c * q ^ (-s) / (1 - c * q ^ (-s))`. -/
theorem logDeriv_localEulerFactor_eq {q : ℝ} (hq : 1 < q) (c : ℂ) {s : ℂ}
    (hden : 1 - c * (q : ℂ) ^ (-s) ≠ 0) :
    logDeriv (localEulerFactor q c) s =
      -(Real.log q : ℂ) * c * (q : ℂ) ^ (-s) / (1 - c * (q : ℂ) ^ (-s)) := by
  have hfun : localEulerFactor q c = (fun z : ℂ ↦ 1 - c * (q : ℂ) ^ (-z))⁻¹ :=
    funext (localEulerFactor_def q c)
  have hderiv := (hasDerivAt_one_sub_mul_cpow_neg hq c s).inv hden
  rw [logDeriv_apply, hfun, hderiv.deriv, Pi.inv_apply]
  field_simp [hden]

/-- Alternative closed form of `logDeriv (localEulerFactor q c) s` in terms of
`1 - (1 - c * q ^ (-s))⁻¹`. -/
theorem logDeriv_localEulerFactor_eq_one_sub_inv {q : ℝ} (hq : 1 < q) (c : ℂ) {s : ℂ}
    (hden : 1 - c * (q : ℂ) ^ (-s) ≠ 0) :
    logDeriv (localEulerFactor q c) s =
      (Real.log q : ℂ) * (1 - (1 - c * (q : ℂ) ^ (-s))⁻¹) := by
  rw [logDeriv_localEulerFactor_eq hq c hden]
  field_simp [hden]
  ring

/-- Bridge to `(1 - exp (2 * π * I * z))⁻¹`: for `c = exp (-I * θ)`, setting
`z = (I * s * log q - θ) / (2 * π)` gives `c * q ^ (-s) = exp (2 * π * I * z)` and expresses
`logDeriv (localEulerFactor q c) s` directly in terms of `(1 - exp (2 * π * I * z))⁻¹`. -/
theorem logDeriv_localEulerFactor_exp_eq {q : ℝ} (hq : 1 < q) (θ : ℝ) {s : ℂ}
    (hden : 1 - Complex.exp (-Complex.I * θ) * (q : ℂ) ^ (-s) ≠ 0) :
    let z : ℂ := (Complex.I * s * (Real.log q : ℂ) - (θ : ℂ)) / (2 * Real.pi)
    Complex.exp (-Complex.I * θ) * (q : ℂ) ^ (-s) = Complex.exp (2 * Real.pi * Complex.I * z) ∧
      logDeriv (localEulerFactor q (Complex.exp (-Complex.I * θ))) s =
        (Real.log q : ℂ) * (1 - (1 - Complex.exp (2 * Real.pi * Complex.I * z))⁻¹) := by
  intro z
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hexp_eq : Complex.exp (-Complex.I * θ) * (q : ℂ) ^ (-s) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [Complex.cpow_def_of_ne_zero hqc, ← Complex.exp_add, ← Complex.ofReal_log hq0.le]
    congr 1
    dsimp [z]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
    ring_nf
    simp [Complex.I_sq]
    ring
  refine ⟨hexp_eq, ?_⟩
  rw [logDeriv_localEulerFactor_eq_one_sub_inv hq _ hden, hexp_eq]

/-- Dirichlet-series expansion of the logarithmic derivative `logDeriv (localEulerFactor q c)` on
the right half-plane `0 < s.re`. -/
theorem hasSum_logDeriv_localEulerFactor {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    HasSum
      (fun m : ℕ ↦ -(Real.log q : ℂ) * c ^ (m + 1) * (q : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s))
      (logDeriv (localEulerFactor q c) s) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hden := one_sub_mul_cpow_neg_ne_zero hq hc hs
  rw [logDeriv_localEulerFactor_eq hq c hden]
  have hgeom := (hasSum_geometric_of_norm_lt_one (norm_mul_cpow_neg_lt_one hq hc hs)).mul_left
    (-(Real.log q : ℂ) * c * (q : ℂ) ^ (-s))
  have hval : -(Real.log q : ℂ) * c * (q : ℂ) ^ (-s) * (1 - c * (q : ℂ) ^ (-s))⁻¹ =
      -(Real.log q : ℂ) * c * (q : ℂ) ^ (-s) / (1 - c * (q : ℂ) ^ (-s)) := by
    rw [div_eq_mul_inv]
  rw [hval] at hgeom
  refine hgeom.congr_fun fun m ↦ ?_
  have hpow : (q : ℂ) ^ (-s) * ((q : ℂ) ^ (-s)) ^ m = (q : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s) := by
    rw [← pow_succ', Complex.cpow_def_of_ne_zero hqc, Complex.cpow_def_of_ne_zero hqc,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc
    -(Real.log q : ℂ) * c ^ (m + 1) * (q : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s)
        = -(Real.log q : ℂ) * (c * c ^ m) * ((q : ℂ) ^ (-s) * ((q : ℂ) ^ (-s)) ^ m) := by
          rw [← pow_succ', hpow]
    _ = -(Real.log q : ℂ) * c * (q : ℂ) ^ (-s) * (c * (q : ℂ) ^ (-s)) ^ m := by
          rw [mul_pow]
          ring

/-- Specialization of `hasSum_logDeriv_localEulerFactor` to a unitary Hecke character `χ` at an
unramified finite prime `v` on `0 < s.re`. -/
theorem hasSum_logDeriv_localEulerFactor_hecke {K : Type*} [Field K] [NumberField K]
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {v : HeightOneSpectrum (𝓞 K)}
    (hv : χ.conductorExponent v = 0) {s : ℂ} (hs : 0 < s.re) :
    HasSum
      (fun m : ℕ ↦
        -(Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) * (χ.localHeckeCharVal v) ^ (m + 1) *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s))
      (logDeriv (localEulerFactor (Ideal.absNorm v.asIdeal : ℝ) (χ.localHeckeCharVal v)) s) := by
  simpa only [Complex.ofReal_natCast] using hasSum_logDeriv_localEulerFactor
    (q := (Ideal.absNorm v.asIdeal : ℝ))
    (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    (HeckeCharacter.norm_localHeckeCharVal_eq_one hχ hv).le hs

/-- Away from the poles (`1 - c * q ^ (-s) ≠ 0`), `logDeriv (localEulerFactor q c)` is analytic. -/
theorem analyticAt_logDeriv_localEulerFactor {q : ℝ} (hq : 1 < q) (c : ℂ) {s : ℂ}
    (hden : 1 - c * (q : ℂ) ^ (-s) ≠ 0) :
    AnalyticAt ℂ (logDeriv (localEulerFactor q c)) s := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hcont : ContinuousAt (fun z : ℂ ↦ 1 - c * (q : ℂ) ^ (-z)) s :=
    (analyticAt_one_sub_mul_cpow_neg hq c s).continuousAt
  have hev : logDeriv (localEulerFactor q c) =ᶠ[𝓝 s]
      fun z : ℂ ↦ -(Real.log q : ℂ) * c * (q : ℂ) ^ (-z) / (1 - c * (q : ℂ) ^ (-z)) := by
    filter_upwards [hcont.eventually_ne hden] with z hz
    exact logDeriv_localEulerFactor_eq hq c hz
  have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (q : ℂ) ^ (-z)) s :=
    (analyticAt_const (v := (q : ℂ))).cpow analyticAt_id.neg
      (Complex.ofReal_mem_slitPlane.mpr hq0)
  have hnum_an : AnalyticAt ℂ (fun z : ℂ ↦ -(Real.log q : ℂ) * c * (q : ℂ) ^ (-z)) s :=
    analyticAt_const.mul hpow_an
  exact (hnum_an.div (analyticAt_one_sub_mul_cpow_neg hq c s) hden).congr hev.symm

private lemma tendsto_sub_mul_logDeriv_localEulerFactor {q : ℝ} (hq : 1 < q) {c s₀ : ℂ}
    (hs₀ : c * (q : ℂ) ^ (-s₀) = 1) :
    (∀ᶠ s in 𝓝[≠] s₀, DifferentiableAt ℂ (logDeriv (localEulerFactor q c)) s) ∧
      Tendsto (fun s : ℂ ↦ (s - s₀) * logDeriv (localEulerFactor q c) s) (𝓝[≠] s₀) (𝓝 (-1)) := by
  let den : ℂ → ℂ := fun z ↦ 1 - c * (q : ℂ) ^ (-z)
  have hden0 : den s₀ = 0 := by simp [den, hs₀]
  have hderiv : HasDerivAt den (Real.log q : ℂ) s₀ := by
    simpa [hs₀, mul_assoc] using hasDerivAt_one_sub_mul_cpow_neg hq c s₀
  have hlog_ne : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  have hslope : Tendsto (slope den s₀) (𝓝[≠] s₀) (𝓝 (Real.log q : ℂ)) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hslope_ne : ∀ᶠ s in 𝓝[≠] s₀, slope den s₀ s ≠ 0 :=
    hslope.eventually_ne hlog_ne
  have hden_ne : ∀ᶠ s in 𝓝[≠] s₀, den s ≠ 0 := by
    filter_upwards [hslope_ne, self_mem_nhdsWithin] with s hsl hsne hzero
    apply hsl
    simp [slope, den, hzero, hden0]
  have hdiff : ∀ᶠ s in 𝓝[≠] s₀, DifferentiableAt ℂ (logDeriv (localEulerFactor q c)) s := by
    filter_upwards [hden_ne] with s hs
    exact (analyticAt_logDeriv_localEulerFactor hq c hs).differentiableAt
  have hpow_cont : ContinuousAt (fun z : ℂ ↦ -(Real.log q : ℂ) * c * (q : ℂ) ^ (-z)) s₀ := by
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    exact continuousAt_const.mul (continuousAt_id.neg.const_cpow (Or.inl hqc))
  have hnum_tend : Tendsto (fun z : ℂ ↦ -(Real.log q : ℂ) * c * (q : ℂ) ^ (-z))
      (𝓝[≠] s₀) (𝓝 (-(Real.log q : ℂ))) := by
    have h0 : -(Real.log q : ℂ) * c * (q : ℂ) ^ (-s₀) = -(Real.log q : ℂ) := by
      rw [mul_assoc, hs₀, mul_one]
    have ht : Tendsto (fun z : ℂ ↦ -(Real.log q : ℂ) * c * (q : ℂ) ^ (-z))
        (𝓝[≠] s₀) (𝓝 (-(Real.log q : ℂ) * c * (q : ℂ) ^ (-s₀))) :=
      hpow_cont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at ht
  have hlim_div : Tendsto (fun s : ℂ ↦
      (-(Real.log q : ℂ) * c * (q : ℂ) ^ (-s)) / slope den s₀ s)
      (𝓝[≠] s₀) (𝓝 (-1)) := by
    have hq1 : -(Real.log q : ℂ) / (Real.log q : ℂ) = -1 := by
      rw [neg_div, div_self hlog_ne]
    rw [← hq1]
    exact hnum_tend.div hslope hlog_ne
  refine ⟨hdiff, hlim_div.congr' ?_⟩
  filter_upwards [hden_ne, self_mem_nhdsWithin] with s hs hsne
  have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hsne
  rw [logDeriv_localEulerFactor_eq hq c hs]
  have hsl : slope den s₀ s = den s / (s - s₀) := by
    rw [slope_def_field, hden0, sub_zero]
  rw [hsl]
  change (-(Real.log q : ℂ) * c * (q : ℂ) ^ (-s)) / (den s / (s - s₀)) =
    (s - s₀) * (-(Real.log q : ℂ) * c * (q : ℂ) ^ (-s) / den s)
  field_simp [hsub_ne, hs]

private lemma tendsto_sub_mul_mul_logDeriv_localEulerFactor {q : ℝ} (hq : 1 < q) {c : ℂ}
    {Φ : ℂ → ℂ} {s₀ : ℂ} (hΦ : AnalyticAt ℂ Φ s₀) (hs₀ : c * (q : ℂ) ^ (-s₀) = 1) :
    Tendsto (fun s ↦ (s - s₀) * (Φ s * logDeriv (localEulerFactor q c) s))
      (𝓝[≠] s₀) (𝓝 (-Φ s₀)) := by
  obtain ⟨_, hlim⟩ := tendsto_sub_mul_logDeriv_localEulerFactor hq hs₀
  have hΦ_t : Tendsto Φ (𝓝[≠] s₀) (𝓝 (Φ s₀)) :=
    hΦ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun s ↦ (s - s₀) * (Φ s * logDeriv (localEulerFactor q c) s))
      (𝓝[≠] s₀) (𝓝 (Φ s₀ * -1)) :=
    (hΦ_t.mul hlim).congr (fun s ↦ by ring)
  simpa using hmul

/-- For any function `Φ` analytic at `s₀`, the product `Φ * logDeriv (localEulerFactor q c)` is
meromorphic at `s₀`. -/
theorem meromorphicAt_mul_logDeriv_localEulerFactor {q : ℝ} (hq : 1 < q) (c : ℂ)
    {Φ : ℂ → ℂ} {s₀ : ℂ} (hΦ : AnalyticAt ℂ Φ s₀) :
    MeromorphicAt (fun s ↦ Φ s * logDeriv (localEulerFactor q c) s) s₀ := by
  by_cases hden : 1 - c * (q : ℂ) ^ (-s₀) = 0
  · have hs₀ : c * (q : ℂ) ^ (-s₀) = 1 := (sub_eq_zero.mp hden).symm
    obtain ⟨hdiff, _⟩ := tendsto_sub_mul_logDeriv_localEulerFactor hq hs₀
    have hΦ_diff : ∀ᶠ s in 𝓝[≠] s₀, DifferentiableAt ℂ Φ s :=
      nhdsWithin_le_nhds (hΦ.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    have hdiff_prod : ∀ᶠ s in 𝓝[≠] s₀,
        DifferentiableAt ℂ (fun s ↦ Φ s * logDeriv (localEulerFactor q c) s) s := by
      filter_upwards [hΦ_diff, hdiff] with s h1 h2
      exact h1.mul h2
    exact TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff_prod
      (tendsto_sub_mul_mul_logDeriv_localEulerFactor hq hΦ hs₀)
  · exact (hΦ.mul (analyticAt_logDeriv_localEulerFactor hq c hden)).meromorphicAt

/-- Residue of `Φ * logDeriv (localEulerFactor q c)` at a pole `s₀` where `c * q ^ (-s₀) = 1`:
since `localEulerFactor q c` has a simple pole at `s₀`, its logarithmic derivative has residue
`-1`, so the residue against `Φ` is `-Φ s₀`. -/
theorem residue_mul_logDeriv_localEulerFactor {q : ℝ} (hq : 1 < q) {c : ℂ} {Φ : ℂ → ℂ}
    {s₀ : ℂ} (hΦ : AnalyticAt ℂ Φ s₀) (hs₀ : c * (q : ℂ) ^ (-s₀) = 1) :
    TauCeti.Contour.residue (fun s ↦ Φ s * logDeriv (localEulerFactor q c) s) s₀ = -Φ s₀ :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_mul_logDeriv_localEulerFactor hq c hΦ)
    (tendsto_sub_mul_mul_logDeriv_localEulerFactor hq hΦ hs₀)

/-- Residue of `Φ * logDeriv (localEulerFactor q c)` at a regular point (`1 - c * q ^ (-s₀) ≠ 0`)
vanishes. -/
theorem residue_mul_logDeriv_localEulerFactor_of_ne {q : ℝ} (hq : 1 < q) (c : ℂ)
    {Φ : ℂ → ℂ} {s₀ : ℂ} (hΦ : AnalyticAt ℂ Φ s₀) (hden : 1 - c * (q : ℂ) ^ (-s₀) ≠ 0) :
    TauCeti.Contour.residue (fun s ↦ Φ s * logDeriv (localEulerFactor q c) s) s₀ = 0 :=
  TauCeti.Contour.residue_eq_zero_of_analyticAt
    (hΦ.mul (analyticAt_logDeriv_localEulerFactor hq c hden))

/-- Residue of `logDeriv (localEulerFactor q c)` alone at a pole `c * q ^ (-s₀) = 1` is `-1`. -/
theorem residue_logDeriv_localEulerFactor {q : ℝ} (hq : 1 < q) {c s₀ : ℂ}
    (hs₀ : c * (q : ℂ) ^ (-s₀) = 1) :
    TauCeti.Contour.residue (logDeriv (localEulerFactor q c)) s₀ = -1 := by
  simpa using residue_mul_logDeriv_localEulerFactor hq (Φ := fun _ ↦ (1 : ℂ))
    analyticAt_const hs₀

/-- Pole characterization for unitary parameter `c = exp (-I * θ)`: `c * q ^ (-s₀) = 1` holds
if and only if `s₀ = (-I * θ + 2πi k) / log q` for some `k : ℤ`. -/
theorem mul_cpow_neg_eq_one_iff {q : ℝ} (hq : 1 < q) (θ : ℝ) (s₀ : ℂ) :
    Complex.exp (-Complex.I * θ) * (q : ℂ) ^ (-s₀) = 1 ↔
      ∃ k : ℤ, s₀ = (-Complex.I * θ + 2 * Real.pi * Complex.I * k) / (Real.log q : ℂ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hlog : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  rw [Complex.cpow_def_of_ne_zero hqc, ← Complex.exp_add, Complex.exp_eq_one_iff,
    ← Complex.ofReal_log hq0.le]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    apply eq_div_of_mul_eq hlog
    push_cast
    linear_combination -hk
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    field_simp [hlog]
    push_cast
    ring

/-- Concrete pole-residue witness for `q = 2`, `c = 1`, `s₀ = 0`. -/
theorem residue_logDeriv_localEulerFactor_two_one_zero :
    TauCeti.Contour.residue (logDeriv (localEulerFactor 2 1)) 0 = -1 :=
  residue_logDeriv_localEulerFactor (q := 2) (by norm_num) (by simp)

/-- Concrete pole-residue witness for `q = 2`, `c = -1`, `s₀ = I * π / log 2`. -/
theorem residue_logDeriv_localEulerFactor_two_neg_one :
    TauCeti.Contour.residue (logDeriv (localEulerFactor 2 (-1)))
      (Complex.I * Real.pi / Real.log 2) = -1 := by
  refine residue_logDeriv_localEulerFactor (q := 2) (by norm_num) ?_
  have hlog2 : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have h2 : ((2 : ℝ) : ℂ) ≠ 0 := by norm_num
  rw [Complex.cpow_def_of_ne_zero h2, ← Complex.ofReal_log (by norm_num)]
  have harg : (Real.log 2 : ℂ) * -(Complex.I * Real.pi / Real.log 2) = -(Real.pi * Complex.I) := by
    field_simp [hlog2]
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

end HeckeAnalytic
