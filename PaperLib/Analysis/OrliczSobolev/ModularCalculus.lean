module

public import PaperLib.Analysis.OrliczSobolev.Duality
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Convex.Uniform.Rpow

/-!
# Orlicz Modular Calculus, Clarkson Uniform Convexity, and Nemytskii Operators

Measure-space calculus on Bochner–Orlicz spaces `OrliczSpace F Φ μ` over an arbitrary measure space
`(α, μ)`: the converse Riesz–Fischer almost-everywhere majorant theorem, Clarkson's midpoint
inequality for Lamperti-convex $N$-functions (`t ↦ Φ (√t)` convex on `[0, ∞)`), uniform convexity
of `OrliczSpace ℝ Φ μ` and of `ℓ²` products `WithLp 2 (X × Y)`, full-space Riesz representation on
`OrliczSpace F Φ μ` under global `Δ₂`, norm continuity of the Nemytskii derivative operator
`u ↦ (x ↦ u x * a |u x|)` into `OrliczSpace ℝ (nComplement Φ) ν`, $C^1$ Fréchet differentiability
of `OrliczSpace.modularFunctional`, and sharpness/non-vacuity witnesses for power-law densities on
`(ℝ, volume)`. All declarations in this module are proved under standard Lean axioms.

## Main declarations
* `OrliczSpace.integrable_comp_norm_of_delta2`,
  `OrliczSpace.exists_subseq_ae_tendsto_and_dominated`.
* `IsNFunction.clarkson_midpoint_le_of_convexOn_sqrt`, `OrliczSpace.uniformConvexSpace`,
  `OrliczSpace.uniformConvexSpace_withLp_two_prod`.
* `OrliczSpace.exists_orliczPairing_eq_of_delta2`,
  `OrliczSpace.integral_orlicz_le_rpow_of_norm_le`.
* `OrliczSpace.memOrlicz_nemytskii`, `OrliczSpace.nemytskii`, `OrliczSpace.nemytskii_def`,
  `OrliczSpace.coeFn_nemytskii`, `OrliczSpace.continuous_nemytskii`.
* `OrliczSpace.modularFunctional`, `OrliczSpace.modularFunctional_def`,
  `OrliczSpace.hasFDerivAt_modularFunctional`, `OrliczSpace.fderiv_modularFunctional_apply`,
  `OrliczSpace.contDiff_modularFunctional`.
* `convexOn_sqrt_rpow_div`, `not_convexOn_sqrt_rpow_div_of_lt_two`,
  `OrliczSpace.exists_modularFunctional_fderiv_eq_one`.
-/

@[expose] public noncomputable section
open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace MeasureTheory

section ConverseRieszFischerAndUniformConvexity

private lemma nFunction_sum_div_le_one {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {N : ℕ} {a r : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hsum : ∑ k ∈ Finset.range N, r k ≤ 1) :
    Φ (∑ k ∈ Finset.range N, a k) ≤ ∑ k ∈ Finset.range N, r k * Φ (a k / r k) := by
  let w : Option (Fin N) → ℝ := fun | none => 1 - ∑ k ∈ Finset.range N, r k | some i => r i
  let p : Option (Fin N) → ℝ := fun | none => 0 | some i => a i / r i
  have hc := hΦ.convexOn.map_sum_le (w := w) (p := p)
    (by rintro (_ | i) _; · exact sub_nonneg.2 hsum
        · exact (hr i).le)
    (by rw [Fintype.sum_option, Fin.sum_univ_eq_sum_range]; exact sub_add_cancel 1 _)
    (fun _ _ ↦ Set.mem_univ _)
  simp only [Fintype.sum_option, smul_eq_mul, w, p, mul_zero, zero_add, hΦ.map_zero] at hc
  have harg : (∑ i : Fin N, r i * (a i / r i)) = ∑ k ∈ Finset.range N, a k :=
    (Fin.sum_univ_eq_sum_range (fun k ↦ r k * (a k / r k)) N).trans
      (Finset.sum_congr rfl fun k _ ↦ mul_div_cancel₀ _ (hr k).ne')
  rwa [harg, Fin.sum_univ_eq_sum_range (fun k ↦ r k * Φ (a k / r k)) N] at hc

/-- Under global `Δ₂`, every `MemOrlicz` map `f : α → F` has Bochner-integrable modular profile
`x ↦ Φ ‖f x‖`. -/
theorem OrliczSpace.integrable_comp_norm_of_delta2 {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) {μ : Measure α} {f : α → F}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) : Integrable (fun x ↦ Φ ‖f x‖) μ :=
  (lintegral_ofReal_ne_top_iff_integrable
    (hΦ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm)
    (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).1 <| by
    rw [lintegral_congr fun x ↦ by rw [← coe_nnNorm, ← toYoungFunction_apply], ← orliczModular_def]
    exact ((eLuxemburgNorm_lt_top_iff_orliczModular_lt_top hΦ.isYoungFunction hΔ2
      hf.aestronglyMeasurable).1 hf.eLuxemburgNorm_lt_top).ne

/-- **Converse Riesz–Fischer majorant theorem for `OrliczSpace`**: every sequence converging in
Luxemburg norm admits a strictly increasing subsequence that converges `μ`-almost everywhere and
is dominated `μ`-almost everywhere by a nonnegative profile in `MemOrlicz`. -/
theorem OrliczSpace.exists_subseq_ae_tendsto_and_dominated {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {μ : Measure α}
    {f : ℕ → OrliczSpace F Φ μ} {f₀ : OrliczSpace F Φ μ} (htend : Tendsto f atTop (𝓝 f₀)) :
    ∃ (ns : ℕ → ℕ) (M : α → ℝ), StrictMono ns ∧ MemOrlicz (toYoungFunction Φ) M μ ∧
      (∀ x, 0 ≤ M x) ∧ (∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (f₀ x))) ∧
      (∀ᵐ x ∂μ, ‖f₀ x‖ ≤ M x) ∧ ∀ k, ∀ᵐ x ∂μ, ‖f (ns k) x‖ ≤ M x := by
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖f n - f₀‖ < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm] using hN n hn⟩
  choose N₀ hN₀ using hex
  let ns : ℕ → ℕ := Nat.rec (N₀ 0) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hns_mono : StrictMono ns :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left (ns k + 1) (N₀ (k + 1)))
  have hns_bd : ∀ k, ‖f (ns k) - f₀‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    rintro (_ | k); · exact (hN₀ 0 _ le_rfl).le
    · exact (hN₀ (k + 1) _ (le_max_right _ _)).le
  let u : ℕ → OrliczSpace F Φ μ := fun k ↦ f (ns k) - f₀
  let r : ℕ → ℝ≥0 := fun k ↦ (1 / 2 : ℝ≥0) ^ (k + 1)
  have hr : ∀ k, 0 < r k := fun _ ↦ by positivity
  have hu_le : ∀ k, ∫⁻ x, toYoungFunction Φ (‖u k x‖₊ / r k) ∂μ ≤ 1 := fun k ↦ by
    refine (eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction
      (OrliczSpace.aestronglyMeasurable (u k)) (hr k)).1 ?_
    rw [← OrliczSpace.enorm_def (u k), eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.1 (by simpa [u, r] using hns_bd k)
  have hsum_r : ∀ N, ∑ k ∈ Finset.range N, (r k : ℝ) ≤ 1 := fun N ↦ by
    have hg : ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity,
        show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
    have hs : ∑ k ∈ Finset.range N, (r k : ℝ) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [r, pow_succ']
    linarith
  have hmeas_part : ∀ N, Measurable fun x ↦ toYoungFunction Φ (∑ k ∈ Finset.range N, ‖u k x‖₊) :=
    fun N ↦ hΦ.out.isYoungFunction.measurable.comp <|
      Finset.measurable_sum _ fun k _ ↦ (OrliczSpace.stronglyMeasurable (u k)).nnNorm.measurable
  have hsup_le : ∫⁻ x, (⨆ N, toYoungFunction Φ (∑ k ∈ Finset.range N, ‖u k x‖₊)) ∂μ ≤ 1 := by
    rw [lintegral_iSup hmeas_part (fun _ _ hN _ ↦ hΦ.out.isYoungFunction.monotone
      (Finset.sum_le_sum_of_subset (Finset.range_mono hN)))]
    refine iSup_le fun N ↦ ?_
    let fterm : ℕ → α → ℝ≥0∞ := fun k x ↦ (r k : ℝ≥0∞) * toYoungFunction Φ (‖u k x‖₊ / r k)
    have hpt : ∀ x, toYoungFunction Φ (∑ k ∈ Finset.range N, ‖u k x‖₊) ≤
        ∑ k ∈ Finset.range N, fterm k x := fun x ↦ by
      have hc := nFunction_sum_div_le_one hΦ.out (N := N) (a := fun k ↦ ‖u k x‖)
        (r := fun k ↦ (r k : ℝ)) (fun k ↦ NNReal.coe_pos.2 (hr k)) (hsum_r N)
      rw [toYoungFunction_apply, NNReal.coe_sum]
      refine (ENNReal.ofReal_le_ofReal (by simpa using hc)).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (by positivity) (hΦ.out.nonneg _)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp [fterm]; rw [ENNReal.ofReal_mul (by positivity), toYoungFunction_apply,
          ENNReal.ofReal_coe_nnreal]; rfl
    refine ((lintegral_mono hpt).trans_eq <| by
      rw [lintegral_finsetSum (f := fterm) _ fun k _ ↦ (hΦ.out.isYoungFunction.measurable.comp
        (((OrliczSpace.stronglyMeasurable (u k)).nnNorm).measurable.div_const _)).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ lintegral_const_mul' _ _ ENNReal.coe_ne_top).trans <|
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (hu_le k) _).trans ?_
    simp only [mul_one, show ∑ k ∈ Finset.range N, (r k : ℝ≥0∞) =
      ((∑ k ∈ Finset.range N, r k : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
      ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one]
    exact hsum_r N
  have hae_sum : ∀ᵐ x ∂μ, Summable (fun k ↦ ‖u k x‖) := by
    filter_upwards [ae_lt_top (Measurable.iSup hmeas_part)
      (hsup_le.trans_lt ENNReal.one_lt_top).ne] with x hx
    lift (⨆ N, toYoungFunction Φ (∑ k ∈ Finset.range N, ‖u k x‖₊)) to ℝ≥0 using hx.ne with B hB
    obtain ⟨C, hC⟩ := eventually_atTop.1
      (ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.out.isYoungFunction.tendsto_atTop B)
    refine summable_of_sum_range_le (c := (C : ℝ)) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    by_contra hgt; push Not at hgt
    exact ((hC _ (NNReal.coe_lt_coe.1 (by simpa using hgt)).le).trans_le (hB ▸ le_iSup
      (fun N ↦ toYoungFunction Φ (∑ k ∈ Finset.range N, ‖u k x‖₊)) N)).false
  let S : α → ℝ := fun x ↦ ∑' k, ‖u k x‖
  have hS_nn : ∀ x, 0 ≤ S x := fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
  have hS_meas : AEStronglyMeasurable S μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (OrliczSpace.aestronglyMeasurable (u k)).norm)
    (hae_sum.mono fun _ hx ↦ hx.hasSum.tendsto_sum_nat)
  have hS_mem : MemOrlicz (toYoungFunction Φ) S μ := memOrlicz_iff.2 ⟨hS_meas,
    ((eLuxemburgNorm_le_one_iff hΦ.out.isYoungFunction hS_meas).2 <| by
      rw [orliczModular_def]; refine (lintegral_mono_ae (hae_sum.mono fun x hx ↦ ?_)).trans hsup_le
      have h1 : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖u k x‖₊) atTop (𝓝 ‖S x‖₊) := by
        rw [← NNReal.tendsto_coe, coe_nnNorm, Real.norm_of_nonneg (hS_nn x)]
        exact hx.hasSum.tendsto_sum_nat.congr fun N ↦ by simp [NNReal.coe_sum]
      exact le_of_tendsto' (by
        simpa [Function.comp_def, toYoungFunction_apply] using ((ENNReal.continuous_ofReal.comp
          (hΦ.out.continuous.comp NNReal.continuous_coe)).tendsto ‖S x‖₊).comp h1) fun N ↦
        le_iSup (fun N ↦ toYoungFunction Φ (∑ k ∈ Finset.range N, ‖u k x‖₊)) N).trans_lt
      ENNReal.one_lt_top⟩
  have hf0_mem : MemOrlicz (toYoungFunction Φ) (fun x ↦ ‖f₀ x‖) μ :=
    memOrlicz_iff.2 ⟨(OrliczSpace.aestronglyMeasurable f₀).norm, by
      rw [eLuxemburgNorm_congr_nnnorm_ae (g := (f₀ : α → F)) (Eventually.of_forall fun _ ↦ by simp)]
      exact OrliczSpace.eLuxemburgNorm_lt_top f₀⟩
  refine ⟨ns, fun x ↦ ‖f₀ x‖ + S x, hns_mono, hf0_mem.add hΦ.out.isYoungFunction hS_mem,
    fun x ↦ add_nonneg (norm_nonneg _) (hS_nn x), ?_,
    Eventually.of_forall fun x ↦ le_add_of_nonneg_right (hS_nn x), fun k ↦ ?_⟩
  · filter_upwards [hae_sum, ae_all_iff.2 fun k ↦ OrliczSpace.coeFn_sub (f (ns k)) f₀] with x hs hb
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (hs.tendsto_atTop_zero.congr fun k ↦ by rw [hb k, Pi.sub_apply])
  · filter_upwards [hae_sum, OrliczSpace.coeFn_sub (f (ns k)) f₀] with x hs hb
    have hle_S : ‖f (ns k) x - f₀ x‖ ≤ S x := by
      have h := hs.le_tsum k fun _ _ ↦ norm_nonneg _; rwa [hb, Pi.sub_apply] at h
    exact le_trans (by simpa [add_sub_cancel] using norm_add_le (f₀ x) (f (ns k) x - f₀ x))
      (add_le_add_right hle_S _)

/-- **Clarkson's midpoint inequality for Lamperti-convex $N$-functions**: if `t ↦ Φ (√t)` is convex
on `[0, ∞)`, then `Φ |(a + b) / 2| + Φ |(a - b) / 2| ≤ (Φ |a| + Φ |b|) / 2` for all `a, b : ℝ`. -/
theorem IsNFunction.clarkson_midpoint_le_of_convexOn_sqrt {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun t ↦ Φ (Real.sqrt t))) (a b : ℝ) :
    Φ |(a + b) / 2| + Φ |(a - b) / 2| ≤ (Φ |a| + Φ |b|) / 2 := by
  let ψ : ℝ → ℝ := fun t ↦ Φ (Real.sqrt t)
  have hsuper : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → ψ x + ψ y ≤ ψ (x + y) := fun {x y} hx hy ↦ by
    rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hp
    · simp [ψ, le_antisymm (by linarith) hx, le_antisymm (by linarith) hy, hΦ.map_zero]
    · have h1 := hconv.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hp.le) (div_nonneg hy hp.le)
        (div_nonneg hx hp.le) (by field_simp [hp.ne']; ring)
      have h2 := hconv.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hp.le) (div_nonneg hx hp.le)
        (div_nonneg hy hp.le) (by field_simp [hp.ne'])
      simp only [smul_eq_mul, mul_zero, zero_add, Real.sqrt_zero, hΦ.map_zero,
        div_mul_cancel₀ _ hp.ne'] at h1 h2
      have : (x / (x + y)) * ψ (x + y) + (y / (x + y)) * ψ (x + y) = ψ (x + y) := by
        rw [← add_mul, ← add_div, div_self hp.ne', one_mul]
      linarith [show ψ x ≤ _ from h1, show ψ y ≤ _ from h2]
  have hmid := hconv.2 (mem_Ici.2 (sq_nonneg a)) (mem_Ici.2 (sq_nonneg b))
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hs := hsuper (sq_nonneg ((a + b) / 2)) (sq_nonneg ((a - b) / 2))
  simp only [ψ, smul_eq_mul, show ((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 =
    1 / 2 * a ^ 2 + 1 / 2 * b ^ 2 by ring, Real.sqrt_sq_eq_abs] at hmid hs
  linarith

namespace OrliczSpace

/-- **Uniform convexity of `OrliczSpace ℝ Φ μ`** under two-sided Simonenko scaling (`1 < φm ≤ φp`)
and convexity of `t ↦ Φ (√t)` on `[0, ∞)`. -/
theorem uniformConvexSpace {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {φm φp : ℝ}
    (hφm : 1 < φm) (hφmp : φm ≤ φp) (hsc : HasScalingBounds Φ φm φp)
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun t ↦ Φ (Real.sqrt t))) :
    UniformConvexSpace (OrliczSpace ℝ Φ μ) where
  uniform_convex ε hε := by
    have hφm0 : 0 < φm := lt_trans zero_lt_one hφm
    have hφp0 : 0 < φp := lt_of_lt_of_le hφm0 hφmp
    have hΔ2 := hsc.satisfiesDelta2 hΦ.out hφmp
    let η : ℝ := min (ε / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
    have hηp_pos : 0 < η ^ φp := Real.rpow_pos_of_pos hη_pos φp
    have hηp_lt1 : η ^ φp < 1 :=
      Real.rpow_lt_one hη_pos.le ((min_le_right _ _).trans_lt (by norm_num)) hφp0
    have h1sub_lt1 : (1 - η ^ φp) ^ (1 / φp) < 1 :=
      Real.rpow_lt_one (by linarith) (by linarith) (one_div_pos.2 hφp0)
    let δ : ℝ := 2 * (1 - (1 - η ^ φp) ^ (1 / φp))
    refine ⟨δ, by dsimp [δ]; linarith, fun x hx y hy hxy ↦ ?_⟩
    let mplus : OrliczSpace ℝ Φ μ := (1 / 2 : ℝ) • (x + y)
    let mminus : OrliczSpace ℝ Φ μ := (1 / 2 : ℝ) • (x - y)
    have hnh : ∀ z : OrliczSpace ℝ Φ μ, ‖(1 / 2 : ℝ) • z‖ = (1 / 2 : ℝ) * ‖z‖ := fun z ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmp1 : ‖mplus‖ ≤ 1 := by dsimp [mplus]; rw [hnh]; linarith [norm_add_le x y]
    have hmm1 : ‖mminus‖ ≤ 1 := by dsimp [mminus]; rw [hnh]; linarith [norm_sub_le x y]
    have hmm_ge : η ≤ ‖mminus‖ := (min_le_left _ _).trans (by dsimp [mminus]; rw [hnh]; linarith)
    have hint1 : ∀ z : OrliczSpace ℝ Φ μ, ‖z‖ = 1 → ∫ a, Φ ‖z a‖ ∂μ ≤ 1 := fun z hz ↦ by
      have h := integral_le_simonenkoUpper_luxemburgNorm hΦ.out hφm0 hφmp hsc
        (OrliczSpace.memOrlicz z)
      rwa [← norm_def z, hz, simonenkoUpper_one] at h
    have hlow : ∀ z : OrliczSpace ℝ Φ μ, ‖z‖ ≤ 1 → ‖z‖ ^ φp ≤ ∫ a, Φ ‖z a‖ ∂μ := fun z hz ↦ by
      have h := simonenkoLower_luxemburgNorm_le_integral hΦ.out hφm0 hφmp hsc
        (OrliczSpace.memOrlicz z)
      rwa [← norm_def z, simonenkoLower_of_le_one hφm0 hφmp (norm_nonneg _) hz] at h
    have hclark : ∫ a, Φ ‖mplus a‖ ∂μ + ∫ a, Φ ‖mminus a‖ ∂μ ≤
        (∫ a, Φ ‖x a‖ ∂μ + ∫ a, Φ ‖y a‖ ∂μ) / 2 := by
      have hi : ∀ z : OrliczSpace ℝ Φ μ, Integrable (fun a ↦ Φ ‖z a‖) μ :=
        fun z ↦ integrable_comp_norm_of_delta2 hΦ.out hΔ2 (OrliczSpace.memOrlicz z)
      rw [← integral_add (hi mplus) (hi mminus), ← integral_add (hi x) (hi y), ← integral_div]
      refine integral_mono_ae ((hi mplus).add (hi mminus)) (((hi x).add (hi y)).div_const 2) ?_
      filter_upwards [coeFn_smul (1 / 2 : ℝ) (x + y), coeFn_add x y,
        coeFn_smul (1 / 2 : ℝ) (x - y), coeFn_sub x y] with a hp1 hp2 hm1 hm2
      change Φ ‖mplus a‖ + Φ ‖mminus a‖ ≤ (Φ ‖x a‖ + Φ ‖y a‖) / 2; dsimp only [mplus, mminus]
      rw [hp1, Pi.smul_apply, hp2, Pi.add_apply, hm1, Pi.smul_apply, hm2, Pi.sub_apply]
      simp only [smul_eq_mul, Real.norm_eq_abs, one_div, inv_mul_eq_div]
      exact hΦ.out.clarkson_midpoint_le_of_convexOn_sqrt hconv (x a) (y a)
    have hpow : ‖mplus‖ ^ φp ≤ 1 - η ^ φp := by
      linarith [hint1 x hx, hint1 y hy, hlow mplus hmp1,
        (Real.rpow_le_rpow hη_pos.le hmm_ge hφp0.le).trans (hlow mminus hmm1)]
    have hbd := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg mplus) φp)
      hpow (one_div_pos.2 hφp0).le
    rw [← Real.rpow_mul (norm_nonneg mplus), mul_one_div_cancel hφp0.ne', Real.rpow_one] at hbd
    dsimp [δ, mplus] at hbd ⊢; rw [hnh] at hbd; linarith

end OrliczSpace

private lemma sq_norm_add_le_two_mul {Z : Type*} [SeminormedAddCommGroup Z] (a b : Z) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  nlinarith [norm_add_le a b, sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b)]

private lemma uc_coord_sq_bound {Z W : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup W]
    {ε δz κ : ℝ} (hδz : 0 < δz) (hκ : κ ≤ δz * ε ^ 2 / 2)
    (hUC : ∀ x y : Z, (ε ^ 2 / 4) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x - y‖ ^ 2 →
      ‖x + y‖ ^ 2 ≤ (1 - δz) * 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))
    {x₁ x₂ : Z} {y₁ y₂ : W} (hp : ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2 = 1) (hq : ‖x₂‖ ^ 2 + ‖y₂‖ ^ 2 = 1)
    (hd : ε ^ 2 / 2 ≤ ‖x₁ - x₂‖ ^ 2) : ‖x₁ + x₂‖ ^ 2 + ‖y₁ + y₂‖ ^ 2 ≤ 4 - κ := by
  have himp := hUC x₁ x₂ ((mul_le_mul_of_nonneg_left (show ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 ≤ 2 by
    linarith [sq_nonneg ‖y₁‖, sq_nonneg ‖y₂‖]) (by positivity)).trans (by linarith))
  have hs := sq_norm_add_le_two_mul x₁ (-x₂); simp only [← sub_eq_add_neg, norm_neg] at hs
  have hprod := mul_le_mul_of_nonneg_left (show ε ^ 2 / 4 ≤ ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 by linarith)
    (mul_nonneg zero_le_two hδz.le)
  linarith [sq_norm_add_le_two_mul y₁ y₂]

namespace OrliczSpace

/-- Uniform convexity of the `ℓ²` product `WithLp 2 (X × Y)` of two uniformly convex real normed
spaces `X` and `Y`. -/
theorem uniformConvexSpace_withLp_two_prod {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [UniformConvexSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [UniformConvexSpace Y] :
    UniformConvexSpace (WithLp 2 (X × Y)) where
  uniform_convex ε hε := by
    obtain ⟨δ₁, hδ₁, hUC₁⟩ := TauCeti.exists_forall_norm_add_rpow_le (E := X) one_lt_two
      (by positivity : 0 < ε ^ 2 / 4)
    obtain ⟨δ₂, hδ₂, hUC₂⟩ := TauCeti.exists_forall_norm_add_rpow_le (E := Y) one_lt_two
      (by positivity : 0 < ε ^ 2 / 4)
    simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hUC₁ hUC₂
    let κ : ℝ := min (min δ₁ δ₂ * ε ^ 2 / 2) 2
    have hκ_pos : 0 < κ := lt_min (by positivity) zero_lt_two
    have hκ_le2 : κ ≤ 2 := min_le_right _ _
    refine ⟨2 - Real.sqrt (4 - κ), by
      have hlt := Real.sqrt_lt_sqrt (by linarith) (show 4 - κ < 2 ^ 2 by linarith)
      rw [Real.sqrt_sq zero_le_two] at hlt; linarith, fun p hp q hq hpq ↦ ?_⟩
    have hp2 : ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 = 1 := by
      simpa [hp] using (WithLp.prod_norm_sq_eq_of_L2 p).symm
    have hq2 : ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 = 1 := by
      simpa [hq] using (WithLp.prod_norm_sq_eq_of_L2 q).symm
    have hsub2 : ε ^ 2 ≤ ‖p.fst - q.fst‖ ^ 2 + ‖p.snd - q.snd‖ ^ 2 := by
      simpa [WithLp.prod_norm_sq_eq_of_L2] using sq_le_sq' (by linarith [norm_nonneg (p - q)]) hpq
    have hsum_sq : ‖p + q‖ ^ 2 ≤ 4 - κ := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖p.fst + q.fst‖ ^ 2 + ‖p.snd + q.snd‖ ^ 2 ≤ 4 - κ
      rcases le_or_gt (ε ^ 2 / 2) (‖p.fst - q.fst‖ ^ 2) with hfst | hsnd
      · exact uc_coord_sq_bound hδ₁ ((min_le_left _ _).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) zero_le_two))
          hUC₁ hp2 hq2 hfst
      · exact add_comm (‖p.snd + q.snd‖ ^ 2) _ ▸ uc_coord_sq_bound hδ₂ ((min_le_left _ _).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (by positivity)) zero_le_two)) hUC₂ (add_comm (‖p.snd‖ ^ 2) _ ▸ hp2)
          (add_comm (‖q.snd‖ ^ 2) _ ▸ hq2) (by linarith)
    linarith [Real.sqrt_sq (norm_nonneg (p + q)) ▸ Real.sqrt_le_sqrt hsum_sq]

/-- **Full-space Orlicz Riesz representation** under global `Δ₂` on `Φ`: every continuous linear
functional on `OrliczSpace F Φ μ` (`[SigmaFinite μ]`) is represented by pairing against an element
of `OrliczSpace F (nComplement Φ) μ`. -/
theorem exists_orliczPairing_eq_of_delta2 {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {μ : Measure α} [SigmaFinite μ] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) (Λ : StrongDual ℝ (OrliczSpace F Φ μ)) :
    ∃ v : OrliczSpace F (nComplement Φ) μ, ∀ u : OrliczSpace F Φ μ, Λ u = ∫ x, ⟪u x, v x⟫ ∂μ := by
  let Ψ : ℝ → ℝ := nComplement Φ; have : Fact (IsNFunction Ψ) := ⟨hΦ.out.nComplement⟩
  have hΨ_comp : nComplement Ψ = Φ := hΦ.out.nComplement_nComplement
  have hmem_to : ∀ w : OrliczSpace F (nComplement Ψ) μ, MemOrlicz (toYoungFunction Φ) w μ :=
    fun w ↦ by simpa [hΨ_comp] using OrliczSpace.memOrlicz w
  let toOrigCLM : OrliczSpace F (nComplement Ψ) μ →L[ℝ] OrliczSpace F Φ μ :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ (hmem_to w).toOrliczSpace w
        map_add' := fun w₁ w₂ ↦ ext <| by
          filter_upwards [coeFn_toOrliczSpace (hmem_to (w₁ + w₂)), coeFn_add w₁ w₂,
            coeFn_add ((hmem_to w₁).toOrliczSpace w₁) ((hmem_to w₂).toOrliczSpace w₂),
            coeFn_toOrliczSpace (hmem_to w₁), coeFn_toOrliczSpace (hmem_to w₂)]
            with x h1 h2 h3 h4 h5
          change ((hmem_to (w₁ + w₂)).toOrliczSpace (w₁ + w₂)) x =
            (((hmem_to w₁).toOrliczSpace w₁) + ((hmem_to w₂).toOrliczSpace w₂)) x
          rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5]
        map_smul' := fun c w ↦ ext <| by
          filter_upwards [coeFn_toOrliczSpace (hmem_to (c • w)), coeFn_smul c w,
            coeFn_smul c ((hmem_to w).toOrliczSpace w), coeFn_toOrliczSpace (hmem_to w)]
            with x h1 h2 h3 h4
          change ((hmem_to (c • w)).toOrliczSpace (c • w)) x = (c • ((hmem_to w).toOrliczSpace w)) x
          rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4] } 1 fun w ↦ by
      rw [one_mul]; change ‖(hmem_to w).toOrliczSpace w‖ ≤ ‖w‖
      rw [norm_toOrliczSpace, norm_def]
      exact le_of_eq (congrArg (fun G ↦ luxemburgNorm G (w : α → F) μ) hΨ_comp.symm)
  obtain ⟨v, hv_eq, _⟩ := exists_orliczClosurePairing_eq (Φ := Ψ)
    (Λ.comp (toOrigCLM.comp (orliczClosure F (nComplement Ψ) μ).subtypeL))
  have htop : orliczClosure F (nComplement Ψ) μ = ⊤ := orliczClosure_eq_top (by rwa [hΨ_comp])
  refine ⟨v, fun u ↦ ?_⟩
  have hu_mem : MemOrlicz (toYoungFunction (nComplement Ψ)) u μ := by
    simpa [hΨ_comp] using OrliczSpace.memOrlicz u
  let u' : orliczClosure F (nComplement Ψ) μ := ⟨hu_mem.toOrliczSpace u, htop ▸ Submodule.mem_top⟩
  have hto_eq : toOrigCLM u'.1 = u :=
    ext <| (coeFn_toOrliczSpace (hmem_to u'.1)).trans (coeFn_toOrliczSpace hu_mem)
  have hpair := (DFunLike.congr_fun hv_eq u').symm; rw [orliczClosurePairing_apply] at hpair
  exact (congrArg Λ hto_eq).symm.trans (hpair.trans (integral_congr_ae
    ((coeFn_toOrliczSpace hu_mem).mono fun x hx ↦ by dsimp [u']; rw [hx, real_inner_comm])))

/-- Uniform `R ^ φp` modular bound on any Luxemburg-norm ball `{w | ‖w‖ ≤ R}` with `1 ≤ R` under
Simonenko scaling bounds `HasScalingBounds Φ φm φp` (`0 < φm ≤ φp`). -/
theorem integral_orlicz_le_rpow_of_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {φm φp R : ℝ} (hφm0 : 0 < φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) (hR1 : 1 ≤ R) {w : OrliczSpace ℝ Φ μ} (hw : ‖w‖ ≤ R) :
    ∫ x, Φ ‖w x‖ ∂μ ≤ R ^ φp := by
  refine (integral_le_simonenkoUpper_luxemburgNorm hΦ.out hφm0 hφmp hsc
    (OrliczSpace.memOrlicz w)).trans ?_
  rw [← OrliczSpace.norm_def]
  rcases le_or_gt ‖w‖ 1 with h1 | h1
  · rw [simonenkoUpper_of_le_one hφm0 hφmp (norm_nonneg _) h1]
    exact (Real.rpow_le_one (norm_nonneg _) h1 hφm0.le).trans
      (Real.one_le_rpow hR1 (lt_of_lt_of_le hφm0 hφmp).le)
  · rw [simonenkoUpper_of_one_le hφmp h1.le]
    exact Real.rpow_le_rpow (norm_nonneg _) hw (lt_of_lt_of_le hφm0 hφmp).le

end OrliczSpace

end ConverseRieszFischerAndUniformConvexity

section NemytskiiAndModularCalculus

private lemma continuous_mul_density_abs {a : ℝ → ℝ} (ha : IsNFunctionDensity a) :
    Continuous (fun t : ℝ ↦ t * a |t|) := by
  obtain ⟨hcont, hpos, _, hzero, _⟩ := isNFunctionDensity_iff.1 ha
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hmul : ContinuousAt (fun t : ℝ ↦ -((-t) * a (-t))) x :=
      (continuousAt_neg.mul ((hcont.continuousAt (Ioi_mem_nhds (neg_pos.2 hx))).comp
        continuousAt_neg)).neg
    refine hmul.congr ?_; filter_upwards [Iio_mem_nhds hx] with t ht; rw [abs_of_neg ht]; ring
  · rw [ContinuousAt, zero_mul]
    have h0 : Tendsto (fun t : ℝ ↦ |t| * a |t|) (𝓝[{0}] 0) (𝓝 0) := by
      rw [nhdsWithin_singleton]; simpa using tendsto_pure_nhds (fun t : ℝ ↦ |t| * a |t|) (0 : ℝ)
    have hne : Tendsto (fun t : ℝ ↦ |t| * a |t|) (𝓝[≠] 0) (𝓝 0) :=
      hzero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ ht ↦ abs_pos.2 ht))
    have hlim : Tendsto (fun t : ℝ ↦ |t| * a |t|) (𝓝 0) (𝓝 0) := by
      have hsup : Tendsto (fun t : ℝ ↦ |t| * a |t|) (𝓝[{0}] 0 ⊔ 𝓝[≠] 0) (𝓝 0) :=
        tendsto_sup.2 ⟨h0, hne⟩
      rwa [← nhdsWithin_union, show ({0} ∪ {0}ᶜ : Set ℝ) = univ by ext; simp, nhdsWithin_univ]
        at hsup
    refine squeeze_zero_norm (fun t ↦ ?_) hlim
    rcases eq_or_ne t 0 with rfl | ht; · simp
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos |t| (abs_pos.2 ht))]
  · have hmul : ContinuousAt (fun t : ℝ ↦ t * a t) x :=
      continuousAt_id.mul (hcont.continuousAt (Ioi_mem_nhds hx))
    refine hmul.congr ?_; filter_upwards [Ioi_mem_nhds hx] with t ht; rw [abs_of_pos ht]

private lemma monotone_mul_density_abs {a : ℝ → ℝ} (ha : IsNFunctionDensity a) :
    Monotone (fun t : ℝ ↦ t * a |t|) := fun x y hxy ↦ by
  obtain ⟨_, hpos, hmono, _, _⟩ := isNFunctionDensity_iff.1 ha
  have hIci : MonotoneOn (fun s ↦ s * a s) (Ici 0) := fun u hu v hv huv ↦
    (eq_or_lt_of_le hu).elim (fun h ↦ (eq_or_lt_of_le hv).elim (fun h' ↦ by simp [← h, ← h'])
      fun h' ↦ by simp only [← h, zero_mul]; exact mul_nonneg h'.le (hpos v h').le)
      fun h ↦ hmono h (lt_of_lt_of_le h huv) huv
  dsimp only
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; exact hIci hx (hx.trans hxy) hxy
  · rcases le_or_gt 0 y with hy | hy
    · exact (mul_nonpos_of_nonpos_of_nonneg hx.le (hpos |x| (abs_pos.2 hx.ne)).le).trans
        ((eq_or_lt_of_le hy).elim (fun h ↦ by simp [← h])
          fun h ↦ mul_nonneg h.le (hpos |y| (abs_pos.2 h.ne')).le)
    · have h1 := hIci (neg_nonneg.2 hy.le) (neg_nonneg.2 hx.le) (neg_le_neg hxy)
      rw [abs_of_neg hx, abs_of_neg hy]; linarith

private lemma mvt_nFunctionOfDensity_sub_le {a : ℝ → ℝ} (ha : IsNFunctionDensity a) (p δ : ℝ) :
    |nFunctionOfDensity a (p + δ) - nFunctionOfDensity a p - (p * a |p|) * δ| ≤
      |((p + δ) * a |p + δ| - p * a |p|)| * |δ| := by
  let g : ℝ → ℝ := fun t ↦ t * a |t|; have hg_mono := monotone_mul_density_abs ha
  rcases lt_trichotomy δ 0 with hδ | rfl | hδ
  · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (nFunctionOfDensity a) g
      (by linarith : p + δ < p) (fun t _ ↦ (ha.hasDerivAt_all t).continuousAt.continuousWithinAt)
      (fun t _ ↦ ha.hasDerivAt_all t)
    have h2 := congrArg (· * (-δ)) (show (nFunctionOfDensity a p - nFunctionOfDensity a (p + δ)) /
      (-δ) = g c by simpa [sub_add_cancel_left] using hd.symm)
    rw [div_mul_cancel₀ _ (neg_ne_zero.2 hδ.ne)] at h2
    rw [show nFunctionOfDensity a (p + δ) - nFunctionOfDensity a p - g p * δ = (g c - g p) * δ by
      linarith, abs_mul]
    exact mul_le_mul_of_nonneg_right (by
      rw [abs_of_nonpos (sub_nonpos.2 (hg_mono hc.2.le)),
        abs_of_nonpos (sub_nonpos.2 (hg_mono (by linarith)))]; linarith [hg_mono hc.1.le])
      (abs_nonneg δ)
  · simp
  · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (nFunctionOfDensity a) g
      (by linarith : p < p + δ) (fun t _ ↦ (ha.hasDerivAt_all t).continuousAt.continuousWithinAt)
      (fun t _ ↦ ha.hasDerivAt_all t)
    have h2 := congrArg (· * δ) (show (nFunctionOfDensity a (p + δ) - nFunctionOfDensity a p) /
      δ = g c by simpa [add_sub_cancel_left] using hd.symm)
    rw [div_mul_cancel₀ _ hδ.ne'] at h2
    rw [show nFunctionOfDensity a (p + δ) - nFunctionOfDensity a p - g p * δ = (g c - g p) * δ by
      linarith, abs_mul]
    exact mul_le_mul_of_nonneg_right (by
      rw [abs_of_nonneg (sub_nonneg.2 (hg_mono hc.1.le)),
        abs_of_nonneg (sub_nonneg.2 (hg_mono (by linarith)))]; linarith [hg_mono hc.2.le])
      (abs_nonneg δ)

namespace OrliczSpace

/-- Membership of `x ↦ u x * a |u x|` in `OrliczSpace ℝ (nComplement Φ) ν`. -/
theorem memOrlicz_nemytskii {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) (u : OrliczSpace ℝ Φ ν) :
    MemOrlicz (toYoungFunction (nComplement Φ)) (fun x ↦ u x * a |u x|) ν := by
  refine memOrlicz_iff.2 ⟨(continuous_mul_density_abs ha).comp_aestronglyMeasurable
    (OrliczSpace.aestronglyMeasurable u), eLuxemburgNorm_lt_top_of_orliczModular_lt_top
    hΦ.out.nComplement.isYoungFunction ?_⟩
  have hsc : HasScalingBounds Φ φm φp := by
    subst hΦ_eq; exact ha.hasScalingBounds (lt_trans zero_lt_one hφm) hφmp hsim
  have hmod_u := (eLuxemburgNorm_lt_top_iff_orliczModular_lt_top hΦ.out.isYoungFunction
    (hsc.satisfiesDelta2 hΦ.out hφmp) (OrliczSpace.aestronglyMeasurable u)).1
    (eLuxemburgNorm_lt_top u)
  rw [orliczModular_def] at hmod_u ⊢
  have hpt : ∀ x, toYoungFunction (nComplement Φ) ‖u x * a |u x|‖₊ ≤
      ENNReal.ofReal (φp - 1) * toYoungFunction Φ ‖u x‖₊ := fun x ↦ by
    rw [toYoungFunction_apply, toYoungFunction_apply, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs,
      Real.norm_eq_abs, hΦ.out.nComplement.abs, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_; subst hΦ_eq
    rcases eq_or_ne (u x) 0 with h0 | ht
    · simp [h0, ha.isNFunction.nComplement_zero]
    · rw [← ha.isNFunction.nComplement.abs (u x * a |u x|), abs_mul,
        abs_of_pos ((isNFunctionDensity_iff.1 ha).2.1 |u x| (abs_pos.2 ht)), mul_comm |u x|]
      exact ha.nComplement_mul_density_le hsim (abs_pos.2 ht)
  exact ((lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmod_u)

/-- **Nemytskii derivative operator** `u ↦ (fun x ↦ u x * a |u x|)` mapping `OrliczSpace ℝ Φ ν`
into the complementary Orlicz space `OrliczSpace ℝ (nComplement Φ) ν`. -/
def nemytskii {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) (u : OrliczSpace ℝ Φ ν) :
    OrliczSpace ℝ (nComplement Φ) ν :=
  (memOrlicz_nemytskii ha hΦ_eq hφm hφmp hsim u).toOrliczSpace _

/-- Definitional unfolding of `OrliczSpace.nemytskii`. -/
theorem nemytskii_def {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) (u : OrliczSpace ℝ Φ ν) :
    nemytskii ha hΦ_eq hφm hφmp hsim u =
      (memOrlicz_nemytskii ha hΦ_eq hφm hφmp hsim u).toOrliczSpace (fun x ↦ u x * a |u x|) := rfl

/-- Almost-everywhere evaluation formula for `OrliczSpace.nemytskii`. -/
theorem coeFn_nemytskii {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) (u : OrliczSpace ℝ Φ ν) :
    ⇑(nemytskii ha hΦ_eq hφm hφmp hsim u) =ᵐ[ν] fun x ↦ u x * a |u x| :=
  coeFn_toOrliczSpace (memOrlicz_nemytskii ha hΦ_eq hφm hφmp hsim u)

/-- **Norm-to-norm continuity of `OrliczSpace.nemytskii`** on any measure space `(α, ν)`. -/
theorem continuous_nemytskii {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) :
    Continuous (nemytskii (ν := ν) ha hΦ_eq hφm hφmp hsim) := by
  have hsc : HasScalingBounds Φ φm φp := by
    subst hΦ_eq; exact ha.hasScalingBounds (lt_trans zero_lt_one hφm) hφmp hsim
  have hΔ2c : SatisfiesDelta2 (toYoungFunction (nComplement Φ)) :=
    (hsc.hasScalingBounds_nComplement hΦ.out hφm hφmp).satisfiesDelta2 hΦ.out.nComplement
      (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  let g : ℝ → ℝ := fun t ↦ t * a |t|
  have hg_cont := continuous_mul_density_abs ha; have hg_mono := monotone_mul_density_abs ha
  have hg_pos := (isNFunctionDensity_iff.1 ha).2.1
  have hg_abs : ∀ {t M : ℝ}, |t| ≤ M → |g t| ≤ g M := fun {t M} hle ↦ by
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [g, zero_mul, abs_zero]
      exact (eq_or_lt_of_le ((abs_nonneg 0).trans hle)).elim (fun h ↦ by simp [← h])
        fun h ↦ mul_nonneg h.le (hg_pos |M| (abs_pos.2 h.ne')).le
    · rw [show |g t| = g |t| by
        dsimp [g]; rw [abs_mul, abs_abs, abs_of_pos (hg_pos |t| (abs_pos.2 ht))]]
      exact hg_mono hle
  rw [continuous_iff_seqContinuous]; intro u u₀ hu
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, M, hms, hM_mem, hM_nn, hae_tend, hae_u0, hae_uk⟩ :=
    exists_subseq_ae_tendsto_and_dominated (hu.comp hns)
  refine ⟨ms, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  let c : ℝ := ε / 2; have hc_pos : 0 < c := half_pos hε; let cnn : ℝ≥0 := ⟨c, hc_pos.le⟩
  let wMaj : α → ℝ := fun x ↦ (2 / c) * g (M x)
  have hgM_mem : MemOrlicz (toYoungFunction (nComplement Φ)) (fun x ↦ g (M x)) ν :=
    (OrliczSpace.memOrlicz (nemytskii ha hΦ_eq hφm hφmp hsim (hM_mem.toOrliczSpace M))).congr_ae
      ((coeFn_nemytskii ha hΦ_eq hφm hφmp hsim (hM_mem.toOrliczSpace M)).trans
        ((coeFn_toOrliczSpace hM_mem).mono fun x hx ↦ by dsimp only [g]; rw [hx]))
  have hwMaj_int : Integrable (fun x ↦ nComplement Φ |wMaj x|) ν := by
    have hmem : MemOrlicz (toYoungFunction (nComplement Φ)) wMaj ν := by
      simpa [wMaj, Pi.smul_def, smul_eq_mul] using
        hgM_mem.const_smul hΦ.out.nComplement.isYoungFunction (2 / c)
    simpa [Real.norm_eq_abs] using integrable_comp_norm_of_delta2 hΦ.out.nComplement hΔ2c hmem
  let F : ℕ → α → ℝ := fun k x ↦ nComplement Φ (|g (u (ns (ms k)) x) - g (u₀ x)| / c)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) ν := fun k ↦
    (hΦ.out.nComplement.continuous.comp (continuous_abs.div_const c)).comp_aestronglyMeasurable
      ((hg_cont.comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable _)).sub
        (hg_cont.comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable _)))
  have hF_bound : ∀ k, ∀ᵐ x ∂ν, ‖F k x‖ ≤ nComplement Φ |wMaj x| := fun k ↦ by
    filter_upwards [hae_uk k, hae_u0] with x hxk hx0
    simp only [Function.comp_apply, Real.norm_eq_abs] at hxk hx0
    rw [Real.norm_of_nonneg (hΦ.out.nComplement.nonneg _)]
    refine hΦ.out.nComplement.strictMonoOn_Ici.monotoneOn (div_nonneg (abs_nonneg _) hc_pos.le)
      (abs_nonneg _) ?_
    have hsum : |g (u (ns (ms k)) x) - g (u₀ x)| ≤ 2 * g (M x) :=
      (abs_sub _ _).trans (by linarith [hg_abs hxk, hg_abs hx0])
    have hgm_nn : 0 ≤ g (M x) := (eq_or_lt_of_le (hM_nn x)).elim (fun h ↦ by simp [g, ← h])
      fun hp ↦ mul_nonneg hp.le (hg_pos |M x| (abs_pos.2 hp.ne')).le
    exact (div_le_div_of_nonneg_right hsum hc_pos.le).trans_eq
      (by dsimp [wMaj]; rw [div_mul_eq_mul_div, abs_of_nonneg (by positivity)])
  have hF_tend : ∀ᵐ x ∂ν, Tendsto (fun k ↦ F k x) atTop (𝓝 0) := hae_tend.mono fun x hx ↦ by
    have hgt : Tendsto (fun k ↦ |g (u (ns (ms k)) x) - g (u₀ x)| / c) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ |g (u (ns (ms k)) x) - g (u₀ x)| / c) atTop
          (𝓝 (|g (u₀ x) - g (u₀ x)| / c)) :=
        (((hg_cont.tendsto _).comp hx).sub_const (g (u₀ x))).abs.div_const c
      simpa using h1
    have h2 : Tendsto (fun k ↦ F k x) atTop (𝓝 (nComplement Φ 0)) :=
      (hΦ.out.nComplement.continuous.tendsto 0).comp hgt
    rwa [hΦ.out.nComplement.map_zero] at h2
  have hint_tend := tendsto_integral_of_dominated_convergence (fun x ↦ nComplement Φ |wMaj x|)
    hF_meas hwMaj_int hF_bound hF_tend
  filter_upwards [hint_tend.eventually (Iio_mem_nhds (by simp : ∫ x, (0 : ℝ) ∂ν < 1))] with k hk
  let nemk := nemytskii ha hΦ_eq hφm hφmp hsim (u (ns (ms k)))
  let nem0 := nemytskii ha hΦ_eq hφm hφmp hsim u₀
  let diffk : OrliczSpace ℝ (nComplement Φ) ν := nemk - nem0
  have hae_diff : ⇑diffk =ᵐ[ν] fun x ↦ g (u (ns (ms k)) x) - g (u₀ x) := by
    filter_upwards [coeFn_sub nemk nem0, coeFn_nemytskii ha hΦ_eq hφm hφmp hsim (u (ns (ms k))),
      coeFn_nemytskii ha hΦ_eq hφm hφmp hsim u₀] with x h1 h2 h3
    dsimp only [diffk]; rw [h1, Pi.sub_apply, h2, h3]
  have hle_c : eLuxemburgNorm (toYoungFunction (nComplement Φ)) diffk ν ≤ (cnn : ℝ≥0∞) := by
    rw [eLuxemburgNorm_le_coe_iff hΦ.out.nComplement.isYoungFunction
      (OrliczSpace.aestronglyMeasurable diffk) hc_pos]
    have hlint : ∫⁻ x, toYoungFunction (nComplement Φ) (‖diffk x‖₊ / cnn) ∂ν =
        ∫⁻ x, ENNReal.ofReal (F k x) ∂ν := lintegral_congr_ae (hae_diff.mono fun x hx ↦ by
      dsimp only; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hx]; rfl)
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal (hwMaj_int.mono' (hF_meas k) (hF_bound k))
      (Eventually.of_forall fun _ ↦ hΦ.out.nComplement.nonneg _)]
    exact (ENNReal.ofReal_le_ofReal hk.le).trans_eq ENNReal.ofReal_one
  have hnorm_le : ‖diffk‖ ≤ c := by
    rw [norm_def, luxemburgNorm_def]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle_c).trans_eq rfl
  rw [dist_eq_norm]; change ‖diffk‖ < ε; dsimp [c] at hnorm_le; linarith

/-- Orlicz modular functional `u ↦ ∫ x, Φ |u x| ∂ν` on `OrliczSpace ℝ Φ ν`. -/
def modularFunctional {α : Type*} [MeasurableSpace α] (Φ : ℝ → ℝ)
    [Fact (IsNFunction Φ)] (ν : Measure α) (u : OrliczSpace ℝ Φ ν) : ℝ := ∫ x, Φ |u x| ∂ν

/-- Explicit integral formula for `OrliczSpace.modularFunctional`. -/
theorem modularFunctional_def {α : Type*} [MeasurableSpace α] (Φ : ℝ → ℝ)
    [Fact (IsNFunction Φ)] (ν : Measure α) (u : OrliczSpace ℝ Φ ν) :
    modularFunctional Φ ν u = ∫ x, Φ |u x| ∂ν := rfl

/-- **Fréchet derivative of `OrliczSpace.modularFunctional`**: under `IsNFunctionDensity a` and
`HasSimonenkoBounds a Φ φm φp` (`1 < φm ≤ φp`), `modularFunctional Φ ν` has Fréchet derivative
`(orliczPairing.flip (nemytskii u))` at every `u ∈ OrliczSpace ℝ Φ ν`. -/
theorem hasFDerivAt_modularFunctional {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) (u : OrliczSpace ℝ Φ ν) :
    HasFDerivAt (modularFunctional Φ ν)
      ((orliczPairing (E := ℝ) (Φ := Φ) (μ := ν)).flip
        (nemytskii ha hΦ_eq hφm hφmp hsim u)) u := by
  have hsc : HasScalingBounds Φ φm φp := by
    subst hΦ_eq; exact ha.hasScalingBounds (lt_trans zero_lt_one hφm) hφmp hsim
  have hΔ2 : SatisfiesDelta2 (toYoungFunction Φ) := hsc.satisfiesDelta2 hΦ.out hφmp
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]; let nem := nemytskii (ν := ν) ha hΦ_eq hφm hφmp hsim
  have hbound : ∀ h : OrliczSpace ℝ Φ ν, ‖modularFunctional Φ ν (u + h) - modularFunctional Φ ν u -
        ((orliczPairing (E := ℝ) (Φ := Φ) (μ := ν)).flip (nem u)) h‖ ≤
        (2 * ‖nem (u + h) - nem u‖) * ‖h‖ := fun h ↦ by
    have hi : ∀ w : OrliczSpace ℝ Φ ν, Integrable (fun x ↦ Φ |w x|) ν := fun w ↦ by
      simpa [Real.norm_eq_abs] using
        integrable_comp_norm_of_delta2 hΦ.out hΔ2 (OrliczSpace.memOrlicz w)
    have hi3 := integrable_inner h (nem u)
    have hprod_int : Integrable (fun x ↦ ‖h x‖ * ‖(nem (u + h) - nem u) x‖) ν :=
      (integrable_inner h (nem (u + h) - nem u)).norm.congr
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, mul_comm])
    have hsub12 : (∫ x, Φ |(u + h) x| ∂ν) - (∫ x, Φ |u x| ∂ν) =
        ∫ x, (Φ |(u + h) x| - Φ |u x|) ∂ν := (integral_sub (hi (u + h)) (hi u)).symm
    have hsub123 : (∫ x, (Φ |(u + h) x| - Φ |u x|) ∂ν) - ∫ x, ⟪h x, nem u x⟫ ∂ν =
        ∫ x, (Φ |(u + h) x| - Φ |u x| - ⟪h x, nem u x⟫) ∂ν :=
      (integral_sub ((hi (u + h)).sub (hi u)) hi3).symm
    change ‖(∫ x, Φ |(u + h) x| ∂ν) - (∫ x, Φ |u x| ∂ν) - ∫ x, ⟪h x, nem u x⟫ ∂ν‖ ≤ _
    rw [hsub12, hsub123]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      (((hi (u + h)).sub (hi u)).sub hi3).norm hprod_int ?_).trans ?_)
    · filter_upwards [coeFn_add u h, coeFn_nemytskii ha hΦ_eq hφm hφmp hsim u,
        coeFn_nemytskii ha hΦ_eq hφm hφmp hsim (u + h),
        coeFn_sub (nem (u + h)) (nem u)] with x hadd hnu hnuh hnsub
      change ‖Φ |(u + h) x| - Φ |u x| - ⟪h x, nem u x⟫‖ ≤ ‖h x‖ * ‖(nem (u + h) - nem u) x‖
      dsimp only [nem] at hnu hnuh hnsub ⊢
      rw [hadd, Pi.add_apply, hnsub, Pi.sub_apply, hnuh, hadd, Pi.add_apply, hnu, hΦ.out.abs,
        hΦ.out.abs, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |h x|]
      subst hΦ_eq; exact mvt_nFunctionOfDensity_sub_le ha (u x) (h x)
    · have hh := integral_norm_mul_le_two_mul_luxemburgNorm hΦ.out (OrliczSpace.memOrlicz h)
        (OrliczSpace.memOrlicz (nem (u + h) - nem u))
      rw [← norm_def h, ← norm_def (nem (u + h) - nem u)] at hh; linarith
  have htend : Tendsto (fun h : OrliczSpace ℝ Φ ν ↦ 2 * ‖nem (u + h) - nem u‖) (𝓝 0) (𝓝 0) := by
    have hadd0 : Tendsto (fun h : OrliczSpace ℝ Φ ν ↦ u + h) (𝓝 0) (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).add (tendsto_id (x := 𝓝 (0 : OrliczSpace ℝ Φ ν)))
    have hc : Tendsto (fun h : OrliczSpace ℝ Φ ν ↦ nem (u + h)) (𝓝 0) (𝓝 (nem u)) :=
      ((continuous_nemytskii ha hΦ_eq hφm hφmp hsim).tendsto u).comp hadd0
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hc).const_mul 2
  exact Asymptotics.isLittleO_iff.2 fun c hc ↦ (htend.eventually (Iio_mem_nhds hc)).mono fun h hh ↦
    (hbound h).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))

/-- Explicit integral formula for the Fréchet derivative of `OrliczSpace.modularFunctional`. -/
theorem fderiv_modularFunctional_apply {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) (u v : OrliczSpace ℝ Φ ν) :
    fderiv ℝ (modularFunctional Φ ν) u v = ∫ x, (u x * a |u x|) * v x ∂ν := by
  rw [(hasFDerivAt_modularFunctional ha hΦ_eq hφm hφmp hsim u).fderiv,
    ContinuousLinearMap.flip_apply, orliczPairing_apply]
  exact integral_congr_ae <| (coeFn_nemytskii ha hΦ_eq hφm hφmp hsim u).mono fun x hnem ↦ by
    dsimp only; rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      hnem]

/-- **$C^1$ regularity of `OrliczSpace.modularFunctional`**. -/
theorem contDiff_modularFunctional {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) : ContDiff ℝ 1 (modularFunctional Φ ν) := by
  rw [contDiff_one_iff_fderiv]
  have hf := hasFDerivAt_modularFunctional (ν := ν) ha hΦ_eq hφm hφmp hsim
  refine ⟨fun u ↦ (hf u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (modularFunctional Φ ν) = fun u ↦
    (orliczPairing (E := ℝ) (Φ := Φ) (μ := ν)).flip (nemytskii ha hΦ_eq hφm hφmp hsim u)
    from funext fun u ↦ (hf u).fderiv]
  exact ((orliczPairing (E := ℝ) (Φ := Φ) (μ := ν)).flip.continuous).comp
    (continuous_nemytskii ha hΦ_eq hφm hφmp hsim)

end OrliczSpace

end NemytskiiAndModularCalculus

section PowerLawWitnesses

/-- **Lamperti convexity for superquadratic power $N$-functions**: for every `p ≥ 2`,
`t ↦ |√t| ^ p / p` is convex on `[0, ∞)`. -/
theorem convexOn_sqrt_rpow_div {p : ℝ} (hp : 2 ≤ p) :
    ConvexOn ℝ (Set.Ici 0) (fun t ↦ |Real.sqrt t| ^ p / p) :=
  ((convexOn_rpow (by linarith : 1 ≤ p / 2)).smul (inv_nonneg.2 (by linarith : 0 ≤ p))).congr
    fun t ht ↦ by
      dsimp only
      rw [smul_eq_mul, inv_mul_eq_div, abs_of_nonneg (Real.sqrt_nonneg t), Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht, one_div_mul_eq_div]

/-- **Sharpness of Lamperti convexity (`p < 2`)**: for `0 < p < 2`, `t ↦ |√t| ^ p / p` fails to be
convex on `[0, ∞)`, demonstrating that the convexity hypothesis in
`IsNFunction.clarkson_midpoint_le_of_convexOn_sqrt` and `OrliczSpace.uniformConvexSpace` is not
automatic from Simonenko scaling (`1 < p`). -/
theorem not_convexOn_sqrt_rpow_div_of_lt_two {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    ¬ ConvexOn ℝ (Set.Ici 0) (fun t ↦ |Real.sqrt t| ^ p / p) := fun hc ↦ by
  have hineq := hc.2 (mem_Ici.2 le_rfl) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 4))
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  simp only [smul_eq_mul, mul_zero, zero_add, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.sqrt_zero,
    Real.sqrt_one, hsqrt4, abs_zero, abs_one, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
    Real.zero_rpow hp0.ne', Real.one_rpow, zero_div] at hineq
  have hmul := mul_le_mul_of_nonneg_right hineq (mul_nonneg zero_le_four hp0.le)
  have hle4 : (4 : ℝ) ≤ 2 ^ p := by
    calc (4 : ℝ) = (1 / p) * (4 * p) := by field_simp [hp0.ne']
      _ ≤ (1 / 4 * (2 ^ p / p)) * (4 * p) := hmul
      _ = 2 ^ p := by field_simp [hp0.ne']
  have hlt4 : (2 : ℝ) ^ p < 4 :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp2).trans_eq (by norm_num)
  linarith

/-- **Non-vacuity evaluation witness on `(ℝ, volume)`**: for every `p > 1` and
`Φ = nFunctionOfDensity (fun s ↦ s ^ (p - 2))`, the indicator `1_{[0, 1]}` defines a nonzero
element `u ∈ OrliczSpace ℝ Φ volume` with `modularFunctional Φ volume u = 1 / p` and
`fderiv ℝ (modularFunctional Φ volume) u u = 1`. -/
theorem OrliczSpace.exists_modularFunctional_fderiv_eq_one {p : ℝ} (hp : 1 < p)
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    (hΦ_eq : Φ = nFunctionOfDensity (fun s : ℝ ↦ s ^ (p - 2))) :
    ∃ u : OrliczSpace ℝ Φ (volume : Measure ℝ), u ≠ 0 ∧
      modularFunctional Φ (volume : Measure ℝ) u = 1 / p ∧
      fderiv ℝ (modularFunctional Φ (volume : Measure ℝ)) u u = 1 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hvol_ne : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ∞ := by simp
  let u := indicatorConst (Φ := Φ) (μ := (volume : Measure ℝ))
    (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc hvol_ne (1 : ℝ)
  have hu_ae := coeFn_indicatorConst (Φ := Φ) (μ := (volume : Measure ℝ))
    (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc hvol_ne (1 : ℝ)
  have hvol1 : (volume : Measure ℝ).real (Set.Icc (0 : ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc]
  have hmod : modularFunctional Φ (volume : Measure ℝ) u = 1 / p := by
    rw [modularFunctional_def, integral_congr_ae
      (g := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1 / p)) (hu_ae.mono fun x hx ↦ by
        rw [hx]; by_cases hm : x ∈ Set.Icc (0 : ℝ) 1
        · simp [hm, hΦ_eq, nFunctionOfDensity_rpow_sub_two hp]
        · simp [hm, hΦ.out.map_zero]),
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, hvol1, one_mul]
  have hfderiv : fderiv ℝ (modularFunctional Φ (volume : Measure ℝ)) u u = 1 := by
    have hsim : HasSimonenkoBounds (fun s : ℝ ↦ s ^ (p - 2)) Φ p p := by
      rw [hΦ_eq]; exact hasSimonenkoBounds_rpow_sub_two hp
    rw [fderiv_modularFunctional_apply (isNFunctionDensity_rpow_sub_two hp)
        hΦ_eq hp le_rfl hsim u u,
      integral_congr_ae (g := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)))
        (hu_ae.mono fun x hx ↦ by
          rw [hx]
          by_cases hm : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hm]),
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, hvol1, mul_one]
  refine ⟨u, fun hu0 ↦ (one_div_pos.2 hp0).ne' ?_, hmod, hfderiv⟩
  rw [← hmod, hu0, modularFunctional_def, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
    (coeFn_zero.mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, abs_zero, hΦ.out.map_zero]),
    integral_zero]

end PowerLawWitnesses

end MeasureTheory
