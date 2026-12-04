module

public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise
public import TauCeti.Analysis.Complex.Pompeiu.Weak
public import TauCeti.Analysis.Complex.Pompeiu.Lp
public import TauCeti.Analysis.Sobolev.Morrey.Basic
public import TauCeti.MeasureTheory.Integral.RieszThorin
public import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
public import TauCeti.Analysis.Complex.Beltrami.Holder
public import TauCeti.Analysis.Complex.Beltrami.Linear
public import TauCeti.Analysis.Holder.Rescaling
public import TauCeti.Analysis.Complex.ContinuousLog.ArgumentPrinciple
public import TauCeti.Analysis.Complex.Wirtinger.Weyl
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Beurling `L^p` Interpolation and Compact-Support Beltrami Solutions

This module establishes the (under standard Lean axioms) analytic core of the planar Measurable
Riemann Mapping Theorem:
1. Riesz–Thorin interpolation between `‖beurlingL2 ℂ‖ ≤ 1` and the `L^4` Mihlin–Hörmander bound,
   yielding `p ∈ (2, 4)` with `k * ‖beurlingLp p‖ < 1` for every `0 ≤ k < 1`.
2. Contraction fixed-point solution of `h = μ + μ * B_p h` in `L^p(ℂ)` for compactly supported
   measurable `μ` with `‖μ‖_∞ ≤ k < 1`, global Morrey `(1 - 2/p)`-Hölder continuity of
   `f(w) = w + T h(w)`, decay `f(w) - w → 0` at infinity, weak derivatives `∂̄f = h`,
   `∂f = 1 + B_p h`, and uniform convergence `f_n → f` on `ℂ` under a.e. convergence `μ_n → μ`.
3. Smooth compact-support Beltrami solutions are global `C¹` orientation-preserving diffeomorphisms
   of `ℂ` whose inverses solve the inverse compact-support Beltrami equation with uniform Morrey
   estimates.
-/

@[expose] public section

noncomputable section

namespace Dynamics

open MeasureTheory Complex Metric Set Filter Topology TauCeti
open scoped ENNReal NNReal Real ContDiff Convolution ComplexConjugate

section BeurlingInterpolation

/-- Any simple function in `L²(ℂ)` can be linearly extended from `beurlingL2 ℂ` to all simple
functions on `ℂ`. -/
private theorem exists_linearMap_beurlingL2 :
    ∃ U : SimpleFunc ℂ ℂ →ₗ[ℂ] (ℂ →ₘ[volume] ℂ),
      ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume),
        U s = (beurlingL2 ℂ (hs.toLp s) : ℂ →ₘ[volume] ℂ) := by
  let S : Submodule ℂ (SimpleFunc ℂ ℂ) :=
    { carrier := {s | MemLp s 2 volume}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (ℂ →ₘ[volume] ℂ) :=
    { toFun := fun s ↦ (beurlingL2 ℂ (s.2.toLp s) : ℂ →ₘ[volume] ℂ)
      map_add' := fun a b ↦ by
        have h : beurlingL2 ℂ ((a + b).2.toLp (↑(a + b) : SimpleFunc ℂ ℂ)) =
            beurlingL2 ℂ (a.2.toLp a) + beurlingL2 ℂ (b.2.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg (beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℂ →ₘ[volume] ℂ)) h
      map_smul' := fun c a ↦ by
        have h : beurlingL2 ℂ ((c • a).2.toLp (↑(c • a) : SimpleFunc ℂ ℂ)) =
            c • beurlingL2 ℂ (a.2.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg (beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℂ →ₘ[volume] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

/-- Riesz–Thorin interpolation for `beurlingL2 ℂ` between `L²` (norm `≤ 1`) and `L⁴` (norm `≤ C₄`).
For every `p ∈ (2, 4)`, `‖beurlingL2 ℂ u‖_p ≤ C₄ ^ (2 - 4 / p) * ‖u‖_p` for all `u ∈ L² ∩ L^p`. -/
theorem eLpNorm_beurlingL2_le_rpow {C₄ : ℝ≥0} (hC₄_pos : 1 ≤ C₄)
    (hC₄ : ∀ u : Lp ℂ 2 volume, eLpNorm (beurlingL2 ℂ u) 4 volume ≤ C₄ * eLpNorm u 4 volume)
    {p : ℝ≥0} (hp2 : 2 < p) (hp4 : p < 4) (u : Lp ℂ 2 volume)
    (hu : MemLp u (p : ℝ≥0∞) volume) :
    eLpNorm (beurlingL2 ℂ u) (p : ℝ≥0∞) volume ≤
      ↑(C₄ ^ (2 - 4 / (p : ℝ))) * eLpNorm u (p : ℝ≥0∞) volume := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (zero_lt_two.trans hp2)
  set θ : ℝ := 2 - 4 / (p : ℝ)
  have hθ0 : 0 < θ := by
    dsimp [θ]
    have hp2' : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    rw [sub_pos, div_lt_iff₀ hp_pos]; linarith
  have hθ1 : θ < 1 := by
    dsimp [θ]
    have hp4' : (p : ℝ) < 4 := by exact_mod_cast hp4
    have hgt : (1 : ℝ) < 4 / (p : ℝ) := by rw [lt_div_iff₀ hp_pos]; linarith
    linarith
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ0, hθ1⟩
  have hp_inv : ((p : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (4 : ℝ≥0∞)⁻¹ := by
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two]; simp
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]; simp
    have hp' : ((p : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((p : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_coe_nnreal]
    rw [hp', h2, h4, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1.le),
      ← ENNReal.ofReal_mul hθ0.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [θ]
    field_simp
    ring
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by
    exact_mod_cast (one_le_two.trans hp2.le)
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  obtain ⟨U, hU⟩ := exists_linearMap_beurlingL2
  have hL2 : ∀ f : Lp ℂ 2 volume,
      eLpNorm (beurlingL2 ℂ f) 2 volume ≤ (1 : ℝ≥0) * eLpNorm f 2 volume := by
    intro f
    have h := (beurlingL2 ℂ).le_of_opNorm_le norm_beurlingL2_le f
    rw [one_mul, Lp.norm_def, Lp.norm_def] at h
    have hfin1 : eLpNorm (beurlingL2 ℂ f) 2 volume ≠ ⊤ := (Lp.memLp _).eLpNorm_ne_top
    have hfin2 : eLpNorm f 2 volume ≠ ⊤ := (Lp.memLp _).eLpNorm_ne_top
    simpa only [ENNReal.coe_one, one_mul] using (ENNReal.toReal_le_toReal hfin1 hfin2).mp h
  have hC₄_ne : C₄ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hC₄_pos)
  have hsimple : ∀ (g : SimpleFunc ℂ ℂ) (hg : MemLp g 2 volume),
      eLpNorm (beurlingL2 ℂ (hg.toLp g)) (p : ℝ≥0∞) volume ≤
        ↑(C₄ ^ θ) * eLpNorm g (p : ℝ≥0∞) volume := by
    intro g hg
    have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := U) (μ := volume)
      (p₀ := 2) (p₁ := 4) (p := (p : ℝ≥0∞)) (q₀ := 2) (q₁ := 4) (q := (p : ℝ≥0∞))
      one_le_two (by norm_num) hθ hp_inv hp_inv hptop (M₀ := 1) (M₁ := C₄)
      (fun s ↦ by
        by_cases hs : MemLp s 2 volume
        · rw [hU s hs]
          exact (hL2 (hs.toLp s)).trans_eq (by rw [eLpNorm_congr_ae hs.coeFn_toLp])
        · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hs,
            ENNReal.mul_top (by simp)]
          exact le_top)
      (fun s ↦ by
        by_cases hs : MemLp s 2 volume
        · rw [hU s hs]
          exact (hC₄ (hs.toLp s)).trans_eq (by rw [eLpNorm_congr_ae hs.coeFn_toLp])
        · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp (p := 2) (q := 4)
              (by norm_num) ENNReal.ofNat_ne_top hs,
              ENNReal.mul_top (by exact_mod_cast hC₄_ne)]
          exact le_top)
      g
    rw [hU g hg, NNReal.one_rpow, one_mul] at key
    exact key
  exact ContinuousLinearMap.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top
    (beurlingL2 ℂ) hp1 hptop hsimple u hu

/-- For every `0 ≤ k < 1`, there exists `p ∈ (2, 4)` such that `k * ‖beurlingLp p‖ < 1`. -/
theorem exists_beurlingLp_mul_lt_one {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ∃ (p : ℝ≥0) (_ : 2 < p) (_ : p < 4),
      ∀ (hfact : Fact (1 ≤ (p : ℝ≥0∞))) (hp1 : 1 < (p : ℝ≥0∞)) (hptop : (p : ℝ≥0∞) ≠ ⊤),
        k * ‖@beurlingLp ℂ _ _ _ (p : ℝ≥0∞) hfact hp1 hptop‖ < 1 := by
  obtain ⟨C₀, hC₀⟩ :=
    exists_eLpNorm_beurlingL2_le (F := ℂ) (p := 4) (by norm_num) ENNReal.ofNat_ne_top
  set C₄ : ℝ≥0 := max C₀ 1
  have hC₄_pos : 1 ≤ C₄ := le_max_right _ _
  have hC₄ : ∀ u : Lp ℂ 2 volume,
      eLpNorm (beurlingL2 ℂ u) 4 volume ≤ C₄ * eLpNorm u 4 volume :=
    fun u ↦ (hC₀ u).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C₀ 1) bot_le)
  have hC₄_ge1 : (1 : ℝ) ≤ (C₄ : ℝ) := by exact_mod_cast hC₄_pos
  have hlim : Tendsto (fun t : ℝ ↦ k * (C₄ : ℝ) ^ (2 - 4 / t)) (𝓝[>] (2 : ℝ)) (𝓝 (k * 1)) := by
    have hbase : Tendsto (fun t : ℝ ↦ (C₄ : ℝ) ^ (2 - 4 / t))
        (𝓝[>] (2 : ℝ)) (𝓝 ((C₄ : ℝ) ^ (0 : ℝ))) := by
      have hexp : Tendsto (fun t : ℝ ↦ 2 - 4 / t) (𝓝[>] (2 : ℝ)) (𝓝 (2 - 4 / (2 : ℝ))) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div tendsto_id two_ne_zero)).mono_left
          nhdsWithin_le_nhds
      rw [show (2 : ℝ) - 4 / 2 = 0 by norm_num] at hexp
      exact (Real.continuousAt_const_rpow (by linarith)).tendsto.comp hexp
    simpa only [Real.rpow_zero] using tendsto_const_nhds.mul hbase
  rw [mul_one] at hlim
  have hev4 : ∀ᶠ t : ℝ in 𝓝[>] (2 : ℝ), t < 4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (2 : ℝ) < 4))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (2 : ℝ), t < 4 ∧ k * (C₄ : ℝ) ^ (2 - 4 / t) < 1 :=
    hev4.and (hlim.eventually (Iio_mem_nhds hk1))
  obtain ⟨t, ⟨ht4, hkt⟩, ht2⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : 0 ≤ t := by linarith
  set p : ℝ≥0 := ⟨t, ht0⟩
  have hp2 : 2 < p := by exact_mod_cast ht2
  have hp4 : p < 4 := by exact_mod_cast ht4
  refine ⟨p, hp2, hp4, fun hfact hp1 hptop ↦ ?_⟩
  have hnorm : ‖@beurlingLp ℂ _ _ _ (p : ℝ≥0∞) hfact hp1 hptop‖ ≤
      (C₄ ^ (2 - 4 / (p : ℝ)) : ℝ≥0) := by
    apply @norm_beurlingLp_le ℂ _ _ _ (p : ℝ≥0∞) hfact hp1 hptop (C₄ ^ (2 - 4 / (p : ℝ)))
    intro u
    by_cases hu : MemLp u (p : ℝ≥0∞) volume
    · exact eLpNorm_beurlingL2_le_rpow hC₄_pos hC₄ hp2 hp4 u hu
    · have htop : eLpNorm u (p : ℝ≥0∞) volume = ⊤ := by
        by_contra hne
        exact hu (memLp_iff.2 (lt_top_iff_ne_top.2 hne))
      have hCne : ((C₄ ^ (2 - 4 / (p : ℝ)) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (NNReal.rpow_pos (lt_of_lt_of_le zero_lt_one hC₄_pos)).ne'
      rw [htop, ENNReal.mul_top hCne]
      exact le_top
  calc k * ‖@beurlingLp ℂ _ _ _ (p : ℝ≥0∞) hfact hp1 hptop‖
      ≤ k * ((C₄ ^ (2 - 4 / (p : ℝ)) : ℝ≥0) : ℝ) := mul_le_mul_of_nonneg_left hnorm hk0
    _ = k * (C₄ : ℝ) ^ (2 - 4 / t) := by rw [NNReal.coe_rpow]; rfl
    _ < 1 := hkt

end BeurlingInterpolation

section CompactBeltramiLp

/-- Multiplication by an a.e. bounded measurable function preserves `MemLp`. -/
theorem memLp_mul_of_ae_norm_le {p : ℝ≥0∞} {k : ℝ} {μ f : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hf : MemLp f p volume) : MemLp (fun z ↦ μ z * f z) p volume := by
  have hle : eLpNorm (fun z ↦ μ z * f z) p volume ≤
      ENNReal.ofReal (max k 0) * eLpNorm f p volume := by
    calc eLpNorm (fun z ↦ μ z * f z) p volume
        ≤ eLpNorm ((max k 0) • f) p volume := by
          refine eLpNorm_mono_ae (hμm.mul hf.aestronglyMeasurable) ?_
          filter_upwards [hμb] with z hz
          rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
          exact mul_le_mul_of_nonneg_right (hz.trans (le_max_left _ _)) (norm_nonneg _)
      _ = ENNReal.ofReal (max k 0) * eLpNorm f p volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (le_max_right _ _)]
  exact memLp_iff.2 (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))

/-- Pointwise multiplication by an `L^∞` function `μ` with `‖μ‖_∞ ≤ k` acts on `L^p(ℂ)` with
Lipschitz constant `k`. -/
def mulBeltramiLp {p : ℝ≥0∞} {k : ℝ}
    {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (u : Lp ℂ p (volume : Measure ℂ)) : Lp ℂ p (volume : Measure ℂ) :=
  (memLp_mul_of_ae_norm_le hμm hμb (Lp.memLp u)).toLp (fun z ↦ μ z * u z)

theorem coeFn_mulBeltramiLp {p : ℝ≥0∞} {k : ℝ}
    {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (u : Lp ℂ p (volume : Measure ℂ)) :
    (mulBeltramiLp hμm hμb u : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ z * u z :=
  MemLp.coeFn_toLp _

theorem norm_mulBeltramiLp_sub_le {p : ℝ≥0∞} {k : ℝ} (hk0 : 0 ≤ k)
    {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (u v : Lp ℂ p (volume : Measure ℂ)) :
    ‖mulBeltramiLp hμm hμb u - mulBeltramiLp hμm hμb v‖ ≤ k * ‖u - v‖ := by
  have hsub : ((mulBeltramiLp hμm hμb u - mulBeltramiLp hμm hμb v :
      Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ μ z * ((u - v : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) z := by
    filter_upwards [Lp.coeFn_sub (mulBeltramiLp hμm hμb u) (mulBeltramiLp hμm hμb v),
      coeFn_mulBeltramiLp hμm hμb u, coeFn_mulBeltramiLp hμm hμb v,
      Lp.coeFn_sub u v] with z h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, mul_sub]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hsub]
  have hle : eLpNorm (fun z ↦ μ z * ((u - v : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) z) p volume ≤
      ENNReal.ofReal k * eLpNorm ((u - v : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) p volume := by
    calc eLpNorm (fun z ↦ μ z * ((u - v : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) z) p volume
        ≤ eLpNorm (k • ((u - v : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ)) p volume := by
          refine eLpNorm_mono_ae (hμm.mul (Lp.aestronglyMeasurable _)) ?_
          filter_upwards [hμb] with z hz
          rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hk0]
          exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ = ENNReal.ofReal k * eLpNorm ((u - v : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) p volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hk0]
  have hfin : ENNReal.ofReal k *
      eLpNorm ((u - v : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) p volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (u - v)).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk0])

theorem norm_mulBeltramiLp_le {p : ℝ≥0∞} {k : ℝ} (hk0 : 0 ≤ k)
    {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (u : Lp ℂ p (volume : Measure ℂ)) :
    ‖mulBeltramiLp hμm hμb u‖ ≤ k * ‖u‖ := by
  have h0 : mulBeltramiLp hμm hμb (0 : Lp ℂ p (volume : Measure ℂ)) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_mulBeltramiLp hμm hμb (0 : Lp ℂ p (volume : Measure ℂ)),
      Lp.coeFn_zero ℂ p (volume : Measure ℂ)] with z h1 h2
    rw [h1, h2, Pi.zero_apply, mul_zero]
  simpa only [h0, sub_zero] using norm_mulBeltramiLp_sub_le hk0 hμm hμb u 0

/-- Compactly supported bounded measurable functions belong to `L^p(ℂ)`. -/
theorem memLp_of_support_subset_closedBall {p : ℝ≥0∞} {k R : ℝ} {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R) :
    MemLp μ p volume := by
  have htop : MemLp μ ⊤ volume := memLp_top_of_bound hμm k hμb
  by_cases hp : p = ⊤
  · exact hp ▸ htop
  · rw [memLp_iff]
    have hle : eLpNorm μ p volume ≤
        eLpNorm ((closedBall (0 : ℂ) R).indicator (fun _ ↦ max k 0)) p volume := by
      refine eLpNorm_mono_ae hμm ?_
      filter_upwards [hμb] with z hz
      by_cases hzB : z ∈ closedBall (0 : ℂ) R
      · rw [Set.indicator_of_mem hzB, Real.norm_of_nonneg (le_max_right _ _)]
        exact hz.trans (le_max_left _ _)
      · have hμ0 : μ z = 0 := Function.notMem_support.mp fun h ↦ hzB (hsupp h)
        rw [hμ0, norm_zero, Set.indicator_of_notMem hzB, norm_zero]
    refine hle.trans_lt ?_
    have hm : volume (closedBall (0 : ℂ) R) < ⊤ := (isCompact_closedBall (0 : ℂ) R).measure_lt_top
    have hmem : MemLp ((closedBall (0 : ℂ) R).indicator (fun _ ↦ max k 0)) p (volume : Measure ℂ) :=
      memLp_indicator_const p (s := closedBall (0 : ℂ) R) (μ := (volume : Measure ℂ))
        measurableSet_closedBall.nullMeasurableSet (max k 0) (Or.inr hm.ne)
    exact hmem.eLpNorm_lt_top

/-- The contraction fixed point `h ∈ L^p(ℂ)` solving `h = μ + μ * B_p h` for compactly supported
`μ` with `‖μ‖_∞ ≤ k` and `k * ‖beurlingLp p‖ < 1`. -/
def thBeltramiSrcLp₁ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1) : Lp ℂ p (volume : Measure ℂ) :=
  let μLp : Lp ℂ p (volume : Measure ℂ) := (memLp_of_support_subset_closedBall hμm hμb hsupp).toLp μ
  let B := beurlingLp (F := ℂ) p hp1 hptop
  let Φ : Lp ℂ p (volume : Measure ℂ) → Lp ℂ p (volume : Measure ℂ) :=
    fun u ↦ μLp + mulBeltramiLp hμm hμb (B u)
  let K : ℝ≥0 := ⟨k * ‖B‖, mul_nonneg hk0 B.opNorm_nonneg⟩
  have hK : K < 1 := by exact_mod_cast hcontr
  have hΦ : ContractingWith K Φ := ⟨hK, LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    dsimp [Φ, K]
    rw [add_sub_add_left_eq_sub]
    calc ‖mulBeltramiLp hμm hμb (B u) - mulBeltramiLp hμm hμb (B v)‖
        ≤ k * ‖B u - B v‖ := norm_mulBeltramiLp_sub_le hk0 hμm hμb (B u) (B v)
      _ = k * ‖B (u - v)‖ := by rw [map_sub]
      _ ≤ k * (‖B‖ * ‖u - v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) hk0
      _ = k * ‖B‖ * ‖u - v‖ := by ring⟩
  ContractingWith.fixedPoint Φ hΦ

/-- The fixed-point identity `h = μ + μ * B_p h` in `L^p(ℂ)`. -/
theorem beltramiSourceLp_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1) :
    thBeltramiSrcLp₁ hp1 hptop hk0 hμm hμb hsupp hcontr =
      (memLp_of_support_subset_closedBall hμm hμb hsupp).toLp μ +
        mulBeltramiLp hμm hμb
          (beurlingLp (F := ℂ) p hp1 hptop
            (thBeltramiSrcLp₁ hp1 hptop hk0 hμm hμb hsupp hcontr)) :=
  (ContractingWith.fixedPoint_isFixedPt _).symm

/-- Almost-everywhere form of the Beltrami source equation `h(z) = μ(z) * (1 + B_p h(z))`. -/
theorem beltramiSourceLp_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1) :
    (thBeltramiSrcLp₁ hp1 hptop hk0 hμm hμb hsupp hcontr : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ μ z * (1 + beurlingLp (F := ℂ) p hp1 hptop
        (thBeltramiSrcLp₁ hp1 hptop hk0 hμm hμb hsupp hcontr) z) := by
  set h := thBeltramiSrcLp₁ hp1 hptop hk0 hμm hμb hsupp hcontr
  have hfix := beltramiSourceLp_eq hp1 hptop hk0 hμm hμb hsupp hcontr
  filter_upwards [
    Lp.coeFn_add ((memLp_of_support_subset_closedBall hμm hμb hsupp).toLp μ)
      (mulBeltramiLp hμm hμb (beurlingLp (F := ℂ) p hp1 hptop h)),
    (memLp_of_support_subset_closedBall (p := p) hμm hμb hsupp).coeFn_toLp,
    coeFn_mulBeltramiLp hμm hμb (beurlingLp (F := ℂ) p hp1 hptop h)] with z hadd hμ hmul
  rw [show h z = (((memLp_of_support_subset_closedBall hμm hμb hsupp).toLp μ +
      mulBeltramiLp hμm hμb (beurlingLp (F := ℂ) p hp1 hptop h) :
        Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) z by rw [← hfix]]
  rw [hadd, Pi.add_apply, hμ, hmul]
  ring

/-- `L^p` norm bound for `thBeltramiSrcLp₁`:
`‖h‖_p ≤ (1 - k * ‖B_p‖)⁻¹ * ‖μ‖_p`. -/
theorem norm_beltramiSourceLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1) :
    ‖thBeltramiSrcLp₁ hp1 hptop hk0 hμm hμb hsupp hcontr‖ ≤
      (1 - k * ‖beurlingLp (F := ℂ) p hp1 hptop‖)⁻¹ *
        ‖(memLp_of_support_subset_closedBall (p := p) hμm hμb hsupp).toLp μ‖ := by
  set h := thBeltramiSrcLp₁ hp1 hptop hk0 hμm hμb hsupp hcontr
  set B := beurlingLp (F := ℂ) p hp1 hptop
  set μLp := (memLp_of_support_subset_closedBall (p := p) hμm hμb hsupp).toLp μ
  have h1 : ‖h‖ ≤ ‖μLp‖ + k * ‖B‖ * ‖h‖ := by
    calc ‖h‖ = ‖μLp + mulBeltramiLp hμm hμb (B h)‖ := by
          rw [← beltramiSourceLp_eq hp1 hptop hk0 hμm hμb hsupp hcontr]
      _ ≤ ‖μLp‖ + ‖mulBeltramiLp hμm hμb (B h)‖ := norm_add_le _ _
      _ ≤ ‖μLp‖ + k * ‖B h‖ := by gcongr; exact norm_mulBeltramiLp_le hk0 hμm hμb (B h)
      _ ≤ ‖μLp‖ + k * (‖B‖ * ‖h‖) := by gcongr; exact B.le_opNorm h
      _ = ‖μLp‖ + k * ‖B‖ * ‖h‖ := by ring
  have hpos : 0 < 1 - k * ‖B‖ := sub_pos.mpr hcontr
  rw [le_inv_mul_iff₀ hpos]
  linarith

/-- Pointwise compactly supported representative of `thBeltramiSrcLp₁`, zero outside
`closedBall 0 R`. -/
def beltramiSourceFun {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1) : ℂ → ℂ :=
  (closedBall (0 : ℂ) R).indicator (thBeltramiSrcLp₁ hp1 hptop hk0 hμm hμb hsupp hcontr)

theorem support_beltramiSourceFun_subset {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1) :
    Function.support (beltramiSourceFun hp1 hptop hk0 hμm hμb hsupp hcontr) ⊆
      closedBall (0 : ℂ) R :=
  Set.support_indicator_subset

theorem beltramiSourceFun_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1) :
    beltramiSourceFun hp1 hptop hk0 hμm hμb hsupp hcontr =ᵐ[volume]
      (thBeltramiSrcLp₁ hp1 hptop hk0 hμm hμb hsupp hcontr : ℂ → ℂ) := by
  filter_upwards [beltramiSourceLp_ae_eq hp1 hptop hk0 hμm hμb hsupp hcontr] with z hz
  dsimp [beltramiSourceFun]
  by_cases hzB : z ∈ closedBall (0 : ℂ) R
  · exact Set.indicator_of_mem hzB _
  · rw [Set.indicator_of_notMem hzB, hz]
    have hμ0 : μ z = 0 := Function.notMem_support.mp fun h ↦ hzB (hsupp h)
    rw [hμ0, zero_mul]

/-- The canonical compact-support Beltrami solution `f(w) = w + T h(w)` normalized by
`f(w) - w → 0` as `|w| → ∞`. -/
def compactBeltramiMap {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1) (w : ℂ) : ℂ :=
  w + cauchyTransform (beltramiSourceFun hp1 hptop hk0 hμm hμb hsupp hcontr) w

/-- Pointwise bound on `cauchyTransform f` outside its support disc `closedBall 0 R`:
for `‖w‖ > R`, `‖cauchyTransform f w‖ ≤ (π * (‖w‖ - R))⁻¹ * ∫ ‖f‖`. -/
theorem norm_cauchyTransform_le_of_lt_norm {f : ℂ → ℂ} {R : ℝ}
    (hf : Integrable f volume) (hsupp : Function.support f ⊆ closedBall (0 : ℂ) R)
    {w : ℂ} (hw : R < ‖w‖) :
    ‖cauchyTransform f w‖ ≤ (Real.pi * (‖w‖ - R))⁻¹ * ∫ z, ‖f z‖ := by
  rw [cauchyTransform_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpos : 0 < ‖w‖ - R := sub_pos.mpr hw
  calc Real.pi⁻¹ * ‖∫ z, (w - z)⁻¹ • f z‖
      ≤ Real.pi⁻¹ * ∫ z, ‖(w - z)⁻¹ • f z‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr Real.pi_pos.le)
    _ ≤ Real.pi⁻¹ * ∫ z, (‖w‖ - R)⁻¹ * ‖f z‖ := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hf.norm.const_mul _) (ae_of_all _ fun z ↦ ?_)) (inv_nonneg.mpr Real.pi_pos.le)
        dsimp only
        by_cases hz : f z = 0
        · simp [hz]
        · have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hsupp hz)
          have hdist : ‖w‖ - R ≤ ‖w - z‖ := by
            have := norm_sub_norm_le w z
            linarith
          rw [norm_smul, norm_inv]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hdist) (norm_nonneg _)
    _ = (Real.pi * (‖w‖ - R))⁻¹ * ∫ z, ‖f z‖ := by
        rw [integral_const_mul, ← mul_assoc, mul_inv]

/-- For `p > 2`, the Hölder conjugate exponent satisfies `p.conjExponent < 2`. -/
private theorem conjExponent_lt_two_of_two_lt {p : ℝ≥0} (hp2 : 2 < p) :
    ((p : ℝ≥0∞)).conjExponent < 2 := by
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast (one_le_two.trans hp2.le)
  have hconj : (p : ℝ≥0∞).HolderConjugate ((p : ℝ≥0∞).conjExponent) := .conjExponent hp1
  have hinv := hconj.inv_add_inv_eq_one
  have hp2' : (2 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp2
  have hpinv : ((p : ℝ≥0∞))⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_strictAnti hp2'
  have hqinv : (2 : ℝ≥0∞)⁻¹ < ((p : ℝ≥0∞).conjExponent)⁻¹ := by
    by_contra hle
    push Not at hle
    have hsum : ((p : ℝ≥0∞))⁻¹ + ((p : ℝ≥0∞).conjExponent)⁻¹ < (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
      ENNReal.add_lt_add_of_lt_of_le (ENNReal.inv_ne_top.mpr hconj.symm.ne_zero) hpinv hle
    rw [hinv, ENNReal.inv_two_add_inv_two] at hsum
    exact lt_irrefl 1 hsum
  exact ENNReal.inv_lt_inv.mp hqinv

/-- Global uniform bound on `cauchyTransform f` for supercritical `L^p` (`2 < p < ∞`) data supported
in `closedBall 0 R`, in terms of `eLpNorm f p`. -/
theorem exists_norm_cauchyTransform_le_global {p : ℝ≥0} (hp2 : 2 < p) {R : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℂ → ℂ}, MemLp f (p : ℝ≥0∞) volume →
      Function.support f ⊆ closedBall (0 : ℂ) R →
      ∀ w : ℂ, ‖cauchyTransform f w‖ ≤ C * (eLpNorm f (p : ℝ≥0∞) volume).toReal := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  set q : ℝ≥0∞ := (p : ℝ≥0∞).conjExponent
  have hconj : (p : ℝ≥0∞).HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1.le
  have hq2 : q < 2 := conjExponent_lt_two_of_two_lt hp2
  set C₁ : ℝ := Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (R + (R + 1))) q volume).toReal
  set V : ℝ := (volume (closedBall (0 : ℂ) R)).toReal
  set C₂ : ℝ := Real.pi⁻¹ * V ^ (1 - 1 / (p : ℝ))
  refine ⟨max C₁ C₂, le_max_of_le_left (by positivity), fun {f} hf hsupp w ↦ ?_⟩
  by_cases hw : w ∈ closedBall (0 : ℂ) (R + 1)
  · calc ‖cauchyTransform f w‖
        ≤ C₁ * (eLpNorm f (p : ℝ≥0∞) volume).toReal :=
          norm_cauchyTransform_le (p := (p : ℝ≥0∞)) (q := q) hq2 hf hsupp hw
      _ ≤ max C₁ C₂ * (eLpNorm f (p : ℝ≥0∞) volume).toReal :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg
  · have hwgt : R + 1 < ‖w‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hw; exact hw
    have hwR : R < ‖w‖ := by linarith
    have h1le : 1 ≤ ‖w‖ - R := by linarith
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have hf1 : Integrable f volume := by
      have hind : Integrable ((closedBall (0 : ℂ) R).indicator f) volume :=
        (integrable_indicator_iff measurableSet_closedBall).2
          ((hf.restrict (closedBall (0 : ℂ) R)).integrable hp1.le)
      rwa [indicator_eq_self.2 hsupp] at hind
    have hint : ∫ z, ‖f z‖ ≤ V ^ (1 - 1 / (p : ℝ)) * (eLpNorm f (p : ℝ≥0∞) volume).toReal := by
      have heq : ∫ z, ‖f z‖ = ∫ z in closedBall (0 : ℂ) R, ‖f z‖ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
          rw [Function.notMem_support.mp fun h ↦ hz (hsupp h), norm_zero]).symm
      rw [heq]
      have hL1 : ENNReal.ofReal (∫ z in closedBall (0 : ℂ) R, ‖f z‖) =
          eLpNorm f 1 (volume.restrict (closedBall (0 : ℂ) R)) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable.restrict,
          ofReal_integral_norm_eq_lintegral_eNorm hf1.integrableOn]
      have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict (closedBall (0 : ℂ) R))
        (f := f) (p := 1) (q := (p : ℝ≥0∞)) hp1.le hf.aestronglyMeasurable.restrict
      rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, one_div,
        ENNReal.coe_toReal] at hmono
      have hfinR : eLpNorm f (p : ℝ≥0∞) (volume.restrict (closedBall (0 : ℂ) R)) *
          volume (closedBall (0 : ℂ) R) ^ (1 - (p : ℝ)⁻¹) ≠ ⊤ := by
        refine ENNReal.mul_ne_top ((eLpNorm_restrict_le _ _ _ _).trans_lt hf.eLpNorm_lt_top).ne ?_
        exact ENNReal.rpow_ne_top_of_nonneg (by
          have hp1' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (one_le_two.trans hp2.le)
          have := inv_le_one_of_one_le₀ hp1'; linarith)
          (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
      have htoReal := ENNReal.toReal_mono hfinR (hL1.symm ▸ hmono)
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
        ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htoReal
      have hle_p : (eLpNorm f (p : ℝ≥0∞) (volume.restrict (closedBall (0 : ℂ) R))).toReal ≤
          (eLpNorm f (p : ℝ≥0∞) volume).toReal :=
        ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
      calc ∫ z in closedBall (0 : ℂ) R, ‖f z‖
          ≤ (eLpNorm f (p : ℝ≥0∞) (volume.restrict (closedBall (0 : ℂ) R))).toReal *
              V ^ (1 - (p : ℝ)⁻¹) := htoReal
        _ ≤ (eLpNorm f (p : ℝ≥0∞) volume).toReal * V ^ (1 - (p : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hle_p (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ = V ^ (1 - 1 / (p : ℝ)) * (eLpNorm f (p : ℝ≥0∞) volume).toReal := by
            rw [one_div, mul_comm]
    calc ‖cauchyTransform f w‖
        ≤ (Real.pi * (‖w‖ - R))⁻¹ * ∫ z, ‖f z‖ :=
          norm_cauchyTransform_le_of_lt_norm hf1 hsupp hwR
      _ ≤ Real.pi⁻¹ * ∫ z, ‖f z‖ :=
          mul_le_mul_of_nonneg_right
            (inv_anti₀ Real.pi_pos (le_mul_of_one_le_right Real.pi_pos.le h1le))
            (integral_nonneg fun _ ↦ norm_nonneg _)
      _ ≤ Real.pi⁻¹ * (V ^ (1 - 1 / (p : ℝ)) * (eLpNorm f (p : ℝ≥0∞) volume).toReal) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.pi_pos.le)
      _ = C₂ * (eLpNorm f (p : ℝ≥0∞) volume).toReal := by ring
      _ ≤ max C₁ C₂ * (eLpNorm f (p : ℝ≥0∞) volume).toReal :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg

/-- Smooth compactly supported approximation of compactly supported `L^p` functions, preserving
support inside `closedBall 0 (R + 1)`. -/
theorem exists_smooth_approx_compactSupport {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {R : ℝ} {f : ℂ → ℂ} (hf : MemLp f p volume)
    (hsupp : Function.support f ⊆ closedBall (0 : ℂ) R) :
    ∃ fn : ℕ → ℂ → ℂ,
      (∀ n, ContDiff ℝ ∞ (fn n)) ∧
      (∀ n, Function.support (fn n) ⊆ closedBall (0 : ℂ) (R + 1)) ∧
      Tendsto (fun n ↦ eLpNorm (fn n - f) p volume) atTop (𝓝 0) := by
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    { rIn := 1 / (2 * (n + 2 : ℝ))
      rOut := 1 / (n + 2 : ℝ)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith }
  have hφ_lim : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    simp only [φ, one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  refine ⟨fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f,
    fun n ↦ ?_, fun n ↦ ?_, tendsto_eLpNorm_normed_convolution_sub hptop hφ_lim hf⟩
  · have hf1 : LocallyIntegrable f volume :=
      (hf.locallyIntegrable (Fact.out : 1 ≤ p))
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).contDiff_normed (n := (⊤ : ℕ∞))) hf1
  · intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    rw [not_le] at hgt
    apply hx
    dsimp only
    rw [convolution_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Pi.zero_apply]
    by_cases ht : t ∈ closedBall (0 : ℂ) 1
    · have hxsub : x - t ∉ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, not_le]
        have ht1 : ‖t‖ ≤ 1 := mem_closedBall_zero_iff.mp ht
        have := norm_sub_norm_le x t
        linarith
      rw [Function.notMem_support.mp fun h ↦ hxsub (hsupp h),
        ContinuousLinearMap.lsmul_apply, smul_zero]
    · have ht_out : (φ n).normed volume t = 0 := by
        apply Function.notMem_support.mp
        rw [(φ n).support_normed_eq, mem_ball_zero_iff, not_lt]
        have ht1 : 1 < ‖t‖ := not_le.mp (mem_closedBall_zero_iff.not.mp ht)
        have hrout : (φ n).rOut ≤ 1 := by
          dsimp [φ]; rw [div_le_one (by positivity)]; linarith
        linarith
      rw [ht_out, ContinuousLinearMap.lsmul_apply, zero_smul]

/-- **Global Morrey `(1 - 2/p)`-Hölder continuity of the Cauchy transform** for `2 < p < ∞` and
compactly supported `L^p` data: `‖T f w₁ - T f w₂‖ ≤ C(p) * ‖f‖_p * ‖w₁ - w₂‖ ^ (1 - 2 / p)`. -/
theorem exists_holderWith_cauchyTransform {p : ℝ≥0} (hp2 : 2 < p) :
    ∃ C : ℝ≥0, ∀ {R : ℝ} {f : ℂ → ℂ}, MemLp f (p : ℝ≥0∞) volume →
      Function.support f ⊆ closedBall (0 : ℂ) R →
      HolderWith (C * (eLpNorm f (p : ℝ≥0∞) volume).toNNReal) (1 - 2 / p) (cauchyTransform f) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨hp1.le⟩
  obtain ⟨Cb, hCb⟩ := exists_eLpNorm_fderiv_cauchyTransform_le (F := ℂ) hp1 hptop
  have hfinrank : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  set Cm : ℝ≥0 := Real.toNNReal
    (2 ^ (2 + 1) / (2 * volume.real (ball (0 : ℂ) 1)) *
      (2 * volume.real (ball (0 : ℂ) 1) * (p - 1) /
        (p - 2)) ^ (1 - 1 / (p : ℝ)) *
      2 ^ (1 - 2 / (p : ℝ)))
  refine ⟨Cm * Cb, fun {R f} hf hsupp ↦ ?_⟩
  obtain ⟨fn, hfn_sm, hfn_supp, hfn_lim⟩ :=
    exists_smooth_approx_compactSupport hptop hf hsupp
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_cauchyTransform_le_global hp2 (R := R + 1)
  have hpt : ∀ w : ℂ, Tendsto (fun n ↦ cauchyTransform (fn n) w) atTop
      (𝓝 (cauchyTransform f w)) := by
    intro w
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ n, ‖cauchyTransform (fn n) w - cauchyTransform f w‖ ≤
        Cg * (eLpNorm (fn n - f) (p : ℝ≥0∞) volume).toReal := by
      intro n
      have hfn_mem : MemLp (fn n) (p : ℝ≥0∞) volume :=
        (hfn_sm n).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall 0 (R + 1)) (hfn_supp n))
      have hsub_supp : Function.support (fn n - f) ⊆ closedBall (0 : ℂ) (R + 1) := by
        intro z hz
        rw [Function.mem_support, Pi.sub_apply] at hz
        by_cases h1 : fn n z = 0
        · exact closedBall_subset_closedBall (by linarith)
            (hsupp (Function.mem_support.mpr fun h2 ↦ hz (by simp [h1, h2])))
        · exact hfn_supp n (Function.mem_support.mpr h1)
      have hsub_eq : cauchyTransform (fn n) w - cauchyTransform f w =
          cauchyTransform (fn n - f) w := by
        have hconj : (p : ℝ≥0∞).HolderConjugate (p : ℝ≥0∞).conjExponent :=
          ENNReal.HolderConjugate.conjExponent hp1.le
        have hq2 : (p : ℝ≥0∞).conjExponent < 2 := conjExponent_lt_two_of_two_lt hp2
        have hi1 := integrable_sub_inv_smul_of_memLp hq2 hfn_mem (hfn_supp n) w
        have hi2 := integrable_sub_inv_smul_of_memLp hq2 hf
          (hsupp.trans (closedBall_subset_closedBall (show R ≤ R + 1 by linarith))) w
        rw [cauchyTransform_apply, cauchyTransform_apply, cauchyTransform_apply,
          ← smul_sub, ← integral_sub hi1 hi2]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [Pi.sub_apply, mul_sub])
      rw [hsub_eq]
      exact hCg (hfn_mem.sub hf) hsub_supp w
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
    have h0 : Tendsto (fun n ↦ (eLpNorm (fn n - f) (p : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hfn_lim
    simpa using tendsto_const_nhds.mul h0
  have hnorm_lim : Tendsto (fun n ↦ eLpNorm (fn n) (p : ℝ≥0∞) volume) atTop
      (𝓝 (eLpNorm f (p : ℝ≥0∞) volume)) := by
    have hdist : ∀ n, eLpNorm (fn n) (p : ℝ≥0∞) volume ≤
        eLpNorm f (p : ℝ≥0∞) volume + eLpNorm (fn n - f) (p : ℝ≥0∞) volume := by
      intro n
      calc eLpNorm (fn n) (p : ℝ≥0∞) volume
          = eLpNorm (f + (fn n - f)) (p : ℝ≥0∞) volume := by congr 1; ext z; simp
        _ ≤ eLpNorm f (p : ℝ≥0∞) volume + eLpNorm (fn n - f) (p : ℝ≥0∞) volume :=
            eLpNorm_add_le hp1.le
    have hdist' : ∀ n, eLpNorm f (p : ℝ≥0∞) volume ≤
        eLpNorm (fn n) (p : ℝ≥0∞) volume + eLpNorm (fn n - f) (p : ℝ≥0∞) volume := by
      intro n
      calc eLpNorm f (p : ℝ≥0∞) volume
          = eLpNorm (fn n + -(fn n - f)) (p : ℝ≥0∞) volume := by congr 1; ext z; simp
        _ ≤ eLpNorm (fn n) (p : ℝ≥0∞) volume + eLpNorm (-(fn n - f)) (p : ℝ≥0∞) volume :=
            eLpNorm_add_le hp1.le
        _ = eLpNorm (fn n) (p : ℝ≥0∞) volume + eLpNorm (fn n - f) (p : ℝ≥0∞) volume := by
            rw [eLpNorm_neg]
    have hfn_toReal : Tendsto (fun n ↦ (eLpNorm (fn n) (p : ℝ≥0∞) volume).toReal) atTop
        (𝓝 (eLpNorm f (p : ℝ≥0∞) volume).toReal) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hfn_lim)
      have hfn_mem : MemLp (fn n) (p : ℝ≥0∞) volume :=
        (hfn_sm n).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall 0 (R + 1)) (hfn_supp n))
      have hsub_fin : eLpNorm (fn n - f) (p : ℝ≥0∞) volume ≠ ⊤ :=
        (hfn_mem.sub hf).eLpNorm_ne_top
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hsub_fin⟩) (hdist n)
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hfn_mem.eLpNorm_ne_top, hsub_fin⟩) (hdist' n)
      rw [ENNReal.toReal_add hf.eLpNorm_ne_top hsub_fin] at h1
      rw [ENNReal.toReal_add hfn_mem.eLpNorm_ne_top hsub_fin] at h2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    simpa [ENNReal.ofReal_toReal hf.eLpNorm_ne_top] using
      ((ENNReal.continuous_ofReal.tendsto _).comp hfn_toReal).congr fun n ↦ by
        have hfn_mem : MemLp (fn n) (p : ℝ≥0∞) volume :=
          (hfn_sm n).continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact
              (isCompact_closedBall 0 (R + 1)) (hfn_supp n))
        exact ENNReal.ofReal_toReal hfn_mem.eLpNorm_ne_top
  intro x y
  have hstep : ∀ n, edist (cauchyTransform (fn n) x) (cauchyTransform (fn n) y) ≤
      (((Cm * Cb) * (eLpNorm (fn n) (p : ℝ≥0∞) volume).toNNReal : ℝ≥0) : ℝ≥0∞) *
        edist x y ^ ((1 - 2 / p : ℝ≥0) : ℝ) := by
    intro n
    have hc : HasCompactSupport (fn n) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1)) (hfn_supp n)
    have hfn_mem : MemLp (fn n) (p : ℝ≥0∞) volume :=
      (hfn_sm n).continuous.memLp_of_hasCompactSupport hc
    have hDu_le := hCb (fn n) hc (hfn_sm n)
    have hDu_ne : eLpNorm (fderiv ℝ (cauchyTransform (fn n))) (p : ℝ≥0∞) volume ≠ ⊤ :=
      (hDu_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfn_mem.eLpNorm_lt_top)).ne
    have hmor := holderWith_of_contDiff_of_finrank_lt (μ := volume)
      ((hc.contDiff_cauchyTransform (hfn_sm n)).of_le (by simp))
      (by rwa [hfinrank]) hDu_ne x y
    rw [hfinrank] at hmor
    refine hmor.trans ?_
    have hcoe : (Cm * (eLpNorm (fderiv ℝ (cauchyTransform (fn n))) (p : ℝ≥0∞) volume).toNNReal :
        ℝ≥0) ≤ (Cm * Cb) * (eLpNorm (fn n) (p : ℝ≥0∞) volume).toNNReal := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hDu_ne, ENNReal.coe_mul,
        ENNReal.coe_toNNReal hfn_mem.eLpNorm_ne_top]
      exact hDu_le
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    simpa only [Nat.cast_ofNat] using ENNReal.coe_le_coe.mpr hcoe
  have hed : Tendsto (fun n ↦ edist (cauchyTransform (fn n) x) (cauchyTransform (fn n) y)) atTop
      (𝓝 (edist (cauchyTransform f x) (cauchyTransform f y))) :=
    (hpt x).edist (hpt y)
  have hrhs : Tendsto (fun n ↦
      (((Cm * Cb) * (eLpNorm (fn n) (p : ℝ≥0∞) volume).toNNReal : ℝ≥0) : ℝ≥0∞) *
        edist x y ^ ((1 - 2 / p : ℝ≥0) : ℝ)) atTop
      (𝓝 ((((Cm * Cb) * (eLpNorm f (p : ℝ≥0∞) volume).toNNReal : ℝ≥0) : ℝ≥0∞) *
        edist x y ^ ((1 - 2 / p : ℝ≥0) : ℝ))) := by
    have htoNN : Tendsto (fun n ↦ (eLpNorm (fn n) (p : ℝ≥0∞) volume).toNNReal) atTop
        (𝓝 (eLpNorm f (p : ℝ≥0∞) volume).toNNReal) :=
      (ENNReal.tendsto_toNNReal hf.eLpNorm_ne_top).comp hnorm_lim
    refine ENNReal.Tendsto.mul_const ?_
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (NNReal.coe_nonneg _) (edist_ne_top x y)))
    exact ENNReal.tendsto_coe.mpr (tendsto_const_nhds.mul htoNN)
  exact le_of_tendsto_of_tendsto' hed hrhs hstep

/-- Real-linear map `v ↦ a * v + b * conj v` built from Wirtinger derivatives `∂ = a`, `∂̄ = b`. -/
def wirtingerCLM (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • Complex.conjCLE.toContinuousLinearMap

@[simp]
theorem wirtingerCLM_apply (a b v : ℂ) : wirtingerCLM a b v = a * v + b * conj v := rfl

theorem wirtingerCLM_fderiv (u : ℂ → ℂ) (z : ℂ) :
    wirtingerCLM (wirtingerDeriv u z 1) (conjWirtingerDeriv u z 1) = fderiv ℝ u z := by
  ext v
  simp only [wirtingerCLM_apply, fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
    smul_eq_mul]
  ring

theorem wirtingerCLM_conj_eq (a b : ℂ) :
    (2 : ℂ)⁻¹ • (wirtingerCLM a b 1 + I • wirtingerCLM a b I) = b := by
  simp only [wirtingerCLM_apply, map_one, Complex.conj_I, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem wirtingerCLM_hol_eq (a b : ℂ) :
    (2 : ℂ)⁻¹ • (wirtingerCLM a b 1 - I • wirtingerCLM a b I) = a := by
  simp only [wirtingerCLM_apply, map_one, Complex.conj_I, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem det_wirtingerCLM (a b : ℂ) :
    (wirtingerCLM a b).toLinearMap.det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (wirtingerCLM a b).toLinearMap =
      !![a.re + b.re, -a.im + b.im; a.im + b.im, a.re - b.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
        wirtingerCLM_apply, sub_eq_add_neg]
  rw [hmat, Matrix.det_fin_two_of, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  ring

/-- Convergence in `L^p(ℂ)` (`1 ≤ p < ∞`) implies convergence of integrals against any continuous
compactly supported real test function. -/
private theorem tendsto_integral_smul_of_tendsto_eLpNorm {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {φ : ℂ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {gn : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hgn : ∀ n, MemLp (gn n) p volume) (hg : MemLp g p volume)
    (hlim : Tendsto (fun n ↦ eLpNorm (gn n - g) p volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, φ z • gn n z) atTop (𝓝 (∫ z, φ z • g z)) := by
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ
  set K : Set ℂ := tsupport φ
  have hKc : IsCompact K := hφc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKfin
  have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ n, ‖(∫ z, φ z • gn n z) - (∫ z, φ z • g z)‖ ≤
      M * (volume K).toReal ^ (1 - 1 / p.toReal) * (eLpNorm (gn n - g) p volume).toReal := by
    intro n
    have hi1 : Integrable (fun z ↦ φ z • gn n z) volume :=
      ((hgn n).locallyIntegrable hp1).integrable_smul_left_of_hasCompactSupport hφ hφc
    have hi2 : Integrable (fun z ↦ φ z • g z) volume :=
      (hg.locallyIntegrable hp1).integrable_smul_left_of_hasCompactSupport hφ hφc
    have hdiff_int : Integrable (fun z ↦ ‖gn n z - g z‖) (volume.restrict K) :=
      (((hgn n).sub hg).restrict K).integrable hp1 |>.norm
    have hsub_eq : (∫ z, φ z • gn n z) - (∫ z, φ z • g z) =
        ∫ z in K, φ z • (gn n z - g z) := by
      rw [← integral_sub hi1 hi2]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun z hz ↦ ?_).symm.trans ?_
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, zero_smul, sub_self]
      · exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [smul_sub])
    rw [hsub_eq]
    have h1 : ‖∫ z in K, φ z • (gn n z - g z)‖ ≤ M * ∫ z in K, ‖gn n z - g z‖ := by
      calc ‖∫ z in K, φ z • (gn n z - g z)‖
          ≤ ∫ z in K, ‖φ z • (gn n z - g z)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z in K, M * ‖gn n z - g z‖ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hdiff_int.const_mul M) (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
        _ = M * ∫ z in K, ‖gn n z - g z‖ := integral_const_mul _ _
    have hL1 : ENNReal.ofReal (∫ z in K, ‖gn n z - g z‖) =
        eLpNorm (gn n - g) 1 (volume.restrict K) := by
      rw [eLpNorm_one_eq_lintegral_eNorm ((hgn n).sub hg).aestronglyMeasurable.restrict]
      simpa only [Pi.sub_apply] using
        ofReal_integral_norm_eq_lintegral_eNorm (((hgn n).sub hg).restrict K |>.integrable hp1)
    have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict K) (f := gn n - g) (p := 1) (q := p) hp1
      ((hgn n).sub hg).aestronglyMeasurable.restrict
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at hmono
    have hexp : 0 ≤ 1 - 1 / p.toReal := by
      have hp1r : (1 : ℝ) ≤ p.toReal := by
        simpa only [ENNReal.toReal_one] using
          (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp1
      have := div_le_one_of_le₀ hp1r (by linarith)
      linarith
    have hfin : eLpNorm (gn n - g) p (volume.restrict K) *
        volume K ^ (1 - 1 / p.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top
        ((eLpNorm_restrict_le _ _ _ _).trans_lt ((hgn n).sub hg).eLpNorm_lt_top).ne
        (ENNReal.rpow_ne_top_of_nonneg hexp hKfin)
    have htoReal := ENNReal.toReal_mono hfin (hL1.symm ▸ hmono)
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htoReal
    have hres : (eLpNorm (gn n - g) p (volume.restrict K)).toReal ≤
        (eLpNorm (gn n - g) p volume).toReal :=
      ENNReal.toReal_mono ((hgn n).sub hg).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
    have h2 : ∫ z in K, ‖gn n z - g z‖ ≤
        (volume K).toReal ^ (1 - 1 / p.toReal) * (eLpNorm (gn n - g) p volume).toReal := by
      calc ∫ z in K, ‖gn n z - g z‖
          ≤ (eLpNorm (gn n - g) p (volume.restrict K)).toReal *
              (volume K).toReal ^ (1 - 1 / p.toReal) := htoReal
        _ ≤ (eLpNorm (gn n - g) p volume).toReal *
              (volume K).toReal ^ (1 - 1 / p.toReal) :=
            mul_le_mul_of_nonneg_right hres (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ = (volume K).toReal ^ (1 - 1 / p.toReal) * (eLpNorm (gn n - g) p volume).toReal :=
            mul_comm _ _
    calc ‖∫ z in K, φ z • (gn n z - g z)‖
        ≤ M * ∫ z in K, ‖gn n z - g z‖ := h1
      _ ≤ M * ((volume K).toReal ^ (1 - 1 / p.toReal) * (eLpNorm (gn n - g) p volume).toReal) :=
          mul_le_mul_of_nonneg_left h2 hM0
      _ = M * (volume K).toReal ^ (1 - 1 / p.toReal) * (eLpNorm (gn n - g) p volume).toReal := by
          ring
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
  have h0 : Tendsto (fun n ↦ (eLpNorm (gn n - g) p volume).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  simpa using tendsto_const_nhds.mul h0

/-- **Weak Fréchet derivative of the Cauchy transform** for supercritical `L^p` (`2 < p < ∞`)
compactly supported data: `D (T f) = wirtingerCLM (B_p f) f` weakly on `ℂ`. -/
theorem hasWeakFDerivOn_cauchyTransform {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {R : ℝ} {f : ℂ → ℂ} (hf : MemLp f (p : ℝ≥0∞) volume)
    (hsupp : Function.support f ⊆ closedBall (0 : ℂ) R) :
    HasWeakFDerivOn volume ⊤ (cauchyTransform f)
      (fun z ↦ wirtingerCLM
        (beurlingLp (F := ℂ) (p : ℝ≥0∞) (by exact_mod_cast (one_lt_two.trans hp2))
          ENNReal.coe_ne_top (hf.toLp f) z)
        (f z)) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  set B := beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 hptop
  obtain ⟨Ch, hCh⟩ := exists_holderWith_cauchyTransform hp2
  have hTf_cont : Continuous (cauchyTransform f) :=
    (hCh hf hsupp).continuous
      (tsub_pos_iff_lt.mpr ((div_lt_one (zero_lt_two.trans hp2)).mpr hp2))
  obtain ⟨fn, hfn_sm, hfn_supp, hfn_lim⟩ :=
    exists_smooth_approx_compactSupport hptop hf hsupp
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_cauchyTransform_le_global hp2 (R := R + 1)
  have hfn_c : ∀ n, HasCompactSupport (fn n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1)) (hfn_supp n)
  have hfn_mem : ∀ n, MemLp (fn n) (p : ℝ≥0∞) volume := fun n ↦
    (hfn_sm n).continuous.memLp_of_hasCompactSupport (hfn_c n)
  have hB_lim : Tendsto (fun n ↦ eLpNorm
      ((B ((hfn_mem n).toLp (fn n)) : ℂ → ℂ) - (B (hf.toLp f) : ℂ → ℂ)) (p : ℝ≥0∞) volume)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖B ((hfn_mem n).toLp (fn n)) - B (hf.toLp f)‖)
        atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ ‖B‖ * (eLpNorm (fn n - f) (p : ℝ≥0∞) volume).toReal)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · rw [← map_sub]
        refine (B.le_opNorm _).trans_eq ?_
        congr 1
        rw [Lp.norm_def]
        have hae : (((hfn_mem n).toLp (fn n) - hf.toLp f :
            Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ) =ᵐ[volume] fn n - f := by
          filter_upwards [Lp.coeFn_sub ((hfn_mem n).toLp (fn n)) (hf.toLp f),
            (hfn_mem n).coeFn_toLp, hf.coeFn_toLp] with z h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
        rw [eLpNorm_congr_ae hae]
      · have h0 : Tendsto (fun n ↦ (eLpNorm (fn n - f) (p : ℝ≥0∞) volume).toReal)
            atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hfn_lim
        simpa using tendsto_const_nhds.mul h0
    have hcongr : ∀ n, eLpNorm
        ((B ((hfn_mem n).toLp (fn n)) : ℂ → ℂ) - (B (hf.toLp f) : ℂ → ℂ)) (p : ℝ≥0∞) volume =
        ENNReal.ofReal ‖B ((hfn_mem n).toLp (fn n)) - B (hf.toLp f)‖ := by
      intro n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    simp_rw [hcongr]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  rw [hasWeakFDerivOn_iff]
  intro v
  have hBv : MemLp (fun z ↦ B (hf.toLp f) z * v + f z * conj v) (p : ℝ≥0∞) volume :=
    ((Lp.memLp (B (hf.toLp f))).mul_const v).add (hf.mul_const (conj v))
  rw [hasWeakLineDerivOn_iff (hTf_cont.locallyIntegrable.locallyIntegrableOn _)
    (by simpa only [wirtingerCLM_apply] using
      (hBv.locallyIntegrable hp1.le).locallyIntegrableOn _)]
  intro φ hφ hφc _
  have hstep : ∀ n, ∫ z, lineDeriv ℝ φ z v • cauchyTransform (fn n) z =
      -∫ z, φ z • (B ((hfn_mem n).toLp (fn n)) z * v + fn n z * conj v) := by
    intro n
    have hsm : ContDiff ℝ ∞ (cauchyTransform (fn n)) :=
      (hfn_c n).contDiff_cauchyTransform (hfn_sm n)
    have hwk := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
      ((hsm.continuous_fderiv (by simp)).locallyIntegrable.locallyIntegrableOn _)
      (fun z _ ↦ (hsm.differentiable (by simp)).differentiableAt)
    have hid : ∫ z, lineDeriv ℝ φ z v • cauchyTransform (fn n) z =
        -∫ z, φ z • fderiv ℝ (cauchyTransform (fn n)) z v :=
      (hasWeakFDerivOn_iff.mp hwk v).integral_lineDeriv_smul_eq_neg_integral_smul
        ⟨φ, hφ, hφc, subset_univ _⟩
    rw [hid]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hfn_c n).wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp (hfn_sm n)
      hp1 hptop] with z hz
    rw [← wirtingerCLM_fderiv, wirtingerCLM_apply, hz,
      (hfn_c n).conjWirtingerDeriv_cauchyTransform ((hfn_sm n).of_le (by simp)) z]
  have hlhs : Tendsto (fun n ↦ ∫ z, lineDeriv ℝ φ z v • cauchyTransform (fn n) z) atTop
      (𝓝 (∫ z, lineDeriv ℝ φ z v • cauchyTransform f z)) := by
    have hld_cont : Continuous (fun z ↦ lineDeriv ℝ φ z v) := by
      have : (fun z ↦ lineDeriv ℝ φ z v) = fun z ↦ fderiv ℝ φ z v := funext fun z ↦
        (hφ.differentiable (by simp) z).lineDeriv_eq_fderiv
      rw [this]
      exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hld_c : HasCompactSupport (fun z ↦ lineDeriv ℝ φ z v) :=
      HasCompactSupport.of_support_subset_isCompact hφc fun z hz ↦ by
        by_contra hnot
        exact hz (lineDeriv_of_notMem_tsupport hnot v)
    obtain ⟨M, hM⟩ := hld_c.exists_bound_of_continuous hld_cont
    set K := tsupport (fun z ↦ lineDeriv ℝ φ z v)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hKfin : volume K < ⊤ := hld_c.measure_lt_top
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n, ‖(∫ z, lineDeriv ℝ φ z v • cauchyTransform (fn n) z) -
        (∫ z, lineDeriv ℝ φ z v • cauchyTransform f z)‖ ≤
        M * (volume K).toReal * (Cg * (eLpNorm (fn n - f) (p : ℝ≥0∞) volume).toReal) := by
      intro n
      have hTn_cont : Continuous (cauchyTransform (fn n)) :=
        ((hfn_c n).contDiff_cauchyTransform (hfn_sm n)).continuous
      have hi1 : Integrable (fun z ↦ lineDeriv ℝ φ z v • cauchyTransform (fn n) z) volume :=
        hTn_cont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hld_cont hld_c
      have hi2 : Integrable (fun z ↦ lineDeriv ℝ φ z v • cauchyTransform f z) volume :=
        hTf_cont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hld_cont hld_c
      have hsub_supp : Function.support (fn n - f) ⊆ closedBall (0 : ℂ) (R + 1) := by
        intro z hz
        rw [Function.mem_support, Pi.sub_apply] at hz
        by_cases h1 : fn n z = 0
        · exact closedBall_subset_closedBall (by linarith)
            (hsupp (Function.mem_support.mpr fun h2 ↦ hz (by simp [h1, h2])))
        · exact hfn_supp n (Function.mem_support.mpr h1)
      have hpt_le : ∀ w, ‖cauchyTransform (fn n) w - cauchyTransform f w‖ ≤
          Cg * (eLpNorm (fn n - f) (p : ℝ≥0∞) volume).toReal := by
        intro w
        have hq2 : (p : ℝ≥0∞).conjExponent < 2 := conjExponent_lt_two_of_two_lt hp2
        have h1 := integrable_sub_inv_smul_of_memLp hq2 (hfn_mem n) (hfn_supp n) w
        have h2 := integrable_sub_inv_smul_of_memLp hq2 hf
          (hsupp.trans (closedBall_subset_closedBall (show R ≤ R + 1 by linarith))) w
        have hsub : cauchyTransform (fn n) w - cauchyTransform f w =
            cauchyTransform (fn n - f) w := by
          rw [cauchyTransform_apply, cauchyTransform_apply, cauchyTransform_apply,
            ← smul_sub, ← integral_sub h1 h2]
          congr 1
          exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [Pi.sub_apply, mul_sub])
        rw [hsub]
        exact hCg ((hfn_mem n).sub hf) hsub_supp w
      have hset : (∫ z, lineDeriv ℝ φ z v • cauchyTransform (fn n) z) -
          (∫ z, lineDeriv ℝ φ z v • cauchyTransform f z) =
          ∫ z in K, lineDeriv ℝ φ z v • (cauchyTransform (fn n) z - cauchyTransform f z) := by
        rw [← integral_sub hi1 hi2]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
          fun z hz ↦ ?_).symm.trans ?_
        · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, zero_smul, sub_self]
        · exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [smul_sub])
      rw [hset]
      calc ‖∫ z in K, lineDeriv ℝ φ z v • (cauchyTransform (fn n) z - cauchyTransform f z)‖
          ≤ ∫ z in K, ‖lineDeriv ℝ φ z v • (cauchyTransform (fn n) z - cauchyTransform f z)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in K, M * (Cg * (eLpNorm (fn n - f) (p : ℝ≥0∞) volume).toReal) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrableOn_const hKfin.ne) (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [norm_smul]
            exact mul_le_mul (hM z) (hpt_le z) (norm_nonneg _) hM0
        _ = M * (volume K).toReal * (Cg * (eLpNorm (fn n - f) (p : ℝ≥0∞) volume).toReal) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have h0 : Tendsto (fun n ↦ (eLpNorm (fn n - f) (p : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hfn_lim
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul h0)
  have hrhs : Tendsto (fun n ↦
      -∫ z, φ z • (B ((hfn_mem n).toLp (fn n)) z * v + fn n z * conj v)) atTop
      (𝓝 (-∫ z, φ z • wirtingerCLM (B (hf.toLp f) z) (f z) v)) := by
    have hgn : ∀ n, MemLp (fun z ↦ B ((hfn_mem n).toLp (fn n)) z * v + fn n z * conj v)
        (p : ℝ≥0∞) volume := fun n ↦
      ((Lp.memLp _).mul_const v).add ((hfn_mem n).mul_const (conj v))
    have hcomb_lim : Tendsto (fun n ↦ eLpNorm
        ((fun z ↦ B ((hfn_mem n).toLp (fn n)) z * v + fn n z * conj v) -
          (fun z ↦ B (hf.toLp f) z * v + f z * conj v)) (p : ℝ≥0∞) volume) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n ↦ ‖v‖ₑ * eLpNorm
          ((B ((hfn_mem n).toLp (fn n)) : ℂ → ℂ) - (B (hf.toLp f) : ℂ → ℂ)) (p : ℝ≥0∞) volume +
          ‖conj v‖ₑ * eLpNorm (fn n - f) (p : ℝ≥0∞) volume) ?_ (fun _ ↦ bot_le) (fun n ↦ ?_)
      · simpa using (ENNReal.Tendsto.const_mul hB_lim (.inr (by simp))).add
          (ENNReal.Tendsto.const_mul hfn_lim (.inr (by simp)))
      · have hsplit : ((fun z ↦ B ((hfn_mem n).toLp (fn n)) z * v + fn n z * conj v) -
            (fun z ↦ B (hf.toLp f) z * v + f z * conj v)) =
            v • ((B ((hfn_mem n).toLp (fn n)) : ℂ → ℂ) - (B (hf.toLp f) : ℂ → ℂ)) +
            (conj v) • (fn n - f) := by
          ext z; simp [Pi.sub_apply, smul_eq_mul]; ring
        rw [hsplit]
        refine (eLpNorm_add_le hp1.le).trans ?_
        rw [eLpNorm_const_smul, eLpNorm_const_smul]
    simpa only [wirtingerCLM_apply] using
      (tendsto_integral_smul_of_tendsto_eLpNorm hp1.le hptop hφ.continuous hφc hgn hBv
        hcomb_lim).neg
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hstep n).symm)

/-- The compact-support Beltrami solution `f` is globally continuous (in fact `f - id` is globally
`(1 - 2/p)`-Hölder). -/
theorem continuous_compactBeltramiMap {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) :
    Continuous (compactBeltramiMap (p := (p : ℝ≥0∞))
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  obtain ⟨Ch, hCh⟩ := exists_holderWith_cauchyTransform hp2
  have hh_mem : MemLp (beltramiSourceFun (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top
      hk0 hμm hμb hsupp hcontr) (p : ℝ≥0∞) volume :=
    (Lp.memLp _).ae_eq
      (beltramiSourceFun_ae_eq hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr).symm
  have hT_cont : Continuous (cauchyTransform
      (beltramiSourceFun (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top
        hk0 hμm hμb hsupp hcontr)) :=
    (hCh hh_mem (support_beltramiSourceFun_subset _ _ _ _ _ _ _)).continuous
      (tsub_pos_iff_lt.mpr ((div_lt_one (zero_lt_two.trans hp2)).mpr hp2))
  exact continuous_id.add hT_cont

/-- Normalization at infinity: `compactBeltramiMap μ w - w → 0` as `|w| → ∞`. -/
theorem tendsto_compactBeltramiMap_sub_id_cocompact {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) :
    Tendsto (fun w ↦ compactBeltramiMap (p := (p : ℝ≥0∞))
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top
      hk0 hμm hμb hsupp hcontr w - w)
      (cocompact ℂ) (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  set hfun := beltramiSourceFun (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top
    hk0 hμm hμb hsupp hcontr
  have hh_mem : MemLp hfun (p : ℝ≥0∞) volume :=
    (Lp.memLp _).ae_eq
      (beltramiSourceFun_ae_eq hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr).symm
  have hh_supp : Function.support hfun ⊆ closedBall (0 : ℂ) R :=
    support_beltramiSourceFun_subset _ _ _ _ _ _ _
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hh1 : Integrable hfun volume := by
    have hind : Integrable ((closedBall (0 : ℂ) R).indicator hfun) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        ((hh_mem.restrict (closedBall (0 : ℂ) R)).integrable hp1.le)
    rwa [indicator_eq_self.2 hh_supp] at hind
  have heq : (fun w ↦ compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top
      hk0 hμm hμb hsupp hcontr w - w) = cauchyTransform hfun := by
    ext w; simp [compactBeltramiMap, hfun]
  rw [heq, tendsto_zero_iff_norm_tendsto_zero]
  have hnorm_atTop : Tendsto (fun w : ℂ ↦ ‖w‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop
  have hlim : Tendsto (fun w ↦ (Real.pi * (‖w‖ - R))⁻¹ * ∫ z, ‖hfun z‖)
      (cocompact ℂ) (𝓝 0) := by
    have hsub : Tendsto (fun w ↦ Real.pi * (‖w‖ - R)) (cocompact ℂ) atTop :=
      Tendsto.const_mul_atTop Real.pi_pos (hnorm_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_inv_atTop_zero.comp hsub).mul_const (∫ z, ‖hfun z‖)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hnorm_atTop.eventually (eventually_gt_atTop R)] with w hw
  exact norm_cauchyTransform_le_of_lt_norm hh1 hh_supp hw

/-- Weak Fréchet derivative of `compactBeltramiMap`: `∂f = 1 + B_p h`, `∂̄f = h`. -/
theorem hasWeakFDerivOn_compactBeltramiMap {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) :
    HasWeakFDerivOn volume ⊤
      (compactBeltramiMap (p := (p : ℝ≥0∞))
        (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr)
      (fun z ↦ wirtingerCLM
        (1 + beurlingLp (F := ℂ) (p : ℝ≥0∞)
          (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top
          (thBeltramiSrcLp₁ (p := (p : ℝ≥0∞))
            (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top
            hk0 hμm hμb hsupp hcontr) z)
        (beltramiSourceFun (p := (p : ℝ≥0∞))
          (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top
          hk0 hμm hμb hsupp hcontr z)) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  set hLp := thBeltramiSrcLp₁ (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top
    hk0 hμm hμb hsupp hcontr
  set hfun := beltramiSourceFun (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top
    hk0 hμm hμb hsupp hcontr
  have hae : hfun =ᵐ[volume] (hLp : ℂ → ℂ) :=
    beltramiSourceFun_ae_eq hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr
  have hh_mem : MemLp hfun (p : ℝ≥0∞) volume := (Lp.memLp hLp).ae_eq hae.symm
  have htoLp : hh_mem.toLp hfun = hLp := by
    apply Lp.ext
    exact hh_mem.coeFn_toLp.trans hae
  have hid : HasWeakFDerivOn volume ⊤ (fun w : ℂ ↦ w)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℂ) := by
    have hfeq : fderiv ℝ (fun w : ℂ ↦ w) = fun _ ↦ ContinuousLinearMap.id ℝ ℂ :=
      funext fun _ ↦ fderiv_fun_id
    have hloc : LocallyIntegrableOn (fderiv ℝ (fun w : ℂ ↦ w)) (⊤ : TopologicalSpace.Opens ℂ)
        volume := by
      rw [hfeq]
      have hc : Continuous (fun _ : ℂ ↦ ContinuousLinearMap.id ℝ ℂ) := continuous_const
      exact hc.locallyIntegrable.locallyIntegrableOn _
    rw [← hfeq]
    exact hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
      hloc (fun _ _ ↦ differentiableAt_id)
  have hT := hasWeakFDerivOn_cauchyTransform hp2 hh_mem
    (support_beltramiSourceFun_subset _ _ _ _ _ _ _)
  rw [htoLp] at hT
  have hsum := hid.add hT
  refine hsum.congr_ae_deriv (ae_of_all _ fun z ↦ ?_)
  ext v
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.id_apply, wirtingerCLM_apply]
  ring

/-- Outside `closedBall 0 R`, `compactBeltramiMap` is holomorphic. -/
theorem differentiableOn_compactBeltramiMap_compl_closedBall {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) :
    DifferentiableOn ℂ
      (compactBeltramiMap (p := (p : ℝ≥0∞))
        (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr)
      (closedBall (0 : ℂ) R)ᶜ := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  set U : TopologicalSpace.Opens ℂ :=
    ⟨(closedBall (0 : ℂ) R)ᶜ, isClosed_closedBall.isOpen_compl⟩
  have hwk := ((hasWeakFDerivOn_compactBeltramiMap hp2 hk0 hμm hμb hsupp hcontr).mono
    (le_top : U ≤ ⊤)).hasWeakConjWirtingerDerivOn
  have hzero : HasWeakConjWirtingerDerivOn volume U
      (compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top
        hk0 hμm hμb hsupp hcontr) 0 := by
    refine hwk.congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
    rw [wirtingerCLM_conj_eq, Pi.zero_apply]
    exact Function.notMem_support.mp fun h ↦
      hz (support_beltramiSourceFun_subset _ _ _ _ _ _ _ h)
  exact hzero.differentiableOn
    (continuous_compactBeltramiMap hp2 hk0 hμm hμb hsupp hcontr).continuousOn

/-- Dominated convergence to `0` in `L^p(ℂ)` (`0 < p < ∞`). -/
theorem tendsto_eLpNorm_zero_of_ae_tendsto_zero {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {fn : ℕ → ℂ → ℂ} {g : ℂ → ℝ} (hmeas : ∀ n, AEStronglyMeasurable (fn n) volume)
    (hg : MemLp g p volume) (hbound : ∀ n, ∀ᵐ z ∂volume, ‖fn n z‖ ≤ g z)
    (hlim : ∀ᵐ z ∂volume, Tendsto (fun n ↦ fn n z) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fn n) p volume) atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hEq : ∀ n, eLpNorm (fn n) p volume =
      (∫⁻ z, ‖fn n z‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) := fun n ↦
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hmeas n)
  simp_rw [hEq]
  have hlin : Tendsto (fun n ↦ ∫⁻ z, ‖fn n z‖ₑ ^ p.toReal ∂volume) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : ℂ, (0 : ℝ≥0∞) ∂volume := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun z ↦ ‖g z‖ₑ ^ p.toReal)
      (fun n ↦ (hmeas n).eNorm.pow_const p.toReal) (fun n ↦ ?_) ?_ ?_
    · filter_upwards [hbound n] with z hz
      exact ENNReal.rpow_le_rpow
        (by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hz.trans (le_abs_self _)))
        hp_pos.le
    · have hge := hg.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg.aestronglyMeasurable] at hge
      by_contra htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hge
      exact lt_irrefl ⊤ hge
    · filter_upwards [hlim] with z hz
      have h1 : Tendsto (fun n ↦ ‖fn n z‖ₑ) atTop (𝓝 0) := by
        simpa [Function.comp_def, eNorm_zero] using (continuous_eNorm.tendsto 0).comp hz
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using
        (ENNReal.continuous_rpow_const (y := p.toReal) |>.tendsto 0).comp h1
  simpa [Function.comp_def, one_div, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)] using
    (ENNReal.continuous_rpow_const (y := 1 / p.toReal) |>.tendsto 0).comp hlin

/-- **Global uniform convergence of compact-support Beltrami solutions** under a.e. convergence
of uniformly bounded, uniformly compactly supported Beltrami coefficients. -/
theorem tendstoUniformly_compactBeltramiMap_of_ae_tendsto {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1)
    {μn : ℕ → ℂ → ℂ} {μ : ℂ → ℂ}
    (hμnm : ∀ n, AEStronglyMeasurable (μn n) volume)
    (hμnb : ∀ n, ∀ᵐ z ∂volume, ‖μn n z‖ ≤ k)
    (hμns : ∀ n, Function.support (μn n) ⊆ closedBall (0 : ℂ) R)
    (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hμs : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z))) :
    TendstoUniformly
      (fun n ↦ compactBeltramiMap (p := (p : ℝ≥0∞))
        (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top hk0
        (hμnm n) (hμnb n) (hμns n) hcontr)
      (compactBeltramiMap (p := (p : ℝ≥0∞))
        (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top hk0
        hμm hμb hμs hcontr) atTop := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  set B := beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 hptop
  set h := thBeltramiSrcLp₁ (p := (p : ℝ≥0∞)) hp1 hptop hk0 hμm hμb hμs hcontr
  set hn := fun n ↦
    thBeltramiSrcLp₁ (p := (p : ℝ≥0∞)) hp1 hptop hk0 (hμnm n) (hμnb n) (hμns n) hcontr
  set hfun := beltramiSourceFun (p := (p : ℝ≥0∞)) hp1 hptop hk0 hμm hμb hμs hcontr
  set hfunn := fun n ↦
    beltramiSourceFun (p := (p : ℝ≥0∞)) hp1 hptop hk0 (hμnm n) (hμnb n) (hμns n) hcontr
  -- First show `‖hn n - h‖_p → 0`.
  have hdiff_lim : Tendsto (fun n ↦ eLpNorm (hfunn n - hfun) (p : ℝ≥0∞) volume)
      atTop (𝓝 0) := by
    -- Pointwise error source `en n z = (μn n z - μ z) * (1 + B h z)`.
    set en : ℕ → ℂ → ℂ := fun n z ↦ (μn n z - μ z) * (1 + B h z)
    have hdom_mem : MemLp (fun z : ℂ ↦
        (closedBall (0 : ℂ) R).indicator (fun w ↦ 2 * k * (1 + ‖B h w‖)) z)
        (p : ℝ≥0∞) volume := by
      have h1 : MemLp ((closedBall (0 : ℂ) R).indicator (fun _ : ℂ ↦ 2 * k))
          (p : ℝ≥0∞) (volume : Measure ℂ) :=
        memLp_indicator_const _ (s := closedBall (0 : ℂ) R) (μ := (volume : Measure ℂ))
          measurableSet_closedBall.nullMeasurableSet (2 * k)
          (Or.inr (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne)
      have h2 : MemLp (fun w : ℂ ↦ 2 * k * ‖B h w‖) (p : ℝ≥0∞) volume :=
        (Lp.memLp (B h)).norm.const_mul (2 * k)
      have hsum : MemLp (fun w : ℂ ↦ (closedBall (0 : ℂ) R).indicator (fun _ ↦ 2 * k) w +
          2 * k * ‖B h w‖) (p : ℝ≥0∞) volume := h1.add h2
      refine hsum.mono' (AEStronglyMeasurable.indicator
        (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.add
          (Lp.aestronglyMeasurable (B h)).norm)) measurableSet_closedBall) ?_
      filter_upwards with z
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · simp only [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (by positivity :
          0 ≤ 2 * k * (1 + ‖B h z‖))]
        linarith
      · simp only [Set.indicator_of_notMem hz, norm_zero, zero_add]
        positivity
    have hen_lim : Tendsto (fun n ↦ eLpNorm (en n) (p : ℝ≥0∞) volume) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_zero_of_ae_tendsto_zero hp0 hptop
        (fun n ↦ ((hμnm n).sub hμm).mul
          (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable _)))
        hdom_mem (fun n ↦ ?_) ?_
      · filter_upwards [hμnb n, hμb] with z h1 h2
        by_cases hz : z ∈ closedBall (0 : ℂ) R
        · rw [Set.indicator_of_mem hz, norm_mul]
          have hsub : ‖μn n z - μ z‖ ≤ 2 * k := by
            calc ‖μn n z - μ z‖ ≤ ‖μn n z‖ + ‖μ z‖ := norm_sub_le _ _
              _ ≤ k + k := add_le_add h1 h2
              _ = 2 * k := by ring
          have h1B : ‖1 + B h z‖ ≤ 1 + ‖B h z‖ := by
            simpa only [norm_one] using norm_add_le (1 : ℂ) (B h z)
          exact mul_le_mul hsub h1B (norm_nonneg _) (by positivity)
        · rw [Set.indicator_of_notMem hz]
          have h01 : μn n z = 0 := Function.notMem_support.mp fun h ↦ hz (hμns n h)
          have h02 : μ z = 0 := Function.notMem_support.mp fun h ↦ hz (hμs h)
          simp [en, h01, h02]
      · filter_upwards [hae] with z hz
        simpa [en] using (hz.sub (tendsto_const_nhds (x := μ z))).mul_const (1 + B h z)
    have hnorm_le : ∀ n, ‖hn n - h‖ ≤
        (1 - k * ‖B‖)⁻¹ * (eLpNorm (en n) (p : ℝ≥0∞) volume).toReal := by
      intro n
      have hae_sub : ((hn n - h : Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ) =ᵐ[volume]
          fun z ↦ en n z + μn n z * (B (hn n - h) : ℂ → ℂ) z := by
        filter_upwards [Lp.coeFn_sub (hn n) h,
          beltramiSourceLp_ae_eq hp1 hptop hk0 (hμnm n) (hμnb n) (hμns n) hcontr,
          beltramiSourceLp_ae_eq hp1 hptop hk0 hμm hμb hμs hcontr,
          Lp.coeFn_sub (B (hn n)) (B h)] with z hsub h1 h2 hBsub
        rw [hsub, Pi.sub_apply, h1, h2, map_sub, hBsub, Pi.sub_apply]
        dsimp [en]
        ring
      have hen_mem : MemLp (en n) (p : ℝ≥0∞) volume := by
        refine hdom_mem.mono' (((hμnm n).sub hμm).mul
          (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable _))) ?_
        filter_upwards [hμnb n, hμb] with z h1 h2
        by_cases hz : z ∈ closedBall (0 : ℂ) R
        · rw [Set.indicator_of_mem hz, norm_mul]
          have hsub : ‖μn n z - μ z‖ ≤ 2 * k := by
            calc ‖μn n z - μ z‖ ≤ ‖μn n z‖ + ‖μ z‖ := norm_sub_le _ _
              _ ≤ k + k := add_le_add h1 h2
              _ = 2 * k := by ring
          have h1B : ‖1 + B h z‖ ≤ 1 + ‖B h z‖ := by
            simpa only [norm_one] using norm_add_le (1 : ℂ) (B h z)
          exact mul_le_mul hsub h1B (norm_nonneg _) (by positivity)
        · rw [Set.indicator_of_notMem hz]
          have h01 : μn n z = 0 := Function.notMem_support.mp fun h ↦ hz (hμns n h)
          have h02 : μ z = 0 := Function.notMem_support.mp fun h ↦ hz (hμs h)
          simp [en, h01, h02]
      have hLp_eq : hn n - h =
          hen_mem.toLp (en n) + mulBeltramiLp (hμnm n) (hμnb n) (B (hn n - h)) := by
        apply Lp.ext
        filter_upwards [hae_sub, Lp.coeFn_add (hen_mem.toLp (en n))
            (mulBeltramiLp (hμnm n) (hμnb n) (B (hn n - h))),
          hen_mem.coeFn_toLp,
          coeFn_mulBeltramiLp (hμnm n) (hμnb n) (B (hn n - h))] with z h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
      have htri : ‖hn n - h‖ ≤
          (eLpNorm (en n) (p : ℝ≥0∞) volume).toReal + k * ‖B‖ * ‖hn n - h‖ := by
        calc ‖hn n - h‖
            = ‖hen_mem.toLp (en n) + mulBeltramiLp (hμnm n) (hμnb n) (B (hn n - h))‖ := by
              rw [← hLp_eq]
          _ ≤ ‖hen_mem.toLp (en n)‖ +
                ‖mulBeltramiLp (hμnm n) (hμnb n) (B (hn n - h))‖ :=
              norm_add_le _ _
          _ ≤ (eLpNorm (en n) (p : ℝ≥0∞) volume).toReal + k * ‖B (hn n - h)‖ := by
              rw [Lp.norm_toLp]
              gcongr
              exact norm_mulBeltramiLp_le hk0 (hμnm n) (hμnb n) _
          _ ≤ (eLpNorm (en n) (p : ℝ≥0∞) volume).toReal + k * (‖B‖ * ‖hn n - h‖) := by
              gcongr; exact B.le_opNorm _
          _ = (eLpNorm (en n) (p : ℝ≥0∞) volume).toReal + k * ‖B‖ * ‖hn n - h‖ := by
              ring
      rw [le_inv_mul_iff₀ (sub_pos.mpr hcontr)]
      linarith
    have hnorm_lim : Tendsto (fun n ↦ ‖hn n - h‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le ?_
      have h0 : Tendsto (fun n ↦ (eLpNorm (en n) (p : ℝ≥0∞) volume).toReal)
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hen_lim
      simpa using tendsto_const_nhds.mul h0
    have hcongr : ∀ n, eLpNorm (hfunn n - hfun) (p : ℝ≥0∞) volume =
        ENNReal.ofReal ‖hn n - h‖ := by
      intro n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      refine eLpNorm_congr_ae ?_
      filter_upwards [beltramiSourceFun_ae_eq hp1 hptop hk0 (hμnm n) (hμnb n) (hμns n) hcontr,
        beltramiSourceFun_ae_eq hp1 hptop hk0 hμm hμb hμs hcontr,
        Lp.coeFn_sub (hn n) h] with z h1 h2 h3
      dsimp only [hfunn, hfun, hn, h] at h3 ⊢
      rw [Pi.sub_apply, h1, h2, h3, Pi.sub_apply]
    simp_rw [hcongr]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hnorm_lim
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_cauchyTransform_le_global hp2 (R := R)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim_real : Tendsto (fun n ↦ Cg * (eLpNorm (hfunn n - hfun) (p : ℝ≥0∞) volume).toReal)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (eLpNorm (hfunn n - hfun) (p : ℝ≥0∞) volume).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdiff_lim
    simpa using tendsto_const_nhds.mul h0
  filter_upwards [hlim_real.eventually (Iio_mem_nhds hε)] with n hn_eps w
  rw [dist_eq_norm, norm_sub_rev]
  have hsub_val : compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 hptop hk0 (hμnm n) (hμnb n) (hμns n)
      hcontr w - compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 hptop hk0 hμm hμb hμs hcontr w =
      cauchyTransform (hfunn n - hfun) w := by
    simp only [compactBeltramiMap, add_sub_add_left_eq_sub]
    have hh_mem : MemLp hfun (p : ℝ≥0∞) volume :=
      (Lp.memLp h).ae_eq (beltramiSourceFun_ae_eq _ _ _ _ _ _ _).symm
    have hhn_mem : MemLp (hfunn n) (p : ℝ≥0∞) volume :=
      (Lp.memLp (hn n)).ae_eq (beltramiSourceFun_ae_eq _ _ _ _ _ _ _).symm
    have hq2 : (p : ℝ≥0∞).conjExponent < 2 := conjExponent_lt_two_of_two_lt hp2
    have hi1 := integrable_sub_inv_smul_of_memLp hq2 hhn_mem
      (support_beltramiSourceFun_subset _ _ _ _ _ _ _) w
    have hi2 := integrable_sub_inv_smul_of_memLp hq2 hh_mem
      (support_beltramiSourceFun_subset _ _ _ _ _ _ _) w
    rw [cauchyTransform_apply, cauchyTransform_apply, cauchyTransform_apply,
      ← smul_sub, ← integral_sub hi1 hi2]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [Pi.sub_apply, mul_sub])
  rw [hsub_val]
  have hsub_mem : MemLp (hfunn n - hfun) (p : ℝ≥0∞) volume :=
    ((Lp.memLp (hn n)).ae_eq (beltramiSourceFun_ae_eq _ _ _ _ _ _ _).symm).sub
      ((Lp.memLp h).ae_eq (beltramiSourceFun_ae_eq _ _ _ _ _ _ _).symm)
  have hsub_supp : Function.support (hfunn n - hfun) ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    rw [Function.mem_support, Pi.sub_apply] at hz
    by_cases h1 : hfunn n z = 0
    · exact support_beltramiSourceFun_subset hp1 hptop hk0 hμm hμb hμs hcontr
        (Function.mem_support.mpr fun h2 ↦ hz (by simp [h1, hfun, h2]))
    · exact support_beltramiSourceFun_subset hp1 hptop hk0 (hμnm n) (hμnb n) (hμns n) hcontr
        (Function.mem_support.mpr h1)
  exact (hCg hsub_mem hsub_supp w).trans_lt hn_eps

end CompactBeltramiLp

end Dynamics
