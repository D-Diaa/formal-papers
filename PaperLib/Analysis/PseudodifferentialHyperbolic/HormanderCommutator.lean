module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.HormanderMultiplier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Uniform Sobolev Commutator Bounds, Disjoint-Support Smoothing, and Regularized Bessel Limits

This module completes the (under standard Lean axioms) harmonic-analysis engine for Kohn's
subelliptic commutator
proof of Hörmander's sum-of-squares hypoellipticity theorem:

1. **Uniform Sobolev commutator bounds** (`exists_norm_iterCommSchwartz_le`, `iterCommCLM`,
   `exists_norm_iterCommCLM_le`): bounded Sobolev extensions
   `H^t(E, ℂ) →L[ℂ] H^{t - s + k}(E, ℂ)` whose operator norm depends on `m` solely
   through the `k`-th derivative bound constant `C` (uniformly in `τ ∈ [0, 1]` for
   `besselRegWeight s M τ`), together with explicit distributional formulas for `k = 0, 1, 2`.
2. **Disjoint-support smoothing** (`exists_disjoint_smoothing_bound`): for compactly supported
   `χ, η ∈ 𝓢(E, ℂ)` with disjoint topological supports, `M_χ ∘ m(D) ∘ M_η` maps
   `H^r(E, ℂ) →L[ℂ] H^t(E, ℂ)` for arbitrary `r, t ∈ ℝ`, uniformly in `τ ∈ [0, 1]`.
3. **Fatou limit lemma** (`memSobolev_of_uniform_besselReg_bound`): a tempered distribution
   `w ∈ H^{s₀}(E, ℂ)` satisfying a uniform `H^0` bound `‖L_{s, τ} w‖_{H^0} ≤ K` for all
   `τ ∈ (0, 1]` belongs to `H^s(E, ℂ)` with `‖w‖_{H^s} ≤ K`.
-/

public section

noncomputable section

universe u

open MeasureTheory Filter Real FourierTransform TemperedDistribution Set
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace ContDiff Topology

namespace Hormander

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuous linear map `H^s(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)` sending `u` to its tempered
distribution `u.toDistr`. -/
def toDistrCLM (s : ℝ) : H^{s}(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  (TemperedDistribution.besselPotential E ℂ (-s)).comp
    ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).comp
      (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).toLinearIsometry.toContinuousLinearMap)

@[simp]
theorem toDistrCLM_apply (s : ℝ) (u : H^{s}(E, ℂ)) : toDistrCLM s u = u.toDistr := by
  simp only [toDistrCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    BesselPotentialSpace.toLpₗᵢ_apply, Lp.toTemperedDistributionCLM_apply]
  exact BesselPotentialSpace.besselPotential_neg_toLp_eq

/-! ### Section 1: Uniform Sobolev bounds and extensions `iterCommCLM` -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Mean-value derivative bound for the finite difference `ζ ↦ m ζ - m (ζ - h)`:
if `m` satisfies `MultiplierBound m s (k + 1) C`, then `ζ ↦ m ζ - m (ζ - h)` satisfies
`MultiplierBound _ (s - 1) k (C * 2^{|s - (k+1)|/2} * ⟨h⟩^{|s - (k+1)|} * ‖h‖)`. -/
private lemma multiplierBound_sub_translate {m : E → ℂ} {s C : ℝ} {k : ℕ}
    (hm : MultiplierBound m s (k + 1) C) (h : E) :
    MultiplierBound (fun ζ ↦ m ζ - m (ζ - h)) (s - 1) k
      (C * 2 ^ (|s - (k + 1 : ℕ)| / 2) *
        (1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2) * ‖h‖) := by
  have hhtg : (fun ζ ↦ m ζ - m (ζ - h)).HasTemperateGrowth := by
    refine hm.hasTemperateGrowth.sub ?_
    have hshift : (fun ζ : E ↦ ζ - h).HasTemperateGrowth :=
      (ContinuousLinearMap.id ℝ E).hasTemperateGrowth.sub (Function.HasTemperateGrowth.const h)
    exact hm.hasTemperateGrowth.comp hshift
  have hC0 : 0 ≤ C := hm.nonneg
  refine ⟨by positivity, hhtg, fun ξ ↦ ?_⟩
  have hcont : ContDiff ℝ (k + 1) m := hm.hasTemperateGrowth.1.of_le (mod_cast le_top)
  have hcont_k : ContDiff ℝ k m := hcont.of_le (by norm_cast; omega)
  have hdiff_iter : Differentiable ℝ (iteratedFDeriv ℝ k m) :=
    hcont.differentiable_iteratedFDeriv (by norm_cast; omega)
  have hshift_eq : iteratedFDeriv ℝ k (fun ζ ↦ m ζ - m (ζ - h)) ξ =
      iteratedFDeriv ℝ k m ξ - iteratedFDeriv ℝ k m (ξ - h) := by
    have htr :
        iteratedFDeriv ℝ k (fun ζ ↦ m (ζ - h)) ξ = iteratedFDeriv ℝ k m (ξ - h) := by
      have heq : (fun ζ : E ↦ m (ζ - h)) = fun ζ ↦ m (ζ + (-h)) := by
        ext ζ; rw [sub_eq_add_neg]
      rw [heq, iteratedFDeriv_comp_add_right]
      simp [sub_eq_add_neg]
    have hcont_tr : ContDiff ℝ k (fun ζ ↦ m (ζ - h)) :=
      hcont_k.comp (contDiff_id.sub contDiff_const)
    have hsub_fn : (fun ζ ↦ m ζ - m (ζ - h)) = m - fun ζ ↦ m (ζ - h) := rfl
    rw [hsub_fn, iteratedFDeriv_sub hcont_k hcont_tr, Pi.sub_apply, htr]
  rw [hshift_eq]
  let s_seg := segment ℝ (ξ - h) ξ
  have hconv : Convex ℝ s_seg := convex_segment (ξ - h) ξ
  have hbound_seg : ∀ x ∈ s_seg,
      ‖fderiv ℝ (iteratedFDeriv ℝ k m) x‖ ≤
        C * 2 ^ (|s - (k + 1 : ℕ)| / 2) * (1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2) *
          (1 + ‖ξ‖ ^ 2) ^ ((s - 1 - k) / 2) := by
    intro x hx
    rw [norm_fderiv_iteratedFDeriv]
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have hpt : a • (ξ - h) + b • ξ = ξ + (-a) • h := by
      calc a • (ξ - h) + b • ξ = (a + b) • ξ - a • h := by rw [smul_sub, add_smul]; abel
        _ = 1 • ξ - a • h := congrArg (fun c : ℝ ↦ c • ξ - a • h) hab
        _ = ξ + (-a) • h := by rw [one_smul, sub_eq_add_neg, neg_smul]
    rw [hpt]
    have hP := TauCeti.one_add_norm_add_sq_rpow_le_mul (s - (k + 1 : ℕ)) ξ ((-a) • h)
    have ha1 : a ≤ 1 := by linarith
    have hanorm : ‖(-a) • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha]
      exact mul_le_of_le_one_left (norm_nonneg h) ha1
    have hbr_le : (1 + ‖(-a) • h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2) ≤
        (1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2) := by
      gcongr
    have hexp : s - (k + 1 : ℕ) = s - 1 - k := by push_cast; ring
    calc ‖iteratedFDeriv ℝ (k + 1) m (ξ + (-a) • h)‖
        ≤ C * (1 + ‖ξ + (-a) • h‖ ^ 2) ^ ((s - (k + 1 : ℕ)) / 2) := hm.deriv_le _
      _ ≤ C * (2 ^ (|s - (k + 1 : ℕ)| / 2) *
            (1 + ‖ξ‖ ^ 2) ^ ((s - (k + 1 : ℕ)) / 2) *
            (1 + ‖(-a) • h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2)) :=
          mul_le_mul_of_nonneg_left hP hm.nonneg
      _ ≤ C * (2 ^ (|s - (k + 1 : ℕ)| / 2) *
            (1 + ‖ξ‖ ^ 2) ^ ((s - (k + 1 : ℕ)) / 2) *
            (1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2)) := by
          gcongr
      _ = C * 2 ^ (|s - (k + 1 : ℕ)| / 2) * (1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2) *
            (1 + ‖ξ‖ ^ 2) ^ ((s - 1 - k) / 2) := by
          rw [hexp]; ring
  have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hdiff_iter x) hbound_seg (left_mem_segment ℝ (ξ - h) ξ)
    (right_mem_segment ℝ (ξ - h) ξ)
  have hsub_eq : ξ - (ξ - h) = h := sub_sub_cancel ξ h
  rw [hsub_eq] at hmvt
  calc ‖iteratedFDeriv ℝ k m ξ - iteratedFDeriv ℝ k m (ξ - h)‖
      ≤ C * 2 ^ (|s - (k + 1 : ℕ)| / 2) * (1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2) *
          (1 + ‖ξ‖ ^ 2) ^ ((s - 1 - k) / 2) * ‖h‖ := hmvt
    _ = C * 2 ^ (|s - (k + 1 : ℕ)| / 2) *
          (1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2) * ‖h‖ *
          (1 + ‖ξ‖ ^ 2) ^ ((s - 1 - k) / 2) := by ring

/-- Weighted `L²` bound on `iterCommFourier k m f v` with constant depending on `m` ONLY through
the `k`-th derivative bound `C` (independent of `m` and `v`). -/
private lemma exists_lintegral_iterCommFourier_le :
    ∀ (k : ℕ) (s t : ℝ) (f : Fin k → 𝓢(E, ℂ)),
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ {m : E → ℂ} {C : ℝ}, MultiplierBound m s k C →
        ∀ (v : 𝓢(E, ℂ)),
          ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + k) / 2) *
              ‖iterCommFourier k m f v ξ‖) ^ 2 ≤
            ENNReal.ofReal ((C * B) ^ 2) *
              ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖v ξ‖) ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro s t f
    refine ⟨1, zero_le_one, fun {m C} hm v ↦ ?_⟩
    rw [mul_one, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun ξ ↦ ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg C)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : ‖m ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
      simpa [norm_iteratedFDeriv_zero] using hm.deriv_le ξ
    have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    have hmul : (1 + ‖ξ‖ ^ 2) ^ ((t - s + (0 : ℕ)) / 2) * ‖m ξ * v ξ‖ ≤
        C * ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖v ξ‖) := by
      rw [norm_mul]
      calc (1 + ‖ξ‖ ^ 2) ^ ((t - s + (0 : ℕ)) / 2) * (‖m ξ‖ * ‖v ξ‖)
          ≤ (1 + ‖ξ‖ ^ 2) ^ ((t - s) / 2) *
              ((C * (1 + ‖ξ‖ ^ 2) ^ (s / 2)) * ‖v ξ‖) := by
            simp only [Nat.cast_zero, add_zero]
            gcongr
        _ = C * (((1 + ‖ξ‖ ^ 2) ^ ((t - s) / 2) *
              (1 + ‖ξ‖ ^ 2) ^ (s / 2)) * ‖v ξ‖) := by ring
        _ = C * ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖v ξ‖) := by
            rw [← Real.rpow_add hpos]
            congr 3
            ring
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    simpa [iterCommFourier_zero, mul_pow] using hsq
  | succ k ih =>
    intro s t f
    obtain ⟨B', hB'0, hB'⟩ := ih (s - 1) t (Fin.tail f)
    set α : ℝ := |s - (k + 1 : ℕ)| + 1 + |t|
    have hα0 : 0 ≤ α := by positivity
    set I₁ : ℝ := ∫ h : E, (1 + ‖h‖ ^ 2) ^ α * ‖𝓕 (f 0) h‖
    set I₂ : ℝ := ∫ h : E, ‖𝓕 (f 0) h‖
    have hI₁_int : Integrable (fun h : E ↦ (1 + ‖h‖ ^ 2) ^ α * ‖𝓕 (f 0) h‖) :=
      (𝓕 (f 0)).integrable_one_add_norm_sq_rpow_mul_norm (ν := volume) α
    have hI₂_int : Integrable (fun h : E ↦ ‖𝓕 (f 0) h‖) := (𝓕 (f 0)).integrable.norm
    have hI₁_nonneg : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
    have hI₂_nonneg : 0 ≤ I₂ := integral_nonneg fun _ ↦ norm_nonneg _
    set c_peetre : ℝ := 2 ^ (|s - (k + 1 : ℕ)| / 2) * 2 ^ (|t| / 2)
    set B : ℝ := c_peetre * Real.sqrt (I₁ * I₂) * B'
    refine ⟨B, by positivity, fun {m C} hm v ↦ ?_⟩
    let G : E → E → ℝ≥0∞ := fun h ξ ↦
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + (k + 1 : ℕ)) / 2) *
        ‖iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h)) (Fin.tail f)
          (fun ζ ↦ v (ζ - h)) ξ‖)
    have hG_meas : Measurable (Function.uncurry G) := by
      obtain ⟨r, Cm, hr, hCm, hmb⟩ :=
        exists_bracket_bound_of_hasTemperateGrowth hm.hasTemperateGrowth
      have hmc : Continuous m := hm.hasTemperateGrowth.1.continuous
      have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ, ‖v ζ‖ ≤ M :=
        ⟨SchwartzMap.seminorm ℂ 0 0 v, apply_nonneg _ _, fun ζ ↦ by
          simpa using SchwartzMap.le_seminorm ℂ 0 0 v ζ⟩
      obtain ⟨Mv, hMv, hvb⟩ := hv_bdd
      have hc_inner := continuous_iterCommFourier_param (E := E) k (P := E) (Fin.tail f) r hr
        (fun h ζ ↦ m ζ - m (ζ - h)) (fun h ζ ↦ v (ζ - h))
        ((hmc.comp continuous_snd).sub (hmc.comp (continuous_snd.sub continuous_fst)))
        (v.continuous.comp (continuous_snd.sub continuous_fst))
        (fun h₀ ↦ ⟨Metric.ball h₀ 1, Metric.ball_mem_nhds h₀ one_pos,
          Cm * (1 + 2 ^ (r / 2) * (1 + (‖h₀‖ + 1) ^ 2) ^ (r / 2)), Mv, by positivity, hMv,
          fun h hh ζ ↦ by
            have hle : ‖h‖ ≤ ‖h₀‖ + 1 := by
              have := Metric.mem_ball.mp hh
              have htri := norm_sub_norm_le h h₀
              rw [dist_eq_norm] at this
              linarith
            refine (diff_bracket_bound hCm hr hmb h ζ).trans ?_
            gcongr,
          fun _ _ _ ↦ hvb _⟩)
      have hc_wt :
          Continuous (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) ^ ((t - s + (k + 1 : ℕ)) / 2)) :=
        ((continuous_const.add (continuous_norm.comp continuous_snd |>.pow 2)).rpow_const
          fun p ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖p.2‖ ^ 2).ne')
      exact (ENNReal.continuous_ofReal.comp (hc_wt.mul hc_inner.norm)).measurable
    let w₁ : E → ℝ≥0∞ := fun h ↦
      ENNReal.ofReal ((1 + ‖h‖ ^ 2) ^ (α / 2) * Real.sqrt ‖𝓕 (f 0) h‖)
    let w₂ : E → E → ℝ≥0∞ := fun h ξ ↦
      ENNReal.ofReal ((1 + ‖h‖ ^ 2) ^ (-α / 2) * Real.sqrt ‖𝓕 (f 0) h‖) * G h ξ
    have hw₁_meas : Measurable w₁ := by fun_prop
    have hw₂_meas : Measurable (Function.uncurry w₂) := by
      have hc : Continuous (fun p : E × E ↦
          (1 + ‖p.1‖ ^ 2) ^ (-α / 2) * Real.sqrt ‖𝓕 (f 0) p.1‖) :=
        (((continuous_const.add (continuous_norm.comp continuous_fst |>.pow 2)).rpow_const
          fun p ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖p.1‖ ^ 2).ne').mul
          ((Real.continuous_sqrt.comp ((𝓕 (f 0)).continuous.norm.comp continuous_fst))))
      exact (ENNReal.continuous_ofReal.comp hc).measurable.mul hG_meas
    have hpt : ∀ ξ : E,
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + (k + 1 : ℕ)) / 2) *
          ‖iterCommFourier (k + 1) m f v ξ‖) ≤ ∫⁻ h : E, w₁ h * w₂ h ξ := by
      intro ξ
      rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + (k + 1 : ℕ)) / 2)) *
              ‖iterCommFourier (k + 1) m f v ξ‖ₑ
          ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + (k + 1 : ℕ)) / 2)) *
              ∫⁻ h : E, ‖𝓕 (f 0) h *
                iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h)) (Fin.tail f)
                  (fun ζ ↦ v (ζ - h)) ξ‖ₑ := by
            gcongr
            exact eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ h : E, w₁ h * w₂ h ξ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun h ↦ ?_
            dsimp only [w₁, w₂, G]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, norm_mul,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpos : 0 < 1 + ‖h‖ ^ 2 := by positivity
            have hcancel : (1 + ‖h‖ ^ 2) ^ (α / 2) * (1 + ‖h‖ ^ 2) ^ (-α / 2) = 1 := by
              rw [← Real.rpow_add hpos, show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero]
            have hsq :
                Real.sqrt ‖𝓕 (f 0) h‖ * Real.sqrt ‖𝓕 (f 0) h‖ = ‖𝓕 (f 0) h‖ :=
              Real.mul_self_sqrt (norm_nonneg _)
            calc (1 + ‖ξ‖ ^ 2) ^ ((t - s + (k + 1 : ℕ)) / 2) *
                    (‖𝓕 (f 0) h‖ *
                      ‖iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h)) (Fin.tail f)
                        (fun ζ ↦ v (ζ - h)) ξ‖)
                = ((1 + ‖h‖ ^ 2) ^ (α / 2) * (1 + ‖h‖ ^ 2) ^ (-α / 2)) *
                    (Real.sqrt ‖𝓕 (f 0) h‖ * Real.sqrt ‖𝓕 (f 0) h‖) *
                    ((1 + ‖ξ‖ ^ 2) ^ ((t - s + (k + 1 : ℕ)) / 2) *
                      ‖iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h)) (Fin.tail f)
                        (fun ζ ↦ v (ζ - h)) ξ‖) := by
                  rw [hcancel, hsq]; ring
              _ = _ := by ring
    have hcs : ∀ ξ : E, (∫⁻ h : E, w₁ h * w₂ h ξ) ^ 2 ≤
        (∫⁻ h : E, w₁ h ^ 2) * (∫⁻ h : E, w₂ h ξ ^ 2) := by
      intro ξ
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E)
        Real.HolderConjugate.two_two hw₁_meas.aemeasurable
        (hw₂_meas.comp (measurable_id.prodMk (measurable_const (a := ξ)))).aemeasurable
      calc (∫⁻ h : E, w₁ h * w₂ h ξ) ^ 2
          ≤ ((∫⁻ h : E, w₁ h ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
              (∫⁻ h : E, w₂ h ξ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 := by
            gcongr
            simpa only [Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair,
              id_eq] using hH
        _ = (∫⁻ h : E, w₁ h ^ 2) * (∫⁻ h : E, w₂ h ξ ^ 2) := by
            rw [mul_pow]
            simp only [ENNReal.rpow_two, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
            norm_num
    have hw₁_int : ∫⁻ h : E, w₁ h ^ 2 = ENNReal.ofReal I₁ := by
      rw [ofReal_integral_eq_lintegral_ofReal hI₁_int (.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr fun h ↦ ?_
      dsimp only [w₁]
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (norm_nonneg _),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      ring_nf
    have hinner : ∀ h : E, ∫⁻ ξ : E, w₂ h ξ ^ 2 ≤
        ENNReal.ofReal (‖𝓕 (f 0) h‖ * (C * c_peetre * B') ^ 2) *
          ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖v ξ‖) ^ 2 := by
      intro h
      let tr : 𝓢(E, ℂ) :=
        SchwartzMap.compCLM ℂ (g := fun ζ : E ↦ ζ - h)
          ((ContinuousLinearMap.id ℝ E).hasTemperateGrowth.sub
            (Function.HasTemperateGrowth.const h))
          ⟨1, 1 + ‖h‖, fun x ↦ by
            have h1 : ‖x‖ ≤ ‖x - h‖ + ‖h‖ := by
              simpa [sub_add_cancel] using norm_add_le (x - h) h
            have h2 : 1 + ‖x‖ ≤ (1 + ‖h‖) * (1 + ‖x - h‖) := by
              nlinarith [norm_nonneg (x - h), norm_nonneg h]
            simpa [pow_one] using (le_add_of_nonneg_left zero_le_one).trans h2⟩ v
      have htr_apply : ∀ ζ : E, tr ζ = v (ζ - h) := fun _ ↦ rfl
      have hm_diff := multiplierBound_sub_translate hm h
      have hih := hB' hm_diff tr
      have hexp_eq : (t - (s - 1) + (k : ℕ)) / 2 = (t - s + (k + 1 : ℕ)) / 2 := by
        push_cast; ring
      have hG_eq : ∫⁻ ξ : E, G h ξ ^ 2 =
          ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - (s - 1) + k) / 2) *
            ‖iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h)) (Fin.tail f) tr ξ‖) ^ 2 := by
        refine lintegral_congr fun ξ ↦ ?_
        dsimp only [G]
        rw [hexp_eq]
        congr 3
      have htr_norm :
          ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖tr ξ‖) ^ 2 ≤
          ENNReal.ofReal ((2 ^ (|t| / 2) * (1 + ‖h‖ ^ 2) ^ (|t| / 2)) ^ 2) *
            ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖v ξ‖) ^ 2 := by
        have hch : ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖tr ξ‖) ^ 2 =
            ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ + h‖ ^ 2) ^ (t / 2) * ‖v ξ‖) ^ 2 := by
          rw [← lintegral_add_right_eq_self
            (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖tr ξ‖) ^ 2) h]
          refine lintegral_congr fun ξ ↦ ?_
          simp [htr_apply]
        rw [hch, ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_mono fun ξ ↦ ?_
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hP := TauCeti.one_add_norm_add_sq_rpow_le_mul t ξ h
        have hmul : (1 + ‖ξ + h‖ ^ 2) ^ (t / 2) * ‖v ξ‖ ≤
            (2 ^ (|t| / 2) * (1 + ‖h‖ ^ 2) ^ (|t| / 2)) *
              ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖v ξ‖) := by
          calc (1 + ‖ξ + h‖ ^ 2) ^ (t / 2) * ‖v ξ‖
              ≤ (2 ^ (|t| / 2) * (1 + ‖ξ‖ ^ 2) ^ (t / 2) *
                  (1 + ‖h‖ ^ 2) ^ (|t| / 2)) * ‖v ξ‖ :=
                mul_le_mul_of_nonneg_right hP (norm_nonneg _)
            _ = _ := by ring
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hmul 2
      have hfac_pull : ∫⁻ ξ : E, w₂ h ξ ^ 2 =
          ENNReal.ofReal ((1 + ‖h‖ ^ 2) ^ (-α) * ‖𝓕 (f 0) h‖) *
            ∫⁻ ξ : E, G h ξ ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ξ ↦ ?_
        dsimp only [w₂]
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (norm_nonneg _),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        ring_nf
      rw [hfac_pull, hG_eq]
      calc ENNReal.ofReal ((1 + ‖h‖ ^ 2) ^ (-α) * ‖𝓕 (f 0) h‖) *
              ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - (s - 1) + k) / 2) *
                ‖iterCommFourier k (fun ζ ↦ m ζ - m (ζ - h)) (Fin.tail f) tr ξ‖) ^ 2
          ≤ ENNReal.ofReal ((1 + ‖h‖ ^ 2) ^ (-α) * ‖𝓕 (f 0) h‖) *
              (ENNReal.ofReal ((C * 2 ^ (|s - (k + 1 : ℕ)| / 2) *
                (1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2) * ‖h‖ * B') ^ 2) *
              (ENNReal.ofReal ((2 ^ (|t| / 2) * (1 + ‖h‖ ^ 2) ^ (|t| / 2)) ^ 2) *
                ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
                  ‖v ξ‖) ^ 2)) := by
            gcongr
            exact hih.trans (by gcongr)
        _ ≤ ENNReal.ofReal (‖𝓕 (f 0) h‖ * (C * c_peetre * B') ^ 2) *
              ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖v ξ‖) ^ 2 := by
            rw [← mul_assoc, ← mul_assoc]
            gcongr
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpos : 0 < 1 + ‖h‖ ^ 2 := by positivity
            have hnorm_le : ‖h‖ ^ 2 ≤ 1 + ‖h‖ ^ 2 := le_add_of_nonneg_left zero_le_one
            have hpow_combine : (1 + ‖h‖ ^ 2) ^ (-α) *
                ((1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2)) ^ 2 * ‖h‖ ^ 2 *
                ((1 + ‖h‖ ^ 2) ^ (|t| / 2)) ^ 2 ≤ 1 := by
              have h1 : ((1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2)) ^ 2 =
                  (1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)|) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; ring_nf
              have h2 : ((1 + ‖h‖ ^ 2) ^ (|t| / 2)) ^ 2 = (1 + ‖h‖ ^ 2) ^ (|t|) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; ring_nf
              rw [h1, h2]
              calc (1 + ‖h‖ ^ 2) ^ (-α) * (1 + ‖h‖ ^ 2) ^ |s - (k + 1 : ℕ)| *
                      ‖h‖ ^ 2 * (1 + ‖h‖ ^ 2) ^ |t|
                  ≤ (1 + ‖h‖ ^ 2) ^ (-α) * (1 + ‖h‖ ^ 2) ^ |s - (k + 1 : ℕ)| *
                      (1 + ‖h‖ ^ 2) ^ (1 : ℝ) * (1 + ‖h‖ ^ 2) ^ |t| := by
                    rw [Real.rpow_one]
                    gcongr
                _ = (1 + ‖h‖ ^ 2) ^ (-α + |s - (k + 1 : ℕ)| + 1 + |t|) := by
                    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
                _ = 1 := by
                    have hzero : -α + |s - (k + 1 : ℕ)| + 1 + |t| = 0 := by dsimp [α]; ring
                    rw [hzero, Real.rpow_zero]
            calc (1 + ‖h‖ ^ 2) ^ (-α) * ‖𝓕 (f 0) h‖ *
                    (C * 2 ^ (|s - (k + 1 : ℕ)| / 2) *
                      (1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2) * ‖h‖ * B') ^ 2 *
                    (2 ^ (|t| / 2) * (1 + ‖h‖ ^ 2) ^ (|t| / 2)) ^ 2
                = ((1 + ‖h‖ ^ 2) ^ (-α) *
                    ((1 + ‖h‖ ^ 2) ^ (|s - (k + 1 : ℕ)| / 2)) ^ 2 * ‖h‖ ^ 2 *
                    ((1 + ‖h‖ ^ 2) ^ (|t| / 2)) ^ 2) *
                    (‖𝓕 (f 0) h‖ * (C * c_peetre * B') ^ 2) := by dsimp [c_peetre]; ring
              _ ≤ 1 * (‖𝓕 (f 0) h‖ * (C * c_peetre * B') ^ 2) :=
                  mul_le_mul_of_nonneg_right hpow_combine (by positivity)
              _ = ‖𝓕 (f 0) h‖ * (C * c_peetre * B') ^ 2 := one_mul _
    calc ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + (k + 1 : ℕ)) / 2) *
            ‖iterCommFourier (k + 1) m f v ξ‖) ^ 2
        ≤ ∫⁻ ξ : E, (∫⁻ h : E, w₁ h * w₂ h ξ) ^ 2 :=
          lintegral_mono fun ξ ↦ by gcongr; exact hpt ξ
      _ ≤ ∫⁻ ξ : E, (∫⁻ h : E, w₁ h ^ 2) * (∫⁻ h : E, w₂ h ξ ^ 2) :=
          lintegral_mono hcs
      _ = ENNReal.ofReal I₁ * ∫⁻ ξ : E, ∫⁻ h : E, w₂ h ξ ^ 2 := by
          rw [hw₁_int, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal I₁ * ∫⁻ h : E, ∫⁻ ξ : E, w₂ h ξ ^ 2 := by
          congr 1
          exact (lintegral_lintegral_swap (hw₂_meas.pow_const 2).aemeasurable).symm
      _ ≤ ENNReal.ofReal I₁ *
            ∫⁻ h : E, ENNReal.ofReal (‖𝓕 (f 0) h‖ * (C * c_peetre * B') ^ 2) *
              ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖v ξ‖) ^ 2 := by
          gcongr with h
          exact hinner h
      _ = ENNReal.ofReal I₁ *
            ((∫⁻ h : E, ENNReal.ofReal (‖𝓕 (f 0) h‖ * (C * c_peetre * B') ^ 2)) *
              ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖v ξ‖) ^ 2) := by
          rw [lintegral_mul_const _ (by fun_prop)]
      _ = ENNReal.ofReal ((C * B) ^ 2) *
            ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖v ξ‖) ^ 2 := by
          rw [← mul_assoc]
          congr 1
          have hI₂' :
              ∫⁻ h : E, ENNReal.ofReal (‖𝓕 (f 0) h‖ * (C * c_peetre * B') ^ 2) =
                ENNReal.ofReal (I₂ * (C * c_peetre * B') ^ 2) := by
            rw [← integral_mul_const, ofReal_integral_eq_lintegral_ofReal
              (hI₂_int.mul_const _) (.of_forall fun _ ↦ by positivity)]
          rw [hI₂', ← ENNReal.ofReal_mul hI₁_nonneg]
          congr 1
          simp only [B, c_peetre, mul_pow, Real.sq_sqrt (mul_nonneg hI₁_nonneg hI₂_nonneg)]
          ring

private lemma norm_toBesselPotentialSpaceCLM_sq_eq (r : ℝ) (u : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖ =
      ((∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r / 2) *
        ‖𝓕 u ξ‖) ^ 2) ^ (1 / 2 : ℝ)).toReal := by
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM]
  congr 1
  have hw : Continuous fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
  have hm : AEStronglyMeasurable
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • 𝓕 u ξ) volume :=
    (hw.smul (𝓕 u).continuous).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, norm_smul, Complex.norm_real]
  refine congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]

private lemma lintegral_fourier_weight_rpow_ne_top (t : ℝ) (u : 𝓢(E, ℂ)) :
    (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
      ‖𝓕 u ξ‖) ^ 2) ^ (1 / 2 : ℝ) ≠ ⊤ := by
  have hmem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier t u 2
  have heq : (∫⁻ ξ : E, ENNReal.ofReal
      ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 u ξ‖) ^ 2) ^ (1 / 2 : ℝ) =
      eLpNorm (fun ξ : E ↦
        (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume := by
    have hw : Continuous fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
    have hm : AEStronglyMeasurable
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) • 𝓕 u ξ) volume :=
      (hw.smul (𝓕 u).continuous).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, norm_smul,
      Complex.norm_real]
    refine congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
  rw [heq]
  exact hmem.eLpNorm_ne_top

/-- **Uniform Schwartz-space Sobolev bound for `iterCommSchwartz`**: for every `k, s, t, f`, there
exists `B ≥ 0` (independent of `m` and `C`) such that whenever `MultiplierBound m s k C` holds,
`‖iterCommSchwartz m k f u‖_{H^{t - s + k}} ≤ (C * B) * ‖u‖_{H^t}`. -/
theorem exists_norm_iterCommSchwartz_le (k : ℕ) (s t : ℝ) (f : Fin k → 𝓢(E, ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {m : E → ℂ} {C : ℝ}, MultiplierBound m s k C →
      ∀ u : 𝓢(E, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s + k) 2 (iterCommSchwartz m k f u)‖ ≤
          (C * B) * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨B, hB0, hB⟩ := exists_lintegral_iterCommFourier_le (E := E) k s t f
  refine ⟨B, hB0, fun {m C} hm u ↦ ?_⟩
  rw [norm_toBesselPotentialSpaceCLM_sq_eq, norm_toBesselPotentialSpaceCLM_sq_eq]
  have hCB : 0 ≤ C * B := mul_nonneg hm.nonneg hB0
  have hle : ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + k) / 2) *
        ‖𝓕 (iterCommSchwartz m k f u) ξ‖) ^ 2 ≤
      ENNReal.ofReal ((C * B) ^ 2) *
        ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 u ξ‖) ^ 2 := by
    have hcongr : ∀ ξ, ‖𝓕 (iterCommSchwartz m k f u) ξ‖ =
        ‖iterCommFourier k m f ⇑(𝓕 u : 𝓢(E, ℂ)) ξ‖ :=
      fun ξ ↦ congrArg norm (fourier_iterCommSchwartz_apply hm.hasTemperateGrowth k f u ξ)
    simp_rw [hcongr]
    exact hB hm (𝓕 u)
  have hfin := lintegral_fourier_weight_rpow_ne_top t u
  have hrpow : (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + k) / 2) *
        ‖𝓕 (iterCommSchwartz m k f u) ξ‖) ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (C * B) *
        (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
          ‖𝓕 u ξ‖) ^ 2) ^ (1 / 2 : ℝ) := by
    calc (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + k) / 2) *
            ‖𝓕 (iterCommSchwartz m k f u) ξ‖) ^ 2) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal ((C * B) ^ 2) *
            ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
              ‖𝓕 u ξ‖) ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hle (by positivity)
      _ = ENNReal.ofReal ((C * B) ^ 2) ^ (1 / 2 : ℝ) *
            (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
              ‖𝓕 u ξ‖) ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (C * B) *
            (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
              ‖𝓕 u ξ‖) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_pow hCB, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
          norm_num
  rw [← ENNReal.toReal_ofReal hCB, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hrpow

/-- The unique bounded Sobolev extension `H^t(E, ℂ) →L[ℂ] H^{t - s + k}(E, ℂ)` of
`iterCommSchwartz m k f`, constructed whenever `MultiplierBound m s k C` holds. -/
def iterCommCLM {m : E → ℂ} {s C : ℝ} {k : ℕ} (_hm : MultiplierBound m s k C)
    (t : ℝ) (f : Fin k → 𝓢(E, ℂ)) :
    H^{t}(E, ℂ) →L[ℂ] H^{t - s + k}(E, ℂ) :=
  ((SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) (t - s + k) 2).comp
    (iterCommSchwartz m k f)).toLinearMap.extendOfNorm
    (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) t 2).toLinearMap

theorem iterCommCLM_toBesselPotentialSpaceCLM {m : E → ℂ} {s C : ℝ} {k : ℕ}
    (hm : MultiplierBound m s k C) (t : ℝ) (f : Fin k → 𝓢(E, ℂ)) (u : 𝓢(E, ℂ)) :
    iterCommCLM hm t f (SchwartzMap.toBesselPotentialSpaceCLM t 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (t - s + k) 2 (iterCommSchwartz m k f u) := by
  obtain ⟨B, -, hB⟩ := exists_norm_iterCommSchwartz_le (E := E) k s t f
  exact LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM t (p := 2) ENNReal.ofNat_ne_top)
    ⟨C * B, hB hm⟩ u

/-- **Uniform operator-norm bound for `iterCommCLM`**: the constant `B` depends ONLY on `k, s, t, f`
and is completely independent of `m` and `C`. -/
theorem exists_norm_iterCommCLM_le (k : ℕ) (s t : ℝ) (f : Fin k → 𝓢(E, ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {m : E → ℂ} {C : ℝ} (hm : MultiplierBound m s k C),
        ‖iterCommCLM hm t f‖ ≤ C * B := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_iterCommSchwartz_le (E := E) k s t f
  refine ⟨B, hB0, fun {m C} hm ↦ ?_⟩
  exact LinearMap.opNorm_extendOfNorm_le
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM t (p := 2) ENNReal.ofNat_ne_top)
    (mul_nonneg hm.nonneg hB0) (hB hm)

/-- Direct `k = 0` bound: `‖iterCommCLM hm t ![]‖ ≤ C`. -/
theorem norm_iterCommCLM_zero_le {m : E → ℂ} {s C : ℝ} (hm : MultiplierBound m s 0 C)
    (t : ℝ) : ‖iterCommCLM hm t ![]‖ ≤ C := by
  refine LinearMap.opNorm_extendOfNorm_le
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM t (p := 2) ENNReal.ofNat_ne_top)
    hm.nonneg fun u ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  rw [norm_toBesselPotentialSpaceCLM_sq_eq, norm_toBesselPotentialSpaceCLM_sq_eq]
  have hle : ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + (0 : ℕ)) / 2) *
        ‖𝓕 (iterCommSchwartz m 0 ![] u) ξ‖) ^ 2 ≤
      ENNReal.ofReal (C ^ 2) *
        ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 u ξ‖) ^ 2 := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun ξ ↦ ?_
    rw [iterCommSchwartz_zero, SchwartzMap.fourierMultiplierCLM_apply,
      fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hm.hasTemperateGrowth,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg C)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : ‖m ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
      simpa [norm_iteratedFDeriv_zero] using hm.deriv_le ξ
    have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    have hmul : (1 + ‖ξ‖ ^ 2) ^ ((t - s + (0 : ℕ)) / 2) * ‖m ξ • 𝓕 u ξ‖ ≤
        C * ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 u ξ‖) := by
      rw [norm_smul]
      calc (1 + ‖ξ‖ ^ 2) ^ ((t - s + (0 : ℕ)) / 2) * (‖m ξ‖ * ‖𝓕 u ξ‖)
          ≤ (1 + ‖ξ‖ ^ 2) ^ ((t - s) / 2) *
              ((C * (1 + ‖ξ‖ ^ 2) ^ (s / 2)) * ‖𝓕 u ξ‖) := by
            simp only [Nat.cast_zero, add_zero]
            gcongr
        _ = C * (((1 + ‖ξ‖ ^ 2) ^ ((t - s) / 2) *
              (1 + ‖ξ‖ ^ 2) ^ (s / 2)) * ‖𝓕 u ξ‖) := by ring
        _ = C * ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 u ξ‖) := by
            rw [← Real.rpow_add hpos]; congr 3; ring
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hmul 2
  have hfin := lintegral_fourier_weight_rpow_ne_top t u
  have hrpow : (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((t - s + (0 : ℕ)) / 2) *
        ‖𝓕 (iterCommSchwartz m 0 ![] u) ξ‖) ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal C *
        (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
          ‖𝓕 u ξ‖) ^ 2) ^ (1 / 2 : ℝ) := by
    calc _ ≤ (ENNReal.ofReal (C ^ 2) *
            ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
              ‖𝓕 u ξ‖) ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hle (by positivity)
      _ = ENNReal.ofReal (C ^ 2) ^ (1 / 2 : ℝ) * _ :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal C * _ := by
          rw [ENNReal.ofReal_pow hm.nonneg, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
          norm_num
  rw [← ENNReal.toReal_ofReal hm.nonneg, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hrpow

/-- For `k = 0`, `iterCommCLM` acts on tempered distributions as
`TemperedDistribution.fourierMultiplierCLM`. -/
theorem toDistr_iterCommCLM_zero {m : E → ℂ} {s C : ℝ} (hm : MultiplierBound m s 0 C)
    (t : ℝ) (f : Fin 0 → 𝓢(E, ℂ)) (u : H^{t}(E, ℂ)) :
    (iterCommCLM hm t f u).toDistr =
      TemperedDistribution.fourierMultiplierCLM ℂ m u.toDistr := by
  have hclm :
      (toDistrCLM (E := E) (t - s + (0 : ℕ))).comp (iterCommCLM hm t f) =
        (TemperedDistribution.fourierMultiplierCLM ℂ m).comp (toDistrCLM (E := E) t) := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, toDistrCLM_apply,
      iterCommCLM_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      iterCommSchwartz_zero]
    exact (TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
      hm.hasTemperateGrowth φ).symm
  simpa using congrArg (fun L ↦ L u) hclm

/-- For `k = 1`, `iterCommCLM` acts on tempered distributions as `[m(D), M_g]`. -/
theorem toDistr_iterCommCLM_one {m : E → ℂ} {s C : ℝ} (hm : MultiplierBound m s 1 C)
    (t : ℝ) (g : 𝓢(E, ℂ)) (u : H^{t}(E, ℂ)) :
    (iterCommCLM hm t ![g] u).toDistr =
      TemperedDistribution.fourierMultiplierCLM ℂ m
          (TemperedDistribution.smulLeftCLM ℂ g u.toDistr) -
        TemperedDistribution.smulLeftCLM ℂ g
          (TemperedDistribution.fourierMultiplierCLM ℂ m u.toDistr) := by
  have hclm :
      (toDistrCLM (E := E) (t - s + (1 : ℕ))).comp (iterCommCLM hm t ![g]) =
        ((TemperedDistribution.fourierMultiplierCLM ℂ m).comp
            (TemperedDistribution.smulLeftCLM ℂ (g : E → ℂ)) -
          (TemperedDistribution.smulLeftCLM ℂ (g : E → ℂ)).comp
            (TemperedDistribution.fourierMultiplierCLM ℂ m)).comp (toDistrCLM (E := E) t) := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, sub_apply, toDistrCLM_apply,
      iterCommCLM_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      iterCommSchwartz_succ, iterCommSchwartz_zero, Matrix.cons_val_zero, map_sub]
    rw [TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq,
      TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hm.hasTemperateGrowth,
      TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hm.hasTemperateGrowth,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  simpa using congrArg (fun L ↦ L u) hclm

/-- For `k = 2`, `iterCommCLM` acts on tempered distributions as `[[m(D), M_{g₂}], M_{g₁}]`. -/
theorem toDistr_iterCommCLM_two {m : E → ℂ} {s C : ℝ} (hm : MultiplierBound m s 2 C)
    (t : ℝ) (g₁ g₂ : 𝓢(E, ℂ)) (u : H^{t}(E, ℂ)) :
    (iterCommCLM hm t ![g₁, g₂] u).toDistr =
      (TemperedDistribution.fourierMultiplierCLM ℂ m
          (TemperedDistribution.smulLeftCLM ℂ g₂
            (TemperedDistribution.smulLeftCLM ℂ g₁ u.toDistr)) -
        TemperedDistribution.smulLeftCLM ℂ g₂
          (TemperedDistribution.fourierMultiplierCLM ℂ m
            (TemperedDistribution.smulLeftCLM ℂ g₁ u.toDistr))) -
      TemperedDistribution.smulLeftCLM ℂ g₁
        (TemperedDistribution.fourierMultiplierCLM ℂ m
            (TemperedDistribution.smulLeftCLM ℂ g₂ u.toDistr) -
          TemperedDistribution.smulLeftCLM ℂ g₂
            (TemperedDistribution.fourierMultiplierCLM ℂ m u.toDistr)) := by
  let M1 := TemperedDistribution.smulLeftCLM ℂ (g₁ : E → ℂ)
  let M2 := TemperedDistribution.smulLeftCLM ℂ (g₂ : E → ℂ)
  let T := TemperedDistribution.fourierMultiplierCLM ℂ m
  let RHS : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
    (T.comp M2 - M2.comp T).comp M1 - M1.comp (T.comp M2 - M2.comp T)
  have hclm :
      (toDistrCLM (E := E) (t - s + (2 : ℕ))).comp (iterCommCLM hm t ![g₁, g₂]) =
        RHS.comp (toDistrCLM (E := E) t) := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_
    have htail : Fin.tail ![g₁, g₂] 0 = g₂ := rfl
    simp only [ContinuousLinearMap.comp_apply, sub_apply, RHS, M1, M2, T,
      toDistrCLM_apply, iterCommCLM_toBesselPotentialSpaceCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM, iterCommSchwartz_succ, iterCommSchwartz_zero,
      Matrix.cons_val_zero, htail, map_sub]
    simp only [TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq,
      TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hm.hasTemperateGrowth]
  simpa [RHS, M1, M2, T] using congrArg (fun L ↦ L u) hclm

/-! ### Section 2: Disjoint-support smoothing and Fatou limit lemma -/

private lemma smulLeftCLM_toBesselPotentialSpaceCLM (s : ℝ) (g φ : 𝓢(E, ℂ)) :
    BesselPotentialSpace.smulLeftCLM s g (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) φ) := by
  refine BesselPotentialSpace.ext ?_
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]

/-- Algebraic reduction of `M_χ ∘ m(D) ∘ M_η` to an iterated commutator of arbitrary depth `k`
against a single separating cutoff `ψ` with `χ * ψ = χ` and `ψ * η = 0`. -/
theorem smul_iterCommSchwartz_smul_eq (m : E → ℂ) {χ η ψ : 𝓢(E, ℂ)}
    (hχψ : ∀ x, χ x * ψ x = χ x) (hψη : ∀ x, ψ x * η x = 0) :
    ∀ (k : ℕ) (u : 𝓢(E, ℂ)),
      SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ)
          (iterCommSchwartz m k (fun _ ↦ ψ) (SchwartzMap.smulLeftCLM ℂ (η : E → ℂ) u)) =
        ((-1 : ℂ) ^ k) •
          SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ)
            (SchwartzMap.fourierMultiplierCLM ℂ m
              (SchwartzMap.smulLeftCLM ℂ (η : E → ℂ) u)) := by
  intro k
  induction k with
  | zero => intro u; simp
  | succ k ih =>
    intro u
    have hψ_η_zero : SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ)
        (SchwartzMap.smulLeftCLM ℂ (η : E → ℂ) u) = 0 := by
      ext x
      simp only [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth, zero_apply,
        smul_eq_mul, ← mul_assoc, hψη x, zero_mul]
    have hχ_ψ_eq : ∀ w : 𝓢(E, ℂ),
        SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ)
            (SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ) w) =
          SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) w := by
      intro w; ext x
      simp only [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul,
        ← mul_assoc, hχψ x]
    have htail : Fin.tail (fun _ : Fin (k + 1) ↦ ψ) = fun _ : Fin k ↦ ψ := rfl
    rw [iterCommSchwartz_succ, htail, hψ_η_zero, map_zero, zero_sub, map_neg, hχ_ψ_eq, ih u,
      ← neg_smul, pow_succ', neg_one_mul]

/-- **Disjoint-support smoothing (uniform in `τ`)**: if `χ, η ∈ 𝓢(E, ℂ)` have disjoint
topological supports and `χ` is compactly supported, then for ANY orders `s, t, r : ℝ`,
there exist `k : ℕ` and `B ≥ 0` (independent of `m` and `C`) such that whenever
`MultiplierBound m s k C` holds, there is a bounded operator `L : H^r(E, ℂ) →L[ℂ] H^t(E, ℂ)`
with `‖L‖ ≤ C * B` whose action on tempered distributions is `M_χ ∘ m(D) ∘ M_η`. -/
theorem exists_disjoint_smoothing_bound {χ η : 𝓢(E, ℂ)}
    (hχ : HasCompactSupport χ)
    (hdisj : Disjoint (tsupport (χ : E → ℂ)) (tsupport (η : E → ℂ)))
    (s t r : ℝ) :
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧
      ∀ {m : E → ℂ} {C : ℝ}, MultiplierBound m s k C →
        ∃ L : H^{r}(E, ℂ) →L[ℂ] H^{t}(E, ℂ),
          ‖L‖ ≤ C * B ∧
          ∀ u : H^{r}(E, ℂ),
            (L u).toDistr =
              TemperedDistribution.smulLeftCLM ℂ (χ : E → ℂ)
                (TemperedDistribution.fourierMultiplierCLM ℂ m
                  (TemperedDistribution.smulLeftCLM ℂ (η : E → ℂ) u.toDistr)) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (t - (r - s))
  have hle_ord : t ≤ r - s + (k : ℕ) := by linarith
  have hsub : tsupport (χ : E → ℂ) ⊆ (tsupport (η : E → ℂ))ᶜ :=
    hdisj.subset_compl_right
  obtain ⟨ψ_real, hψ_sm, -, hψ_one, hψ_cpt, hψ_supp⟩ :=
    hχ.exists_contDiff_cutoff (isClosed_tsupport _).isOpen_compl hsub
  let ψ : 𝓢(E, ℂ) :=
    (hψ_cpt.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ_sm)
  have hψ_apply : ∀ x, ψ x = (ψ_real x : ℂ) := fun _ ↦ rfl
  have hχψ : ∀ x, χ x * ψ x = χ x := fun x ↦ by
    by_cases hx : χ x = 0
    · simp [hx]
    · have h1 : ψ_real x = 1 := interior_subset (hψ_one (subset_tsupport _ hx))
      simp [hψ_apply, h1]
  have hψη : ∀ x, ψ x * η x = 0 := fun x ↦ by
    by_cases hx : η x = 0
    · simp [hx]
    · have hxη : x ∈ tsupport (η : E → ℂ) := subset_tsupport _ hx
      have hxψ : x ∉ tsupport ψ_real := fun h ↦ hψ_supp h hxη
      have h0 : ψ_real x = 0 := image_eq_zero_of_notMem_tsupport hxψ
      simp [hψ_apply, h0]
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_norm_iterCommCLM_le (E := E) k s r (fun _ ↦ ψ)
  set Cχ := ‖BesselPotentialSpace.smulLeftCLM (E := E) (F := ℂ) (r - s + k) χ‖
  set Cη := ‖BesselPotentialSpace.smulLeftCLM (E := E) (F := ℂ) r η‖
  refine ⟨k, Cχ * B₀ * Cη, by positivity, fun {m C} hm ↦ ?_⟩
  let L : H^{r}(E, ℂ) →L[ℂ] H^{t}(E, ℂ) :=
    ((-1 : ℂ) ^ k) •
      (BesselPotentialSpace.inclusion hle_ord ∘L
        BesselPotentialSpace.smulLeftCLM (r - s + k) χ ∘L
        iterCommCLM hm r (fun _ ↦ ψ) ∘L
        BesselPotentialSpace.smulLeftCLM r η)
  refine ⟨L, ?_, fun u ↦ ?_⟩
  · have hnorm_sign : ‖((-1 : ℂ) ^ k)‖ = 1 := by simp
    have hnorm_inc : ‖BesselPotentialSpace.inclusion (E := E) (G := ℂ) hle_ord‖ ≤ 1 :=
      BesselPotentialSpace.norm_inclusion_le hle_ord
    calc ‖L‖ = ‖((-1 : ℂ) ^ k)‖ * ‖BesselPotentialSpace.inclusion hle_ord ∘L
            BesselPotentialSpace.smulLeftCLM (r - s + k) χ ∘L
            iterCommCLM hm r (fun _ ↦ ψ) ∘L
            BesselPotentialSpace.smulLeftCLM r η‖ := norm_smul _ _
      _ ≤ 1 * (1 * (Cχ * ((C * B₀) * Cη))) := by
          rw [hnorm_sign]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_one
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          refine mul_le_mul hnorm_inc ?_ (norm_nonneg _) zero_le_one
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (hB₀ hm) (norm_nonneg _)
      _ = C * (Cχ * B₀ * Cη) := by ring
  · have hclm :
        (toDistrCLM (E := E) t).comp L =
          ((TemperedDistribution.smulLeftCLM ℂ (χ : E → ℂ)).comp
            ((TemperedDistribution.fourierMultiplierCLM ℂ m).comp
              (TemperedDistribution.smulLeftCLM ℂ (η : E → ℂ)))).comp
            (toDistrCLM (E := E) r) := by
      refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, L,
        toDistrCLM_apply, BesselPotentialSpace.toDistr_smul,
        BesselPotentialSpace.toDistr_inclusion,
        smulLeftCLM_toBesselPotentialSpaceCLM,
        iterCommCLM_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
      rw [smul_iterCommSchwartz_smul_eq m hχψ hψη k φ, map_smul, smul_smul,
        ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
      rw [TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq,
        TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
          hm.hasTemperateGrowth,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    simpa using congrArg (fun T ↦ T u) hclm

/-- **Fatou limit lemma for regularized Bessel norms**: if `w : 𝓢'(E, ℂ)` lies in
`H^{s₀}(E, ℂ)`, `M : ℕ` satisfies `s - s₀ ≤ M`, `K ≥ 0`, and every regularized
multiplier `L_{s, τ} w` (`τ ∈ (0, 1]`) has `H^0` norm at most `K`, then `w ∈ H^s(E, ℂ)` with
`‖w‖_{H^s} ≤ K`. -/
theorem memSobolev_of_uniform_besselReg_bound {s s₀ K : ℝ} {M : ℕ}
    (hK : 0 ≤ K) (hM : s - s₀ ≤ M) {w : 𝓢'(E, ℂ)} (hw₀ : MemSobolev s₀ 2 w)
    (hunif : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∃ hτ : MemSobolev 0 2 (TemperedDistribution.fourierMultiplierCLM ℂ
          (besselRegWeight s M τ) w),
        ‖hτ.toBesselPotentialSpace‖ ≤ K) :
    ∃ hw : MemSobolev s 2 w, ‖hw.toBesselPotentialSpace‖ ≤ K := by
  set W := hw₀.toBesselPotentialSpace
  set G : Lp ℂ 2 (volume : Measure E) := 𝓕 W.toLp
  have hG_eq : TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s₀ / 2) : ℝ) : ℂ)) (𝓕 w) =
        (G : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq W.toLp, ← W.bessel_toDistr_eq_toLp,
      TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply]
    simp [W]
  let g : ℝ → E → ℝ := fun τ ξ ↦
    (1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) * (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2)
  have hg_bound : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∫⁻ ξ : E, ENNReal.ofReal (g τ ξ * ‖G ξ‖) ^ 2 ≤ ENNReal.ofReal (K ^ 2) := by
    intro τ hτ
    obtain ⟨hτ_mem, hτ_le⟩ := hunif τ hτ
    have hτpos : 0 < τ := hτ.1
    have hτpow_nonneg : 0 ≤ τ ^ (-(M : ℝ)) := Real.rpow_nonneg hτpos.le _
    have hg_bdd : ∀ ξ : E, ‖((g τ ξ : ℝ) : ℂ)‖ ≤ τ ^ (-(M : ℝ)) := fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [g]; positivity)]
      have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
      have hMnonpos : -(M : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have hbase : τ ^ 2 * (1 + ‖ξ‖ ^ 2) ≤ 1 + τ ^ 2 * ‖ξ‖ ^ 2 := by
        have : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
        nlinarith [sq_nonneg ‖ξ‖]
      have hle : (1 + τ ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) ≤
          (τ ^ 2 * (1 + ‖ξ‖ ^ 2)) ^ (-(M : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase hMnonpos
      have hτpow : (τ ^ 2) ^ (-(M : ℝ) / 2) = τ ^ (-(M : ℝ)) := by
        rw [← Real.rpow_natCast τ 2, ← Real.rpow_mul hτpos.le]; ring_nf
      have hnonpos : (1 + ‖ξ‖ ^ 2) ^ ((s - s₀ - M) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ξ‖]) (by linarith)
      calc g τ ξ ≤ (1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) *
              (τ ^ 2 * (1 + ‖ξ‖ ^ 2)) ^ (-(M : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = τ ^ (-(M : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ ((s - s₀ - M) / 2) := by
            rw [Real.mul_rpow (by positivity) hpos.le, hτpow]
            calc (1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) *
                    (τ ^ (-(M : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2))
                = τ ^ (-(M : ℝ)) * ((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) *
                    (1 + ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2)) := by ring
              _ = τ ^ (-(M : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ ((s - s₀ - M) / 2) := by
                  rw [← Real.rpow_add hpos]; congr 2; ring
        _ ≤ τ ^ (-(M : ℝ)) * 1 := mul_le_mul_of_nonneg_left hnonpos hτpow_nonneg
        _ = τ ^ (-(M : ℝ)) := mul_one _
    have hg_htg : (fun ξ : E ↦ ((g τ ξ : ℝ) : ℂ)).HasTemperateGrowth := by
      have h1 : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2)).HasTemperateGrowth := by
        fun_prop
      exact Complex.ofRealCLM.hasTemperateGrowth.comp
        (h1.mul (hasTemperateGrowth_one_add_tau_sq_rpow (E := E) M τ))
    have hg_cont : Continuous (fun ξ : E ↦ ((g τ ξ : ℝ) : ℂ)) := hg_htg.1.continuous
    have hGτ_meas :
        AEStronglyMeasurable (fun ξ : E ↦ ((g τ ξ : ℝ) : ℂ) • G ξ) volume :=
      hg_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable G)
    have hmemG : MemLp (fun ξ : E ↦ ((g τ ξ : ℝ) : ℂ) • G ξ) 2 volume :=
      (Lp.memLp G).of_le_mul (c := τ ^ (-(M : ℝ))) hGτ_meas (.of_forall fun ξ ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hg_bdd ξ) (norm_nonneg _))
    let Gτ : Lp ℂ 2 (volume : Measure E) := hmemG.toLp _
    have hF_eq : TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((0 : ℝ) / 2) : ℝ) : ℂ))
          (𝓕 (hτ_mem.toBesselPotentialSpace.toDistr)) = (Gτ : 𝓢'(E, ℂ)) := by
      have h1 : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((0 : ℝ) / 2) : ℝ) : ℂ)) =
          fun _ ↦ 1 := by
        ext ξ; simp
      rw [h1, TemperedDistribution.smulLeftCLM_const, one_smul,
        MemSobolev.toBesselPotentialSpace_toDistr,
        TemperedDistribution.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
      have hfac : besselRegWeight (E := E) s M τ =
          (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s₀ / 2) : ℝ) : ℂ)) *
            (fun ξ ↦ ((g τ ξ : ℝ) : ℂ)) := by
        ext ξ
        simp only [besselRegWeight_def, g, Pi.mul_apply, ← Complex.ofReal_mul]
        congr 1
        rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
        congr 2; ring
      rw [hfac, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) hg_htg, hG_eq]
      ext φ
      rw [Lp.smulLeftCLM_toTemperedDistribution_apply hg_htg, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hmemG.coeFn_toLp] with ξ hξ
      dsimp only [Gτ]
      rw [hξ]
    have hnorm_eq : ‖hτ_mem.toBesselPotentialSpace‖ = ‖Gτ‖ :=
      BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq hF_eq
    have hGτ_le : ‖Gτ‖ ≤ K := hnorm_eq ▸ hτ_le
    have heLp : eLpNorm (fun ξ : E ↦ ((g τ ξ : ℝ) : ℂ) • G ξ) 2 volume =
        ENNReal.ofReal ‖Gτ‖ := by
      rw [ofReal_norm, MeasureTheory.Lp.eNorm_def]
      exact (eLpNorm_congr_ae
        (show (Gτ : E → ℂ) =ᵐ[volume] fun ξ ↦ ((g τ ξ : ℝ) : ℂ) • G ξ from
          hmemG.coeFn_toLp)).symm
    have hlin : (∫⁻ ξ : E, ENNReal.ofReal (g τ ξ * ‖G ξ‖) ^ 2) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ‖Gτ‖ := by
      rw [← heLp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hGτ_meas]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, norm_smul,
        Complex.norm_real]
      refine congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by dsimp [g]; positivity)]
    have hsq : ∫⁻ ξ : E, ENNReal.ofReal (g τ ξ * ‖G ξ‖) ^ 2 =
        ENNReal.ofReal (‖Gτ‖ ^ 2) := by
      have := congrArg (· ^ 2) hlin
      simp only [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul] at this
      norm_num at this
      rw [ENNReal.ofReal_pow (norm_nonneg _)]
      simpa using this
    rw [hsq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hGτ_le 2)
  let seq : ℕ → E → ℝ≥0∞ := fun k ξ ↦
    ENNReal.ofReal (g ((k + 1 : ℝ)⁻¹) ξ * ‖G ξ‖) ^ 2
  have hseq_meas : ∀ k, AEMeasurable (seq k) volume := fun k ↦ by
    have hc : Continuous (fun ξ : E ↦ g ((k + 1 : ℝ)⁻¹) ξ) :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne').mul
        ((continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).rpow_const
          fun ξ ↦ Or.inl
            (by positivity : (0 : ℝ) < 1 + ((k + 1 : ℝ)⁻¹) ^ 2 * ‖ξ‖ ^ 2).ne')
    exact ((ENNReal.measurable_ofReal.comp_aemeasurable
      (hc.aemeasurable.mul (Lp.aestronglyMeasurable G).norm.aemeasurable)).pow_const 2)
  have hlim_pt : ∀ ξ : E, Tendsto (fun k : ℕ ↦ seq k ξ) atTop
      (𝓝 (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) * ‖G ξ‖) ^ 2)) := by
    intro ξ
    have hτ0 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfac :
        Tendsto (fun k : ℕ ↦ (1 + ((k + 1 : ℝ)⁻¹) ^ 2 * ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2))
          atTop (𝓝 1) := by
      have hbase :
          Tendsto (fun k : ℕ ↦ 1 + ((k + 1 : ℝ)⁻¹) ^ 2 * ‖ξ‖ ^ 2) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add ((hτ0.pow 2).mul_const (‖ξ‖ ^ 2))
      simpa using hbase.rpow_const (Or.inl one_ne_zero)
    have hg_lim : Tendsto (fun k : ℕ ↦ g ((k + 1 : ℝ)⁻¹) ξ * ‖G ξ‖) atTop
        (𝓝 ((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) * ‖G ξ‖)) := by
      simpa [g] using ((tendsto_const_nhds.mul hfac).mul_const ‖G ξ‖)
    exact ((ENNReal.continuous_pow 2).tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp hg_lim)
  have hfatou :
      ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) * ‖G ξ‖) ^ 2 ≤
        ENNReal.ofReal (K ^ 2) := by
    have hliminf_eq :
        (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) * ‖G ξ‖) ^ 2) =
          fun ξ ↦ liminf (fun k ↦ seq k ξ) atTop := by
      ext ξ; exact (hlim_pt ξ).liminf_eq.symm
    rw [hliminf_eq]
    refine (lintegral_liminf_le' hseq_meas).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun k ↦ ?_))
    have hkpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    have hkle1 : ((k + 1 : ℝ)⁻¹) ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hg_bound _ ⟨hkpos, hkle1⟩
  have hH_meas : AEStronglyMeasurable
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) : ℝ) : ℂ) • G ξ) volume := by
    have hc : Continuous (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
    exact hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable G)
  have hH_eLp : eLpNorm
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) : ℝ) : ℂ) • G ξ) 2 volume ≤
        ENNReal.ofReal K := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hH_meas]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, norm_smul,
      Complex.norm_real]
    have heq : (∫⁻ ξ : E, ENNReal.ofReal
        (‖(1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2)‖ * ‖G ξ‖) ^ 2) ^ (1 / 2 : ℝ) =
        (∫⁻ ξ : E, ENNReal.ofReal
          ((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) * ‖G ξ‖) ^ 2) ^ (1 / 2 : ℝ) := by
      refine congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
    rw [heq]
    calc (∫⁻ ξ : E, ENNReal.ofReal
            ((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) * ‖G ξ‖) ^ 2) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (K ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hfatou (by positivity)
      _ = ENNReal.ofReal K := by
          rw [ENNReal.ofReal_pow hK, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]; norm_num
  have hH_mem : MemLp
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) : ℝ) : ℂ) • G ξ) 2 volume :=
    hH_eLp.trans_lt ENNReal.ofReal_lt_top
  let H : Lp ℂ 2 (volume : Measure E) := hH_mem.toLp _
  have hFH : TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 w) =
        (H : 𝓢'(E, ℂ)) := by
    have hfac : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) =
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s₀ / 2) : ℝ) : ℂ)) *
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) : ℝ) : ℂ)) := by
      ext ξ
      simp only [Pi.mul_apply, ← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
      congr 1; ring
    rw [hfac, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
      hG_eq]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop), Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hH_mem.coeFn_toLp] with ξ hξ
    dsimp only [H]
    rw [hξ]
  have hw_mem : MemSobolev s 2 w := by
    refine ⟨𝓕⁻ H, ?_⟩
    have hF_eq' :
        𝓕 (TemperedDistribution.besselPotential E ℂ s w) =
          𝓕 ((𝓕⁻ H : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
      rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply, hFH,
        Lp.fourier_toTemperedDistribution_eq, fourier_fourierInv_eq]
    have hF_inv := congrArg (𝓕⁻ · : 𝓢'(E, ℂ) → 𝓢'(E, ℂ)) hF_eq'
    simpa only [FourierTransform.fourierInv_fourier_eq] using hF_inv
  refine ⟨hw_mem, ?_⟩
  have hnorm_w : ‖hw_mem.toBesselPotentialSpace‖ = ‖H‖ :=
    BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq (by
      simpa [MemSobolev.toBesselPotentialSpace_toDistr] using hFH)
  rw [hnorm_w, Lp.norm_def, ← ENNReal.toReal_ofReal hK]
  have heqH : eLpNorm H 2 volume = eLpNorm
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - s₀) / 2) : ℝ) : ℂ) • G ξ) 2 volume :=
    eLpNorm_congr_ae hH_mem.coeFn_toLp
  rw [heqH]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hH_eLp

end Hormander
