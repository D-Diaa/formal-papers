module

public import TauCeti.Analysis.Sobolev.D1p0.Basic

import PaperLib.Analysis.Sobolev.Hardy.Radial

/-!
# Bounded Linear Hardy Operators on `W^{1,p}_0(Ω, μ)` and `D^{1,p}_0(Ω, μ)`

This module extends the smooth multidimensional Hardy inequality from
`PaperLib.Analysis.Sobolev.Hardy.Radial` by density and lower semicontinuity to the Sobolev
spaces `W^{1,p}_0(Ω, μ)` and `D^{1,p}_0(Ω, μ)`, and packages the resulting inverse-distance
division maps as bounded linear operators `W1p0.hardyL` and `D1p0.hardyL` with explicit sharp
operator norm bounds `p / (finrank ℝ E - p)`.

## Main declarations

* `TauCeti.W1p.eLpNorm_value_div_norm_sub_le`, `TauCeti.W1p.memLp_value_div_norm_sub`:
  extended-norm Hardy inequality and `Lᵖ` integrability of `u / ‖· - x₀‖` on `W^{1,p}_0(Ω, μ)`.
* `TauCeti.W1p0.hardyL`, `TauCeti.W1p0.hardyL_def`, `TauCeti.W1p0.hardyL_apply_ae`,
  `TauCeti.W1p0.norm_hardyL_le`, `TauCeti.W1p0.opNorm_hardyL_le`:
  bounded linear Hardy operator on `W^{1,p}_0(Ω, μ)` and its sharp gradient and operator norm
  bounds.
* `TauCeti.D1p0.eLpNorm_sobolevEmbeddingL_div_norm_sub_le`,
  `TauCeti.D1p0.memLp_sobolevEmbeddingL_div_norm_sub`:
  extended-norm Hardy inequality and `Lᵖ` integrability on `D^{1,p}_0(Ω, μ)`.
* `TauCeti.D1p0.hardyL`, `TauCeti.D1p0.hardyL_def`, `TauCeti.D1p0.hardyL_apply_ae`,
  `TauCeti.D1p0.norm_hardyL_le`, `TauCeti.D1p0.opNorm_hardyL_le`:
  bounded linear Hardy operator on `D^{1,p}_0(Ω, μ)` and its sharp operator norm bound.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Hardy inequalities on `W^{1,p}_0(Ω)` and `D^{1,p}_0(Ω)` -/

section ExponentHelper

private theorem toReal_lt_finrank_of_inv_add_inv_eq_inv {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹) :
    p.toReal < n := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hpstar0 : pstar ≠ 0 := (zero_lt_one.trans_le (one_le_of_inv_add_eq_inv hexp)).ne'
  have hrel := natCast_div_toReal_add_one_of_inv_add_inv_eq_inv hp0 hexp
  have hn_pos : 0 < (n : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (ne_zero_of_inv_add_inv_eq_inv hp0 hexp))
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpstar_pos : 0 < pstar.toReal := ENNReal.toReal_pos hpstar0 hpstar
  have hgt1 : 1 < (n : ℝ) / p.toReal := by rw [← hrel]; linarith [div_pos hn_pos hpstar_pos]
  rwa [one_lt_div hp_pos] at hgt1

end ExponentHelper

section SobolevHardy

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

private theorem aestronglyMeasurable_div_norm_sub {ν : Measure E} {f : E → ℝ}
    (hf : AEStronglyMeasurable f ν) (x₀ : E) :
    AEStronglyMeasurable (fun x ↦ f x / ‖x - x₀‖) ν := by
  have hm : Measurable (fun x : E ↦ (‖x - x₀‖)⁻¹) :=
    ((measurable_id.sub measurable_const).norm).inv
  exact (hf.mul hm.aestronglyMeasurable).congr
    (Eventually.of_forall fun x ↦ (div_eq_mul_inv (f x) ‖x - x₀‖).symm)

private theorem isClosed_setOf_eLpNorm_div_norm_sub_le (x₀ : E) (C : ℝ≥0) :
    IsClosed {u : W1p mu Omega p |
      eLpNorm (fun x ↦ W1p.value u x / ‖x - x₀‖) p (mu.restrict Omega) ≤
        C * ‖W1p.gradient u‖ₑ} := by
  refine IsSeqClosed.isClosed fun v u hv hvu ↦ ?_
  have hvalue : Tendsto (fun k ↦ W1p.value (v k)) atTop (𝓝 (W1p.value u)) := by
    simpa only [W1p.valueL_apply, Function.comp_def] using
      ((map_continuous (W1p.valueL (mu := mu) (Omega := Omega) (p := p))).tendsto u).comp hvu
  have hgradient : Tendsto (fun k ↦ W1p.gradient (v k)) atTop (𝓝 (W1p.gradient u)) := by
    simpa only [W1p.gradientL_apply, Function.comp_def] using
      ((map_continuous (W1p.gradientL (mu := mu) (Omega := Omega) (p := p))).tendsto u).comp hvu
  have hbound : Tendsto (fun k ↦ (C : ℝ≥0∞) * ‖W1p.gradient (v k)‖ₑ) atTop
      (𝓝 ((C : ℝ≥0∞) * ‖W1p.gradient u‖ₑ)) :=
    ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto _).comp hgradient)
      (Or.inr ENNReal.coe_ne_top)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hvalue).exists_seq_tendsto_ae
  have hmeas_div (w : W1p mu Omega p) :
      AEStronglyMeasurable (fun x ↦ W1p.value w x / ‖x - x₀‖) (mu.restrict Omega) :=
    aestronglyMeasurable_div_norm_sub (Lp.aestronglyMeasurable _) x₀
  have hae_div : ∀ᵐ x ∂mu.restrict Omega,
      Tendsto (fun i ↦ W1p.value (v (ns i)) x / ‖x - x₀‖) atTop
        (𝓝 (W1p.value u x / ‖x - x₀‖)) := by
    filter_upwards [hae] with x hx
    simpa only [div_eq_mul_inv] using hx.mul_const (‖x - x₀‖)⁻¹
  calc eLpNorm (fun x ↦ W1p.value u x / ‖x - x₀‖) p (mu.restrict Omega)
      ≤ atTop.liminf fun i ↦
          eLpNorm (fun x ↦ W1p.value (v (ns i)) x / ‖x - x₀‖) p (mu.restrict Omega) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i ↦ hmeas_div (v (ns i))) _ (hmeas_div u) hae_div
    _ ≤ atTop.liminf fun i ↦ (C : ℝ≥0∞) * ‖W1p.gradient (v (ns i))‖ₑ :=
        liminf_le_liminf (.of_forall fun i ↦ hv (ns i))
    _ = (C : ℝ≥0∞) * ‖W1p.gradient u‖ₑ := (hbound.comp hns.tendsto_atTop).liminf_eq

/-- **Hardy inequality on `W^{1,p}_0(Ω, μ)` in extended-norm form.** For `1 ≤ p < ∞`,
`p.toReal < finrank ℝ E`, and `u ∈ w1p0Submodule mu Omega p`,
`‖x ↦ u(x) / ‖x - x₀‖‖_{Lᵖ(Ω, μ)} ≤ (p / (finrank ℝ E - p)) * ‖∇u‖_{Lᵖ(Ω, μ)}`. -/
theorem W1p.eLpNorm_value_div_norm_sub_le (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    eLpNorm (fun x ↦ W1p.value u x / ‖x - x₀‖) p (mu.restrict Omega) ≤
      ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖W1p.gradient u‖ₑ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hC0 : 0 ≤ p.toReal / ((finrank ℝ E : ℝ) - p.toReal) :=
    div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)
  set C : ℝ≥0 := ⟨p.toReal / ((finrank ℝ E : ℝ) - p.toReal), hC0⟩
  have hC : ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) = C :=
    ENNReal.ofReal_eq_coe_nnreal hC0
  rw [hC]
  refine w1p0Submodule_subset_of_isClosed (isClosed_setOf_eLpNorm_div_norm_sub_le x₀ C)
    (fun phi ↦ ?_) hu
  have hval : eLpNorm (fun x ↦ W1p.value (W1p.ofTestFunctionₗ mu Omega p phi) x / ‖x - x₀‖) p
      (mu.restrict Omega) =
      eLpNorm (fun x ↦ (phi : E → ℝ) x / ‖x - x₀‖) p mu := by
    have hae : (fun x ↦ W1p.value (W1p.ofTestFunctionₗ mu Omega p phi) x / ‖x - x₀‖)
        =ᵐ[mu.restrict Omega] fun x ↦ (phi : E → ℝ) x / ‖x - x₀‖ := by
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) phi] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hae]
    refine eLpNorm_restrict_eq_of_support_subset (aestronglyMeasurable_div_norm_sub
        phi.aestronglyMeasurable x₀)
      fun x hx ↦ phi.tsupport_subset (subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
  have hgrad : ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi)‖ₑ =
      eLpNorm (fderiv ℝ (phi : E → ℝ)) p mu := by
    rw [W1p.gradient_ofTestFunctionₗ, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
  simp only [Set.mem_ofPred_eq, hval, hgrad, ← hC]
  exact eLpNorm_div_norm_sub_le x₀ hp1 hp hpn (phi.contDiff.of_le (by simp)) phi.hasCompactSupport

/-- For `1 ≤ p < ∞`, `p.toReal < finrank ℝ E`, and `u ∈ w1p0Submodule mu Omega p`, the inverse
distance quotient `x ↦ u(x) / ‖x - x₀‖` belongs to `Lᵖ(Ω, μ)`. -/
theorem W1p.memLp_value_div_norm_sub (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    MemLp (fun x ↦ W1p.value u x / ‖x - x₀‖) p (mu.restrict Omega) :=
  (W1p.eLpNorm_value_div_norm_sub_le x₀ hp hpn hu).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

private def W1p0.hardyₗ (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E) :
    W1p0 mu Omega p →ₗ[ℝ] Lp ℝ p (mu.restrict Omega) where
  toFun u :=
    (W1p.memLp_value_div_norm_sub x₀ hp hpn
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    have hval : W1p.value ((u : W1p mu Omega p) + (v : W1p mu Omega p)) =
        W1p.value (u : W1p mu Omega p) + W1p.value (v : W1p mu Omega p) := by
      simp only [← W1p.valueL_apply, map_add]
    filter_upwards [Lp.coeFn_add (W1p.value (u : W1p mu Omega p)) (W1p.value (v : W1p mu Omega p))]
      with x hx
    change W1p.value ((u + v : W1p0 mu Omega p) : W1p mu Omega p) x / ‖x - x₀‖ =
      W1p.value (u : W1p mu Omega p) x / ‖x - x₀‖ + W1p.value (v : W1p mu Omega p) x / ‖x - x₀‖
    rw [Submodule.coe_add, hval, hx, Pi.add_apply, add_div]
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    have hval : W1p.value (c • (u : W1p mu Omega p)) = c • W1p.value (u : W1p mu Omega p) := by
      simp only [← W1p.valueL_apply, map_smul]
    filter_upwards [Lp.coeFn_smul c (W1p.value (u : W1p mu Omega p))] with x hx
    change W1p.value ((c • u : W1p0 mu Omega p) : W1p mu Omega p) x / ‖x - x₀‖ =
      (c • fun y ↦ W1p.value (u : W1p mu Omega p) y / ‖y - x₀‖) x
    rw [Submodule.coe_smul, hval, hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_assoc]

private theorem W1p0.norm_hardyₗ_le (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    (u : W1p0 mu Omega p) :
    ‖W1p0.hardyₗ x₀ hp hpn u‖ ≤
      (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖W1p.gradient (u : W1p mu Omega p)‖ := by
  have hC0 : 0 ≤ p.toReal / ((finrank ℝ E : ℝ) - p.toReal) :=
    div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)
  rw [W1p0.hardyₗ, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (norm_nonneg _)) ?_
  refine (W1p.eLpNorm_value_div_norm_sub_le x₀ hp hpn
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)).trans_eq ?_
  rw [ENNReal.ofReal_mul hC0, ofReal_norm]

/-- **The bounded linear Hardy operator on `W^{1,p}_0(Ω, μ)`.** For `1 ≤ p < ∞` and
`p.toReal < finrank ℝ E`, sending `u ∈ W^{1,p}_0(Ω, μ)` to the `Lᵖ` class of
`x ↦ u(x) / ‖x - x₀‖` defines a continuous linear map into `Lᵖ(Ω, μ)`. -/
def W1p0.hardyL (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E) :
    W1p0 mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  (W1p0.hardyₗ x₀ hp hpn).mkContinuous (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) fun u ↦
    (W1p0.norm_hardyₗ_le x₀ hp hpn u).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _)
        (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)))

/-- Almost everywhere on `Ω`, `W1p0.hardyL x₀ hp hpn u` evaluates to `u(x) / ‖x - x₀‖`. -/
theorem W1p0.hardyL_apply_ae (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    (u : W1p0 mu Omega p) :
    W1p0.hardyL x₀ hp hpn u =ᵐ[mu.restrict Omega]
      fun x ↦ W1p.value (u : W1p mu Omega p) x / ‖x - x₀‖ := by
  rw [W1p0.hardyL, LinearMap.mkContinuous_apply, W1p0.hardyₗ, LinearMap.coe_mk, AddHom.coe_mk]
  exact (W1p.memLp_value_div_norm_sub x₀ hp hpn
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)).coeFn_toLp

/-- Unfolding characterization of `W1p0.hardyL` via its `MemLp.toLp` image. -/
theorem W1p0.hardyL_def (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    (u : W1p0 mu Omega p) :
    W1p0.hardyL x₀ hp hpn u =
      (W1p.memLp_value_div_norm_sub x₀ hp hpn
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)).toLp _ := by
  rw [W1p0.hardyL, LinearMap.mkContinuous_apply, W1p0.hardyₗ, LinearMap.coe_mk, AddHom.coe_mk]

/-- **Sharp gradient bound for `W1p0.hardyL`.** The `Lᵖ(Ω, μ)` norm of `W1p0.hardyL x₀ hp hpn u`
is bounded by `(p / (finrank ℝ E - p)) * ‖∇u‖_{Lᵖ(Ω, μ)}`. -/
theorem W1p0.norm_hardyL_le (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    (u : W1p0 mu Omega p) :
    ‖W1p0.hardyL x₀ hp hpn u‖ ≤
      (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖W1p.gradient (u : W1p mu Omega p)‖ := by
  rw [W1p0.hardyL, LinearMap.mkContinuous_apply]; exact W1p0.norm_hardyₗ_le x₀ hp hpn u

/-- The operator norm of `W1p0.hardyL` is at most `p.toReal / (finrank ℝ E - p.toReal)`. -/
theorem W1p0.opNorm_hardyL_le (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E) :
    ‖W1p0.hardyL (mu := mu) (Omega := Omega) x₀ hp hpn‖ ≤
      p.toReal / ((finrank ℝ E : ℝ) - p.toReal) := by
  rw [W1p0.hardyL]
  exact LinearMap.mkContinuous_norm_le _
    (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)) _

/-! ### Hardy inequality on `D^{1,p}_0(Ω, μ)` -/

section D1p0Hardy

variable {pstar : ENNReal}

/-- **Hardy inequality on `D^{1,p}_0(Ω, μ)` in extended-norm form.** For `1 ≤ p` and Sobolev
conjugate `pstar ≠ ∞` with `pstar⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹`, every `u ∈ D^{1,p}_0(Ω, μ)` obeys
`‖x ↦ sobolevEmbeddingL(u)(x) / ‖x - x₀‖‖_{Lᵖ(Ω, μ)} ≤ (p / (finrank ℝ E - p)) * ‖u‖_{D^{1,p}_0}`.
-/
theorem D1p0.eLpNorm_sobolevEmbeddingL_div_norm_sub_le (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp u x / ‖x - x₀‖) p (mu.restrict Omega) ≤
      ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖u‖ₑ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hpn : p.toReal < finrank ℝ E := toReal_lt_finrank_of_inv_add_inv_eq_inv hpstar hexp
  have hC0 : 0 ≤ p.toReal / ((finrank ℝ E : ℝ) - p.toReal) :=
    div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)
  set C : ℝ≥0 := ⟨p.toReal / ((finrank ℝ E : ℝ) - p.toReal), hC0⟩
  have hC : ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) = C :=
    ENNReal.ofReal_eq_coe_nnreal hC0
  rw [hC]
  have hclosed : IsClosed {v : D1p0 mu Omega p |
      eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp v x / ‖x - x₀‖) p (mu.restrict Omega) ≤
        C * ‖v‖ₑ} := by
    refine IsSeqClosed.isClosed fun v w hv hvw ↦ ?_
    have hemb : Tendsto (fun k ↦ D1p0.sobolevEmbeddingL hexp (v k)) atTop
        (𝓝 (D1p0.sobolevEmbeddingL hexp w)) :=
      ((D1p0.sobolevEmbeddingL (mu := mu) (Omega := Omega) hexp).continuous.tendsto w).comp hvw
    have hbound : Tendsto (fun k ↦ (C : ℝ≥0∞) * ‖v k‖ₑ) atTop (𝓝 ((C : ℝ≥0∞) * ‖w‖ₑ)) :=
      ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto _).comp hvw)
        (Or.inr ENNReal.coe_ne_top)
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hemb).exists_seq_tendsto_ae
    have hmeas_div (z : D1p0 mu Omega p) :
        AEStronglyMeasurable (fun x ↦ D1p0.sobolevEmbeddingL hexp z x / ‖x - x₀‖)
          (mu.restrict Omega) :=
      aestronglyMeasurable_div_norm_sub (Lp.aestronglyMeasurable _) x₀
    have hae_div : ∀ᵐ x ∂mu.restrict Omega,
        Tendsto (fun i ↦ D1p0.sobolevEmbeddingL hexp (v (ns i)) x / ‖x - x₀‖) atTop
          (𝓝 (D1p0.sobolevEmbeddingL hexp w x / ‖x - x₀‖)) := by
      filter_upwards [hae] with x hx
      simpa only [div_eq_mul_inv] using hx.mul_const (‖x - x₀‖)⁻¹
    calc eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp w x / ‖x - x₀‖) p (mu.restrict Omega)
        ≤ atTop.liminf fun i ↦
            eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp (v (ns i)) x / ‖x - x₀‖) p
              (mu.restrict Omega) :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i ↦ hmeas_div (v (ns i))) _ (hmeas_div w) hae_div
      _ ≤ atTop.liminf fun i ↦ (C : ℝ≥0∞) * ‖v (ns i)‖ₑ :=
          liminf_le_liminf (.of_forall fun i ↦ hv (ns i))
      _ = (C : ℝ≥0∞) * ‖w‖ₑ := (hbound.comp hns.tendsto_atTop).liminf_eq
  refine (D1p0.denseRange_ofTestFunctionₗ (mu := mu) (Omega := Omega) (p := p)).induction_on u
    hclosed fun phi ↦ ?_
  have hval :
      eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp (D1p0.ofTestFunctionₗ mu Omega p phi) x /
          ‖x - x₀‖) p (mu.restrict Omega) =
        eLpNorm (fun x ↦ (phi : E → ℝ) x / ‖x - x₀‖) p mu := by
    rw [D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp phi]
    have hae : (fun x ↦ testFunctionLp (mu := mu) pstar phi x / ‖x - x₀‖)
        =ᵐ[mu.restrict Omega] fun x ↦ (phi : E → ℝ) x / ‖x - x₀‖ := by
      filter_upwards [testFunctionLp_apply_ae (mu := mu) pstar phi] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hae]
    refine eLpNorm_restrict_eq_of_support_subset (aestronglyMeasurable_div_norm_sub
        phi.aestronglyMeasurable x₀)
      fun x hx ↦ phi.tsupport_subset (subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
  have hnorm : ‖D1p0.ofTestFunctionₗ mu Omega p phi‖ₑ =
      eLpNorm (fderiv ℝ (phi : E → ℝ)) p mu := by
    rw [← ofReal_norm, ← Submodule.norm_coe, D1p0.coe_ofTestFunctionₗ, ofReal_norm,
      enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
  change eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp (D1p0.ofTestFunctionₗ mu Omega p phi) x /
      ‖x - x₀‖) p (mu.restrict Omega) ≤ C * ‖D1p0.ofTestFunctionₗ mu Omega p phi‖ₑ
  rw [hval, hnorm, ← hC]
  exact eLpNorm_div_norm_sub_le x₀ hp1 hp hpn (phi.contDiff.of_le (by simp)) phi.hasCompactSupport

/-- For `u ∈ D^{1,p}_0(Ω, μ)` in the subcritical regime `pstar ≠ ∞` with
`pstar⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹`, the quotient `x ↦ sobolevEmbeddingL(u)(x) / ‖x - x₀‖` belongs
to `Lᵖ(Ω, μ)`. -/
theorem D1p0.memLp_sobolevEmbeddingL_div_norm_sub (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    MemLp (fun x ↦ D1p0.sobolevEmbeddingL hexp u x / ‖x - x₀‖) p (mu.restrict Omega) :=
  (D1p0.eLpNorm_sobolevEmbeddingL_div_norm_sub_le x₀ hpstar hexp u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

private def D1p0.hardyₗ (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    D1p0 mu Omega p →ₗ[ℝ] Lp ℝ p (mu.restrict Omega) where
  toFun u := (D1p0.memLp_sobolevEmbeddingL_div_norm_sub x₀ hpstar hexp u).toLp _
  map_add' u v := by
    let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add (D1p0.sobolevEmbeddingL hexp u) (D1p0.sobolevEmbeddingL hexp v)]
      with x hx
    change D1p0.sobolevEmbeddingL hexp (u + v) x / ‖x - x₀‖ =
      D1p0.sobolevEmbeddingL hexp u x / ‖x - x₀‖ + D1p0.sobolevEmbeddingL hexp v x / ‖x - x₀‖
    rw [map_add, hx, Pi.add_apply, add_div]
  map_smul' c u := by
    let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c (D1p0.sobolevEmbeddingL hexp u)] with x hx
    change D1p0.sobolevEmbeddingL hexp (c • u) x / ‖x - x₀‖ =
      (c • fun y ↦ D1p0.sobolevEmbeddingL hexp u y / ‖y - x₀‖) x
    rw [map_smul, hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_assoc]

private theorem D1p0.norm_hardyₗ_le (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    ‖D1p0.hardyₗ x₀ hpstar hexp u‖ ≤
      (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖u‖ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hpn : p.toReal < finrank ℝ E := toReal_lt_finrank_of_inv_add_inv_eq_inv hpstar hexp
  have hC0 : 0 ≤ p.toReal / ((finrank ℝ E : ℝ) - p.toReal) :=
    div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)
  rw [D1p0.hardyₗ, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (norm_nonneg _)) ?_
  refine (D1p0.eLpNorm_sobolevEmbeddingL_div_norm_sub_le x₀ hpstar hexp u).trans_eq ?_
  rw [ENNReal.ofReal_mul hC0, ofReal_norm]

/-- **The bounded linear Hardy operator on `D^{1,p}_0(Ω, μ)`.** For `1 ≤ p` and `pstar ≠ ∞` with
`pstar⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹`, sending `u ∈ D^{1,p}_0(Ω, μ)` to the `Lᵖ(Ω, μ)` class of
`x ↦ sobolevEmbeddingL(u)(x) / ‖x - x₀‖` is a bounded linear operator of norm at most
`p / (finrank ℝ E - p)`. -/
def D1p0.hardyL (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    D1p0 mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  (D1p0.hardyₗ x₀ hpstar hexp).mkContinuous (p.toReal / ((finrank ℝ E : ℝ) - p.toReal))
    (D1p0.norm_hardyₗ_le x₀ hpstar hexp)

/-- Unfolding characterization of `D1p0.hardyL` via its `MemLp.toLp` image. -/
theorem D1p0.hardyL_def (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    D1p0.hardyL x₀ hpstar hexp u =
      (D1p0.memLp_sobolevEmbeddingL_div_norm_sub x₀ hpstar hexp u).toLp _ := by
  rw [D1p0.hardyL, LinearMap.mkContinuous_apply, D1p0.hardyₗ, LinearMap.coe_mk, AddHom.coe_mk]

/-- Almost everywhere on `Ω`, `D1p0.hardyL x₀ hpstar hexp u` evaluates to
`sobolevEmbeddingL(u)(x) / ‖x - x₀‖`. -/
theorem D1p0.hardyL_apply_ae (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    D1p0.hardyL x₀ hpstar hexp u =ᵐ[mu.restrict Omega]
      fun x ↦ D1p0.sobolevEmbeddingL hexp u x / ‖x - x₀‖ := by
  rw [D1p0.hardyL_def]
  exact (D1p0.memLp_sobolevEmbeddingL_div_norm_sub x₀ hpstar hexp u).coeFn_toLp

/-- Pointwise operator norm bound for `D1p0.hardyL`. -/
theorem D1p0.norm_hardyL_le (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    ‖D1p0.hardyL x₀ hpstar hexp u‖ ≤
      (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖u‖ := by
  rw [D1p0.hardyL, LinearMap.mkContinuous_apply]; exact D1p0.norm_hardyₗ_le x₀ hpstar hexp u

/-- **Operator norm bound for `D1p0.hardyL`.** The operator norm of `D1p0.hardyL` is at most
`p.toReal / (finrank ℝ E - p.toReal)`. -/
theorem D1p0.opNorm_hardyL_le (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    ‖D1p0.hardyL (mu := mu) (Omega := Omega) x₀ hpstar hexp‖ ≤
      p.toReal / ((finrank ℝ E : ℝ) - p.toReal) := by
  have hpn : p.toReal < finrank ℝ E := toReal_lt_finrank_of_inv_add_inv_eq_inv hpstar hexp
  rw [D1p0.hardyL]
  exact LinearMap.mkContinuous_norm_le _
    (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)) _

end D1p0Hardy

end SobolevHardy

end TauCeti
