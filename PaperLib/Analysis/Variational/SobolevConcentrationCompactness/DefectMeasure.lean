module

public import PaperLib.Analysis.Variational.SobolevConcentrationCompactness.Commutator

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Gradient Lower Semicontinuity, Brezis–Lieb Defect Measures, and Cutoff Reverse Hölder

This module provides the defect-measure machinery for Lions' Sobolev concentration-compactness
principle on `D^{1,p}_0`, under standard Lean axioms:

* `Variational.d1p0_grad_withDensity_univ_le`, `Variational.d1p0_integral_grad_withDensity`,
  `Variational.d1p0_val_withDensity_univ_le`, `Variational.d1p0_integral_val_withDensity`:
  total mass and compactly-supported integral identities for `|∇u|^p` and `|u|^{p⋆}` measures.
* `Variational.d1p0_withDensity_le_of_vague_tendsto`: weak lower semicontinuity of the gradient
  energy measure `|∇u_0|^p dx ≤ μ`.
* `Variational.d1p0_exists_defectMeasure`: Brezis–Lieb defect measure decomposition
  `ν = |u_0|^{p⋆} dx + ν_def` for `|u_k|^{p⋆} dx ⇀ ν`.
* `Variational.d1p0_reverseHolder_of_vague_null`: cutoff reverse Hölder inequality between the
  vague limits of a weakly null sequence in `D^{1,p}_0(E)`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped CompactlySupported ContDiff Convolution ENNReal Gradient NNReal Topology

public section

noncomputable section

namespace Variational

private lemma integrable_of_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] {ρ : Measure E} {f : E → F}
    (h : Integrable f (ρ.restrict (⊤ : Opens E))) : Integrable f ρ := by
  have htop : ρ.restrict (⊤ : Opens E) = ρ := by rw [Opens.coe_top, Measure.restrict_univ]
  exact (congrArg (fun ν ↦ Integrable f ν) htop).mp h

private lemma aestronglyMeasurable_of_restrict_top {E F : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [TopologicalSpace F] {ρ : Measure E} {f : E → F}
    (h : AEStronglyMeasurable f (ρ.restrict (⊤ : Opens E))) : AEStronglyMeasurable f ρ := by
  have htop : ρ.restrict (⊤ : Opens E) = ρ := by rw [Opens.coe_top, Measure.restrict_univ]
  exact (congrArg (fun ν ↦ AEStronglyMeasurable f ν) htop).mp h

private lemma integral_restrict_top_eq {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {ρ : Measure E} {f : E → ℝ} :
    ∫ x in (⊤ : Opens E), f x ∂ρ = ∫ x, f x ∂ρ := by
  have htop : ρ.restrict (⊤ : Opens E) = ρ := by rw [Opens.coe_top, Measure.restrict_univ]
  exact congrArg (fun ν ↦ ∫ x, f x ∂ν) htop

private lemma tendsto_of_strictMono_subseq {α : Type*} {f : ℕ → α} {l : Filter α}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ f (σ (ψ k))) atTop l) : Tendsto f atTop l := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨τ, -, hmono⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, -, hlim⟩ := h (ns ∘ τ) hmono
  exact ⟨τ ∘ ψ, hlim⟩

section DefectMeasure

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Total mass bound for the gradient energy measure `|∇u|^p dx` on `Ω`. -/
theorem d1p0_grad_withDensity_univ_le {ρ : Measure E} [IsFiniteMeasureOnCompacts ρ]
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : TauCeti.D1p0 ρ Ω p) {M : ℝ} (hM : ‖u‖ ≤ M) :
    (ρ.restrict Ω).withDensity (fun x ↦
      ENNReal.ofReal (‖(u : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal)) Set.univ ≤
      ENNReal.ofReal (M ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have h_int : Integrable (fun x ↦ ‖(u : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal) (ρ.restrict Ω) :=
    (Lp.memLp (u : Lp E p (ρ.restrict Ω))).integrable_norm_rpow hp0 hp_top
  have h1 := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (u : Lp E p (ρ.restrict Ω))
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    h1, Submodule.norm_coe]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hM hp_pos)

/-- Integral of `f ∈ C_c(E, ℝ)` against the gradient energy measure `|∇u|^p dx` on `Ω`. -/
theorem d1p0_integral_grad_withDensity {ρ : Measure E} [IsFiniteMeasureOnCompacts ρ]
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : TauCeti.D1p0 ρ Ω p) (f : C_c(E, ℝ)) :
    ∫ x, f x ∂((ρ.restrict Ω).withDensity fun x ↦
      ENNReal.ofReal (‖(u : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal)) =
      ∫ x in Ω, f x * ‖(u : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal ∂ρ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have h_int := (Lp.memLp (u : Lp E p (ρ.restrict Ω))).integrable_norm_rpow hp0 hp_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ h_int.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul, mul_comm]

/-- Total mass bound for the critical `L^{p⋆}` measure `|u|^{p⋆} dx` on `Ω`. -/
theorem d1p0_val_withDensity_univ_le {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Ω : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : TauCeti.D1p0 ρ Ω p) {K : ℝ}
    (hK : ‖TauCeti.D1p0.sobolevEmbeddingL hexp u‖ ≤ K) :
    (ρ.restrict Ω).withDensity (fun x ↦
      ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x| ^ pstar.toReal))
      Set.univ ≤ ENNReal.ofReal (K ^ pstar.toReal) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, hpstar0, -, -, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hpstar hexp
  have hq₀_pos : 0 < pstar.toReal := (zero_lt_one.trans_le hp_real).trans hp_lt_pstar_real
  have h_int : Integrable (fun x ↦
      |(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x| ^ pstar.toReal) (ρ.restrict Ω) := by
    have h := (Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u)).integrable_norm_rpow hpstar0 hpstar
    simpa only [Real.norm_eq_abs] using h
  have h1 : ∫ x in Ω, |(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x| ^ pstar.toReal ∂ρ =
      ‖TauCeti.D1p0.sobolevEmbeddingL hexp u‖ ^ pstar.toReal := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar
      (TauCeti.D1p0.sobolevEmbeddingL hexp u)
    simpa only [Real.norm_eq_abs] using h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), h1]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hK hq₀_pos.le)

/-- Integral of `f ∈ C_c(E, ℝ)` against the critical `L^{p⋆}` measure `|u|^{p⋆} dx` on `Ω`. -/
theorem d1p0_integral_val_withDensity {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Ω : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : TauCeti.D1p0 ρ Ω p) (f : C_c(E, ℝ)) :
    ∫ x, f x ∂((ρ.restrict Ω).withDensity fun x ↦
      ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x| ^ pstar.toReal)) =
      ∫ x in Ω, f x *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x| ^ pstar.toReal ∂ρ := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, hpstar0, -, -, -, -, -⟩ := sobolev_exp_props (E := E) hpstar hexp
  have h_int : Integrable (fun x ↦
      |(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x| ^ pstar.toReal) (ρ.restrict Ω) := by
    have h := (Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u)).integrable_norm_rpow hpstar0 hpstar
    simpa only [Real.norm_eq_abs] using h
  rw [integral_withDensity_eq_integral_toReal_smul₀ h_int.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _), smul_eq_mul, mul_comm]

private lemma norm_le_of_tendsto_toWeakSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {u : ℕ → X} {x : X} {L : ℝ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hlim : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 L)) : ‖x‖ ≤ L := by
  have hlsc : LowerSemicontinuous (fun w : WeakSpace ℝ X ↦ ‖(toWeakSpace ℝ X).symm w‖) :=
    QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      (convexOn_univ_norm (E := X)).quasiconvexOn continuous_norm.lowerSemicontinuous
  by_contra hlt
  push Not at hlt
  let c : ℝ := (L + ‖x‖) / 2
  have hc1 : L < c := by dsimp only [c]; linarith
  have hc2 : c < ‖(toWeakSpace ℝ X).symm (toWeakSpace ℝ X x)‖ := by
    rw [LinearEquiv.symm_apply_apply]; dsimp only [c]; linarith
  have h1 : ∀ᶠ k in atTop, c < ‖u k‖ := by
    filter_upwards [hweak.eventually (hlsc _ c hc2)] with k hk
    simpa only [LinearEquiv.symm_apply_apply] using hk
  have h2 : ∀ᶠ k in atTop, ‖u k‖ < c := hlim.eventually (Iio_mem_nhds hc1)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  linarith

omit [FiniteDimensional ℝ E] in
private lemma exists_weightedLpCLM {ρ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : E → ℝ) (hw_cont : Continuous w) {M : ℝ} (hM0 : 0 ≤ M) (hwM : ∀ x, |w x| ≤ M) :
    ∃ W : Lp E p (ρ.restrict (⊤ : Opens E)) →L[ℝ] Lp E p (ρ.restrict (⊤ : Opens E)),
      (∀ g, ‖W g‖ ≤ M * ‖g‖) ∧
      ∀ g, (W g : E → E) =ᵐ[ρ] fun x ↦ w x • g x := by
  let hmem (g : Lp E p (ρ.restrict (⊤ : Opens E))) :
      MemLp (fun x ↦ w x • g x) p (ρ.restrict (⊤ : Opens E)) :=
    ((Lp.memLp g).norm.const_mul M).mono'
      (hw_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hwM x) (norm_nonneg _))
  let f : Lp E p (ρ.restrict (⊤ : Opens E)) →ₗ[ℝ] Lp E p (ρ.restrict (⊤ : Opens E)) :=
    { toFun := fun g ↦ (hmem g).toLp _
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
        simp only [Pi.add_apply] at hx ⊢
        rw [hx, smul_add]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        simp only [Pi.smul_apply] at hx ⊢
        rw [hx, smul_comm] }
  let W := f.mkContinuous M fun g ↦ by
    change ‖(hmem g).toLp _‖ ≤ M * ‖g‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have h1 : eLpNorm (fun x ↦ w x • g x) p (ρ.restrict (⊤ : Opens E)) ≤
        ENNReal.ofReal M * eLpNorm (g : E → E) p (ρ.restrict (⊤ : Opens E)) := by
      calc eLpNorm (fun x ↦ w x • g x) p (ρ.restrict (⊤ : Opens E))
          ≤ eLpNorm (M • fun x ↦ g x) p (ρ.restrict (⊤ : Opens E)) :=
            eLpNorm_mono_ae (hmem g).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
              rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
                Real.norm_of_nonneg hM0]
              exact mul_le_mul_of_nonneg_right (hwM x) (norm_nonneg _))
        _ = ENNReal.ofReal M * eLpNorm (g : E → E) p (ρ.restrict (⊤ : Opens E)) := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at h2
  refine ⟨W, fun g ↦ (W.le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (f.mkContinuous_norm_le hM0 _) (norm_nonneg g)), fun g ↦ ?_⟩
  change ((hmem g).toLp _ : E → E) =ᵐ[ρ] fun x ↦ w x • g x
  exact (MemLp.coeFn_toLp (hmem g)).filter_mono
    (ae_mono (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ])))

/-- **Weak lower semicontinuity of gradient energy measures**: if `u_k ⇀ u₀` weakly in
`D^{1,p}_0(E)` and `|∇u_k|^p dx ⇀ μ` vaguely, then `|∇u₀|^p dx ≤ μ`. -/
theorem d1p0_withDensity_le_of_vague_tendsto {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {u : ℕ → TauCeti.D1p0 ρ ⊤ p} {u₀ : TauCeti.D1p0 ρ ⊤ p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) u₀)))
    {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
      ‖(u k : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ) atTop (𝓝 (∫ x, f x ∂μ))) :
    ρ.withDensity (fun x ↦ ENNReal.ofReal (‖(u₀ : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^
      p.toReal)) ≤ μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine MeasureTheory.withDensity_le_of_integral_le_compactlySupported ?_ ?_ fun f hf ↦ ?_
  · exact Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  · exact integrable_of_restrict_top
      ((Lp.memLp (u₀ : Lp E p (ρ.restrict (⊤ : Opens E)))).integrable_norm_rpow hp0 hp_top)
  · let w : E → ℝ := fun x ↦ (f x) ^ (1 / p.toReal)
    have hw_cont : Continuous w :=
      (Real.continuous_rpow_const (by positivity)).comp f.continuous
    let M : ℝ := ‖f.toBoundedContinuousFunction‖ ^ (1 / p.toReal)
    have hM0 : 0 ≤ M := Real.rpow_nonneg (norm_nonneg _) _
    have hwM : ∀ x, |w x| ≤ M := fun x ↦ by
      have hwx : 0 ≤ w x := Real.rpow_nonneg (hf x) (1 / p.toReal)
      rw [abs_of_nonneg hwx]
      exact Real.rpow_le_rpow (hf x)
        (by
          have hle_b := BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x
          simpa [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
            Real.norm_eq_abs, abs_of_nonneg (hf x)] using hle_b) (by positivity)
    obtain ⟨W, -, hW_ae⟩ := exists_weightedLpCLM (ρ := ρ) (p := p) w hw_cont hM0 hwM
    let T : TauCeti.D1p0 ρ ⊤ p →L[ℝ] Lp E p (ρ.restrict (⊤ : Opens E)) :=
      W.comp (TauCeti.D1p0 ρ ⊤ p).subtypeL
    have hT_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E p (ρ.restrict (⊤ : Opens E))) (T (u k)))
        atTop (𝓝 (toWeakSpace ℝ (Lp E p (ρ.restrict (⊤ : Opens E))) (T u₀))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
      intro ℓ
      simpa using hweak (ℓ.comp T)
    have hT_norm (v : TauCeti.D1p0 ρ ⊤ p) :
        ‖T v‖ ^ p.toReal =
          ∫ x, f x * ‖(v : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ := by
      have h1 := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (T v)
      have h2 : ∫ x, ‖T v x‖ ^ p.toReal ∂ρ =
          ∫ x, f x * ‖(v : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ := by
        refine integral_congr_ae ((hW_ae (v : Lp E p (ρ.restrict (⊤ : Opens E)))).mono
          fun x hx ↦ ?_)
        change ‖W (v : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal = _
        rw [hx, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hf x) _),
          Real.mul_rpow (Real.rpow_nonneg (hf x) _) (norm_nonneg _),
          ← Real.rpow_mul (hf x), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have h1' : ∫ x, ‖T v x‖ ^ p.toReal ∂ρ = ‖T v‖ ^ p.toReal :=
        (integral_restrict_top_eq (ρ := ρ) (f := fun x ↦ ‖T v x‖ ^ p.toReal)).symm.trans h1
      exact h1'.symm.trans h2
    have hnorm_lim : Tendsto (fun k ↦ ‖T (u k)‖) atTop (𝓝 ((∫ x, f x ∂μ) ^ (1 / p.toReal))) := by
      have hp_lim : Tendsto (fun k ↦ (‖T (u k)‖ ^ p.toReal) ^ (1 / p.toReal))
          atTop (𝓝 ((∫ x, f x ∂μ) ^ (1 / p.toReal))) :=
        ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp
          ((hμ f).congr fun k ↦ (hT_norm (u k)).symm)
      refine hp_lim.congr fun k ↦ ?_
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hle := norm_le_of_tendsto_toWeakSpace hT_weak hnorm_lim
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hle hp_pos.le
    have hint_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg fun x ↦ hf x
    rw [← Real.rpow_mul hint_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    rwa [← hT_norm u₀]

/-- **Brezis–Lieb defect measure decomposition**: if `u_k ⇀ u₀` weakly in `D^{1,p}_0(E)` and
`|u_k|^{p⋆} dx ⇀ ν` vaguely, then `ν = |u₀|^{p⋆} dx + ν_def` with `|u_k - u₀|^{p⋆} dx ⇀ ν_def`. -/
theorem d1p0_exists_defectMeasure {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : ℕ → TauCeti.D1p0 ρ ⊤ p} {u₀ : TauCeti.D1p0 ρ ⊤ p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) u₀)))
    {ν : Measure E} [IsFiniteMeasure ν]
    (hν : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν))) :
    ∃ ν_def : Measure E, IsFiniteMeasure ν_def ∧
      ν = ρ.withDensity (fun x ↦
        ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal)) +
        ν_def ∧
      ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k - u₀) : E → ℝ) x| ^ pstar.toReal ∂ρ)
        atTop (𝓝 (∫ x, f x ∂ν_def)) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, hpstar0, -, -, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hpstar hexp
  have hq_pos : 0 < pstar.toReal := (zero_lt_one.trans_le hp_real).trans hp_lt_pstar_real
  obtain ⟨M, hM⟩ :=
    (hweak.isBounded_range_of_toWeakSpace).subset_closedBall (0 : TauCeti.D1p0 ρ ⊤ p)
  have hu_norm : ∀ k, ‖u k‖ ≤ M := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hM (Set.mem_range_self k)
  let C₀ : ℝ := SNormLESNormFDerivOfEqConst ℝ ρ p.toReal
  have hu_int (k : ℕ) : Integrable (fun x ↦
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal) ρ := by
    have h := integrable_of_restrict_top
      ((Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp (u k))).integrable_norm_rpow hpstar0 hpstar)
    simpa only [Real.norm_eq_abs] using h
  have hu₀_int : Integrable (fun x ↦
      |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal) ρ := by
    have h := integrable_of_restrict_top
      ((Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u₀)).integrable_norm_rpow hpstar0 hpstar)
    simpa only [Real.norm_eq_abs] using h
  have hbound : ∀ k, ∫ x,
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ ≤
      (C₀ * M) ^ pstar.toReal := fun k ↦ by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar
      (TauCeti.D1p0.sobolevEmbeddingL hexp (u k))
    have h1' : ∫ x, |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ =
        ‖TauCeti.D1p0.sobolevEmbeddingL hexp (u k)‖ ^ pstar.toReal := by
      have h2 := integral_restrict_top_eq (ρ := ρ)
        (f := fun x ↦ ‖(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x‖ ^ pstar.toReal)
      simpa only [Real.norm_eq_abs] using h2.symm.trans h1
    rw [h1']
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq_pos.le
    exact (TauCeti.D1p0.norm_sobolevEmbeddingL_le hpstar hexp (u k)).trans
      (mul_le_mul_of_nonneg_left (hu_norm k) (by positivity))
  have hsub_tend (f : C_c(E, ℝ)) : Tendsto (fun k ↦ ∫ x, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k - u₀) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν -
        ∫ x, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal ∂ρ)) := by
    refine tendsto_of_strictMono_subseq fun σ hσ ↦ ?_
    have hweak_σ : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (u (σ k)))
        atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) u₀)) :=
      hweak.comp hσ.tendsto_atTop
    obtain ⟨ψ, hψ, hae⟩ := d1p0_top_exists_subseq_tendsto_ae hpstar hexp hweak_σ
    have hBL := brezisLieb_tendsto_integral_mul_sub_rpow (μ := ρ) hq_pos
      (fun k ↦ aestronglyMeasurable_of_restrict_top
        (Lp.aestronglyMeasurable (TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))))))
      (aestronglyMeasurable_of_restrict_top
        (Lp.aestronglyMeasurable (TauCeti.D1p0.sobolevEmbeddingL hexp u₀)))
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hu_int (σ (ψ k)))
      (by simpa only [Real.norm_eq_abs] using hu₀_int)
      ⟨(C₀ * M) ^ pstar.toReal, fun k ↦ by
        simpa only [Real.norm_eq_abs] using hbound (σ (ψ k))⟩
      hae (w := (f : E → ℝ))
      (f.continuous.aestronglyMeasurable : AEStronglyMeasurable (f : E → ℝ) ρ)
      ⟨‖f.toBoundedContinuousFunction‖, fun x ↦ by
        have hle_b := BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x
        simpa [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
          Real.norm_eq_abs] using hle_b⟩
    have hν_sub : Tendsto (fun k ↦ ∫ x, f x *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x| ^ pstar.toReal ∂ρ)
        atTop (𝓝 (∫ x, f x ∂ν)) :=
      (hν f).comp (hσ.comp hψ).tendsto_atTop
    have hdiff_lim := hν_sub.sub hBL
    have hdiff_eq : (fun k ↦ ∫ x, f x *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k)) - u₀) : E → ℝ) x| ^ pstar.toReal ∂ρ) =
        fun k ↦ ∫ x, f x *
          ‖(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x‖ ^ pstar.toReal ∂ρ -
          (∫ x, f x *
            ‖(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x‖ ^ pstar.toReal ∂ρ -
            ∫ x, f x * ‖(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x -
              (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x‖ ^ pstar.toReal ∂ρ) := by
      funext k
      have h_ae : (TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k)) - u₀) : E → ℝ) =ᵐ[ρ]
          fun x ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x -
            (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x := by
        rw [map_sub]
        have h := Lp.coeFn_sub (TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))))
          (TauCeti.D1p0.sobolevEmbeddingL hexp u₀)
        exact h.filter_mono (ae_mono (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ])))
      have h_int : ∫ x, f x *
          |(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k)) - u₀) : E → ℝ) x| ^ pstar.toReal ∂ρ =
          ∫ x, f x * ‖(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x -
            (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x‖ ^ pstar.toReal ∂ρ :=
        integral_congr_ae (h_ae.mono fun x hx ↦ by
          dsimp only; rw [hx]; dsimp only; rw [Real.norm_eq_abs])
      rw [h_int]; ring
    refine ⟨ψ, hψ, ?_⟩
    simpa only [Function.comp_def, hdiff_eq, Real.norm_eq_abs] using hdiff_lim
  have hlsc : ∀ f : C_c(E, ℝ), (∀ x, 0 ≤ f x) →
      ∫ x, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal ∂ρ ≤
        ∫ x, f x ∂ν := fun f hf ↦ by
    have hge := ge_of_tendsto' (hsub_tend f) fun k ↦
      integral_nonneg fun x ↦ mul_nonneg (hf x) (Real.rpow_nonneg (abs_nonneg _) _)
    linarith
  obtain ⟨ν_def, hfin, hdecomp, -, -, hcc⟩ :=
    MeasureTheory.exists_defectMeasure_of_integral_le_compactlySupported
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hu₀_int hlsc
  refine ⟨ν_def, hfin, hdecomp, fun f ↦ ?_⟩
  have heq : ∫ x, f x ∂ν_def = ∫ x, f x ∂ν -
      ∫ x, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal ∂ρ := by
    linarith [hcc.2 f]
  rw [heq]
  exact hsub_tend f

/-- **Reverse Hölder inequality for compactly supported cutoffs on vague null sequences**:
if `v_k ⇀ 0` weakly in `D^{1,p}_0(E)`, `|∇v_k|^p dx ⇀ μ₁`, and `|v_k|^{p⋆} dx ⇀ ν_def`, then
`(∫ φ^{p⋆} dν_def)^{1/p⋆} ≤ C (∫ φ^p dμ₁)^{1/p}` for all `0 ≤ φ ∈ C_c(E, ℝ)`. -/
theorem d1p0_reverseHolder_of_vague_null {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {C : ℝ} (hC : 0 ≤ C)
    (hSob : ∀ u' : TauCeti.D1p0 ρ ⊤ p, ‖TauCeti.D1p0.sobolevEmbeddingL hexp u'‖ ≤ C * ‖u'‖)
    {v : ℕ → TauCeti.D1p0 ρ ⊤ p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (v k)) atTop (𝓝 0))
    {μ₁ ν_def : Measure E} [IsFiniteMeasure μ₁] [IsFiniteMeasure ν_def]
    (hμ : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
      ‖(v k : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ) atTop (𝓝 (∫ x, f x ∂μ₁)))
    (hν : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν_def))) :
    ∀ φ : C_c(E, ℝ), (∀ x, 0 ≤ φ x) →
      (∫ x, |φ x| ^ pstar.toReal ∂ν_def) ^ (1 / pstar.toReal) ≤
        C * (∫ x, |φ x| ^ p.toReal ∂μ₁) ^ (1 / p.toReal) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, -, -, -, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hpstar hexp
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have hq₀_pos : 0 < pstar.toReal := hp₀_pos.trans hp_lt_pstar_real
  have hsmooth : ∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, |ψ x| ^ pstar.toReal ∂ν_def) ^ (1 / pstar.toReal) ≤
        C * (∫ x, |ψ x| ^ p.toReal ∂μ₁) ^ (1 / p.toReal) := by
    intro ψ hψ hψ_cpt
    let g_pstar : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ |ψ x| ^ pstar.toReal,
        (Real.continuous_rpow_const hq₀_pos.le).comp hψ.continuous.abs⟩,
        HasCompactSupport.comp_left (f := ψ) (g := fun t : ℝ ↦ |t| ^ pstar.toReal) hψ_cpt
          (by simp [Real.zero_rpow hq₀_pos.ne'])⟩
    let g_p : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ |ψ x| ^ p.toReal,
        (Real.continuous_rpow_const hp₀_pos.le).comp hψ.continuous.abs⟩,
        HasCompactSupport.comp_left (f := ψ) (g := fun t : ℝ ↦ |t| ^ p.toReal) hψ_cpt
          (by simp [Real.zero_rpow hp₀_pos.ne'])⟩
    have hLHS : Tendsto (fun k ↦ (∫ x, |ψ x| ^ pstar.toReal *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ pstar.toReal ∂ρ) ^
        (1 / pstar.toReal))
        atTop (𝓝 ((∫ x, |ψ x| ^ pstar.toReal ∂ν_def) ^ (1 / pstar.toReal))) :=
      ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp (hν g_pstar)
    have hRHS1 : Tendsto (fun k ↦ (∫ x, |ψ x| ^ p.toReal *
        ‖(v k : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ) ^ (1 / p.toReal))
        atTop (𝓝 ((∫ x, |ψ x| ^ p.toReal ∂μ₁) ^ (1 / p.toReal))) :=
      ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp (hμ g_p)
    have hRHS2 : Tendsto (fun k ↦ (eLpNorm (fun x ↦
        (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x • ∇ ψ x) p ρ).toReal)
        atTop (𝓝 0) := by
      have htop : ρ.restrict (⊤ : Opens E) = ρ := by rw [Opens.coe_top, Measure.restrict_univ]
      simpa only [htop] using
        d1p0_commutator_eLpNorm_toReal_tendsto_zero hpstar hexp hweak hψ hψ_cpt
    have hRHS : Tendsto (fun k ↦ C * ((∫ x, |ψ x| ^ p.toReal *
        ‖(v k : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ) ^ (1 / p.toReal) +
        (eLpNorm (fun x ↦
          (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x • ∇ ψ x) p ρ).toReal))
        atTop (𝓝 (C * (∫ x, |ψ x| ^ p.toReal ∂μ₁) ^ (1 / p.toReal))) := by
      simpa only [add_zero] using tendsto_const_nhds.mul (hRHS1.add hRHS2)
    exact le_of_tendsto_of_tendsto' hLHS hRHS fun k ↦
      d1p0_cutoff_sobolev_integral_le hpstar hexp hC hSob hψ hψ_cpt (v k)
  intro φ hφ
  let b : ℕ → ContDiffBump (0 : E) := fun n ↦ ContDiffBump.shrinking (c := (0 : E)) one_pos n
  let σ : ℕ → E → ℝ := fun n ↦
    (b n).normed ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ρ] (φ : E → ℝ)
  have hσ_nn (n : ℕ) (x : E) : 0 ≤ σ n x := by
    rw [show σ n x = ∫ t, (b n).normed ρ t * φ (x - t) ∂ρ from
      MeasureTheory.convolution_def (ContinuousLinearMap.lsmul ℝ ℝ) (μ := ρ)]
    exact integral_nonneg fun t ↦ mul_nonneg ((b n).nonneg_normed t) (hφ (x - t))
  have hσ_smooth (n : ℕ) : ContDiff ℝ ∞ (σ n) :=
    (b n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (b n).contDiff_normed
      (φ.continuous.locallyIntegrable : LocallyIntegrable (φ : E → ℝ) ρ)
  have hσ_cpt (n : ℕ) : HasCompactSupport (σ n) :=
    (b n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.hasCompactSupport : HasCompactSupport (φ : E → ℝ))
  have hσ_unif : TendstoUniformly σ (φ : E → ℝ) atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous)
  let Mφ : ℝ := ‖φ.toBoundedContinuousFunction‖
  have hMφ : ∀ n x, σ n x ≤ Mφ := fun n x ↦ by
    refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      (ContDiffBump.norm_normed_convolution_le (ContDiffBump.shrinking (c := (0 : E)) one_pos n)
        (fun y ↦ ?_) x))
    have hle_b := BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction y
    simpa [Mφ, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply] using hle_b
  have h_int_lim {γ : Measure E} [IsFiniteMeasure γ] {r : ℝ} (hr : 0 < r) :
      Tendsto (fun n ↦ ∫ x, σ n x ^ r ∂γ) atTop (𝓝 (∫ x, φ x ^ r ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mφ ^ r)
      (fun n ↦ ((Real.continuous_rpow_const hr.le).comp
        (hσ_smooth n).continuous).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hσ_nn n x) _)]
        exact Real.rpow_le_rpow (hσ_nn n x) (hMφ n x) hr.le)
      (Eventually.of_forall fun x ↦
        ((Real.continuous_rpow_const hr.le).continuousAt.tendsto).comp (hσ_unif.tendsto_at x))
  have hLHS : Tendsto (fun n ↦ (∫ x, σ n x ^ pstar.toReal ∂ν_def) ^ (1 / pstar.toReal))
      atTop (𝓝 ((∫ x, φ x ^ pstar.toReal ∂ν_def) ^ (1 / pstar.toReal))) :=
    ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp
      (h_int_lim hq₀_pos)
  have hRHS : Tendsto (fun n ↦ C * (∫ x, σ n x ^ p.toReal ∂μ₁) ^ (1 / p.toReal))
      atTop (𝓝 (C * (∫ x, φ x ^ p.toReal ∂μ₁) ^ (1 / p.toReal))) :=
    tendsto_const_nhds.mul
      (((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp
        (h_int_lim hp₀_pos))
  have hconc : (∫ x, φ x ^ pstar.toReal ∂ν_def) ^ (1 / pstar.toReal) ≤
      C * (∫ x, φ x ^ p.toReal ∂μ₁) ^ (1 / p.toReal) :=
    le_of_tendsto_of_tendsto' hLHS hRHS fun n ↦ by
      simpa only [abs_of_nonneg (hσ_nn n _)] using hsmooth (σ n) (hσ_smooth n) (hσ_cpt n)
  simpa only [abs_of_nonneg (hφ _)] using hconc

end DefectMeasure

end Variational
