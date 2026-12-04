/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.BorelComposition
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.NormalTransform

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# Spectral Theorem for Unbounded Normal Operators

This module establishes Rudin'''s spectral theorem for unbounded normal operators on complex
Hilbert spaces: existence of the canonical spectral projection-valued measure on `N.spectrum`,
representation `∫ z dP_N(z) = N`, uniqueness among spectral measures on `N.spectrum`, and the
bounded-commutant characterization.

## Main declarations

* `LinearPMap.IsNormal.complexSpectralPVM`,
  `LinearPMap.IsNormal.complexSpectralPVM_borelCalculus_id`,
  `LinearPMap.IsNormal.complexSpectralPVM_proj_compl_spectrum`: complex spectral measure
  supported on `N.spectrum`.
* `LinearPMap.IsNormal.spectralPVM`, `LinearPMap.IsNormal.spectralPVM_borelCalculus_val`,
  `LinearPMap.IsNormal.eq_spectralPVM_of_borelCalculus`,
  `LinearPMap.IsNormal.forall_commute_spectralPVM_proj_iff`: existence, representation,
  uniqueness, and bounded commutant of the spectral PVM on `N.spectrum`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace TauCeti.ProjValMeasure

section PrivateBorelHelpers

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tendsto_proj_cut_apply (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) (w : H) :
    Tendsto (fun n : ℕ ↦ P.proj {x : X | ‖φ x‖ ≤ (n : ℝ)}
      (measurableSet_le hφ.norm measurable_const) w) atTop (𝓝 w) := by
  have hlim := P.tendsto_integral_apply_filter_of_dominated_convergence
    (F := fun n : ℕ ↦ BoundedBorelFunction.indicator {x : X | ‖φ x‖ ≤ (n : ℝ)}
      (measurableSet_le hφ.norm measurable_const) 1)
    (f := 1) (M := 1)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : ‖φ x‖ ≤ (n : ℝ) <;> simp [hx])
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <|
      eventually_atTop.mpr ⟨Nat.ceil ‖φ x‖, fun n hn ↦ by
        have hx : ‖φ x‖ ≤ (n : ℝ) := (Nat.le_ceil ‖φ x‖).trans (by exact_mod_cast hn)
        simp [hx]⟩) w
  simpa only [P.integral_indicator, map_one, one_apply_eq_self] using hlim

private lemma proj_borelCalculus_eq_integral_of_bound (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) {E : Set X} (hE : MeasurableSet E) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ E, ‖φ x‖ ≤ M) (u : (P.borelCalculus φ hφ).domain) :
    P.proj E hE (P.borelCalculus φ hφ u) =
      P.integral (BoundedBorelFunction.ofFunction (E.indicator φ) (hφ.indicator hE)
        ⟨M, hM, fun x ↦ by
          by_cases hx : x ∈ E
          · rw [indicator_of_mem hx]; exact hbound x hx
          · rw [indicator_of_notMem hx, norm_zero]; exact hM⟩) (u : H) := by
  set fE : BoundedBorelFunction X :=
    BoundedBorelFunction.ofFunction (E.indicator φ) (hφ.indicator hE)
      ⟨M, hM, fun x ↦ by
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx]; exact hbound x hx
        · rw [indicator_of_notMem hx, norm_zero]; exact hM⟩
  have hinter : (P.borelCalculus φ hφ).Intertwines (P.borelCalculus φ hφ) (P.proj E hE) :=
    P.intertwines_borelCalculus_of_forall_commute_proj
      (fun s hs ↦ P.proj_mul_comm E s hE hs) hφ
  refine ext_inner_left ℂ fun g ↦ ?_
  have happ := hinter.apply_eq u
  have hinner := P.inner_borelCalculus_eq_integral hφ g ⟨P.proj E hE (u : H), hinter.mem_domain u⟩
  have hlhs : ⟪g, P.proj E hE (P.borelCalculus φ hφ u)⟫_ℂ =
      ∫ᵛ (x : X), φ x ∂[ContinuousLinearMap.mul ℝ ℂ;
        P.polarizedComplexMeasure g (P.proj E hE (u : H))] := by
    rw [happ]; exact hinner
  rw [hlhs, ← P.integral_indicator hE, P.polarizedComplexMeasure_integral_right _ g (u : H),
    VectorMeasure.integral_withDensity_mul ((BoundedBorelFunction.indicator E hE 1).integrable _)]
  have hfun : (fun x ↦ φ x * BoundedBorelFunction.indicator E hE 1 x) = ⇑fE := by
    funext x
    simp only [fE, BoundedBorelFunction.ofFunction_apply, BoundedBorelFunction.indicator_apply]
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hfun, P.integral_polarizedComplexMeasure_eq_inner_integral]

private lemma mem_borelCalculus_domain_of_proj_bound (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) {E : Set X} (hE : MeasurableSet E) {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ x ∈ E, ‖φ x‖ ≤ M) (u : H) :
    P.proj E hE u ∈ (P.borelCalculus φ hφ).domain := by
  rw [mem_borelCalculus_domain_iff]
  have hdiag : P.diag (P.proj E hE u) = (P.diag u).restrict E := by
    refine Measure.ext fun s hs ↦ ?_
    rw [← P.enorm_sq_proj_apply s hs, ← mul_apply_eq_comp, P.proj_inter s E hs hE,
      P.enorm_sq_proj_apply, Measure.restrict_apply hs]
  rw [hdiag]
  refine Integrable.mono' (integrable_const (M ^ 2))
    (hφ.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hE] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) 2

private lemma borelCalculus_const_sub_eq (P : ProjValMeasure X H) (lam : ℂ) {φ : X → ℂ}
    (hφ : Measurable φ) :
    P.borelCalculus (fun x ↦ lam - φ x) (measurable_const.sub hφ) =
      (((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
        P.borelCalculus φ hφ := by
  have hψ : Measurable (fun x ↦ lam - φ x) := measurable_const.sub hφ
  have hdom : (P.borelCalculus (fun x ↦ lam - φ x) hψ).domain =
      ((((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
        P.borelCalculus φ hφ).domain := by
    ext u
    rw [mem_borelCalculus_domain_iff]
    change Integrable (fun x ↦ ‖lam - φ x‖ ^ 2) (P.diag u) ↔
      u ∈ (⊤ : Submodule ℂ H) ∧ u ∈ (P.borelCalculus φ hφ).domain
    rw [mem_borelCalculus_domain_iff]
    simp only [Submodule.mem_top, true_and]
    constructor
    · intro hint
      refine Integrable.mono' ((integrable_const (2 * ‖lam‖ ^ 2)).add (hint.const_mul 2))
        (hφ.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖φ x‖ ≤ ‖lam‖ + ‖lam - φ x‖ := by
        simpa [sub_sub_cancel] using norm_sub_le lam (lam - φ x)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖lam‖ - ‖lam - φ x‖)]
    · intro hint
      refine Integrable.mono' ((integrable_const (2 * ‖lam‖ ^ 2)).add (hint.const_mul 2))
        (hψ.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri := norm_sub_le lam (φ x)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖lam‖ - ‖φ x‖)]
  refine LinearPMap.ext hdom fun u hu1 hu2 ↦ ?_
  have ht1 := P.tendsto_proj_cut_apply hφ (P.borelCalculus (fun x ↦ lam - φ x) hψ ⟨u, hu1⟩)
  have ht2 := P.tendsto_proj_cut_apply hφ
    (((((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
      P.borelCalculus φ hφ) ⟨u, hu2⟩)
  have heq :
      (fun n : ℕ ↦ P.proj {x : X | ‖φ x‖ ≤ (n : ℝ)}
        (measurableSet_le hφ.norm measurable_const)
        (P.borelCalculus (fun x ↦ lam - φ x) hψ ⟨u, hu1⟩)) =
      fun n : ℕ ↦ P.proj {x : X | ‖φ x‖ ≤ (n : ℝ)}
        (measurableSet_le hφ.norm measurable_const)
        (((((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
          P.borelCalculus φ hφ) ⟨u, hu2⟩) := by
    funext n
    set E := {x : X | ‖φ x‖ ≤ (n : ℝ)}
    have hE : MeasurableSet E := measurableSet_le hφ.norm measurable_const
    rw [P.proj_borelCalculus_eq_integral_of_bound hψ hE (by positivity : (0 : ℝ) ≤ ‖lam‖ + n)
      (fun _ hx ↦ (norm_sub_le lam (φ _)).trans (add_le_add_right hx ‖lam‖))]
    have hsub_val : ((((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
        P.borelCalculus φ hφ) ⟨u, hu2⟩ = lam • u - P.borelCalculus φ hφ ⟨u, hu2.2⟩ := rfl
    rw [hsub_val, map_sub, map_smul,
      P.proj_borelCalculus_eq_integral_of_bound hφ hE (Nat.cast_nonneg n) (fun _ hx ↦ hx),
      ← P.integral_indicator hE, ← smul_apply, ← _root_.map_smul,
      ← sub_apply, ← _root_.map_sub]
    refine DFunLike.congr_fun (congrArg P.integral ?_) u
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

end PrivateBorelHelpers

end TauCeti.ProjValMeasure

namespace LinearPMap

section NormalSpectralTheorem

open TauCeti (BoundedBorelFunction ProjValMeasure)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pushforward commutes with the unbounded measurable Borel functional calculus:
`(P.map κ hκ).borelCalculus φ hφ = P.borelCalculus (φ ∘ κ) (hφ.comp hκ)`. -/
private lemma borelCalculus_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProjValMeasure X H) {κ : X → Y} (hκ : Measurable κ) {φ : Y → ℂ} (hφ : Measurable φ) :
    (P.map κ hκ).borelCalculus φ hφ = P.borelCalculus (φ ∘ κ) (hφ.comp hκ) := by
  have hdom : ((P.map κ hκ).borelCalculus φ hφ).domain =
      (P.borelCalculus (φ ∘ κ) (hφ.comp hκ)).domain := by
    ext ξ
    rw [ProjValMeasure.mem_borelCalculus_domain_iff_lintegral_lt_top,
      ProjValMeasure.mem_borelCalculus_domain_iff_lintegral_lt_top, ProjValMeasure.map_diag,
      lintegral_map (hφ.eNorm.pow_const 2) hκ]
    rfl
  refine LinearPMap.ext hdom fun ξ hξ1 hξ2 ↦ ?_
  have ht1 := (P.map κ hκ).tendsto_proj_cut_apply hφ ((P.map κ hκ).borelCalculus φ hφ ⟨ξ, hξ1⟩)
  have ht2 := (P.map κ hκ).tendsto_proj_cut_apply hφ
    (P.borelCalculus (φ ∘ κ) (hφ.comp hκ) ⟨ξ, hξ2⟩)
  have heq :
      (fun n : ℕ ↦ (P.map κ hκ).proj {y : Y | ‖φ y‖ ≤ (n : ℝ)}
        (measurableSet_le hφ.norm measurable_const)
        ((P.map κ hκ).borelCalculus φ hφ ⟨ξ, hξ1⟩)) =
      fun n : ℕ ↦ (P.map κ hκ).proj {y : Y | ‖φ y‖ ≤ (n : ℝ)}
        (measurableSet_le hφ.norm measurable_const)
        (P.borelCalculus (φ ∘ κ) (hφ.comp hκ) ⟨ξ, hξ2⟩) := by
    funext n
    set E : Set Y := {y : Y | ‖φ y‖ ≤ (n : ℝ)}
    have hE : MeasurableSet E := measurableSet_le hφ.norm measurable_const
    rw [(P.map κ hκ).proj_borelCalculus_eq_integral_of_bound hφ hE (Nat.cast_nonneg n)
        (fun _ hy ↦ hy),
      ProjValMeasure.map_proj,
      P.proj_borelCalculus_eq_integral_of_bound (hφ.comp hκ) (hκ hE) (Nat.cast_nonneg n)
        (fun _ hx ↦ hx),
      ProjValMeasure.integral_map]
    refine DFunLike.congr_fun (congrArg P.integral ?_) ξ
    ext x
    by_cases hx : κ x ∈ E <;> simp [hx]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Unbounded Borel functional calculus respects PVM-almost-everywhere equality of measurable
symbols. -/
private lemma borelCalculus_congr_ae {X : Type*} [MeasurableSpace X]
    (P : ProjValMeasure X H) {φ ψ : X → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hae : φ =ᶠ[P.ae] ψ) :
    P.borelCalculus φ hφ = P.borelCalculus ψ hψ := by
  have hdom : (P.borelCalculus φ hφ).domain = (P.borelCalculus ψ hψ).domain := by
    ext ξ
    rw [ProjValMeasure.mem_borelCalculus_domain_iff, ProjValMeasure.mem_borelCalculus_domain_iff]
    exact integrable_congr ((P.ae_diag_of_ae ξ hae).mono fun x hx ↦ by dsimp only; rw [hx])
  refine LinearPMap.ext hdom fun ξ hξ1 hξ2 ↦ ?_
  let prodCut (n : ℕ) : Set X := {x : X | ‖φ x‖ ≤ (n : ℝ) ∧ ‖ψ x‖ ≤ (n : ℝ)}
  have hprodCut_meas (n : ℕ) : MeasurableSet (prodCut n) :=
    (measurableSet_le hφ.norm measurable_const).inter (measurableSet_le hψ.norm measurable_const)
  have hdiff : P.borelCalculus φ hφ ⟨ξ, hξ1⟩ - P.borelCalculus ψ hψ ⟨ξ, hξ2⟩ = 0 := by
    have hstrong (w : H) :
        Tendsto (fun n : ℕ ↦ P.proj (prodCut n) (hprodCut_meas n) w) atTop (𝓝 w) := by
      have hlim := P.tendsto_integral_apply_filter_of_dominated_convergence
        (F := fun n ↦ BoundedBorelFunction.indicator (prodCut n) (hprodCut_meas n) 1)
        (f := 1) (M := 1)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ prodCut n <;> simp [hx])
        (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
          filter_upwards [Filter.eventually_ge_atTop (max (Nat.ceil ‖φ x‖) (Nat.ceil ‖ψ x‖))]
            with n (hn : max (Nat.ceil ‖φ x‖) (Nat.ceil ‖ψ x‖) ≤ n)
          have hn1 : ‖φ x‖ ≤ (n : ℝ) :=
            (Nat.le_ceil ‖φ x‖).trans (by exact_mod_cast (le_max_left _ _).trans hn)
          have hn2 : ‖ψ x‖ ≤ (n : ℝ) :=
            (Nat.le_ceil ‖ψ x‖).trans (by exact_mod_cast (le_max_right _ _).trans hn)
          have hx : x ∈ prodCut n := ⟨hn1, hn2⟩
          simp [hx]) w
      simpa only [ProjValMeasure.integral_indicator, map_one, one_apply_eq_self] using hlim
    have ht := hstrong (P.borelCalculus φ hφ ⟨ξ, hξ1⟩ - P.borelCalculus ψ hψ ⟨ξ, hξ2⟩)
    have hzero_seq :
        (fun n : ℕ ↦ P.proj (prodCut n) (hprodCut_meas n)
          (P.borelCalculus φ hφ ⟨ξ, hξ1⟩ - P.borelCalculus ψ hψ ⟨ξ, hξ2⟩)) =
        fun _ ↦ (0 : H) := by
      funext n
      set E := prodCut n
      have hE : MeasurableSet E := hprodCut_meas n
      rw [_root_.map_sub,
        P.proj_borelCalculus_eq_integral_of_bound hφ hE (Nat.cast_nonneg n) (fun _ hx ↦ hx.1),
        P.proj_borelCalculus_eq_integral_of_bound hψ hE (Nat.cast_nonneg n) (fun _ hx ↦ hx.2)]
      have hint_eq := P.integral_congr_ae (f := BoundedBorelFunction.ofFunction (E.indicator φ)
          (hφ.indicator hE) ⟨n, Nat.cast_nonneg n, fun x ↦ by
            by_cases hx : x ∈ E
            · rw [indicator_of_mem hx]; exact hx.1
            · rw [indicator_of_notMem hx, norm_zero]; exact Nat.cast_nonneg n⟩)
        (g := BoundedBorelFunction.ofFunction (E.indicator ψ)
          (hψ.indicator hE) ⟨n, Nat.cast_nonneg n, fun x ↦ by
            by_cases hx : x ∈ E
            · rw [indicator_of_mem hx]; exact hx.2
            · rw [indicator_of_notMem hx, norm_zero]; exact Nat.cast_nonneg n⟩)
        (hae.mono fun x hx ↦ by by_cases hxE : x ∈ E <;> simp [hxE, hx])
      rw [hint_eq, sub_self]
    rw [hzero_seq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact sub_eq_zero.mp hdiff

/-- Forward radial map `κ(w) = w / √(1 - ‖w‖²)` on `{‖w‖ < 1}` (extended by `0` outside). -/
private def diskToComplex (w : ℂ) : ℂ :=
  if ‖w‖ < 1 then w / (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) else 0

/-- Inverse radial map `θ(z) = z / √(1 + ‖z‖²)` mapping `ℂ` into `{‖w‖ < 1}`. -/
private def complexToDisk (z : ℂ) : ℂ :=
  z / (Real.sqrt (1 + ‖z‖ ^ 2) : ℂ)

private lemma measurable_diskToComplex : Measurable diskToComplex := by
  refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) ?_ measurable_const
  exact measurable_id.div (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_norm.pow_const 2))))

private lemma continuous_complexToDisk : Continuous complexToDisk := by
  refine continuous_id.div (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2)))) fun z ↦ ?_
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))

private lemma norm_complexToDisk_lt_one (z : ℂ) : ‖complexToDisk z‖ < 1 := by
  have hpos : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [complexToDisk, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_lt_one hpos]
  refine (sq_lt_sq₀ (norm_nonneg z) hpos.le).mp ?_
  rw [Real.sq_sqrt (by positivity)]
  linarith

private lemma diskToComplex_complexToDisk (z : ℂ) : diskToComplex (complexToDisk z) = z := by
  have hlt := norm_complexToDisk_lt_one z
  simp only [diskToComplex, hlt, ↓reduceIte]
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hsq : 1 - ‖complexToDisk z‖ ^ 2 = (1 + ‖z‖ ^ 2)⁻¹ := by
    rw [complexToDisk, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring
  rw [hsq, Real.sqrt_inv, complexToDisk]
  have hs_ne : (Real.sqrt (1 + ‖z‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  rw [Complex.ofReal_inv, div_inv_eq_mul, div_mul_cancel₀ _ hs_ne]

private lemma diskToComplex_mul_sqrt_of_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    diskToComplex w * (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) = w := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  simp only [diskToComplex, hw, ↓reduceIte]
  exact div_mul_cancel₀ w (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos))

private lemma one_add_norm_sq_diskToComplex_mul_of_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    (1 + ‖diskToComplex w‖ ^ 2) * (1 - ‖w‖ ^ 2) = 1 := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  simp only [diskToComplex, hw, ↓reduceIte]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

/-- **Complex spectral projection-valued measure `P_{N, ℂ}`** of an unbounded normal operator
`N : H →ₗ.[ℂ] H`, obtained by pushing forward the spectral measure of Rudin's bounded normal
transform `Z_N = N (1 + N† N)⁻¹/²` along `w ↦ w / √(1 - ‖w‖²)`. -/
def IsNormal.complexSpectralPVM {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) : ProjValMeasure ℂ H :=
  have := hN.isStarNormal_boundedTransform
  (hN.boundedTransform).spectralPVM.map
    (fun w : _root_.spectrum ℂ (hN.boundedTransform) ↦ diskToComplex (w : ℂ))
    (measurable_diskToComplex.comp measurable_subtype_coe)

private lemma Z_ae_norm_lt_one {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    have := hN.isStarNormal_boundedTransform
    ∀ᶠ w : _root_.spectrum ℂ (hN.boundedTransform) in
      (hN.boundedTransform).spectralPVM.ae, ‖(w : ℂ)‖ < 1 := by
  let Z := hN.boundedTransform
  have : IsStarNormal Z := hN.isStarNormal_boundedTransform
  have h_ne_one : ∀ᶠ w : _root_.spectrum ℂ Z in Z.spectralPVM.ae, ‖(w : ℂ)‖ ≠ 1 :=
    (Z.spectralPVM.proj_eq_zero_iff_compl_mem_ae
      {w : _root_.spectrum ℂ Z | ‖(w : ℂ)‖ = 1}
      (isClosed_eq continuous_subtype_val.norm continuous_const).measurableSet).mp
      (hN.boundedTransform_spectralPVM_sphere_zero)
  filter_upwards [h_ne_one] with w hw
  have hle : ‖(w : ℂ)‖ ≤ 1 := by
    by_cases hnt : Nontrivial H
    · exact (spectrum.norm_le_norm_of_mem w.2).trans (hN.norm_boundedTransform_le_one)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exfalso
      obtain ⟨_, hspec⟩ := w
      rw [spectrum.of_subsingleton (R := ℂ) Z] at hspec
      exact hspec
  exact lt_of_le_of_ne hle hw

/-- **Complex spectral representation** (Rudin, Theorem 13.33):
integrating `id : ℂ → ℂ` against `hN.complexSpectralPVM` recovers `N` identically. -/
theorem IsNormal.complexSpectralPVM_borelCalculus_id {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    hN.complexSpectralPVM.borelCalculus (_root_.id : ℂ → ℂ) measurable_id = N := by
  let Z := hN.boundedTransform
  have : IsStarNormal Z := hN.isStarNormal_boundedTransform
  let PZ := Z.spectralPVM
  let κ : _root_.spectrum ℂ Z → ℂ := fun w ↦ diskToComplex (w : ℂ)
  have hκ : Measurable κ := measurable_diskToComplex.comp measurable_subtype_coe
  change (PZ.map κ hκ).borelCalculus (_root_.id : ℂ → ℂ) measurable_id = N
  rw [borelCalculus_map PZ hκ measurable_id]
  set N' : H →ₗ.[ℂ] H := PZ.borelCalculus κ hκ
  -- Express `B_N` and `G_N` as bounded Borel integrals against `PZ`.
  let idC : C(_root_.spectrum ℂ Z, ℂ) := (ContinuousMap.id ℂ).restrict (_root_.spectrum ℂ Z)
  let bC : C(_root_.spectrum ℂ Z, ℂ) := 1 - star idC * idC
  have hB_eq : hN.resolventFactor = PZ.integral (BoundedBorelFunction.ofContinuousMap bC) := by
    rw [Z.integral_spectralPVM, Z.borelCalculus_ofContinuousMap]
    change hN.resolventFactor = cfcHom ‹_› (1 - star idC * idC)
    rw [_root_.map_sub (cfcHom ‹_›), map_one, map_mul, map_star, cfcHom_id,
      ContinuousLinearMap.star_eq_adjoint]
    have h_id := hN.boundedTransform_star_mul_self_add_resolventFactor
    rw [ContinuousLinearMap.star_eq_adjoint] at h_id
    exact eq_sub_of_add_eq' h_id
  have hbC_val (w : _root_.spectrum ℂ Z) : bC w = ((1 - ‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [bC, idC, ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.mul_apply,
      ContinuousMap.star_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
      RCLike.star_def, mul_comm (conj (w : ℂ)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_sub, Complex.ofReal_one]
  let gC : C(_root_.spectrum ℂ Z, ℂ) :=
    ⟨fun w ↦ (Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) : ℂ),
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_subtype_val.norm.pow 2)))⟩
  have hG_eq : hN.sqrtResolventFactor = PZ.integral (BoundedBorelFunction.ofContinuousMap gC) := by
    let G' : H →L[ℂ] H := PZ.integral (BoundedBorelFunction.ofContinuousMap gC)
    have hg_sq : gC * gC = bC := by
      ext w
      have hle : ‖(w : ℂ)‖ ≤ 1 := by
        by_cases hnt : Nontrivial H
        · exact (spectrum.norm_le_norm_of_mem w.2).trans (hN.norm_boundedTransform_le_one)
        · rw [not_nontrivial_iff_subsingleton] at hnt
          exfalso
          obtain ⟨_, hspec⟩ := w
          rw [spectrum.of_subsingleton (R := ℂ) Z] at hspec
          exact hspec
      have hnn : 0 ≤ 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
      simp only [ContinuousMap.mul_apply, gC, ContinuousMap.coe_mk, hbC_val, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hnn]
    have hG'_sq : G' * G' = hN.resolventFactor := by
      rw [hB_eq, ← map_mul, ← map_mul BoundedBorelFunction.ofContinuousMap, hg_sq]
    have hG'_nn : 0 ≤ G' := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive]
      have hsa : IsSelfAdjoint G' := by
        change star G' = G'
        rw [← map_star]
        congr 1; ext w; simp [gC]
      refine ⟨hsa.isSymmetric, fun ξ ↦ ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      have hsym := hsa.isSymmetric ξ ξ
      change ⟪G' ξ, ξ⟫_ℂ = ⟪ξ, G' ξ⟫_ℂ at hsym
      rw [hsym, ← PZ.integral_diag_eq_inner_integral]
      rw [← integral_re ((BoundedBorelFunction.ofContinuousMap gC).integrable (PZ.diag ξ))]
      exact integral_nonneg fun w ↦ by
        simp only [BoundedBorelFunction.ofContinuousMap_apply, gC, ContinuousMap.coe_mk]
        exact Real.sqrt_nonneg _
    have hsqrt1 : CFC.sqrt hN.resolventFactor = G' :=
      (CFC.sqrt_eq_iff hN.resolventFactor G' hN.resolventFactor_nonneg hG'_nn).mpr hG'_sq
    have hsqrt2 : CFC.sqrt hN.resolventFactor = hN.sqrtResolventFactor :=
      (CFC.sqrt_eq_iff hN.resolventFactor hN.sqrtResolventFactor
        hN.resolventFactor_nonneg hN.sqrtResolventFactor_nonneg).mpr
        hN.sqrtResolventFactor_mul_self
    exact (hsqrt1.symm.trans hsqrt2).symm
  have hdom_eq (f : _root_.spectrum ℂ Z → ℂ) (hf : Measurable f) :
      PZ.borelCalculusDomain f = (PZ.borelCalculus f hf).domain := by
    ext x
    rw [ProjValMeasure.mem_borelCalculus_domain_iff, ProjValMeasure.mem_borelCalculusDomain_iff]
  -- Show `N' ∘ G_N = Z` on `⊤`, so `N' (G_N y) = Z y = N (G_N y)` for all `y : H`.
  let gSym : BoundedBorelFunction (_root_.spectrum ℂ Z) := BoundedBorelFunction.ofContinuousMap gC
  have hN'_G :
      PaperLib.LinearPMap.pcomp N' (PZ.borelCalculus gSym gSym.measurable) =
        (Z : H →ₗ[ℂ] H).toPMap ⊤ := by
    have hprod_ae : (κ * ⇑gSym) =ᶠ[PZ.ae] ⇑(BoundedBorelFunction.ofContinuousMap idC) := by
      filter_upwards [Z_ae_norm_lt_one hN] with w hw
      simp only [Pi.mul_apply, κ, gSym, gC, idC, BoundedBorelFunction.ofContinuousMap_apply,
        ContinuousMap.coe_mk, ContinuousMap.restrict_apply, ContinuousMap.id_apply]
      exact diskToComplex_mul_sqrt_of_lt_one hw
    have hprod_op : PZ.borelCalculus (κ * ⇑gSym) (hκ.mul gSym.measurable) =
        (Z : H →ₗ[ℂ] H).toPMap ⊤ := by
      rw [borelCalculus_congr_ae PZ (hκ.mul gSym.measurable)
        (BoundedBorelFunction.ofContinuousMap idC).measurable hprod_ae,
        PZ.borelCalculus_ofBoundedBorel, Z.integral_spectralPVM, Z.borelCalculus_restrict_id]
    have hd1 : PZ.borelCalculusDomain ⇑gSym = ⊤ :=
      (hdom_eq ⇑gSym gSym.measurable).trans
        (LinearPMap.ext_iff.mp (PZ.borelCalculus_ofBoundedBorel gSym)).1
    have hd2 : PZ.borelCalculusDomain (κ * ⇑gSym) = ⊤ :=
      (hdom_eq _ (hκ.mul gSym.measurable)).trans (LinearPMap.ext_iff.mp hprod_op).1
    have hdom_top :
        (PaperLib.LinearPMap.pcomp N' (PZ.borelCalculus gSym gSym.measurable)).domain = ⊤ := by
      rw [PZ.pcomp_borelCalculus_domain hκ gSym.measurable, hd1, hd2, top_inf_eq]
    rw [(PZ.pcomp_borelCalculus_eq_iff hκ gSym.measurable).mpr
      (hdom_top.trans hd2.symm), hprod_op]
  -- Show `(1 + N'† N')⁻¹ = B_N`, so `(N'† N').domain = range B_N = (N† N).domain`.
  let φ1 : _root_.spectrum ℂ Z → ℂ := fun w ↦ ((1 + ‖κ w‖ ^ 2 : ℝ) : ℂ)
  have hφ1 : Measurable φ1 :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.add (hκ.norm.pow_const 2))
  let bSym : BoundedBorelFunction (_root_.spectrum ℂ Z) := BoundedBorelFunction.ofContinuousMap bC
  have hφ1_b_ae : (φ1 * ⇑bSym) =ᶠ[PZ.ae] (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [Z_ae_norm_lt_one hN] with w hw
    simp only [Pi.mul_apply, φ1, κ, bSym, BoundedBorelFunction.ofContinuousMap_apply, hbC_val,
      ← Complex.ofReal_mul]
    exact_mod_cast one_add_norm_sq_diskToComplex_mul_of_lt_one hw
  have hb_φ1_ae : (⇑bSym * φ1) =ᶠ[PZ.ae] (fun _ ↦ (1 : ℂ)) := by
    rw [mul_comm]; exact hφ1_b_ae
  have hN'_ac_eq : (ContinuousLinearMap.id ℂ H : H →ₗ[ℂ] H).toPMap ⊤ + N'.adjointComp =
      PZ.borelCalculus φ1 hφ1 := by
    rw [adjointComp_eq_pcomp, PZ.adjoint_pcomp_borelCalculus hκ]
    have hsub := PZ.borelCalculus_const_sub_eq (-1 : ℂ)
      (Complex.continuous_ofReal.measurable.comp (hκ.norm.pow_const 2))
    have hneg_eq : PZ.borelCalculus φ1 hφ1 =
        -PZ.borelCalculus (fun w ↦ (-1 : ℂ) - ((‖κ w‖ ^ 2 : ℝ) : ℂ))
          (measurable_const.sub
            (Complex.continuous_ofReal.measurable.comp (hκ.norm.pow_const 2))) := by
      have hneg_m : Measurable fun w ↦ (-1 : ℂ) - ((‖κ w‖ ^ 2 : ℝ) : ℂ) :=
        measurable_const.sub (Complex.continuous_ofReal.measurable.comp (hκ.norm.pow_const 2))
      have hdom : (PZ.borelCalculus φ1 hφ1).domain =
          (-PZ.borelCalculus (fun w ↦ (-1 : ℂ) - ((‖κ w‖ ^ 2 : ℝ) : ℂ)) hneg_m).domain := by
        ext u
        rw [ProjValMeasure.mem_borelCalculus_domain_iff]
        change Integrable (fun w ↦ ‖φ1 w‖ ^ 2) (PZ.diag u) ↔
          u ∈ (PZ.borelCalculus (fun w ↦ (-1 : ℂ) - ((‖κ w‖ ^ 2 : ℝ) : ℂ)) hneg_m).domain
        rw [ProjValMeasure.mem_borelCalculus_domain_iff]
        refine integrable_congr (Eventually.of_forall fun w ↦ ?_)
        have hneg_pt : (-1 : ℂ) - ((‖κ w‖ ^ 2 : ℝ) : ℂ) = -φ1 w := by
          simp [φ1]; ring
        have hn : ‖-φ1 w‖ = ‖φ1 w‖ := norm_neg _
        dsimp only
        rw [hneg_pt, hn]
      refine LinearPMap.ext hdom fun u hu1 hu2 ↦ ?_
      refine ext_inner_left ℂ fun ψ ↦ ?_
      change ⟪ψ, PZ.borelCalculus φ1 hφ1 ⟨u, hu1⟩⟫_ℂ =
        ⟪ψ, -PZ.borelCalculus (fun w ↦ (-1 : ℂ) - ((‖κ w‖ ^ 2 : ℝ) : ℂ)) _ ⟨u, hu2⟩⟫_ℂ
      rw [inner_neg_right, PZ.inner_borelCalculus_eq_integral hφ1 ψ ⟨u, hu1⟩,
        PZ.inner_borelCalculus_eq_integral _ ψ ⟨u, hu2⟩, ← VectorMeasure.integral_neg]
      congr 1; funext w; simp [φ1]; ring
    have hsub' : PZ.borelCalculus (fun w ↦ (-1 : ℂ) - ((‖κ w‖ ^ 2 : ℝ) : ℂ))
        (measurable_const.sub
          (Complex.continuous_ofReal.measurable.comp (hκ.norm.pow_const 2))) =
        ((-1 : ℂ) • ContinuousLinearMap.id ℂ H : H →L[ℂ] H).toLinearMap.toPMap ⊤ -
          PZ.borelCalculus (fun w ↦ ((‖κ w‖ ^ 2 : ℝ) : ℂ))
            (Complex.continuous_ofReal.measurable.comp (hκ.norm.pow_const 2)) :=
      hsub
    rw [hneg_eq, hsub']
    ext u hu1 hu2
    · change (u ∈ ⊤ ∧ u ∈ _) ↔ (u ∈ ⊤ ∧ u ∈ _)
      rfl
    · have h1 : ((ContinuousLinearMap.id ℂ H : H →ₗ[ℂ] H).toPMap ⊤ +
          PZ.borelCalculus (fun w ↦ ((‖κ w‖ ^ 2 : ℝ) : ℂ)) _) ⟨u, hu1⟩ =
          u + PZ.borelCalculus (fun w ↦ ((‖κ w‖ ^ 2 : ℝ) : ℂ)) _ ⟨u, hu1.2⟩ := rfl
      have h2 : (-(((((-1 : ℂ) • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
          PZ.borelCalculus (fun w ↦ ((‖κ w‖ ^ 2 : ℝ) : ℂ)) _)) ⟨u, hu2⟩ =
          -((-1 : ℂ) • u - PZ.borelCalculus (fun w ↦ ((‖κ w‖ ^ 2 : ℝ) : ℂ)) _ ⟨u, hu2.2⟩) := rfl
      rw [h1, h2]; module
  -- Now show `N'.adjointComp.domain = range B_N = N.adjointComp.domain`.
  have hcore_dom_eq : N'.adjointComp.domain = N.adjointComp.domain := by
    rw [← hN.range_resolventFactor]
    have h1_op : PZ.borelCalculus (φ1 * ⇑bSym) (hφ1.mul bSym.measurable) =
        (ContinuousLinearMap.id ℂ H : H →ₗ[ℂ] H).toPMap ⊤ := by
      rw [borelCalculus_congr_ae PZ (hφ1.mul bSym.measurable)
        (1 : BoundedBorelFunction (_root_.spectrum ℂ Z)).measurable hφ1_b_ae,
        PZ.borelCalculus_ofBoundedBorel, map_one]
      rfl
    have hcomp_B :
        PaperLib.LinearPMap.pcomp (PZ.borelCalculus φ1 hφ1)
          (PZ.borelCalculus bSym bSym.measurable) =
        (ContinuousLinearMap.id ℂ H : H →ₗ[ℂ] H).toPMap ⊤ := by
      have hd1 : PZ.borelCalculusDomain ⇑bSym = ⊤ :=
        (hdom_eq ⇑bSym bSym.measurable).trans
          (LinearPMap.ext_iff.mp (PZ.borelCalculus_ofBoundedBorel bSym)).1
      have hd2 : PZ.borelCalculusDomain (φ1 * ⇑bSym) = ⊤ :=
        (hdom_eq _ (hφ1.mul bSym.measurable)).trans (LinearPMap.ext_iff.mp h1_op).1
      have hdom_top : (PaperLib.LinearPMap.pcomp (PZ.borelCalculus φ1 hφ1)
          (PZ.borelCalculus bSym bSym.measurable)).domain = ⊤ := by
        rw [PZ.pcomp_borelCalculus_domain hφ1 bSym.measurable, hd1, hd2, top_inf_eq]
      rw [(PZ.pcomp_borelCalculus_eq_iff hφ1 bSym.measurable).mpr (hdom_top.trans hd2.symm), h1_op]
    have hleft_B :
        PaperLib.LinearPMap.pcomp (PZ.borelCalculus bSym bSym.measurable)
          (PZ.borelCalculus φ1 hφ1) ≤
        (ContinuousLinearMap.id ℂ H : H →ₗ[ℂ] H).toPMap ⊤ := by
      refine (PZ.pcomp_borelCalculus_le bSym.measurable hφ1).trans (le_of_eq ?_)
      rw [borelCalculus_congr_ae PZ (bSym.measurable.mul hφ1)
        (1 : BoundedBorelFunction (_root_.spectrum ℂ Z)).measurable hb_φ1_ae,
        PZ.borelCalculus_ofBoundedBorel, map_one]
      rfl
    have hb_pmap : PZ.borelCalculus bSym bSym.measurable =
        (hN.resolventFactor : H →ₗ[ℂ] H).toPMap ⊤ :=
      (PZ.borelCalculus_ofBoundedBorel bSym).trans (by rw [hB_eq])
    ext x
    constructor
    · intro hx
      have hx_φ1 : x ∈ (PZ.borelCalculus φ1 hφ1).domain := by
        rw [← hN'_ac_eq]; exact ⟨Submodule.mem_top, hx⟩
      have hx_b : PZ.borelCalculus φ1 hφ1 ⟨x, hx_φ1⟩ ∈
          (PZ.borelCalculus bSym bSym.measurable).domain := by
        rw [hb_pmap]; trivial
      have hx_p : x ∈ (PaperLib.LinearPMap.pcomp (PZ.borelCalculus bSym bSym.measurable)
          (PZ.borelCalculus φ1 hφ1)).domain :=
        PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨hx_φ1, hx_b⟩
      have hval := hleft_B.2 (x := ⟨x, hx_p⟩) (y := ⟨x, Submodule.mem_top⟩) rfl
      rw [PaperLib.LinearPMap.pcomp_apply_mk hx_φ1 hx_b] at hval
      have hb_val :
          PZ.borelCalculus bSym bSym.measurable ⟨PZ.borelCalculus φ1 hφ1 ⟨x, hx_φ1⟩, hx_b⟩ =
          hN.resolventFactor (PZ.borelCalculus φ1 hφ1 ⟨x, hx_φ1⟩) :=
        (LinearPMap.ext_iff.mp hb_pmap).2 (x := PZ.borelCalculus φ1 hφ1 ⟨x, hx_φ1⟩)
          (hf := hx_b) (hg := Submodule.mem_top)
      rw [hb_val] at hval
      exact ⟨PZ.borelCalculus φ1 hφ1 ⟨x, hx_φ1⟩, hval⟩
    · rintro ⟨y, rfl⟩
      have hy_top : y ∈ (PaperLib.LinearPMap.pcomp (PZ.borelCalculus φ1 hφ1)
          (PZ.borelCalculus bSym bSym.measurable)).domain := by
        rw [hcomp_B]; trivial
      obtain ⟨hy1, hy2⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hy_top
      have hy_eq : PZ.borelCalculus bSym bSym.measurable ⟨y, hy1⟩ = hN.resolventFactor y :=
        (LinearPMap.ext_iff.mp hb_pmap).2 (x := y) (hf := hy1) (hg := Submodule.mem_top)
      rw [hy_eq, ← hN'_ac_eq] at hy2
      exact hy2.2
  -- Show `N'` and `N` agree on their common core `D_0 := N.adjointComp.domain`!
  have hg_pmap : PZ.borelCalculus gSym gSym.measurable =
      (hN.sqrtResolventFactor : H →ₗ[ℂ] H).toPMap ⊤ :=
    (PZ.borelCalculus_ofBoundedBorel gSym).trans (by rw [hG_eq])
  have hN'_apply_G (u : H) :
      ∃ hu : hN.sqrtResolventFactor u ∈ N'.domain, N' ⟨hN.sqrtResolventFactor u, hu⟩ = Z u := by
    have hu_top :
        u ∈ (PaperLib.LinearPMap.pcomp N' (PZ.borelCalculus gSym gSym.measurable)).domain := by
      rw [hN'_G]; trivial
    obtain ⟨hu1, hu2⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hu_top
    have hu_eq : PZ.borelCalculus gSym gSym.measurable ⟨u, hu1⟩ = hN.sqrtResolventFactor u :=
      (LinearPMap.ext_iff.mp hg_pmap).2 (x := u) (hf := hu1) (hg := Submodule.mem_top)
    refine ⟨hu_eq ▸ hu2, ?_⟩
    have hval := (LinearPMap.ext_iff.mp hN'_G).2 (x := u) (hf := hu_top) (hg := Submodule.mem_top)
    rw [PaperLib.LinearPMap.pcomp_apply_mk hu1 hu2] at hval
    exact (congrArg N' (Subtype.ext hu_eq.symm)).trans hval
  have hdomRestrict_eq : N'.domRestrict N'.adjointComp.domain =
      N.domRestrict N.adjointComp.domain := by
    have hdom_r : (N'.domRestrict N'.adjointComp.domain).domain =
        (N.domRestrict N.adjointComp.domain).domain := by
      rw [domRestrict_domain, domRestrict_domain,
        inf_eq_left.mpr N'.adjointComp_domain_le, inf_eq_left.mpr N.adjointComp_domain_le,
        hcore_dom_eq]
    refine LinearPMap.ext hdom_r fun x hx1 hx2 ↦ ?_
    have hx_range : x ∈ LinearMap.range (hN.resolventFactor : H →ₗ[ℂ] H) := by
      rw [hN.range_resolventFactor]; exact hx2.1
    obtain ⟨z, rfl⟩ := hx_range
    have hGG : hN.resolventFactor z = hN.sqrtResolventFactor (hN.sqrtResolventFactor z) := by
      have hmul := congrArg (fun T : H →L[ℂ] H ↦ T z) (hN.sqrtResolventFactor_mul_self)
      rw [mul_apply_eq_comp] at hmul
      exact hmul.symm
    obtain ⟨h1, hv1⟩ := hN'_apply_G (hN.sqrtResolventFactor z)
    have h2 : hN.sqrtResolventFactor (hN.sqrtResolventFactor z) ∈ N.domain :=
      hN.sqrtResolventFactor_mem_domain _
    have hv2 : N ⟨hN.sqrtResolventFactor (hN.sqrtResolventFactor z), h2⟩ =
        Z (hN.sqrtResolventFactor z) :=
      (hN.boundedTransform_apply _).symm
    change N' ⟨hN.resolventFactor z, hx1.2⟩ = N ⟨hN.resolventFactor z, hx2.2⟩
    have he1 : N' ⟨hN.resolventFactor z, hx1.2⟩ =
        N' ⟨hN.sqrtResolventFactor (hN.sqrtResolventFactor z), h1⟩ :=
      congrArg N' (Subtype.ext hGG)
    have he2 : N ⟨hN.resolventFactor z, hx2.2⟩ =
        N ⟨hN.sqrtResolventFactor (hN.sqrtResolventFactor z), h2⟩ :=
      congrArg N (Subtype.ext hGG)
    rw [he1, he2, hv1, hv2]
  have hcore_N' := hasCore_adjointComp_domain (PZ.isClosed_borelCalculus hκ)
    (PZ.dense_borelCalculus_domain hκ)
  have hcore_N := hasCore_adjointComp_domain hN.isClosed hN.dense_domain
  have hN'_cl : N' = (N'.domRestrict N'.adjointComp.domain).closure := hcore_N'.closure_eq.symm
  have hN_cl : N = (N.domRestrict N.adjointComp.domain).closure := hcore_N.closure_eq.symm
  exact hN'_cl.trans ((congrArg LinearPMap.closure hdomRestrict_eq).trans hN_cl.symm)

private lemma measurableSet_spectrum_complex (N : H →ₗ.[ℂ] H) : MeasurableSet N.spectrum := by
  have heq : N.spectrum = N.resolventSetᶜ := by
    ext z; simp only [mem_spectrum_iff, mem_compl_iff]
  rw [heq]
  exact N.isOpen_resolventSet.isClosed_compl.measurableSet

/-- Measurability of `(N.spectrum)ᶜ` for any unbounded operator `N`. -/
lemma measurableSet_compl_spectrum_complex (N : H →ₗ.[ℂ] H) :
    MeasurableSet (N.spectrum)ᶜ :=
  (measurableSet_spectrum_complex N).compl

/-- **Spectral support of `P_{N, ℂ}`** (Rudin, Theorem 13.33):
`hN.complexSpectralPVM` assigns zero projection to `N.resolventSet = (N.spectrum)ᶜ`. -/
theorem IsNormal.complexSpectralPVM_proj_compl_spectrum {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    hN.complexSpectralPVM.proj (N.spectrum)ᶜ (measurableSet_compl_spectrum_complex N) = 0 := by
  set P := hN.complexSpectralPVM
  have hid := hN.complexSpectralPVM_borelCalculus_id
  -- Every `lam ∈ N.resolventSet` has a small ball `Metric.ball lam ε` on which `P` vanishes.
  have hlocal : ∀ lam ∈ N.resolventSet, ∃ ε > 0,
      P.proj (Metric.ball lam ε) Metric.isOpen_ball.measurableSet = 0 := by
    intro lam hlam
    let R := N.resolvent lam
    let ε : ℝ := (2 * (1 + ‖R‖))⁻¹
    have hε : 0 < ε := by positivity
    have hεR : ε * ‖R‖ < 1 := by
      simp only [ε]
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith [norm_nonneg R]
    refine ⟨ε, hε, ?_⟩
    set U := Metric.ball lam ε
    have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
    ext ξ
    simp only [_root_.zero_apply]
    set η : H := P.proj U hU ξ
    have hPη : P.proj U hU η = η := P.proj_apply_proj U hU ξ
    have hη_dom_P : η ∈ (P.borelCalculus (_root_.id : ℂ → ℂ) measurable_id).domain := by
      rw [← hPη]
      exact P.mem_borelCalculus_domain_of_proj_bound measurable_id hU
        (by positivity : 0 ≤ ‖lam‖ + ε)
        (fun z hz ↦ by
          have hd : ‖z - lam‖ < ε := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
          calc ‖z‖ ≤ ‖lam‖ + ‖z - lam‖ := by simpa using norm_add_le lam (z - lam)
            _ ≤ ‖lam‖ + ε := by linarith) η
    have hη_dom : η ∈ N.domain := hid ▸ hη_dom_P
    have hshift : P.borelCalculus (fun z : ℂ ↦ lam - z)
        (measurable_const.sub measurable_id) =
        (((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
          P.borelCalculus (_root_.id : ℂ → ℂ) measurable_id :=
      P.borelCalculus_const_sub_eq lam measurable_id
    have hη_shift : η ∈ (P.borelCalculus (fun z : ℂ ↦ lam - z)
        (measurable_const.sub measurable_id)).domain := by
      rw [hshift]; exact ⟨Submodule.mem_top, hη_dom_P⟩
    have hshift_val : P.borelCalculus (fun z : ℂ ↦ lam - z)
        (measurable_const.sub measurable_id) ⟨η, hη_shift⟩ = lam • η - N ⟨η, hη_dom⟩ := by
      have hv := (LinearPMap.ext_iff.mp hshift).2 (x := η) (hf := hη_shift)
        (hg := ⟨Submodule.mem_top, hη_dom_P⟩)
      have hN_eq : P.borelCalculus (_root_.id : ℂ → ℂ) measurable_id ⟨η, hη_dom_P⟩ =
          N ⟨η, hη_dom⟩ :=
        (LinearPMap.ext_iff.mp hid).2 (x := η) (hf := hη_dom_P) (hg := hη_dom)
      exact hv.trans (by
        change lam • η - P.borelCalculus (_root_.id : ℂ → ℂ) measurable_id ⟨η, hη_dom_P⟩ = _
        rw [hN_eq])
    have hdiag_η : P.diag η = (P.diag η).restrict U := by
      conv_lhs => rw [← hPη]
      refine Measure.ext fun s hs ↦ ?_
      rw [← P.enorm_sq_proj_apply s hs, ← mul_apply_eq_comp, P.proj_inter s U hs hU,
        P.enorm_sq_proj_apply, Measure.restrict_apply hs]
    have hnorm_shift : ‖lam • η - N ⟨η, hη_dom⟩‖ ≤ ε * ‖η‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [← hshift_val, P.norm_sq_borelCalculus_apply, hdiag_η]
      have hle : ∫ z, ‖lam - z‖ ^ 2 ∂((P.diag η).restrict U) ≤
          ∫ _ : ℂ, ε ^ 2 ∂((P.diag η).restrict U) := by
        refine integral_mono_ae ?_ (integrable_const (ε ^ 2)) ?_
        · rw [← hdiag_η, ← ProjValMeasure.mem_borelCalculus_domain_iff]
          exact hη_shift
        · filter_upwards [ae_restrict_mem hU] with z hz
          have hd : ‖lam - z‖ < ε := by
            simpa [U, Metric.mem_ball, dist_comm, dist_eq_norm] using hz
          exact pow_le_pow_left₀ (norm_nonneg _) hd.le 2
      rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ] at hle
      have hU_le : (P.diag η U).toReal ≤ ‖η‖ ^ 2 := by
        rw [← P.diag_real_univ η, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ U))
      calc ∫ z, ‖lam - z‖ ^ 2 ∂((P.diag η).restrict U)
          ≤ (P.diag η U).toReal * ε ^ 2 := hle
        _ ≤ ‖η‖ ^ 2 * ε ^ 2 := by gcongr
        _ = (ε * ‖η‖) ^ 2 := by ring
    have hη_bound : ‖η‖ ≤ (ε * ‖R‖) * ‖η‖ := by
      have hleft := resolvent_smul_sub_apply hlam ⟨η, hη_dom⟩
      calc ‖η‖ = ‖R (lam • η - N ⟨η, hη_dom⟩)‖ := by rw [hleft]
        _ ≤ ‖R‖ * ‖lam • η - N ⟨η, hη_dom⟩‖ := R.le_opNorm _
        _ ≤ ‖R‖ * (ε * ‖η‖) := by gcongr
        _ = (ε * ‖R‖) * ‖η‖ := by ring
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg η])
  -- Cover open `N.resolventSet = (N.spectrum)ᶜ` in second-countable `ℂ` by countably many balls.
  have hcompl : (N.spectrum)ᶜ = N.resolventSet := by
    ext z; rw [mem_compl_iff, mem_spectrum_iff, not_not]
  have hlocal_in : ∀ lam ∈ N.resolventSet, ∃ r > 0,
      Metric.ball lam r ⊆ N.resolventSet ∧
        P.proj (Metric.ball lam r) Metric.isOpen_ball.measurableSet = 0 := by
    intro lam hlam
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp N.isOpen_resolventSet lam hlam
    obtain ⟨ε₀, hε₀_pos, hε₀_zero⟩ := hlocal lam hlam
    refine ⟨min δ ε₀, lt_min hδ_pos hε₀_pos,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hδ_sub, ?_⟩
    exact P.proj_eq_zero_of_subset (Metric.ball_subset_ball (min_le_right _ _))
      Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hε₀_zero
  choose r hr_pos hr_sub hr_zero using fun x : N.resolventSet ↦ hlocal_in x.1 x.2
  obtain ⟨S, hS_count, hS_cover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : N.resolventSet ↦ Metric.ball (x : ℂ) (r x)) (fun _ ↦ Metric.isOpen_ball)
  have hunion_eq : (⋃ x : S, Metric.ball ((x : N.resolventSet) : ℂ) (r x)) = (N.spectrum)ᶜ := by
    rw [hcompl]
    refine Subset.antisymm (iUnion_subset fun x ↦ hr_sub x.1) fun z hz ↦ ?_
    have hz_in : z ∈ ⋃ x : N.resolventSet, Metric.ball (x : ℂ) (r x) :=
      mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩
    rw [← hS_cover] at hz_in
    obtain ⟨x, hxS, hzx⟩ := mem_iUnion₂.mp hz_in
    exact mem_iUnion.mpr ⟨⟨x, hxS⟩, hzx⟩
  have hcount : Countable S := hS_count.to_subtype
  rw [P.proj_congr hunion_eq.symm (measurableSet_compl_spectrum_complex N)
    (MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)]
  exact P.proj_iUnion_eq_zero _ (fun _ ↦ Metric.isOpen_ball.measurableSet) fun x ↦ hr_zero x.1

/-- Restrict a PVM `P` on `X` to a conull measurable subset `A` (`P.proj Aᶜ hA.compl = 0`). -/
private def restrictConullPVM {X : Type*} [MeasurableSpace X] (P : ProjValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) (hnull : P.proj Aᶜ hA.compl = 0) :
    ProjValMeasure A H where
  proj B hB := P.proj (Subtype.val '' B) (hA.subtype_image hB)
  diag ξ := (P.diag ξ).comap Subtype.val
  diag_finite ξ := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ hA.subtype_image hs) _ MeasurableSet.univ]
    exact measure_lt_top (P.diag ξ) _⟩
  inner_proj B hB ξ := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ hA.subtype_image hs) _ hB]
    exact P.inner_proj (Subtype.val '' B) (hA.subtype_image hB) ξ
  proj_univ := by
    have hc := P.proj_compl A hA; rw [hnull] at hc
    simpa only [Subtype.coe_image_univ] using (sub_eq_zero.mp hc.symm).symm
  proj_inter B₁ B₂ hB₁ hB₂ := by
    rw [P.proj_inter]; exact (P.proj_congr (Set.image_inter Subtype.val_injective) _ _).symm

/-- **Spectrum-supported projection-valued measure `P_N`** of an unbounded normal operator
`N : H →ₗ.[ℂ] H` on its spectrum `N.spectrum : Set ℂ`. -/
def IsNormal.spectralPVM {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    ProjValMeasure N.spectrum H :=
  restrictConullPVM hN.complexSpectralPVM N.spectrum (measurableSet_spectrum_complex N)
    hN.complexSpectralPVM_proj_compl_spectrum

private lemma map_val_spectralPVM {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    hN.spectralPVM.map (Subtype.val : N.spectrum → ℂ) measurable_subtype_coe =
      hN.complexSpectralPVM := by
  apply ProjValMeasure.ext; intro B hB; rw [ProjValMeasure.map_proj]
  change hN.complexSpectralPVM.proj (Subtype.val '' (Subtype.val ⁻¹' B)) _ =
    hN.complexSpectralPVM.proj B hB
  have himg : Subtype.val '' ((Subtype.val : N.spectrum → ℂ) ⁻¹' B) = B ∩ N.spectrum := by
    rw [Subtype.image_preimage_coe, inter_comm]
  have hS : MeasurableSet N.spectrum := measurableSet_spectrum_complex N
  rw [hN.complexSpectralPVM.proj_congr himg _ (hB.inter hS),
    ← hN.complexSpectralPVM.proj_inter B N.spectrum hB hS]
  have hc := hN.complexSpectralPVM.proj_compl N.spectrum hS
  rw [hN.complexSpectralPVM_proj_compl_spectrum] at hc
  rw [(sub_eq_zero.mp hc.symm).symm]; exact mul_one _

/-- **Spectral representation on `N.spectrum`** (Rudin, Theorem 13.33):
`(hN.spectralPVM).borelCalculus Subtype.val measurable_subtype_coe = N`. -/
theorem IsNormal.spectralPVM_borelCalculus_val {N : H →ₗ.[ℂ] H} (hN : N.IsNormal) :
    hN.spectralPVM.borelCalculus (Subtype.val : N.spectrum → ℂ) measurable_subtype_coe = N := by
  have hmap := borelCalculus_map hN.spectralPVM measurable_subtype_coe measurable_id
  rw [map_val_spectralPVM hN] at hmap
  exact hmap.symm.trans hN.complexSpectralPVM_borelCalculus_id

/-- Stone–Weierstrass uniqueness for two PVMs on a compact subset `K ⊆ ℂ` whose integrals of
`z ↦ z` are equal. -/
private lemma eq_pvm_on_compact_of_integral_val {K : Set ℂ} [CompactSpace K]
    (P Q : ProjValMeasure K H)
    (hval : P.integral (BoundedBorelFunction.ofContinuousMap
        ⟨(Subtype.val : K → ℂ), continuous_subtype_val⟩) =
      Q.integral (BoundedBorelFunction.ofContinuousMap
        ⟨(Subtype.val : K → ℂ), continuous_subtype_val⟩)) :
    P = Q := by
  let zId : C(K, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let S : StarSubalgebra ℂ C(K, ℂ) :=
    { carrier := {f : C(K, ℂ) | P.integral (BoundedBorelFunction.ofContinuousMap f) =
        Q.integral (BoundedBorelFunction.ofContinuousMap f)}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun hf hg ↦ by
        simp only [Set.mem_ofPred_eq] at hf hg ⊢
        rw [_root_.map_add, _root_.map_add, _root_.map_add, hf, hg]
      mul_mem' := fun hf hg ↦ by
        simp only [Set.mem_ofPred_eq, map_mul] at hf hg ⊢
        rw [hf, hg]
      algebraMap_mem' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one]
      star_mem' := fun hf ↦ by
        simp only [Set.mem_ofPred_eq, map_star] at hf ⊢
        rw [hf] }
  have hclosed : _root_.IsClosed (S : Set C(K, ℂ)) := isClosed_eq
    (P.continuous_integral.comp BoundedBorelFunction.isometry_ofContinuousMap.continuous)
    (Q.continuous_integral.comp BoundedBorelFunction.isometry_ofContinuousMap.continuous)
  have htop : S = ⊤ := SetLike.coe_injective <| by
    have hcl := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S
      (fun z₁ z₂ hne ↦ ⟨zId, ⟨zId, hval, rfl⟩, fun heq ↦ hne (Subtype.ext heq)⟩)
    simpa [hclosed.closure_eq] using congrArg SetLike.coe hcl
  refine ProjValMeasure.ext_of_diag fun ξ ↦ ?_
  have hveq : P.polarizedComplexMeasure ξ ξ = Q.polarizedComplexMeasure ξ ξ := by
    refine MeasureTheory.VectorMeasure.ext_of_integral_eq_on_continuousMap fun f ↦ ?_
    simp_rw [← BoundedBorelFunction.ofContinuousMap_apply f]
    rw [P.integral_polarizedComplexMeasure_eq_inner_integral _ ξ ξ,
      Q.integral_polarizedComplexMeasure_eq_inner_integral _ ξ ξ]
    exact congrArg (fun T : H →L[ℂ] H ↦ ⟪ξ, T ξ⟫_ℂ) (show f ∈ S by rw [htop]; trivial)
  simpa [ProjValMeasure.variation_polarizedComplexMeasure_self] using
    congrArg VectorMeasure.variation hveq

/-- **Uniqueness of the spectral PVM** (Rudin, Theorem 13.33):
any projection-valued measure `P` on `N.spectrum` satisfying
`P.borelCalculus Subtype.val measurable_subtype_coe = N` equals `hN.spectralPVM`. -/
theorem IsNormal.eq_spectralPVM_of_borelCalculus {N : H →ₗ.[ℂ] H} (hN : N.IsNormal)
    {P : ProjValMeasure N.spectrum H}
    (hP : P.borelCalculus (Subtype.val : N.spectrum → ℂ) measurable_subtype_coe = N) :
    P = hN.spectralPVM := by
  -- Recover `B_N`, `G_N`, and `Z_N` from any PVM `Q` on `N.spectrum` representing `N`.
  have hZ_rep : ∀ (Q : ProjValMeasure N.spectrum H),
      Q.borelCalculus (Subtype.val : N.spectrum → ℂ) measurable_subtype_coe = N →
      Q.integral (BoundedBorelFunction.ofFunction
        (fun z : N.spectrum ↦ complexToDisk (z : ℂ))
        (continuous_complexToDisk.measurable.comp measurable_subtype_coe)
        ⟨1, zero_le_one, fun z ↦ (norm_complexToDisk_lt_one (z : ℂ)).le⟩) =
        hN.boundedTransform := by
    intro Q hQ
    let bSym : BoundedBorelFunction N.spectrum :=
      BoundedBorelFunction.ofFunction (fun z : N.spectrum ↦ (((1 + ‖(z : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ))
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.add (measurable_subtype_coe.norm.pow_const 2)).inv)
        ⟨1, zero_le_one, fun z ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖(z : ℂ)‖])⟩
    let gSym : BoundedBorelFunction N.spectrum :=
      BoundedBorelFunction.ofFunction
        (fun z : N.spectrum ↦ ((Real.sqrt ((1 + ‖(z : ℂ)‖ ^ 2)⁻¹)) : ℂ))
        (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_subtype_coe.norm.pow_const 2)).inv))
        ⟨1, zero_le_one, fun z ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖(z : ℂ)‖]))⟩
    let θSym : BoundedBorelFunction N.spectrum :=
      BoundedBorelFunction.ofFunction (fun z : N.spectrum ↦ complexToDisk (z : ℂ))
        (continuous_complexToDisk.measurable.comp measurable_subtype_coe)
        ⟨1, zero_le_one, fun z ↦ (norm_complexToDisk_lt_one (z : ℂ)).le⟩
    -- Step 1: `Q.integral bSym = hN.resolventFactor`.
    have hBQ : Q.integral bSym = hN.resolventFactor := by
      have hac : N.adjointComp =
          Q.borelCalculus (fun z : N.spectrum ↦ ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ))
            (Complex.continuous_ofReal.measurable.comp
              (measurable_subtype_coe.norm.pow_const 2)) := by
        have hQ_ac := Q.adjoint_pcomp_borelCalculus measurable_subtype_coe
        have hN_ac : N.adjointComp =
            PaperLib.LinearPMap.pcomp (Q.borelCalculus Subtype.val measurable_subtype_coe)†
              (Q.borelCalculus Subtype.val measurable_subtype_coe) := by
          rw [adjointComp_eq_pcomp, hQ]
        exact hN_ac.trans hQ_ac
      let φ1 : N.spectrum → ℂ := fun z ↦ ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ)
      have hφ1 : Measurable φ1 :=
        Complex.continuous_ofReal.measurable.comp
          (measurable_const.add (measurable_subtype_coe.norm.pow_const 2))
      have h1_ac : (ContinuousLinearMap.id ℂ H : H →ₗ[ℂ] H).toPMap ⊤ + N.adjointComp =
          Q.borelCalculus φ1 hφ1 := by
        rw [hac]
        have hsub := Q.borelCalculus_const_sub_eq (-1 : ℂ)
          (Complex.continuous_ofReal.measurable.comp (measurable_subtype_coe.norm.pow_const 2))
        have hneg_meas : Measurable (fun z : N.spectrum ↦ (-1 : ℂ) - ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ)) :=
          measurable_const.sub
            (Complex.continuous_ofReal.measurable.comp (measurable_subtype_coe.norm.pow_const 2))
        have hneg_eq : Q.borelCalculus φ1 hφ1 =
            -Q.borelCalculus (fun z : N.spectrum ↦ (-1 : ℂ) - ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ))
              hneg_meas := by
          have hdom : (Q.borelCalculus φ1 hφ1).domain =
              (-Q.borelCalculus (fun z : N.spectrum ↦ (-1 : ℂ) - ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ))
                hneg_meas).domain := by
            ext u
            change u ∈ (Q.borelCalculus φ1 hφ1).domain ↔
              u ∈ (Q.borelCalculus (fun z : N.spectrum ↦ (-1 : ℂ) - ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ))
                hneg_meas).domain
            rw [ProjValMeasure.mem_borelCalculus_domain_iff,
              ProjValMeasure.mem_borelCalculus_domain_iff]
            refine integrable_congr
              (f := fun z : N.spectrum ↦ ‖φ1 z‖ ^ 2)
              (g := fun z : N.spectrum ↦ ‖(-1 : ℂ) - ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ)‖ ^ 2)
              (Eventually.of_forall fun z : N.spectrum ↦ ?_)
            have hneg : (-1 : ℂ) - ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) = -φ1 z := by
              simp only [φ1]; push_cast; ring
            dsimp only
            rw [hneg, norm_neg]
          refine LinearPMap.ext hdom fun u hu1 hu2 ↦ ext_inner_left ℂ fun ψ ↦ ?_
          change ⟪ψ, Q.borelCalculus φ1 hφ1 ⟨u, hu1⟩⟫_ℂ =
            ⟪ψ, -Q.borelCalculus (fun z : N.spectrum ↦ (-1 : ℂ) - ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ))
              hneg_meas ⟨u, hu2⟩⟫_ℂ
          rw [inner_neg_right, Q.inner_borelCalculus_eq_integral hφ1 ψ ⟨u, hu1⟩,
            Q.inner_borelCalculus_eq_integral hneg_meas ψ ⟨u, hu2⟩, ← VectorMeasure.integral_neg]
          congr 1; funext z; simp [φ1]; ring
        have hsub' : Q.borelCalculus (fun z : N.spectrum ↦ (-1 : ℂ) - ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ))
            hneg_meas =
            ((-1 : ℂ) • ContinuousLinearMap.id ℂ H : H →L[ℂ] H).toLinearMap.toPMap ⊤ -
              Q.borelCalculus (fun z : N.spectrum ↦ ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ))
                (Complex.continuous_ofReal.measurable.comp
                  (measurable_subtype_coe.norm.pow_const 2)) :=
          hsub
        rw [hneg_eq, hsub']
        ext u hu1 hu2
        · rfl
        · change u + Q.borelCalculus _ _ ⟨u, hu1.2⟩ =
            -((-1 : ℂ) • u - Q.borelCalculus _ _ ⟨u, hu2.2⟩)
          module
      have hprod1 : φ1 * ⇑bSym = fun _ ↦ (1 : ℂ) := by
        funext z
        have hpos : (1 + ‖(z : ℂ)‖ ^ 2 : ℝ) ≠ 0 := by positivity
        simp only [Pi.mul_apply, φ1, bSym, BoundedBorelFunction.ofFunction_apply,
          ← Complex.ofReal_mul]
        exact_mod_cast mul_inv_cancel₀ hpos
      have hdom_eq (f : N.spectrum → ℂ) (hf : Measurable f) :
          Q.borelCalculusDomain f = (Q.borelCalculus f hf).domain := by
        ext x
        rw [ProjValMeasure.mem_borelCalculus_domain_iff, ProjValMeasure.mem_borelCalculusDomain_iff]
      have hcomp_right :
          PaperLib.LinearPMap.pcomp (Q.borelCalculus φ1 hφ1)
            (Q.borelCalculus bSym bSym.measurable) =
          (ContinuousLinearMap.id ℂ H : H →ₗ[ℂ] H).toPMap ⊤ := by
        have hd1 : Q.borelCalculusDomain ⇑bSym = ⊤ :=
          (hdom_eq ⇑bSym bSym.measurable).trans
            (LinearPMap.ext_iff.mp (Q.borelCalculus_ofBoundedBorel bSym)).1
        have h1_op : Q.borelCalculus (φ1 * ⇑bSym) (hφ1.mul bSym.measurable) =
            (ContinuousLinearMap.id ℂ H : H →ₗ[ℂ] H).toPMap ⊤ := by
          have hb1 := Q.borelCalculus_ofBoundedBorel (1 : BoundedBorelFunction N.spectrum)
          have hcongr : Q.borelCalculus (φ1 * ⇑bSym) (hφ1.mul bSym.measurable) =
              Q.borelCalculus ⇑(1 : BoundedBorelFunction N.spectrum)
                (1 : BoundedBorelFunction N.spectrum).measurable := by
            congr 1
          rw [hcongr, hb1, map_one]; rfl
        have hd2 : Q.borelCalculusDomain (φ1 * ⇑bSym) = ⊤ :=
          (hdom_eq _ (hφ1.mul bSym.measurable)).trans (LinearPMap.ext_iff.mp h1_op).1
        have hdom_top : (PaperLib.LinearPMap.pcomp (Q.borelCalculus φ1 hφ1)
            (Q.borelCalculus bSym bSym.measurable)).domain = ⊤ := by
          rw [Q.pcomp_borelCalculus_domain hφ1 bSym.measurable, hd1, hd2, top_inf_eq]
        rw [(Q.pcomp_borelCalculus_eq_iff hφ1 bSym.measurable).mpr (hdom_top.trans hd2.symm), h1_op]
      ext x
      have hx_top : x ∈ (PaperLib.LinearPMap.pcomp (Q.borelCalculus φ1 hφ1)
          (Q.borelCalculus bSym bSym.measurable)).domain := by rw [hcomp_right]; trivial
      obtain ⟨hx1, hx2⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hx_top
      have hval := (LinearPMap.ext_iff.mp hcomp_right).2 (x := x) (hf := hx_top)
        (hg := Submodule.mem_top)
      rw [PaperLib.LinearPMap.pcomp_apply_mk hx1 hx2] at hval
      have hb_eq : Q.borelCalculus bSym bSym.measurable ⟨x, hx1⟩ = Q.integral bSym x :=
        (LinearPMap.ext_iff.mp (Q.borelCalculus_ofBoundedBorel bSym)).2 (x := x) (hf := hx1)
          (hg := Submodule.mem_top)
      have hu_ac : Q.integral bSym x ∈ N.adjointComp.domain := by
        have hm := hb_eq ▸ hx2
        rw [← h1_ac] at hm; exact hm.2
      have hsum : Q.integral bSym x + N.adjointComp ⟨Q.integral bSym x, hu_ac⟩ = x := by
        have hv2 := (LinearPMap.ext_iff.mp h1_ac).2 (x := Q.integral bSym x)
          (hf := ⟨Submodule.mem_top, hu_ac⟩) (hg := hb_eq ▸ hx2)
        have hv3 : Q.borelCalculus φ1 hφ1 ⟨Q.borelCalculus bSym bSym.measurable ⟨x, hx1⟩, hx2⟩ =
            Q.borelCalculus φ1 hφ1 ⟨Q.integral bSym x, hb_eq ▸ hx2⟩ :=
          congrArg (Q.borelCalculus φ1 hφ1) (Subtype.ext hb_eq)
        exact hv2.trans (hv3.symm.trans hval)
      simpa only [hsum] using (hN.resolventFactor_add_adjointComp ⟨Q.integral bSym x, hu_ac⟩).symm
    -- Step 2: `Q.integral gSym = hN.sqrtResolventFactor`.
    have hGQ : Q.integral gSym = hN.sqrtResolventFactor := by
      have hg_sq : gSym * gSym = bSym := by
        ext z
        simp only [BoundedBorelFunction.mul_apply, gSym, bSym,
          BoundedBorelFunction.ofFunction_apply, ← Complex.ofReal_mul]
        exact_mod_cast Real.mul_self_sqrt (by positivity)
      have hG'_sq : Q.integral gSym * Q.integral gSym = hN.resolventFactor := by
        rw [← map_mul, hg_sq, hBQ]
      have hG'_nn : 0 ≤ Q.integral gSym := by
        rw [ContinuousLinearMap.nonneg_iff_isPositive]
        have hsa : IsSelfAdjoint (Q.integral gSym) := by
          change star (Q.integral gSym) = Q.integral gSym
          rw [← map_star]; congr 1; ext z; simp [gSym]
        refine ⟨hsa.isSymmetric, fun ξ ↦ ?_⟩
        rw [ContinuousLinearMap.reApplyInnerSelf_apply]
        have hsym := hsa.isSymmetric ξ ξ
        change ⟪(Q.integral gSym) ξ, ξ⟫_ℂ = ⟪ξ, (Q.integral gSym) ξ⟫_ℂ at hsym
        rw [hsym, ← Q.integral_diag_eq_inner_integral]
        rw [← integral_re (gSym.integrable (Q.diag ξ))]
        exact integral_nonneg fun z ↦ by
          simp only [gSym, BoundedBorelFunction.ofFunction_apply]
          exact Real.sqrt_nonneg _
      have hsqrt1 : CFC.sqrt hN.resolventFactor = Q.integral gSym :=
        (CFC.sqrt_eq_iff hN.resolventFactor (Q.integral gSym)
          hN.resolventFactor_nonneg hG'_nn).mpr hG'_sq
      have hsqrt2 : CFC.sqrt hN.resolventFactor = hN.sqrtResolventFactor :=
        (CFC.sqrt_eq_iff hN.resolventFactor hN.sqrtResolventFactor
          hN.resolventFactor_nonneg hN.sqrtResolventFactor_nonneg).mpr
          hN.sqrtResolventFactor_mul_self
      exact hsqrt1.symm.trans hsqrt2
    -- Step 3: `Q.integral θSym = hN.boundedTransform`.
    have hprod_θ : ((Subtype.val : N.spectrum → ℂ) * ⇑gSym) = ⇑θSym := by
      funext z
      simp only [Pi.mul_apply, gSym, θSym, BoundedBorelFunction.ofFunction_apply, complexToDisk,
        Real.sqrt_inv, Complex.ofReal_inv, div_eq_mul_inv]
    have hdom_eq' (f : N.spectrum → ℂ) (hf : Measurable f) :
        Q.borelCalculusDomain f = (Q.borelCalculus f hf).domain := by
      ext x
      rw [ProjValMeasure.mem_borelCalculus_domain_iff, ProjValMeasure.mem_borelCalculusDomain_iff]
    have hcomp_θ :
        PaperLib.LinearPMap.pcomp (Q.borelCalculus Subtype.val measurable_subtype_coe)
          (Q.borelCalculus gSym gSym.measurable) =
        (Q.integral θSym : H →ₗ[ℂ] H).toPMap ⊤ := by
      have hd1 : Q.borelCalculusDomain ⇑gSym = ⊤ :=
        (hdom_eq' ⇑gSym gSym.measurable).trans
          (LinearPMap.ext_iff.mp (Q.borelCalculus_ofBoundedBorel gSym)).1
      have hθ_op : Q.borelCalculus ((Subtype.val : N.spectrum → ℂ) * ⇑gSym)
          (measurable_subtype_coe.mul gSym.measurable) =
          (Q.integral θSym : H →ₗ[ℂ] H).toPMap ⊤ := by
        simpa [hprod_θ] using Q.borelCalculus_ofBoundedBorel θSym
      have hd2 : Q.borelCalculusDomain ((Subtype.val : N.spectrum → ℂ) * ⇑gSym) = ⊤ :=
        (hdom_eq' _ (measurable_subtype_coe.mul gSym.measurable)).trans
          (LinearPMap.ext_iff.mp hθ_op).1
      have hdom_top : (PaperLib.LinearPMap.pcomp
          (Q.borelCalculus Subtype.val measurable_subtype_coe)
          (Q.borelCalculus gSym gSym.measurable)).domain = ⊤ := by
        rw [Q.pcomp_borelCalculus_domain measurable_subtype_coe gSym.measurable, hd1, hd2,
          top_inf_eq]
      rw [(Q.pcomp_borelCalculus_eq_iff measurable_subtype_coe gSym.measurable).mpr
        (hdom_top.trans hd2.symm), hθ_op]
    ext y
    have hy_top : y ∈ (PaperLib.LinearPMap.pcomp
        (Q.borelCalculus Subtype.val measurable_subtype_coe)
        (Q.borelCalculus gSym gSym.measurable)).domain := by rw [hcomp_θ]; trivial
    obtain ⟨hy1, hy2⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hy_top
    have hval := (LinearPMap.ext_iff.mp hcomp_θ).2 (x := y) (hf := hy_top) (hg := Submodule.mem_top)
    rw [PaperLib.LinearPMap.pcomp_apply_mk hy1 hy2] at hval
    have hg_val : Q.borelCalculus gSym gSym.measurable ⟨y, hy1⟩ = hN.sqrtResolventFactor y := by
      rw [← hGQ]
      exact (LinearPMap.ext_iff.mp (Q.borelCalculus_ofBoundedBorel gSym)).2 (x := y) (hf := hy1)
        (hg := Submodule.mem_top)
    have hGy_dom := hN.sqrtResolventFactor_mem_domain y
    have hGy_Z := (hN.boundedTransform_apply y).symm
    have hN_val : Q.borelCalculus Subtype.val measurable_subtype_coe
        ⟨Q.borelCalculus gSym gSym.measurable ⟨y, hy1⟩, hy2⟩ = hN.boundedTransform y := by
      have hv1 : Q.borelCalculus Subtype.val measurable_subtype_coe
          ⟨Q.borelCalculus gSym gSym.measurable ⟨y, hy1⟩, hy2⟩ =
          Q.borelCalculus Subtype.val measurable_subtype_coe
            ⟨hN.sqrtResolventFactor y, hg_val ▸ hy2⟩ :=
        congrArg _ (Subtype.ext hg_val)
      have hv2 := (LinearPMap.ext_iff.mp hQ).2 (x := hN.sqrtResolventFactor y)
        (hf := hg_val ▸ hy2) (hg := hGy_dom)
      exact hv1.trans (hv2.trans hGy_Z)
    exact hval.symm.trans hN_val
  -- Push both `P` and `hN.spectralPVM` forward to the compact closed unit ball `closedBall 0 1`.
  let D1 := Metric.closedBall (0 : ℂ) 1
  have : CompactSpace D1 := isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall 0 1)
  let θD : N.spectrum → D1 := fun z ↦
    ⟨complexToDisk (z : ℂ),
      Metric.mem_closedBall.mpr (by simpa using (norm_complexToDisk_lt_one (z : ℂ)).le)⟩
  have hθD_cont : Continuous θD :=
    (continuous_complexToDisk.comp continuous_subtype_val).subtype_mk _
  have hPD_eq : P.map θD hθD_cont.measurable = hN.spectralPVM.map θD hθD_cont.measurable := by
    refine eq_pvm_on_compact_of_integral_val _ _ ?_
    rw [ProjValMeasure.integral_map, ProjValMeasure.integral_map]
    let zIdD : C(D1, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
    let θSym : BoundedBorelFunction N.spectrum :=
      BoundedBorelFunction.ofFunction (fun z : N.spectrum ↦ complexToDisk (z : ℂ))
        (continuous_complexToDisk.measurable.comp measurable_subtype_coe)
        ⟨1, zero_le_one, fun z ↦ (norm_complexToDisk_lt_one (z : ℂ)).le⟩
    have hcomp_eq : BoundedBorelFunction.compStarAlgHom' θD hθD_cont.measurable
        (BoundedBorelFunction.ofContinuousMap zIdD) = θSym := by
      ext z
      simp only [BoundedBorelFunction.compStarAlgHom'_apply,
        BoundedBorelFunction.ofContinuousMap_apply, zIdD, ContinuousMap.coe_mk, θD, θSym,
        BoundedBorelFunction.ofFunction_apply]
    rw [hcomp_eq]
    exact (hZ_rep P hP).trans (hZ_rep hN.spectralPVM hN.spectralPVM_borelCalculus_val).symm
  -- Recover `P = hN.spectralPVM` by taking preimages under `diskToComplex : D1 → ℂ`.
  apply ProjValMeasure.ext
  intro B hB
  have hS : MeasurableSet N.spectrum := measurableSet_spectrum_complex N
  let B' : Set D1 := (fun w : D1 ↦ diskToComplex (w : ℂ)) ⁻¹' (Subtype.val '' B)
  have hB' : MeasurableSet B' :=
    (measurable_diskToComplex.comp measurable_subtype_coe) (hS.subtype_image hB)
  have hpre : θD ⁻¹' B' = B := by
    ext z
    simp only [B', mem_preimage, θD, diskToComplex_complexToDisk]
    exact Subtype.val_injective.mem_set_image
  have heq_proj := congrArg (fun R : ProjValMeasure D1 H ↦ R.proj B' hB') hPD_eq
  simp only [ProjValMeasure.map_proj] at heq_proj
  exact (P.proj_congr hpre.symm hB (hθD_cont.measurable hB')).trans
    (heq_proj.trans (hN.spectralPVM.proj_congr hpre (hθD_cont.measurable hB') hB))

/-- **Bounded commutant of an unbounded normal operator** (Rudin, Theorem 13.33):
for `S : H →L[ℂ] H`, `S` commutes with every spectral projection `(hN.spectralPVM).proj B hB`
if and only if `S` intertwines `N` (`S N ⊆ N S`). -/
theorem IsNormal.forall_commute_spectralPVM_proj_iff {N : H →ₗ.[ℂ] H} (hN : N.IsNormal)
    (S : H →L[ℂ] H) :
    (∀ (B : Set N.spectrum) (hB : MeasurableSet B), Commute S (hN.spectralPVM.proj B hB)) ↔
      N.Intertwines N S := by
  constructor
  · intro hcomm
    have hinter := hN.spectralPVM.intertwines_borelCalculus_of_forall_commute_proj hcomm
      (φ := Subtype.val) measurable_subtype_coe
    rwa [hN.spectralPVM_borelCalculus_val] at hinter
  · intro hinter
    set P := hN.spectralPVM
    have hid := hN.spectralPVM_borelCalculus_val
    intro B hB
    let K : ℕ → Set N.spectrum := fun m ↦ {z : N.spectrum | ‖(z : ℂ)‖ ≤ (m : ℝ)}
    have hK_meas : ∀ m, MeasurableSet (K m) :=
      fun _ ↦ measurableSet_le measurable_subtype_coe.norm measurable_const
    have hstep (m : ℕ) :
        P.proj (K m) (hK_meas m) * S * P.proj (B ∩ K m) (hB.inter (hK_meas m)) =
          P.proj (B ∩ K m) (hB.inter (hK_meas m)) * S * P.proj (K m) (hK_meas m) := by
      set Pm := P.proj (K m) (hK_meas m)
      let aSym : BoundedBorelFunction N.spectrum :=
        BoundedBorelFunction.ofFunction ((K m).indicator Subtype.val)
          (measurable_subtype_coe.indicator (hK_meas m))
          ⟨m, Nat.cast_nonneg m, fun z ↦ by
            by_cases hz : z ∈ K m
            · rw [indicator_of_mem hz]; exact hz
            · rw [indicator_of_notMem hz, norm_zero]; exact Nat.cast_nonneg m⟩
      let Am : H →L[ℂ] H := P.integral aSym
      have : IsStarNormal Am := ⟨by
        rw [Commute, SemiconjBy, ← map_star, ← map_mul, ← map_mul, mul_comm]⟩
      let Sm : H →L[ℂ] H := Pm * S * Pm
      have hPm_dom (ξ : H) : Pm ξ ∈ N.domain := by
        rw [← hid]
        exact P.mem_borelCalculus_domain_of_proj_bound measurable_subtype_coe (hK_meas m)
          (Nat.cast_nonneg m) (fun _ hz ↦ hz) ξ
      have hN_Pm (ξ : H) : N ⟨Pm ξ, hPm_dom ξ⟩ = Am ξ := by
        have hdomP : Pm ξ ∈ (P.borelCalculus Subtype.val measurable_subtype_coe).domain := by
          rw [hid]; exact hPm_dom ξ
        have h1 : N ⟨Pm ξ, hPm_dom ξ⟩ =
            P.borelCalculus Subtype.val measurable_subtype_coe ⟨Pm ξ, hdomP⟩ :=
          ((LinearPMap.ext_iff.mp hid).2 (x := Pm ξ) (hf := hdomP) (hg := hPm_dom ξ)).symm
        have hP_NP : Pm (P.borelCalculus Subtype.val measurable_subtype_coe ⟨Pm ξ, hdomP⟩) =
            P.borelCalculus Subtype.val measurable_subtype_coe ⟨Pm ξ, hdomP⟩ := by
          have hi := P.intertwines_borelCalculus_of_forall_commute_proj
            (fun s hs ↦ P.proj_mul_comm (K m) s (hK_meas m) hs) (φ := Subtype.val)
            measurable_subtype_coe
          rw [hi.apply_eq ⟨Pm ξ, hdomP⟩]
          congr 1; exact Subtype.ext (P.proj_apply_proj (K m) (hK_meas m) ξ)
        rw [h1, ← hP_NP,
          P.proj_borelCalculus_eq_integral_of_bound measurable_subtype_coe (hK_meas m)
            (Nat.cast_nonneg m) (fun _ hz ↦ hz)]
        have hmul : aSym * BoundedBorelFunction.indicator (K m) (hK_meas m) 1 = aSym := by
          ext z; by_cases hz : z ∈ K m <;> simp [aSym, hz]
        change (P.integral aSym * P.proj (K m) (hK_meas m)) ξ = P.integral aSym ξ
        rw [← P.integral_indicator (hK_meas m), ← map_mul, hmul]
      have hPm_N (u : N.domain) : Pm (N u) = Am (u : H) := by
        have huP : (u : H) ∈ (P.borelCalculus Subtype.val measurable_subtype_coe).domain := by
          rw [hid]; exact u.2
        have h1 : N u = P.borelCalculus Subtype.val measurable_subtype_coe ⟨(u : H), huP⟩ :=
          ((LinearPMap.ext_iff.mp hid).2 (x := (u : H)) (hf := huP) (hg := u.2)).symm
        rw [h1, P.proj_borelCalculus_eq_integral_of_bound measurable_subtype_coe (hK_meas m)
          (Nat.cast_nonneg m) (fun _ hz ↦ hz)]
      have hAm_Pm : Am * Pm = Am ∧ Pm * Am = Am := by
        have hmul : aSym * BoundedBorelFunction.indicator (K m) (hK_meas m) 1 = aSym := by
          ext z; by_cases hz : z ∈ K m <;> simp [aSym, hz]
        refine ⟨?_, ?_⟩
        · change P.integral aSym * P.proj (K m) (hK_meas m) = P.integral aSym
          rw [← P.integral_indicator (hK_meas m), ← map_mul, hmul]
        · change P.proj (K m) (hK_meas m) * P.integral aSym = P.integral aSym
          rw [← P.integral_indicator (hK_meas m), ← map_mul, mul_comm, hmul]
      have hcomm_Am : Commute Sm Am := by
        ext ξ
        calc (Sm * Am) ξ
            = Pm (S (Pm (Am ξ))) := by simp only [Sm, mul_apply_eq_comp]
          _ = Pm (S (Am ξ)) := by
              have h := congrArg (fun T : H →L[ℂ] H ↦ T ξ) hAm_Pm.2
              rw [mul_apply_eq_comp] at h; rw [h]
          _ = Pm (S (N ⟨Pm ξ, hPm_dom ξ⟩)) := by rw [hN_Pm ξ]
          _ = Pm (N ⟨S (Pm ξ), hinter.mem_domain ⟨Pm ξ, hPm_dom ξ⟩⟩) := by
              rw [hinter.apply_eq ⟨Pm ξ, hPm_dom ξ⟩]
          _ = Am (S (Pm ξ)) := hPm_N _
          _ = Am (Pm (S (Pm ξ))) := by
              have h := congrArg (fun T : H →L[ℂ] H ↦ T (S (Pm ξ))) hAm_Pm.1
              rw [mul_apply_eq_comp] at h; rw [← h]
          _ = (Am * Sm) ξ := by simp only [Sm, mul_apply_eq_comp]
      -- Compress to `M_m = LinearMap.range Pm` and use Stone–Weierstrass on compact `L_m`.
      let L : Set ℂ := N.spectrum ∩ Metric.closedBall 0 (m : ℝ)
      have hL_comp : IsCompact L :=
        (ProperSpace.isCompact_closedBall 0 (m : ℝ)).inter_left
          (by
            have heq : N.spectrum = N.resolventSetᶜ := by
              ext z; simp only [mem_spectrum_iff, mem_compl_iff]
            rw [heq]; exact N.isOpen_resolventSet.isClosed_compl)
      have : CompactSpace L := isCompact_iff_compactSpace.mp hL_comp
      let Mm : Submodule ℂ H := LinearMap.range (Pm : H →ₗ[ℂ] H)
      have : CompleteSpace Mm := (P.isClosed_range_proj (K m) (hK_meas m)).completeSpace_coe
      have hmaps_Sm : ∀ u ∈ Mm, Sm u ∈ Mm := fun u _ ↦
        ⟨S (Pm u), by simp only [Sm, mul_apply_eq_comp]; rfl⟩
      let Sm_sub : Mm →L[ℂ] Mm := Sm.restrict hmaps_Sm
      let iL : L → N.spectrum := fun w ↦ ⟨(w : ℂ), w.2.1⟩
      have hiL_cont : Continuous iL := continuous_subtype_val.subtype_mk _
      have hiL_range : Set.range iL = K m := by
        ext z
        simp only [Set.mem_range, iL, Subtype.ext_iff, K, Set.mem_ofPred_eq]
        exact ⟨fun ⟨w, hw⟩ ↦ by
            have hb : ‖(w : ℂ)‖ ≤ m := by simpa [Metric.mem_closedBall] using w.2.2
            exact hw ▸ hb,
          fun hz ↦ ⟨⟨(z : ℂ), z.2, by simpa [Metric.mem_closedBall] using hz⟩, rfl⟩⟩
      have hiL_inj : Function.Injective iL := fun w₁ w₂ h ↦
        Subtype.ext (congrArg (fun z : N.spectrum ↦ (z : ℂ)) h)
      have hiL_meas_img : ∀ E : Set L, MeasurableSet E → MeasurableSet (iL '' E) := by
        intro E hE
        have heq : iL '' E = (fun z : N.spectrum ↦ (z : ℂ)) ⁻¹' (Subtype.val '' E) := by
          ext z; simp only [Set.mem_image, Set.mem_preimage, iL, Subtype.ext_iff]
        rw [heq]
        exact measurable_subtype_coe (hL_comp.isClosed.measurableSet.subtype_image hE)
      have hmaps_proj : ∀ (E : Set L) (hE : MeasurableSet E),
          ∀ u ∈ Mm, P.proj (iL '' E) (hiL_meas_img E hE) u ∈ Mm := by
        intro E hE u _
        have hsub : iL '' E ⊆ K m := by rw [← hiL_range]; exact Set.image_subset_range iL E
        refine ⟨P.proj (iL '' E) (hiL_meas_img E hE) u, ?_⟩
        change (Pm * P.proj (iL '' E) (hiL_meas_img E hE)) u = _
        rw [P.proj_mul_eq_right_of_subset hsub (hiL_meas_img E hE) (hK_meas m)]
      let Qm : ProjValMeasure L Mm :=
        { proj := fun E hE ↦ (P.proj (iL '' E) (hiL_meas_img E hE)).restrict (hmaps_proj E hE)
          diag := fun u ↦ (P.diag (u : H)).comap iL
          diag_finite := fun u ↦ ⟨by
            rw [Measure.comap_apply iL hiL_inj hiL_meas_img _ MeasurableSet.univ]
            exact measure_lt_top _ _⟩
          inner_proj := fun E hE u ↦ by
            rw [Submodule.coe_inner, ContinuousLinearMap.coe_restrict_apply,
              Measure.comap_apply iL hiL_inj hiL_meas_img _ hE]
            exact P.inner_proj (iL '' E) (hiL_meas_img E hE) (u : H)
          proj_univ := by
            ext u
            change P.proj (iL '' univ) (hiL_meas_img univ MeasurableSet.univ) (u : H) = (u : H)
            obtain ⟨v, hv⟩ := u.2
            have hcongr : P.proj (iL '' univ) (hiL_meas_img univ MeasurableSet.univ) = Pm :=
              P.proj_congr (by rw [Set.image_univ, hiL_range]) _ (hK_meas m)
            have happ := congrArg (fun T : H →L[ℂ] H ↦ T (u : H)) hcongr
            rw [happ, ← hv]
            exact P.proj_apply_proj (K m) (hK_meas m) v
          proj_inter := fun E₁ E₂ hE₁ hE₂ ↦ by
            ext u
            simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_restrict_apply]
            change (P.proj (iL '' E₁) (hiL_meas_img E₁ hE₁) *
                P.proj (iL '' E₂) (hiL_meas_img E₂ hE₂)) (u : H) =
              P.proj (iL '' (E₁ ∩ E₂)) (hiL_meas_img (E₁ ∩ E₂) (hE₁.inter hE₂)) (u : H)
            rw [P.proj_inter]
            exact congrArg (fun T : H →L[ℂ] H ↦ T (u : H))
              (P.proj_congr (Set.image_inter hiL_inj).symm _ _) }
      -- Show `Qm.integral zId = Am|_{Mm}` and `Sm_sub` commutes with it.
      have hmaps_Am : ∀ u ∈ Mm, Am u ∈ Mm := fun u _ ↦
        ⟨Am u, by change (Pm * Am) u = Am u; rw [hAm_Pm.2]⟩
      let Am_sub : Mm →L[ℂ] Mm := Am.restrict hmaps_Am
      let zId : C(L, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
      have hQm_id : Qm.integral (BoundedBorelFunction.ofContinuousMap zId) = Am_sub := by
        refine ContinuousLinearMap.eq_of_diagonal _ _ fun u ↦ ?_
        have hdiag_L : ⟪u, Qm.integral (BoundedBorelFunction.ofContinuousMap zId) u⟫_ℂ =
            ∫ w, BoundedBorelFunction.ofContinuousMap zId w ∂(Qm.diag u) :=
          (Qm.integral_diag_eq_inner_integral (BoundedBorelFunction.ofContinuousMap zId) u).symm
        rw [hdiag_L, Submodule.coe_inner, ContinuousLinearMap.coe_restrict_apply]
        have hAm_diag : ⟪(u : H), Am (u : H)⟫_ℂ = ∫ z, aSym z ∂(P.diag (u : H)) :=
          (P.integral_diag_eq_inner_integral aSym (u : H)).symm
        rw [hAm_diag]
        have hdiag_u : Qm.diag u = (P.diag (u : H)).comap iL := rfl
        have himg_meas : MeasurableSet (Set.range iL) := by rw [hiL_range]; exact hK_meas m
        have hmeas_emb : MeasurableEmbedding iL := ⟨hiL_inj, hiL_cont.measurable, hiL_meas_img⟩
        have hmap_eq :
            ∫ w, BoundedBorelFunction.ofContinuousMap zId w ∂((P.diag (u : H)).comap iL) =
              ∫ z, aSym z ∂(((P.diag (u : H)).comap iL).map iL) := by
          rw [integral_map hiL_cont.measurable.aemeasurable aSym.measurable.aestronglyMeasurable]
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          have hwK : (⟨(w : ℂ), w.2.1⟩ : N.spectrum) ∈ K m := by
            simpa [K, Metric.mem_closedBall] using w.2.2
          simp [zId, aSym, iL, hwK]
        rw [hdiag_u, hmap_eq, hmeas_emb.map_comap, ← integral_indicator himg_meas]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ Set.range iL
        · simp [hz]
        · have hzK : z ∉ K m := by rwa [← hiL_range]
          simp [hz, aSym, hzK]
      have hcomm_Qm_zId :
          Commute Sm_sub (Qm.integral (BoundedBorelFunction.ofContinuousMap zId)) := by
        rw [hQm_id]
        ext u
        change (Sm_sub (Am_sub u) : H) = (Am_sub (Sm_sub u) : H)
        have h := congrArg (fun T : H →L[ℂ] H ↦ T (u : H)) hcomm_Am.eq
        simpa only [Sm_sub, Am_sub, ContinuousLinearMap.coe_restrict_apply,
          mul_apply_eq_comp] using h
      -- Stone–Weierstrass on `C(L, ℂ)`: `Sm_sub` commutes with every `Qm.integral`.
      let S_alg : StarSubalgebra ℂ C(L, ℂ) :=
        { carrier := {f : C(L, ℂ) |
            Commute Sm_sub (Qm.integral (BoundedBorelFunction.ofContinuousMap f))}
          zero_mem' := by simp [Commute, SemiconjBy]
          one_mem' := by simp [Commute, SemiconjBy]
          add_mem' := fun {f g} hf hg ↦ by
            change Commute Sm_sub (Qm.integral (BoundedBorelFunction.ofContinuousMap (f + g)))
            rw [_root_.map_add (BoundedBorelFunction.ofContinuousMap), _root_.map_add Qm.integral]
            exact hf.add_right hg
          mul_mem' := fun {f g} hf hg ↦ by
            change Commute Sm_sub (Qm.integral (BoundedBorelFunction.ofContinuousMap (f * g)))
            rw [map_mul, map_mul]
            exact hf.mul_right hg
          algebraMap_mem' := fun c ↦ by
            change Commute Sm_sub
              (Qm.integral (BoundedBorelFunction.ofContinuousMap (algebraMap ℂ _ c)))
            rw [AlgHomClass.commutes, AlgHomClass.commutes]
            exact (Commute.one_right Sm_sub).smul_right c
          star_mem' := fun {f} hf ↦ by
            change Commute Sm_sub (Qm.integral (BoundedBorelFunction.ofContinuousMap (star f)))
            rw [map_star, map_star]
            have : IsStarNormal (Qm.integral (BoundedBorelFunction.ofContinuousMap f)) := ⟨by
              rw [Commute, SemiconjBy, ← map_star, ← map_mul, ← map_mul, mul_comm]⟩
            exact IsStarNormal.commute_star_right ‹_› hf }
      have hS_closed : _root_.IsClosed (S_alg : Set C(L, ℂ)) :=
        isClosed_eq
          ((ContinuousLinearMap.mul ℂ (Mm →L[ℂ] Mm) Sm_sub).continuous.comp
            (Qm.continuous_integral.comp BoundedBorelFunction.isometry_ofContinuousMap.continuous))
          ((ContinuousLinearMap.mul ℂ (Mm →L[ℂ] Mm)).flip Sm_sub |>.continuous.comp
            (Qm.continuous_integral.comp BoundedBorelFunction.isometry_ofContinuousMap.continuous))
      have hS_top : S_alg = ⊤ := SetLike.coe_injective <| by
        have hcl := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S_alg
          (fun w₁ w₂ hne ↦ ⟨zId, ⟨zId, hcomm_Qm_zId, rfl⟩, fun heq ↦ hne (Subtype.ext heq)⟩)
        simpa [hS_closed.closure_eq] using congrArg SetLike.coe hcl
      -- Use `VectorMeasure.ext_of_integral_eq_on_continuousMap` to compare polarized measures!
      let BL : Set L := iL ⁻¹' (B ∩ K m)
      have hBL : MeasurableSet BL := hiL_cont.measurable (hB.inter (hK_meas m))
      have hiL_BL : iL '' BL = B ∩ K m := by
        rw [Set.image_preimage_eq_iff, hiL_range]; exact inter_subset_right
      have hcomm_Qm_BL : Commute Sm_sub (Qm.proj BL hBL) := by
        ext u
        have hinner : ∀ v : Mm, ⟪v, (Sm_sub * Qm.proj BL hBL) u⟫_ℂ =
            ⟪v, (Qm.proj BL hBL * Sm_sub) u⟫_ℂ := by
          intro v
          have hveq : Qm.polarizedComplexMeasure (Sm_sub.adjoint v) u =
              Qm.polarizedComplexMeasure v (Sm_sub u) := by
            refine MeasureTheory.VectorMeasure.ext_of_integral_eq_on_continuousMap fun f ↦ ?_
            simp_rw [← BoundedBorelFunction.ofContinuousMap_apply f]
            rw [Qm.integral_polarizedComplexMeasure_eq_inner_integral _ (Sm_sub.adjoint v) u,
              Qm.integral_polarizedComplexMeasure_eq_inner_integral _ v (Sm_sub u),
              ContinuousLinearMap.adjoint_inner_left]
            have hcomm_f : Sm_sub * Qm.integral (BoundedBorelFunction.ofContinuousMap f) =
                Qm.integral (BoundedBorelFunction.ofContinuousMap f) * Sm_sub :=
              (show f ∈ S_alg by rw [hS_top]; trivial).eq
            change ⟪v, (Sm_sub * Qm.integral _) u⟫_ℂ = ⟪v, (Qm.integral _ * Sm_sub) u⟫_ℂ
            rw [hcomm_f]
          have happly := congrArg (fun ν : ComplexMeasure L ↦ ν BL) hveq
          simp only [ProjValMeasure.polarizedComplexMeasure_apply (hB := hBL)] at happly
          change ⟪Sm_sub.adjoint v, Qm.proj BL hBL u⟫_ℂ = ⟪v, Qm.proj BL hBL (Sm_sub u)⟫_ℂ at happly
          rw [ContinuousLinearMap.adjoint_inner_left] at happly
          exact happly
        exact congrArg Subtype.val (ext_inner_left ℂ (E := Mm) hinner)
      -- Lift `Sm_sub * Qm.proj BL hBL = Qm.proj BL hBL * Sm_sub` back to `H`.
      ext ξ
      have hPm_B_comm : P.proj (B ∩ K m) (hB.inter (hK_meas m)) * Pm =
          P.proj (B ∩ K m) (hB.inter (hK_meas m)) ∧
          Pm * P.proj (B ∩ K m) (hB.inter (hK_meas m)) =
          P.proj (B ∩ K m) (hB.inter (hK_meas m)) :=
        ⟨P.proj_mul_eq_left_of_subset inter_subset_right (hB.inter (hK_meas m)) (hK_meas m),
          P.proj_mul_eq_right_of_subset inter_subset_right (hB.inter (hK_meas m)) (hK_meas m)⟩
      have hPB_Pm (w : H) : P.proj (B ∩ K m) (hB.inter (hK_meas m)) (Pm w) =
          P.proj (B ∩ K m) (hB.inter (hK_meas m)) w := by
        simpa only [mul_apply_eq_comp] using
          congrArg (fun T : H →L[ℂ] H ↦ T w) hPm_B_comm.1
      have hPm_PB (w : H) : Pm (P.proj (B ∩ K m) (hB.inter (hK_meas m)) w) =
          P.proj (B ∩ K m) (hB.inter (hK_meas m)) w := by
        simpa only [mul_apply_eq_comp] using
          congrArg (fun T : H →L[ℂ] H ↦ T w) hPm_B_comm.2
      let u0 : Mm := ⟨Pm ξ, ⟨ξ, rfl⟩⟩
      have hQm_u0' : Sm ((P.proj (iL '' BL) (hiL_meas_img BL hBL)) (Pm ξ)) =
          (P.proj (iL '' BL) (hiL_meas_img BL hBL)) (Sm (Pm ξ)) := by
        have h := congrArg (fun T : Mm →L[ℂ] Mm ↦ (T u0 : H)) hcomm_Qm_BL.eq
        simpa only [Qm, Sm_sub, mul_apply_eq_comp, ContinuousLinearMap.coe_restrict_apply] using h
      rw [P.proj_congr hiL_BL (hiL_meas_img BL hBL) (hB.inter (hK_meas m))] at hQm_u0'
      calc (Pm * S * P.proj (B ∩ K m) (hB.inter (hK_meas m))) ξ
          = Pm (S (P.proj (B ∩ K m) (hB.inter (hK_meas m)) ξ)) := rfl
        _ = Pm (S (P.proj (B ∩ K m) (hB.inter (hK_meas m)) (Pm ξ))) := by rw [hPB_Pm]
        _ = Pm (S (Pm (P.proj (B ∩ K m) (hB.inter (hK_meas m)) (Pm ξ)))) := by rw [hPm_PB]
        _ = Sm (P.proj (B ∩ K m) (hB.inter (hK_meas m)) (Pm ξ)) := rfl
        _ = P.proj (B ∩ K m) (hB.inter (hK_meas m)) (Sm (Pm ξ)) := hQm_u0'
        _ = P.proj (B ∩ K m) (hB.inter (hK_meas m)) (Pm (S (Pm (Pm ξ)))) := rfl
        _ = P.proj (B ∩ K m) (hB.inter (hK_meas m)) (Pm (S (Pm ξ))) := by
            rw [P.proj_apply_proj (K m) (hK_meas m) ξ]
        _ = P.proj (B ∩ K m) (hB.inter (hK_meas m)) (S (Pm ξ)) := by rw [hPB_Pm]
        _ = (P.proj (B ∩ K m) (hB.inter (hK_meas m)) * S * Pm) ξ := rfl
    have hK_mem (z : N.spectrum) : ∀ᶠ m : ℕ in atTop, z ∈ K m := by
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖(z : ℂ)‖)] with m hm
      exact (Nat.le_ceil ‖(z : ℂ)‖).trans (by exact_mod_cast hm)
    have hPm_strong : ∀ w : H, Tendsto (fun m : ℕ ↦ P.proj (K m) (hK_meas m) w) atTop (𝓝 w) :=
      P.tendsto_proj_cut_apply measurable_subtype_coe
    have hPBm_strong (w : H) :
        Tendsto (fun m : ℕ ↦ P.proj (B ∩ K m) (hB.inter (hK_meas m)) w)
          atTop (𝓝 (P.proj B hB w)) := by
      have hlim := P.tendsto_integral_apply_filter_of_dominated_convergence
        (F := fun m ↦ BoundedBorelFunction.indicator (B ∩ K m) (hB.inter (hK_meas m)) 1)
        (f := BoundedBorelFunction.indicator B hB 1) (M := 1)
        (Eventually.of_forall fun m ↦ Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ B ∩ K m <;> simp [hz])
        (Eventually.of_forall fun z ↦ tendsto_const_nhds.congr' <| by
          filter_upwards [hK_mem z] with m hm
          by_cases hzB : z ∈ B <;> simp [hzB, hm]) w
      simpa only [P.integral_indicator] using hlim
    ext ξ
    have hlimL : Tendsto (fun m : ℕ ↦
          (P.proj (K m) (hK_meas m) * S * P.proj (B ∩ K m) (hB.inter (hK_meas m))) ξ)
        atTop (𝓝 (S (P.proj B hB ξ))) := by
      have ht_mid := (S.continuous.tendsto _).comp (hPBm_strong ξ)
      have hdiff : Tendsto (fun m : ℕ ↦
          P.proj (K m) (hK_meas m) (S (P.proj (B ∩ K m) (hB.inter (hK_meas m)) ξ)) -
            P.proj (K m) (hK_meas m) (S (P.proj B hB ξ))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ by
            rw [← ContinuousLinearMap.map_sub]
            exact P.norm_proj_apply_le (K m) (hK_meas m) _)
          (tendsto_iff_norm_sub_tendsto_zero.mp ht_mid)
      simpa using hdiff.add (hPm_strong (S (P.proj B hB ξ)))
    have hlimR : Tendsto (fun m : ℕ ↦
          (P.proj (B ∩ K m) (hB.inter (hK_meas m)) * S * P.proj (K m) (hK_meas m)) ξ)
        atTop (𝓝 (P.proj B hB (S ξ))) := by
      have ht_mid := (S.continuous.tendsto _).comp (hPm_strong ξ)
      have hdiff : Tendsto (fun m : ℕ ↦
          P.proj (B ∩ K m) (hB.inter (hK_meas m)) (S (P.proj (K m) (hK_meas m) ξ)) -
            P.proj (B ∩ K m) (hB.inter (hK_meas m)) (S ξ)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ by
            rw [← ContinuousLinearMap.map_sub]
            exact P.norm_proj_apply_le (B ∩ K m) (hB.inter (hK_meas m)) _)
          (tendsto_iff_norm_sub_tendsto_zero.mp ht_mid)
      simpa using hdiff.add (hPBm_strong (S ξ))
    have heq_seq : (fun m : ℕ ↦
          (P.proj (K m) (hK_meas m) * S * P.proj (B ∩ K m) (hB.inter (hK_meas m))) ξ) =
        fun m : ℕ ↦
          (P.proj (B ∩ K m) (hB.inter (hK_meas m)) * S * P.proj (K m) (hK_meas m)) ξ :=
      funext fun m ↦ congrArg (fun T : H →L[ℂ] H ↦ T ξ) (hstep m)
    rw [heq_seq] at hlimL
    exact tendsto_nhds_unique hlimL hlimR

end NormalSpectralTheorem

end LinearPMap
