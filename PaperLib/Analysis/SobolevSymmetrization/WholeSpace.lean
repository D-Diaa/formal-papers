/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.SymmetricCriticality
public import PaperLib.Analysis.FractionalSobolev.RieszChoquard
public import PaperLib.Analysis.Sobolev.RadialCompactness
public import PaperLib.MeasureTheory.Function.SymmetricRearrangement

import PaperLib.Analysis.NormedSpace.KadecKlee
import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
import PaperLib.MeasureTheory.Function.RieszRearrangement
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Whole-Space Schwarz Symmetrization, Pólya–Szegő Inequality, and Riesz–Choquard Monotonicity

This module extends symmetric decreasing (Schwarz) symmetrization and the Pólya–Szegő inequality
from bounded open domains to the whole space `⊤ : Opens E` on any finite-dimensional real inner
product space `E` equipped with an additive Haar measure `μ`, for `1 < p < ∞`, and establishes
nonlocal Riesz–Choquard energy monotonicity under whole-space symmetrization:

1. **Whole-space Schwarz symmetrization (`W1p0.wholeSpaceSchwarzSymmetrization`)**: approximating
   `u : W1p0 μ (⊤ : Opens E) p` by test functions `φ_n`, enclosing `tsupport φ_n` in an open ball
   `B_n`, applying bounded-domain `W1p0.schwarzSymmetrization`, and zero-extending back to `⊤` via
   `W1p0.extendByZeroL` yields a bounded sequence in `W1p0 μ ⊤ p` converging strongly in `L^p(μ)`
   to the real-valued Schwarz rearrangement of `|u|`. Weak sequential compactness and weak lower
   semicontinuity yield the unique `u* ∈ W1p0 μ ⊤ p` representing `|u|*` with
   `‖∇ u*‖_{L^p} ≤ ‖∇ u‖_{L^p}`.
2. **Equimeasurability and infinite-measure Cavalieri / Orlicz preservation**: `‖u*‖ₑ` and `‖u‖ₑ`
   are equimeasurable on `(E, μ)`, preserving `eLpNorm · q μ` and `MemLp · q μ` for `q ∈ [0, ∞]`,
   `∫⁻ x, F ‖u* x‖ₑ ∂μ` for measurable `F` with `F 0 = 0`, `∫ x, F (u* x) ∂μ = ∫ x, F |u x| ∂μ`
   for integrable measurable `F : ℝ → ℝ` with `F 0 = 0`, and `∫ x, |u* x| ^ r ∂μ` for `0 < r`.
3. **Radiality and radial profile**: `u*` agrees `μ`-a.e. with `x ↦ g ‖x‖` for nonnegative `g`
   antitone on `(0, ∞)`, lies in `w1pRadialSubspace E` for `(volume, 2)`, and satisfies
   `IsRadialW1p` on `EuclideanSpace ℝ (Fin 3)`.
4. **Nonlocal Riesz–Choquard monotonicity**: for `0 < α < finrank ℝ E` and `0 < q`, if
   `|u| ^ q ∈ L^{2N/(N+α)}(E)`, Riesz rearrangement and radial self-rearrangement of
   `‖z‖ ^ (α - N)` yield `choquardPairing volume α (|u| ^ q) (|u| ^ q) ≤
   choquardPairing volume α (u* ^ q) (u* ^ q)`, with a `MemLp`-free specialization on `H¹(ℝ³)`.

## Main declarations

* `TauCeti.W1p0.exists_wholeSpaceSchwarzSymmetrization`,
  `TauCeti.W1p0.wholeSpaceSchwarzSymmetrization`,
  `TauCeti.W1p0.wholeSpaceSchwarzSymmetrization_def`,
  `TauCeti.W1p0.wholeSpaceSchwarzSymmetrization_value_ae`,
  `TauCeti.W1p0.wholeSpaceSchwarzSymmetrization_eq_of_value_ae`,
  `TauCeti.W1p0.wholeSpaceSchwarzSymmetrization_nonneg_ae`,
  `TauCeti.W1p0.wholeSpaceSchwarzSymmetrization_zero`,
  `TauCeti.W1p0.wholeSpaceSchwarzSymmetrization_neg`.
* `TauCeti.W1p0.norm_gradient_wholeSpaceSchwarzSymmetrization_le`,
  `TauCeti.W1p0.eLpNorm_gradient_wholeSpaceSchwarzSymmetrization_le`,
  `TauCeti.W1p0.integral_norm_gradient_wholeSpaceSchwarzSymmetrization_rpow_le`,
  `TauCeti.W1p0.norm_wholeSpaceSchwarzSymmetrization_two_le`.
* `TauCeti.W1p0.equimeasurable_wholeSpaceSchwarzSymmetrization`,
  `TauCeti.W1p0.eLpNorm_value_wholeSpaceSchwarzSymmetrization`,
  `TauCeti.W1p0.memLp_value_wholeSpaceSchwarzSymmetrization_iff`,
  `TauCeti.W1p0.norm_value_wholeSpaceSchwarzSymmetrization`,
  `TauCeti.W1p0.value_wholeSpaceSchwarzSymmetrization_eq_zero_iff`,
  `TauCeti.W1p0.lintegral_comp_enorm_wholeSpaceSchwarzSymmetrization`,
  `TauCeti.W1p0.integrable_comp_abs_wholeSpaceSchwarzSymmetrization_iff`,
  `TauCeti.W1p0.integral_comp_abs_wholeSpaceSchwarzSymmetrization`,
  `TauCeti.W1p0.integral_abs_rpow_wholeSpaceSchwarzSymmetrization`.
* `TauCeti.W1p0.exists_radial_profile_wholeSpaceSchwarzSymmetrization`,
  `TauCeti.W1p0.wholeSpaceSchwarzSymmetrization_mem_w1pRadialSubspace`,
  `TauCeti.W1p0.isRadialW1p_wholeSpaceSchwarzSymmetrization`.
* `TauCeti.W1p0.choquardPairing_le_wholeSpaceSchwarzSymmetrization`,
  `TauCeti.W1p0.choquardPairing_sq_le_wholeSpaceSchwarzSymmetrization_fin3`,
  `TauCeti.W1p0.choquardPairing_two_sq_le_wholeSpaceSchwarzSymmetrization_fin3`,
  `TauCeti.W1p0.exists_nonzero_wholeSpaceSchwarzSymmetrization`.
-/

public section

noncomputable section

namespace TauCeti.W1p0

open Bornology Filter _root_.MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace NNReal

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Whole-Space Schwarz Symmetrization and Pólya–Szegő Inequality -/

section MeasureHelpers
private lemma restrict_top_eq {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) : μ.restrict ((⊤ : Opens α) : Set α) = μ := by simp [Opens.coe_top]

private lemma ae_eq_top_iff {α F : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {f g : α → F} :
    (f =ᵐ[μ.restrict ((⊤ : Opens α) : Set α)] g) ↔ (f =ᵐ[μ] g) := by rw [restrict_top_eq]

private lemma eLpNorm_top_eq {α F : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [NormedAddCommGroup F] (μ : Measure α) (f : α → F) (q : ℝ≥0∞) :
    eLpNorm f q (μ.restrict ((⊤ : Opens α) : Set α)) = eLpNorm f q μ := by rw [restrict_top_eq]

private lemma memLp_top_iff {α F : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {q : ℝ≥0∞} :
    MemLp f q (μ.restrict ((⊤ : Opens α) : Set α)) ↔ MemLp f q μ := by rw [restrict_top_eq]

private lemma aestronglyMeasurable_top_iff {α F : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [TopologicalSpace F]
    {μ : Measure α} {f : α → F} :
    AEStronglyMeasurable f (μ.restrict ((⊤ : Opens α) : Set α)) ↔ AEStronglyMeasurable f μ := by
  rw [restrict_top_eq]

private lemma integral_top_eq {α F : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure α) (f : α → F) :
    (∫ x in ((⊤ : Opens α) : Set α), f x ∂μ) = ∫ x, f x ∂μ := by rw [restrict_top_eq]

private lemma lp_norm_rpow_eq_integral {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {ν : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (g : Lp F p ν) :
    ‖g‖ ^ p.toReal = ∫ x, ‖g x‖ ^ p.toReal ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hI : 0 ≤ ∫ x, ‖g x‖ ^ p.toReal ∂ν :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, (Lp.memLp g).eLpNorm_eq_integral_rpow_norm hp0 hp_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_rpow hI hpr.ne']
end MeasureHelpers

section WholeSpacePolyaSzego

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma aemeasurable_ofReal_abs_value_top (u : W1p0 μ (⊤ : Opens E) p) :
    AEMeasurable (fun y ↦ ENNReal.ofReal |W1p.value u.1 y|) μ := by
  have hmeas := aestronglyMeasurable_top_iff.mp (Lp.aestronglyMeasurable (W1p.value u.1))
  simpa only [Function.comp_def, Real.norm_eq_abs] using
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hmeas.norm.aemeasurable

private lemma eLpNorm_schwarzRearrangement_ofReal_abs (u : W1p0 μ (⊤ : Opens E) p) (q : ℝ≥0∞) :
    eLpNorm (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |W1p.value u.1 y|)) q μ =
      eLpNorm (W1p.value u.1) q μ := by
  have hmeas := aestronglyMeasurable_top_iff.mp (Lp.aestronglyMeasurable (W1p.value u.1))
  rw [eLpNorm_schwarzRearrangement μ (aemeasurable_ofReal_abs_value_top u) q]
  exact eLpNorm_congr_eNorm_ae (aemeasurable_ofReal_abs_value_top u).aestronglyMeasurable hmeas
    (.of_forall fun y ↦ by simp [eNorm_eq_self, Real.eNorm_eq_ofReal_abs])

private lemma lintegral_enorm_value_rpow_ne_top (hp_top : p ≠ ∞) (u : W1p0 μ (⊤ : Opens E) p) :
    (∫⁻ y, ‖W1p.value u.1 y‖ₑ ^ p.toReal ∂μ) ≠ ∞ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hmem : MemLp (W1p.value u.1) p μ := memLp_top_iff.mp (Lp.memLp (W1p.value u.1))
  have hlt := hmem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmem.aestronglyMeasurable] at hlt
  intro htop; rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hpr0)] at hlt; exact hlt.ne rfl

private lemma schwarzRearrangement_ofReal_abs_ae_ne_top (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    ∀ᵐ x ∂μ, schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |W1p.value u.1 y|) x ≠ ∞ := by
  have hpr0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  set g_u := schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |W1p.value u.1 y|)
  have hint_ne : (∫⁻ x, g_u x ^ p.toReal ∂μ) ≠ ∞ := by
    rw [lintegral_rpow_schwarzRearrangement μ (aemeasurable_ofReal_abs_value_top u) hpr0]
    simpa only [Real.eNorm_eq_ofReal_abs] using lintegral_enorm_value_rpow_ne_top hp_top u
  filter_upwards [ae_lt_top'
    ((measurable_schwarzRearrangement μ _).pow_const p.toReal).aemeasurable hint_ne]
    with x hx htop
  change g_u x ^ p.toReal < ∞ at hx
  rw [htop, ENNReal.top_rpow_of_pos hpr0] at hx; exact hx.ne rfl

private lemma exists_wholeSpaceSchwarzSymmetrization_testFunction
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ w : W1p0 μ (⊤ : Opens E) p,
      ⇑(W1p.value w.1) =ᵐ[μ]
        (fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |(φ : E → ℝ) y|) x).toReal) ∧
      ‖W1p.gradient w.1‖ ≤ ‖W1p.gradient (W1p.ofTestFunctionₗ μ (⊤ : Opens E) p φ)‖ := by
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : E)
  let B : Opens E := ⟨ball (0 : E) (max R₀ 1), isOpen_ball⟩
  have hsupp : tsupport (φ : E → ℝ) ⊆ (B : Set E) :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  let ψ : 𝓓(B, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hsupp⟩
  have hmono : (TestFunction.monoCLM ℝ ψ : 𝓓((⊤ : Opens E), ℝ)) = φ := by
    ext x; rw [TestFunction.monoCLM_apply]; simp [ψ, le_top]
  let u_loc : W1p0 μ B p := ⟨W1p.ofTestFunctionₗ μ B p ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have hext_u : (W1p0.extendByZeroL (le_top : B ≤ ⊤) u_loc).1 =
      W1p.ofTestFunctionₗ μ (⊤ : Opens E) p φ := Subtype.ext (by
    rw [W1p0.coe_extendByZeroL, Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ, hmono])
  let w_loc : W1p0 μ (symmetrizedBallOpens μ B) p :=
    W1p0.schwarzSymmetrization isBounded_ball hp1 hp_top u_loc
  let w : W1p0 μ (⊤ : Opens E) p :=
    W1p0.extendByZeroL (le_top : symmetrizedBallOpens μ B ≤ ⊤) w_loc
  refine ⟨w, ?_, ?_⟩
  · have hval_ext : ⇑(W1p.value w.1) =ᵐ[μ]
        (symmetrizedBall μ (B : Set E)).indicator ⇑(W1p.value w_loc.1) := by
      rw [W1p0.value_extendByZeroL]
      exact (ae_eq_top_iff.mp (coeFn_extendByZeroLpₗᵢ ℝ
        (symmetrizedBallOpens μ B).isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : symmetrizedBallOpens μ B ≤ ⊤))
        (W1p.value w_loc.1))).trans (.of_forall fun x ↦
          congrFun (congrArg (Set.indicator · ⇑(W1p.value w_loc.1))
            (coe_symmetrizedBallOpens μ B)) x)
    have hval_loc := (ae_restrict_iff' (measurableSet_symmetrizedBall μ (B : Set E))).mp
      (W1p0.schwarzSymmetrization_value_ae isBounded_ball hp1 hp_top u_loc)
    have hrearr_congr : symmDecreasingRearr μ (B : Set E)
        (fun y ↦ ENNReal.ofReal |W1p.value u_loc.1 y|) =
        schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |(φ : E → ℝ) y|) := by
      have hae_B : (fun y ↦ ENNReal.ofReal |W1p.value u_loc.1 y|) =ᵐ[μ.restrict B]
          fun y ↦ ENNReal.ofReal |(φ : E → ℝ) y| :=
        (W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := B) (p := p) ψ).mono fun y hy ↦ by
          dsimp only; rw [hy]; rfl
      rw [symmDecreasingRearr_congr_ae_restrict μ B.isOpen.measurableSet.nullMeasurableSet hae_B,
        symmDecreasingRearr_def]
      congr 1; ext y; by_cases hy : y ∈ (B : Set E)
      · simp [hy]
      · simp [hy, image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hsupp hm)]
    filter_upwards [hval_ext, hval_loc] with x hx_ext hx_loc
    rw [hx_ext]; by_cases hx : x ∈ symmetrizedBall μ (B : Set E)
    · rw [Set.indicator_of_mem hx, hx_loc hx, hrearr_congr]
    · rw [Set.indicator_of_notMem hx, ← hrearr_congr,
        symmDecreasingRearr_eq_zero_of_notMem μ _ hx, ENNReal.toReal_zero]
  · calc ‖W1p.gradient w.1‖
        = ‖W1p.gradient w_loc.1‖ := W1p0.norm_gradient_extendByZeroL le_top w_loc
      _ ≤ ‖W1p.gradient u_loc.1‖ :=
          W1p0.norm_gradient_schwarzSymmetrization_le isBounded_ball hp1 hp_top u_loc
      _ = ‖W1p.gradient (W1p0.extendByZeroL (le_top : B ≤ ⊤) u_loc).1‖ :=
          (W1p0.norm_gradient_extendByZeroL le_top u_loc).symm
      _ = ‖W1p.gradient (W1p.ofTestFunctionₗ μ (⊤ : Opens E) p φ)‖ := by rw [hext_u]

private lemma norm_sub_value_rearr_le (hp_top : p ≠ ∞) (u : W1p0 μ (⊤ : Opens E) p)
    {v : W1p μ (⊤ : Opens E) p} {φ : 𝓓((⊤ : Opens E), ℝ)}
    (hφ : W1p.ofTestFunctionₗ μ (⊤ : Opens E) p φ = v) {w : W1p0 μ (⊤ : Opens E) p}
    (hw_val : ⇑(W1p.value w.1) =ᵐ[μ]
      fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |(φ : E → ℝ) y|) x).toReal)
    {v_star : Lp ℝ p (μ.restrict ((⊤ : Opens E) : Set E))}
    (hv_ae : (v_star : E → ℝ) =ᵐ[μ]
      fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |W1p.value u.1 y|) x).toReal) :
    ‖W1p0.valueL w - v_star‖ ≤ ‖W1p.value v - W1p.value u.1‖ := by
  let f_u : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |W1p.value u.1 y|
  set g_u : E → ℝ≥0∞ := schwarzRearrangement μ f_u
  have hg_u_fin : ∀ᵐ x ∂μ, g_u x ≠ ∞ := schwarzRearrangement_ofReal_abs_ae_ne_top hp_top u
  rw [Lp.norm_def, Lp.norm_def, W1p0.valueL_apply, eLpNorm_top_eq, eLpNorm_top_eq]
  have hfin_rhs : eLpNorm (⇑(W1p.value v - W1p.value u.1)) p μ ≠ ∞ := by
    rw [← eLpNorm_top_eq]; exact (Lp.eLpNorm_lt_top _).ne
  refine ENNReal.toReal_mono hfin_rhs ?_
  let f_n : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |(φ : E → ℝ) y|
  set g_n : E → ℝ≥0∞ := schwarzRearrangement μ f_n
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hg_n_fin : ∀ x, g_n x ≠ ∞ := fun x ↦
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
      ((schwarzRearrangement_le_essSup μ _ x).trans (essSup_le_of_ae_le _ (.of_forall fun y ↦
        ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hM y))))
  have hed_m : AEStronglyMeasurable (fun x ↦ edist (g_n x) (g_u x)) μ := by
    simp_rw [ENNReal.edist_eq_max]
    have hm1 : Measurable g_n := measurable_schwarzRearrangement μ f_n
    have hm2 : Measurable g_u := measurable_schwarzRearrangement μ f_u
    exact ((hm1.sub hm2).max (hm2.sub hm1)).aestronglyMeasurable
  have h1 : eLpNorm (⇑(W1p.value w.1 - v_star)) p μ =
      eLpNorm (fun x ↦ edist (g_n x) (g_u x)) p μ := by
    refine eLpNorm_congr_eNorm_ae
      (aestronglyMeasurable_top_iff.mp (Lp.aestronglyMeasurable _)) hed_m ?_
    filter_upwards [ae_eq_top_iff.mp (Lp.coeFn_sub (W1p.value w.1) v_star), hw_val, hv_ae,
      hg_u_fin] with x hsub hw hv hfin
    rw [hsub, Pi.sub_apply, hw, hv, eNorm_eq_self, ← eDist_eq_eNorm_sub]
    have ha := hg_n_fin x
    change edist (g_n x).toReal (g_u x).toReal = edist (g_n x) (g_u x)
    lift g_n x to ℝ≥0 using ha with a; lift g_u x to ℝ≥0 using hfin with b
    simp [ENNReal.edist_coe, edist_dist, NNReal.dist_eq, Real.dist_eq]
  have hm_n : AEMeasurable f_n μ :=
    (ENNReal.continuous_ofReal.comp φ.continuous.abs).measurable.aemeasurable
  have h3 := eLpNorm_edist_schwarzRearrangement_le μ hm_n
    (aemeasurable_ofReal_abs_value_top u) (p := p) Fact.out
  have h5 : eLpNorm (fun x ↦ edist (f_n x) (f_u x)) p μ ≤
      eLpNorm (⇑(W1p.value v - W1p.value u.1)) p μ := by
    have hed_m' : AEStronglyMeasurable (fun x ↦ edist (f_n x) (f_u x)) μ := by
      simp_rw [ENNReal.edist_eq_max]
      exact ((hm_n.sub (aemeasurable_ofReal_abs_value_top u)).max
        ((aemeasurable_ofReal_abs_value_top u).sub hm_n)).aestronglyMeasurable
    refine eLpNorm_mono_eNorm_ae hed_m' ?_
    filter_upwards [ae_eq_top_iff.mp (Lp.coeFn_sub (W1p.value v) (W1p.value u.1)),
      hφ ▸ W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := p) φ] with x hsub hvn
    rw [hsub, Pi.sub_apply, hvn, eNorm_eq_self, Real.eNorm_eq_ofReal_abs, ENNReal.edist_eq_max]
    refine max_le ?_ ?_
    · rw [← ENNReal.ofReal_sub _ (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _))
    · rw [← ENNReal.ofReal_sub _ (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (by rw [abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub _ _))
  exact h1.le.trans (h3.trans h5)

/-- **Existence of whole-space Schwarz symmetrization and Pólya–Szegő inequality**: for
`1 < p < ∞` and `u : W1p0 μ (⊤ : Opens E) p`, there exists `w : W1p0 μ (⊤ : Opens E) p` agreeing
`μ`-almost everywhere with `(schwarzRearrangement μ (ofReal ∘ |u|)).toReal` and satisfying
`‖W1p.gradient w‖ ≤ ‖W1p.gradient u‖`. -/
theorem exists_wholeSpaceSchwarzSymmetrization
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ (⊤ : Opens E) p) :
    ∃ w : W1p0 μ (⊤ : Opens E) p,
      ⇑(W1p.value w.1) =ᵐ[μ]
        (fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |W1p.value u.1 y|) x).toReal) ∧
      ‖W1p.gradient w.1‖ ≤ ‖W1p.gradient u.1‖ := by
  obtain ⟨v_seq, hv_range, hv_lim⟩ := mem_closure_iff_seq_limit.1
    (show u.1 ∈ closure (range (W1p.ofTestFunctionₗ μ ⊤ p)) by rw [← coe_w1p0Submodule]; exact u.2)
  choose φ hφ using hv_range
  have hstep : ∀ n : ℕ, ∃ w : W1p0 μ (⊤ : Opens E) p,
      ⇑(W1p.value w.1) =ᵐ[μ]
        (fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |(φ n : E → ℝ) y|) x).toReal) ∧
      ‖W1p.gradient w.1‖ ≤ ‖W1p.gradient (v_seq n)‖ := fun n ↦ by
    obtain ⟨w, hw_val, hw_grad⟩ :=
      exists_wholeSpaceSchwarzSymmetrization_testFunction (μ := μ) hp1 hp_top (φ n)
    exact ⟨w, hw_val, hφ n ▸ hw_grad⟩
  choose w_seq hw_val hw_grad using hstep
  let f_u : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |W1p.value u.1 y|
  set g_u : E → ℝ≥0∞ := schwarzRearrangement μ f_u
  set targetFun : E → ℝ := fun x ↦ (g_u x).toReal
  have hg_u_fin : ∀ᵐ x ∂μ, g_u x ≠ ∞ := schwarzRearrangement_ofReal_abs_ae_ne_top hp_top u
  have htarget_mem_μ : MemLp targetFun p μ := by
    have hcongr : eLpNorm targetFun p μ = eLpNorm g_u p μ :=
      eLpNorm_congr_eNorm_ae
        (measurable_schwarzRearrangement μ f_u).ennreal_toReal.aestronglyMeasurable
        (measurable_schwarzRearrangement μ f_u).aestronglyMeasurable
        (hg_u_fin.mono fun x hx ↦ by
          simp [targetFun, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hx, eNorm_eq_self])
    rw [memLp_iff, hcongr, eLpNorm_schwarzRearrangement_ofReal_abs u p]
    exact (memLp_top_iff.mp (Lp.memLp (W1p.value u.1))).eLpNorm_lt_top
  have htarget_mem : MemLp targetFun p (μ.restrict ((⊤ : Opens E) : Set E)) :=
    memLp_top_iff.mpr htarget_mem_μ
  set v_star : Lp ℝ p (μ.restrict ((⊤ : Opens E) : Set E)) := htarget_mem.toLp targetFun
  have hv_ae : (v_star : E → ℝ) =ᵐ[μ] targetFun := ae_eq_top_iff.mp htarget_mem.coeFn_toLp
  have hval_tendsto : Tendsto (fun n ↦ W1p0.valueL (w_seq n)) atTop (𝓝 v_star) := by
    have hval_orig : Tendsto (fun n ↦ ‖W1p.value (v_seq n) - W1p.value u.1‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (by
        simpa only [Function.comp_def, W1p.valueL_apply] using
          (W1p.valueL.continuous.tendsto _).comp hv_lim)
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_sub_value_rearr_le hp_top u (hφ n) (hw_val n) hv_ae) hval_orig)
  have hgrad_lim_all : Tendsto (fun n ↦ ‖W1p.gradient (v_seq n)‖) atTop
      (𝓝 ‖W1p.gradient u.1‖) := by
    simp_rw [← W1p.gradientL_apply]
    exact ((W1p.gradientL (mu := μ) (Omega := (⊤ : Opens E)) (p := p)).continuous.norm.tendsto
      u.1).comp hv_lim
  have hw_bdd : IsBounded (range w_seq) := by
    obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ hval_tendsto)
    obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ hgrad_lim_all)
    refine isBounded_iff_forall_norm_le.2 ⟨C₁ + C₂, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hnorm_le : ‖w_seq n‖ ≤ ‖W1p0.valueL (w_seq n)‖ + ‖W1p.gradient (w_seq n).1‖ := by
      rw [W1p0.valueL_apply]; exact W1p.norm_le_norm_value_add_norm_gradient (w_seq n).1
    exact hnorm_le.trans (add_le_add (hC₁ _ (mem_range_self n))
      ((hw_grad n).trans (by simpa using hC₂ _ (mem_range_self n))))
  obtain ⟨w, ψ, hψ, hw_weak⟩ := W1p0.exists_subseq_tendsto_toWeakSpace hp1 hp_top hw_bdd
  have hw_val_eq : W1p0.valueL w = v_star := by
    apply sub_eq_zero.1; by_contra hne
    obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ (W1p0.valueL w - v_star)
    have heq : L (W1p0.valueL w) = L v_star := tendsto_nhds_unique
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_weak (L.comp W1p0.valueL))
      ((L.continuous.tendsto _).comp (hval_tendsto.comp hψ.tendsto_atTop))
    rw [map_sub, heq, sub_self, RCLike.ofReal_real_eq_id, id_eq] at hL
    exact hne (norm_eq_zero.1 hL.symm)
  have hw_grad_weak : Tendsto
      (fun n ↦ toWeakSpace ℝ (Lp E p (μ.restrict ((⊤ : Opens E) : Set E)))
        (W1p0.gradientL (w_seq (ψ n)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E p (μ.restrict ((⊤ : Opens E) : Set E))) (W1p0.gradientL w))) :=
    tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun L ↦
      tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_weak (L.comp W1p0.gradientL)
  have hgrad_lim := hgrad_lim_all.comp hψ.tendsto_atTop
  refine ⟨w, by rwa [← W1p0.valueL_apply, hw_val_eq], ?_⟩
  calc ‖W1p.gradient w.1‖
      = ‖W1p0.gradientL w‖ := by rw [W1p0.gradientL_apply]
    _ ≤ liminf (fun n ↦ ‖W1p0.gradientL (w_seq (ψ n))‖) atTop :=
        NormedSpace.norm_le_liminf_of_tendsto_weak hw_grad_weak
    _ ≤ liminf (fun n ↦ ‖W1p.gradient (v_seq (ψ n))‖) atTop :=
        liminf_le_liminf
          (.of_forall fun n ↦ by simpa only [W1p0.gradientL_apply] using hw_grad (ψ n))
          (Filter.isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩) hgrad_lim.isCoboundedUnder_ge
    _ = ‖W1p.gradient u.1‖ := hgrad_lim.liminf_eq

/-- **Whole-space Schwarz symmetrization in `W^{1,p}_0(E)`**: for `1 < p < ∞`, maps
`u : W1p0 μ (⊤ : Opens E) p` to the unique element `u* : W1p0 μ (⊤ : Opens E) p` agreeing `μ`-almost
everywhere with `(schwarzRearrangement μ (ofReal ∘ |W1p.value u|)).toReal`. -/
def wholeSpaceSchwarzSymmetrization (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) : W1p0 μ (⊤ : Opens E) p :=
  Classical.choose (exists_wholeSpaceSchwarzSymmetrization hp1 hp_top u)

/-- Definitional formula for `W1p0.wholeSpaceSchwarzSymmetrization`. -/
theorem wholeSpaceSchwarzSymmetrization_def (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    wholeSpaceSchwarzSymmetrization hp1 hp_top u =
      Classical.choose (exists_wholeSpaceSchwarzSymmetrization hp1 hp_top u) := by rfl

/-- The value of `W1p0.wholeSpaceSchwarzSymmetrization hp1 hp_top u` agrees `μ`-almost everywhere
with the real-valued Schwarz rearrangement of `|W1p.value u|`. -/
theorem wholeSpaceSchwarzSymmetrization_value_ae (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    ⇑(W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1) =ᵐ[μ]
      fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |W1p.value u.1 y|) x).toReal :=
  (Classical.choose_spec (exists_wholeSpaceSchwarzSymmetrization hp1 hp_top u)).1

/-- Uniqueness characterization of `W1p0.wholeSpaceSchwarzSymmetrization` by its `μ`-a.e. value. -/
theorem wholeSpaceSchwarzSymmetrization_eq_of_value_ae (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) {w : W1p0 μ (⊤ : Opens E) p}
    (hw : ⇑(W1p.value w.1) =ᵐ[μ]
      fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |W1p.value u.1 y|) x).toReal) :
    wholeSpaceSchwarzSymmetrization hp1 hp_top u = w :=
  Subtype.ext (W1p.ext_value (Lp.ext (ae_eq_top_iff.mpr
    ((wholeSpaceSchwarzSymmetrization_value_ae hp1 hp_top u).trans hw.symm))))

/-- `W1p0.wholeSpaceSchwarzSymmetrization hp1 hp_top u` is nonnegative `μ`-almost everywhere. -/
theorem wholeSpaceSchwarzSymmetrization_nonneg_ae (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    0 ≤ᵐ[μ] ⇑(W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1) :=
  (wholeSpaceSchwarzSymmetrization_value_ae hp1 hp_top u).mono fun _ hx ↦ by
    rw [hx]; exact ENNReal.toReal_nonneg

@[simp, grind =]
theorem wholeSpaceSchwarzSymmetrization_zero (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    wholeSpaceSchwarzSymmetrization hp1 hp_top (0 : W1p0 μ (⊤ : Opens E) p) = 0 := by
  refine wholeSpaceSchwarzSymmetrization_eq_of_value_ae hp1 hp_top 0 ?_
  exact .of_forall fun x ↦ by simp [schwarzRearrangement_def]

@[simp, grind =]
theorem wholeSpaceSchwarzSymmetrization_neg (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    wholeSpaceSchwarzSymmetrization hp1 hp_top (-u) =
      wholeSpaceSchwarzSymmetrization hp1 hp_top u := by
  refine wholeSpaceSchwarzSymmetrization_eq_of_value_ae hp1 hp_top (-u) ?_
  have hneg : ⇑(W1p.value (-u).1) =ᵐ[μ] -⇑(W1p.value u.1) := by
    rw [Submodule.coe_neg]; exact ae_eq_top_iff.mp (W1p.value_neg_ae u.1)
  rw [schwarzRearrangement_congr_ae μ (g := fun y ↦ ENNReal.ofReal |W1p.value u.1 y|)
    (hneg.mono fun y hy ↦ by dsimp only; rw [hy, Pi.neg_apply, abs_neg])]
  exact wholeSpaceSchwarzSymmetrization_value_ae hp1 hp_top u

/-- **Whole-space Pólya–Szegő inequality (gradient `L^p` norm form).** -/
theorem norm_gradient_wholeSpaceSchwarzSymmetrization_le (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    ‖W1p.gradient (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1‖ ≤ ‖W1p.gradient u.1‖ :=
  (Classical.choose_spec (exists_wholeSpaceSchwarzSymmetrization hp1 hp_top u)).2

/-- **Whole-space Pólya–Szegő inequality (`eLpNorm` form).** -/
theorem eLpNorm_gradient_wholeSpaceSchwarzSymmetrization_le (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    eLpNorm (W1p.gradient (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1) p μ ≤
      eLpNorm (W1p.gradient u.1) p μ := by
  have h := norm_gradient_wholeSpaceSchwarzSymmetrization_le hp1 hp_top u
  rw [Lp.norm_def, Lp.norm_def] at h
  have hle := (ENNReal.toReal_le_toReal (Lp.eLpNorm_lt_top _).ne (Lp.eLpNorm_lt_top _).ne).1 h
  rwa [eLpNorm_top_eq, eLpNorm_top_eq] at hle

/-- **Whole-space Pólya–Szegő inequality (Bochner integral form).** -/
theorem integral_norm_gradient_wholeSpaceSchwarzSymmetrization_rpow_le
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ (⊤ : Opens E) p) :
    ∫ x, ‖W1p.gradient (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x‖ ^ p.toReal ∂μ ≤
      ∫ x, ‖W1p.gradient u.1 x‖ ^ p.toReal ∂μ := by
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hle := Real.rpow_le_rpow (norm_nonneg _)
    (norm_gradient_wholeSpaceSchwarzSymmetrization_le hp1 hp_top u) hpr0.le
  rwa [lp_norm_rpow_eq_integral hp_top, lp_norm_rpow_eq_integral hp_top,
    integral_top_eq, integral_top_eq] at hle

/-! ### 2. Equimeasurability, `L^q` Preservation, and Cavalieri / Orlicz Identities -/

private lemma enorm_wholeSpaceSchwarzSymmetrization_ae (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    (fun x ↦ ‖W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x‖ₑ) =ᵐ[μ]
      schwarzRearrangement μ (fun y ↦ ENNReal.ofReal |W1p.value u.1 y|) := by
  filter_upwards [wholeSpaceSchwarzSymmetrization_value_ae hp1 hp_top u,
    schwarzRearrangement_ofReal_abs_ae_ne_top hp_top u] with x hx hfx
  rw [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfx]

/-- **Equimeasurability of `W1p0.wholeSpaceSchwarzSymmetrization u`**: `‖u*‖ₑ` and `‖u‖ₑ` have
identical strict superlevel measures on `(E, μ)`. -/
theorem equimeasurable_wholeSpaceSchwarzSymmetrization (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    Equimeasurable (fun x ↦ ‖W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x‖ₑ) μ
      (fun y ↦ ‖W1p.value u.1 y‖ₑ) μ :=
  (Equimeasurable.of_ae_eq (enorm_wholeSpaceSchwarzSymmetrization_ae hp1 hp_top u)).trans
    ((equimeasurable_iff.2 (addHaar_setOf_lt_schwarzRearrangement μ _)).trans
      (Equimeasurable.of_ae_eq (.of_forall fun y ↦ by simp [Real.eNorm_eq_ofReal_abs])))

/-- **`L^q` seminorm preservation for all `q ∈ [0, ∞]`** (including `q = ∞`) under
`W1p0.wholeSpaceSchwarzSymmetrization`. -/
@[simp, grind =]
theorem eLpNorm_value_wholeSpaceSchwarzSymmetrization (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) (q : ℝ≥0∞) :
    eLpNorm (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1) q μ =
      eLpNorm (W1p.value u.1) q μ :=
  (eLpNorm_congr_eNorm_ae (aestronglyMeasurable_top_iff.mp (Lp.aestronglyMeasurable _))
    (measurable_schwarzRearrangement μ _).aestronglyMeasurable
    ((enorm_wholeSpaceSchwarzSymmetrization_ae hp1 hp_top u).mono fun x hx ↦ by
      rw [eNorm_eq_self]; exact hx)).trans (eLpNorm_schwarzRearrangement_ofReal_abs u q)

/-- **`MemLp` equivalence for all `q ∈ [0, ∞]`** under `W1p0.wholeSpaceSchwarzSymmetrization`. -/
@[simp, grind =]
theorem memLp_value_wholeSpaceSchwarzSymmetrization_iff (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) {q : ℝ≥0∞} :
    MemLp (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1) q μ ↔
      MemLp (W1p.value u.1) q μ := by
  rw [memLp_iff, memLp_iff, eLpNorm_value_wholeSpaceSchwarzSymmetrization hp1 hp_top u q]

/-- **`L^p` value norm preservation** under `W1p0.wholeSpaceSchwarzSymmetrization`. -/
@[simp, grind =]
theorem norm_value_wholeSpaceSchwarzSymmetrization (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    ‖W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1‖ = ‖W1p.value u.1‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_top_eq, eLpNorm_top_eq,
    eLpNorm_value_wholeSpaceSchwarzSymmetrization]

@[simp, grind =]
theorem value_wholeSpaceSchwarzSymmetrization_eq_zero_iff (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ (⊤ : Opens E) p) :
    W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 = 0 ↔ W1p.value u.1 = 0 := by
  rw [← norm_eq_zero, ← norm_eq_zero (a := W1p.value u.1),
    norm_value_wholeSpaceSchwarzSymmetrization]

/-- **Full `H¹` norm contraction** under `W1p0.wholeSpaceSchwarzSymmetrization` at `p = 2`. -/
theorem norm_wholeSpaceSchwarzSymmetrization_two_le
    (hp1 : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞) (u : W1p0 μ (⊤ : Opens E) 2) :
    ‖wholeSpaceSchwarzSymmetrization hp1 hp_top u‖ ≤ ‖u‖ := by
  set uS := wholeSpaceSchwarzSymmetrization hp1 hp_top u
  have hsq : ∀ v : W1p0 μ (⊤ : Opens E) 2,
      ‖v‖ ^ 2 = ‖W1p.value v.1‖ ^ 2 + ‖W1p.gradient v.1‖ ^ 2 := fun v ↦ by
    rw [← Submodule.norm_coe v, ← Submodule.norm_coe v.1,
      Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← W1p.value_coe v.1, ← W1p.gradient_coe v.1]
  have hle_sq : ‖uS‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [hsq uS, hsq u, norm_value_wholeSpaceSchwarzSymmetrization]
    gcongr; exact norm_gradient_wholeSpaceSchwarzSymmetrization_le hp1 hp_top u
  exact le_of_sq_le_sq hle_sq (norm_nonneg u)

/-- **Whole-space extended Cavalieri / Orlicz integral preservation**: for any measurable
`F : ℝ≥0∞ → ℝ≥0∞` satisfying `F 0 = 0`, `∫⁻ x, F ‖u* x‖ₑ ∂μ = ∫⁻ x, F ‖u x‖ₑ ∂μ`. -/
theorem lintegral_comp_enorm_wholeSpaceSchwarzSymmetrization
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ (⊤ : Opens E) p)
    {F : ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) (hF0 : F 0 = 0) :
    ∫⁻ x, F ‖W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x‖ₑ ∂μ =
      ∫⁻ x, F ‖W1p.value u.1 x‖ₑ ∂μ := by
  have heq := equimeasurable_wholeSpaceSchwarzSymmetrization hp1 hp_top u
  have hf_m : AEMeasurable
      (fun x ↦ ‖W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x‖ₑ) μ :=
    (aestronglyMeasurable_top_iff.mp
      (Lp.aestronglyMeasurable (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1)))
      |>.eNorm
  have hg_m : AEMeasurable (fun y ↦ ‖W1p.value u.1 y‖ₑ) μ :=
    (aestronglyMeasurable_top_iff.mp (Lp.aestronglyMeasurable (W1p.value u.1))).eNorm
  refine heq.lintegral_comp_eq_of_map_zero hf_m hg_m (fun c hc ↦ ?_) hF hF0
  rw [heq.measure_setOf_lt_eq c]
  rcases eq_or_ne c ∞ with rfl | hc_top
  · simp
  · have hpr0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
    have hsub : {y : E | c < ‖W1p.value u.1 y‖ₑ} ⊆
        {y : E | c ^ p.toReal ≤ ‖W1p.value u.1 y‖ₑ ^ p.toReal} :=
      fun _ hy ↦ ENNReal.rpow_le_rpow (mem_ofPred_eq.mp hy).le hpr0.le
    have hcheb := (measure_mono hsub).trans (meas_ge_le_lintegral_div (hg_m.pow_const p.toReal)
      (ENNReal.rpow_pos hc hc_top).ne' (ENNReal.rpow_ne_top_of_nonneg hpr0.le hc_top))
    exact ne_top_of_le_ne_top (ENNReal.div_ne_top (lintegral_enorm_value_rpow_ne_top hp_top u)
      (ENNReal.rpow_pos hc hc_top).ne') hcheb

private lemma lintegral_comp_real_wholeSpaceSchwarzSymmetrization
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ (⊤ : Opens E) p)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (hG0 : G 0 = 0) :
    (∫⁻ x, G (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x) ∂μ) =
      ∫⁻ x, G |W1p.value u.1 x| ∂μ := by
  let Φ : ℝ≥0∞ → ℝ≥0∞ := fun t ↦ G t.toReal
  have hΦ_meas : Measurable Φ := hG.comp ENNReal.measurable_toReal
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hG0]
  have h1 : (∫⁻ x, G (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x) ∂μ) =
      ∫⁻ x, Φ ‖W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x‖ₑ ∂μ :=
    lintegral_congr_ae ((wholeSpaceSchwarzSymmetrization_nonneg_ae hp1 hp_top u).mono
      fun x hx ↦ by
        have hxr : (‖W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x‖ₑ).toReal =
            W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x := by
          rw [Real.eNorm_eq_ofReal hx, ENNReal.toReal_ofReal hx]
        dsimp only [Φ]; rw [hxr])
  have h2 : (∫⁻ x, Φ ‖W1p.value u.1 x‖ₑ ∂μ) = ∫⁻ x, G |W1p.value u.1 x| ∂μ :=
    lintegral_congr fun x ↦ by
      have hxr : (‖W1p.value u.1 x‖ₑ).toReal = |W1p.value u.1 x| := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
      dsimp only [Φ]; rw [hxr]
  rw [h1, lintegral_comp_enorm_wholeSpaceSchwarzSymmetrization hp1 hp_top u hΦ_meas hΦ0, h2]

/-- **Whole-space Bochner integrability equivalence** for measurable `F : ℝ → ℝ` with `F 0 = 0`:
`F ∘ u*` is `μ`-integrable if and only if `F ∘ |u|` is `μ`-integrable. -/
theorem integrable_comp_abs_wholeSpaceSchwarzSymmetrization_iff
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ (⊤ : Opens E) p)
    {F : ℝ → ℝ} (hF : Measurable F) (hF0 : F 0 = 0) :
    Integrable (fun x ↦ F (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x)) μ ↔
      Integrable (fun x ↦ F |W1p.value u.1 x|) μ := by
  have hm_star : AEStronglyMeasurable
      (fun x ↦ F (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x)) μ :=
    (hF.comp_aemeasurable (aestronglyMeasurable_top_iff.mp (Lp.aestronglyMeasurable
      (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1))).aemeasurable)
      |>.aestronglyMeasurable
  have hm_u : AEStronglyMeasurable (fun x ↦ F |W1p.value u.1 x|) μ :=
    (hF.comp_aemeasurable (aestronglyMeasurable_top_iff.mp
      (Lp.aestronglyMeasurable (W1p.value u.1))).norm.aemeasurable).aestronglyMeasurable
  have hlin_eq := lintegral_comp_real_wholeSpaceSchwarzSymmetrization hp1 hp_top u
    (G := fun s ↦ ‖F s‖ₑ) hF.eNorm (by simp [hF0])
  simp only [Integrable, hasFiniteIntegral_iff_eNorm]
  rw [hlin_eq]
  exact ⟨fun h ↦ ⟨hm_u, h.2⟩, fun h ↦ ⟨hm_star, h.2⟩⟩

/-- **Whole-space Bochner integral preservation**: for any measurable `F : ℝ → ℝ` with `F 0 = 0`
such that `x ↦ F |u x|` is `μ`-integrable, `∫ x, F (u* x) ∂μ = ∫ x, F |u x| ∂μ`. -/
theorem integral_comp_abs_wholeSpaceSchwarzSymmetrization
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ (⊤ : Opens E) p)
    {F : ℝ → ℝ} (hF : Measurable F) (hF0 : F 0 = 0)
    (hint : Integrable (fun x ↦ F |W1p.value u.1 x|) μ) :
    ∫ x, F (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x) ∂μ =
      ∫ x, F |W1p.value u.1 x| ∂μ := by
  have hint_star :=
    (integrable_comp_abs_wholeSpaceSchwarzSymmetrization_iff hp1 hp_top u hF hF0).mpr hint
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_star,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    lintegral_comp_real_wholeSpaceSchwarzSymmetrization hp1 hp_top u
      (G := fun s ↦ ENNReal.ofReal (F s)) (ENNReal.measurable_ofReal.comp hF) (by simp [hF0]),
    lintegral_comp_real_wholeSpaceSchwarzSymmetrization hp1 hp_top u
      (G := fun s ↦ ENNReal.ofReal (-F s)) (ENNReal.measurable_ofReal.comp hF.neg) (by simp [hF0])]

/-- **Whole-space `r`-th power Bochner integral preservation**: for every `0 < r`,
`∫ x, |u* x| ^ r ∂μ = ∫ x, |u x| ^ r ∂μ`. -/
theorem integral_abs_rpow_wholeSpaceSchwarzSymmetrization
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ (⊤ : Opens E) p) {r : ℝ} (hr : 0 < r) :
    ∫ x, |W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x| ^ r ∂μ =
      ∫ x, |W1p.value u.1 x| ^ r ∂μ := by
  have hm_star : AEStronglyMeasurable
      (fun x ↦ |W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x| ^ r) μ :=
    ((aestronglyMeasurable_top_iff.mp (Lp.aestronglyMeasurable
      (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1))).norm.aemeasurable
        |>.pow_const r).aestronglyMeasurable
  have hm_u : AEStronglyMeasurable (fun x ↦ |W1p.value u.1 x| ^ r) μ :=
    ((aestronglyMeasurable_top_iff.mp
      (Lp.aestronglyMeasurable (W1p.value u.1))).norm.aemeasurable.pow_const r).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r) hm_star,
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r) hm_u]
  congr 1
  have hpt : ∀ a : ℝ, ENNReal.ofReal (|a| ^ r) = ‖a‖ₑ ^ r := fun a ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg a) hr.le, ← Real.eNorm_eq_ofReal_abs]
  simp_rw [hpt]
  exact lintegral_comp_enorm_wholeSpaceSchwarzSymmetrization hp1 hp_top u
    (measurable_id.pow_const r) (ENNReal.zero_rpow_of_pos hr)

/-! ### 3. Radiality and Radial Decreasing Profile -/

/-- **Radial decreasing profile of `W1p0.wholeSpaceSchwarzSymmetrization u`**: `u*` agrees
`μ`-almost everywhere with `x ↦ g ‖x‖` for a nonnegative profile `g : ℝ → ℝ` that is antitone on
`(0, ∞)`. -/
theorem exists_radial_profile_wholeSpaceSchwarzSymmetrization
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ (⊤ : Opens E) p) :
    ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ AntitoneOn g (Ioi 0) ∧
      ⇑(W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1) =ᵐ[μ] fun x ↦ g ‖x‖ := by
  let f : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |W1p.value u.1 y|
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  refine ⟨schwarzRearrangementProfile μ f, schwarzRearrangementProfile_nonneg μ f, ?_, ?_⟩
  · refine schwarzRearrangementProfile_antitoneOn_Ioi μ
      (aemeasurable_ofReal_abs_value_top u) hpr0 ?_
    simpa only [f, Real.eNorm_eq_ofReal_abs] using lintegral_enorm_value_rpow_ne_top hp_top u
  · filter_upwards [wholeSpaceSchwarzSymmetrization_value_ae hp1 hp_top u] with x hx
    rw [hx, schwarzRearrangementProfile_norm]

/-- **Orthogonal invariance in `H¹(E)`**: for `(volume, 2)`, the whole-space Schwarz symmetrization
lies in `TauCeti.w1pRadialSubspace E`. -/
theorem wholeSpaceSchwarzSymmetrization_mem_w1pRadialSubspace
    (hp1 : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞)
    (u : W1p0 (volume : Measure E) (⊤ : Opens E) 2) :
    (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 ∈ w1pRadialSubspace E := by
  rw [mem_w1pRadialSubspace_iff_value_ae]; intro Q
  have hae := wholeSpaceSchwarzSymmetrization_value_ae hp1 hp_top u
  filter_upwards [hae, Q.measurePreserving.quasiMeasurePreserving.ae hae] with x hx hxQ
  rw [hx, hxQ, schwarzRearrangement_eq_of_norm_eq volume _ (Q.norm_map x).symm]

end WholeSpacePolyaSzego

/-! ### 4. Nonlocal Riesz–Choquard Monotonicity under Whole-Space Symmetrization -/

section RieszChoquardMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def cappedNormRpow (b M : ℝ) (z : E) : ℝ := by
  classical exact if z = 0 then M else min (‖z‖ ^ (-b)) M

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cappedNormRpow_antitone {b M : ℝ} (hb : 0 < b) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    cappedNormRpow b M y ≤ cappedNormRpow b M x := by
  classical dsimp only [cappedNormRpow]
  by_cases hx0 : x = 0
  · rw [ite_eq_left hx0]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [ite_eq_right hx0, ite_eq_right (norm_pos_iff.mp (hxpos.trans_le h))]
    exact min_le_min (Real.rpow_le_rpow_of_nonpos hxpos h (neg_nonpos.mpr hb.le)) le_rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_cappedNormRpow {b M : ℝ} (hb : 0 < b) (hM : 0 < M) :
    Continuous (cappedNormRpow (E := E) b M) := by
  classical rw [continuous_iff_continuousAt]; intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    have hEq : cappedNormRpow (E := E) b M =ᶠ[𝓝 0] fun _ ↦ M := by
      filter_upwards [ball_mem_nhds (0 : E) (Real.rpow_pos_of_pos hM (-b⁻¹))] with z hz
      rw [mem_ball_zero_iff] at hz; dsimp only [cappedNormRpow]
      split_ifs with hz0
      · rfl
      · refine min_eq_right ?_
        calc M = (M ^ (-b⁻¹)) ^ (-b) := by
              rw [← Real.rpow_mul hM.le, neg_mul_neg, inv_mul_cancel₀ hb.ne', Real.rpow_one]
          _ ≤ ‖z‖ ^ (-b) := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz0) hz.le
              (neg_nonpos.mpr hb.le)
    exact (continuousAt_congr hEq.symm).mp continuousAt_const
  · have hEq : cappedNormRpow (E := E) b M =ᶠ[𝓝 z₀] fun z ↦ min (‖z‖ ^ (-b)) M := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz₀] with z hz using ite_eq_right hz
    exact (continuousAt_congr hEq.symm).mp ((continuousAt_id.norm.rpow continuousAt_const
      (Or.inl (norm_ne_zero_iff.mpr hz₀))).min continuousAt_const)

private lemma schwarzRearrangement_norm_neg_rpow_eq_of_ne_zero [Nontrivial E] {b : ℝ}
    (hb : 0 < b) {x : E} (hx : x ≠ 0) :
    schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (‖z‖ ^ (-b))) x =
      ENNReal.ofReal (‖x‖ ^ (-b)) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hzero_ae : ∀ᵐ z : E ∂volume, z ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure E)) 0)
  refine le_antisymm (le_of_forall_lt fun t ht ↦ ?_) ?_
  · rw [lt_schwarzRearrangement_iff] at ht
    obtain ⟨z, hz_mem, hz_not⟩ := not_subset.mp fun hsub ↦ ht.not_ge ((measure_mono hsub).trans
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 ‖x‖).le)
    have hnorm : ‖x‖ < ‖z‖ := by simpa only [mem_closedBall_zero_iff, not_le] using hz_not
    exact hz_mem.trans_le (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hxpos hnorm.le (neg_nonpos.mpr hb.le)))
  · set M : ℝ := ‖x‖ ^ (-b) + 1
    have hle_ae : (fun z : E ↦ ENNReal.ofReal (cappedNormRpow b M z)) ≤ᵐ[volume]
        fun z : E ↦ ENNReal.ofReal (‖z‖ ^ (-b)) :=
      hzero_ae.mono fun z hz ↦ by
        classical dsimp only [cappedNormRpow]; rw [ite_eq_right hz]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have hval : ENNReal.ofReal (cappedNormRpow b M x) = ENNReal.ofReal (‖x‖ ^ (-b)) := by
      classical dsimp only [cappedNormRpow]; rw [ite_eq_right hx, min_eq_left (by linarith)]
    rw [← hval, ← MeasureTheory.schwarzRearrangement_eq_of_radial_antitone
      (continuous_cappedNormRpow hb (by positivity)) (fun _ _ hz ↦ cappedNormRpow_antitone hb hz) x]
    exact schwarzRearrangement_mono_ae volume hle_ae x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma schwarzRearrangement_rpow_comm (μ : Measure E) (f : E → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    schwarzRearrangement μ (fun y ↦ f y ^ q) = fun x ↦ schwarzRearrangement μ f x ^ q := by
  ext x; refine eq_of_forall_lt_iff fun t ↦ ?_
  rcases eq_or_ne t ∞ with rfl | ht_top
  · simp
  · rw [lt_schwarzRearrangement_iff]
    have hiff : ∀ a : ℝ≥0∞, t < a ^ q ↔ t ^ q⁻¹ < a := fun a ↦
      ⟨fun hta ↦ by simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne'] using
          ENNReal.rpow_lt_rpow hta (inv_pos.mpr hq),
       fun hta ↦ by simpa [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne'] using
          ENNReal.rpow_lt_rpow hta hq⟩
    simp_rw [hiff]; rw [← lt_schwarzRearrangement_iff]

private lemma choquardPairing_eq_toReal_lintegral_and_ne_top {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) {g : E → ℝ}
    (hg_nn : 0 ≤ᵐ[volume] g) (hg_mem : MemLp g (hlsExp E α) volume) :
    choquardPairing volume α g g =
      (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (g x) * ENNReal.ofReal (‖x - y‖ ^ (α - (finrank ℝ E : ℝ))) *
          ENNReal.ofReal (g y)).toReal ∧
    (∫⁻ x : E, ∫⁻ y : E,
      ENNReal.ofReal (g x) * ENNReal.ofReal (‖x - y‖ ^ (α - (finrank ℝ E : ℝ))) *
        ENNReal.ofReal (g y)) ≠ ∞ := by
  let g₀ : E → ℝ := fun x ↦ max (hg_mem.aestronglyMeasurable.mk g x) 0
  have hg₀_nn : ∀ x, 0 ≤ g₀ x := fun _ ↦ le_max_right _ _
  have hg_ae : g =ᵐ[volume] g₀ := by
    filter_upwards [hg_mem.aestronglyMeasurable.ae_eq_mk, hg_nn] with x hx hnn
    have hnn' : 0 ≤ g x := hnn; dsimp only [g₀]; rw [← hx, max_eq_left hnn']
  have hprod_int := integrable_prod_rieszKernel_mul hα₀ hαN (hg_mem.ae_eq hg_ae)
    (hg_mem.ae_eq hg_ae)
  let F : E × E → ℝ := fun xy ↦ ‖xy.1 - xy.2‖ ^ (α - (finrank ℝ E : ℝ)) * (g₀ xy.1 * g₀ xy.2)
  have hF_nn : 0 ≤ᵐ[volume.prod volume] F := .of_forall fun xy ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (hg₀_nn xy.1) (hg₀_nn xy.2))
  have hlin_congr :
      (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (g x) * ENNReal.ofReal (‖x - y‖ ^ (α - (finrank ℝ E : ℝ))) *
          ENNReal.ofReal (g y)) = ∫⁻ xy : E × E, ENNReal.ofReal (F xy) ∂(volume.prod volume) := by
    have h1 :
        (∫⁻ x : E, ∫⁻ y : E,
          ENNReal.ofReal (g x) * ENNReal.ofReal (‖x - y‖ ^ (α - (finrank ℝ E : ℝ))) *
            ENNReal.ofReal (g y)) =
        ∫⁻ x : E, ∫⁻ y : E,
          ENNReal.ofReal (g₀ x) * ENNReal.ofReal (‖x - y‖ ^ (α - (finrank ℝ E : ℝ))) *
            ENNReal.ofReal (g₀ y) :=
      lintegral_congr_ae (hg_ae.mono fun x hx ↦
        lintegral_congr_ae (hg_ae.mono fun y hy ↦ by dsimp only; rw [hx, hy]))
    have hpt : ∀ xy : E × E,
        ENNReal.ofReal (g₀ xy.1) * ENNReal.ofReal (‖xy.1 - xy.2‖ ^ (α - (finrank ℝ E : ℝ))) *
          ENNReal.ofReal (g₀ xy.2) = ENNReal.ofReal (F xy) := fun xy ↦ by
      dsimp only [F]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_mul (hg₀_nn xy.1)]; ring
    have hm_F := ENNReal.measurable_ofReal.comp_aemeasurable
      hprod_int.aestronglyMeasurable.aemeasurable
    rw [h1, ← lintegral_congr hpt,
      lintegral_prod _ (hm_F.congr (.of_forall fun xy ↦ (hpt xy).symm))]
  have hfin := ((hasFiniteIntegral_iff_ofReal hF_nn).mp hprod_int.hasFiniteIntegral).ne
  refine ⟨?_, hlin_congr ▸ hfin⟩
  rw [choquardPairing_congr_ae hg_ae hg_ae, choquardPairing_def, hlin_congr,
    ← integral_eq_lintegral_of_nonneg_ae hF_nn hprod_int.aestronglyMeasurable,
    integral_prod F hprod_int]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [F]; rw [rieszBochner_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

/-- **Nonlocal Riesz–Choquard monotonicity under whole-space Schwarz symmetrization**: for
`1 < p < ∞`, `0 < α < finrank ℝ E`, `0 < q`, and `u : W1p0 volume (⊤ : Opens E) p` with
`|u| ^ q ∈ L^{2N/(N+α)}(E)`, replacing `u` by `u*` increases the symmetric Choquard energy:
`choquardPairing volume α (|u| ^ q) (|u| ^ q) ≤ choquardPairing volume α (u* ^ q) (u* ^ q)`. -/
theorem choquardPairing_le_wholeSpaceSchwarzSymmetrization
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {α q : ℝ} (hα₀ : 0 < α) (hαN : α < finrank ℝ E) (hq : 0 < q)
    (u : W1p0 (volume : Measure E) (⊤ : Opens E) p)
    (hmem : MemLp (fun x ↦ |W1p.value u.1 x| ^ q) (hlsExp E α) volume) :
    choquardPairing volume α (fun x ↦ |W1p.value u.1 x| ^ q) (fun x ↦ |W1p.value u.1 x| ^ q) ≤
      choquardPairing volume α
        (fun x ↦ W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x ^ q)
        (fun x ↦ W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 x ^ q) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp (hα₀.trans hαN))
  set uS := wholeSpaceSchwarzSymmetrization hp1 hp_top u
  let g_u : E → ℝ := fun x ↦ |W1p.value u.1 x| ^ q
  let g_star : E → ℝ := fun x ↦ W1p.value uS.1 x ^ q
  have hq_enn0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hdiv_eq : (hlsExp E α * ENNReal.ofReal q) / ENNReal.ofReal q = hlsExp E α := by
    rw [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hq_enn0 ENNReal.ofReal_ne_top, mul_one]
  have hm_u := aestronglyMeasurable_top_iff.mp (Lp.aestronglyMeasurable (W1p.value u.1))
  have hmem_base : MemLp (W1p.value u.1) (hlsExp E α * ENNReal.ofReal q) volume :=
    (memLp_norm_rpow_iff hm_u hq_enn0 ENNReal.ofReal_ne_top).mp
      (by simpa only [hdiv_eq, ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using hmem)
  have hmem_star_abs : MemLp (fun x ↦ |W1p.value uS.1 x| ^ q) (hlsExp E α) volume := by
    have h1 := ((memLp_value_wholeSpaceSchwarzSymmetrization_iff hp1 hp_top u).mpr
      hmem_base).norm_rpow_div (ENNReal.ofReal q)
    simpa only [hdiv_eq, ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using h1
  have hg_star_nn : 0 ≤ᵐ[volume] g_star :=
    (wholeSpaceSchwarzSymmetrization_nonneg_ae hp1 hp_top u).mono fun _ hx ↦
      Real.rpow_nonneg hx q
  have hmem_star : MemLp g_star (hlsExp E α) volume :=
    hmem_star_abs.ae_eq ((wholeSpaceSchwarzSymmetrization_nonneg_ae hp1 hp_top u).mono
      fun x hx ↦ by dsimp only [g_star]; rw [abs_of_nonneg hx])
  obtain ⟨h_eq_u, -⟩ := choquardPairing_eq_toReal_lintegral_and_ne_top hα₀ hαN
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) hmem
  obtain ⟨h_eq_star, h_fin_star⟩ := choquardPairing_eq_toReal_lintegral_and_ne_top hα₀ hαN
    hg_star_nn hmem_star
  rw [h_eq_u, h_eq_star]; refine ENNReal.toReal_mono h_fin_star ?_
  set b : ℝ := (finrank ℝ E : ℝ) - α
  have hb : 0 < b := sub_pos.mpr hαN
  have hexp_eq : α - (finrank ℝ E : ℝ) = -b := by dsimp only [b]; ring
  have hm_fu : AEMeasurable (fun z : E ↦ ENNReal.ofReal (g_u z)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hmem.aestronglyMeasurable.aemeasurable
  have hm_ker : AEMeasurable (fun z : E ↦ ENNReal.ofReal (‖z‖ ^ (α - (finrank ℝ E : ℝ)))) volume :=
    (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)).aemeasurable
  refine (MeasureTheory.lintegral_riesz_le_schwarzRearrangement hm_fu hm_ker hm_fu).trans_eq ?_
  have hrearr_fu : schwarzRearrangement volume (fun z : E ↦ ENNReal.ofReal (g_u z)) =ᵐ[volume]
      fun x : E ↦ ENNReal.ofReal (g_star x) := by
    have hpow : (fun z : E ↦ ENNReal.ofReal (g_u z)) =
        fun z : E ↦ (ENNReal.ofReal |W1p.value u.1 z|) ^ q :=
      funext fun _ ↦ (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le).symm
    rw [hpow, schwarzRearrangement_rpow_comm volume _ hq]
    filter_upwards [wholeSpaceSchwarzSymmetrization_value_ae hp1 hp_top u,
      schwarzRearrangement_ofReal_abs_ae_ne_top hp_top u] with x hx hfin_x
    dsimp only [g_star]
    rw [hx, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
      ENNReal.ofReal_toReal hfin_x]
  refine lintegral_congr_ae (hrearr_fu.mono fun x hx ↦ ?_)
  have hx_ne : ∀ᵐ y : E ∂volume, x - y ≠ 0 := by
    have hnull : volume {y : E | x - y = 0} = 0 := by
      rw [show {y : E | x - y = 0} = {x} by ext y; simp [sub_eq_zero, eq_comm]]
      exact measure_singleton x
    exact compl_mem_ae_iff.mpr hnull
  refine lintegral_congr_ae ?_
  filter_upwards [hx_ne, hrearr_fu] with y hxy hy
  have hker : schwarzRearrangement volume
      (fun z : E ↦ ENNReal.ofReal (‖z‖ ^ (α - (finrank ℝ E : ℝ)))) (x - y) =
      ENNReal.ofReal (‖x - y‖ ^ (α - (finrank ℝ E : ℝ))) := by
    simp_rw [hexp_eq]; exact schwarzRearrangement_norm_neg_rpow_eq_of_ne_zero hb hxy
  rw [hx, hker, hy]

end RieszChoquardMonotonicity

/-! ### 5. Three-Dimensional `H¹(ℝ³)` Specializations and Non-Vacuity Witness -/

section Fin3Specializations

/-- **Radiality in `H¹(ℝ³)`**: on `EuclideanSpace ℝ (Fin 3)` with `(volume, 2)`, the whole-space
Schwarz symmetrization satisfies `TauCeti.IsRadialW1p`. -/
theorem isRadialW1p_wholeSpaceSchwarzSymmetrization
    (hp1 : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞)
    (u : W1p0 (volume : Measure ℝ³) (⊤ : Opens ℝ³) 2) :
    IsRadialW1p (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 :=
  (isRadialW1p_iff_value_ae _).mpr fun Q ↦ ((mem_w1pRadialSubspace_iff_value_ae.mp
    (wholeSpaceSchwarzSymmetrization_mem_w1pRadialSubspace hp1 hp_top u)) Q).symm

private lemma memLp_sq_hlsExp_fin3 {α : ℝ} (hα₀ : 0 < α) (hα3 : α < 3)
    (u : W1p0 (volume : Measure ℝ³) (⊤ : Opens ℝ³) 2) :
    MemLp (fun x : ℝ³ ↦ |(W1p.value u.1 : ℝ³ → ℝ) x| ^ (2 : ℝ)) (hlsExp ℝ³ α) volume := by
  set r : ℝ := 12 / (3 + α)
  have hden : 0 < 3 + α := add_pos (by positivity) hα₀
  have hmem_r : MemLp (W1p.value u.1 : ℝ³ → ℝ) (ENNReal.ofReal r) volume :=
    memLp_value_of_two_le_le_six ((le_div_iff₀ hden).mpr (by linarith))
      ((div_le_iff₀ hden).mpr (by linarith)) u.1
  have hexp_eq : ENNReal.ofReal r / 2 = hlsExp ℝ³ α := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    have hdiv : r / 2 = 2 * 3 / (3 + α) := by
      dsimp only [r]; rw [div_div, mul_comm (3 + α) 2, ← div_div]; norm_num
    rw [hlsExp_def, finrank_euclideanSpace_fin, Nat.cast_ofNat, h2,
      ← ENNReal.ofReal_div_of_pos zero_lt_two, hdiv]
  have h1 : MemLp (fun x : ℝ³ ↦ ‖(W1p.value u.1 : ℝ³ → ℝ) x‖ ^ (2 : ℝ≥0∞).toReal)
      (ENNReal.ofReal r / 2) volume := hmem_r.norm_rpow_div 2
  rw [hexp_eq, ENNReal.toReal_ofNat] at h1
  exact h1.congr_norm (((aestronglyMeasurable_top_iff.mp
    (Lp.aestronglyMeasurable (W1p.value u.1))).norm.aemeasurable.pow_const 2).aestronglyMeasurable)
    (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs])

/-- **`H¹(ℝ³)` Riesz–Choquard monotonicity without `MemLp` hypotheses**: for every `0 < α < 3` and
`u : W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2`, Sobolev interpolation yields
`choquardPairing volume α (u²) (u²) ≤ choquardPairing volume α ((u*)²) ((u*)²)`. -/
theorem choquardPairing_sq_le_wholeSpaceSchwarzSymmetrization_fin3
    (hp1 : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞) {α : ℝ} (hα₀ : 0 < α) (hα3 : α < 3)
    (u : W1p0 (volume : Measure ℝ³) (⊤ : Opens ℝ³) 2) :
    choquardPairing (volume : Measure ℝ³) α (fun x : ℝ³ ↦ (W1p.value u.1 : ℝ³ → ℝ) x ^ 2)
        (fun x : ℝ³ ↦ (W1p.value u.1 : ℝ³ → ℝ) x ^ 2) ≤
      choquardPairing (volume : Measure ℝ³) α
        (fun x : ℝ³ ↦ (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 :
          ℝ³ → ℝ) x ^ 2)
        (fun x : ℝ³ ↦ (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 :
          ℝ³ → ℝ) x ^ 2) := by
  have hαN : α < (finrank ℝ ℝ³ : ℝ) := by rwa [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have hsq_abs : ∀ a : ℝ, a ^ 2 = |a| ^ (2 : ℝ) := fun a ↦ by rw [Real.rpow_two, sq_abs]
  refine (choquardPairing_congr_ae (g₂ := fun x : ℝ³ ↦ |(W1p.value u.1 : ℝ³ → ℝ) x| ^ (2 : ℝ))
    (h₂ := fun x : ℝ³ ↦ |(W1p.value u.1 : ℝ³ → ℝ) x| ^ (2 : ℝ))
    (.of_forall fun _ ↦ hsq_abs _) (.of_forall fun _ ↦ hsq_abs _)).le.trans ?_
  exact (choquardPairing_le_wholeSpaceSchwarzSymmetrization hp1 hp_top hα₀ hαN
    two_pos u (memLp_sq_hlsExp_fin3 hα₀ hα3 u)).trans
    (choquardPairing_congr_ae (.of_forall fun _ ↦ Real.rpow_two _)
      (.of_forall fun _ ↦ Real.rpow_two _)).le

/-- **Coulomb (`α = 2`) Hartree / Choquard monotonicity in `H¹(ℝ³)`.** -/
theorem choquardPairing_two_sq_le_wholeSpaceSchwarzSymmetrization_fin3
    (hp1 : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞)
    (u : W1p0 (volume : Measure ℝ³) (⊤ : Opens ℝ³) 2) :
    choquardPairing (volume : Measure ℝ³) 2 (fun x : ℝ³ ↦ (W1p.value u.1 : ℝ³ → ℝ) x ^ 2)
        (fun x : ℝ³ ↦ (W1p.value u.1 : ℝ³ → ℝ) x ^ 2) ≤
      choquardPairing (volume : Measure ℝ³) 2
        (fun x : ℝ³ ↦ (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 :
          ℝ³ → ℝ) x ^ 2)
        (fun x : ℝ³ ↦ (W1p.value (wholeSpaceSchwarzSymmetrization hp1 hp_top u).1 :
          ℝ³ → ℝ) x ^ 2) :=
  choquardPairing_sq_le_wholeSpaceSchwarzSymmetrization_fin3 hp1 hp_top two_pos (by norm_num) u

private lemma exists_fin3_w1p0_value_ne_zero :
    ∃ u : W1p0 (volume : Measure ℝ³) (⊤ : Opens ℝ³) 2, W1p.value u.1 ≠ 0 :=
  W1p0.exists_value_ne_zero (mu := (volume : Measure ℝ³)) (Omega := (⊤ : Opens ℝ³)) (p := 2)
    ⟨0, trivial⟩

/-- **Non-vacuity witness on `ℝ³`**: there exists a nonzero `u ∈ W^{1,2}_0(ℝ³)` whose whole-space
Schwarz symmetrization `u*` is nonzero, radial, satisfies Pólya–Szegő, and increases Coulomb
Choquard energy. -/
theorem exists_nonzero_wholeSpaceSchwarzSymmetrization :
    let hp1 : (1 : ℝ≥0∞) < 2 := ENNReal.coe_lt_coe.mpr one_lt_two
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    ∃ u : W1p0 (volume : Measure ℝ³) (⊤ : Opens ℝ³) 2,
      let uS := wholeSpaceSchwarzSymmetrization hp1 hp_top u
      W1p.value u.1 ≠ 0 ∧ W1p.value uS.1 ≠ 0 ∧ IsRadialW1p uS.1 ∧
      ‖W1p.gradient uS.1‖ ≤ ‖W1p.gradient u.1‖ ∧
      choquardPairing (volume : Measure ℝ³) 2 (fun x : ℝ³ ↦ (W1p.value u.1 : ℝ³ → ℝ) x ^ 2)
        (fun x : ℝ³ ↦ (W1p.value u.1 : ℝ³ → ℝ) x ^ 2) ≤
      choquardPairing (volume : Measure ℝ³) 2 (fun x : ℝ³ ↦ (W1p.value uS.1 : ℝ³ → ℝ) x ^ 2)
        (fun x : ℝ³ ↦ (W1p.value uS.1 : ℝ³ → ℝ) x ^ 2) := by
  intro hp1 hp_top
  exact exists_fin3_w1p0_value_ne_zero.elim fun u hu ↦
    ⟨u, hu, mt (value_wholeSpaceSchwarzSymmetrization_eq_zero_iff hp1 hp_top u).mp hu,
      isRadialW1p_wholeSpaceSchwarzSymmetrization hp1 hp_top u,
      norm_gradient_wholeSpaceSchwarzSymmetrization_le hp1 hp_top u,
      choquardPairing_two_sq_le_wholeSpaceSchwarzSymmetrization_fin3 hp1 hp_top u⟩

end Fin3Specializations
end TauCeti.W1p0
end
