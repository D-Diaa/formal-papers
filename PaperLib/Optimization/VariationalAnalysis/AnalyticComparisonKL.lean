/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
public import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
public import Mathlib.Analysis.Analytic.Basic

import PaperLib.Analysis.AnalyticOMinimality.AnalyticPowerField
import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Compact Definable and Real-Analytic Comparison Łojasiewicz Inequalities

This module establishes the Bierstone–Milman compact comparison Łojasiewicz inequality under
standard Lean axioms via o-minimal definability in $\mathbb{R}_{\mathrm{an}}$ and Miller's
power-law valuation theorem
(`Real.OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded`):

1. **O-Minimal Curve Asymptotics and Compact Analytic Definability**:
   Fiber infimum definability (`isDefinableFun_fiber_sInf_pi`), definable Skolem curve selection
   (`exists_skolem_curve_of_fiber_sInf_pi`), Miller power-law curve lower bounds
   (`exists_rpow_lb_of_curve_ineq`, `tendsto_mul_deriv_nhdsGT_zero_of_bounded`), and finite
   compact-box gluing for functions real-analytic on a neighborhood of a compact set
   (`isDefinableFun_of_isCompact_of_analyticOnNhd`).
2. **Compact Definable and Real-Analytic Comparison Łojasiewicz Inequality**:
   If `K ⊆ Fin n → ℝ` is compact, nonempty, and definable in a polynomially bounded o-minimal
   structure `D`, and `f, g : (Fin n → ℝ) → ℝ` are continuous and `D`-definable on `K` with
   `{x ∈ K | f x = 0} ⊆ {x ∈ K | g x = 0}`, then there exist `c > 0` and `ρ > 0` (and `p ≥ 1`
   when `f, g ≥ 0` on `K`) such that `c * |g x| ^ ρ ≤ |f x|` for all `x ∈ K`. Specializing to
   $\mathbb{R}_{\mathrm{an}}$ yields the comparison Łojasiewicz inequality for pairs of
   real-analytic functions on closed Euclidean balls `Metric.closedBall x₀ R` (`R > 0`) in any
   finite-dimensional real inner product space.
3. **Non-Vacuity and Smooth Sharpness Witnesses**:
   Non-semialgebraic real-analytic comparison witness
   `exists_nontrivial_analytic_comparison_lojasiewicz` and $C^\infty$ flat comparison failure
   witness `exists_nontrivial_smooth_not_compact_comparison_lojasiewicz`.

## Main declarations

- `VariationalAnalysis.tendsto_mul_deriv_nhdsGT_zero_of_bounded`,
  `VariationalAnalysis.isDefinableFun_fiber_sInf_pi`,
  `VariationalAnalysis.exists_skolem_curve_of_fiber_sInf_pi`,
  `VariationalAnalysis.exists_rpow_lb_of_curve_ineq`,
  `VariationalAnalysis.closedBall_eq_compactBox_pi`,
  `VariationalAnalysis.isDefinableFun_of_isCompact_of_analyticOnNhd`,
  `VariationalAnalysis.exists_open_analyticOnNhd_of_isCompact`: o-minimal curve asymptotics and
  compact analytic definability bridges.
- `VariationalAnalysis.exists_rpow_le_of_isCompact_definable`,
  `VariationalAnalysis.exists_abs_rpow_le_of_isCompact_definable`,
  `VariationalAnalysis.exists_rpow_le_of_analyticOn_closedBall`,
  `VariationalAnalysis.exists_abs_rpow_le_of_analyticOn_closedBall`: compact definable and
  real-analytic comparison Łojasiewicz inequalities.
- `VariationalAnalysis.exists_nontrivial_analytic_comparison_lojasiewicz`,
  `VariationalAnalysis.exists_nontrivial_smooth_not_compact_comparison_lojasiewicz`: non-vacuity
  and smoothness sharpness witnesses.
-/

@[expose] public section

open Filter Set Real.OMinimalStructure FirstOrder.Language MvPolynomial
open scoped Topology ContDiff

namespace VariationalAnalysis

/-! ### O-Minimal Calculus, Compact Analytic Gluing, and Curve Asymptotics -/

section OMinimalCurveHelpers

private lemma isEventuallyDefinableFun_inv {D : Real.OMinimalStructure} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ f (u 0))) :
    D.IsEventuallyDefinableFun (fun u ↦ f u⁻¹) := by
  let U : Set (Fin 1 → ℝ) := {u | δ₀⁻¹ < u 0}
  have hU : D.IsDefinable U := IsDefinable.const_lt_coord D δ₀⁻¹ 0
  have hinv : D.IsDefinableMap U (fun u : Fin 1 → ℝ ↦ ![(u 0)⁻¹]) :=
    ⟨hU, fun i ↦ by
      fin_cases i
      exact (IsDefinableFun.proj hU 0).inv fun _ hu ↦ ((inv_pos.2 hδ₀).trans hu).ne'⟩
  refine ⟨δ₀⁻¹, hf.comp_map hinv fun _ hu ↦ ?_⟩
  have hpos : (0 : ℝ) < _ := (inv_pos.2 hδ₀).trans hu
  exact ⟨inv_pos.2 hpos, (inv_lt_comm₀ hpos hδ₀).2 hu⟩

private lemma eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun
    {D : Real.OMinimalStructure} {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f) :
    (∀ᶠ u in atTop, f u = 0) ∨ (∀ᶠ u in atTop, f u ≠ 0) := by
  obtain ⟨a, ha⟩ := hf
  let M : ℝ := max a 0 + 1
  have hM : 0 < M := by positivity
  have haM : a < M := (le_max_left a 0).trans_lt (lt_add_one _)
  let U : Set (Fin 1 → ℝ) := {t | 0 < t 0 ∧ t 0 < M⁻¹}
  have hU : D.IsDefinable U :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 M⁻¹)
  have hinv_map : D.IsDefinableMap U (fun t : Fin 1 → ℝ ↦ ![(t 0)⁻¹]) :=
    ⟨hU, fun i ↦ by fin_cases i; exact (IsDefinableFun.proj hU 0).inv fun _ h ↦ h.1.ne'⟩
  have hf_inv : D.IsDefinableFun U (fun t ↦ f (t 0)⁻¹) :=
    ha.comp_map hinv_map fun _ ht ↦ haM.trans ((lt_inv_comm₀ ht.1 hM).mp ht.2)
  have hZ : D.IsDefinable {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0} :=
    IsDefinable.eq_fun hf_inv (IsDefinableFun.const hU 0)
  obtain ⟨δ, hδ, hsub | hdisj⟩ :=
    (hZ.isFiniteUnionOfPointsAndIntervals_fin_one).exists_Ioc_subset_or_disjoint_Ioo zero_lt_one
  · left
    refine (eventually_gt_atTop δ⁻¹).mono fun u hu ↦ ?_
    have hu_pos : 0 < u := (inv_pos.2 hδ.1).trans hu
    have hmem := hsub ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ.1).2 hu⟩
    simpa only [mem_ofPred_eq, Matrix.cons_val_zero, inv_inv] using hmem.2
  · right
    refine (eventually_gt_atTop (max M δ⁻¹)).mono fun u hu h0 ↦ ?_
    have huM : M < u := (le_max_left _ _).trans_lt hu
    have huδ : δ⁻¹ < u := (le_max_right _ _).trans_lt hu
    have hu_pos : 0 < u := hM.trans huM
    exact Set.disjoint_left.1 hdisj ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ.1).2 huδ⟩ (by
      simp only [mem_ofPred_eq, U, Matrix.cons_val_zero, inv_inv]
      exact ⟨⟨inv_pos.2 hu_pos, inv_strictAnti₀ hM huM⟩, h0⟩)

private lemma tendsto_mul_deriv_zero_of_bounded_isEventuallyDefinableFun
    {D : Real.OMinimalStructure} (hPoly : D.IsPolynomiallyBounded)
    {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f)
    (hbdd : ∃ M : ℝ, ∀ᶠ u in atTop, |f u| ≤ M) :
    ∃ a > (0 : ℝ), (∀ u > a, DifferentiableAt ℝ f u) ∧
      Tendsto (fun u ↦ u * deriv f u) atTop (𝓝 0) := by
  rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hf with hzero | hne
  · obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 hzero
    let a : ℝ := max a₀ 0 + 1
    have hda : ∀ u > a, HasDerivAt f 0 u := fun u hu ↦ by
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact ha₀ v (by rw [mem_Ioi] at hv; dsimp [a] at hv; linarith [le_max_left a₀ 0])
    refine ⟨a, by positivity, fun u hu ↦ (hda u hu).differentiableAt,
      tendsto_const_nhds.congr' ((eventually_gt_atTop a).mono fun u hu ↦ by
        dsimp only; rw [(hda u hu).deriv, mul_zero])⟩
  · obtain ⟨a, ha_pos, f', _, hf'_deriv, e, ⟨c, ⟨_, hc_ne, hpow, _, hlog⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded hPoly hf hne
    have he_le : e ≤ 0 := by
      by_contra! he_pos
      obtain ⟨M, hM⟩ := hbdd
      have hc_half : 0 < |c| / 2 := half_pos (abs_pos.2 hc_ne)
      have hev1 : ∀ᶠ u in atTop, |c| / 2 < |f u * u ^ (-e)| :=
        hpow.abs.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.2 hc_ne)))
      have hev2 : ∀ᶠ u in atTop, (|M| + 1) / (|c| / 2) < u ^ e :=
        (tendsto_rpow_atTop he_pos).eventually (eventually_gt_atTop _)
      obtain ⟨u, hu_pos, h1, h2, h3⟩ :=
        ((eventually_gt_atTop (0 : ℝ)).and (hev1.and (hev2.and hM))).exists
      have hfu : |f u| = |f u * u ^ (-e)| * u ^ e := by
        rw [abs_mul, mul_assoc, abs_of_pos (Real.rpow_pos_of_pos hu_pos (-e)),
          ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hgt : |M| + 1 < |f u| := by
        rw [hfu]
        have hmul := mul_lt_mul'' h1 h2 hc_half.le (by positivity)
        rwa [mul_div_cancel₀ _ hc_half.ne'] at hmul
      linarith [le_abs_self M]
    have hlim_u : Tendsto (fun u ↦ u * f' u) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le he_le with rfl | he_neg
      · have hmul := hlog.mul (by simpa using hpow : Tendsto f atTop (𝓝 c))
        rw [zero_mul] at hmul
        exact hmul.congr' (hne.mono fun u hu ↦ div_mul_cancel₀ _ hu)
      · have hrpow0 : Tendsto (fun u : ℝ ↦ u ^ e) atTop (𝓝 0) := by
          simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.2 he_neg)
        have hf_lim : Tendsto f atTop (𝓝 0) := by
          have hprod := hpow.mul hrpow0
          rw [mul_zero] at hprod
          refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
          rw [mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, mul_one]
        have hmul := hlog.mul hf_lim
        rw [mul_zero] at hmul
        exact hmul.congr' (hne.mono fun u hu ↦ div_mul_cancel₀ _ hu)
    refine ⟨a, ha_pos, fun u hu ↦ (hf'_deriv u hu).differentiableAt,
      hlim_u.congr' ((eventually_gt_atTop a).mono fun u hu ↦ by
        dsimp only; rw [(hf'_deriv u hu).deriv])⟩

/-- Any bounded scalar curve definable on `(0, δ₀)` in a polynomially bounded o-minimal structure
is differentiable on `(0, δ₁)` for some `δ₁ ∈ (0, δ₀)` and satisfies `t * deriv γ t → 0` as
`t → 0⁺`. -/
theorem tendsto_mul_deriv_nhdsGT_zero_of_bounded
    {D : Real.OMinimalStructure} (hPoly : D.IsPolynomiallyBounded)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {γ : ℝ → ℝ}
    (hγ_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0)))
    (hbdd : ∃ M : ℝ, ∀ t ∈ Set.Ioo 0 δ₀, |γ t| ≤ M) :
    ∃ δ₁ ∈ Set.Ioo 0 δ₀, (∀ t ∈ Set.Ioo 0 δ₁, DifferentiableAt ℝ γ t) ∧
      Tendsto (fun t ↦ t * deriv γ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨a, ha_pos, hdiff_f, hlim_f⟩ :=
    tendsto_mul_deriv_zero_of_bounded_isEventuallyDefinableFun hPoly
      (isEventuallyDefinableFun_inv hδ₀ hγ_def)
      ⟨M, (eventually_gt_atTop δ₀⁻¹).mono fun u hu ↦
        hM u⁻¹ ⟨inv_pos.2 ((inv_pos.2 hδ₀).trans hu),
          (inv_lt_comm₀ ((inv_pos.2 hδ₀).trans hu) hδ₀).2 hu⟩⟩
  let δ₁ : ℝ := min (δ₀ / 2) (a⁻¹ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (half_pos (inv_pos.2 ha_pos))
  have hδ₁_lt : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ₁_inv : δ₁ < a⁻¹ := (min_le_right _ _).trans_lt (half_lt_self (inv_pos.2 ha_pos))
  have hchain : ∀ t ∈ Set.Ioo 0 δ₁,
      HasDerivAt γ (deriv (fun u ↦ γ u⁻¹) t⁻¹ * (-(t ^ 2)⁻¹)) t := fun t ht ↦ by
    have hta : a < t⁻¹ := (lt_inv_comm₀ ha_pos ht.1).2 (ht.2.trans hδ₁_inv)
    refine (((hdiff_f t⁻¹ hta).hasDerivAt).comp t
      (hasDerivAt_inv ht.1.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with r hr; simp [Function.comp_apply]
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, fun t ht ↦ (hchain t ht).differentiableAt, ?_⟩
  have hneg :
      Tendsto (fun t : ℝ ↦ -(t⁻¹ * deriv (fun u ↦ γ u⁻¹) t⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using (hlim_f.comp tendsto_inv_nhdsGT_zero).neg
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with t ht
  rw [(hchain t ht).deriv]; field_simp [ht.1.ne']

/-- First-order definability of the fiber infimum `t ↦ sInf {gNorm x | (t, x) ∈ A}` on
`(0, δ₀)` for any `D`-definable relation `A ⊆ ℝ × ℝ^n` and nonnegative `D`-definable function
`gNorm`. -/
theorem isDefinableFun_fiber_sInf_pi {D : Real.OMinimalStructure} {n : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (1 + n) → ℝ)} {B : Set (Fin n → ℝ)} {gNorm : (Fin n → ℝ) → ℝ}
    (hA : D.IsDefinable A) (hB : D.IsDefinable B)
    (hAB : ∀ w ∈ A, splitRight w ∈ B)
    (hgNorm : D.IsDefinableFun B gNorm)
    (hgNorm_nn : ∀ x ∈ B, 0 ≤ gNorm x)
    (hsub : ∀ t ∈ Set.Ioo 0 δ₀, ∃ x : Fin n → ℝ, Fin.append ![t] x ∈ A) :
    D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀}
      (fun u ↦ sInf {r : ℝ | ∃ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A ∧ r = gNorm x}) := by
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  let σA₁ : Fin (1 + n) → Fin (2 + n) :=
    Fin.addCases (fun _ ↦ Fin.castAdd n 0) (fun j ↦ Fin.natAdd 2 j)
  have hlb : D.IsDefinable {u : Fin 2 → ℝ | ∀ x : Fin n → ℝ,
      Fin.append ![u 0] x ∈ A → u 1 ≤ gNorm x} := by
    let W₂ : Set (Fin (2 + n) → ℝ) := {w | splitRight w ∈ B}
    have hW₂ : D.IsDefinable W₂ := hB.preimage_splitRight
    have hg_W₂ : D.IsDefinableFun W₂ (fun w ↦ gNorm (splitRight w)) :=
      hgNorm.comp_map ⟨hW₂, fun j ↦ IsDefinableFun.proj hW₂ (Fin.natAdd 2 j)⟩ (fun _ hw ↦ hw)
    have hle_set : D.IsDefinable {w : Fin (2 + n) → ℝ |
        w ∈ W₂ ∧ w (Fin.castAdd n 1) ≤ gNorm (splitRight w)} :=
      IsDefinable.le_fun (IsDefinableFun.proj hW₂ (Fin.castAdd n 1)) hg_W₂
    refine (((hA.preimage_coord σA₁).compl).union hle_set).forall_append.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.append_left, splitRight_append, W₂]
    refine forall_congr' fun x ↦ ?_
    have hσeq : Fin.append u x ∘ σA₁ = Fin.append ![u 0] x := by
      ext k; refine Fin.addCases (fun i ↦ by fin_cases i; simp [σA₁, Fin.append_left])
        (fun j ↦ by simp [σA₁, Fin.append_right]) k
    rw [hσeq]
    constructor
    · intro h hxA
      rcases h with hnot | ⟨_, hle⟩
      · exact False.elim (hnot hxA)
      · exact hle
    · intro h
      by_cases hxA : Fin.append ![u 0] x ∈ A
      · right; exact ⟨by simpa [splitRight_append] using hAB _ hxA, h hxA⟩
      · left; exact hxA
  let σA₂ : Fin (1 + n) → Fin (3 + n) :=
    Fin.addCases (fun _ ↦ Fin.castAdd n 0) (fun j ↦ Fin.natAdd 3 j)
  have hub : D.IsDefinable {u : Fin 2 → ℝ | ∀ ε > (0 : ℝ), ∃ x : Fin n → ℝ,
      Fin.append ![u 0] x ∈ A ∧ gNorm x < u 1 + ε} := by
    let W₃ : Set (Fin (3 + n) → ℝ) := {w | splitRight w ∈ B}
    have hW₃ : D.IsDefinable W₃ := hB.preimage_splitRight
    have hg_W₃ : D.IsDefinableFun W₃ (fun w ↦ gNorm (splitRight w)) :=
      hgNorm.comp_map ⟨hW₃, fun j ↦ IsDefinableFun.proj hW₃ (Fin.natAdd 3 j)⟩ (fun _ hw ↦ hw)
    have hsum_W₃ : D.IsDefinableFun W₃ (fun w ↦
        w (Fin.castAdd n 1) + w (Fin.castAdd n (Fin.last 2))) :=
      (IsDefinableFun.proj hW₃ (Fin.castAdd n 1)).add
        (IsDefinableFun.proj hW₃ (Fin.castAdd n (Fin.last 2)))
    have hlt_set : D.IsDefinable {w : Fin (3 + n) → ℝ |
        w ∈ W₃ ∧ gNorm (splitRight w) <
          w (Fin.castAdd n 1) + w (Fin.castAdd n (Fin.last 2))} :=
      IsDefinable.lt_fun hg_W₃ hsum_W₃
    have hex_x := ((hA.preimage_coord σA₂).inter hlt_set).exists_append
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last 2)).compl.union hex_x).forall_snoc.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, Fin.snoc_last, W₃]
    refine forall_congr' fun ε ↦ ?_
    have hiff : (∃ x : Fin n → ℝ, Fin.append (Fin.snoc u ε) x ∘ σA₂ ∈ A ∧
        splitRight (Fin.append (Fin.snoc u ε) x) ∈ B ∧
        gNorm (splitRight (Fin.append (Fin.snoc u ε) x)) <
          Fin.append (Fin.snoc u ε) x (Fin.castAdd n 1) +
          Fin.append (Fin.snoc u ε) x (Fin.castAdd n (Fin.last 2))) ↔
      (∃ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A ∧ gNorm x < u 1 + ε) := by
      refine exists_congr fun x ↦ ?_
      have hσeq : Fin.append (Fin.snoc u ε) x ∘ σA₂ = Fin.append ![u 0] x := by
        ext k; refine Fin.addCases (fun i ↦ by
          fin_cases i; change Fin.append (Fin.snoc u ε) x (Fin.castAdd n 0) = u 0
          rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 0)
          (fun j ↦ by simp [σA₂, Fin.append_right]) k
      have h1 : Fin.append (Fin.snoc u ε) x (Fin.castAdd n 1) = u 1 := by
        rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 1
      have h2 : Fin.append (Fin.snoc u ε) x (Fin.castAdd n (Fin.last 2)) = ε := by
        rw [Fin.append_left]; exact Fin.snoc_last (α := fun _ ↦ ℝ) ε u
      rw [hσeq, h1, h2, splitRight_append]
      exact ⟨fun ⟨hxA, _, hlt⟩ ↦ ⟨hxA, hlt⟩,
        fun ⟨hxA, hlt⟩ ↦ ⟨hxA, by simpa [splitRight_append] using hAB _ hxA, hlt⟩⟩
    rw [hiff]; tauto
  refine ((hU₀.preimage_coord Fin.castSucc).inter (hlb.inter hub)).of_eq (Set.ext fun u ↦ ?_)
  change (Fin.init u ∈ U₀ ∧
      (∀ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A → u 1 ≤ gNorm x) ∧
      (∀ ε > (0 : ℝ), ∃ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A ∧ gNorm x < u 1 + ε)) ↔
    (Fin.init u ∈ U₀ ∧ u 1 = sInf {r : ℝ | ∃ x : Fin n → ℝ,
      Fin.append ![u 0] x ∈ A ∧ r = gNorm x})
  refine and_congr_right fun hu0 ↦ ?_
  have hne : ({r : ℝ | ∃ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A ∧ r = gNorm x}).Nonempty := by
    obtain ⟨x, hx⟩ := hsub (u 0) hu0; exact ⟨gNorm x, x, hx, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A ∧ r = gNorm x} :=
    ⟨0, by rintro _ ⟨x, hxA, rfl⟩; exact hgNorm_nn x (by simpa [splitRight_append] using hAB _ hxA)⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx))
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨x, hx, hlt⟩ := h2 ε hε
    exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans hlt.le
  · intro heq; rw [heq]
    refine ⟨fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩, fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    exact ⟨x, hx, hlt⟩

/-- Definable Skolem curve selection along `(0, δ₀)` picking an approximate minimizer
`gNorm (s ![t]) ≤ 2 * m t + t` inside the fiber `A`. -/
theorem exists_skolem_curve_of_fiber_sInf_pi {D : Real.OMinimalStructure} {n : ℕ}
    {δ₀ : ℝ} {A : Set (Fin (1 + n) → ℝ)} {B : Set (Fin n → ℝ)}
    {gNorm : (Fin n → ℝ) → ℝ} {m : ℝ → ℝ}
    (hA : D.IsDefinable A) (hB : D.IsDefinable B)
    (hAB : ∀ w ∈ A, splitRight w ∈ B)
    (hgNorm : D.IsDefinableFun B gNorm)
    (hm_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ m (u 0)))
    (hex : ∀ t ∈ Set.Ioo 0 δ₀, ∃ x : Fin n → ℝ,
      Fin.append ![t] x ∈ A ∧ gNorm x ≤ 2 * m t + t) :
    ∃ s : (Fin 1 → ℝ) → (Fin n → ℝ), D.IsDefinableMap Set.univ s ∧
      ∀ t ∈ Set.Ioo 0 δ₀,
        Fin.append ![t] (s ![t]) ∈ A ∧ gNorm (s ![t]) ≤ 2 * m t + t := by
  let W : Set (Fin (1 + n) → ℝ) := {w | 0 < w 0 ∧ w 0 < δ₀ ∧ splitRight w ∈ B}
  have hW : D.IsDefinable W :=
    (((IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)).inter
      hB.preimage_splitRight).of_eq (by ext w; simp [W, and_assoc])
  have hg_W : D.IsDefinableFun W (fun w ↦ gNorm (splitRight w)) :=
    hgNorm.comp_map ⟨hW, fun j ↦ IsDefinableFun.proj hW (Fin.natAdd 1 j)⟩ (fun _ hw ↦ hw.2.2)
  have hm_W : D.IsDefinableFun W (fun w ↦ m (w 0)) :=
    hm_def.comp_map (f := fun w : Fin (1 + n) → ℝ ↦ ![w 0])
      ⟨hW, fun i ↦ by fin_cases i; exact IsDefinableFun.proj hW 0⟩ (fun _ hw ↦ ⟨hw.1, hw.2.1⟩)
  have hrhs_W : D.IsDefinableFun W (fun w ↦ 2 * m (w 0) + w 0) :=
    ((IsDefinableFun.const hW 2).mul hm_W).add (IsDefinableFun.proj hW 0)
  have hS : D.IsDefinable {w : Fin (1 + n) → ℝ |
      w 0 ∈ Set.Ioo 0 δ₀ ∧ w ∈ A ∧ gNorm (splitRight w) ≤ 2 * m (w 0) + w 0} :=
    (hA.inter (IsDefinable.le_fun hg_W hrhs_W)).of_eq (Set.ext fun w ↦ by
      simp only [W, mem_inter_iff, mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨hwA, ⟨hw0, hwδ, _⟩, hle⟩ ↦ ⟨⟨hw0, hwδ⟩, hwA, hle⟩,
        fun ⟨⟨hw0, hwδ⟩, hwA, hle⟩ ↦ ⟨hwA, ⟨hw0, hwδ, hAB w hwA⟩, hle⟩⟩)
  obtain ⟨s, hs_map, hs_sel⟩ := exists_definableMap_skolem hS
  refine ⟨s, hs_map, fun t ht ↦ ?_⟩
  have h0 (x : Fin n → ℝ) : Fin.append ![t] x 0 = t := rfl
  obtain ⟨x, hxA, hxle⟩ := hex t ht
  have hsel := hs_sel ![t] ⟨x, ht, hxA, by rw [h0 x, splitRight_append]; exact hxle⟩
  exact ⟨hsel.2.1, by have h2 := hsel.2.2; rw [h0, splitRight_append] at h2; exact h2⟩

/-- Miller power-law lower bound `c * t ^ θ₀ ≤ m t` (`θ₀ ∈ [0, 1)`) deduced from the curve
differential inequality `1 ≤ (2 * m t + t) * N t` and `t * N t → 0` as `t → 0⁺`. -/
theorem exists_rpow_lb_of_curve_ineq
    {D : Real.OMinimalStructure} (hPoly : D.IsPolynomiallyBounded)
    {δ₀ δ₂ : ℝ} (hδ₀ : 0 < δ₀) (hδ₂_pos : 0 < δ₂) (hδ₂_le : δ₂ ≤ δ₀)
    {m N : ℝ → ℝ}
    (hm_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ m (u 0)))
    (hm_nonneg : ∀ t ∈ Set.Ioo 0 δ₀, 0 ≤ m t)
    (hcurve_ineq : ∀ t ∈ Set.Ioo 0 δ₂, 1 ≤ (2 * m t + t) * N t)
    (ht_deriv_lim : Tendsto (fun t ↦ t * N t) (𝓝[>] 0) (𝓝 0)) :
    ∃ η₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ₀ ∈ Set.Ico (0 : ℝ) 1,
      ∀ t ∈ Set.Ioo 0 η₁, c * t ^ θ₀ ≤ m t := by
  have hM_def : D.IsEventuallyDefinableFun (fun u ↦ m u⁻¹) :=
    isEventuallyDefinableFun_inv hδ₀ hm_def
  rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hM_def with hM0 | hMne
  · exfalso
    have hm0_nhds : ∀ᶠ t in 𝓝[>] 0, m t = 0 :=
      (tendsto_inv_nhdsGT_zero.eventually hM0).mono fun t ht ↦ by simpa using ht
    have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ t * N t := by
      filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hm0_nhds] with t ht hmt0
      have h1 := hcurve_ineq t ht; rwa [hmt0, mul_zero, zero_add] at h1
    have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto ht_deriv_lim hge1
    norm_num at h10
  · obtain ⟨_, _, _, _, _, e, ⟨c, ⟨_, hc_ne, hpow, _, _⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded hPoly hM_def hMne
    have hm_lim : Tendsto (fun t : ℝ ↦ m t * t ^ e) (𝓝[>] 0) (𝓝 c) := by
      refine (hpow.comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]
      rw [inv_inv, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
    have hc_pos : 0 < c := lt_of_le_of_ne (ge_of_tendsto hm_lim <| by
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
      exact mul_nonneg (hm_nonneg t ht) (Real.rpow_pos_of_pos ht.1 e).le) (Ne.symm hc_ne)
    let θ : ℝ := -e
    have hθ_lt : θ < 1 := by
      by_contra! hθ_ge
      have hm_bdd' : ∀ᶠ t in 𝓝[>] 0, m t ≤ (c + 1) * t := by
        filter_upwards [hm_lim.eventually (Iio_mem_nhds (lt_add_one c)),
          Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)] with t hlt ht
        have hexp : t ^ (θ - 1) ≤ 1 :=
          Real.rpow_le_one ht.1.le (ht.2.trans_le (min_le_right _ _)).le (sub_nonneg.2 hθ_ge)
        have hdiv : m t / t ≤ c + 1 := by
          rw [show m t / t = (m t * t ^ e) * t ^ (θ - 1) by
            rw [mul_assoc, ← Real.rpow_add ht.1,
              show e + (θ - 1) = -1 by dsimp [θ]; ring, Real.rpow_neg_one, div_eq_mul_inv]]
          calc (m t * t ^ e) * t ^ (θ - 1)
              ≤ (m t * t ^ e) * 1 := mul_le_mul_of_nonneg_left hexp
                (mul_nonneg (hm_nonneg t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
                  (Real.rpow_pos_of_pos ht.1 e).le)
            _ ≤ c + 1 := by linarith
        rwa [div_le_iff₀ ht.1] at hdiv
      have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ (2 * (c + 1) + 1) * (t * N t) := by
        filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hm_bdd'] with t ht hmt
        calc (1 : ℝ) ≤ (2 * m t + t) * N t := hcurve_ineq t ht
          _ ≤ ((2 * (c + 1) + 1) * t) * N t := by
              have hN_nn : 0 ≤ N t := by
                by_contra! hN_neg
                have hpos_m : 0 < 2 * m t + t :=
                  by linarith [hm_nonneg t ⟨ht.1, ht.2.trans_le hδ₂_le⟩, ht.1]
                have hneg_prod : (2 * m t + t) * N t < 0 := mul_neg_of_pos_of_neg hpos_m hN_neg
                linarith [hcurve_ineq t ht]
              exact mul_le_mul_of_nonneg_right (by linarith) hN_nn
          _ = (2 * (c + 1) + 1) * (t * N t) := by ring
      have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto
        (by simpa using ht_deriv_lim.const_mul (2 * (c + 1) + 1)) hge1
      norm_num at h10
    let θ₀ : ℝ := max θ 0
    have hθ₀_mem : θ₀ ∈ Set.Ico 0 1 := ⟨le_max_right _ _, max_lt hθ_lt zero_lt_one⟩
    obtain ⟨η₁, hη₁_pos, hη₁_bound⟩ := Metric.mem_nhdsWithin_iff.1
      ((hm_lim.eventually (Ioi_mem_nhds (half_lt_self hc_pos))).and
        (Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)))
    refine ⟨η₁, hη₁_pos, c / 2, half_pos hc_pos, θ₀, hθ₀_mem, fun t ht ↦ ?_⟩
    have hspec := hη₁_bound
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
    have hrpow_le : t ^ θ₀ ≤ t ^ θ :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 (hspec.2.2.trans_le (min_le_right _ _)).le
        (le_max_left θ 0)
    have hmul := mul_le_mul_of_nonneg_right hspec.1.le (Real.rpow_pos_of_pos ht.1 θ).le
    rw [mul_assoc, ← Real.rpow_add ht.1, show e + θ = 0 by dsimp [θ]; ring,
      Real.rpow_zero, mul_one] at hmul
    exact (mul_le_mul_of_nonneg_left hrpow_le (half_pos hc_pos).le).trans hmul

/-- Identification of the `ℓ^∞` closed ball `Metric.closedBall x₀ δ` in `Fin n → ℝ` (`0 ≤ δ`)
with `Real.compactBox (fun i ↦ x₀ i - δ) (fun i ↦ x₀ i + δ)`. -/
theorem closedBall_eq_compactBox_pi {n : ℕ} (x₀ : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.closedBall x₀ δ = Real.compactBox (fun i ↦ x₀ i - δ) (fun i ↦ x₀ i + δ) := by
  ext x
  rw [Metric.mem_closedBall, dist_pi_le_iff hδ, Real.mem_compactBox_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Real.dist_eq, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Finite compact-box gluing: if `K ⊆ Fin n → ℝ` is compact and `D`-definable in an expansion
`D` of `Real.restrictedAnalyticFamily`, and `g` is real-analytic on an open neighborhood `U` of
`K`, then `g` is `D`-definable on `K`. -/
theorem isDefinableFun_of_isCompact_of_analyticOnNhd {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_def : D.IsDefinable K)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hKU : K ⊆ U)
    {g : (Fin n → ℝ) → ℝ} (hg : AnalyticOnNhd ℝ g U) :
    D.IsDefinableFun K g := by
  have hloc : ∀ x : K, ∃ r > (0 : ℝ), Metric.closedBall x.1 r ⊆ U := fun x ↦ by
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hKU x.2))
    exact ⟨R / 2, half_pos hR, (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball⟩
  choose r hr_pos hr_sub using hloc
  let B : K → Set (Fin n → ℝ) := fun x ↦ Metric.closedBall x.1 (r x)
  have hB_def : ∀ x : K, D.IsDefinableFun (B x) g := fun x ↦ by
    have hbox : B x = Real.compactBox (fun i ↦ x.1 i - r x) (fun i ↦ x.1 i + r x) :=
      closedBall_eq_compactBox_pi x.1 (hr_pos x).le
    rw [hbox]
    exact isDefinableFun_compactBox_of_analyticOnNhd hExp
      (fun i ↦ by linarith [hr_pos x]) hU (hbox ▸ hr_sub x) hg
  have hcover : K ⊆ ⋃ x : K, Metric.ball x.1 (r x) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨s, hs_cover⟩ := hK_comp.elim_finite_subcover
    (fun x : K ↦ Metric.ball x.1 (r x)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hunion_def : ∀ t : Finset K, D.IsDefinableFun (⋃ x ∈ t, B x) g := fun t ↦ by
    classical
    induction t using Finset.induction_on with
    | empty =>
      refine (IsDefinable.empty D (n + 1)).of_eq (Set.ext fun z ↦ ?_)
      simp
    | insert a t _ ih =>
      have heq : (⋃ x ∈ insert a t, B x) = B a ∪ ⋃ x ∈ t, B x := by ext y; simp
      rw [heq]
      exact (hB_def a).glue ih (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
  have hK_sub : K ⊆ ⋃ x ∈ s, B x := fun x hx ↦ by
    obtain ⟨y, hys, hyx⟩ := Set.mem_iUnion₂.1 (hs_cover hx)
    exact Set.mem_iUnion₂.2 ⟨y, hys, Metric.ball_subset_closedBall hyx⟩
  exact (hunion_def s).mono hK_def hK_sub

/-- Open neighborhood extension: if `f : E → ℝ` is real-analytic at every point of `K`, then `f`
is `AnalyticOnNhd` on an open neighborhood `U` containing `K`. -/
theorem exists_open_analyticOnNhd_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {f : E → ℝ}
    (hf : ∀ x ∈ K, AnalyticAt ℝ f x) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ AnalyticOnNhd ℝ f U := by
  have hex : ∀ x : K, ∃ V ∈ 𝓝 x.1, AnalyticOnNhd ℝ f V := fun x ↦
    (hf x.1 x.2).exists_mem_nhds_analyticOnNhd
  choose V hV_mem hV_an using hex
  refine ⟨⋃ x : K, interior (V x), isOpen_iUnion fun _ ↦ isOpen_interior,
    fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hV_mem ⟨x, hx⟩)⟩,
    fun y hy ↦ ?_⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hy
  exact hV_an x y (interior_subset hx)

end OMinimalCurveHelpers

/-! ### Compact Definable and Real-Analytic Comparison Łojasiewicz Inequality -/

section ComparisonLojasiewicz

/-- **Compact Definable Comparison Łojasiewicz Inequality (Nonnegative Case)**:
if `K ⊆ Fin n → ℝ` is compact, nonempty, and definable in a polynomially bounded o-minimal
structure `D`, and `f, g : (Fin n → ℝ) → ℝ` are continuous and `D`-definable on `K` with
`0 ≤ f x`, `0 ≤ g x`, and `f x = 0 → g x = 0` for all `x ∈ K`, then there exist `a > 0` and
`p ≥ 1` such that `a * (g x) ^ p ≤ f x` for all `x ∈ K`. -/
theorem exists_rpow_le_of_isCompact_definable {D : Real.OMinimalStructure}
    (hPoly : D.IsPolynomiallyBounded) {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_def : D.IsDefinable K)
    {f g : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf_def : D.IsDefinableFun K f) (hg_def : D.IsDefinableFun K g)
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hg_nn : ∀ x ∈ K, 0 ≤ g x)
    (hzero : ∀ x ∈ K, f x = 0 → g x = 0) :
    ∃ a > (0 : ℝ), ∃ p ≥ (1 : ℝ), ∀ x ∈ K, a * (g x) ^ p ≤ f x := by
  let W : Set (Fin (1 + n) → ℝ) := {w | splitRight w ∈ K}
  have hW_def : D.IsDefinable W := hK_def.preimage_splitRight
  have hsplitRight_map : D.IsDefinableMap W splitRight :=
    ⟨hW_def, fun j ↦ IsDefinableFun.proj hW_def (Fin.natAdd 1 j)⟩
  have hg_W : D.IsDefinableFun W (fun w ↦ g (splitRight w)) :=
    hg_def.comp_map hsplitRight_map (fun _ hw ↦ hw)
  let A : Set (Fin (1 + n) → ℝ) :=
    {w | 0 < w 0 ∧ splitRight w ∈ K ∧ g (splitRight w) = w 0}
  have hA_def : D.IsDefinable A :=
    ((IsDefinable.const_lt_coord D 0 0).inter
      (IsDefinable.eq_fun hg_W (IsDefinableFun.proj hW_def 0))).of_eq
      (by ext w; simp only [mem_inter_iff, mem_ofPred_eq, W, A])
  let Tset : Set (Fin 1 → ℝ) := {u | ∃ x : Fin n → ℝ, Fin.append u x ∈ A}
  have hT_fupi := hA_def.exists_append.isFiniteUnionOfPointsAndIntervals_fin_one
  obtain ⟨δ₀, hδ₀_mem, hT_case⟩ := hT_fupi.exists_Ioc_subset_or_disjoint_Ioo zero_lt_one
  have hlow : ∃ δ₁ > (0 : ℝ), ∃ c_low > (0 : ℝ), ∃ p ≥ (1 : ℝ),
      ∀ x ∈ K, g x < δ₁ → c_low * (g x) ^ p ≤ f x := by
    rcases hT_case with hsub | hdisj
    · have hδ₀ : 0 < δ₀ := hδ₀_mem.1
      let m : ℝ → ℝ := fun t ↦ sInf {r : ℝ | ∃ x : Fin n → ℝ,
        Fin.append ![t] x ∈ A ∧ r = f x}
      have hm_ne : ∀ t ∈ Set.Ioo 0 δ₀, ({r : ℝ | ∃ x : Fin n → ℝ,
          Fin.append ![t] x ∈ A ∧ r = f x}).Nonempty := fun t ht ↦ by
        obtain ⟨x, hx⟩ := hsub ht; exact ⟨f x, x, hx, rfl⟩
      have hm_bdd : ∀ t : ℝ, BddBelow {r : ℝ | ∃ x : Fin n → ℝ,
          Fin.append ![t] x ∈ A ∧ r = f x} := fun _ ↦ ⟨0, by
        rintro _ ⟨x, hxA, rfl⟩; exact hf_nn x (by simpa [splitRight_append] using hxA.2.1)⟩
      have hm_pos : ∀ t ∈ Set.Ioo 0 δ₀, 0 < m t := fun t ht ↦ by
        let Kt : Set (Fin n → ℝ) := K ∩ g ⁻¹' {t}
        have hKt_closed : IsClosed Kt :=
          hg_cont.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_singleton
        have hKt_comp : IsCompact Kt := hK_comp.of_isClosed_subset hKt_closed Set.inter_subset_left
        have hKt_ne : Kt.Nonempty := by
          obtain ⟨x, hx⟩ := hsub ht
          exact ⟨x, by simpa [splitRight_append] using hx.2.1,
            by have h2 := hx.2.2; rw [splitRight_append] at h2; exact h2⟩
        obtain ⟨xt, hxt_mem, hxt_min⟩ :=
          hKt_comp.exists_isMinOn hKt_ne (hf_cont.mono Set.inter_subset_left)
        have hm_eq : m t = f xt := by
          refine le_antisymm (csInf_le (hm_bdd t) ⟨xt, ⟨ht.1,
            by simpa [splitRight_append] using hxt_mem.1,
            by rw [splitRight_append]; exact hxt_mem.2⟩, rfl⟩) ?_
          refine le_csInf (hm_ne t ht) ?_
          rintro _ ⟨x, hxA, rfl⟩
          exact hxt_min ⟨by simpa [splitRight_append] using hxA.2.1,
            by have h2 := hxA.2.2; rw [splitRight_append] at h2; exact h2⟩
        rw [hm_eq]
        refine lt_of_le_of_ne (hf_nn xt hxt_mem.1) (fun h0 ↦ ?_)
        have hg0 : g xt = 0 := hzero xt hxt_mem.1 h0.symm
        have hgt : g xt = t := hxt_mem.2
        linarith [ht.1]
      have hm_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ m (u 0)) :=
        isDefinableFun_fiber_sInf_pi hA_def hK_def
          (fun _ hw ↦ hw.2.1) hf_def hf_nn hsub
      have hM_def : D.IsEventuallyDefinableFun (fun u ↦ m u⁻¹) :=
        isEventuallyDefinableFun_inv hδ₀ hm_def
      have hMne : ∀ᶠ u in atTop, m u⁻¹ ≠ 0 := by
        filter_upwards [eventually_gt_atTop δ₀⁻¹] with u hu
        have hu_pos : 0 < u := (inv_pos.2 hδ₀).trans hu
        exact (hm_pos u⁻¹ ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ₀).2 hu⟩).ne'
      obtain ⟨_, _, _, _, _, e, ⟨c, ⟨_, hc_ne, hpow, _, _⟩, _⟩, _⟩ :=
        exists_unique_power_asymptotics_of_isPolynomiallyBounded hPoly hM_def hMne
      have hm_lim : Tendsto (fun t : ℝ ↦ m t * t ^ e) (𝓝[>] 0) (𝓝 c) := by
        refine (hpow.comp tendsto_inv_nhdsGT_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        dsimp only [Function.comp_apply]
        rw [inv_inv, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
      have hc_pos : 0 < c := lt_of_le_of_ne (ge_of_tendsto hm_lim <| by
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
        exact mul_nonneg (hm_pos t ht).le (Real.rpow_pos_of_pos ht.1 e).le) (Ne.symm hc_ne)
      obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ := Metric.mem_nhdsWithin_iff.1
        ((hm_lim.eventually (Ioi_mem_nhds (half_lt_self hc_pos))).and (Ioo_mem_nhdsGT hδ₀))
      let p : ℝ := max (1 : ℝ) (-e)
      have hp_ge1 : (1 : ℝ) ≤ p := le_max_left _ _
      have hp_pos : (0 : ℝ) < p := zero_lt_one.trans_le hp_ge1
      refine ⟨δ₁, hδ₁_pos, c / 2, half_pos hc_pos, p, hp_ge1, fun x hx hlt ↦ ?_⟩
      rcases eq_or_lt_of_le (hg_nn x hx) with hg0 | hg_pos
      · rw [← hg0, Real.zero_rpow hp_pos.ne', mul_zero]; exact hf_nn x hx
      · have hspec := hδ₁_bound
          ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hg_pos] using hlt, hg_pos⟩
        have ht_Ioo : g x ∈ Set.Ioo 0 δ₀ := hspec.2
        have ht_le1 : g x ≤ 1 := ht_Ioo.2.le.trans hδ₀_mem.2
        have hrpow_le : (g x) ^ p ≤ (g x) ^ (-e) :=
          Real.rpow_le_rpow_of_exponent_ge hg_pos ht_le1 (le_max_right (1 : ℝ) (-e))
        have hmul := mul_le_mul_of_nonneg_right hspec.1.le
          (Real.rpow_pos_of_pos hg_pos (-e)).le
        rw [mul_assoc, ← Real.rpow_add hg_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
        have hm_le : m (g x) ≤ f x := csInf_le (hm_bdd (g x))
          ⟨x, ⟨hg_pos, by simpa [splitRight_append] using hx, by rw [splitRight_append]; rfl⟩, rfl⟩
        exact (mul_le_mul_of_nonneg_left hrpow_le (half_pos hc_pos).le).trans
          (hmul.trans hm_le)
    · refine ⟨δ₀, hδ₀_mem.1, 1, one_pos, 1, le_rfl, fun x hx hlt ↦ ?_⟩
      rcases eq_or_lt_of_le (hg_nn x hx) with hg0 | hg_pos
      · rw [← hg0, Real.zero_rpow one_ne_zero, mul_zero]; exact hf_nn x hx
      · exfalso
        have h0 : Fin.append ![g x] x 0 = g x := rfl
        exact Set.disjoint_left.1 hdisj ⟨hg_pos, hlt⟩
          ⟨x, ⟨by rw [h0]; exact hg_pos, by simpa [splitRight_append] using hx,
            by rw [h0, splitRight_append]⟩⟩
  obtain ⟨δ₁, hδ₁_pos, c_low, hc_low, p, hp_ge1, hlow_bound⟩ := hlow
  let Kpos : Set (Fin n → ℝ) := K ∩ g ⁻¹' Set.Ici δ₁
  have hKpos_closed : IsClosed Kpos :=
    hg_cont.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_Ici
  have hKpos_comp : IsCompact Kpos := hK_comp.of_isClosed_subset hKpos_closed Set.inter_subset_left
  have hhigh : ∃ c₁ > (0 : ℝ), ∀ x ∈ Kpos, c₁ ≤ f x := by
    by_cases hne : Kpos.Nonempty
    · obtain ⟨x₁, hx₁, hx₁_min⟩ :=
        hKpos_comp.exists_isMinOn hne (hf_cont.mono Set.inter_subset_left)
      have hf_pos : 0 < f x₁ := lt_of_le_of_ne (hf_nn x₁ hx₁.1) fun h0 ↦ by
        have hg0 : g x₁ = 0 := hzero x₁ hx₁.1 h0.symm
        have hgδ : δ₁ ≤ g x₁ := hx₁.2
        linarith
      exact ⟨f x₁, hf_pos, fun x hx ↦ hx₁_min hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun x hx ↦ by rw [hne] at hx; exact False.elim hx⟩
  obtain ⟨c₁, hc₁_pos, hhigh_bound⟩ := hhigh
  obtain ⟨x_max, hx_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
  let M : ℝ := max (g x_max) 1
  have hM_ge1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hM_pos : (0 : ℝ) < M := zero_lt_one.trans_le hM_ge1
  let a : ℝ := min c_low (c₁ / M ^ p)
  have ha_pos : 0 < a := lt_min hc_low (div_pos hc₁_pos (Real.rpow_pos_of_pos hM_pos p))
  refine ⟨a, ha_pos, p, hp_ge1, fun x hx ↦ ?_⟩
  by_cases hlt : g x < δ₁
  · calc a * (g x) ^ p ≤ c_low * (g x) ^ p :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hg_nn x hx) p)
      _ ≤ f x := hlow_bound x hx hlt
  · have hge : δ₁ ≤ g x := not_lt.1 hlt
    have hdiv_nonneg : 0 ≤ g x / M := div_nonneg (hg_nn x hx) hM_pos.le
    have hdiv_le1 : g x / M ≤ 1 :=
      div_le_one_of_le₀ ((hmax hx).trans (le_max_left _ _)) hM_pos.le
    have hrpow_le1 : (g x / M) ^ p ≤ 1 :=
      Real.rpow_le_one hdiv_nonneg hdiv_le1 (zero_le_one.trans hp_ge1)
    calc a * (g x) ^ p
        ≤ (c₁ / M ^ p) * (g x) ^ p :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (hg_nn x hx) p)
      _ = c₁ * (g x / M) ^ p := by
          rw [Real.div_rpow (hg_nn x hx) hM_pos.le]; ring
      _ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left hrpow_le1 hc₁_pos.le
      _ = c₁ := mul_one c₁
      _ ≤ f x := hhigh_bound x ⟨hx, hge⟩

/-- **Compact Definable Comparison Łojasiewicz Inequality (General Signed Case)**:
if `K ⊆ Fin n → ℝ` is compact, nonempty, and definable in a polynomially bounded o-minimal
structure `D`, and `f, g : (Fin n → ℝ) → ℝ` are continuous and `D`-definable on `K` with
`f x = 0 → g x = 0` for all `x ∈ K`, then there exist `c > 0` and `ρ > 0` such that
`c * |g x| ^ ρ ≤ |f x|` for all `x ∈ K`. -/
theorem exists_abs_rpow_le_of_isCompact_definable {D : Real.OMinimalStructure}
    (hPoly : D.IsPolynomiallyBounded) {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_def : D.IsDefinable K)
    {f g : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf_def : D.IsDefinableFun K f) (hg_def : D.IsDefinableFun K g)
    (hzero : ∀ x ∈ K, f x = 0 → g x = 0) :
    ∃ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ x ∈ K, c * |g x| ^ ρ ≤ |f x| := by
  obtain ⟨a, ha, p, hp, hbound⟩ := exists_rpow_le_of_isCompact_definable hPoly hK_comp hK_ne hK_def
    hf_cont.abs hg_cont.abs hf_def.abs hg_def.abs
    (fun x _ ↦ abs_nonneg (f x)) (fun x _ ↦ abs_nonneg (g x))
    (fun x hx hfx ↦ abs_eq_zero.2 (hzero x hx (abs_eq_zero.1 hfx)))
  exact ⟨a, ha, p, zero_lt_one.trans_le hp, hbound⟩

/-- **Real-Analytic Comparison Łojasiewicz Inequality on Closed Balls (Nonnegative Case)**:
if `f, g : E → ℝ` are real-analytic at every point of `Metric.closedBall x₀ R` (`R > 0`) in a
finite-dimensional real inner product space `E`, with `0 ≤ f x`, `0 ≤ g x`, and
`f x = 0 → g x = 0` on `Metric.closedBall x₀ R`, then there exist `a > 0` and `p ≥ 1` such that
`a * (g x) ^ p ≤ f x` for all `x ∈ Metric.closedBall x₀ R`. -/
theorem exists_rpow_le_of_analyticOn_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x₀ : E} {R : ℝ} (hR : 0 < R) {f g : E → ℝ}
    (hf : ∀ x ∈ Metric.closedBall x₀ R, AnalyticAt ℝ f x)
    (hg : ∀ x ∈ Metric.closedBall x₀ R, AnalyticAt ℝ g x)
    (hf_nn : ∀ x ∈ Metric.closedBall x₀ R, 0 ≤ f x)
    (hg_nn : ∀ x ∈ Metric.closedBall x₀ R, 0 ≤ g x)
    (hzero : ∀ x ∈ Metric.closedBall x₀ R, f x = 0 → g x = 0) :
    ∃ a > (0 : ℝ), ∃ p ≥ (1 : ℝ), ∀ x ∈ Metric.closedBall x₀ R, a * (g x) ^ p ≤ f x := by
  let D : Real.OMinimalStructure :=
    toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    isExpansion_toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hPoly : D.IsPolynomiallyBounded := Real.isPolynomiallyBounded_restrictedAnalytic
  let d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let e : (Fin d → ℝ) ≃L[ℝ] E :=
    ((b.repr.toContinuousLinearEquiv).trans (EuclideanSpace.equiv (Fin d) ℝ)).symm
  have he_norm_sq : ∀ y : Fin d → ℝ, ‖e y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := fun y ↦ by
    let v : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm y
    have hev : e y = b.repr.symm v := rfl
    rw [hev, b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]; rfl
  let K : Set (Fin d → ℝ) := {y | ∑ i : Fin d, (y i) ^ 2 ≤ R ^ 2}
  have hK_mem : ∀ y : Fin d → ℝ, y ∈ K ↔ x₀ + e y ∈ Metric.closedBall x₀ R := fun y ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    constructor
    · intro hy
      by_cases h0 : e y = 0
      · rw [h0, norm_zero]; exact hR.le
      · exact (sq_le_sq₀ (norm_nonneg _) hR.le).1 (by rwa [he_norm_sq])
    · intro hy
      change ∑ i : Fin d, (y i) ^ 2 ≤ R ^ 2
      rw [← he_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hK_closed : IsClosed K :=
    isClosed_le (by fun_prop) continuous_const
  have hK_sub_box : K ⊆ Metric.closedBall (0 : Fin d → ℝ) R := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
    intro i
    rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
    have hsq : (y i) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)).trans hy
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq hR.le)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : Fin d → ℝ) R).of_isClosed_subset hK_closed hK_sub_box
  have hK_ne : K.Nonempty := ⟨0, by simp [K, sq_nonneg R]⟩
  have hK_def : D.IsDefinable K :=
    (IsDefinable.poly_le D (∑ i : Fin d, X i ^ 2) (C (R ^ 2))).of_eq (by
      ext y; simp [K, map_sum, map_pow])
  let f_pi : (Fin d → ℝ) → ℝ := fun y ↦ f (x₀ + e y)
  let g_pi : (Fin d → ℝ) → ℝ := fun y ↦ g (x₀ + e y)
  have hshift_an : ∀ y : Fin d → ℝ, AnalyticAt ℝ (fun z : Fin d → ℝ ↦ x₀ + e z) y := fun y ↦
    analyticAt_const.add ((e : (Fin d → ℝ) →L[ℝ] E).analyticAt y)
  have hf_pi_an : ∀ y ∈ K, AnalyticAt ℝ f_pi y := fun y hy ↦
    AnalyticAt.comp (g := f) (f := fun z : Fin d → ℝ ↦ x₀ + e z)
      (hf (x₀ + e y) ((hK_mem y).1 hy)) (hshift_an y)
  have hg_pi_an : ∀ y ∈ K, AnalyticAt ℝ g_pi y := fun y hy ↦
    AnalyticAt.comp (g := g) (f := fun z : Fin d → ℝ ↦ x₀ + e z)
      (hg (x₀ + e y) ((hK_mem y).1 hy)) (hshift_an y)
  obtain ⟨Uf, hUf_open, hKUf, hf_Uf⟩ := exists_open_analyticOnNhd_of_isCompact hf_pi_an
  obtain ⟨Ug, hUg_open, hKUg, hg_Ug⟩ := exists_open_analyticOnNhd_of_isCompact hg_pi_an
  have hf_def : D.IsDefinableFun K f_pi :=
    isDefinableFun_of_isCompact_of_analyticOnNhd hExp hK_comp hK_def hUf_open hKUf hf_Uf
  have hg_def : D.IsDefinableFun K g_pi :=
    isDefinableFun_of_isCompact_of_analyticOnNhd hExp hK_comp hK_def hUg_open hKUg hg_Ug
  have hf_cont : ContinuousOn f_pi K := fun y hy ↦ (hf_pi_an y hy).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g_pi K := fun y hy ↦ (hg_pi_an y hy).continuousAt.continuousWithinAt
  obtain ⟨a, ha, p, hp, hbound⟩ := exists_rpow_le_of_isCompact_definable hPoly hK_comp hK_ne hK_def
    hf_cont hg_cont hf_def hg_def
    (fun y hy ↦ hf_nn _ ((hK_mem y).1 hy))
    (fun y hy ↦ hg_nn _ ((hK_mem y).1 hy))
    (fun y hy hfy ↦ hzero _ ((hK_mem y).1 hy) hfy)
  refine ⟨a, ha, p, hp, fun x hx ↦ ?_⟩
  let y : Fin d → ℝ := e.symm (x - x₀)
  have hxy : x₀ + e y = x := by simp [y]
  have hyK : y ∈ K := (hK_mem y).2 (by rwa [hxy])
  simpa [f_pi, g_pi, hxy] using hbound y hyK

/-- **Real-Analytic Comparison Łojasiewicz Inequality on Closed Balls (General Signed Case)**:
if `f, g : E → ℝ` are real-analytic at every point of `Metric.closedBall x₀ R` (`R > 0`) in a
finite-dimensional real inner product space `E`, with `f x = 0 → g x = 0` on
`Metric.closedBall x₀ R`, then there exist `c > 0` and `ρ > 0` such that
`c * |g x| ^ ρ ≤ |f x|` for all `x ∈ Metric.closedBall x₀ R`. -/
theorem exists_abs_rpow_le_of_analyticOn_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x₀ : E} {R : ℝ} (hR : 0 < R) {f g : E → ℝ}
    (hf : ∀ x ∈ Metric.closedBall x₀ R, AnalyticAt ℝ f x)
    (hg : ∀ x ∈ Metric.closedBall x₀ R, AnalyticAt ℝ g x)
    (hzero : ∀ x ∈ Metric.closedBall x₀ R, f x = 0 → g x = 0) :
    ∃ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ x ∈ Metric.closedBall x₀ R, c * |g x| ^ ρ ≤ |f x| := by
  obtain ⟨a, ha, p, hp, hbound⟩ := exists_rpow_le_of_analyticOn_closedBall hR
    (fun x hx ↦ (hf x hx).pow 2) (fun x hx ↦ (hg x hx).pow 2)
    (fun x _ ↦ sq_nonneg (f x)) (fun x _ ↦ sq_nonneg (g x))
    (fun x hx hfx ↦ sq_eq_zero_iff.2 (hzero x hx (sq_eq_zero_iff.1 hfx)))
  refine ⟨Real.sqrt a, Real.sqrt_pos.2 ha, p, zero_lt_one.trans_le hp, fun x hx ↦ ?_⟩
  have h2 : (Real.sqrt a * |g x| ^ p) ^ 2 ≤ |f x| ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha.le, ← Real.rpow_natCast (|g x| ^ p) 2,
      ← Real.rpow_mul (abs_nonneg _), show p * ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * p by ring,
      Real.rpow_mul (abs_nonneg _), Real.rpow_natCast, sq_abs, sq_abs]
    exact hbound x hx
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
    (abs_nonneg _)).1 h2

end ComparisonLojasiewicz

/-! ### Non-Vacuity and Smooth Sharpness Witnesses -/

section Witnesses

/-- `[Nontrivial]` non-semialgebraic real-analytic comparison witness: on `[-1, 1]`,
`f x = Real.sin x ^ 2` is globally real-analytic and not semialgebraic, vanishes only at `0` on
`[-1, 1]` alongside `g x = x ^ 2`, and satisfies `a * (g x) ^ p ≤ f x` for some `a > 0`, `p ≥ 1`.
-/
theorem exists_nontrivial_analytic_comparison_lojasiewicz :
    let f : ℝ → ℝ := fun x ↦ Real.sin x ^ 2
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    AnalyticOnNhd ℝ f Set.univ ∧ AnalyticOnNhd ℝ g Set.univ ∧
      ¬ Real.OMinimalStructure.IsDefinableFun Real.semialgebraicOMinimalStructure Set.univ
        (fun x : Fin 1 → ℝ ↦ f (x 0)) ∧
      (∀ x ∈ Metric.closedBall (0 : ℝ) 1, 0 ≤ f x ∧ 0 ≤ g x ∧ (f x = 0 → g x = 0)) ∧
      (∃ a > (0 : ℝ), ∃ p ≥ (1 : ℝ),
        ∀ x ∈ Metric.closedBall (0 : ℝ) 1, a * (g x) ^ p ≤ f x) := by
  let f : ℝ → ℝ := fun x ↦ Real.sin x ^ 2
  let g : ℝ → ℝ := fun x ↦ x ^ 2
  have hf_an : AnalyticOnNhd ℝ f Set.univ := fun _ _ ↦ Real.analyticAt_sin.pow 2
  have hg_an : AnalyticOnNhd ℝ g Set.univ := fun _ _ ↦ analyticAt_id.pow 2
  have hnot_semi :
      ¬ Real.OMinimalStructure.IsDefinableFun Real.semialgebraicOMinimalStructure Set.univ
        (fun x : Fin 1 → ℝ ↦ f (x 0)) :=
    not_isDefinableFun_semialgebraic_sinSq
  have hcond : ∀ x ∈ Metric.closedBall (0 : ℝ) 1, 0 ≤ f x ∧ 0 ≤ g x ∧ (f x = 0 → g x = 0) := by
    intro x hx
    refine ⟨sq_nonneg _, sq_nonneg _, fun hfx ↦ ?_⟩
    have hsin0 : Real.sin x = 0 := sq_eq_zero_iff.1 hfx
    have habs : |x| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    have hx_Ioo : x ∈ Set.Ioo (-Real.pi) Real.pi := by
      rw [abs_le] at habs
      exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have hx0 : x = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt hx_Ioo.1 hx_Ioo.2).1 hsin0
    simp [g, hx0]
  have hcomp := exists_rpow_le_of_analyticOn_closedBall (x₀ := (0 : ℝ)) (R := 1) one_pos
    (fun x _ ↦ hf_an x (Set.mem_univ x)) (fun x _ ↦ hg_an x (Set.mem_univ x))
    (fun x hx ↦ (hcond x hx).1) (fun x hx ↦ (hcond x hx).2.1) (fun x hx ↦ (hcond x hx).2.2)
  exact ⟨hf_an, hg_an, hnot_semi, hcond, hcomp⟩

/-- `[Nontrivial]` smooth sharpness witness for compact comparison Łojasiewicz: on `[-1, 1]`, the
`C^∞` non-analytic flat function `f x = if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)` and the
analytic function `g x = x ^ 2` satisfy `0 ≤ f x`, `0 ≤ g x`, and `f x = 0 ↔ g x = 0`, yet no
comparison bound `c * (g x) ^ ρ ≤ f x` (`c > 0`, `ρ > 0`) holds on `[-1, 1]`. -/
theorem exists_nontrivial_smooth_not_compact_comparison_lojasiewicz :
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    ContDiff ℝ ∞ f ∧ AnalyticOnNhd ℝ g Set.univ ∧
      (∀ x ∈ Metric.closedBall (0 : ℝ) 1, 0 ≤ f x ∧ 0 ≤ g x ∧ (f x = 0 → g x = 0)) ∧
      ∀ c > (0 : ℝ), ∀ ρ > (0 : ℝ),
        ∃ x ∈ Metric.closedBall (0 : ℝ) 1, f x < c * (g x) ^ ρ := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)
  let g : ℝ → ℝ := fun x ↦ x ^ 2
  have hfeq : f = fun x ↦ expNegInvGlue (x ^ 2) := funext fun x ↦ by
    by_cases hx : x = 0
    · simp [f, hx]
    · have hx2 : ¬ (x ^ 2 ≤ 0) := not_le.2 (sq_pos_of_ne_zero hx)
      simp [f, hx, expNegInvGlue, hx2]
  have hsmooth : ContDiff ℝ ∞ f := by
    rw [hfeq]
    exact expNegInvGlue.contDiff.comp (contDiff_id.pow 2)
  have hg_an : AnalyticOnNhd ℝ g Set.univ := fun _ _ ↦ analyticAt_id.pow 2
  have hcond : ∀ x ∈ Metric.closedBall (0 : ℝ) 1, 0 ≤ f x ∧ 0 ≤ g x ∧ (f x = 0 → g x = 0) := by
    intro x _
    refine ⟨?_, sq_nonneg _, fun hfx ↦ ?_⟩
    · by_cases hx : x = 0 <;> simp [f, hx, Real.exp_nonneg]
    · by_cases hx : x = 0
      · simp [g, hx]
      · simp [f, hx] at hfx
  refine ⟨hsmooth, hg_an, hcond, fun c hc ρ hρ ↦ ?_⟩
  let k : ℕ := Nat.ceil (2 * ρ) + 1
  have hk_ge1 : 1 ≤ k := Nat.le_add_left 1 _
  have hk_gt : 2 * ρ < (k : ℝ) := by
    have h1 : 2 * ρ ≤ (Nat.ceil (2 * ρ) : ℝ) := Nat.le_ceil (2 * ρ)
    have h2 : (Nat.ceil (2 * ρ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    linarith
  have hk2_ge : 2 * ρ + 1 ≤ ((2 * k : ℕ) : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    push_cast
    linarith
  let x : ℝ := min (1 / 2 : ℝ) (c / (2 * (k.factorial : ℝ)))
  have hkfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hx_pos : 0 < x := lt_min (by norm_num) (div_pos hc (by positivity))
  have hx_le_half : x ≤ 1 / 2 := min_le_left _ _
  have hx_lt_one : x < 1 := hx_le_half.trans_lt (by norm_num)
  have hx_mem : x ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact hx_lt_one.le
  have hfx_eq : f x = (Real.exp ((x ^ 2)⁻¹))⁻¹ := by
    simp [f, hx_pos.ne', Real.exp_neg]
  have hfact : ((x ^ 2)⁻¹) ^ k / (k.factorial : ℝ) ≤ Real.exp ((x ^ 2)⁻¹) :=
    Real.pow_div_factorial_le_exp ((x ^ 2)⁻¹) (by positivity) k
  have hfx_le : f x ≤ (k.factorial : ℝ) * x ^ (2 * k) := by
    rw [hfx_eq, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    have hinv_eq :
        ((k.factorial : ℝ) * x ^ (2 * k))⁻¹ = ((x ^ 2)⁻¹) ^ k / (k.factorial : ℝ) := by
      rw [mul_inv, inv_pow, ← pow_mul, mul_comm 2 k, div_eq_inv_mul, mul_comm]
    rwa [hinv_eq]
  have hrpow_le : x ^ (2 * k) ≤ (g x) ^ ρ * x := by
    have h1 : x ^ ((2 * k : ℕ) : ℝ) ≤ x ^ (2 * ρ + 1) :=
      Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt_one.le hk2_ge
    rw [Real.rpow_natCast, Real.rpow_add hx_pos, Real.rpow_one] at h1
    have h2 : x ^ (2 * ρ) = (g x) ^ ρ := by
      dsimp [g]
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]
      norm_num
    rwa [h2] at h1
  have hcoeff_lt : (k.factorial : ℝ) * x < c := by
    have hx_le_c : x ≤ c / (2 * (k.factorial : ℝ)) := min_le_right _ _
    have hle : (k.factorial : ℝ) * x ≤ c / 2 := by
      calc (k.factorial : ℝ) * x ≤ (k.factorial : ℝ) * (c / (2 * (k.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hx_le_c hkfact_pos.le
        _ = c / 2 := by field_simp [hkfact_pos.ne']
    linarith
  have hgρ_pos : 0 < (g x) ^ ρ := Real.rpow_pos_of_pos (sq_pos_of_pos hx_pos) ρ
  refine ⟨x, hx_mem, ?_⟩
  calc f x ≤ (k.factorial : ℝ) * x ^ (2 * k) := hfx_le
    _ ≤ (k.factorial : ℝ) * ((g x) ^ ρ * x) :=
        mul_le_mul_of_nonneg_left hrpow_le hkfact_pos.le
    _ = ((k.factorial : ℝ) * x) * (g x) ^ ρ := by ring
    _ < c * (g x) ^ ρ := mul_lt_mul_of_pos_right hcoeff_lt hgρ_pos

end Witnesses

end VariationalAnalysis
