/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.MeasureTheory.Integral.BecknerGaussian
public import PaperLib.MeasureTheory.Integral.ModularTwistedYoung
public import PaperLib.Topology.LocallyCompactGroupLie.NormalQuotient
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.MeasureTheory.Group.TypeTags

import PaperLib.MeasureTheory.Integral.LieHaarDensity
import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# Local Sharp Young Inequality on Finite-Dimensional Real Lie Groups

This module records the Bennett–Bez–Buschenhenke–Cowling–Flock local sharp Young inequality on
connected finite-dimensional real Lie groups for interior exponents, extends it by component
reduction and boundary comparison to arbitrary finite-dimensional real Lie groups across all
admissible exponents, proves local optimality on arbitrary Lie groups via exponential-chart scaling
and Euclidean Gaussian truncations under standard Lean axioms, and establishes the global sharp
Euclidean base case on `Multiplicative (EuclideanSpace ℝ (Fin d))` alongside a counterexample on
`Circle` showing that the local bound cannot hold globally.

## Main declarations

- `MeasureTheory.bbbf_local_young_connected_interior`: local sharp Young inequality on connected
  finite-dimensional real Lie groups for interior exponents (`1 < p₁, p₂ < ∞`, `1 < p₁⁻¹ + p₂⁻¹`).
- `MeasureTheory.exists_open_modularTwistedConv_le_of_isFiniteDimRealLieGroup`: local sharp Young
  inequality on arbitrary finite-dimensional real Lie groups across all admissible exponents
  (`1 ≤ p₁, p₂`, `1 ≤ p₁⁻¹ + p₂⁻¹`).
- `MeasureTheory.exists_normalized_modularTwistedConv_gt_becknerEuclideanYoungConst`: local
  optimality of `becknerEuclideanYoungConst p₁ p₂ (TopologicalGroup.lieDim G)` inside every
  nonempty open set.
- `MeasureTheory.eLpNorm_modularTwistedConv_le_multiplicative_euclidean`: global sharp Young
  inequality on `Multiplicative (EuclideanSpace ℝ (Fin d))`.
- `MeasureTheory.not_global_modularTwistedConv_le_circle`: failure of the global Young bound on
  `Circle` for every constant strictly less than `1`.
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace MeasureTheory

/-! ### Private helper lemmas -/

private lemma modularCharacter_eq_one_of_commGroup
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (g : G) : Measure.modularCharacter g = 1 := by
  let _ := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have hmap : Measure.map (fun x : G ↦ x * g) (Measure.haar : Measure G) = Measure.haar := by
    simpa only [mul_comm] using (measurePreserving_mul_left (Measure.haar : Measure G) g).map_eq
  rw [TauCeti.modularCharacter_apply, Measure.modularCharacterFun]
  have hcongr : (Measure.map (fun x : G ↦ x * g) (Measure.haar : Measure G)).haarScalarFactor
      (Measure.haar : Measure G) =
      (Measure.haar : Measure G).haarScalarFactor (Measure.haar : Measure G) := by
    congr! 1
  rw [hcongr, Measure.haarScalarFactor_self]

private lemma eLpNorm_modularTwistedConv_eq_openSubgroup
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (H : OpenSubgroup G) (p₁ p : ℝ≥0∞)
    {φ₁ φ₂ : G → ℂ} (hφ₁ : ∀ x, x ∉ (H : Set G) → φ₁ x = 0)
    (hφ₂ : ∀ x, x ∉ (H : Set G) → φ₂ x = 0) :
    eLpNorm (modularTwistedConv p₁ μ φ₁ φ₂) p μ =
      eLpNorm (modularTwistedConv p₁ (μ.comap ((↑) : H → G))
        (fun x : H ↦ φ₁ x) (fun x : H ↦ φ₂ x)) p (μ.comap ((↑) : H → G)) := by
  have hH_meas : MeasurableSet (H : Set G) := H.isOpen.measurableSet
  have hconv_vanish : ∀ g', g' ∉ (H : Set G) → modularTwistedConv p₁ μ φ₁ φ₂ g' = 0 := by
    intro g' hg'
    rw [modularTwistedConv_apply]
    refine integral_eq_zero_of_ae (.of_forall fun g ↦ ?_)
    dsimp only
    by_cases hg : g ∈ (H : Set G)
    · have hg2 : g⁻¹ * g' ∉ (H : Set G) := fun hmem ↦ by
        have : g' ∈ (H : Set G) := by simpa using H.mul_mem hg hmem
        exact hg' this
      simp [hφ₂ (g⁻¹ * g') hg2]
    · simp [hφ₁ g hg]
  have hconv_ae : modularTwistedConv p₁ μ φ₁ φ₂ =ᵐ[μ.restrict (H : Set G)ᶜ] 0 :=
    ae_restrict_of_forall_mem hH_meas.compl fun g' hg' ↦ hconv_vanish g' hg'
  rw [eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero hH_meas hconv_ae]
  congr 1
  ext y'
  rw [modularTwistedConv_apply, modularTwistedConv_apply]
  have hint_ae : (fun g : G ↦ φ₁ g * φ₂ (g⁻¹ * (y' : G)) *
      (((Measure.modularCharacter (g⁻¹ * (y' : G)) : ℝ)⁻¹ ^
        (1 - p₁⁻¹.toReal) : ℝ) : ℂ)) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 :=
    ae_restrict_of_forall_mem hH_meas.compl fun g hg ↦ by simp [hφ₁ g hg]
  rw [integral_eq_subtype_comap_of_ae_eq_zero hH_meas hint_ae]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  simp only [← Subgroup.coe_inv, ← Subgroup.coe_mul, OpenSubgroup.modularCharacter_eq]

private lemma rpow_liminf_le_liminf_rpow {α : Type*} {l : Filter α}
    {g : α → ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    (Filter.liminf g l) ^ r ≤ Filter.liminf (fun x ↦ (g x) ^ r) l := by
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  have hc' : c ^ (1 / r) < Filter.liminf g l := by
    rwa [← ENNReal.rpow_lt_rpow_iff hr, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
      ENNReal.rpow_one]
  have hle : c ≤ Filter.liminf (fun x ↦ (g x) ^ r) l := by
    refine Filter.le_liminf_of_le Filter.isCobounded_ge_of_top (by
      filter_upwards [Filter.eventually_lt_of_lt_liminf hc'
        ⟨0, Filter.Eventually.of_forall fun _ ↦ zero_le⟩] with x hx
      have hx' := (ENNReal.rpow_lt_rpow hx hr).le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one] at hx')
  exact hbc.trans_le hle

private lemma interior_inv_toReal_sum {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) :
    let p := (p₁⁻¹ + p₂⁻¹ - 1)⁻¹
    1 < p ∧ p ≠ ∞ ∧ 0 < p₁.toReal ∧ 0 < p₂.toReal ∧ 0 < p.toReal ∧
      1 + 1 / p.toReal = 1 / p₁.toReal + 1 / p₂.toReal := by
  intro p
  have hsub_pos : 0 < p₁⁻¹ + p₂⁻¹ - 1 := tsub_pos_of_lt hp₁₂
  have hsub_lt : p₁⁻¹ + p₂⁻¹ - 1 < 1 := ENNReal.sub_lt_of_lt_add hp₁₂.le
    (ENNReal.add_lt_add (ENNReal.inv_lt_one.mpr hp₁) (ENNReal.inv_lt_one.mpr hp₂))
  have hp_gt : 1 < p := by dsimp [p]; rwa [← ENNReal.inv_lt_one, inv_inv]
  have hp_top : p ≠ ∞ := ENNReal.inv_ne_top.mpr hsub_pos.ne'
  have hq₁ : 0 < p₁.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp₁).ne' hp₁_top.ne
  have hq₂ : 0 < p₂.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp₂).ne' hp₂_top.ne
  have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp_gt).ne' hp_top
  have h1t : p₁⁻¹ ≠ ∞ := ((ENNReal.inv_lt_one.mpr hp₁).trans_le le_top).ne
  have h2t : p₂⁻¹ ≠ ∞ := ((ENNReal.inv_lt_one.mpr hp₂).trans_le le_top).ne
  have hid : 1 + 1 / p.toReal = 1 / p₁.toReal + 1 / p₂.toReal := by
    rw [one_div, one_div, one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
      ← ENNReal.toReal_inv]
    dsimp [p]
    rw [inv_inv, ENNReal.toReal_sub_of_le hp₁₂.le (ENNReal.add_ne_top.mpr ⟨h1t, h2t⟩),
      ENNReal.toReal_add h1t h2t, ENNReal.toReal_one]
    ring
  exact ⟨hp_gt, hp_top, hq₁, hq₂, hr, hid⟩

/-! ### Local sharp Young inequality on Lie groups -/

/-- **Local sharp Young inequality on connected Lie groups (interior exponents)**:
on any connected finite-dimensional real Lie group $G$ equipped with left Haar measure $\mu$,
for interior exponents $1 < p_1, p_2 < \infty$ with $1 < p_1^{-1} + p_2^{-1}$ and any
$Y_0 > Y_{\mathbb{R}^{\dim G}}(p_1, p_2)$, there exists an open identity neighborhood
$V \ni 1$ such that the modular-twisted Young inequality holds with constant $Y_0$ for all
measurable functions $\varphi_1, \varphi_2 : G \to \mathbb{C}$ supported in $V$.

Reference: J. Bennett, N. Bez, S. Buschenhenke, M. G. Cowling, and T. C. Flock,
*On the nonlinear Brascamp-Lieb inequality*, Duke Math. J. **169** (2020), no. 17, 3291–3338,
Corollary 2.4 (`MR4173156`). -/
megatheorem bbbf_local_young_connected_interior
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) {Y₀ : ℝ}
    (hY₀ : becknerEuclideanYoungConst p₁ p₂ (TopologicalGroup.lieDim G) < Y₀) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      ∀ φ₁ φ₂ : G → ℂ, Measurable φ₁ → Measurable φ₂ →
        (∀ x, x ∉ V → φ₁ x = 0) → (∀ x, x ∉ V → φ₂ x = 0) →
        eLpNorm (modularTwistedConv p₁ μ φ₁ φ₂) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ ≤
          ENNReal.ofReal Y₀ * eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ

/-- **Local sharp Young inequality on general finite-dimensional real Lie groups**: on any
finite-dimensional real Lie group $G$ equipped with left Haar measure $\mu$ and any admissible
exponents $1 \le p_1, p_2 \le \infty$ with $1 \le p_1^{-1} + p_2^{-1}$, any constant
$Y_0 > Y_{\mathbb{R}^{\dim G}}(p_1, p_2)$ holds for `modularTwistedConv` on a sufficiently small
open identity neighborhood $V \ni 1$. -/
@[megatheorem_corollary]
theorem exists_open_modularTwistedConv_le_of_isFiniteDimRealLieGroup
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₁₂ : 1 ≤ p₁⁻¹ + p₂⁻¹) {Y₀ : ℝ}
    (hY₀ : becknerEuclideanYoungConst p₁ p₂ (TopologicalGroup.lieDim G) < Y₀) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      ∀ φ₁ φ₂ : G → ℂ, Measurable φ₁ → Measurable φ₂ →
        (∀ x, x ∉ V → φ₁ x = 0) → (∀ x, x ∉ V → φ₂ x = 0) →
        eLpNorm (modularTwistedConv p₁ μ φ₁ φ₂) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ ≤
          ENNReal.ofReal Y₀ * eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  let G₀ : OpenSubgroup G :=
    ⟨Subgroup.connectedComponentOfOne G, by
      change IsOpen (Subgroup.connectedComponentOfOne G : Set G)
      rw [Subgroup.coe_connectedComponentOfOne]
      exact hG.isOpen_connectedComponent 1⟩
  have hG₀_conn : IsConnected (connectedComponent (1 : G)) := isConnected_connectedComponent
  have : ConnectedSpace G₀ := Subtype.connectedSpace (by
    change IsConnected (Subgroup.connectedComponentOfOne G : Set G)
    rw [Subgroup.coe_connectedComponentOfOne]
    exact hG₀_conn)
  have hG₀ : TopologicalGroup.IsFiniteDimRealLieGroup G₀ := hG.openSubgroup G₀
  have : SecondCountableTopology G₀ := hG₀.secondCountableTopology_of_connected
  let μ₀ : Measure G₀ := μ.comap ((↑) : G₀ → G)
  have hdim : TopologicalGroup.lieDim G₀ = TopologicalGroup.lieDim G :=
    TopologicalGroup.lieDim_openSubgroup hG G₀
  have hV₀ : ∃ V₀ : Set G₀, IsOpen V₀ ∧ (1 : G₀) ∈ V₀ ∧
      ∀ ψ₁ ψ₂ : G₀ → ℂ, Measurable ψ₁ → Measurable ψ₂ →
        (∀ x, x ∉ V₀ → ψ₁ x = 0) → (∀ x, x ∉ V₀ → ψ₂ x = 0) →
        eLpNorm (modularTwistedConv p₁ μ₀ ψ₁ ψ₂) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ₀ ≤
          ENNReal.ofReal Y₀ * eLpNorm ψ₁ p₁ μ₀ * eLpNorm ψ₂ p₂ μ₀ := by
    have hbdry : ∀ (hbd : p₁ = 1 ∨ p₂ = 1 ∨ p₁⁻¹ + p₂⁻¹ = 1) (h1Y : 1 < Y₀),
        ∃ V₀ : Set G₀, IsOpen V₀ ∧ (1 : G₀) ∈ V₀ ∧
          ∀ ψ₁ ψ₂ : G₀ → ℂ, Measurable ψ₁ → Measurable ψ₂ →
            (∀ x, x ∉ V₀ → ψ₁ x = 0) → (∀ x, x ∉ V₀ → ψ₂ x = 0) →
            eLpNorm (modularTwistedConv p₁ μ₀ ψ₁ ψ₂) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ₀ ≤
              ENNReal.ofReal Y₀ * eLpNorm ψ₁ p₁ μ₀ * eLpNorm ψ₂ p₂ μ₀ := fun hbd h1Y ↦ by
      refine ⟨Set.univ, isOpen_univ, trivial, fun ψ₁ ψ₂ hψ₁ hψ₂ _ _ ↦ ?_⟩
      refine (eLpNorm_modularTwistedConv_le_of_boundary μ₀ hp₁ hp₂ hbd hψ₁ hψ₂).trans ?_
      have hY_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Y₀ := ENNReal.one_le_ofReal.mpr h1Y.le
      calc eLpNorm ψ₁ p₁ μ₀ * eLpNorm ψ₂ p₂ μ₀
          = 1 * eLpNorm ψ₁ p₁ μ₀ * eLpNorm ψ₂ p₂ μ₀ := by ring
        _ ≤ ENNReal.ofReal Y₀ * eLpNorm ψ₁ p₁ μ₀ * eLpNorm ψ₂ p₂ μ₀ := by gcongr
    rcases eq_or_lt_of_le hp₁ with rfl | hp₁_gt
    · exact hbdry (Or.inl rfl) (by simpa using hY₀)
    rcases eq_or_lt_of_le hp₂ with rfl | hp₂_gt
    · exact hbdry (Or.inr (Or.inl rfl)) (by simpa using hY₀)
    rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
    · have hp₂_eq : p₂ = 1 := le_antisymm (by simpa using hp₁₂) hp₂
      exact absurd hp₂_eq hp₂_gt.ne'
    rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
    · have hp₁_eq : p₁ = 1 := le_antisymm (by simpa using hp₁₂) hp₁
      exact absurd hp₁_eq hp₁_gt.ne'
    rcases eq_or_lt_of_le hp₁₂ with hp₁₂_eq | hp₁₂_gt
    · refine hbdry (Or.inr (Or.inr hp₁₂_eq.symm)) ?_
      rwa [becknerEuclideanYoungConst_of_inv_add_inv_eq_one hp₁₂_eq.symm] at hY₀
    · exact bbbf_local_young_connected_interior hG₀ μ₀ hp₁_gt hp₁_top.lt_top hp₂_gt
        hp₂_top.lt_top hp₁₂_gt (by simpa [hdim] using hY₀)
  obtain ⟨V₀, hV₀_open, h1_V₀, hV₀_bound⟩ := hV₀
  refine ⟨((↑) : G₀ → G) '' V₀, G₀.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V₀ hV₀_open,
    ⟨1, h1_V₀, rfl⟩, ?_⟩
  intro φ₁ φ₂ hφ₁ hφ₂ hφ₁_supp hφ₂_supp
  have hG₀_meas : MeasurableSet (G₀ : Set G) := G₀.isOpen.measurableSet
  have hφ₁_G₀ : ∀ x, x ∉ (G₀ : Set G) → φ₁ x = 0 := fun x hx ↦
    hφ₁_supp x fun ⟨y, _, hyx⟩ ↦ hx (hyx ▸ y.2)
  have hφ₂_G₀ : ∀ x, x ∉ (G₀ : Set G) → φ₂ x = 0 := fun x hx ↦
    hφ₂_supp x fun ⟨y, _, hyx⟩ ↦ hx (hyx ▸ y.2)
  have hφ₁_ae : φ₁ =ᵐ[μ.restrict (G₀ : Set G)ᶜ] 0 :=
    ae_restrict_of_forall_mem hG₀_meas.compl hφ₁_G₀
  have hφ₂_ae : φ₂ =ᵐ[μ.restrict (G₀ : Set G)ᶜ] 0 :=
    ae_restrict_of_forall_mem hG₀_meas.compl hφ₂_G₀
  rw [eLpNorm_modularTwistedConv_eq_openSubgroup μ G₀ p₁ (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ hφ₁_G₀ hφ₂_G₀,
    eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero hG₀_meas hφ₁_ae,
    eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero hG₀_meas hφ₂_ae]
  exact hV₀_bound (fun x : G₀ ↦ φ₁ x) (fun x : G₀ ↦ φ₂ x)
    (hφ₁.comp measurable_subtype_coe) (hφ₂.comp measurable_subtype_coe)
    (fun x hx ↦ hφ₁_supp x fun ⟨y, hy, hyx⟩ ↦ hx (Subtype.ext hyx ▸ hy))
    (fun x hx ↦ hφ₂_supp x fun ⟨y, hy, hyx⟩ ↦ hx (Subtype.ext hyx ▸ hy))

/-! ### Local optimality via exponential-chart scaling -/

/-- **Local optimality of Beckner's Euclidean constant on Lie groups**: on any finite-dimensional
real Lie group $G$ equipped with regular left Haar measure $\mu$, for every nonempty open set
$V \subseteq G$, interior exponents $1 < p_1, p_2 < \infty$ with $1 < p_1^{-1} + p_2^{-1}$, and
every $Y_0 < Y_{\mathbb{R}^{\dim G}}(p_1, p_2)$, there exist $L^{p_1}$- and $L^{p_2}$-normalized
continuous compactly supported witnesses $\varphi_1, \varphi_2 \in C_c(G; \mathbb{C})$ with
support in $V$ satisfying `ENNReal.ofReal Y₀ < eLpNorm (modularTwistedConv p₁ μ φ₁ φ₂) p μ`. -/
theorem exists_normalized_modularTwistedConv_gt_becknerEuclideanYoungConst
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {V : Set G} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) {Y₀ : ℝ}
    (hY₀ : Y₀ < becknerEuclideanYoungConst p₁ p₂ (TopologicalGroup.lieDim G)) :
    ∃ φ₁ φ₂ : G → ℂ, Continuous φ₁ ∧ HasCompactSupport φ₁ ∧
      Continuous φ₂ ∧ HasCompactSupport φ₂ ∧
      tsupport φ₁ ⊆ V ∧ tsupport φ₂ ⊆ V ∧
      eLpNorm φ₁ p₁ μ = 1 ∧ eLpNorm φ₂ p₂ μ = 1 ∧
      ENNReal.ofReal Y₀ < eLpNorm (modularTwistedConv p₁ μ φ₁ φ₂) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ := by
  classical
  obtain ⟨g₀, hg₀⟩ := hV_ne
  set d := TopologicalGroup.lieDim G
  obtain ⟨Y₁, hY₀_lt_Y₁, hY₁_lt⟩ :=
    exists_between (max_lt (becknerEuclideanYoungConst_pos p₁ p₂ d) hY₀)
  have hY₁_pos : 0 < Y₁ := (le_max_left _ _).trans_lt hY₀_lt_Y₁
  have hY₀_lt : Y₀ < Y₁ := (le_max_right _ _).trans_lt hY₀_lt_Y₁
  let G₀ : OpenSubgroup G :=
    ⟨Subgroup.connectedComponentOfOne G, by
      change IsOpen (Subgroup.connectedComponentOfOne G : Set G)
      rw [Subgroup.coe_connectedComponentOfOne]
      exact hG.isOpen_connectedComponent 1⟩
  have hG₀_conn : IsConnected (connectedComponent (1 : G)) := isConnected_connectedComponent
  have : ConnectedSpace G₀ := Subtype.connectedSpace (by
    change IsConnected (Subgroup.connectedComponentOfOne G : Set G)
    rw [Subgroup.coe_connectedComponentOfOne]
    exact hG₀_conn)
  have hG₀ : TopologicalGroup.IsFiniteDimRealLieGroup G₀ := hG.openSubgroup G₀
  have : SecondCountableTopology G₀ := hG₀.secondCountableTopology_of_connected
  let μ₀ : Measure G₀ := μ.comap ((↑) : G₀ → G)
  have hdim : TopologicalGroup.lieDim G₀ = d := TopologicalGroup.lieDim_openSubgroup hG G₀
  obtain ⟨cs₀, hcs₀⟩ := hG₀.exists_hasSmoothRealLieStructure_lieDim
  let W₀ : Set G₀ := ((↑) : G₀ → G) ⁻¹' ((g₀ * ·) ⁻¹' V ∩ (· * g₀) ⁻¹' V)
  have hW₀_open : IsOpen W₀ :=
    ((hV_open.preimage (continuous_const.mul continuous_id)).inter
      (hV_open.preimage (continuous_id.mul continuous_const))).preimage continuous_subtype_val
  have h1_W₀ : (1 : G₀) ∈ W₀ :=
    ⟨by simpa using hg₀, by simpa using hg₀⟩
  obtain ⟨r₃, W₃, Φ, Ψ, J, hr₃, hW₃_open, h1_W₃, hW₃_sub, hΦ_m, hΨ_m, hΦ0, hΨ1, hΦ_co, hΨ_co,
    hΦ_inv, hΨ_inv, hJ_nn, hJ0_pos, hJ_c0, hhaar, hlim⟩ :=
    exists_local_haar_chart_density hcs₀ μ₀ hW₀_open h1_W₀
  obtain ⟨R, f₁, f₂, hR, hf₁_c, hf₂_c, hf₁_nn, hf₂_nn, hf₁_supp, hf₂_supp,
    hI₁_pos, hI₁_fin, hI₂_pos, hI₂_fin, hlt_euc⟩ :=
    exists_support_subset_ball_lt_conv_becknerEuclideanYoungConst
      (d := TopologicalGroup.lieDim G₀) hp₁ hp₁_top hp₂ hp₂_top hp₁₂ (hdim.symm ▸ hY₁_lt)
  set p := (p₁⁻¹ + p₂⁻¹ - 1)⁻¹
  set q₁ := p₁.toReal; set q₂ := p₂.toReal; set r := p.toReal
  obtain ⟨hp_gt, hp_top, hq₁_pos, hq₂_pos, hr_pos, h_exp_eq⟩ :=
    interior_inv_toReal_sum hp₁ hp₁_top hp₂ hp₂_top hp₁₂
  set α : ℝ := 1 / q₁ + 1 / q₂
  have hα_pos : 0 < α := add_pos (one_div_pos.mpr hq₁_pos) (one_div_pos.mpr hq₂_pos)
  have h_eps : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      Y₀ * ((1 + ε) * J 0) ^ α < Y₁ * ((1 - ε) * J 0) ^ α := by
    have hc1 : ContinuousAt (fun t : ℝ ↦ Y₀ * ((1 + t) * J 0) ^ α) 0 :=
      continuousAt_const.mul (ContinuousAt.rpow_const
        (((continuousAt_const.add continuousAt_id).mul continuousAt_const))
        (Or.inl (by simpa using hJ0_pos.ne')))
    have hc2 : ContinuousAt (fun t : ℝ ↦ Y₁ * ((1 - t) * J 0) ^ α) 0 :=
      continuousAt_const.mul (ContinuousAt.rpow_const
        (((continuousAt_const.sub continuousAt_id).mul continuousAt_const))
        (Or.inl (by simpa using hJ0_pos.ne')))
    have h0_lt : Y₀ * ((1 + (0 : ℝ)) * J 0) ^ α < Y₁ * ((1 - (0 : ℝ)) * J 0) ^ α := by
      simp only [add_zero, sub_zero, one_mul]
      exact mul_lt_mul_of_pos_right hY₀_lt (Real.rpow_pos_of_pos hJ0_pos _)
    have hmem : Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∩
        {t : ℝ | Y₀ * ((1 + t) * J 0) ^ α < Y₁ * ((1 - t) * J 0) ^ α} ∈ 𝓝 (0 : ℝ) :=
      Filter.inter_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) (hc1.eventually_lt hc2 h0_lt)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
          Y₀ * ((1 + t) * J 0) ^ α < Y₁ * ((1 - t) * J 0) ^ α) ∧ t ∈ Set.Ioi (0 : ℝ) :=
      Filter.inter_mem (nhdsWithin_le_nhds hmem) self_mem_nhdsWithin
    obtain ⟨ε, ⟨⟨_, hε2⟩, hlt_ε⟩, hε0⟩ := hev.exists
    exact ⟨ε, hε0, hε2, hlt_ε⟩
  obtain ⟨ε, hε_pos, hε_half, hYc_lt⟩ := h_eps
  set c : ℝ := (1 - ε) * J 0
  set C : ℝ := (1 + ε) * J 0
  have hc_pos : 0 < c := mul_pos (by linarith) hJ0_pos
  have hc_lt_J : c < J 0 := by nlinarith
  have hJ_lt_C : J 0 < C := by nlinarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp (hJ_c0 (Ioo_mem_nhds hc_lt_J hJ_lt_C))
  set δ₁ : ℝ := min δ₀ r₃
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos hr₃
  have hδ₁_r₃ : δ₁ ≤ r₃ := min_le_right _ _
  have hJ_bounds : ∀ u ∈ Metric.ball 0 δ₁, c ≤ J u ∧ J u ≤ C := fun u hu ↦ by
    have hu₀ := hδ₀ (Metric.ball_subset_ball (min_le_left _ _) hu)
    exact ⟨hu₀.1.le, hu₀.2.le⟩
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (R / δ₁)
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by positivity
  have hs_R : ∀ {k}, K₀ ≤ k → R < s k * δ₁ := fun {k} hk ↦ by
    have hk_le : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : R / δ₁ < s k := hK₀.trans_le (by dsimp [s]; linarith)
    exact (div_lt_iff₀ hδ₁_pos).mp h1
  let ψ₁ : ℕ → G₀ → ℝ := fun k z ↦ if z ∈ W₃ then f₁ (s k • Ψ z) else 0
  let ψ₂ : ℕ → G₀ → ℝ := fun k z ↦ if z ∈ W₃ then f₂ (s k • Ψ z) else 0
  have hψ_props : ∀ (f : EuclideanSpace ℝ (Fin (TopologicalGroup.lieDim G₀)) → ℝ)
      (hf_c : Continuous f) (hf_nn : ∀ u, 0 ≤ f u)
      (hf_supp : Function.support f ⊆ Metric.ball 0 R) {k : ℕ} (hk : K₀ ≤ k),
      let ψ : G₀ → ℝ := fun z ↦ if z ∈ W₃ then f (s k • Ψ z) else 0
      Continuous ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ W₃ ∧ (∀ z, 0 ≤ ψ z) ∧
        (∀ z, z ∉ W₃ → ψ z = 0) ∧ (∀ u ∈ Metric.ball 0 r₃, ψ (Φ u) = f (s k • u)) := by
    intro f hf_c hf_nn hf_supp k hk ψ
    have hR_div : R / s k < δ₁ := (div_lt_iff₀ (hs_pos k)).mpr (by rw [mul_comm]; exact hs_R hk)
    have hR_r₃ : R / s k < r₃ := hR_div.trans_le hδ₁_r₃
    let K_k : Set G₀ := Φ '' Metric.closedBall 0 (R / s k)
    have hK_sub_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (TopologicalGroup.lieDim G₀)))
        (R / s k) ⊆ Metric.ball 0 r₃ := Metric.closedBall_subset_ball hR_r₃
    have hK_comp : IsCompact K_k :=
      (isCompact_closedBall 0 (R / s k)).image_of_continuousOn (hΦ_co.mono hK_sub_ball)
    have hK_W₃ : K_k ⊆ W₃ := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hΦ_inv u (hK_sub_ball hu)).1
    have hsupp_sub : Function.support ψ ⊆ K_k := by
      intro z hz
      by_cases hzW : z ∈ W₃
      · have hfz : f (s k • Ψ z) ≠ 0 := by simpa [ψ, hzW] using hz
        have hball : s k • Ψ z ∈ Metric.ball 0 R := hf_supp hfz
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hs_pos k).le]
          at hball
        have hΨ_cb : Ψ z ∈ Metric.closedBall 0 (R / s k) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact ((lt_div_iff₀' (hs_pos k)).mpr hball).le
        exact ⟨Ψ z, hΨ_cb, (hΨ_inv z hzW).2⟩
      · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hzW) hz
    have htsupp_sub : tsupport ψ ⊆ W₃ :=
      (closure_minimal hsupp_sub hK_comp.isClosed).trans hK_W₃
    refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub,
      htsupp_sub, ?_, ?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      intro z
      by_cases hzW : z ∈ W₃
      · have hev : (fun z' ↦ f (s k • Ψ z')) =ᶠ[𝓝 z] ψ :=
          Filter.eventuallyEq_of_mem (hW₃_open.mem_nhds hzW) fun z' hz' ↦
            (ite_eq_left_iff.mpr fun h ↦ absurd hz' h).symm
        exact ((hf_c.continuousAt.comp ((continuous_const_smul (s k)).continuousAt)).comp
          (hΨ_co.continuousAt (hW₃_open.mem_nhds hzW))).congr hev
      · have hzK : z ∉ K_k := fun hmem ↦ hzW (hK_W₃ hmem)
        have hev : (fun _ : G₀ ↦ (0 : ℝ)) =ᶠ[𝓝 z] ψ :=
          Filter.eventuallyEq_of_mem (hK_comp.isClosed.isOpen_compl.mem_nhds hzK) fun z' hz' ↦
            (by_contra fun hne ↦ hz' (hsupp_sub (Ne.symm hne)))
        exact continuousAt_const.congr hev
    · intro z
      by_cases hzW : z ∈ W₃
      · simp [ψ, hzW, hf_nn]
      · simp [ψ, hzW]
    · intro z hzW; exact ite_eq_right_iff.mpr fun h ↦ absurd h hzW
    · intro u hu
      dsimp only [ψ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hΦ_inv u hu).1 h, (hΦ_inv u hu).2]
  set I₁ := ∫⁻ u, ENNReal.ofReal (f₁ u ^ q₁) ∂volume
  set I₂ := ∫⁻ u, ENNReal.ofReal (f₂ u ^ q₂) ∂volume
  have h_lp_upper : ∀ (f : EuclideanSpace ℝ (Fin (TopologicalGroup.lieDim G₀)) → ℝ)
      (hf_c : Continuous f) (hf_nn : ∀ u, 0 ≤ f u)
      (hf_supp : Function.support f ⊆ Metric.ball 0 R)
      {pᵢ : ℝ≥0∞} (hpᵢ : 1 < pᵢ) (hpᵢ_top : pᵢ < ∞)
      (hI_pos : 0 < ∫⁻ y, ENNReal.ofReal (f y ^ pᵢ.toReal) ∂volume)
      (hI_fin : ∫⁻ y, ENNReal.ofReal (f y ^ pᵢ.toReal) ∂volume < ∞)
      {k : ℕ} (hk : K₀ ≤ k),
      let ψ : G₀ → ℝ := fun z ↦ if z ∈ W₃ then f (s k • Ψ z) else 0
      0 < eLpNorm (fun z ↦ (ψ z : ℂ)) pᵢ μ₀ ∧
        eLpNorm (fun z ↦ (ψ z : ℂ)) pᵢ μ₀ ≤
          ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ (1 / pᵢ.toReal)) *
            ENNReal.ofReal (C ^ (1 / pᵢ.toReal)) *
            (∫⁻ u, ENNReal.ofReal (f u ^ pᵢ.toReal) ∂volume) ^ (1 / pᵢ.toReal) := by
    intro f hf_c hf_nn hf_supp pᵢ hpᵢ hpᵢ_top hI_pos hI_fin k hk ψ
    obtain ⟨hψ_c, _, _, hψ_nn, hψ_van, hψ_Φ⟩ := hψ_props f hf_c hf_nn hf_supp hk
    have hq_pos : 0 < pᵢ.toReal := ENNReal.toReal_pos (zero_lt_one.trans hpᵢ).ne' hpᵢ_top.ne
    have hvan_ball : ∀ u, u ∉ Metric.ball 0 δ₁ → f (s k • u) = 0 := fun u hu ↦ by
      by_contra hne
      have hmem := hf_supp hne
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hs_pos k).le] at hmem
      have hle : s k * δ₁ ≤ s k * ‖u‖ := mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_ball, dist_zero_right] using hu) (hs_pos k).le
      exact absurd (hle.trans_lt hmem) (not_lt.mpr (hs_R hk).le)
    have hnorm_eq : eLpNorm (fun z ↦ (ψ z : ℂ)) pᵢ μ₀ =
        (∫⁻ u in Metric.ball 0 r₃,
          ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal (J u) ∂volume) ^
          (1 / pᵢ.toReal) := by
      have hψ_ae : AEStronglyMeasurable (fun z ↦ (ψ z : ℂ)) μ₀ :=
        (Complex.continuous_ofReal.comp hψ_c).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hpᵢ).ne' hpᵢ_top.ne hψ_ae]
      congr 1
      have hm_pow : Measurable (fun z : G₀ ↦ ‖(ψ z : ℂ)‖ₑ ^ pᵢ.toReal) :=
        (Complex.continuous_ofReal.comp hψ_c).measurable.eNorm.pow_const _
      have hvan_pow : ∀ z, z ∉ W₃ → ‖(ψ z : ℂ)‖ₑ ^ pᵢ.toReal = 0 := fun z hz ↦ by
        have hz0 : ψ z = 0 := hψ_van z hz
        rw [hz0, Complex.ofReal_zero, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
      rw [hhaar _ hm_pow hvan_pow]
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu ↦ ?_
      have hψu : ψ (Φ u) = f (s k • u) := hψ_Φ u hu
      change ‖(ψ (Φ u) : ℂ)‖ₑ ^ pᵢ.toReal * ENNReal.ofReal (J u) = _
      rw [hψu, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hf_nn _),
        ← ENNReal.ofReal_rpow_of_nonneg (hf_nn _) hq_pos.le]
    have h_scaled : ∫⁻ u, ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) ∂volume =
        ENNReal.ofReal ((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) *
          ∫⁻ y, ENNReal.ofReal (f y ^ pᵢ.toReal) ∂volume :=
      lintegral_comp_smul_euclidean (hs_pos k) (fun y ↦ ENNReal.ofReal (f y ^ pᵢ.toReal))
    have hm_f : Measurable (fun u ↦ ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal)) :=
      ENNReal.measurable_ofReal.comp
        ((hf_c.comp (continuous_const_smul (s k))).rpow_const fun _ ↦ Or.inr hq_pos.le).measurable
    have h_low : ENNReal.ofReal ((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) * ENNReal.ofReal c *
        (∫⁻ y, ENNReal.ofReal (f y ^ pᵢ.toReal) ∂volume) ≤
        ∫⁻ u in Metric.ball 0 r₃,
          ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal (J u) ∂volume := by
      have hsub : ∫⁻ u in Metric.ball 0 δ₁,
            ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal (J u) ∂volume ≤
          ∫⁻ u in Metric.ball 0 r₃,
            ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal (J u) ∂volume :=
        lintegral_mono_set (Metric.ball_subset_ball hδ₁_r₃)
      refine le_trans ?_ hsub
      have hpt : ∫⁻ u in Metric.ball 0 δ₁,
          ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal c ∂volume ≤
          ∫⁻ u in Metric.ball 0 δ₁,
            ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal (J u) ∂volume :=
        setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (.of_forall fun u hu ↦ by
          have hJu := ENNReal.ofReal_le_ofReal (hJ_bounds u hu).1
          gcongr)
      refine le_trans ?_ hpt
      have hfull : ∫⁻ u, ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal c ∂volume =
          ∫⁻ u in Metric.ball 0 δ₁,
            ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal c ∂volume := by
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Metric.ball 0 δ₁
        · rw [Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem hu, hvan_ball u hu, Real.zero_rpow hq_pos.ne',
            ENNReal.ofReal_zero, zero_mul]
      rw [← hfull, lintegral_mul_const _ hm_f, h_scaled]
      ring_nf; rfl
    have h_up : ∫⁻ u in Metric.ball 0 r₃,
          ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal (J u) ∂volume ≤
        ENNReal.ofReal ((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) * ENNReal.ofReal C *
          ∫⁻ y, ENNReal.ofReal (f y ^ pᵢ.toReal) ∂volume := by
      have hpt : ∫⁻ u in Metric.ball 0 r₃,
            ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal (J u) ∂volume ≤
          ∫⁻ u in Metric.ball 0 r₃,
            ENNReal.ofReal (f (s k • u) ^ pᵢ.toReal) * ENNReal.ofReal C ∂volume := by
        refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (.of_forall fun u _ ↦ ?_)
        by_cases hu : u ∈ Metric.ball 0 δ₁
        · have hJu := ENNReal.ofReal_le_ofReal (hJ_bounds u hu).2
          gcongr
        · simp [hvan_ball u hu, hq_pos.ne']
      refine hpt.trans ((setLIntegral_le_lintegral _ _).trans_eq ?_)
      rw [lintegral_mul_const _ hm_f, h_scaled]
      ring
    refine ⟨?_, ?_⟩
    · rw [hnorm_eq]
      refine ENNReal.rpow_pos ?_ (lt_of_le_of_lt h_up
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          hI_fin)).ne
      have hpos_pre : (0 : ℝ≥0∞) < ENNReal.ofReal ((s k)⁻¹ ^ TopologicalGroup.lieDim G₀) *
          ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (f y ^ pᵢ.toReal) ∂volume :=
        ENNReal.mul_pos (ENNReal.mul_pos
          (ENNReal.ofReal_pos.mpr
            (pow_pos (inv_pos.mpr (hs_pos k)) (TopologicalGroup.lieDim G₀))).ne'
          (ENNReal.ofReal_pos.mpr hc_pos).ne').ne' hI_pos.ne'
      exact hpos_pre.trans_le h_low
    · rw [hnorm_eq]
      refine (ENNReal.rpow_le_rpow h_up (one_div_pos.mpr hq_pos).le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq_pos).le,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq_pos).le,
        ← ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (inv_nonneg.mpr (hs_pos k).le) _)
          (one_div_pos.mpr hq_pos).le,
        ← ENNReal.ofReal_rpow_of_nonneg (hc_pos.le.trans (hc_lt_J.trans hJ_lt_C).le)
          (one_div_pos.mpr hq_pos).le]
  let Δ_wt : G₀ → ℝ := fun y ↦ (Measure.modularCharacter y : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal)
  have hΔ_c : Continuous Δ_wt :=
    (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).inv₀
      (fun y ↦ NNReal.coe_ne_zero.mpr (Measure.modularCharacterFun_pos y).ne') |>.rpow_const
      fun y ↦ Or.inl (inv_ne_zero (NNReal.coe_ne_zero.mpr (Measure.modularCharacterFun_pos y).ne'))
  have hΔ_nn : ∀ y, 0 ≤ Δ_wt y := fun y ↦ Real.rpow_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _)) _
  have hΔ_one : Δ_wt 1 = 1 := by simp [Δ_wt]
  let F_in : EuclideanSpace ℝ (Fin (TopologicalGroup.lieDim G₀)) →
      EuclideanSpace ℝ (Fin (TopologicalGroup.lieDim G₀)) → ℕ → ℝ≥0∞ :=
    fun w y k ↦ ENNReal.ofReal (f₁ y) *
      ENNReal.ofReal (ψ₂ k ((Φ ((s k)⁻¹ • y))⁻¹ * Φ ((s k)⁻¹ • w))) *
      ENNReal.ofReal (Δ_wt ((Φ ((s k)⁻¹ • y))⁻¹ * Φ ((s k)⁻¹ • w)))
  let M : ℕ → ℝ≥0∞ := fun k ↦
    ∫⁻ w, Set.indicator (Metric.ball 0 (s k * δ₁))
      (fun w' ↦ (∫⁻ y, F_in w' y k ∂volume) ^ r) w ∂volume
  let φc : ℕ → G₀ → ℂ := fun k ↦
    modularTwistedConv p₁ μ₀ (fun z ↦ (ψ₁ k z : ℂ)) (fun z ↦ (ψ₂ k z : ℂ))
  have h_conv_lower : ∀ {k : ℕ}, K₀ ≤ k →
      ENNReal.ofReal (c ^ α) * ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ α) *
          (M k) ^ (1 / r) ≤
        eLpNorm (φc k) p μ₀ := by
    intro k hk
    obtain ⟨hψ₁_c, hψ₁_s, _, hψ₁_nn, hψ₁_van, hψ₁_Φ⟩ := hψ_props f₁ hf₁_c hf₁_nn hf₁_supp hk
    obtain ⟨hψ₂_c, hψ₂_s, _, hψ₂_nn, _, _⟩ := hψ_props f₂ hf₂_c hf₂_nn hf₂_supp hk
    have hφc_c : Continuous (φc k) :=
      continuous_modularTwistedConv_of_hasCompactSupport p₁ μ₀
        (Complex.continuous_ofReal.comp hψ₁_c)
        (hψ₁_s.comp_left Complex.ofReal_zero)
        (Complex.continuous_ofReal.comp hψ₂_c)
        (hψ₂_s.comp_left Complex.ofReal_zero)
    have hvan_f₁ : ∀ u, u ∉ Metric.ball 0 δ₁ → f₁ (s k • u) = 0 := fun u hu ↦ by
      by_contra hne
      have hmem := hf₁_supp hne
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hs_pos k).le] at hmem
      have hle : s k * δ₁ ≤ s k * ‖u‖ := mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_ball, dist_zero_right] using hu) (hs_pos k).le
      exact absurd (hle.trans_lt hmem) (not_lt.mpr (hs_R hk).le)
    have hvan_f₁_y : ∀ y, y ∉ Metric.ball 0 (s k * δ₁) → f₁ y = 0 := fun y hy ↦ by
      by_contra hne
      have hmem := hf₁_supp hne
      rw [Metric.mem_ball, dist_zero_right] at hmem hy
      exact hy (hmem.trans (hs_R hk))
    have h_inner_low : ∀ w : EuclideanSpace ℝ (Fin (TopologicalGroup.lieDim G₀)),
        ENNReal.ofReal c * ENNReal.ofReal ((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) *
            (∫⁻ y, F_in w y k ∂volume) ≤
          ‖φc k (Φ ((s k)⁻¹ • w))‖ₑ := by
      intro w
      rw [show φc k (Φ ((s k)⁻¹ • w)) =
          modularTwistedConv p₁ μ₀ (fun z ↦ (ψ₁ k z : ℂ)) (fun z ↦ (ψ₂ k z : ℂ))
            (Φ ((s k)⁻¹ • w)) from rfl,
        enorm_modularTwistedConv_ofReal_nonneg p₁ μ₀ hψ₁_c hψ₁_s hψ₂_c hψ₁_nn hψ₂_nn]
      have hm_in : Measurable (fun g : G₀ ↦ ENNReal.ofReal (ψ₁ k g) *
          ENNReal.ofReal (ψ₂ k (g⁻¹ * Φ ((s k)⁻¹ • w))) *
          ENNReal.ofReal (Δ_wt (g⁻¹ * Φ ((s k)⁻¹ • w)))) :=
        ((ENNReal.measurable_ofReal.comp hψ₁_c.measurable).mul
          (ENNReal.measurable_ofReal.comp
            (hψ₂_c.comp (continuous_inv.mul continuous_const)).measurable)).mul
          (ENNReal.measurable_ofReal.comp
            (hΔ_c.comp (continuous_inv.mul continuous_const)).measurable)
      have hvan_in : ∀ g : G₀, g ∉ W₃ →
          ENNReal.ofReal (ψ₁ k g) * ENNReal.ofReal (ψ₂ k (g⁻¹ * Φ ((s k)⁻¹ • w))) *
            ENNReal.ofReal (Δ_wt (g⁻¹ * Φ ((s k)⁻¹ • w))) = 0 := fun g hg ↦ by
        have h0 : ψ₁ k g = 0 := hψ₁_van g hg
        rw [h0, ENNReal.ofReal_zero, zero_mul, zero_mul]
      rw [hhaar _ hm_in hvan_in]
      have hsub : ∫⁻ v in Metric.ball 0 δ₁,
            (ENNReal.ofReal (ψ₁ k (Φ v)) *
              ENNReal.ofReal (ψ₂ k ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w))) *
              ENNReal.ofReal (Δ_wt ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w)))) * ENNReal.ofReal (J v) ∂volume ≤
          ∫⁻ v in Metric.ball 0 r₃,
            (ENNReal.ofReal (ψ₁ k (Φ v)) *
              ENNReal.ofReal (ψ₂ k ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w))) *
              ENNReal.ofReal (Δ_wt ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w)))) *
              ENNReal.ofReal (J v) ∂volume :=
        lintegral_mono_set (Metric.ball_subset_ball hδ₁_r₃)
      refine le_trans ?_ hsub
      have hpt : ∫⁻ v in Metric.ball 0 δ₁,
          (ENNReal.ofReal (f₁ (s k • v)) *
            ENNReal.ofReal (ψ₂ k ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w))) *
            ENNReal.ofReal (Δ_wt ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w)))) * ENNReal.ofReal c ∂volume ≤
          ∫⁻ v in Metric.ball 0 δ₁,
            (ENNReal.ofReal (ψ₁ k (Φ v)) *
              ENNReal.ofReal (ψ₂ k ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w))) *
              ENNReal.ofReal (Δ_wt ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w)))) *
              ENNReal.ofReal (J v) ∂volume := by
        refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (.of_forall fun v hv ↦ ?_)
        have hΦv : ψ₁ k (Φ v) = f₁ (s k • v) := hψ₁_Φ v (Metric.ball_subset_ball hδ₁_r₃ hv)
        rw [hΦv]
        have hJv := ENNReal.ofReal_le_ofReal (hJ_bounds v hv).1
        gcongr
      refine le_trans ?_ hpt
      have hfull : ∫⁻ v, (ENNReal.ofReal (f₁ (s k • v)) *
            ENNReal.ofReal (ψ₂ k ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w))) *
            ENNReal.ofReal (Δ_wt ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w)))) *
            ENNReal.ofReal c ∂volume =
          ∫⁻ v in Metric.ball 0 δ₁,
            (ENNReal.ofReal (f₁ (s k • v)) *
              ENNReal.ofReal (ψ₂ k ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w))) *
              ENNReal.ofReal (Δ_wt ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w)))) *
              ENNReal.ofReal c ∂volume := by
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
        refine lintegral_congr fun v ↦ ?_
        by_cases hv : v ∈ Metric.ball 0 δ₁
        · rw [Set.indicator_of_mem hv]
        · rw [Set.indicator_of_notMem hv, hvan_f₁ v hv, ENNReal.ofReal_zero, zero_mul, zero_mul,
            zero_mul]
      have hm_full : Measurable (fun v ↦ ENNReal.ofReal (f₁ (s k • v)) *
          ENNReal.ofReal (ψ₂ k ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w))) *
          ENNReal.ofReal (Δ_wt ((Φ v)⁻¹ * Φ ((s k)⁻¹ • w)))) :=
        ((ENNReal.measurable_ofReal.comp
          (hf₁_c.comp (continuous_const_smul (s k))).measurable).mul
          (ENNReal.measurable_ofReal.comp
            (hψ₂_c.measurable.comp (hΦ_m.inv.mul measurable_const)))).mul
          (ENNReal.measurable_ofReal.comp
            (hΔ_c.measurable.comp (hΦ_m.inv.mul measurable_const)))
      rw [← hfull, lintegral_mul_const _ hm_full, mul_comm _ (ENNReal.ofReal c), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hsc := lintegral_comp_smul_euclidean (hs_pos k) (fun y ↦ F_in w y k)
      refine hsc.symm.le.trans_eq ?_
      refine lintegral_congr fun v ↦ ?_
      dsimp only [F_in]
      rw [smul_smul, inv_mul_cancel₀ (hs_pos k).ne', one_smul]
    have h_outer : ENNReal.ofReal c * ENNReal.ofReal ((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) *
          ((ENNReal.ofReal c * ENNReal.ofReal ((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀))) ^ r * M k) ≤
        ∫⁻ g' : G₀, ‖φc k g'‖ₑ ^ r ∂μ₀ := by
      have hm_out : Measurable (fun g' : G₀ ↦ if g' ∈ W₃ then ‖φc k g'‖ₑ ^ r else 0) :=
        Measurable.ite hW₃_open.measurableSet (hφc_c.measurable.eNorm.pow_const r) measurable_const
      have h_le_full : ∫⁻ g' : G₀, (if g' ∈ W₃ then ‖φc k g'‖ₑ ^ r else 0) ∂μ₀ ≤
          ∫⁻ g' : G₀, ‖φc k g'‖ₑ ^ r ∂μ₀ :=
        lintegral_mono fun g' ↦ by
          by_cases hg' : g' ∈ W₃
          · simp [hg']
          · simp [hg']
      refine le_trans ?_ h_le_full
      rw [hhaar _ hm_out (fun g' hg' ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hg')]
      have hsub : ∫⁻ u in Metric.ball 0 δ₁,
            (if Φ u ∈ W₃ then ‖φc k (Φ u)‖ₑ ^ r else 0) * ENNReal.ofReal (J u) ∂volume ≤
          ∫⁻ u in Metric.ball 0 r₃,
            (if Φ u ∈ W₃ then ‖φc k (Φ u)‖ₑ ^ r else 0) * ENNReal.ofReal (J u) ∂volume :=
        lintegral_mono_set (Metric.ball_subset_ball hδ₁_r₃)
      refine le_trans ?_ hsub
      have hpt : ∫⁻ u in Metric.ball 0 δ₁, ‖φc k (Φ u)‖ₑ ^ r * ENNReal.ofReal c ∂volume ≤
          ∫⁻ u in Metric.ball 0 δ₁,
            (if Φ u ∈ W₃ then ‖φc k (Φ u)‖ₑ ^ r else 0) * ENNReal.ofReal (J u) ∂volume := by
        refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (.of_forall fun u hu ↦ ?_)
        have huW : Φ u ∈ W₃ := (hΦ_inv u (Metric.ball_subset_ball hδ₁_r₃ hu)).1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd huW h]
        have hJu := ENNReal.ofReal_le_ofReal (hJ_bounds u hu).1
        gcongr
      refine le_trans ?_ hpt
      have hpull : ∫⁻ u in Metric.ball 0 δ₁, ‖φc k (Φ u)‖ₑ ^ r * ENNReal.ofReal c ∂volume =
          ENNReal.ofReal c * ∫⁻ u, Set.indicator (Metric.ball 0 δ₁)
            (fun u' ↦ ‖φc k (Φ u')‖ₑ ^ r) u ∂volume := by
        have hm_ind : Measurable (Set.indicator (Metric.ball 0 δ₁)
            (fun u' ↦ ‖φc k (Φ u')‖ₑ ^ r)) :=
          ((hφc_c.measurable.comp hΦ_m).eNorm.pow_const r).indicator
            Metric.isOpen_ball.measurableSet
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, ← lintegral_const_mul _ hm_ind]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Metric.ball 0 δ₁
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_comm]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
      rw [hpull]
      have hsc_out : ∫⁻ u, Set.indicator (Metric.ball 0 δ₁)
            (fun u' ↦ ‖φc k (Φ u')‖ₑ ^ r) u ∂volume =
          ENNReal.ofReal ((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) *
            ∫⁻ w, Set.indicator (Metric.ball 0 (s k * δ₁))
              (fun w' ↦ ‖φc k (Φ ((s k)⁻¹ • w'))‖ₑ ^ r) w ∂volume := by
        have heq := lintegral_comp_smul_euclidean (hs_pos k)
          (Set.indicator (Metric.ball 0 (s k * δ₁))
            (fun w' ↦ ‖φc k (Φ ((s k)⁻¹ • w'))‖ₑ ^ r))
        refine (lintegral_congr fun u ↦ ?_).trans heq
        have hmem : s k • u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin _)) (s k * δ₁) ↔
            u ∈ Metric.ball 0 δ₁ := by
          rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (hs_pos k).le]
          exact mul_lt_mul_iff_right₀ (hs_pos k)
        by_cases hu : u ∈ Metric.ball 0 δ₁
        · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu, smul_smul,
            inv_mul_cancel₀ (hs_pos k).ne', one_smul]
        · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
      rw [hsc_out]
      rw [← mul_assoc (ENNReal.ofReal c)]
      gcongr
      have hm_F : Measurable (fun w' ↦ (∫⁻ y, F_in w' y k ∂volume) ^ r) := by
        have hm_prod : Measurable (fun q : EuclideanSpace ℝ (Fin (TopologicalGroup.lieDim G₀)) ×
            EuclideanSpace ℝ (Fin (TopologicalGroup.lieDim G₀)) ↦ F_in q.1 q.2 k) :=
          ((ENNReal.measurable_ofReal.comp (hf₁_c.measurable.comp measurable_snd)).mul
            (ENNReal.measurable_ofReal.comp (hψ₂_c.measurable.comp
              ((hΦ_m.comp ((continuous_const_smul (s k)⁻¹).measurable.comp measurable_snd)).inv.mul
                (hΦ_m.comp ((continuous_const_smul (s k)⁻¹).measurable.comp
                  measurable_fst)))))).mul
            (ENNReal.measurable_ofReal.comp (hΔ_c.measurable.comp
              ((hΦ_m.comp ((continuous_const_smul (s k)⁻¹).measurable.comp measurable_snd)).inv.mul
                (hΦ_m.comp ((continuous_const_smul (s k)⁻¹).measurable.comp measurable_fst)))))
        exact hm_prod.lintegral_prod_right'.pow_const r
      rw [← lintegral_const_mul _ (hm_F.indicator Metric.isOpen_ball.measurableSet)]
      refine lintegral_mono fun w ↦ ?_
      by_cases hw : w ∈ Metric.ball 0 (s k * δ₁)
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
        exact (ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le).ge.trans
          (ENNReal.rpow_le_rpow (h_inner_low w) hr_pos.le)
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, mul_zero]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp_gt).ne' hp_top
      hφc_c.aestronglyMeasurable]
    have hrpow_id : ∀ x : ℝ, 0 < x →
        (ENNReal.ofReal x) ^ (1 / r) * ((ENNReal.ofReal x) ^ r) ^ (1 / r) =
          ENNReal.ofReal (x ^ α) := by
      intro x hx
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos hx, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
        ← Real.rpow_add_one hx.ne']
      congr 2; linarith [h_exp_eq]
    have hpow_comb : (ENNReal.ofReal c * ENNReal.ofReal ((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) *
        ((ENNReal.ofReal c * ENNReal.ofReal ((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀))) ^ r * M k)) ^
          (1 / r) =
        ENNReal.ofReal (c ^ α) * ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ α) *
          (M k) ^ (1 / r) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr_pos).le,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr_pos).le,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr_pos).le,
        ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr_pos).le]
      calc (ENNReal.ofReal c ^ (1 / r) *
              (ENNReal.ofReal ((s k)⁻¹ ^ TopologicalGroup.lieDim G₀)) ^ (1 / r)) *
              ((ENNReal.ofReal c ^ r) ^ (1 / r) *
                ((ENNReal.ofReal ((s k)⁻¹ ^ TopologicalGroup.lieDim G₀) ^ r) ^ (1 / r)) *
                M k ^ (1 / r))
          = (ENNReal.ofReal c ^ (1 / r) * (ENNReal.ofReal c ^ r) ^ (1 / r)) *
              ((ENNReal.ofReal ((s k)⁻¹ ^ TopologicalGroup.lieDim G₀)) ^ (1 / r) *
                ((ENNReal.ofReal ((s k)⁻¹ ^ TopologicalGroup.lieDim G₀) ^ r) ^ (1 / r))) *
              M k ^ (1 / r) := by ring
        _ = ENNReal.ofReal (c ^ α) *
              ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ α) *
              M k ^ (1 / r) := by
            rw [hrpow_id c hc_pos, hrpow_id _ (pow_pos (inv_pos.mpr (hs_pos k)) _)]
    rw [← hpow_comb]
    exact ENNReal.rpow_le_rpow h_outer (one_div_pos.mpr hr_pos).le
  have h_fatou : (∫⁻ w, (∫⁻ y, ENNReal.ofReal (f₁ y * f₂ (w - y)) ∂volume) ^ r ∂volume) ^
        (1 / r) ≤ Filter.liminf (fun k ↦ (M k) ^ (1 / r)) atTop := by
    refine le_trans (ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hr_pos).le)
      (rpow_liminf_le_liminf_rpow (one_div_pos.mpr hr_pos))
    have hM_meas : ∀ k : ℕ, Measurable (fun w ↦ Set.indicator (Metric.ball 0 (s k * δ₁))
        (fun w' ↦ (∫⁻ y, F_in w' y k ∂volume) ^ r) w) := fun k ↦ by
      refine Measurable.indicator ?_ Metric.isOpen_ball.measurableSet
      have hψ₂_m : Measurable (ψ₂ k) :=
        Measurable.ite hW₃_open.measurableSet
          (hf₂_c.measurable.comp ((continuous_const_smul (s k)).measurable.comp hΨ_m))
          measurable_const
      have hm_prod : Measurable (fun q : EuclideanSpace ℝ (Fin (TopologicalGroup.lieDim G₀)) ×
          EuclideanSpace ℝ (Fin (TopologicalGroup.lieDim G₀)) ↦ F_in q.1 q.2 k) :=
        ((ENNReal.measurable_ofReal.comp (hf₁_c.measurable.comp measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp (hψ₂_m.comp
            ((hΦ_m.comp ((continuous_const_smul (s k)⁻¹).measurable.comp measurable_snd)).inv.mul
              (hΦ_m.comp ((continuous_const_smul (s k)⁻¹).measurable.comp
                measurable_fst)))))).mul
          (ENNReal.measurable_ofReal.comp (hΔ_c.measurable.comp
            ((hΦ_m.comp ((continuous_const_smul (s k)⁻¹).measurable.comp measurable_snd)).inv.mul
              (hΦ_m.comp ((continuous_const_smul (s k)⁻¹).measurable.comp measurable_fst)))))
      exact hm_prod.lintegral_prod_right'.pow_const r
    refine le_trans ?_ (lintegral_liminf_le hM_meas)
    refine lintegral_mono fun w ↦ ?_
    have hs_atTop : Tendsto (fun k : ℕ ↦ s k * δ₁) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hδ₁_pos
    have hw_ev : ∀ᶠ k in atTop, w ∈ Metric.ball 0 (s k * δ₁) :=
      (hs_atTop.eventually_gt_atTop ‖w‖).mono fun k hk ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hk
    have hcongr_w : Filter.liminf (fun k ↦ Set.indicator (Metric.ball 0 (s k * δ₁))
        (fun w' ↦ (∫⁻ y, F_in w' y k ∂volume) ^ r) w) atTop =
        Filter.liminf (fun k ↦ (∫⁻ y, F_in w y k ∂volume) ^ r) atTop :=
      Filter.liminf_congr (hw_ev.mono fun k hk ↦ Set.indicator_of_mem hk _)
    rw [hcongr_w]
    refine le_trans (ENNReal.rpow_le_rpow ?_ hr_pos.le) (rpow_liminf_le_liminf_rpow hr_pos)
    have hF_meas : ∀ k : ℕ, Measurable (fun y ↦ F_in w y k) := fun k ↦ by
      have hψ₂_m : Measurable (ψ₂ k) :=
        Measurable.ite hW₃_open.measurableSet
          (hf₂_c.measurable.comp ((continuous_const_smul (s k)).measurable.comp hΨ_m))
          measurable_const
      exact ((ENNReal.measurable_ofReal.comp hf₁_c.measurable).mul
        (ENNReal.measurable_ofReal.comp (hψ₂_m.comp
          ((hΦ_m.comp (continuous_const_smul (s k)⁻¹).measurable).inv.mul measurable_const)))).mul
        (ENNReal.measurable_ofReal.comp (hΔ_c.measurable.comp
          ((hΦ_m.comp (continuous_const_smul (s k)⁻¹).measurable).inv.mul measurable_const)))
    refine le_trans ?_ (lintegral_liminf_le hF_meas)
    refine lintegral_mono fun y ↦ ?_
    have h_lim_pt : Tendsto (fun k ↦ F_in w y k) atTop
        (𝓝 (ENNReal.ofReal (f₁ y * f₂ (w - y)))) := by
      have hs_inv : Tendsto (fun k : ℕ ↦ (s k)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hΦ_at0 : ContinuousAt Φ 0 :=
        hΦ_co.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₃))
      have hz_t : Tendsto (fun k : ℕ ↦ (Φ ((s k)⁻¹ • y))⁻¹ * Φ ((s k)⁻¹ • w)) atTop
          (𝓝 (1 : G₀)) := by
        have hy_t : Tendsto (fun k : ℕ ↦ Φ ((s k)⁻¹ • y)) atTop (𝓝 (1 : G₀)) :=
          hΦ0 ▸ hΦ_at0.tendsto.comp (zero_smul ℝ y ▸ hs_inv.smul_const y)
        have hw_t : Tendsto (fun k : ℕ ↦ Φ ((s k)⁻¹ • w)) atTop (𝓝 (1 : G₀)) :=
          hΦ0 ▸ hΦ_at0.tendsto.comp (zero_smul ℝ w ▸ hs_inv.smul_const w)
        simpa using hy_t.inv.mul hw_t
      have hz_W₃ : ∀ᶠ k in atTop, (Φ ((s k)⁻¹ • y))⁻¹ * Φ ((s k)⁻¹ • w) ∈ W₃ :=
        hz_t (hW₃_open.mem_nhds h1_W₃)
      have hψ₂_t : Tendsto (fun k ↦ ψ₂ k ((Φ ((s k)⁻¹ • y))⁻¹ * Φ ((s k)⁻¹ • w))) atTop
          (𝓝 (f₂ (w - y))) :=
        (hf₂_c.continuousAt.tendsto.comp (hlim y w)).congr'
          (hz_W₃.mono fun k hk ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)
      have hΔ_t : Tendsto (fun k ↦ Δ_wt ((Φ ((s k)⁻¹ • y))⁻¹ * Φ ((s k)⁻¹ • w))) atTop
          (𝓝 1) := by
        have ht := hΔ_c.continuousAt.tendsto.comp hz_t
        rwa [hΔ_one] at ht
      have hprod_t : Tendsto (fun k ↦ f₁ y *
          ψ₂ k ((Φ ((s k)⁻¹ • y))⁻¹ * Φ ((s k)⁻¹ • w)) *
          Δ_wt ((Φ ((s k)⁻¹ • y))⁻¹ * Φ ((s k)⁻¹ • w))) atTop (𝓝 (f₁ y * f₂ (w - y))) := by
        simpa using (tendsto_const_nhds.mul hψ₂_t).mul hΔ_t
      refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprod_t).congr'
        (.of_forall fun k ↦ ?_)
      have hψ₂_nn : 0 ≤ ψ₂ k ((Φ ((s k)⁻¹ • y))⁻¹ * Φ ((s k)⁻¹ • w)) := by
        by_cases hmem : (Φ ((s k)⁻¹ • y))⁻¹ * Φ ((s k)⁻¹ • w) ∈ W₃
        · simp [ψ₂, hmem, hf₂_nn]
        · simp [ψ₂, hmem]
      dsimp only [Function.comp_def, F_in]
      rw [← ENNReal.ofReal_mul (hf₁_nn y), ← ENNReal.ofReal_mul (mul_nonneg (hf₁_nn y) hψ₂_nn)]
    rw [h_lim_pt.liminf_eq]
  have hcα_pos : 0 < ENNReal.ofReal (c ^ α) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc_pos _)
  have hcα_top : ENNReal.ofReal (c ^ α) ≠ ∞ := ENNReal.ofReal_ne_top
  have hL_lt : ENNReal.ofReal (Y₀ * C ^ α) * I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂) <
      ENNReal.ofReal (c ^ α) * Filter.liminf (fun k ↦ (M k) ^ (1 / r)) atTop := by
    have hY_lt_E : ENNReal.ofReal (Y₀ * C ^ α) < ENNReal.ofReal (Y₁ * c ^ α) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos hY₁_pos (Real.rpow_pos_of_pos hc_pos _))).mpr hYc_lt
    have hprod_pos : 0 < I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂) :=
      ENNReal.mul_pos (ENNReal.rpow_pos hI₁_pos hI₁_fin.ne).ne'
        (ENNReal.rpow_pos hI₂_pos hI₂_fin.ne).ne'
    have hprod_top : I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂) < ∞ :=
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI₁_fin.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI₂_fin.ne)
    calc ENNReal.ofReal (Y₀ * C ^ α) * I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂)
        = ENNReal.ofReal (Y₀ * C ^ α) * (I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂)) := by ring
      _ < ENNReal.ofReal (Y₁ * c ^ α) * (I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂)) :=
          ENNReal.mul_lt_mul_left hprod_pos.ne' hprod_top.ne hY_lt_E
      _ = ENNReal.ofReal (c ^ α) * (ENNReal.ofReal Y₁ * I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂)) := by
          rw [ENNReal.ofReal_mul hY₁_pos.le]; ring
      _ < ENNReal.ofReal (c ^ α) *
            (∫⁻ w, (∫⁻ y, ENNReal.ofReal (f₁ y * f₂ (w - y)) ∂volume) ^ r ∂volume) ^ (1 / r) :=
          ENNReal.mul_lt_mul_right hcα_pos.ne' hcα_top hlt_euc
      _ ≤ ENNReal.ofReal (c ^ α) * Filter.liminf (fun k ↦ (M k) ^ (1 / r)) atTop := by
          gcongr
  have hdiv_lt : (ENNReal.ofReal (Y₀ * C ^ α) * I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂)) /
      ENNReal.ofReal (c ^ α) < Filter.liminf (fun k ↦ (M k) ^ (1 / r)) atTop :=
    ENNReal.div_lt_of_lt_mul' hL_lt
  have hev_M : ∀ᶠ k in atTop,
      ENNReal.ofReal (Y₀ * C ^ α) * I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂) <
        ENNReal.ofReal (c ^ α) * (M k) ^ (1 / r) := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hdiv_lt
      ⟨0, Filter.Eventually.of_forall fun _ ↦ zero_le⟩] with k hk
    rw [mul_comm (ENNReal.ofReal (c ^ α))]
    exact (ENNReal.div_lt_iff (Or.inl hcα_pos.ne') (Or.inl hcα_top)).mp hk
  obtain ⟨k, hk_lt, hk_ge⟩ := (hev_M.and (eventually_ge_atTop K₀)).exists
  obtain ⟨hψ₁_c, hψ₁_s, hψ₁_W₃, _, hψ₁_van, _⟩ := hψ_props f₁ hf₁_c hf₁_nn hf₁_supp hk_ge
  obtain ⟨hψ₂_c, hψ₂_s, hψ₂_W₃, _, hψ₂_van, _⟩ := hψ_props f₂ hf₂_c hf₂_nn hf₂_supp hk_ge
  obtain ⟨hn₁_pos, hn₁_up⟩ := h_lp_upper f₁ hf₁_c hf₁_nn hf₁_supp hp₁ hp₁_top hI₁_pos hI₁_fin hk_ge
  obtain ⟨hψ₂_pos, hψ₂_up⟩ := h_lp_upper f₂ hf₂_c hf₂_nn hf₂_supp hp₂ hp₂_top hI₂_pos hI₂_fin hk_ge
  have hconv_lt_k : ENNReal.ofReal Y₀ * eLpNorm (fun z ↦ (ψ₁ k z : ℂ)) p₁ μ₀ *
        eLpNorm (fun z ↦ (ψ₂ k z : ℂ)) p₂ μ₀ < eLpNorm (φc k) p μ₀ := by
    have hsα_pos : 0 < ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ α) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (pow_pos (inv_pos.mpr (hs_pos k)) _) _)
    have hsα_top : ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ α) ≠ ∞ :=
      ENNReal.ofReal_ne_top
    have hs_split : ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ α) =
        ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ (1 / q₁)) *
          ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ (1 / q₂)) := by
      have hp_pos : 0 < (s k)⁻¹ ^ (TopologicalGroup.lieDim G₀) :=
        pow_pos (inv_pos.mpr (hs_pos k)) _
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hp_pos.le _), ← Real.rpow_add hp_pos]
    have hC_split : ENNReal.ofReal (C ^ α) =
        ENNReal.ofReal (C ^ (1 / q₁)) * ENNReal.ofReal (C ^ (1 / q₂)) := by
      have hC_pos : 0 < C := hc_pos.trans (hc_lt_J.trans hJ_lt_C)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC_pos.le _), ← Real.rpow_add hC_pos]
    have h_lhs_le : ENNReal.ofReal Y₀ * eLpNorm (fun z ↦ (ψ₁ k z : ℂ)) p₁ μ₀ *
          eLpNorm (fun z ↦ (ψ₂ k z : ℂ)) p₂ μ₀ ≤
        ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ α) *
          (ENNReal.ofReal (Y₀ * C ^ α) * I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂)) := by
      have h12 : eLpNorm (fun z ↦ (ψ₁ k z : ℂ)) p₁ μ₀ *
            eLpNorm (fun z ↦ (ψ₂ k z : ℂ)) p₂ μ₀ ≤
          ENNReal.ofReal (((s k)⁻¹ ^ (TopologicalGroup.lieDim G₀)) ^ α) * ENNReal.ofReal (C ^ α) *
            (I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂)) := by
        calc eLpNorm (fun z ↦ (ψ₁ k z : ℂ)) p₁ μ₀ * eLpNorm (fun z ↦ (ψ₂ k z : ℂ)) p₂ μ₀
            ≤ (ENNReal.ofReal (((s k)⁻¹ ^ TopologicalGroup.lieDim G₀) ^ (1 / q₁)) *
                  ENNReal.ofReal (C ^ (1 / q₁)) * I₁ ^ (1 / q₁)) *
                (ENNReal.ofReal (((s k)⁻¹ ^ TopologicalGroup.lieDim G₀) ^ (1 / q₂)) *
                  ENNReal.ofReal (C ^ (1 / q₂)) * I₂ ^ (1 / q₂)) :=
                mul_le_mul' hn₁_up hψ₂_up
          _ = ENNReal.ofReal (((s k)⁻¹ ^ TopologicalGroup.lieDim G₀) ^ α) * ENNReal.ofReal (C ^ α) *
                (I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂)) := by
                rw [hs_split, hC_split]; ring
      by_cases hY0 : 0 ≤ Y₀
      · have hYC : ENNReal.ofReal Y₀ * ENNReal.ofReal (C ^ α) = ENNReal.ofReal (Y₀ * C ^ α) :=
          (ENNReal.ofReal_mul hY0).symm
        calc ENNReal.ofReal Y₀ * eLpNorm (fun z ↦ (ψ₁ k z : ℂ)) p₁ μ₀ *
                eLpNorm (fun z ↦ (ψ₂ k z : ℂ)) p₂ μ₀
            = ENNReal.ofReal Y₀ * (eLpNorm (fun z ↦ (ψ₁ k z : ℂ)) p₁ μ₀ *
                eLpNorm (fun z ↦ (ψ₂ k z : ℂ)) p₂ μ₀) := by ring
          _ ≤ ENNReal.ofReal Y₀ * (ENNReal.ofReal (((s k)⁻¹ ^ TopologicalGroup.lieDim G₀) ^ α) *
                ENNReal.ofReal (C ^ α) * (I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂))) := by
              gcongr
          _ = ENNReal.ofReal (((s k)⁻¹ ^ TopologicalGroup.lieDim G₀) ^ α) *
                (ENNReal.ofReal (Y₀ * C ^ α) * I₁ ^ (1 / q₁) * I₂ ^ (1 / q₂)) := by
              rw [← hYC]; ring
      · have hY0_le : Y₀ ≤ 0 := (not_le.mp hY0).le
        have hYC_le : Y₀ * C ^ α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY0_le
          (Real.rpow_nonneg (hc_pos.trans (hc_lt_J.trans hJ_lt_C)).le _)
        simp [ENNReal.ofReal_of_nonpos hY0_le, ENNReal.ofReal_of_nonpos hYC_le]
    refine h_lhs_le.trans_lt ?_
    refine lt_of_lt_of_le (ENNReal.mul_lt_mul_right hsα_pos.ne' hsα_top hk_lt) ?_
    calc ENNReal.ofReal (((s k)⁻¹ ^ TopologicalGroup.lieDim G₀) ^ α) *
            (ENNReal.ofReal (c ^ α) * M k ^ (1 / r))
        = ENNReal.ofReal (c ^ α) *
            ENNReal.ofReal (((s k)⁻¹ ^ TopologicalGroup.lieDim G₀) ^ α) * M k ^ (1 / r) := by ring
      _ ≤ eLpNorm (φc k) p μ₀ := h_conv_lower hk_ge
  let ψG₁ : G → ℝ := fun x ↦ if hx : x ∈ (G₀ : Set G) then ψ₁ k ⟨x, hx⟩ else 0
  let ψG₂ : G → ℝ := fun x ↦ if hx : x ∈ (G₀ : Set G) then ψ₂ k ⟨x, hx⟩ else 0
  have h_ext_props : ∀ (ψ : G₀ → ℝ) (hψ_c : Continuous ψ) (hψ_s : HasCompactSupport ψ)
      (hψ_W₃ : tsupport ψ ⊆ W₃),
      let ψG : G → ℝ := fun x ↦ if hx : x ∈ (G₀ : Set G) then ψ ⟨x, hx⟩ else 0
      Continuous ψG ∧ HasCompactSupport ψG ∧
        tsupport ψG ⊆ ((↑) : G₀ → G) '' W₀ ∧ (∀ x, x ∉ (G₀ : Set G) → ψG x = 0) ∧
        (∀ x : G₀, ψG x = ψ x) := by
    intro ψ hψ_c hψ_s hψ_W₃ ψG
    have hcont : Continuous ψG := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ (G₀ : Set G)
      · have hcomp : ContinuousAt (ψG ∘ ((↑) : G₀ → G)) ⟨x, hx⟩ := by
          have heq : (ψG ∘ ((↑) : G₀ → G)) = ψ := by
            ext y
            dsimp only [Function.comp_def, ψG]
            split_ifs with hy
            · rfl
            · exact absurd y.2 hy
          rw [heq]
          exact hψ_c.continuousAt
        exact (G₀.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).mp hcomp
      · have hev : (fun _ : G ↦ (0 : ℝ)) =ᶠ[𝓝 x] ψG :=
          Filter.eventuallyEq_of_mem (G₀.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ by
            dsimp only [ψG]
            exact (dite_eq_right_iff.mpr fun h ↦ absurd h hy).symm
        exact continuousAt_const.congr hev
    let K : Set G := ((↑) : G₀ → G) '' tsupport ψ
    have hK_comp : IsCompact K := hψ_s.isCompact.image continuous_subtype_val
    have hK_sub : K ⊆ ((↑) : G₀ → G) '' W₀ := Set.image_mono (hψ_W₃.trans hW₃_sub)
    have hsupp : Function.support ψG ⊆ K := by
      intro x hx
      by_cases hxG : x ∈ (G₀ : Set G)
      · have hne : ψ ⟨x, hxG⟩ ≠ 0 := by
          change ψG x ≠ 0 at hx
          dsimp only [ψG] at hx
          split_ifs at hx
          exact hx
        exact ⟨⟨x, hxG⟩, subset_tsupport ψ hne, rfl⟩
      · exact absurd (by dsimp only [ψG]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hxG) hx
    refine ⟨hcont, HasCompactSupport.of_support_subset_isCompact hK_comp hsupp,
      (closure_minimal hsupp hK_comp.isClosed).trans hK_sub, ?_, ?_⟩
    · intro x hx; dsimp only [ψG]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hx
    · intro x
      dsimp only [ψG]
      split_ifs with hx
      · rfl
      · exact absurd x.2 hx
  obtain ⟨hG₁_c, hG₁_s, hG₁_W₀, hG₁_van, hG₁_coe⟩ := h_ext_props (ψ₁ k) hψ₁_c hψ₁_s hψ₁_W₃
  obtain ⟨hG₂_c, hG₂_s, hG₂_W₀, hG₂_van, hG₂_coe⟩ := h_ext_props (ψ₂ k) hψ₂_c hψ₂_s hψ₂_W₃
  let ξ₁ : G → ℂ := fun x ↦ (ψG₁ x : ℂ)
  let ξ₂ : G → ℂ := fun x ↦ (ψG₂ x : ℂ)
  have hξ₁_c : Continuous ξ₁ := Complex.continuous_ofReal.comp hG₁_c
  have hξ₂_c : Continuous ξ₂ := Complex.continuous_ofReal.comp hG₂_c
  have hξ₁_s : HasCompactSupport ξ₁ := hG₁_s.comp_left Complex.ofReal_zero
  have hξ₂_s : HasCompactSupport ξ₂ := hG₂_s.comp_left Complex.ofReal_zero
  have hξ₁_V : tsupport ξ₁ ⊆ (g₀ * ·) ⁻¹' V := by
    have hts : tsupport ξ₁ ⊆ tsupport ψG₁ :=
      closure_minimal (fun x hx ↦ subset_tsupport _ (by simpa [ξ₁] using hx))
        (isClosed_tsupport ψG₁)
    intro x hx
    obtain ⟨y, hyW, rfl⟩ := hG₁_W₀ (hts hx)
    exact hyW.1
  have hξ₂_V : tsupport ξ₂ ⊆ (· * g₀) ⁻¹' V := by
    have hts : tsupport ξ₂ ⊆ tsupport ψG₂ :=
      closure_minimal (fun x hx ↦ subset_tsupport _ (by simpa [ξ₂] using hx))
        (isClosed_tsupport ψG₂)
    intro x hx
    obtain ⟨y, hyW, rfl⟩ := hG₂_W₀ (hts hx)
    exact hyW.2
  have hG₀_meas : MeasurableSet (G₀ : Set G) := G₀.isOpen.measurableSet
  have hξ₁_van : ∀ x, x ∉ (G₀ : Set G) → ξ₁ x = 0 := fun x hx ↦ by
    have h0 : ψG₁ x = 0 := hG₁_van x hx
    dsimp only [ξ₁]
    rw [h0, Complex.ofReal_zero]
  have hξ₂_van : ∀ x, x ∉ (G₀ : Set G) → ξ₂ x = 0 := fun x hx ↦ by
    have h0 : ψG₂ x = 0 := hG₂_van x hx
    dsimp only [ξ₂]
    rw [h0, Complex.ofReal_zero]
  have hnξ₁ : eLpNorm ξ₁ p₁ μ = eLpNorm (fun z ↦ (ψ₁ k z : ℂ)) p₁ μ₀ := by
    rw [eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero hG₀_meas
      (ae_restrict_of_forall_mem hG₀_meas.compl hξ₁_van)]
    congr 1; ext z
    have hcoe : ψG₁ z = ψ₁ k z := hG₁_coe z
    dsimp only [ξ₁]
    rw [hcoe]
  have hnξ₂ : eLpNorm ξ₂ p₂ μ = eLpNorm (fun z ↦ (ψ₂ k z : ℂ)) p₂ μ₀ := by
    rw [eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero hG₀_meas
      (ae_restrict_of_forall_mem hG₀_meas.compl hξ₂_van)]
    congr 1; ext z
    have hcoe : ψG₂ z = ψ₂ k z := hG₂_coe z
    dsimp only [ξ₂]
    rw [hcoe]
  have hn_conv : eLpNorm (modularTwistedConv p₁ μ ξ₁ ξ₂) p μ = eLpNorm (φc k) p μ₀ := by
    rw [eLpNorm_modularTwistedConv_eq_openSubgroup μ G₀ p₁ p hξ₁_van hξ₂_van]
    have h1 : (fun z : G₀ ↦ ξ₁ z) = (fun z ↦ (ψ₁ k z : ℂ)) := by
      ext z
      have hcoe : ψG₁ z = ψ₁ k z := hG₁_coe z
      dsimp only [ξ₁]
      rw [hcoe]
    have h2 : (fun z : G₀ ↦ ξ₂ z) = (fun z ↦ (ψ₂ k z : ℂ)) := by
      ext z
      have hcoe : ψG₂ z = ψ₂ k z := hG₂_coe z
      dsimp only [ξ₂]
      rw [hcoe]
    dsimp only [φc]
    rw [h1, h2]
  refine exists_normalized_modularTwistedConv_of_lt μ g₀ hp₁.le hp₂.le hp₁₂.le
    hξ₁_c hξ₁_s hξ₂_c hξ₂_s hξ₁_V hξ₂_V
    (hnξ₁.symm ▸ hn₁_pos) (hnξ₂.symm ▸ hψ₂_pos) ?_
  rw [hnξ₁, hnξ₂, hn_conv]
  exact hconv_lt_k

/-! ### Euclidean global sharp Young and Circle counterexample -/

/-- **Global sharp Young inequality on Euclidean space**: on
`Multiplicative (EuclideanSpace ℝ (Fin d))` equipped with Lebesgue measure, modular-twisted
convolution reduces to ordinary Euclidean convolution and satisfies the sharp Beckner bound
globally for all admissible exponents. -/
theorem eLpNorm_modularTwistedConv_le_multiplicative_euclidean
    (d : ℕ) {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₁₂ : 1 ≤ p₁⁻¹ + p₂⁻¹)
    {φ₁ φ₂ : Multiplicative (EuclideanSpace ℝ (Fin d)) → ℂ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    eLpNorm (modularTwistedConv (G := Multiplicative (EuclideanSpace ℝ (Fin d)))
          p₁ (volume : Measure (EuclideanSpace ℝ (Fin d))) φ₁ φ₂)
        (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (becknerEuclideanYoungConst p₁ p₂ d) *
        eLpNorm φ₁ p₁ (volume : Measure (EuclideanSpace ℝ (Fin d))) *
        eLpNorm φ₂ p₂ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hmod : ∀ y : Multiplicative (EuclideanSpace ℝ (Fin d)),
      Measure.modularCharacter y = 1 := modularCharacter_eq_one_of_commGroup
  have hconv : (fun z : EuclideanSpace ℝ (Fin d) ↦
      modularTwistedConv (G := Multiplicative (EuclideanSpace ℝ (Fin d)))
        p₁ (volume : Measure (EuclideanSpace ℝ (Fin d))) φ₁ φ₂ (Multiplicative.ofAdd z)) =
      fun z : EuclideanSpace ℝ (Fin d) ↦
        ∫ y : EuclideanSpace ℝ (Fin d), φ₁ (Multiplicative.ofAdd y) *
          φ₂ (Multiplicative.ofAdd (z - y)) ∂volume := by
    ext z
    refine (modularTwistedConv_apply p₁ _ φ₁ φ₂ _).trans ?_
    change (∫ y : EuclideanSpace ℝ (Fin d),
        φ₁ (Multiplicative.ofAdd y) *
          φ₂ ((Multiplicative.ofAdd y)⁻¹ * Multiplicative.ofAdd z) *
          (((Measure.modularCharacter
            ((Multiplicative.ofAdd y)⁻¹ * Multiplicative.ofAdd z) : ℝ)⁻¹ ^
            (1 - p₁⁻¹.toReal) : ℝ) : ℂ) ∂volume) = _
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hmul : (Multiplicative.ofAdd y)⁻¹ * Multiplicative.ofAdd z =
        Multiplicative.ofAdd (z - y) := by
      rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
    dsimp only
    rw [hmod, hmul]
    simp
  change eLpNorm (fun z : EuclideanSpace ℝ (Fin d) ↦
      modularTwistedConv (G := Multiplicative (EuclideanSpace ℝ (Fin d)))
        p₁ (volume : Measure (EuclideanSpace ℝ (Fin d))) φ₁ φ₂ (Multiplicative.ofAdd z))
      (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
    ENNReal.ofReal (becknerEuclideanYoungConst p₁ p₂ d) *
      eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ φ₁ (Multiplicative.ofAdd y)) p₁ volume *
      eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ φ₂ (Multiplicative.ofAdd y)) p₂ volume
  rw [hconv]
  simpa [finrank_euclideanSpace_fin] using
    eLpNorm_conv_le_becknerEuclideanYoungConst_of_isAddHaarMeasure
      (φ₁ := fun y : EuclideanSpace ℝ (Fin d) ↦ φ₁ (Multiplicative.ofAdd y))
      (φ₂ := fun y : EuclideanSpace ℝ (Fin d) ↦ φ₂ (Multiplicative.ofAdd y))
      hp₁ hp₂ hp₁₂ hφ₁ hφ₂

/-- **Failure of global sharp Young inequality on the compact circle**: on `Circle`, although
the local Young inequality holds with any constant $Y_0 > Y_{\mathbb{R}^1}(p_1, p_2)$ (which is
$< 1$ in the interior regime), the global inequality fails for every $Y_0 < 1$, as witnessed by the
constant functions $\varphi_1 = \varphi_2 = 1$. -/
theorem not_global_modularTwistedConv_le_circle
    (μ : Measure Circle) [μ.IsHaarMeasure] {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) {Y₀ : ℝ} (hY₀ : Y₀ < 1) :
    ¬ ∀ φ₁ φ₂ : Circle → ℂ, Measurable φ₁ → Measurable φ₂ →
      eLpNorm (modularTwistedConv p₁ μ φ₁ φ₂) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ ≤
        ENNReal.ofReal Y₀ * eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  intro hglobal
  have hle := hglobal (fun _ ↦ 1) (fun _ ↦ 1) measurable_const measurable_const
  set p := (p₁⁻¹ + p₂⁻¹ - 1)⁻¹
  obtain ⟨hp_gt, hp_top, hq₁_pos, hq₂_pos, hr_pos, h_exp_eq⟩ :=
    interior_inv_toReal_sum hp₁ hp₁_top hp₂ hp₂_top hp₁₂
  have hM_pos : 0 < μ Set.univ := isOpen_univ.measure_pos μ Set.univ_nonempty
  have hμ_ne0 : μ ≠ 0 := Measure.measure_univ_pos.mp hM_pos
  have hM_top : μ Set.univ < ∞ := isCompact_univ.measure_lt_top
  have hmod : ∀ y : Circle, Measure.modularCharacter y = 1 :=
    modularCharacter_eq_one_of_commGroup
  have hconv : modularTwistedConv p₁ μ (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) =
      fun _ ↦ (μ.real Set.univ : ℂ) := by
    ext g'
    rw [modularTwistedConv_apply]
    simp only [hmod, NNReal.coe_one, inv_one, Real.one_rpow, Complex.ofReal_one, mul_one,
      integral_const, Complex.real_smul]
  rw [hconv, eLpNorm_const _ (zero_lt_one.trans hp_gt).ne' hμ_ne0,
    eLpNorm_const _ (zero_lt_one.trans hp₁).ne' hμ_ne0,
    eLpNorm_const _ (zero_lt_one.trans hp₂).ne' hμ_ne0] at hle
  have hM_enorm : ‖(μ.real Set.univ : ℂ)‖ₑ = μ Set.univ := by
    rw [← ofReal_norm, Complex.norm_real, Measure.real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM_top.ne]
  have h1_enorm : ‖(1 : ℂ)‖ₑ = 1 := by simp
  rw [hM_enorm, h1_enorm, one_mul, one_mul] at hle
  have hM_pow : μ Set.univ * μ Set.univ ^ (1 / p.toReal) =
      μ Set.univ ^ (1 / p₁.toReal) * μ Set.univ ^ (1 / p₂.toReal) := by
    calc μ Set.univ * μ Set.univ ^ (1 / p.toReal)
        = μ Set.univ ^ (1 : ℝ) * μ Set.univ ^ (1 / p.toReal) := by rw [ENNReal.rpow_one]
      _ = μ Set.univ ^ (1 + 1 / p.toReal) :=
          (ENNReal.rpow_add _ _ hM_pos.ne' hM_top.ne).symm
      _ = μ Set.univ ^ (1 / p₁.toReal + 1 / p₂.toReal) := by rw [h_exp_eq]
      _ = μ Set.univ ^ (1 / p₁.toReal) * μ Set.univ ^ (1 / p₂.toReal) :=
          ENNReal.rpow_add _ _ hM_pos.ne' hM_top.ne
  set N := μ Set.univ ^ (1 / p₁.toReal) * μ Set.univ ^ (1 / p₂.toReal)
  have hN_ne0 : N ≠ 0 :=
    (ENNReal.mul_pos (ENNReal.rpow_pos hM_pos hM_top.ne).ne'
      (ENNReal.rpow_pos hM_pos hM_top.ne).ne').ne'
  have hN_top : N ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hM_top.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hM_top.ne)).ne
  have hle' : N ≤ ENNReal.ofReal Y₀ * N := by
    rw [hM_pow] at hle
    simpa [N, mul_assoc] using hle
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Y₀ :=
    (ENNReal.mul_le_mul_iff_left hN_ne0 hN_top).mp (by simpa using hle')
  have hY_lt : ENNReal.ofReal Y₀ < 1 := ENNReal.ofReal_lt_one.mpr hY₀
  exact (not_le_of_gt hY_lt) h1_le

end MeasureTheory
