/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Singularity
public import PaperLib.Analysis.Complex.InnerFunction.SublevelComponents
public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

import PaperLib.Analysis.Complex.HarmonicMeasure.Hall
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Complex.AbsMax

/-!
# Berman's Sublevel-Component Characterization of Inner Functions

This module formalizes Berman's sublevel-component characterization for inner functions on the
open unit disk $\mathbb{D} = B(0, 1) \subset \mathbb{C}$ (R. D. Berman (1984),
*Trans. Amer. Math. Soc.* 281(2), 725–744) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Compact sublevel-component properties**:
   `Complex.HasCompactSublevelComponentsAt` (every connected component of `innerSublevel u θ` has
   closure contained in `ball (0 : ℂ) 1`), antitone monotonicity in `θ`, and
   `Complex.HasCompactSublevelComponents` (holding at all thresholds `θ ∈ Set.Ioo (0 : ℝ) 1`).
2. **Blaschke and radial-oscillation necessities**:
   - `Complex.IsBlaschkeElement.of_hasCompactSublevelComponentsAt`: if an inner function `u` has
     compact sublevel components at a single threshold `θ ∈ (0, 1)`, then `hu.toHInfty` is a
     Blaschke element (no nontrivial singular inner factor).
   - `Complex.IsInnerFunction.forall_exists_lt_norm_of_hasCompactSublevelComponents`: if `u` has
     compact sublevel components at all thresholds `θ ∈ (0, 1)`, then along every radius
     `ξ ∈ sphere 0 1` the modulus `‖u (r * ξ)‖` exceeds every `θ ∈ (0, 1)` arbitrarily close to
     `1` (equivalently `Filter.limsup (fun r ↦ ‖u ((r : ℂ) * ξ)‖) (𝓝[<] 1) = 1`).
3. **Concrete witnesses**:
   `Complex.hasCompactSublevelComponents_pow`,
   `Complex.hasCompactSublevelComponents_blaschkeProduct`,
   and `Complex.not_hasCompactSublevelComponentsAt_atomicSingular`.
4. **Berman's characterization theorem and limsup corollary**:
   `Complex.IsInnerFunction.hasCompactSublevelComponents_of_forall_exists_lt_norm`,
   `Complex.IsInnerFunction.hasCompactSublevelComponents_of_isBlaschkeElement`,
   `Complex.IsInnerFunction.berman_hasCompactSublevelComponents_iff`, and
   `Complex.IsInnerFunction.berman_hasCompactSublevelComponents_iff_limsup` (proved via Möbius
   invariance of Perron harmonic measure and Hall's continuum lower bound).

## Main declarations

- `Complex.HasCompactSublevelComponentsAt`, `Complex.hasCompactSublevelComponentsAt_def`,
  `Complex.hasCompactSublevelComponentsAt_iff`, `Complex.HasCompactSublevelComponentsAt.mono`,
  `Complex.HasCompactSublevelComponents`, `Complex.hasCompactSublevelComponents_def`,
  `Complex.hasCompactSublevelComponents_iff`.
- `Complex.IsBlaschkeElement.of_hasCompactSublevelComponentsAt`,
  `Complex.IsInnerFunction.forall_exists_lt_norm_of_hasCompactSublevelComponents`,
  `Complex.IsInnerFunction.limsup_norm_radial_eq_one_iff`.
- `Complex.hasCompactSublevelComponents_pow`,
  `Complex.hasCompactSublevelComponents_blaschkeProduct`,
  `Complex.not_hasCompactSublevelComponentsAt_atomicSingular`.
- `Complex.IsInnerFunction.hasCompactSublevelComponents_of_forall_exists_lt_norm`,
  `Complex.IsInnerFunction.hasCompactSublevelComponents_of_isBlaschkeElement`,
  `Complex.IsInnerFunction.berman_hasCompactSublevelComponents_iff`,
  `Complex.IsInnerFunction.berman_hasCompactSublevelComponents_iff_limsup`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Complex

/-! ### Compact Sublevel-Component Predicates and Basic Monotonicity -/

section CompactSublevelDefs

/-- A function `u : ℂ → ℂ` has *compact sublevel components at level `θ`* (Berman's level-set
compactness property at `θ`) if every connected component of `innerSublevel u θ` has closure
strictly contained in `ball (0 : ℂ) 1`. -/
def HasCompactSublevelComponentsAt (u : ℂ → ℂ) (θ : ℝ) : Prop :=
  ∀ z ∈ innerSublevel u θ,
    closure (connectedComponentIn (innerSublevel u θ) z) ⊆ ball (0 : ℂ) 1

/-- Explicit formula for `Complex.HasCompactSublevelComponentsAt`. -/
theorem hasCompactSublevelComponentsAt_def (u : ℂ → ℂ) (θ : ℝ) :
    HasCompactSublevelComponentsAt u θ =
      (∀ z ∈ innerSublevel u θ,
        closure (connectedComponentIn (innerSublevel u θ) z) ⊆ ball (0 : ℂ) 1) := rfl

/-- Definitional characterization of `Complex.HasCompactSublevelComponentsAt`. -/
@[simp, grind =]
theorem hasCompactSublevelComponentsAt_iff {u : ℂ → ℂ} {θ : ℝ} :
    HasCompactSublevelComponentsAt u θ ↔
      ∀ z ∈ innerSublevel u θ,
        closure (connectedComponentIn (innerSublevel u θ) z) ⊆ ball (0 : ℂ) 1 := Iff.rfl

/-- Antitone monotonicity in the threshold `θ`: if `u` has compact sublevel components at `θ₂`
and `θ₁ ≤ θ₂`, then `u` has compact sublevel components at `θ₁`. -/
theorem HasCompactSublevelComponentsAt.mono {u : ℂ → ℂ} {θ₁ θ₂ : ℝ}
    (h : HasCompactSublevelComponentsAt u θ₂) (hθ : θ₁ ≤ θ₂) :
    HasCompactSublevelComponentsAt u θ₁ := fun z hz ↦
  (closure_mono (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hz)
    ((connectedComponentIn_subset _ _).trans (innerSublevel_mono hθ)))).trans
    (h z (innerSublevel_mono hθ hz))

/-- A function `u : ℂ → ℂ` has *compact sublevel components* (Berman's Property $\mathfrak{V}$)
if `HasCompactSublevelComponentsAt u θ` holds for every threshold `θ ∈ Ioo (0 : ℝ) 1`. -/
def HasCompactSublevelComponents (u : ℂ → ℂ) : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1, HasCompactSublevelComponentsAt u θ

/-- Explicit formula for `Complex.HasCompactSublevelComponents`. -/
theorem hasCompactSublevelComponents_def (u : ℂ → ℂ) :
    HasCompactSublevelComponents u =
      (∀ θ ∈ Ioo (0 : ℝ) 1, HasCompactSublevelComponentsAt u θ) := rfl

/-- Definitional characterization of `Complex.HasCompactSublevelComponents`. -/
@[simp, grind =]
theorem hasCompactSublevelComponents_iff {u : ℂ → ℂ} :
    HasCompactSublevelComponents u ↔
      ∀ θ ∈ Ioo (0 : ℝ) 1, HasCompactSublevelComponentsAt u θ := Iff.rfl

end CompactSublevelDefs

/-! ### Blaschke and Radial Oscillation Necessities (under standard Lean axioms) -/

section StandardNecessities

/-- **Berman's Weak Property $\mathfrak{V}$ Lemma**: if a disk inner function `u` has compact
sublevel components at a single threshold `θ ∈ (0, 1)`, then its `H^∞` representative
`hu.toHInfty` is a Blaschke element. -/
theorem IsBlaschkeElement.of_hasCompactSublevelComponentsAt {u : ℂ → ℂ}
    (hu : IsInnerFunction u) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hcomp : HasCompactSublevelComponentsAt u θ) :
    IsBlaschkeElement hu.toHInfty := by
  have hne : hu.toHInfty ≠ 0 := by
    intro h0
    have hEq : EqOn u (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) := fun z hz ↦ by
      have hz_val := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 ⟨z, hz⟩) h0
      simpa [IsInnerFunction.coe_toHInfty_apply] using hz_val
    exact not_isInnerFunction_const_zero (hu.congr_ball hEq)
  obtain ⟨B, g, hB_bl, hfac, hg_ne, _, hg_inner_imp⟩ :=
    exists_blaschke_mul_nonvanishing hne
  have hEq_bcf : EqOn u (bcfZeroExtend hu.toHInfty.1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [bcfZeroExtend_of_mem hu.toHInfty.1 hz, hu.coe_toHInfty_apply]
  have h_inner_u : IsInnerElement hu.toHInfty :=
    ((isInnerFunction_bcfZeroExtend_iff hu.toHInfty).mp (hu.congr_ball hEq_bcf)).1
  have hg_inner : IsInnerElement g := hg_inner_imp h_inner_u
  by_cases hex : ∃ w₀ : ball (0 : ℂ) 1, ‖g.1 w₀‖ < θ
  · rcases hex with ⟨w₀, hw₀⟩
    let G : ℂ → ℂ := bcfZeroExtend g.1
    have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_bcfZeroExtend g).1
    have hG_maps : MapsTo G (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [mem_ball_zero_iff]
      have hle : ‖G z‖ ≤ 1 :=
        (norm_bcfZeroExtend_le_norm g z).trans hg_inner.norm_le_one
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hmax : IsMaxOn (norm ∘ G) (ball (0 : ℂ) 1) z := fun y hy ↦ by
        change ‖G y‖ ≤ ‖G z‖
        rw [heq]
        exact (norm_bcfZeroExtend_le_norm g y).trans hg_inner.norm_le_one
      have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hG_diff hz hmax w₀.2
      change ‖G w₀.1‖ = ‖G z‖ at hconst
      dsimp only [G] at hconst
      rw [heq, bcfZeroExtend_of_mem g.1 w₀.2] at hconst
      linarith [hθ.2]
    have hG_inner : IsInnerFunction G :=
      (isInnerFunction_bcfZeroExtend_iff g).mpr ⟨hg_inner, hG_maps⟩
    have hw₀_G : w₀.1 ∈ innerSublevel G θ := by
      rw [mem_innerSublevel_iff]
      dsimp only [G]
      rw [bcfZeroExtend_of_mem g.1 w₀.2]
      exact ⟨w₀.2, hw₀⟩
    have hsub : innerSublevel G θ ⊆ innerSublevel u θ := by
      intro z hz
      rw [mem_innerSublevel_iff] at hz ⊢
      refine ⟨hz.1, ?_⟩
      have hu_eq : u z = B.1 ⟨z, hz.1⟩ * G z := by
        have h1 := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 ⟨z, hz.1⟩) hfac
        rw [IsInnerFunction.coe_toHInfty_apply] at h1
        change u z = B.1 ⟨z, hz.1⟩ * g.1 ⟨z, hz.1⟩ at h1
        dsimp only [G]
        rwa [bcfZeroExtend_of_mem g.1 hz.1]
      have hB_le : ‖B.1 ⟨z, hz.1⟩‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm B.1 ⟨z, hz.1⟩).trans hB_bl.norm_le_one
      calc ‖u z‖ = ‖B.1 ⟨z, hz.1⟩‖ * ‖G z‖ := by rw [hu_eq, norm_mul]
        _ ≤ 1 * ‖G z‖ := mul_le_mul_of_nonneg_right hB_le (norm_nonneg _)
        _ = ‖G z‖ := one_mul _
        _ < θ := hz.2
    have hcl_G : closure (connectedComponentIn (innerSublevel G θ) w₀.1) ⊆ ball (0 : ℂ) 1 :=
      (closure_mono (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hw₀_G) ((connectedComponentIn_subset _ _).trans hsub))).trans
        (hcomp w₀.1 (hsub hw₀_G))
    obtain ⟨w, hw_comp, hw_zero⟩ :=
      hG_inner.exists_eq_zero_of_closure_connectedComponentIn_sublevel_subset hθ hw₀_G hcl_G
    have hw_ball : w ∈ ball (0 : ℂ) 1 :=
      innerSublevel_subset_ball G θ (connectedComponentIn_subset _ _ hw_comp)
    have hg_zero : g.1 ⟨w, hw_ball⟩ = 0 := by
      dsimp only [G] at hw_zero
      rwa [← bcfZeroExtend_of_mem g.1 hw_ball]
    exact absurd hg_zero (hg_ne ⟨w, hw_ball⟩)
  · push Not at hex
    have hg_unit : IsUnit g :=
      (isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound g).mpr ⟨θ, hθ.1, hex⟩
    obtain ⟨u_unit, hu_eq⟩ := hg_unit
    let gInv : HInftyBanachAlg (ball (0 : ℂ) 1) := u_unit.inv
    have hggInv : g * gInv = 1 := by
      rw [← hu_eq]
      exact u_unit.val_inv
    have hae_le : ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue gInv t‖ ≤ 1 := by
      filter_upwards [hg_inner.2, fatouRadialLimitProperty gInv] with t ⟨Lg, hLg, hLg_norm⟩
        ⟨LgInv, hLgInv⟩
      have hmul :
          HasRadialBoundaryLimitAt (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) t (Lg * LgInv) := by
        rw [← hggInv]
        exact hLg.mul hLgInv
      have h1 : Lg * LgInv = 1 := hmul.unique (hasRadialBoundaryLimitAt_one t)
      have hnorm1 : ‖Lg‖ * ‖LgInv‖ = 1 := by rw [← norm_mul, h1, norm_one]
      rw [hLg_norm, one_mul] at hnorm1
      rw [hLgInv.radialBoundaryValue_eq, hnorm1]
    have hgInv_norm : ‖gInv‖ ≤ 1 :=
      norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one hae_le
    have hg_norm_eq : ∀ w : ball (0 : ℂ) 1, ‖g.1 w‖ = 1 := fun w ↦ by
      have hle : ‖g.1 w‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm g.1 w).trans hg_inner.norm_le_one
      have hmul : g.1 w * gInv.1 w = 1 :=
        congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 w) hggInv
      have hge : 1 ≤ ‖g.1 w‖ := by
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
          _ = ‖g.1 w * gInv.1 w‖ := by rw [hmul]
          _ = ‖g.1 w‖ * ‖gInv.1 w‖ := norm_mul _ _
          _ ≤ ‖g.1 w‖ * ‖gInv‖ :=
              mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm gInv.1 w)
                (norm_nonneg _)
          _ ≤ ‖g.1 w‖ * 1 := mul_le_mul_of_nonneg_left hgInv_norm (norm_nonneg _)
          _ = ‖g.1 w‖ := mul_one _
      exact le_antisymm hle hge
    let G : ℂ → ℂ := bcfZeroExtend g.1
    have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_bcfZeroExtend g).1
    have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hmax : IsMaxOn (norm ∘ G) (ball (0 : ℂ) 1) 0 := fun y hy ↦ by
      change ‖G y‖ ≤ ‖G 0‖
      dsimp only [G]
      rw [bcfZeroExtend_of_mem g.1 hy, bcfZeroExtend_of_mem g.1 hz0,
        hg_norm_eq ⟨y, hy⟩, hg_norm_eq ⟨0, hz0⟩]
    have hG_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hG_diff hz0 hmax
    let c₀ : ℂ := g.1 ⟨0, hz0⟩
    have hc₀_norm : ‖c₀‖ = 1 := hg_norm_eq ⟨0, hz0⟩
    let c : Circle := ⟨c₀, mem_sphere_zero_iff_norm.mpr hc₀_norm⟩
    have hg_eq : g = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (c : ℂ) := by
      apply Subtype.ext; ext w
      have hw_eq := hG_const w.2
      change G w.1 = G 0 at hw_eq
      dsimp only [G] at hw_eq
      rw [bcfZeroExtend_of_mem g.1 w.2, bcfZeroExtend_of_mem g.1 hz0] at hw_eq
      simpa [Algebra.algebraMap_eq_smul_one, c, c₀] using hw_eq
    have halg : ∀ w : ball (0 : ℂ) 1,
        (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (c : ℂ)).1 w = (c : ℂ) := fun w ↦ by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hfac, hg_eq]
    rcases hB_bl with ⟨v, A, hA, rfl⟩ | ⟨v, z, hz, rfl⟩
    · refine Or.inl ⟨v * c, A, hA, ?_⟩
      apply Subtype.ext; ext w
      change (finiteBlaschkeHInfty v hA).1 w *
          (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (c : ℂ)).1 w =
        (finiteBlaschkeHInfty (v * c) hA).1 w
      rw [halg w, coe_finiteBlaschkeHInfty_apply, coe_finiteBlaschkeHInfty_apply,
        blaschkeProduct_def, blaschkeProduct_def, Circle.coe_mul]
      ring
    · refine Or.inr ⟨v * c, z, hz, ?_⟩
      apply Subtype.ext; ext w
      change (blaschkeSeqHInfty v hz).1 w *
          (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (c : ℂ)).1 w =
        (blaschkeSeqHInfty (v * c) hz).1 w
      rw [halg w, coe_blaschkeSeqHInfty_apply, coe_blaschkeSeqHInfty_apply,
        blaschkeSeqMap_def, blaschkeSeqMap_def, Circle.coe_mul]
      ring

/-- **Berman's Radial Oscillation Necessity (under standard Lean axioms)**: if `u` is a disk inner
function satisfying `HasCompactSublevelComponents u`, then along every radius `ξ ∈ sphere 0 1`,
every `θ ∈ (0, 1)` is exceeded by `‖u ((r : ℂ) * ξ)‖` for `r` arbitrarily close to `1`. -/
theorem IsInnerFunction.forall_exists_lt_norm_of_hasCompactSublevelComponents {u : ℂ → ℂ}
    (_hu : IsInnerFunction u) (hcomp : HasCompactSublevelComponents u) :
    ∀ ξ ∈ sphere (0 : ℂ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ r₀ < (1 : ℝ),
      ∃ r ∈ Ioo r₀ 1, θ < ‖u ((r : ℂ) * ξ)‖ := by
  intro ξ hξ θ hθ r₀ hr₀
  by_contra! hle
  let θ' : ℝ := (θ + 1) / 2
  have hθ'_pos : 0 < θ' := by dsimp only [θ']; linarith [hθ.1]
  have hθ'_lt : θ' < 1 := by dsimp only [θ']; linarith [hθ.2]
  have hθ_lt : θ < θ' := by dsimp only [θ']; linarith [hθ.2]
  let r₁ : ℝ := (max r₀ 0 + 1) / 2
  have hmax_lt : max r₀ 0 < 1 := max_lt hr₀ zero_lt_one
  have hr₀_lt : r₀ < r₁ := by
    have h0 : r₀ ≤ max r₀ 0 := le_max_left r₀ 0
    dsimp only [r₁]; linarith
  have hr₁_pos : 0 < r₁ := by
    have h0 : 0 ≤ max r₀ 0 := le_max_right r₀ 0
    dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < 1 := by dsimp only [r₁]; linarith
  let γ : ℝ → ℂ := fun r ↦ (r : ℂ) * ξ
  let S : Set ℂ := γ '' Ico r₁ 1
  have hS_sub_Ω : S ⊆ innerSublevel u θ' := by
    rintro _ ⟨r, hr, rfl⟩
    have hr_pos : 0 < r := hr₁_pos.trans_le hr.1
    have hr_mem : r ∈ Ioo r₀ 1 := ⟨hr₀_lt.trans_le hr.1, hr.2⟩
    rw [mem_innerSublevel_iff, mem_ball_zero_iff]
    refine ⟨?_, (hle r hr_mem).trans_lt hθ_lt⟩
    rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp hξ, mul_one]
    exact hr.2
  let z₀ : ℂ := γ r₁
  have hz₀_S : z₀ ∈ S := ⟨r₁, ⟨le_rfl, hr₁_lt⟩, rfl⟩
  have hz₀_Ω : z₀ ∈ innerSublevel u θ' := hS_sub_Ω hz₀_S
  have hS_conn : IsPreconnected S :=
    isPreconnected_Ico.image γ (continuous_ofReal.mul continuous_const).continuousOn
  have hS_sub : S ⊆ connectedComponentIn (innerSublevel u θ') z₀ :=
    hS_conn.subset_connectedComponentIn hz₀_S hS_sub_Ω
  have hγ_tend : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
    have hc : Continuous γ := by fun_prop
    exact (hc.tendsto' 1 ξ (by simp [γ])).mono_left nhdsWithin_le_nhds
  have hev_S : ∀ᶠ r in 𝓝[<] (1 : ℝ), γ r ∈ S :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hr₁_lt) fun r hr ↦
      ⟨r, Ioo_subset_Ico_self hr, rfl⟩
  have hξ_cl : ξ ∈ closure S := mem_closure_of_tendsto hγ_tend hev_S
  have hξ_ball : ξ ∈ ball (0 : ℂ) 1 :=
    hcomp θ' ⟨hθ'_pos, hθ'_lt⟩ z₀ hz₀_Ω (closure_mono hS_sub hξ_cl)
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hξ] at hξ_ball
  exact lt_irrefl 1 hξ_ball

/-- Equivalence between `Filter.limsup (fun r ↦ ‖u ((r : ℂ) * ξ)‖) (𝓝[<] 1) = 1` and the
cofinal radial threshold-exceedance condition for a disk inner function `u`. -/
theorem IsInnerFunction.limsup_norm_radial_eq_one_iff {u : ℂ → ℂ} (hu : IsInnerFunction u)
    {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    Filter.limsup (fun r : ℝ ↦ ‖u ((r : ℂ) * ξ)‖) (𝓝[<] (1 : ℝ)) = 1 ↔
      ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ r₀ < (1 : ℝ), ∃ r ∈ Ioo r₀ 1, θ < ‖u ((r : ℂ) * ξ)‖ := by
  let f : ℝ → ℝ := fun r ↦ ‖u ((r : ℂ) * ξ)‖
  have h_ev_le : ∀ᶠ r in 𝓝[<] (1 : ℝ), f r ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
        mem_sphere_zero_iff_norm.mp hξ, mul_one]
      exact hr.2
    exact (hu.norm_lt_one hmem).le
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ)) f := ⟨1, eventually_map.mpr h_ev_le⟩
  have hcob : IsCoboundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ)) f :=
    ⟨0, fun a ha ↦ let ⟨r, hr⟩ := (eventually_map.mp ha).exists
      (norm_nonneg (u ((r : ℂ) * ξ))).trans hr⟩
  have h_le_one : Filter.limsup f (𝓝[<] (1 : ℝ)) ≤ 1 := limsup_le_of_le hcob h_ev_le
  have h_iff : Filter.limsup f (𝓝[<] (1 : ℝ)) = 1 ↔ 1 ≤ Filter.limsup f (𝓝[<] (1 : ℝ)) :=
    ⟨fun h ↦ h.ge, fun h ↦ le_antisymm h_le_one h⟩
  rw [h_iff, le_limsup_iff hcob hbdd]
  constructor
  · intro h θ hθ r₀ hr₀
    obtain ⟨r, hlt, hr⟩ := ((h θ hθ.2).and_eventually (Ioo_mem_nhdsLT hr₀)).exists
    exact ⟨r, hr, hlt⟩
  · intro h y hy
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let θ : ℝ := max y (1 / 2)
    have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hy (by norm_num)⟩
    obtain ⟨r, hr, hr_lt⟩ := h θ hθ (1 - ε) (sub_lt_self 1 hε)
    refine ⟨r, hε_sub ⟨?_, hr.2⟩, (le_max_left y (1 / 2)).trans_lt hr_lt⟩
    rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
    linarith [hr.1]

end StandardNecessities

/-! ### Unmarked Concrete Witnesses (under standard Lean axioms) -/

section StandardWitnesses

/-- Positive witness (under standard Lean axioms): every monomial `z ↦ z ^ (n + 1)` (`n : ℕ`)
satisfies `Complex.HasCompactSublevelComponents`. -/
theorem hasCompactSublevelComponents_pow (n : ℕ) :
    HasCompactSublevelComponents (fun z : ℂ ↦ z ^ (n + 1)) := by
  intro θ hθ z _
  rw [innerSublevel_pow (Nat.succ_pos n) hθ]
  have hr_lt : θ ^ (((n + 1 : ℕ) : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one hθ.1.le hθ.2 (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
  exact ((closure_mono (connectedComponentIn_subset _ _)).trans
    closure_ball_subset_closedBall).trans (closedBall_subset_ball hr_lt)

/-- Positive witness (under standard Lean axioms): every finite Blaschke product
`Complex.blaschkeProduct u A` with unit-disc zeros satisfies
`Complex.HasCompactSublevelComponents`. -/
theorem hasCompactSublevelComponents_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    HasCompactSublevelComponents (blaschkeProduct u A) := by
  intro θ hθ z _ w hw
  have hΩ₀_sub : connectedComponentIn (innerSublevel (blaschkeProduct u A) θ) z ⊆
      ball (0 : ℂ) 1 :=
    (connectedComponentIn_subset _ _).trans (innerSublevel_subset_ball _ _)
  have hΩ₀_clBall : connectedComponentIn (innerSublevel (blaschkeProduct u A) θ) z ⊆
      closedBall (0 : ℂ) 1 :=
    hΩ₀_sub.trans ball_subset_closedBall
  have hw_clBall : w ∈ closedBall (0 : ℂ) 1 :=
    isClosed_closedBall.closure_subset_iff.mpr hΩ₀_clBall hw
  have hcont_w : ContinuousWithinAt (fun y ↦ ‖blaschkeProduct u A y‖)
      (closedBall (0 : ℂ) 1) w :=
    (differentiableOn_blaschkeProduct_closedBall u hA).continuousOn.norm w hw_clBall
  have hne_bot :
      (𝓝[connectedComponentIn (innerSublevel (blaschkeProduct u A) θ) z] w).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hw
  have hw_le : ‖blaschkeProduct u A w‖ ≤ θ :=
    le_of_tendsto (hcont_w.mono_left (nhdsWithin_mono w hΩ₀_clBall))
      (eventually_nhdsWithin_of_forall fun y hy ↦
        (mem_innerSublevel_iff.mp (connectedComponentIn_subset _ _ hy)).2.le)
  have hw_norm_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw_clBall
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne hw_norm_le fun h1 ↦ ?_
  have hw_sph : ‖blaschkeProduct u A w‖ = 1 :=
    norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr h1)
  linarith [hθ.2]

/-- Negative sharpness witness (under standard Lean axioms): `Complex.atomicSingularInner` fails
`Complex.HasCompactSublevelComponentsAt` at every threshold `θ ∈ (0, 1)`. -/
theorem not_hasCompactSublevelComponentsAt_atomicSingular {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ¬ HasCompactSublevelComponentsAt atomicSingularInner θ := by
  intro h
  obtain ⟨z, hz⟩ := nonempty_innerSublevel_atomicSingular hθ.1
  exact not_closure_connectedComponentIn_innerSublevel_atomicSingular_subset hθ hz (h z hz)

end StandardWitnesses

/-! ### Berman's Theorem and Limsup Corollary (under standard Lean axioms) -/

section BermanTheorem

private lemma unitDiscInvMoebius_sphere_apply_self {ξ w₀ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1)
    (hw₀ : w₀ ∈ ball (0 : ℂ) 1) :
    unitDiscInvMoebius ξ w₀ = ξ := by
  have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hden_ne : 1 - starRingEnd ℂ ξ * w₀ ≠ 0 := by
    intro heq
    have h1 : ‖starRingEnd ℂ ξ * w₀‖ = ‖w₀‖ := by
      rw [norm_mul, norm_conj, hξ_norm, one_mul]
    have hw1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
    have hmul : starRingEnd ℂ ξ * w₀ = 1 := (sub_eq_zero.mp heq).symm
    rw [hmul, norm_one] at h1
    linarith
  have hξ_conj : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ_norm, one_pow, Complex.ofReal_one]
  rw [unitDiscInvMoebius_def]
  refine (div_eq_iff hden_ne).mpr ?_
  calc ξ - w₀ = ξ - 1 * w₀ := by ring
    _ = ξ - (ξ * starRingEnd ℂ ξ) * w₀ := by rw [hξ_conj]
    _ = ξ * (1 - starRingEnd ℂ ξ * w₀) := by ring

private lemma unitDiscInvMoebius_real_mul_sphere_self {r : ℝ} (hr : r < 1) {ξ : ℂ}
    (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    unitDiscInvMoebius ((r : ℂ) * ξ) ξ = -ξ := by
  have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ_conj : starRingEnd ℂ ξ * ξ = 1 := by
    rw [Complex.conj_mul', hξ_norm, Complex.ofReal_one, one_pow]
  have hden_eq : 1 - starRingEnd ℂ ((r : ℂ) * ξ) * ξ = ((1 - r : ℝ) : ℂ) := by
    calc 1 - starRingEnd ℂ ((r : ℂ) * ξ) * ξ
        = 1 - (r : ℂ) * (starRingEnd ℂ ξ * ξ) := by
          rw [map_mul, Complex.conj_ofReal]; ring
      _ = 1 - (r : ℂ) * 1 := by rw [hξ_conj]
      _ = ((1 - r : ℝ) : ℂ) := by push_cast; ring
  have hden_ne : 1 - starRingEnd ℂ ((r : ℂ) * ξ) * ξ ≠ 0 := by
    rw [hden_eq, Complex.ofReal_ne_zero]; linarith
  rw [unitDiscInvMoebius_def]
  refine (div_eq_iff hden_ne).mpr ?_
  rw [hden_eq]
  push_cast
  ring

/-- **Radial-Oscillation Compact Sublevel-Component Criterion**: if a disk inner function `u`
satisfies along every radius `ξ ∈ sphere (0 : ℂ) 1` that `‖u ((r : ℂ) * ξ)‖` exceeds every
`θ ∈ (0, 1)` for `r` arbitrarily close to `1`, then `u` has compact sublevel components
(`HasCompactSublevelComponents u`). Proved via Perron harmonic measure, Möbius invariance, and
Hall's continuum harmonic-measure lower bound. -/
theorem IsInnerFunction.hasCompactSublevelComponents_of_forall_exists_lt_norm {u : ℂ → ℂ}
    (hu : IsInnerFunction u)
    (hrad : ∀ ξ ∈ sphere (0 : ℂ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ r₀ < (1 : ℝ),
      ∃ r ∈ Ioo r₀ 1, θ < ‖u ((r : ℂ) * ξ)‖) :
    HasCompactSublevelComponents u := by
  intro θ hθ w₀ hw₀
  set Ω₀ := connectedComponentIn (innerSublevel u θ) w₀
  by_contra hnot
  have hΩ₀_sub_ball : Ω₀ ⊆ ball (0 : ℂ) 1 :=
    (connectedComponentIn_subset _ _).trans (innerSublevel_subset_ball u θ)
  have hcl_sub : closure Ω₀ ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (hΩ₀_sub_ball.trans ball_subset_closedBall) isClosed_closedBall
  obtain ⟨ξ, hξ_cl, hξ_not⟩ := Set.not_subset.mp hnot
  have hξ : ξ ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have h1 : ‖ξ‖ ≤ 1 := mem_closedBall_zero_iff.mp (hcl_sub hξ_cl)
    have h2 : ¬ ‖ξ‖ < 1 := by simpa [mem_ball_zero_iff] using hξ_not
    linarith
  have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  let c : ℝ := min (1 / 2 : ℝ) (hallHarmonicMeasureConst 1)
  have hc_pos : 0 < c := lt_min (by norm_num) (hallHarmonicMeasureConst_pos one_pos)
  have hc_le_one : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hc_le_hall : c ≤ hallHarmonicMeasureConst 1 := min_le_right _ _
  let θ' : ℝ := θ ^ c
  have hθ'_pos : 0 < θ' := Real.rpow_pos_of_pos hθ.1 c
  have hθ'_lt : θ' < 1 := Real.rpow_lt_one hθ.1.le hθ.2 hc_pos
  have hθ_le_θ' : θ ≤ θ' := by
    calc θ = θ ^ (1 : ℝ) := (Real.rpow_one θ).symm
      _ ≤ θ ^ c := Real.rpow_le_rpow_of_exponent_ge hθ.1 hθ.2.le hc_le_one
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := innerSublevel_subset_ball u θ hw₀
  have hden_ne : 1 - starRingEnd ℂ ξ * w₀ ≠ 0 := by
    intro heq
    have h1 : ‖starRingEnd ℂ ξ * w₀‖ = ‖w₀‖ := by
      rw [norm_mul, norm_conj, hξ_norm, one_mul]
    have hw1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀_ball
    have hmul : starRingEnd ℂ ξ * w₀ = 1 := (sub_eq_zero.mp heq).symm
    rw [hmul, norm_one] at h1
    linarith
  have hcont_at : ContinuousAt (fun r : ℝ ↦ unitDiscInvMoebius ((r : ℂ) * ξ) w₀) 1 := by
    simp_rw [unitDiscInvMoebius_apply]
    refine ContinuousAt.div ?_ ?_ (by simpa using hden_ne)
    · fun_prop
    · fun_prop
  have htend_moeb :
      Tendsto (fun r : ℝ ↦ unitDiscInvMoebius ((r : ℂ) * ξ) w₀) (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
    exact (hcont_at.tendsto.mono_left nhdsWithin_le_nhds).trans_eq <| congrArg 𝓝 <| by
      rw [Complex.ofReal_one, one_mul]
      exact unitDiscInvMoebius_sphere_apply_self hξ hw₀_ball
  have hev_close : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      dist (unitDiscInvMoebius ((r : ℂ) * ξ) w₀) ξ < 1 / 4 :=
    htend_moeb.eventually (Metric.ball_mem_nhds ξ (by norm_num))
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_close
  let r₀ : ℝ := max (1 / 2) (1 - ε)
  have hr₀_lt : r₀ < 1 := max_lt (by norm_num) (sub_lt_self 1 hε)
  obtain ⟨r, hr_mem, hr_norm⟩ := hrad ξ hξ θ' ⟨hθ'_pos, hθ'_lt⟩ r₀ hr₀_lt
  have hr_pos : 0 < r := by linarith [le_max_left (1 / 2 : ℝ) (1 - ε), hr_mem.1]
  have hw₀_close : dist (unitDiscInvMoebius ((r : ℂ) * ξ) w₀) ξ < 1 / 4 := by
    refine hε_sub ⟨?_, hr_mem.2⟩
    rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr_mem.2)]
    linarith [le_max_right (1 / 2 : ℝ) (1 - ε), hr_mem.1]
  let z : ℂ := (r : ℂ) * ξ
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le, hξ_norm, mul_one]
    exact hr_mem.2
  have hz_not_Ω₀ : z ∉ Ω₀ := by
    intro hz_mem
    have hlt : ‖u z‖ < θ := (mem_innerSublevel_iff.mp (connectedComponentIn_subset _ _ hz_mem)).2
    linarith [hθ_le_θ', hr_norm]
  have hz_moeb_ξ : unitDiscInvMoebius z ξ = -ξ :=
    unitDiscInvMoebius_real_mul_sphere_self hr_mem.2 hξ
  have hcont_z : ContinuousAt (unitDiscInvMoebius z) ξ :=
    continuousAt_unitDiscInvMoebius_closedBall (mem_ball_zero_iff.mp hz_ball)
      (sphere_subset_closedBall hξ)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.mp hcont_z (1 / 4) (by norm_num)
  obtain ⟨w₁, hw₁_Ω₀, hw₁_ball⟩ := Metric.mem_closure_iff.mp hξ_cl δ hδ
  have hw₁_close : dist (unitDiscInvMoebius z w₁) (-ξ) < 1 / 4 := by
    rw [← hz_moeb_ξ]
    exact hδ_sub (by simpa [dist_comm] using hw₁_ball)
  have hΩ₀_open : IsOpen Ω₀ := (hu.isOpen_innerSublevel θ).connectedComponentIn
  have hΩ₀_pc : IsPathConnected Ω₀ :=
    hΩ₀_open.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hw₀)
  have hjoin : JoinedIn Ω₀ w₀ w₁ := hΩ₀_pc.joinedIn w₀ (mem_connectedComponentIn hw₀) w₁ hw₁_Ω₀
  let γ : Path w₀ w₁ := hjoin.somePath
  let Γ : Set ℂ := Set.range γ
  have hΓ_sub_Ω₀ : Γ ⊆ Ω₀ := by
    rintro _ ⟨t, rfl⟩
    exact hjoin.somePath_mem t
  have hΓ_sub_ball : Γ ⊆ ball (0 : ℂ) 1 := hΓ_sub_Ω₀.trans hΩ₀_sub_ball
  have hΓ_compact : IsCompact Γ := isCompact_range γ.continuous
  have hz_not_Γ : z ∉ Γ := fun hzΓ ↦ hz_not_Ω₀ (hΓ_sub_Ω₀ hzΓ)
  have hu_le_one : ∀ w ∈ ball (0 : ℂ) 1, ‖u w‖ ≤ 1 := fun w hw ↦ (hu.norm_lt_one hw).le
  have hu_le_θ : ∀ w ∈ Γ, ‖u w‖ ≤ θ := fun w hw ↦
    (mem_innerSublevel_iff.mp (connectedComponentIn_subset _ _ (hΓ_sub_Ω₀ hw))).2.le
  have hnorm_perron := norm_le_rpow_perronHarmonicMeasure_ball_sdiff hΓ_sub_ball
    hΓ_compact.isClosed hu.differentiableOn hu_le_one hθ hu_le_θ ⟨hz_ball, hz_not_Γ⟩
  rw [perronHarmonicMeasure_self_eq_zero_unitDiscMoebius
    hz_ball hΓ_sub_ball hz_not_Γ] at hnorm_perron
  let Γ' : Set ℂ := unitDiscInvMoebius z '' Γ
  have hΓ'_sub_ball : Γ' ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact (bijOn_unitDiscInvMoebius_ball (mem_ball_zero_iff.mp hz_ball)).mapsTo (hΓ_sub_ball hw)
  have hΓ'_compact : IsCompact Γ' :=
    hΓ_compact.image_of_continuousOn
      ((continuousOn_unitDiscInvMoebius_closedBall (mem_ball_zero_iff.mp hz_ball)).mono
        (hΓ_sub_ball.trans ball_subset_closedBall))
  have h0_not_Γ' : (0 : ℂ) ∉ Γ' := by
    rintro ⟨w, hw, hw0⟩
    have hw_inv := congrArg (unitDiscInvMoebius z) hw0
    rw [unitDiscInvMoebius_involutive_closedBall (mem_ball_zero_iff.mp hz_ball)
      (ball_subset_closedBall (hΓ_sub_ball hw)), unitDiscInvMoebius_zero] at hw_inv
    exact hz_not_Γ (hw_inv ▸ hw)
  let γ' : ℝ → ℂ := fun t ↦ unitDiscInvMoebius z (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t))
  have hγ'_cont : ContinuousOn γ' (Icc (0 : ℝ) 1) := by
    have hc : Continuous γ' := by
      refine (continuousOn_unitDiscInvMoebius_closedBall
        (mem_ball_zero_iff.mp hz_ball)).comp_continuous (γ.continuous.comp continuous_projIcc)
        fun t ↦ ball_subset_closedBall (hΓ_sub_ball (Set.mem_range_self _))
    exact hc.continuousOn
  have hγ'_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ Γ' := fun t _ ↦
    ⟨γ (Set.projIcc (0 : ℝ) 1 zero_le_one t), Set.mem_range_self _, rfl⟩
  have hγ'_dist : (1 : ℝ) ≤ ‖γ' 0 - γ' 1‖ := by
    have h0_eq : γ' 0 = unitDiscInvMoebius z w₀ := by
      simp [γ', Set.projIcc_left, γ.source]
    have h1_eq : γ' 1 = unitDiscInvMoebius z w₁ := by
      simp [γ', Set.projIcc_right, γ.target]
    rw [h0_eq, h1_eq]
    have h2 : ‖ξ - (-ξ)‖ = 2 := by
      rw [sub_neg_eq_add, show ξ + ξ = (2 : ℂ) * ξ by ring, norm_mul,
        Complex.norm_ofNat, hξ_norm, mul_one]
    have htri : ‖ξ - (-ξ)‖ ≤ ‖ξ - unitDiscInvMoebius z w₀‖ +
        ‖unitDiscInvMoebius z w₀ - unitDiscInvMoebius z w₁‖ +
        ‖unitDiscInvMoebius z w₁ - (-ξ)‖ := by
      calc ‖ξ - (-ξ)‖
          = ‖(ξ - unitDiscInvMoebius z w₀) +
              ((unitDiscInvMoebius z w₀ - unitDiscInvMoebius z w₁) +
                (unitDiscInvMoebius z w₁ - (-ξ)))‖ := by ring_nf
        _ ≤ ‖ξ - unitDiscInvMoebius z w₀‖ +
              ‖(unitDiscInvMoebius z w₀ - unitDiscInvMoebius z w₁) +
                (unitDiscInvMoebius z w₁ - (-ξ))‖ := norm_add_le _ _
        _ ≤ ‖ξ - unitDiscInvMoebius z w₀‖ +
              (‖unitDiscInvMoebius z w₀ - unitDiscInvMoebius z w₁‖ +
                ‖unitDiscInvMoebius z w₁ - (-ξ)‖) := by
              gcongr; exact norm_add_le _ _
        _ = _ := by ring
    have hw₀_norm_lt : ‖ξ - unitDiscInvMoebius z w₀‖ < 1 / 4 := by
      rw [← dist_eq_norm, dist_comm]; exact hw₀_close
    have hw₁_norm_lt : ‖unitDiscInvMoebius z w₁ - (-ξ)‖ < 1 / 4 := by
      rw [← dist_eq_norm]; exact hw₁_close
    linarith
  have hhall_le : hallHarmonicMeasureConst 1 ≤
      perronHarmonicMeasure (ball (0 : ℂ) 1 \ Γ') Γ' 0 :=
    perronHarmonicMeasure_ball_sdiff_ge_of_continuousPath hΓ'_sub_ball hΓ'_compact h0_not_Γ'
      zero_le_one one_pos hγ'_cont hγ'_mem hγ'_dist
  have hpow_le : θ ^ perronHarmonicMeasure (ball (0 : ℂ) 1 \ Γ') Γ' 0 ≤ θ ^ c :=
    Real.rpow_le_rpow_of_exponent_ge hθ.1 hθ.2.le (hc_le_hall.trans hhall_le)
  have huz_le : ‖u z‖ ≤ θ' := hnorm_perron.trans hpow_le
  linarith

/-- **Berman's Level-Set Sufficiency Criterion** (R. D. Berman (1984),
*Trans. Amer. Math. Soc.* 281(2), 725–744): if a disk inner function `u` has a Blaschke element
`H^∞` representative `hu.toHInfty` and along every radius `ξ ∈ sphere (0 : ℂ) 1` the modulus
`‖u ((r : ℂ) * ξ)‖` exceeds every `θ ∈ (0, 1)` for `r` arbitrarily close to `1`, then `u` has
compact sublevel components (`HasCompactSublevelComponents u`). Finite Blaschke products follow
directly from `Complex.hasCompactSublevelComponents_blaschkeProduct`, while infinite Blaschke
products follow from
`Complex.IsInnerFunction.hasCompactSublevelComponents_of_forall_exists_lt_norm`. -/
theorem IsInnerFunction.hasCompactSublevelComponents_of_isBlaschkeElement
    {u : ℂ → ℂ} (hu : IsInnerFunction u) (hB : IsBlaschkeElement hu.toHInfty)
    (hrad : ∀ ξ ∈ sphere (0 : ℂ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ r₀ < (1 : ℝ),
      ∃ r ∈ Ioo r₀ 1, θ < ‖u ((r : ℂ) * ξ)‖) :
    HasCompactSublevelComponents u := by
  rcases hB with ⟨v, A, hA, hfac⟩ | _
  · have hEq : ∀ z ∈ ball (0 : ℂ) 1, u z = blaschkeProduct v A z := fun z hz ↦ by
      have h1 := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 ⟨z, hz⟩) hfac
      rwa [IsInnerFunction.coe_toHInfty_apply, coe_finiteBlaschkeHInfty_apply] at h1
    have hsub : ∀ θ : ℝ, innerSublevel u θ = innerSublevel (blaschkeProduct v A) θ := fun θ ↦ by
      ext z
      simp only [mem_innerSublevel_iff]
      exact and_congr_right fun hz ↦ by rw [hEq z hz]
    intro θ hθ z hz
    have hcomp := hasCompactSublevelComponents_blaschkeProduct v hA θ hθ z (hsub θ ▸ hz)
    rwa [hsub θ]
  · exact hu.hasCompactSublevelComponents_of_forall_exists_lt_norm hrad

/-- **Berman's Level-Set Characterization of Inner Functions** (R. D. Berman (1984),
*Trans. Amer. Math. Soc.* 281(2), 725–744): a disk inner function `u` has compact sublevel
components (`HasCompactSublevelComponents u`) if and only if its `H^∞` representative
`hu.toHInfty` is a Blaschke element and along every radius `ξ ∈ sphere (0 : ℂ) 1` the modulus
`‖u ((r : ℂ) * ξ)‖` exceeds every `θ ∈ (0, 1)` for `r` arbitrarily close to `1`. -/
theorem IsInnerFunction.berman_hasCompactSublevelComponents_iff
    {u : ℂ → ℂ} (hu : IsInnerFunction u) :
    HasCompactSublevelComponents u ↔
      IsBlaschkeElement hu.toHInfty ∧
        ∀ ξ ∈ sphere (0 : ℂ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ r₀ < (1 : ℝ),
          ∃ r ∈ Ioo r₀ 1, θ < ‖u ((r : ℂ) * ξ)‖ :=
  ⟨fun h ↦ ⟨IsBlaschkeElement.of_hasCompactSublevelComponentsAt hu ⟨by norm_num, by norm_num⟩
      (h (1 / 2) ⟨by norm_num, by norm_num⟩),
    hu.forall_exists_lt_norm_of_hasCompactSublevelComponents h⟩,
   fun ⟨hB, hrad⟩ ↦ hu.hasCompactSublevelComponents_of_isBlaschkeElement hB hrad⟩

/-- **Berman's Level-Set Characterization (Radial Limsup Form)**: a disk inner function `u` has
compact sublevel components (`HasCompactSublevelComponents u`) if and only if `hu.toHInfty` is a
Blaschke element and `Filter.limsup (fun r : ℝ ↦ ‖u ((r : ℂ) * ξ)‖) (𝓝[<] (1 : ℝ)) = 1` for
every `ξ ∈ sphere (0 : ℂ) 1`. -/
theorem IsInnerFunction.berman_hasCompactSublevelComponents_iff_limsup
    {u : ℂ → ℂ} (hu : IsInnerFunction u) :
    HasCompactSublevelComponents u ↔
      IsBlaschkeElement hu.toHInfty ∧
        ∀ ξ ∈ sphere (0 : ℂ) 1,
          Filter.limsup (fun r : ℝ ↦ ‖u ((r : ℂ) * ξ)‖) (𝓝[<] (1 : ℝ)) = 1 := by
  rw [hu.berman_hasCompactSublevelComponents_iff]
  exact and_congr_right fun _ ↦
    forall₂_congr fun _ hξ ↦ (hu.limsup_norm_radial_eq_one_iff hξ).symm

end BermanTheorem

end Complex
