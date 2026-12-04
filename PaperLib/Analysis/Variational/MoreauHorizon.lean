/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.WeakStarEpigraph

import PaperLib.Analysis.Convex.ConjugateSmoothness
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Moreau Envelope Conjugates, Recession Invariance, and Horizon Cones

This module develops Legendre–Fenchel conjugate and recession invariance for the Moreau–Yosida
envelope (`TauCeti.moreauYosida`, `TauCeti.moreauEnvelope`) on real Hilbert spaces, together with
the *horizon cone* `VariationalAnalysis.horizonCone` of an extended-real functional `φ : E → EReal`:

1. **Moreau–Yosida conjugates and recession invariance**: exact conjugate formula
   `(φ_τ)⋆(y) = φ⋆(y) + (τ / 2) * ‖y‖ ^ 2`, effective-domain equality
   `dom((e_τ φ)⋆) = dom(φ⋆)`, epigraph convexity, continuity, Fenchel–Moreau biconjugation for the
   real Moreau envelope `e_τ φ`, and Hilbert support-function equality giving invariance of
   `TauCeti.recessionFun` under Moreau–Yosida smoothing without finite-dimensionality or
   epi-convergence (`recessionFun_coe_moreauEnvelope`, `recessionFun_moreauYosida`).
2. **Horizon cone calculus (`VariationalAnalysis.horizonCone`)**: the set
   `{v | ∀ z, φ z ≠ ⊤ → φ (z + v) ≤ φ z}` of globally nonincreasing directions, algebraic closure
   under addition and `ℕ`-scaling, monotonicity along horizon differences, equality with the zero
   sublevel `{v | recessionFun φ v ≤ 0}` for proper functionals with convex real epigraph (hence
   conicity without topological hypotheses), closedness under lower semicontinuity, polarity
   characterization `(dom φ⋆)^∘`, invariance under Moreau–Yosida smoothing
   (`horizonCone_coe_moreauEnvelope`), inclusion of `dom φ⋆` and subgradients in the polar of
   `horizonCone φ`, and coincidence `horizonCone (erealIndicator C) = Set.recessionCone ℝ C` for
   convex sets `C`.
3. **Witnesses**: `[Nontrivial H]` halfspace-indicator non-vacuity and discrete nonconvex sharpness
   witnesses for `horizonCone`.

## Main declarations

* `VariationalAnalysis.fenchelConjugate_innerₗ_moreauYosida`,
  `VariationalAnalysis.fenchelConjugate_coe_moreauEnvelope`,
  `VariationalAnalysis.dom_fenchelConjugate_coe_moreauEnvelope_iff`,
  `VariationalAnalysis.convex_epigraph_coe_moreauEnvelope`,
  `VariationalAnalysis.lowerSemicontinuous_coe_moreauEnvelope`,
  `VariationalAnalysis.fenchelConjugate_flip_fenchelConjugate_coe_moreauEnvelope`,
  `VariationalAnalysis.recessionFun_eq_sSup_inner`,
  `VariationalAnalysis.recessionFun_coe_moreauEnvelope`,
  `VariationalAnalysis.recessionFun_moreauYosida`.
* `VariationalAnalysis.horizonCone`, `VariationalAnalysis.horizonCone_def`,
  `VariationalAnalysis.mem_horizonCone_iff`, `VariationalAnalysis.mem_horizonCone_iff_forall_le`,
  `VariationalAnalysis.apply_add_le_of_mem_horizonCone`,
  `VariationalAnalysis.le_of_sub_mem_horizonCone`, `VariationalAnalysis.zero_mem_horizonCone`,
  `VariationalAnalysis.add_mem_horizonCone`, `VariationalAnalysis.nsmul_mem_horizonCone`,
  `VariationalAnalysis.horizonCone_eq_sublevel_recessionFun`,
  `VariationalAnalysis.smul_mem_horizonCone`, `VariationalAnalysis.convex_horizonCone`,
  `VariationalAnalysis.isClosed_horizonCone`,
  `VariationalAnalysis.horizonCone_eq_polar_dom_fenchelConjugate_weakDual`,
  `VariationalAnalysis.horizonCone_eq_polar_dom_fenchelConjugate`,
  `VariationalAnalysis.horizonCone_coe_moreauEnvelope`,
  `VariationalAnalysis.dom_fenchelConjugate_subset_polar_horizonCone`,
  `VariationalAnalysis.subdifferential_subset_polar_horizonCone`,
  `VariationalAnalysis.horizonCone_erealIndicator_eq_recessionCone`.
* `VariationalAnalysis.exists_nontrivial_horizonCone_moreau_witness`,
  `VariationalAnalysis.exists_nontrivial_horizonCone_nonconvex_witness`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology TauCeti
open scoped NNReal Pointwise RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Private pairing helpers -/

section PrivateHelpers

private lemma fenchelConjugate_innerₗ_eq_topDualPairing {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal) (y : H) :
    fenchelConjugate (innerₗ H) f y =
      fenchelConjugate (topDualPairing ℝ H).flip f (InnerProductSpace.toDual ℝ H y) := by
  rw [fenchelConjugate_apply, fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  simp [innerₗ_apply_apply, LinearMap.flip_apply, topDualPairing_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_comm]

private lemma fenchelConjugate_topDualPairing_symm_eq_innerₗ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal) (ℓ : StrongDual ℝ H) :
    fenchelConjugate (topDualPairing ℝ H).flip f ℓ =
      fenchelConjugate (innerₗ H) f ((InnerProductSpace.toDual ℝ H).symm ℓ) := by
  have heq : InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm ℓ) = ℓ :=
    LinearIsometryEquiv.apply_symm_apply _ ℓ
  calc fenchelConjugate (topDualPairing ℝ H).flip f ℓ
      = fenchelConjugate (topDualPairing ℝ H).flip f
          (InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm ℓ)) := by rw [heq]
    _ = fenchelConjugate (innerₗ H) f ((InnerProductSpace.toDual ℝ H).symm ℓ) :=
        (fenchelConjugate_innerₗ_eq_topDualPairing f _).symm

end PrivateHelpers

/-! ### Moreau–Yosida conjugate duality and recession invariance -/

section MoreauConjugateRecession

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {τ : ℝ≥0}

/-- Exact Legendre–Fenchel conjugate of `moreauYosida φ τ` under non-`⊥` guard:
`(φ_τ)⋆ y = φ⋆ y + (τ / 2) * ‖y‖ ^ 2`. -/
theorem fenchelConjugate_innerₗ_moreauYosida (hbot : ∀ x, φ x ≠ ⊥) (hτ : 0 < τ) (y : H) :
    fenchelConjugate (innerₗ H) (moreauYosida φ τ) y =
      fenchelConjugate (innerₗ H) φ y + ((((τ : ℝ) / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hconv_eq : moreauYosida φ τ =
      infimalConv φ (fun z : H ↦ ((((τ : ℝ)⁻¹ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
    ext x
    rw [moreauYosida_eq_infimalConv φ hτ x]
    congr 1; ext z; congr 2; ring
  have hquad_bot : ∀ z : H, ((((τ : ℝ)⁻¹ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := fun _ ↦
    EReal.coe_ne_bot _
  rw [hconv_eq, fenchelConjugate_infimalConv_of_ne_bot (innerₗ H) hbot hquad_bot y,
    fenchelConjugate_half_mul_norm_sq (inv_pos.2 hτ_pos) y]
  congr 2; field_simp [hτ_pos.ne']

variable [CompleteSpace H]

/-- Exact Legendre–Fenchel conjugate of the real Moreau envelope
`fun x ↦ (moreauEnvelope φ τ x)`. -/
theorem fenchelConjugate_coe_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (y : H) :
    fenchelConjugate (innerₗ H) (fun x ↦ (moreauEnvelope φ τ x : EReal)) y =
      fenchelConjugate (innerₗ H) φ y + ((((τ : ℝ) / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  have heq : (fun x ↦ (moreauEnvelope φ τ x : EReal)) = moreauYosida φ τ :=
    funext (coe_moreauEnvelope_eq_moreauYosida hφ hconv hlsc hτ)
  rw [heq, fenchelConjugate_innerₗ_moreauYosida hφ.ne_bot hτ y]

/-- Effective-domain coincidence between the conjugate of `moreauEnvelope φ τ` and `φ⋆`. -/
theorem dom_fenchelConjugate_coe_moreauEnvelope_iff (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (y : H) :
    fenchelConjugate (innerₗ H) (fun x ↦ (moreauEnvelope φ τ x : EReal)) y ≠ ⊤ ↔
      fenchelConjugate (innerₗ H) φ y ≠ ⊤ := by
  rw [fenchelConjugate_coe_moreauEnvelope hφ hconv hlsc hτ y]
  constructor
  · intro h htop
    rw [htop, EReal.top_add_coe] at h
    exact h rfl
  · intro h
    exact EReal.add_ne_top h (EReal.coe_ne_top _)

/-- The coerced real Moreau envelope has a convex real epigraph. -/
theorem convex_epigraph_coe_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    Convex ℝ {p : H × ℝ | (moreauEnvelope φ τ p.1 : EReal) ≤ p.2} := by
  have heq : {p : H × ℝ | (moreauEnvelope φ τ p.1 : EReal) ≤ p.2} =
      {p : H × ℝ | p.1 ∈ univ ∧ moreauEnvelope φ τ p.1 ≤ p.2} := by
    ext p; simp [EReal.coe_le_coe_iff]
  rw [heq]
  exact convexOn_iff_convex_epigraph.1 (convexOn_moreauEnvelope hφ hconv hlsc hτ)

/-- The coerced real Moreau envelope is lower semicontinuous (in fact continuous). -/
theorem lowerSemicontinuous_coe_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    LowerSemicontinuous (fun x ↦ (moreauEnvelope φ τ x : EReal)) :=
  (continuous_coe_real_ereal.comp
    (differentiable_moreauEnvelope hφ hconv hlsc hτ).continuous).lowerSemicontinuous

/-- Fenchel–Moreau biconjugation for the coerced real Moreau envelope. -/
theorem fenchelConjugate_flip_fenchelConjugate_coe_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    fenchelConjugate (innerₗ H)
        (fenchelConjugate (innerₗ H) (fun x ↦ (moreauEnvelope φ τ x : EReal))) =
      fun x ↦ (moreauEnvelope φ τ x : EReal) :=
  fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_coe_moreauEnvelope hφ hconv hlsc hτ)
    (lowerSemicontinuous_coe_moreauEnvelope hφ hconv hlsc hτ)
    (fun _ ↦ EReal.coe_ne_bot _)

/-- Support-function duality on a Hilbert space: `recessionFun f d` equals the supremum of
`⟪y, d⟫` over `dom (f⋆)` wrt `innerₗ H`. -/
theorem recessionFun_eq_sSup_inner {f : H → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) (d : H) :
    recessionFun f d =
      sSup ((fun y : H ↦ (⟪y, d⟫ : EReal)) ''
        {y : H | fenchelConjugate (innerₗ H) f y ≠ ⊤}) := by
  rw [recessionFun_eq_sSup_strongDual hf hconv hlsc d]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨ℓ, hℓ, rfl⟩
    refine le_sSup ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, ?_, ?_⟩
    · rw [mem_ofPred_eq, ← fenchelConjugate_topDualPairing_symm_eq_innerₗ]
      exact hℓ
    · simp [InnerProductSpace.toDual_symm_apply]
  · rintro _ ⟨y, hy, rfl⟩
    refine le_sSup ⟨InnerProductSpace.toDual ℝ H y, ?_, ?_⟩
    · rw [mem_ofPred_eq, ← fenchelConjugate_innerₗ_eq_topDualPairing]
      exact hy
    · simp [InnerProductSpace.toDual_apply_apply]

/-- **Recession-function invariance under Moreau–Yosida smoothing:** on any Hilbert space `H`, for
proper convex lower semicontinuous `φ` and `0 < τ`, the real Moreau envelope has the exact same
recession function as `φ`. -/
theorem recessionFun_coe_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (d : H) :
    recessionFun (fun x ↦ (moreauEnvelope φ τ x : EReal)) d = recessionFun φ d := by
  rw [recessionFun_eq_sSup_inner (isProper_coe (moreauEnvelope φ τ))
      (convex_epigraph_coe_moreauEnvelope hφ hconv hlsc hτ)
      (lowerSemicontinuous_coe_moreauEnvelope hφ hconv hlsc hτ) d,
    recessionFun_eq_sSup_inner hφ hconv hlsc d]
  simp_rw [dom_fenchelConjugate_coe_moreauEnvelope_iff hφ hconv hlsc hτ]

/-- **Recession-function invariance for `moreauYosida`:** `recessionFun (moreauYosida φ τ) =
recessionFun φ`. -/
theorem recessionFun_moreauYosida (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (d : H) :
    recessionFun (moreauYosida φ τ) d = recessionFun φ d := by
  have heq : moreauYosida φ τ = fun x ↦ (moreauEnvelope φ τ x : EReal) :=
    (funext (coe_moreauEnvelope_eq_moreauYosida hφ hconv hlsc hτ)).symm
  rw [heq, recessionFun_coe_moreauEnvelope hφ hconv hlsc hτ d]

end MoreauConjugateRecession

/-! ### Horizon cones -/

section HorizonConeBasic

variable {E : Type*}

/-- The *horizon cone* of an extended-real functional `φ : E → EReal`: the set of directions `v`
along which `φ` is globally nonincreasing (`∀ z, φ z ≠ ⊤ → φ (z + v) ≤ φ z`). -/
def horizonCone [Add E] (φ : E → EReal) : Set E :=
  {v : E | ∀ z : E, φ z ≠ ⊤ → φ (z + v) ≤ φ z}

/-- Definitional unfolding of `VariationalAnalysis.horizonCone`. -/
theorem horizonCone_def [Add E] (φ : E → EReal) :
    horizonCone φ = {v : E | ∀ z : E, φ z ≠ ⊤ → φ (z + v) ≤ φ z} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.horizonCone`. -/
@[simp, grind =]
theorem mem_horizonCone_iff [Add E] {φ : E → EReal} {v : E} :
    v ∈ horizonCone φ ↔ ∀ z : E, φ z ≠ ⊤ → φ (z + v) ≤ φ z :=
  Iff.rfl

/-- Unconditional global-inequality characterization of `VariationalAnalysis.horizonCone`: when
`φ z = ⊤`, `φ (z + v) ≤ φ z` holds automatically. -/
theorem mem_horizonCone_iff_forall_le [Add E] {φ : E → EReal} {v : E} :
    v ∈ horizonCone φ ↔ ∀ z : E, φ (z + v) ≤ φ z := by
  refine ⟨fun hv z ↦ ?_, fun h z _ ↦ h z⟩
  rcases eq_or_ne (φ z) ⊤ with hz | hz
  · rw [hz]; exact le_top
  · exact hv z hz

/-- Nonincreasing translation along any horizon direction. -/
theorem apply_add_le_of_mem_horizonCone [Add E] {φ : E → EReal} {v : E}
    (hv : v ∈ horizonCone φ) (z : E) : φ (z + v) ≤ φ z :=
  mem_horizonCone_iff_forall_le.1 hv z

/-- **Horizon monotonicity:** in any additive commutative group, if `z₁ - z₂ ∈ horizonCone φ` then
`φ z₁ ≤ φ z₂`. -/
theorem le_of_sub_mem_horizonCone [AddCommGroup E] {φ : E → EReal} {z₁ z₂ : E}
    (hsub : z₁ - z₂ ∈ horizonCone φ) : φ z₁ ≤ φ z₂ := by
  have h := apply_add_le_of_mem_horizonCone hsub z₂
  rwa [add_sub_cancel] at h

/-- `0` always belongs to `horizonCone φ`. -/
theorem zero_mem_horizonCone [AddZeroClass E] (φ : E → EReal) : (0 : E) ∈ horizonCone φ :=
  fun z _ ↦ by rw [add_zero]

/-- `horizonCone φ` is closed under addition in any additive semigroup. -/
theorem add_mem_horizonCone [AddSemigroup E] {φ : E → EReal} {v w : E}
    (hv : v ∈ horizonCone φ) (hw : w ∈ horizonCone φ) : v + w ∈ horizonCone φ := by
  rw [mem_horizonCone_iff_forall_le]
  intro z
  rw [← add_assoc]
  exact (apply_add_le_of_mem_horizonCone hw (z + v)).trans
    (apply_add_le_of_mem_horizonCone hv z)

/-- `horizonCone φ` is closed under natural-number scalar multiplication in any additive monoid. -/
theorem nsmul_mem_horizonCone [AddMonoid E] {φ : E → EReal} (n : ℕ) {v : E}
    (hv : v ∈ horizonCone φ) : n • v ∈ horizonCone φ := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact add_mem_horizonCone ih hv

end HorizonConeBasic

section HorizonConeConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Recession-sublevel characterization of the horizon cone:** for any proper functional
`φ : E → EReal` with convex real epigraph (no topology required),
`horizonCone φ = {v | recessionFun φ v ≤ 0}`. -/
theorem horizonCone_eq_sublevel_recessionFun {φ : E → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) :
    horizonCone φ = {v : E | recessionFun φ v ≤ 0} := by
  ext v
  simp only [mem_horizonCone_iff, mem_ofPred_eq]
  constructor
  · intro hv
    rw [recessionFun_le_iff]
    intro x hx_top hx_bot t ht
    obtain ⟨N, hN_gt⟩ := exists_nat_gt t
    have hN_pos : (0 : ℝ) < N := lt_trans ht hN_gt
    have hvN : φ (x + (N : ℝ) • v) ≤ φ x := by
      have hmem := nsmul_mem_horizonCone N (mem_horizonCone_iff.2 hv)
      simpa only [Nat.cast_smul_eq_nsmul ℝ N v] using apply_add_le_of_mem_horizonCone hmem x
    have hx_mem : (x, (φ x).toReal) ∈ {p : E × ℝ | φ p.1 ≤ p.2} := by
      simp [EReal.le_coe_toReal hx_top]
    have hxN_mem : (x + (N : ℝ) • v, (φ x).toReal) ∈ {p : E × ℝ | φ p.1 ≤ p.2} := by
      simp only [mem_ofPred_eq]
      exact hvN.trans (EReal.le_coe_toReal hx_top)
    set α : ℝ := t / N
    have hα0 : 0 ≤ α := div_nonneg ht.le hN_pos.le
    have hα1 : α ≤ 1 := (div_le_one hN_pos).2 hN_gt.le
    have hcomb := hconv hx_mem hxN_mem (sub_nonneg.2 hα1) hα0 (sub_add_cancel 1 α)
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hcomb
    have hpt : (1 - α) • x + α • (x + (N : ℝ) • v) = x + t • v := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
        show α * (N : ℝ) = t by simp only [α]; exact div_mul_cancel₀ t hN_pos.ne']
    have hval : (1 - α) * (φ x).toReal + α * (φ x).toReal = (φ x).toReal := by ring
    rw [hpt, hval, ← EReal.coe_toReal hx_top hx_bot] at hcomb
    have hsub : φ (x + t • v) - ((φ x).toReal : EReal) ≤ 0 := by
      have hsub' := EReal.sub_le_sub hcomb (le_refl ((φ x).toReal : EReal))
      have hzero : ((φ x).toReal : EReal) - ((φ x).toReal : EReal) = 0 := by
        rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
      exact hsub'.trans_eq hzero
    exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (inv_pos.2 ht).le) hsub
  · intro hv z hz
    calc φ (z + v) ≤ φ z + recessionFun φ v := hφ.apply_add_le_add_recessionFun hz
      _ ≤ φ z + 0 := add_le_add le_rfl hv
      _ = φ z := add_zero _

/-- Positive scalar invariance of `horizonCone φ` for proper functionals with convex real
epigraph. -/
theorem smul_mem_horizonCone {φ : E → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) {c : ℝ} (hc : 0 ≤ c) {v : E}
    (hv : v ∈ horizonCone φ) : c • v ∈ horizonCone φ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rw [horizonCone_eq_sublevel_recessionFun hφ hconv, mem_ofPred_eq,
      recessionFun_smul_of_pos hc_pos v]
    rw [horizonCone_eq_sublevel_recessionFun hφ hconv, mem_ofPred_eq] at hv
    exact EReal.mul_nonpos_iff.2 (.inl ⟨EReal.coe_nonneg.2 hc_pos.le, hv⟩)

/-- Convexity of `horizonCone φ` for any proper functional `φ` with convex real epigraph. -/
theorem convex_horizonCone {φ : E → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) : Convex ℝ (horizonCone φ) := by
  intro v hv w hw a b ha hb _
  exact add_mem_horizonCone (smul_mem_horizonCone hφ hconv ha hv)
    (smul_mem_horizonCone hφ hconv hb hw)

/-- Coincidence between `horizonCone (erealIndicator C)` and `Set.recessionCone ℝ C` for any
convex set `C : Set E`. -/
theorem horizonCone_erealIndicator_eq_recessionCone {C : Set E} (hCc : Convex ℝ C) :
    horizonCone (erealIndicator C) = (Set.recessionCone ℝ C : Set E) := by
  classical
  ext v
  simp only [mem_horizonCone_iff, SetLike.mem_coe, Set.mem_recessionCone]
  constructor
  · intro hv x hx t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hx
    · obtain ⟨N, hN_gt⟩ := exists_nat_gt t
      have hN_pos : (0 : ℝ) < N := lt_trans ht_pos hN_gt
      have hxN_le := apply_add_le_of_mem_horizonCone (nsmul_mem_horizonCone N hv) x
      have hxN_mem : x + (N : ℝ) • v ∈ C := by
        by_contra hnot
        rw [Nat.cast_smul_eq_nsmul ℝ N v] at hnot
        rw [erealIndicator_of_mem hx, erealIndicator_of_notMem hnot] at hxN_le
        exact not_le_of_gt (EReal.coe_lt_top 0) hxN_le
      have hcomb := hCc hx hxN_mem (sub_nonneg.2 ((div_le_one hN_pos).2 hN_gt.le))
        (div_nonneg ht_pos.le hN_pos.le) (sub_add_cancel 1 (t / N))
      have hpt : (1 - t / N) • x + (t / N) • (x + (N : ℝ) • v) = x + t • v := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
          div_mul_cancel₀ t hN_pos.ne']
      rwa [hpt] at hcomb
  · intro hv z hz
    have hzC : z ∈ C := by
      by_contra hnot
      exact hz (erealIndicator_of_notMem hnot)
    have hzv : z + v ∈ C := by simpa using hv z hzC 1 zero_le_one
    rw [erealIndicator_of_mem hzv, erealIndicator_of_mem hzC]

end HorizonConeConvex

section HorizonConeTopologyAndDuality

/-- Closedness of `horizonCone φ` for any lower semicontinuous `φ : E → EReal`. -/
theorem isClosed_horizonCone {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {φ : E → EReal} (hlsc : LowerSemicontinuous φ) : IsClosed (horizonCone φ) := by
  have heq : horizonCone φ =
      ⋂ z : {z : E // φ z ≠ ⊤}, {v : E | φ (z.1 + v) ≤ φ z.1} := by
    ext v
    simp [mem_horizonCone_iff, Subtype.forall]
  rw [heq]
  refine isClosed_iInter fun z ↦ ?_
  have hcomp : LowerSemicontinuous (fun v : E ↦ φ (z.1 + v)) :=
    hlsc.comp (continuous_const.add continuous_id)
  exact hcomp.isClosed_preimage (φ z.1)

/-- Weak-dual polar characterization on a real locally convex space `E`:
`horizonCone φ = {v | ∀ ψ : WeakDual ℝ E, φ⋆ ψ ≠ ⊤ → ψ v ≤ 0}`. -/
theorem horizonCone_eq_polar_dom_fenchelConjugate_weakDual {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {φ : E → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    horizonCone φ =
      {v : E | ∀ ψ : WeakDual ℝ E,
        fenchelConjugate (weakDualPairing ℝ E).flip φ ψ ≠ ⊤ → ψ v ≤ 0} := by
  rw [horizonCone_eq_sublevel_recessionFun hφ hconv,
    sublevel_zero_recessionFun_eq_negPolar hφ hconv hlsc]

/-- **Polarity and Moreau invariance of `horizonCone` on a real Hilbert space.**
`horizonCone φ = (dom φ⋆)^∘` wrt `innerₗ H`. -/
theorem horizonCone_eq_polar_dom_fenchelConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    horizonCone φ =
      {v : H | ∀ y : H, fenchelConjugate (innerₗ H) φ y ≠ ⊤ → ⟪v, y⟫ ≤ 0} := by
  rw [horizonCone_eq_polar_dom_fenchelConjugate_weakDual hφ hconv hlsc]
  ext v
  simp only [mem_ofPred_eq]
  constructor
  · intro hv y hy
    have hmem :
        fenchelConjugate (weakDualPairing ℝ H).flip φ
          (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H y)) ≠ ⊤ := by
      rwa [fenchelConjugate_weakDualPairing_flip_toWeakDual,
        ← fenchelConjugate_innerₗ_eq_topDualPairing]
    have hle := hv _ hmem
    simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hle
  · intro hv ψ hψ
    have hmem :
        fenchelConjugate (innerₗ H) φ
          ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ψ)) ≠ ⊤ := by
      rw [← fenchelConjugate_topDualPairing_symm_eq_innerₗ]
      rwa [← fenchelConjugate_weakDualPairing_flip]
    have hle := hv _ hmem
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply] at hle
    exact hle

/-- **Horizon invariance under Moreau–Yosida smoothing:** for any proper, convex, lsc `φ` on a
real Hilbert space `H` and `0 < τ`, `horizonCone (moreauEnvelope φ τ) = horizonCone φ`. -/
theorem horizonCone_coe_moreauEnvelope {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    horizonCone (fun x ↦ (moreauEnvelope φ τ x : EReal)) = horizonCone φ := by
  rw [horizonCone_eq_sublevel_recessionFun (isProper_coe (moreauEnvelope φ τ))
      (convex_epigraph_coe_moreauEnvelope hφ hconv hlsc hτ),
    horizonCone_eq_sublevel_recessionFun hφ hconv]
  simp_rw [recessionFun_coe_moreauEnvelope hφ hconv hlsc hτ]

end HorizonConeTopologyAndDuality

section DualPolarityInclusions

/-- Effective domain of `fenchelConjugate B φ` always lies in the polar of `horizonCone φ` for any
proper functional `φ` (no convexity, topology, or completeness required). -/
theorem dom_fenchelConjugate_subset_polar_horizonCone {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (hφ : IsProper φ) :
    {y : F | fenchelConjugate B φ y ≠ ⊤} ⊆ {y : F | ∀ v ∈ horizonCone φ, B v y ≤ 0} := by
  intro y hy v hv
  obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  have hbound : ∀ n : ℕ, B x₀ y + (n : ℝ) * B v y ≤
      (φ x₀).toReal + (fenchelConjugate B φ y).toReal := fun n ↦ by
    have hnv : n • v ∈ horizonCone φ := nsmul_mem_horizonCone n hv
    have hle_φ : φ (x₀ + n • v) ≤ φ x₀ := apply_add_le_of_mem_horizonCone hnv x₀
    have hfin_φ : φ (x₀ + n • v) ≠ ⊤ := ne_top_of_le_ne_top hx₀ hle_φ
    have hbot_conj : fenchelConjugate B φ y ≠ ⊥ := fenchelConjugate_ne_bot B hx₀ y
    have hfy := (le_add_fenchelConjugate B (hφ.ne_bot (x₀ + n • v)) hbot_conj).trans
      (add_le_add hle_φ (le_rfl : fenchelConjugate B φ y ≤ fenchelConjugate B φ y))
    rw [← EReal.coe_toReal hx₀ (hφ.ne_bot x₀), ← EReal.coe_toReal hy hbot_conj,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy
    simpa [map_add, map_nsmul, nsmul_eq_mul] using hfy
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((φ x₀).toReal + (fenchelConjugate B φ y).toReal - B x₀ y) / B v y)
  have hmul := (div_lt_iff₀ hpos).1 hn
  linarith [hbound n]

/-- Every subgradient of `φ : E → EReal` at any point lies in the polar of `horizonCone φ`
unconditionally (no properness, convexity, or topology required). -/
theorem subdifferential_subset_polar_horizonCone {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (φ : E → EReal) (x : E) :
    subdifferential B φ x ⊆ {y : F | ∀ v ∈ horizonCone φ, B v y ≤ 0} := by
  intro y hy v hv
  have hx_bot := ne_bot_of_mem_subdifferential B hy
  have hx_top := ne_top_of_mem_subdifferential B hy
  have hle : φ x + (B ((x + v) - x) y : EReal) ≤ φ (x + v) :=
    add_le_of_mem_subdifferential B hy (x + v)
  have hle_φ : φ (x + v) ≤ φ x := apply_add_le_of_mem_horizonCone hv x
  have hchain := hle.trans hle_φ
  rw [add_sub_cancel_left, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hchain
  linarith

end DualPolarityInclusions

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial H]` non-vacuity witness: for a nonzero vector `u : H`, the halfspace
indicator `φ = erealIndicator {x | ⟪x, u⟫_ℝ ≤ 0}` satisfies `horizonCone φ = {v | ⟪v, u⟫_ℝ ≤ 0}`,
shares its recession function and horizon cone with its Moreau envelope `moreauEnvelope φ τ`, and
satisfies `horizonCone φ = (dom φ⋆)^∘` with `-u ∈ horizonCone φ` and `u ∉ horizonCone φ`. -/
theorem exists_nontrivial_horizonCone_moreau_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ (φ : H → EReal) (u : H),
      IsProper φ ∧ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
        -u ∈ horizonCone φ ∧ u ∉ horizonCone φ ∧
        recessionFun (fun x ↦ (moreauEnvelope φ τ x : EReal)) u = recessionFun φ u ∧
        horizonCone (fun x ↦ (moreauEnvelope φ τ x : EReal)) = horizonCone φ ∧
        horizonCone φ = {v : H | ∀ y : H, fenchelConjugate (innerₗ H) φ y ≠ ⊤ → ⟪v, y⟫ ≤ 0} := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  let C : Set H := {x : H | ⟪x, u⟫ ≤ 0}
  let φ : H → EReal := erealIndicator C
  have hCc : Convex ℝ C := by
    intro x hx y hy a b ha hb _
    simp only [C, mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : a * ⟪x, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hx
    have h2 : b * ⟪y, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy
    linarith
  have hCcl : IsClosed C := isClosed_le ((continuous_id.inner continuous_const)) continuous_const
  have hCne : C.Nonempty := ⟨0, by simp [C]⟩
  have hφ : IsProper φ := isProper_erealIndicator_iff.2 hCne
  have hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := convex_epigraph_erealIndicator_iff.2 hCc
  have hlsc : LowerSemicontinuous φ := lowerSemicontinuous_erealIndicator_iff.2 hCcl
  have hu_pos : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have hneg : -u ∈ horizonCone φ := fun z hz ↦ by
    have hzC : z ∈ C := by by_contra hnot; exact hz (erealIndicator_of_notMem hnot)
    have hmem : z + -u ∈ C := by
      simp only [C, mem_ofPred_eq, inner_add_left, inner_neg_left] at hzC ⊢; linarith
    change erealIndicator C (z + -u) ≤ erealIndicator C z
    rw [erealIndicator_of_mem hmem, erealIndicator_of_mem hzC]
  have hnot : u ∉ horizonCone φ := fun hu_mem ↦ by
    have h0_top : φ 0 ≠ ⊤ := by simp [φ, C]
    have hle := hu_mem 0 h0_top
    have hu_notC : 0 + u ∉ C := by
      simp only [C, mem_ofPred_eq, zero_add, not_le]
      exact hu_pos
    have h0C : (0 : H) ∈ C := by simp [C]
    change erealIndicator C (0 + u) ≤ erealIndicator C 0 at hle
    rw [erealIndicator_of_notMem hu_notC, erealIndicator_of_mem h0C] at hle
    exact EReal.coe_ne_top 0 (top_le_iff.1 hle)
  exact ⟨φ, u, hφ, hconv, hlsc, hneg, hnot,
    recessionFun_coe_moreauEnvelope hφ hconv hlsc hτ u,
    horizonCone_coe_moreauEnvelope hφ hconv hlsc hτ,
    horizonCone_eq_polar_dom_fenchelConjugate hφ hconv hlsc⟩

/-- Sharpness witness without epigraph convexity on any `[Nontrivial E]` real vector space:
for the discrete ray `S = range (fun n : ℕ ↦ (n : ℝ) • v)` (`v ≠ 0`), `v ∈ horizonCone (ι_S)` yet
`(1 / 2 : ℝ) • v ∉ horizonCone (ι_S)`. -/
theorem exists_nontrivial_horizonCone_nonconvex_witness {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] :
    ∃ (φ : E → EReal) (v : E),
      IsProper φ ∧ ¬ Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} ∧
        v ∈ horizonCone φ ∧ (1 / 2 : ℝ) • v ∉ horizonCone φ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let S : Set E := range fun n : ℕ ↦ (n : ℝ) • v
  let φ : E → EReal := erealIndicator S
  have hinj : Function.Injective (fun t : ℝ ↦ t • v) := fun t₁ t₂ h ↦ by
    dsimp only at h
    exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, h, sub_self])).resolve_right hv)
  have hS_ne : S.Nonempty := ⟨0, 0, by simp⟩
  have hφ : IsProper φ := isProper_erealIndicator_iff.2 hS_ne
  have h0_mem : (0 : E) ∈ S := ⟨0, by simp⟩
  have hv_mem : v ∈ S := ⟨1, by simp⟩
  have hhalf_not : (1 / 2 : ℝ) • v ∉ S := by
    rintro ⟨n, hn⟩
    have heq := hinj hn
    have hlt : (n : ℝ) < 1 := by linarith
    have hgt : (0 : ℝ) < n := by linarith
    have hlt' : n < 1 := by exact_mod_cast hlt
    have hgt' : 0 < n := by exact_mod_cast hgt
    omega
  have hnot_conv : ¬ Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} := fun hc ↦ by
    have hp0 : ((0 : E), (0 : ℝ)) ∈ {p : E × ℝ | φ p.1 ≤ p.2} := by simp [φ, h0_mem]
    have hp1 : (v, (0 : ℝ)) ∈ {p : E × ℝ | φ p.1 ≤ p.2} := by simp [φ, hv_mem]
    have hmid := hc hp0 hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero,
      zero_add, smul_eq_mul, mul_zero, add_zero, EReal.coe_zero, φ,
      erealIndicator_of_notMem hhalf_not] at hmid
    exact not_le_of_gt (EReal.coe_lt_top 0) hmid
  have hv_hzn : v ∈ horizonCone φ := fun z hz ↦ by
    have hzS : z ∈ S := by by_contra hnot; exact hz (erealIndicator_of_notMem hnot)
    obtain ⟨n, rfl⟩ := hzS
    have hnS : ((fun n : ℕ ↦ (n : ℝ) • v) n) ∈ S := ⟨n, rfl⟩
    have hsucc : ((fun n : ℕ ↦ (n : ℝ) • v) n) + v ∈ S :=
      ⟨n + 1, by dsimp only; push_cast; rw [add_smul, one_smul]⟩
    change erealIndicator S _ ≤ erealIndicator S _
    rw [erealIndicator_of_mem hsucc, erealIndicator_of_mem hnS]
  have hhalf_not_hzn : (1 / 2 : ℝ) • v ∉ horizonCone φ := fun hmem ↦ by
    have h0_top : φ 0 ≠ ⊤ := by simp [φ, h0_mem]
    have hle := hmem 0 h0_top
    change erealIndicator S (0 + (1 / 2 : ℝ) • v) ≤ erealIndicator S 0 at hle
    rw [zero_add, erealIndicator_of_notMem hhalf_not, erealIndicator_of_mem h0_mem] at hle
    exact not_le_of_gt (EReal.coe_lt_top 0) hle
  exact ⟨φ, v, hφ, hnot_conv, hv_hzn, hhalf_not_hzn⟩

end Witnesses

end VariationalAnalysis

end
