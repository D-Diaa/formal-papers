/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Two-Regularity, Starlike Sectors, and SVD Orthogonal Reduction

This module develops the core definitions, equivalent operator characterizations, starlike sector
geometry, and singular-value orthogonal reduction for $2$-regularity of differentiable maps between
real inner product spaces.

## Main declarations

* `TwoRegularity.twoRegularOp`, `TwoRegularity.IsTwoRegularAt`, `TwoRegularity.starlikeSector`,
  `TwoRegularity.pnmStep`: the $2$-regularity operator `Df(x*) + P_{Rᗮ} ∘ D²f(x*)(v*, ·)`, the
  `IsTwoRegularAt` predicate, the punctured starlike sector `starlikeSector`, and the perturbed
  Newton step `pnmStep`.
* `TwoRegularity.isTwoRegularAt_tfae`,
  `TwoRegularity.isTwoRegularAt_iff_isInvertible_add_starProjection_ker`,
  `TwoRegularity.isTwoRegularAt_iff_isInvertible_add_starProjection_ker_comp`,
  `TwoRegularity.isTwoRegularAt_iff_isInvertible_ker_compression`: equivalent characterizations of
  $2$-regularity when `range Df(x*) = (ker Df(x*))ᗮ`, together with projection bounds on
  `starlikeSector`.
* `TwoRegularity.exists_svd_orthogonal_reduction`: SVD orthogonal reduction
  `f(x) = U⁻¹(F(Vx))` making `range Df(x*) = (ker Df(x*))ᗮ` and transporting perturbed Newton
  sequences equivariantly.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace TwoRegularity

/-! ### 1. Two-regularity, starlike sectors, and equivalent characterizations -/

section Definitions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The $2$-regularity linear operator `Df(x*) + P_{Rᗮ} ∘ D²f(x*)(v*, ·)` associated to
`f : E → F` at base point `x*` along direction `v*`, where `R = range Df(x*)`. -/
def twoRegularOp (f : E → F) (xStar vStar : E)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection] : E →L[ℝ] F :=
  fderiv ℝ f xStar +
    (fderiv ℝ f xStar).rangeᗮ.starProjection ∘L fderiv ℝ (fderiv ℝ f) xStar vStar

/-- Definitional unfolding of `TwoRegularity.twoRegularOp`. -/
theorem twoRegularOp_def (f : E → F) (xStar vStar : E)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection] :
    twoRegularOp f xStar vStar =
      fderiv ℝ f xStar +
        (fderiv ℝ f xStar).rangeᗮ.starProjection ∘L fderiv ℝ (fderiv ℝ f) xStar vStar := rfl

@[simp, grind =]
theorem twoRegularOp_apply (f : E → F) (xStar vStar : E)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection] (u : E) :
    twoRegularOp f xStar vStar u =
      fderiv ℝ f xStar u +
        (fderiv ℝ f xStar).rangeᗮ.starProjection (fderiv ℝ (fderiv ℝ f) xStar vStar u) := rfl

/-- A map `f : E → F` between real inner product spaces is **$2$-regular** at `x*` along `v*` if
the directional $2$-regularity operator `Df(x*) + P_{Rᗮ} ∘ D²f(x*)(v*, ·)` is invertible. -/
def IsTwoRegularAt (f : E → F) (xStar vStar : E)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection] : Prop :=
  (twoRegularOp f xStar vStar).IsInvertible

/-- Definitional unfolding of `TwoRegularity.IsTwoRegularAt`. -/
theorem isTwoRegularAt_def (f : E → F) (xStar vStar : E)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection] :
    IsTwoRegularAt f xStar vStar ↔
      (fderiv ℝ f xStar +
        (fderiv ℝ f xStar).rangeᗮ.starProjection ∘L
          fderiv ℝ (fderiv ℝ f) xStar vStar).IsInvertible := Iff.rfl

@[simp, grind =]
theorem isTwoRegularAt_iff (f : E → F) (xStar vStar : E)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection] :
    IsTwoRegularAt f xStar vStar ↔
      (fderiv ℝ f xStar +
        (fderiv ℝ f xStar).rangeᗮ.starProjection ∘L
          fderiv ℝ (fderiv ℝ f) xStar vStar).IsInvertible := Iff.rfl

end Definitions

section StarlikeSectorAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Punctured starlike sector centered at `x*` in direction `v*` with radius `ε` and angular
tolerance `δ`: `{x | x ≠ x* ∧ ‖x - x*‖ < ε ∧ ‖‖x - x*‖⁻¹ • (x - x*) - v*‖ < δ}`. -/
def starlikeSector (xStar vStar : E) (ε δ : ℝ) : Set E :=
  {x | x ≠ xStar ∧ ‖x - xStar‖ < ε ∧ ‖‖x - xStar‖⁻¹ • (x - xStar) - vStar‖ < δ}

/-- Definitional unfolding of `TwoRegularity.starlikeSector`. -/
theorem starlikeSector_def (xStar vStar : E) (ε δ : ℝ) :
    starlikeSector xStar vStar ε δ =
      {x | x ≠ xStar ∧ ‖x - xStar‖ < ε ∧ ‖‖x - xStar‖⁻¹ • (x - xStar) - vStar‖ < δ} := rfl

@[simp, grind =]
theorem mem_starlikeSector_iff {xStar vStar : E} {ε δ : ℝ} {x : E} :
    x ∈ starlikeSector xStar vStar ε δ ↔
      x ≠ xStar ∧ ‖x - xStar‖ < ε ∧ ‖‖x - xStar‖⁻¹ • (x - xStar) - vStar‖ < δ := Iff.rfl

/-- Monotonicity of `TwoRegularity.starlikeSector` in the radius and angular tolerance. -/
theorem starlikeSector_mono {xStar vStar : E} {ε ε' δ δ' : ℝ} (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    starlikeSector xStar vStar ε δ ⊆ starlikeSector xStar vStar ε' δ' := fun _ hx ↦
  ⟨hx.1, hx.2.1.trans_le hε, hx.2.2.trans_le hδ⟩

/-- When `‖v*‖ = 1` and `δ ≤ 1`, `x ≠ x*` in `TwoRegularity.starlikeSector` is automatic. -/
theorem mem_starlikeSector_iff_of_norm_eq_one_of_le_one {xStar vStar : E} {ε δ : ℝ} {x : E}
    (hv : ‖vStar‖ = 1) (hδ : δ ≤ 1) :
    x ∈ starlikeSector xStar vStar ε δ ↔
      ‖x - xStar‖ < ε ∧ ‖‖x - xStar‖⁻¹ • (x - xStar) - vStar‖ < δ := by
  refine ⟨fun hx ↦ hx.2, fun hx ↦ ⟨?_, hx⟩⟩
  rintro rfl; simp [hv] at hx; linarith

/-- Rays starting at `x*` inside `TwoRegularity.starlikeSector` remain in the sector. -/
theorem add_smul_sub_mem_starlikeSector {xStar vStar : E} {ε δ t : ℝ} {x : E}
    (hx : x ∈ starlikeSector xStar vStar ε δ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    xStar + t • (x - xStar) ∈ starlikeSector xStar vStar ε δ := by
  have hne : x - xStar ≠ 0 := sub_ne_zero.mpr hx.1
  have hpos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr hne
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hsm : t • (x - xStar) = 0 := by simpa [add_eq_left] using heq
    rcases smul_eq_zero.mp hsm with rfl | h0
    · exact ht0.ne' rfl
    · exact hne h0
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    exact (mul_le_of_le_one_left hpos.le ht1).trans_lt hx.2.1
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_inv, smul_smul,
      show t⁻¹ * ‖x - xStar‖⁻¹ * t = ‖x - xStar‖⁻¹ by field_simp [ht0.ne', hpos.ne']]
    exact hx.2.2

/-- Nonemptiness witness for `TwoRegularity.starlikeSector` along a unit direction `v*`. -/
theorem starlikeSector_nonempty {xStar vStar : E} {ε δ : ℝ}
    (hv : ‖vStar‖ = 1) (hε : 0 < ε) (hδ : 0 < δ) :
    (starlikeSector xStar vStar ε δ).Nonempty := by
  refine ⟨xStar + (ε / 2) • vStar, ?_, ?_, ?_⟩
  · intro heq
    have hsm : (ε / 2) • vStar = 0 := by simpa [add_eq_left] using heq
    rcases smul_eq_zero.mp hsm with h0 | h0
    · linarith
    · exact one_ne_zero (by rw [← hv, h0, norm_zero])
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε), hv, mul_one]
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε), hv, mul_one,
      smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul, sub_self, norm_zero]
    exact hδ

end StarlikeSectorAPI

section PnmStepAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Perturbed Newton step `w = -(Df(x) + Ω)⁻¹ (f x - ω)` at `x`, vanishing outside the
invertible locus of `Df(x) + Ω`. -/
def pnmStep (f : E → E) (Ω : E →L[ℝ] E) (ω x : E) : E :=
  -((fderiv ℝ f x + Ω).inverse (f x - ω))

/-- Definitional unfolding of `TwoRegularity.pnmStep`. -/
theorem pnmStep_def (f : E → E) (Ω : E →L[ℝ] E) (ω x : E) :
    pnmStep f Ω ω x = -((fderiv ℝ f x + Ω).inverse (f x - ω)) := rfl

@[simp, grind =]
theorem pnmStep_apply (f : E → E) (Ω : E →L[ℝ] E) (ω x : E) :
    pnmStep f Ω ω x = -((fderiv ℝ f x + Ω).inverse (f x - ω)) := rfl

/-- Outside the invertible locus of `Df(x) + Ω`, `TwoRegularity.pnmStep` defaults to `0`. -/
theorem pnmStep_eq_zero_of_not_isInvertible {f : E → E} {Ω : E →L[ℝ] E} {ω x : E}
    (h : ¬ (fderiv ℝ f x + Ω).IsInvertible) : pnmStep f Ω ω x = 0 := by
  simp [ContinuousLinearMap.inverse_of_not_isInvertible h]

/-- On the invertible locus, `w = pnmStep f Ω ω x` solves `(Df(x) + Ω) w = -(f x - ω)`. -/
theorem fderiv_add_apply_pnmStep {f : E → E} {Ω : E →L[ℝ] E} {ω x : E}
    (h : (fderiv ℝ f x + Ω).IsInvertible) :
    (fderiv ℝ f x + Ω) (pnmStep f Ω ω x) = -(f x - ω) := by
  rw [pnmStep_def, map_neg, h.self_apply_inverse]

/-- Uniqueness characterization of `TwoRegularity.pnmStep` on the invertible locus. -/
theorem pnmStep_eq_iff {f : E → E} {Ω : E →L[ℝ] E} {ω x w : E}
    (h : (fderiv ℝ f x + Ω).IsInvertible) :
    w = pnmStep f Ω ω x ↔ (fderiv ℝ f x + Ω) w = -(f x - ω) := by
  rw [pnmStep_def, eq_comm, ← neg_inj, neg_neg, h.inverse_apply_eq, map_neg, ← neg_inj, neg_neg,
    eq_comm]

end PnmStepAPI

section EquivalenceAndProjectionBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The kernel of a continuous linear endomorphism is closed. -/
theorem isClosed_ker_clm (T : E →L[ℝ] E) : IsClosed (T.ker : Set E) :=
  isClosed_singleton.preimage T.continuous

/-- On a real Hilbert space, the kernel of a continuous linear endomorphism admits an orthogonal
projection. -/
theorem hasOrthogonalProjection_ker [CompleteSpace E] (T : E →L[ℝ] E) :
    T.ker.HasOrthogonalProjection := by
  have : CompleteSpace T.ker := (isClosed_ker_clm T).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (K := T.ker)

/-- When `T.range = T.kerᗮ` in a real Hilbert space, `T.range` admits an orthogonal projection. -/
theorem range_hasOrthogonalProjection_of_eq_ker_orthogonal [CompleteSpace E]
    {T : E →L[ℝ] E} (hRN : T.range = T.kerᗮ) : T.range.HasOrthogonalProjection := by
  have := hasOrthogonalProjection_ker T; rw [hRN]; infer_instance

/-- When `T.range = T.kerᗮ` in a real Hilbert space, `T.rangeᗮ = T.ker`. -/
theorem orthogonal_range_eq_ker [CompleteSpace E] {T : E →L[ℝ] E}
    (hRN : T.range = T.kerᗮ) : T.rangeᗮ = T.ker := by
  rw [hRN, Submodule.orthogonal_orthogonal_eq_closure]
  ext x; change x ∈ (T.ker.topologicalClosure : Set E) ↔ x ∈ (T.ker : Set E)
  rw [Submodule.topologicalClosure_coe, (isClosed_ker_clm T).closure_eq]

/-- Composition of `P_{ker T}` with `T` vanishes when `range T = (ker T)ᗮ`. -/
theorem starProjection_ker_comp_self {T : E →L[ℝ] E}
    (hRN : T.range = T.kerᗮ) [T.ker.HasOrthogonalProjection] :
    T.ker.starProjection ∘L T = 0 := by
  ext x; refine Submodule.eq_starProjection_of_mem_orthogonal T.ker.zero_mem ?_
  simpa using (hRN ▸ LinearMap.mem_range_self _ x : T x ∈ T.kerᗮ)

/-- Composition of `T` with `P_{ker T}` vanishes identically. -/
theorem self_comp_starProjection_ker (T : E →L[ℝ] E) [T.ker.HasOrthogonalProjection] :
    T ∘L T.ker.starProjection = 0 := by
  ext x; exact LinearMap.mem_ker.mp (T.ker.starProjection_apply_mem x)

/-- Composition of `T` with `P_{range T}` equals `T` when `range T = (ker T)ᗮ`. -/
theorem self_comp_starProjection_range [CompleteSpace E] {T : E →L[ℝ] E}
    (hRN : T.range = T.kerᗮ) [T.range.HasOrthogonalProjection] :
    T ∘L T.range.starProjection = T := by
  ext x
  have hsub : x - T.range.starProjection x ∈ T.ker :=
    orthogonal_range_eq_ker hRN ▸ T.range.sub_starProjection_mem_orthogonal x
  have h0 : T (x - T.range.starProjection x) = 0 := LinearMap.mem_ker.mp hsub
  rw [map_sub, sub_eq_zero] at h0; exact h0.symm

/-- Collected orthogonal splitting identities when `T.range = T.kerᗮ` in a real Hilbert space. -/
theorem starProjection_splitting_of_range_eq_ker_orthogonal [CompleteSpace E] {T : E →L[ℝ] E}
    (hRN : T.range = T.kerᗮ) [T.range.HasOrthogonalProjection] [T.ker.HasOrthogonalProjection] :
    T.rangeᗮ = T.ker ∧ T.rangeᗮ.starProjection = T.ker.starProjection ∧
    T.range.starProjection + T.ker.starProjection = ContinuousLinearMap.id ℝ E ∧
    T.range.starProjection ∘L T.ker.starProjection = 0 ∧
    T.ker.starProjection ∘L T.range.starProjection = 0 ∧
    T.ker.starProjection ∘L T = 0 ∧ T ∘L T.ker.starProjection = 0 ∧
    T.range.starProjection ∘L T = T ∧ T ∘L T.range.starProjection = T := by
  have hR_orth : T.rangeᗮ = T.ker := orthogonal_range_eq_ker hRN
  have hproj : T.rangeᗮ.starProjection = T.ker.starProjection := by
    ext y; refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := T.ker) ?_ ?_).symm
    · rw [← hR_orth]; exact Submodule.starProjection_apply_mem _ y
    · intro w hw; rw [← hR_orth] at hw; exact Submodule.starProjection_inner_eq_zero y w hw
  refine ⟨hR_orth, hproj, ?_, ?_, ?_, starProjection_ker_comp_self hRN,
    self_comp_starProjection_ker T, ContinuousLinearMap.starProjection_range_comp T,
    self_comp_starProjection_range hRN⟩
  · ext x; rw [add_apply, ← hproj]; exact Submodule.starProjection_add_starProjection_orthogonal x
  · ext x; exact Submodule.eq_starProjection_of_mem_orthogonal T.range.zero_mem
      (by simp [hR_orth, T.ker.starProjection_apply_mem x])
  · ext x; refine Submodule.eq_starProjection_of_mem_orthogonal T.ker.zero_mem ?_
    simpa using hRN ▸ T.range.starProjection_apply_mem x

/-- The compression of `T` to `T.range` is continuously invertible when `T.range = T.kerᗮ`. -/
theorem isInvertible_rangeCompression [CompleteSpace E] {T : E →L[ℝ] E}
    (hRN : T.range = T.kerᗮ) [T.range.HasOrthogonalProjection] :
    (T.range.orthogonalProjectionOnto ∘L T ∘L T.range.subtypeL).IsInvertible := by
  have hcl : IsClosed (T.range : Set E) := hRN ▸ Submodule.isClosed_orthogonal _
  have : CompleteSpace T.range := hcl.completeSpace_coe
  set Rop := T.range.orthogonalProjectionOnto ∘L T ∘L T.range.subtypeL
  have hker : Rop.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro r hr
    have hTr : T (r : E) = 0 := by
      have hr0 : T.range.orthogonalProjectionOnto (T (r : E)) = 0 := by simpa [Rop] using hr
      have hmem : T (r : E) ∈ T.range := ⟨(r : E), rfl⟩
      rw [← Submodule.coe_eq_zero, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.mpr hmem] at hr0
      exact hr0
    exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp
      (hRN ▸ r.2) _ (LinearMap.mem_ker.mpr hTr)))
  have hrange : Rop.range = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y; obtain ⟨z, hz⟩ := y.2
    refine ⟨⟨T.range.starProjection z, T.range.starProjection_apply_mem z⟩, Subtype.ext ?_⟩
    have hTz : T (T.range.starProjection z) = T z :=
      DFunLike.congr_fun (self_comp_starProjection_range hRN) z
    change T.range.starProjection (T (T.range.starProjection z)) = (y : E)
    rw [hTz, show T z = (y : E) from hz, Submodule.starProjection_eq_self_iff.mpr y.2]
  exact ⟨ContinuousLinearEquiv.ofBijective Rop hker hrange, rfl⟩

/-- **Equivalent characterizations of $2$-regularity** when `range Df(x*) = (ker Df(x*))ᗮ` on a
real Hilbert space. -/
theorem isTwoRegularAt_tfae [CompleteSpace E] {f : E → E} {xStar vStar : E}
    (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection] :
    List.TFAE [
      IsTwoRegularAt f xStar vStar,
      (fderiv ℝ f xStar +
        (fderiv ℝ f xStar).ker.starProjection ∘L fderiv ℝ (fderiv ℝ f) xStar vStar).IsInvertible,
      (fderiv ℝ f xStar +
        (fderiv ℝ f xStar).ker.starProjection ∘L fderiv ℝ (fderiv ℝ f) xStar vStar ∘L
          (fderiv ℝ f xStar).ker.starProjection).IsInvertible,
      ((fderiv ℝ f xStar).ker.orthogonalProjectionOnto ∘L fderiv ℝ (fderiv ℝ f) xStar vStar ∘L
        (fderiv ℝ f xStar).ker.subtypeL).IsInvertible
    ] := by
  set A := fderiv ℝ f xStar; set N := A.ker; set R := A.range
  set H := fderiv ℝ (fderiv ℝ f) xStar vStar
  set Rop := R.orthogonalProjectionOnto ∘L A ∘L R.subtypeL
  obtain ⟨eR, heR⟩ := isInvertible_rangeCompression hRN
  obtain ⟨_, hproj_eq, _, _, _, _, _, _, _⟩ :=
    starProjection_splitting_of_range_eq_ker_orthogonal hRN
  have hR_zero {x : E} (hx : x ∈ N) : R.starProjection x = 0 := by
    have hmem : x ∈ Rᗮ := (orthogonal_range_eq_ker hRN).symm ▸ hx
    exact Submodule.eq_starProjection_of_mem_orthogonal R.zero_mem (by simpa using hmem)
  have hN_zero {x : E} (hx : x ∈ R) : N.starProjection x = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal N.zero_mem (by simpa using hRN ▸ hx)
  let Φ : R × N →L[ℝ] E := R.subtypeL.coprod N.subtypeL
  let Ψ : E →L[ℝ] R × N := R.orthogonalProjectionOnto.prod N.orthogonalProjectionOnto
  have hΦΨ : Φ ∘L Ψ = ContinuousLinearMap.id ℝ E := by
    ext x; simp only [Φ, Ψ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coprod_apply, Submodule.subtypeL_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, ContinuousLinearMap.id_apply]
    rw [← hproj_eq]; exact Submodule.starProjection_add_starProjection_orthogonal (K := R) x
  have hΨΦ : Ψ ∘L Φ = ContinuousLinearMap.id ℝ (R × N) := by
    refine ContinuousLinearMap.ext fun ⟨r, n⟩ ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change R.starProjection ((r : E) + (n : E)) = (r : E)
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr r.2, hR_zero n.2, add_zero]
    · change N.starProjection ((r : E) + (n : E)) = (n : E)
      rw [map_add, hN_zero r.2, Submodule.starProjection_eq_self_iff.mpr n.2, zero_add]
  let eΦ : (R × N) ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse' Φ Ψ hΦΨ hΨΦ
  have heΦ (p : R × N) : eΦ p = (p.1 : E) + (p.2 : E) := rfl
  have heΦs (x : E) :
      eΦ.symm x = (R.orthogonalProjectionOnto x, N.orthogonalProjectionOnto x) := rfl
  have h12 : IsTwoRegularAt f xStar vStar ↔ (A + N.starProjection ∘L H).IsInvertible := by
    rw [isTwoRegularAt_iff]; change (A + Rᗮ.starProjection ∘L H).IsInvertible ↔ _; rw [hproj_eq]
  have h24 : (A + N.starProjection ∘L H).IsInvertible ↔
      (N.orthogonalProjectionOnto ∘L H ∘L N.subtypeL).IsInvertible := by
    let eR0 : (R × N) ≃L[ℝ] (R × N) := eR.symm.prodCongr (ContinuousLinearEquiv.refl ℝ N)
    let eΦR : (R × N) ≃L[ℝ] E := eR0.trans eΦ
    let M : (R × N) →L[ℝ] (R × N) :=
      (eΦ.symm : E →L[ℝ] R × N) ∘L (A + N.starProjection ∘L H) ∘L (eΦR : R × N →L[ℝ] E)
    have hM_eq : M.IsInvertible ↔ (A + N.starProjection ∘L H).IsInvertible :=
      ContinuousLinearMap.isInvertible_equiv_comp.trans ContinuousLinearMap.isInvertible_comp_equiv
    have hfst : ContinuousLinearMap.fst ℝ R N ∘L M = ContinuousLinearMap.fst ℝ R N := by
      refine ContinuousLinearMap.ext fun ⟨r, n⟩ ↦ Subtype.ext ?_
      have hAn : A (n : E) = 0 := LinearMap.mem_ker.mp n.2
      have hRop : A (eR.symm r : E) = (r : E) := by
        have h1 : (eR : R →L[ℝ] R) (eR.symm r) = r := eR.apply_symm_apply r
        rw [heR] at h1
        simpa [Submodule.coe_orthogonalProjectionOnto_apply] using congrArg Subtype.val h1
      simp only [M, eΦR, eR0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply, heΦ, heΦs,
        add_apply, map_add, hAn, Submodule.coe_add, Submodule.coe_zero,
        Submodule.coe_orthogonalProjectionOnto_apply, hRop,
        Submodule.starProjection_eq_self_iff.mpr r.2,
        hR_zero (N.starProjection_apply_mem _), map_zero, add_zero]
    have hsnd : ContinuousLinearMap.snd ℝ R N ∘L M ∘L ContinuousLinearMap.inr ℝ R N =
        N.orthogonalProjectionOnto ∘L H ∘L N.subtypeL := by
      refine ContinuousLinearMap.ext fun n ↦ Subtype.ext ?_
      have hAn : A (n : E) = 0 := LinearMap.mem_ker.mp n.2
      simp only [M, eΦR, eR0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply, map_zero,
        ContinuousLinearEquiv.refl_apply, heΦ, heΦs, Submodule.coe_zero, zero_add, add_apply, hAn,
        Submodule.coe_orthogonalProjectionOnto_apply, Submodule.subtypeL_apply]
      exact Submodule.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem _)
    rw [← hM_eq, ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hfst, hsnd]
  have h34 : (A + N.starProjection ∘L H ∘L N.starProjection).IsInvertible ↔
      (N.orthogonalProjectionOnto ∘L H ∘L N.subtypeL).IsInvertible := by
    let M : (R × N) →L[ℝ] (R × N) := (eΦ.symm : E →L[ℝ] R × N) ∘L
      (A + N.starProjection ∘L H ∘L N.starProjection) ∘L (eΦ : R × N →L[ℝ] E)
    have hM_eq : M.IsInvertible ↔ (A + N.starProjection ∘L H ∘L N.starProjection).IsInvertible :=
      ContinuousLinearMap.isInvertible_equiv_comp.trans ContinuousLinearMap.isInvertible_comp_equiv
    have hprod : M = Rop.prodMap (N.orthogonalProjectionOnto ∘L H ∘L N.subtypeL) := by
      refine ContinuousLinearMap.ext fun ⟨r, n⟩ ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · have hAn : A (n : E) = 0 := LinearMap.mem_ker.mp n.2
        change (M (r, n)).1.1 = (Rop r : E)
        simp only [M, Rop, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, heΦ,
          heΦs, add_apply, map_add, hAn, Prod.fst_add, Prod.fst_zero, Submodule.coe_add,
          Submodule.coe_zero, Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.subtypeL_apply, hR_zero (N.starProjection_apply_mem _), map_zero, add_zero]
      · have hNAr : N.starProjection (A (r : E)) = 0 := hN_zero (LinearMap.mem_range_self _ _)
        have hNAn : N.starProjection (A (n : E)) = 0 := hN_zero (LinearMap.mem_range_self _ _)
        change (M (r, n)).2.1 = ((N.orthogonalProjectionOnto ∘L H ∘L N.subtypeL) n : E)
        simp only [M, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, heΦ, heΦs,
          add_apply, map_add, Prod.snd_add, Prod.snd_zero, Submodule.coe_add, Submodule.coe_zero,
          Submodule.coe_orthogonalProjectionOnto_apply, Submodule.subtypeL_apply, hNAr, hNAn,
          hN_zero r.2, Submodule.starProjection_eq_self_iff.mpr n.2, map_zero, zero_add,
          Submodule.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem _)]
    rw [← hM_eq, hprod, ContinuousLinearMap.isInvertible_prodMap_iff]
    exact and_iff_right ⟨eR, heR⟩
  tfae_have 1 ↔ 2 := h12; tfae_have 2 ↔ 4 := h24; tfae_have 3 ↔ 4 := h34; tfae_finish

/-- Equivalence between `IsTwoRegularAt` and invertibility of `Df(x*) + P_N ∘ D²f(x*)(v*, ·)`
when `range Df(x*) = (ker Df(x*))ᗮ`. -/
theorem isTwoRegularAt_iff_isInvertible_add_starProjection_ker [CompleteSpace E] {f : E → E}
    {xStar vStar : E} (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection] :
    IsTwoRegularAt f xStar vStar ↔
      (fderiv ℝ f xStar +
        (fderiv ℝ f xStar).ker.starProjection ∘L fderiv ℝ (fderiv ℝ f) xStar vStar).IsInvertible :=
  (isTwoRegularAt_tfae hRN).out 1 2

/-- Equivalence between `IsTwoRegularAt` and invertibility of
`Df(x*) + P_N ∘ D²f(x*)(v*, P_N ·)` when `range Df(x*) = (ker Df(x*))ᗮ`. -/
theorem isTwoRegularAt_iff_isInvertible_add_starProjection_ker_comp [CompleteSpace E] {f : E → E}
    {xStar vStar : E} (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection] :
    IsTwoRegularAt f xStar vStar ↔
      (fderiv ℝ f xStar +
        (fderiv ℝ f xStar).ker.starProjection ∘L fderiv ℝ (fderiv ℝ f) xStar vStar ∘L
          (fderiv ℝ f xStar).ker.starProjection).IsInvertible :=
  (isTwoRegularAt_tfae hRN).out 1 3

/-- Equivalence between `IsTwoRegularAt` and invertibility of the null-space compression
`P_N ∘ D²f(x*)(v*, ·)|_N : N → N` when `range Df(x*) = (ker Df(x*))ᗮ`. -/
theorem isTwoRegularAt_iff_isInvertible_ker_compression [CompleteSpace E] {f : E → E}
    {xStar vStar : E} (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection] :
    IsTwoRegularAt f xStar vStar ↔
      ((fderiv ℝ f xStar).ker.orthogonalProjectionOnto ∘L fderiv ℝ (fderiv ℝ f) xStar vStar ∘L
        (fderiv ℝ f xStar).ker.subtypeL).IsInvertible :=
  (isTwoRegularAt_tfae hRN).out 1 4

/-- Directional deviation bound on `TwoRegularity.starlikeSector`. -/
theorem norm_sub_norm_smul_lt_of_mem_starlikeSector {xStar vStar : E} {ε δ : ℝ} {x : E}
    (hx : x ∈ starlikeSector xStar vStar ε δ) :
    ‖(x - xStar) - ‖x - xStar‖ • vStar‖ < δ * ‖x - xStar‖ := by
  have hpos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.1)
  have heq : (x - xStar) - ‖x - xStar‖ • vStar =
      ‖x - xStar‖ • (‖x - xStar‖⁻¹ • (x - xStar) - vStar) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_comm δ]
  exact mul_lt_mul_of_pos_left hx.2.2 hpos

/-- Orthogonal projection onto `Nᗮ` is `O(δ ‖x - x*‖)` on `starlikeSector` when `v* ∈ N`. -/
theorem norm_starProjection_orthogonal_lt_of_mem_starlikeSector {N : Submodule ℝ E}
    [N.HasOrthogonalProjection] {xStar vStar : E} {ε δ : ℝ} {x : E}
    (hv : vStar ∈ N) (hx : x ∈ starlikeSector xStar vStar ε δ) :
    ‖Nᗮ.starProjection (x - xStar)‖ < δ * ‖x - xStar‖ := by
  have hv0 : Nᗮ.starProjection (‖x - xStar‖ • vStar) = 0 := by
    rw [map_smul, Submodule.starProjection_orthogonal_apply_eq_zero hv, smul_zero]
  calc ‖Nᗮ.starProjection (x - xStar)‖
      = ‖Nᗮ.starProjection (x - xStar) - Nᗮ.starProjection (‖x - xStar‖ • vStar)‖ := by
          rw [hv0, sub_zero]
    _ = ‖Nᗮ.starProjection ((x - xStar) - ‖x - xStar‖ • vStar)‖ := by rw [← map_sub]
    _ ≤ ‖(x - xStar) - ‖x - xStar‖ • vStar‖ := Nᗮ.norm_starProjection_apply_le _
    _ < δ * ‖x - xStar‖ := norm_sub_norm_smul_lt_of_mem_starlikeSector hx

/-- Range projection bound on `starlikeSector` when `R = Nᗮ` and `v* ∈ N`. -/
theorem norm_starProjection_range_lt_of_mem_starlikeSector [CompleteSpace E] {f : E → E}
    {xStar vStar : E} {ε δ : ℝ} {x : E}
    (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    (hv : vStar ∈ (fderiv ℝ f xStar).ker) (hx : x ∈ starlikeSector xStar vStar ε δ) :
    ‖(fderiv ℝ f xStar).range.starProjection (x - xStar)‖ < δ * ‖x - xStar‖ := by
  have := hasOrthogonalProjection_ker (fderiv ℝ f xStar)
  simpa [hRN] using norm_starProjection_orthogonal_lt_of_mem_starlikeSector hv hx

/-- Lower bound on the null-space projection on `starlikeSector` when `v* ∈ N` has unit norm. -/
theorem one_sub_mul_norm_lt_norm_starProjection_of_mem_starlikeSector {N : Submodule ℝ E}
    [N.HasOrthogonalProjection] {xStar vStar : E} {ε δ : ℝ} {x : E}
    (hv : vStar ∈ N) (hv1 : ‖vStar‖ = 1) (hx : x ∈ starlikeSector xStar vStar ε δ) :
    (1 - δ) * ‖x - xStar‖ < ‖N.starProjection (x - xStar)‖ := by
  have hvN : N.starProjection (‖x - xStar‖ • vStar) = ‖x - xStar‖ • vStar :=
    Submodule.starProjection_eq_self_iff.mpr (N.smul_mem _ hv)
  have hnorm : ‖‖x - xStar‖ • vStar‖ = ‖x - xStar‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hv1, mul_one]
  have hsub : ‖‖x - xStar‖ • vStar - N.starProjection (x - xStar)‖ < δ * ‖x - xStar‖ := by
    calc ‖‖x - xStar‖ • vStar - N.starProjection (x - xStar)‖
        = ‖N.starProjection (‖x - xStar‖ • vStar) - N.starProjection (x - xStar)‖ := by rw [hvN]
      _ = ‖N.starProjection (‖x - xStar‖ • vStar - (x - xStar))‖ := by rw [← map_sub]
      _ ≤ ‖‖x - xStar‖ • vStar - (x - xStar)‖ := N.norm_starProjection_apply_le _
      _ = ‖(x - xStar) - ‖x - xStar‖ • vStar‖ := norm_sub_rev _ _
      _ < δ * ‖x - xStar‖ := norm_sub_norm_smul_lt_of_mem_starlikeSector hx
  have htri : ‖‖x - xStar‖ • vStar‖ ≤
      ‖‖x - xStar‖ • vStar - N.starProjection (x - xStar)‖ + ‖N.starProjection (x - xStar)‖ :=
    norm_le_norm_sub_add _ _
  rw [hnorm] at htri; linarith

end EquivalenceAndProjectionBounds

/-! ### 2. SVD orthogonal reduction and pNM equivariance -/

section SvdReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First Fréchet derivative under pre/post-composition by linear isometric equivalences. -/
theorem fderiv_comp_linearIsometryEquiv (U V : E ≃ₗᵢ[ℝ] E) (F : E → E) (x : E) :
    fderiv ℝ (fun z ↦ U.symm (F (V z))) x =
      (U.symm : E →L[ℝ] E) ∘L fderiv ℝ F (V x) ∘L (V : E →L[ℝ] E) := by
  by_cases hF : DifferentiableAt ℝ F (V x)
  · exact ((U.symm : E →L[ℝ] E).hasFDerivAt.comp x
      (hF.hasFDerivAt.comp x (V : E →L[ℝ] E).hasFDerivAt)).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun z ↦ U.symm (F (V z))) x := fun hd ↦ hF <| by
      have hd' : DifferentiableAt ℝ ((fun z ↦ U.symm (F (V z))) ∘ V.symm) (V x) :=
        DifferentiableAt.comp (V x) (by simpa [V.symm_apply_apply] using hd)
          (V.symm : E →L[ℝ] E).differentiableAt
      simpa [Function.comp_def, U.apply_symm_apply, V.apply_symm_apply] using
        (U : E →L[ℝ] E).differentiableAt.comp (V x) hd'
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hF]; simp

/-- Second Fréchet derivative transformation under `f x = U.symm (F (V x))`. -/
theorem fderiv_fderiv_comp_linearIsometryEquiv_apply (U V : E ≃ₗᵢ[ℝ] E) {F : E → E} {x : E}
    (hF : ContDiffAt ℝ 2 F (V x)) (v w : E) :
    fderiv ℝ (fderiv ℝ fun z ↦ U.symm (F (V z))) x v w =
      U.symm (fderiv ℝ (fderiv ℝ F) (V x) (V v) (V w)) := by
  let L₁ := ContinuousLinearMap.compL ℝ E E E (U.symm : E →L[ℝ] E)
  let L₂ := (ContinuousLinearMap.compL ℝ E E E).flip (V : E →L[ℝ] E)
  have hfd : fderiv ℝ (fun z ↦ U.symm (F (V z))) = fun z ↦ L₁ (L₂ (fderiv ℝ F (V z))) :=
    funext (fderiv_comp_linearIsometryEquiv U V F)
  have hd : HasFDerivAt (fun z ↦ L₁ (L₂ (fderiv ℝ F (V z))))
      ((L₁ ∘L L₂) ∘L (fderiv ℝ (fderiv ℝ F) (V x) ∘L (V : E →L[ℝ] E))) x :=
    (L₁ ∘L L₂).hasFDerivAt.comp x
      ((hF.hasFDerivAt_fderiv le_rfl).comp x (V : E →L[ℝ] E).hasFDerivAt)
  rw [hfd, hd.fderiv]; simp [L₁, L₂]

/-- Isometry invariance of $2$-regularity under `f x = U.symm (F (V x))`. -/
theorem isTwoRegularAt_comp_linearIsometryEquiv_iff (U V : E ≃ₗᵢ[ℝ] E)
    {F : E → E} {xStar vStar : E} (hF : ContDiffAt ℝ 2 F (V xStar))
    [(fderiv ℝ F (V xStar)).range.HasOrthogonalProjection]
    [(fderiv ℝ (fun z ↦ U.symm (F (V z))) xStar).range.HasOrthogonalProjection] :
    IsTwoRegularAt (fun z ↦ U.symm (F (V z))) xStar vStar ↔
      IsTwoRegularAt F (V xStar) (V vStar) := by
  let f : E → E := fun z ↦ U.symm (F (V z))
  have hf1 : fderiv ℝ f xStar = (U.symm : E →L[ℝ] E) ∘L fderiv ℝ F (V xStar) ∘L (V : E →L[ℝ] E) :=
    fderiv_comp_linearIsometryEquiv U V F xStar
  have hrange : (fderiv ℝ f xStar).range =
      ((fderiv ℝ F (V xStar)).range).map (U.symm : E →ₗ[ℝ] E) := by
    rw [hf1]; ext y
    simp only [ContinuousLinearMap.coe_comp, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨fderiv ℝ F (V xStar) (V x), ⟨V x, rfl⟩, hx⟩,
      fun ⟨z, ⟨w, hw⟩, hz⟩ ↦ ⟨V.symm w, by simp [hw, hz]⟩⟩
  have horth : (fderiv ℝ f xStar).rangeᗮ =
      ((fderiv ℝ F (V xStar)).rangeᗮ).map (U.symm : E →ₗ[ℝ] E) := by
    rw [hrange]; ext y
    simp only [Submodule.mem_orthogonal, Submodule.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact ⟨fun hy ↦ ⟨U y, fun z hz ↦ by simpa [← U.symm.inner_map_map z (U y)] using hy z hz,
      by simp⟩, fun ⟨w, hw, hw'⟩ z hz ↦ by rw [← hw']; simpa using hw z hz⟩
  have hproj (y : E) : (fderiv ℝ f xStar).rangeᗮ.starProjection (U.symm y) =
      U.symm ((fderiv ℝ F (V xStar)).rangeᗮ.starProjection y) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (horth ▸ Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem _ y)) fun w hw ↦ ?_
    rw [horth] at hw; obtain ⟨w₀, hw₀, rfl⟩ := hw
    change ⟪U.symm y - U.symm ((fderiv ℝ F (V xStar)).rangeᗮ.starProjection y), U.symm w₀⟫_ℝ = 0
    rw [← map_sub, LinearIsometryEquiv.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero y w₀ hw₀
  have hop : twoRegularOp f xStar vStar =
      (U.symm : E →L[ℝ] E) ∘L twoRegularOp F (V xStar) (V vStar) ∘L (V : E →L[ℝ] E) := by
    ext u
    simp only [twoRegularOp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [show fderiv ℝ f xStar u = U.symm (fderiv ℝ F (V xStar) (V u)) by rw [hf1]; simp,
      fderiv_fderiv_comp_linearIsometryEquiv_apply U V hF vStar u, hproj, map_add]
  rw [isTwoRegularAt_iff, ← twoRegularOp_def, hop,
    ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]
  rfl

/-- Isometry invariance of `TwoRegularity.starlikeSector` under `V : E ≃ₗᵢ[ℝ] E`. -/
theorem mem_starlikeSector_linearIsometryEquiv_iff (V : E ≃ₗᵢ[ℝ] E)
    {xStar vStar : E} {ε δ : ℝ} {x : E} :
    x ∈ starlikeSector xStar vStar ε δ ↔ V x ∈ starlikeSector (V xStar) (V vStar) ε δ := by
  simp only [mem_starlikeSector_iff, ne_eq, V.injective.eq_iff]
  have hsub : ‖V x - V xStar‖ = ‖x - xStar‖ := by rw [← map_sub, V.norm_map]
  have hang : ‖‖V x - V xStar‖⁻¹ • (V x - V xStar) - V vStar‖ =
      ‖‖x - xStar‖⁻¹ • (x - xStar) - vStar‖ := by
    rw [hsub, ← map_sub, ← map_smul, ← map_sub, V.norm_map]
  rw [hang, hsub]

/-- Equivariance of the perturbed Newton step under `f x = U.symm (F (V x))`. -/
theorem pnmStep_comp_linearIsometryEquiv (U V : E ≃ₗᵢ[ℝ] E) (F : E → E)
    (Ω : E →L[ℝ] E) (ω x : E) :
    V (pnmStep (fun z ↦ U.symm (F (V z))) Ω ω x) =
      pnmStep F ((U : E →L[ℝ] E) ∘L Ω ∘L (V.symm : E →L[ℝ] E)) (U ω) (V x) := by
  have h1 : fderiv ℝ (fun z ↦ U.symm (F (V z))) x + Ω =
      (U.symm : E →L[ℝ] E) ∘L
        (fderiv ℝ F (V x) + (U : E →L[ℝ] E) ∘L Ω ∘L (V.symm : E →L[ℝ] E)) ∘L (V : E →L[ℝ] E) := by
    rw [fderiv_comp_linearIsometryEquiv]; ext u; simp
  rw [pnmStep_def, pnmStep_def, h1, ContinuousLinearMap.inverse_equiv_comp,
    ContinuousLinearMap.inverse_comp_equiv]
  simp [map_sub]

/-- **SVD orthogonal reduction and pNM equivariance**. -/
theorem exists_svd_orthogonal_reduction [FiniteDimensional ℝ E] (F : E → E) (yStar : E) :
    ∃ U V : E ≃ₗᵢ[ℝ] E,
      let f : E → E := fun x ↦ U.symm (F (V x))
      let xStar : E := V.symm yStar
      let e := stdOrthonormalBasis ℝ E
      (fderiv ℝ f xStar : E →ₗ[ℝ] E) =
        Matrix.toLin e.toBasis e.toBasis
          (Matrix.diagonal fun i ↦ (fderiv ℝ F yStar : E →ₗ[ℝ] E).singularValues i) ∧
      (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ ∧
      f xStar = U.symm (F yStar) ∧
      (∀ vStar, V vStar ∈ (fderiv ℝ F yStar).ker ↔ vStar ∈ (fderiv ℝ f xStar).ker) ∧
      (∀ vStar, ContDiffAt ℝ 2 F yStar →
        (IsTwoRegularAt F yStar (V vStar) ↔ IsTwoRegularAt f xStar vStar)) ∧
      (∀ vStar ε δ x, x ∈ starlikeSector xStar vStar ε δ ↔
        V x ∈ starlikeSector yStar (V vStar) ε δ) ∧
      (∀ (xSeq : ℕ → E) (ΩSeq : ℕ → E →L[ℝ] E) (ωSeq : ℕ → E),
        (∀ k, xSeq (k + 1) = xSeq k + pnmStep f (ΩSeq k) (ωSeq k) (xSeq k)) →
        ∀ k, V (xSeq (k + 1)) = V (xSeq k) +
          pnmStep F ((U : E →L[ℝ] E) ∘L ΩSeq k ∘L (V.symm : E →L[ℝ] E))
            (U (ωSeq k)) (V (xSeq k))) := by
  let e := stdOrthonormalBasis ℝ E; let A : E →ₗ[ℝ] E := fderiv ℝ F yStar
  obtain ⟨U, V₀, hA⟩ := A.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp e
  let V : E ≃ₗᵢ[ℝ] E := V₀.symm
  have hV : V (V.symm yStar) = yStar := V.apply_symm_apply yStar
  let D : E →ₗ[ℝ] E := Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal fun i ↦ A.singularValues i)
  have hfd : (fderiv ℝ (fun x ↦ U.symm (F (V x))) (V.symm yStar) : E →ₗ[ℝ] E) = D := by
    have hfd0 : (fderiv ℝ (fun x ↦ U.symm (F (V x))) (V.symm yStar) : E →ₗ[ℝ] E) =
        (U.symm : E →ₗ[ℝ] E) ∘ₗ A ∘ₗ (V : E →ₗ[ℝ] E) := by
      ext u; simpa [hV, A] using DFunLike.congr_fun
        (fderiv_comp_linearIsometryEquiv U V F (V.symm yStar)) u
    rw [hfd0, hA]; ext u; simp [D, V]
  have hDadj : D.adjoint = D := by
    dsimp [D]; rw [← Matrix.toLin_conjTranspose e e, Matrix.diagonal_conjTranspose]; rfl
  refine ⟨U, V, hfd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (fderiv ℝ (fun x ↦ U.symm (F (V x))) (V.symm yStar) : E →ₗ[ℝ] E).range =
      (fderiv ℝ (fun x ↦ U.symm (F (V x))) (V.symm yStar) : E →ₗ[ℝ] E).kerᗮ
    rw [hfd]; nth_rw 1 [← hDadj]; rw [← LinearMap.orthogonal_ker]
  · simp [V]
  · intro vStar; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [fderiv_comp_linearIsometryEquiv, hV]; simp
  · intro vStar hF
    have h1 := isTwoRegularAt_comp_linearIsometryEquiv_iff U V (xStar := V.symm yStar)
      (vStar := vStar) (by simpa [hV] using hF)
    simpa [hV] using h1.symm
  · intro vStar ε δ x
    simpa [hV] using mem_starlikeSector_linearIsometryEquiv_iff V
      (xStar := V.symm yStar) (vStar := vStar) (ε := ε) (δ := δ) (x := x)
  · intro xSeq ΩSeq ωSeq hrec k; rw [hrec k, map_add, pnmStep_comp_linearIsometryEquiv]

end SvdReduction

end TwoRegularity

end
