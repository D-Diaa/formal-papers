/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HodgeCompactness

import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Algebra
import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Elliptic Regularity for Weak Solutions of the Hodge Laplacian

This module establishes the second elliptic-PDE pillar for the Hodge theorem on a compact oriented
boundaryless Riemannian manifold `(M, g, o)` of positive dimension `m = k + l`:

1. Any weak `L²` solution `u : HodgeL2 o hkl` of `Δ u = f` with smooth right-hand side `f`
   satisfies the localized distributional equation `Op_0(c.localSymbol hkl) (localizeH u) =
   weightSchwartz c hkl f` in `H^{-2}`.
2. The `H^0` commutator identity and locality property for `Op_0(c.localSymbol hkl)` and
   `Op_0(c.commSymbol hkl η)` drive an inductive elliptic Sobolev regularity bootstrap via
   `ClassicalSymbol.exists_inclusion_eq_smulLeftCLM_of_quantizeSobolev_eq`.
3. Sobolev embedding (`TemperedDistribution.MemSobolev.exists_contDiff_ae_eq`) yields a globally
   `C^∞` representative for each localized chart piece, and summing over a finite `HodgeCover`
   produces a smooth form `α : SmoothForm I M ℝ k` with `toH o hkl α = u` and `Δ α = f`
   (`exists_smoothForm_of_weak_laplacian`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module PaperLib Set
open scoped ContDiff Manifold InnerProductSpace Topology ENNReal SchwartzMap
  BesselPotentialSpace Real

namespace TauCeti

/-! ### Section 1: Bessel-potential algebra and distributional PDE in `H^{-2}` -/

section DistributionalPDE

variable {m k : ℕ}

private theorem besselPotential_inclusion_injective {r s : ℝ} (h : r ≤ s) :
    Function.Injective (BesselPotentialSpace.inclusion
      (E := CoordinateSpace m) (G := FormFiber m k) (p := 2) h) := by
  intro u v huv
  apply BesselPotentialSpace.ext
  rw [← BesselPotentialSpace.toDistr_inclusion h u, ← BesselPotentialSpace.toDistr_inclusion h v,
    huv]

private theorem inclusion_smulLeftCLM {r s : ℝ} (h : r ≤ s) (φ : 𝓢(CoordinateSpace m, ℂ))
    (u : H^{s}(CoordinateSpace m, FormFiber m k)) :
    BesselPotentialSpace.inclusion h (BesselPotentialSpace.smulLeftCLM s φ u) =
      BesselPotentialSpace.smulLeftCLM r φ (BesselPotentialSpace.inclusion h u) := by
  apply BesselPotentialSpace.ext
  simp [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_smulLeftCLM]

private theorem smulLeftCLM_smulLeftCLM_of_eq_one (s : ℝ)
    (φ ψ : 𝓢(CoordinateSpace m, ℂ)) (h : ∀ y, φ y ≠ 0 → ψ y = 1)
    (u : H^{s}(CoordinateSpace m, FormFiber m k)) :
    BesselPotentialSpace.smulLeftCLM s φ (BesselPotentialSpace.smulLeftCLM s ψ u) =
      BesselPotentialSpace.smulLeftCLM s φ u := by
  apply BesselPotentialSpace.ext
  refine DFunLike.ext _ _ fun ζ ↦ ?_
  simp only [BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply]
  congr 1
  apply SchwartzMap.ext
  intro y
  rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul, smul_eq_mul]
  by_cases hφ : φ y = 0
  · simp [hφ]
  · simp [h y hφ]

private theorem bumpToComplexSchwartz_eq {x₀ : CoordinateSpace m} (b : ContDiffBump x₀) :
    bumpToComplexSchwartz b = realToComplexSchwartz b b.contDiff b.hasCompactSupport := by
  apply SchwartzMap.ext
  intro y
  simp

private theorem toDistr_zero_eq_toLp (u : H^{0}(CoordinateSpace m, FormFiber m k)) :
    u.toDistr = (u.toLp : TemperedDistribution (CoordinateSpace m) (FormFiber m k)) := by
  have h := u.bessel_toDistr_eq_toLp
  simpa only [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] using h

/-- Coordinate-vector Schwartz function `y ↦ ψ y • single s 1`. -/
private def singleSchwartz (s : FormIdx m k) (ψ : 𝓢(CoordinateSpace m, ℂ)) :
    𝓢(CoordinateSpace m, FormFiber m k) :=
  SchwartzMap.postcompCLM
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (EuclideanSpace.single s (1 : ℂ)))
    ψ

private theorem singleSchwartz_apply (s : FormIdx m k) (ψ : 𝓢(CoordinateSpace m, ℂ))
    (y : CoordinateSpace m) (t : FormIdx m k) :
    singleSchwartz s ψ y t = if t = s then ψ y else 0 := by
  simp only [singleSchwartz, SchwartzMap.postcompCLM_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs <;> simp

/-- If `v₀ ∈ H^0` admits lifts to `H^j` for every `j : ℕ`, then `v₀.toLp` agrees almost everywhere
with a globally `C^∞` function `g : CoordinateSpace m → FormFiber m k`. -/
private theorem exists_smooth_rep_of_sobolev_lifts
    (v₀ : H^{0}(CoordinateSpace m, FormFiber m k))
    (hlift : ∀ j : ℕ, ∃ w : H^{(j : ℝ)}(CoordinateSpace m, FormFiber m k),
      BesselPotentialSpace.inclusion (Nat.cast_nonneg j) w = v₀) :
    ∃ g : CoordinateSpace m → FormFiber m k,
      ContDiff ℝ ∞ g ∧ (v₀.toLp : CoordinateSpace m → FormFiber m k) =ᵐ[volume] g := by
  have hCN : ∀ N : ℕ, ∃ g : CoordinateSpace m → FormFiber m k,
      ContDiff ℝ N g ∧ (v₀.toLp : CoordinateSpace m → FormFiber m k) =ᵐ[volume] g := by
    intro N
    obtain ⟨w, hw⟩ := hlift (m + N + 1)
    have hmem : TemperedDistribution.MemSobolev ((m + N + 1 : ℕ) : ℝ) 2
        (v₀.toLp : TemperedDistribution (CoordinateSpace m) (FormFiber m k)) := by
      have hd : (v₀.toLp : TemperedDistribution (CoordinateSpace m) (FormFiber m k)) =
          w.toDistr := by
        rw [← toDistr_zero_eq_toLp v₀, ← hw, BesselPotentialSpace.toDistr_inclusion]
      rw [hd]
      exact w.memSobolev_toDistr
    have hs : Module.finrank ℝ (CoordinateSpace m) + 2 * N < 2 * ((m + N + 1 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      push_cast
      linarith
    exact hmem.exists_contDiff_ae_eq hs
  obtain ⟨g, hg0, hgae⟩ := hCN 0
  refine ⟨g, contDiff_infty.2 fun N ↦ ?_, hgae⟩
  obtain ⟨gN, hgN, hgNae⟩ := hCN N
  have heq_ae : g =ᵐ[volume] gN := hgae.symm.trans hgNae
  have heq : g = gN := (hg0.continuous.ae_eq_iff_eq volume hgN.continuous).1 heq_ae
  rw [heq]
  exact hgN

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {l : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- Pairing `weightSchwartz c hkl η` as an `H^{0-2}` distribution against `ψ` at coordinate `s`
recovers the complexified `hodgeInner` against `testForm c` on `singleSchwartz s ψ`. -/
private theorem toDistr_weightSchwartz_apply [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m) (η : SmoothForm I M ℝ k)
    (ψ : 𝓢(CoordinateSpace m, ℂ)) (s : FormIdx m k) :
    ((SchwartzMap.toBesselPotentialSpaceCLM (0 - 2) 2 (weightSchwartz c hkl η)).toDistr ψ) s =
      (hodgeInner o η (testForm c (fiberRe m k) (singleSchwartz s ψ)) : ℂ) +
        Complex.I * (hodgeInner o η (testForm c (fiberIm m k) (singleSchwartz s ψ)) : ℂ) := by
  let w := weightSchwartz c hkl η
  let v := singleSchwartz s ψ
  rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  have hint : Integrable (fun y ↦ ψ y • w y) := by
    have hEq' : (fun y ↦ ψ y • w y) =
        ⇑(SchwartzMap.smulLeftCLM (FormFiber m k) (ψ : CoordinateSpace m → ℂ) w) := by
      funext y
      exact (SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth w y).symm
    rw [hEq']
    exact (SchwartzMap.smulLeftCLM (FormFiber m k) (ψ : CoordinateSpace m → ℂ) w).integrable
  change (EuclideanSpace.proj s) (∫ y, ψ y • w y) = _
  rw [← (EuclideanSpace.proj s).integral_comp_comm hint]
  have hre_int : Integrable (fun y ↦ ∑ t : FormIdx m k, (w y t).re * fiberRe m k (v y) t) := by
    have hcont : Continuous (fun y ↦ ∑ t : FormIdx m k, (w y t).re * fiberRe m k (v y) t) := by
      fun_prop
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall c.center (7 * c.R / 16)) fun y hy ↦ ?_)
    by_contra hnot
    apply hy
    have hb0 : bumpLoc c y = 0 := by
      by_contra hne
      have : y ∈ tsupport (bumpLoc c) := subset_tsupport _ hne
      rw [(bumpLoc c).tsupport_eq, bumpLoc_rOut] at this
      exact hnot this
    simp [w, weightSchwartz_apply, hb0]
  have him_int : Integrable (fun y ↦ ∑ t : FormIdx m k, (w y t).re * fiberIm m k (v y) t) := by
    have hcont : Continuous (fun y ↦ ∑ t : FormIdx m k, (w y t).re * fiberIm m k (v y) t) := by
      fun_prop
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall c.center (7 * c.R / 16)) fun y hy ↦ ?_)
    by_contra hnot
    apply hy
    have hb0 : bumpLoc c y = 0 := by
      by_contra hne
      have : y ∈ tsupport (bumpLoc c) := subset_tsupport _ hne
      rw [(bumpLoc c).tsupport_eq, bumpLoc_rOut] at this
      exact hnot this
    simp [w, weightSchwartz_apply, hb0]
  have hEq : (fun y ↦ (EuclideanSpace.proj s) (ψ y • w y)) =
      fun y ↦ Complex.ofRealCLM (∑ t : FormIdx m k, (w y t).re * fiberRe m k (v y) t) +
        Complex.I * Complex.ofRealCLM (∑ t : FormIdx m k, (w y t).re * fiberIm m k (v y) t) := by
    funext y
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum : ∑ t : FormIdx m k,
          (((w y t).re : ℂ) * (fiberRe m k (v y) t : ℂ) +
            Complex.I * (((w y t).re : ℂ) * (fiberIm m k (v y) t : ℂ))) =
        ∑ t : FormIdx m k, w y t * v y t := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hw_im : (w y t).im = 0 := by simp [w, weightSchwartz_apply, realToFiber_apply]
      apply Complex.ext <;> simp [hw_im, fiberRe_apply, fiberIm_apply]
    rw [hsum]
    have hsingle : ∑ t : FormIdx m k, w y t * v y t = ψ y * w y s := by
      have hterm : ∀ t : FormIdx m k, w y t * v y t = if t = s then ψ y * w y s else 0 := fun t ↦ by
        rw [singleSchwartz_apply]
        split_ifs with hts
        · subst hts; ring
        · simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsingle]
    simp
  rw [hEq, integral_add (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm hre_int,
    Complex.ofRealCLM.integral_comp_comm him_int]
  simp only [Complex.ofRealCLM_apply]
  rw [integral_weightSchwartz_dot_eq_hodgeInner c hkl η (fiberRe m k) v,
    integral_weightSchwartz_dot_eq_hodgeInner c hkl η (fiberIm m k) v]

/-- Weak solutions of `Δ u = f` satisfy the localized chart equation
`Op_0(c.localSymbol hkl) (localizeH c bumpBlend u) = toBessel (-2) 2 (weightSchwartz c hkl f)`. -/
private theorem quantizeSobolev_localSymbol_localizeH_eq
    [BoundarylessManifold I M] [CompactSpace M] [NeZero m] [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m) (u : HodgeL2 o hkl) (f : SmoothForm I M ℝ k)
    (hweak : ∀ φ : SmoothForm I M ℝ k,
      ⟪u, toH o hkl (SmoothForm.hodgeLaplacian o hkl φ)⟫_ℝ = ⟪toH o hkl f, toH o hkl φ⟫_ℝ) :
    (c.localSymbol hkl).toSymbol.quantizeSobolev (c.hasCompactSpatialSupport_localSymbol hkl) 0
        (localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
          (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) u) =
      SchwartzMap.toBesselPotentialSpaceCLM (0 - 2) 2 (weightSchwartz c hkl f) := by
  apply BesselPotentialSpace.ext
  refine DFunLike.ext _ _ fun ψ ↦ ?_
  have hcont_eval : Continuous
      (fun w : H^{0 - 2}(CoordinateSpace m, FormFiber m k) ↦ w.toDistr ψ) := by
    have hEq : (fun w : H^{0 - 2}(CoordinateSpace m, FormFiber m k) ↦ w.toDistr ψ) =
        (((ContinuousLinearMap.lsmul ℂ ℂ).flip.besselPotentialPairing (0 - 2) 2 2).flip
          (SchwartzMap.toBesselPotentialSpaceCLM (-(0 - 2)) 2 ψ)) := by
      funext w
      exact BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing 2 w ψ
    rw [hEq]
    exact ContinuousLinearMap.continuous _
  have hcoord : ∀ s : FormIdx m k,
      (((c.localSymbol hkl).toSymbol.quantizeSobolev (c.hasCompactSpatialSupport_localSymbol hkl) 0
          (localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
            (by linarith [c.hR_pos])
            (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) u)).toDistr
          ψ) s =
        (⟪u, toH o hkl (SmoothForm.hodgeLaplacian o hkl
            (testForm c (fiberRe m k) (singleSchwartz s ψ)))⟫_ℝ : ℂ) +
        Complex.I * (⟪u, toH o hkl (SmoothForm.hodgeLaplacian o hkl
            (testForm c (fiberIm m k) (singleSchwartz s ψ)))⟫_ℝ : ℂ) := by
    intro s
    have hcont_lhs : Continuous (fun v : HodgeL2 o hkl ↦
        (((c.localSymbol hkl).toSymbol.quantizeSobolev
            (c.hasCompactSpatialSupport_localSymbol hkl) 0
            (localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
              (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) v)
          ).toDistr ψ) s) :=
      ((EuclideanSpace.proj s).continuous.comp
        (hcont_eval.comp (((c.localSymbol hkl).toSymbol.quantizeSobolev
          (c.hasCompactSpatialSupport_localSymbol hkl) 0).continuous.comp
          (localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
            (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut])
          ).continuous)))
    have hcont_rhs : Continuous (fun v : HodgeL2 o hkl ↦
        (⟪v, toH o hkl (SmoothForm.hodgeLaplacian o hkl
            (testForm c (fiberRe m k) (singleSchwartz s ψ)))⟫_ℝ : ℂ) +
        Complex.I * (⟪v, toH o hkl (SmoothForm.hodgeLaplacian o hkl
            (testForm c (fiberIm m k) (singleSchwartz s ψ)))⟫_ℝ : ℂ)) := by
      fun_prop
    refine (denseRange_toH o hkl).induction_on u (isClosed_eq hcont_lhs hcont_rhs) fun φ ↦ ?_
    rw [localizeH_toH, quantizeSobolev_localSymbol_coordSchwartz c hkl 0 φ,
      toDistr_weightSchwartz_apply c hkl _ ψ s, inner_toH, inner_toH,
      hodgeInner_hodgeLaplacian_comm o hkl φ, hodgeInner_hodgeLaplacian_comm o hkl φ]
  ext s
  rw [hcoord s, hweak, hweak, inner_toH, inner_toH, toDistr_weightSchwartz_apply c hkl f ψ s]

end DistributionalPDE

/-! ### Section 2: Commutator identity, locality, and inductive elliptic Sobolev bootstrap -/

section SobolevBootstrap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- Commutator identity at Sobolev order `0`:
`Op_0(localSymbol) (η u) = η Op_0(localSymbol) u + I_{-2,-1}(Op_0(commSymbol η) u)`. -/
private theorem quantizeSobolev_localSymbol_smulLeftCLM_zero
    (c : HodgeChart I o) (hkl : k + l = m)
    (η : CoordinateSpace m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (w : H^{0}(CoordinateSpace m, FormFiber m k)) :
    (c.localSymbol hkl).toSymbol.quantizeSobolev (c.hasCompactSpatialSupport_localSymbol hkl) 0
        (BesselPotentialSpace.smulLeftCLM 0 (realToComplexSchwartz η hη hηs) w) =
      BesselPotentialSpace.smulLeftCLM (0 - 2) (realToComplexSchwartz η hη hηs)
        ((c.localSymbol hkl).toSymbol.quantizeSobolev
          (c.hasCompactSpatialSupport_localSymbol hkl) 0 w) +
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) - 2 ≤ 0 - 1)
        ((c.commSymbol hkl η hη).toSymbol.quantizeSobolev
          (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0 w) := by
  let ηC := realToComplexSchwartz η hη hηs
  let ηR : 𝓢(CoordinateSpace m, ℝ) := hηs.toSchwartzMap hη
  let T₁ : H^{0}(CoordinateSpace m, FormFiber m k) →L[ℂ]
      H^{0 - 2}(CoordinateSpace m, FormFiber m k) :=
    ((c.localSymbol hkl).toSymbol.quantizeSobolev (c.hasCompactSpatialSupport_localSymbol hkl) 0
      ).comp (BesselPotentialSpace.smulLeftCLM 0 ηC)
  let T₂ : H^{0}(CoordinateSpace m, FormFiber m k) →L[ℂ]
      H^{0 - 2}(CoordinateSpace m, FormFiber m k) :=
    (BesselPotentialSpace.smulLeftCLM (0 - 2) ηC).comp
      ((c.localSymbol hkl).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_localSymbol hkl) 0) +
    (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) - 2 ≤ 0 - 1)).comp
      ((c.commSymbol hkl η hη).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0)
  suffices hT : T₁ = T₂ from DFunLike.congr_fun hT w
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  apply BesselPotentialSpace.ext
  refine DFunLike.ext _ _ fun φ ↦ ?_
  simp only [T₁, T₂, add_apply, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_inclusion,
    BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply,
    smulLeftCLM_toBesselPotentialSpaceCLM,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  have hsm_eq : SchwartzMap.smulLeftCLM (FormFiber m k) (ηC : CoordinateSpace m → ℂ) u =
      SchwartzMap.smulLeftCLM (FormFiber m k) (ηR : CoordinateSpace m → ℝ) u := by
    apply SchwartzMap.ext
    intro x
    rw [SchwartzMap.smulLeftCLM_apply_apply ηC.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply ηR.hasTemperateGrowth]
    simp [ηC, ηR]
  have hint1 : Integrable (fun x ↦
      (SchwartzMap.smulLeftCLM ℂ (ηC : CoordinateSpace m → ℂ) φ) x •
        quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient u x) := by
    have hcont : Continuous (fun x ↦
        (SchwartzMap.smulLeftCLM ℂ (ηC : CoordinateSpace m → ℂ) φ) x •
          quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient u x) :=
      (SchwartzMap.smulLeftCLM ℂ (ηC : CoordinateSpace m → ℂ) φ).continuous.fun_smul
        (c.continuous_quantizeSchwartzValue_localSymbol hkl u)
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηs.isCompact fun x hx ↦ ?_)
    by_contra hnot
    apply hx
    dsimp only
    have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hnot
    rw [SchwartzMap.smulLeftCLM_apply_apply ηC.hasTemperateGrowth]
    simp [ηC, h0]
  have hint2 : Integrable (fun x ↦
      φ x • quantizeSchwartzValue (c.commSymbol hkl η hη).toSymbol.coefficient u x) := by
    have hcont : Continuous (fun x ↦
        φ x • quantizeSchwartzValue (c.commSymbol hkl η hη).toSymbol.coefficient u x) :=
      φ.continuous.fun_smul (c.continuous_quantizeSchwartzValue_commSymbol hkl η hη hηs u)
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηs.isCompact fun x hx ↦ ?_)
    by_contra hnot
    apply hx
    dsimp only
    rw [c.quantizeSchwartzValue_commSymbol_eq_zero_of_notMem_tsupport hkl η hη hηs u hnot,
      smul_zero]
  rw [hsm_eq, ← integral_add hint1 hint2]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [c.quantizeSchwartzValue_localSymbol_smul_real hkl η hη hηs u x, smul_add,
    SchwartzMap.smulLeftCLM_apply_apply ηC.hasTemperateGrowth]
  simp only [ηC, realToComplexSchwartz_apply, smul_eq_mul, mul_smul,
    ← Complex.coe_algebraMap, algebraMap_smul, smul_comm (φ x) (η x)]

/-- Locality of `Op_0(commSymbol η)`: multiplying `w ∈ H^0` by a cutoff `ψ` equal to `1` on a
neighborhood of `tsupport η` does not change `Op_0(commSymbol η) w`. -/
private theorem quantizeSobolev_commSymbol_smulLeftCLM_zero
    (c : HodgeChart I o) (hkl : k + l = m)
    (η ψ : CoordinateSpace m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ)
    (h1 : ∀ x ∈ tsupport η, ∀ᶠ y in 𝓝 x, ψ y = 1)
    (w : H^{0}(CoordinateSpace m, FormFiber m k)) :
    (c.commSymbol hkl η hη).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0
        (BesselPotentialSpace.smulLeftCLM 0 (realToComplexSchwartz ψ hψ hψs) w) =
      (c.commSymbol hkl η hη).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0 w := by
  let ψC := realToComplexSchwartz ψ hψ hψs
  let T₁ : H^{0}(CoordinateSpace m, FormFiber m k) →L[ℂ]
      H^{0 - 1}(CoordinateSpace m, FormFiber m k) :=
    ((c.commSymbol hkl η hη).toSymbol.quantizeSobolev
      (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0).comp
      (BesselPotentialSpace.smulLeftCLM 0 ψC)
  let T₂ : H^{0}(CoordinateSpace m, FormFiber m k) →L[ℂ]
      H^{0 - 1}(CoordinateSpace m, FormFiber m k) :=
    (c.commSymbol hkl η hη).toSymbol.quantizeSobolev
      (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0
  suffices hT : T₁ = T₂ from DFunLike.congr_fun hT w
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  apply BesselPotentialSpace.ext
  refine DFunLike.ext _ _ fun φ ↦ ?_
  simp only [T₁, T₂, ContinuousLinearMap.comp_apply, smulLeftCLM_toBesselPotentialSpaceCLM,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  by_cases hx : x ∈ tsupport η
  · refine c.quantizeSchwartzValue_commSymbol_congr_nhds hkl η hη hηs _ u ?_
    filter_upwards [h1 x hx] with y hy
    rw [SchwartzMap.smulLeftCLM_apply_apply ψC.hasTemperateGrowth]
    simp [ψC, hy]
  · rw [c.quantizeSchwartzValue_commSymbol_eq_zero_of_notMem_tsupport hkl η hη hηs _ hx,
      c.quantizeSchwartzValue_commSymbol_eq_zero_of_notMem_tsupport hkl η hη hηs u hx]

/-- **Inductive Sobolev regularity bootstrap**: if `u₀ ∈ H^0` solves `Op_0(localSymbol) u₀ = g_rhs`
with Schwartz right-hand side `g_rhs`, then for every `j : ℕ` and every bump `χ` supported inside
`ball c.center (3*c.R/8)`, `χ • u₀` lifts to `H^j`. -/
private theorem exists_sobolev_lift_smulLeftCLM
    (c : HodgeChart I o) (hkl : k + l = m) (hm : m ≠ 0)
    (u₀ : H^{0}(CoordinateSpace m, FormFiber m k))
    (g_rhs : 𝓢(CoordinateSpace m, FormFiber m k))
    (hPDE : (c.localSymbol hkl).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_localSymbol hkl) 0 u₀ =
      SchwartzMap.toBesselPotentialSpaceCLM (0 - 2) 2 g_rhs) :
    ∀ (j : ℕ) (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ < 3 * c.R / 8 →
      ∀ (χ : ContDiffBump c.center), χ.rIn = r₁ → χ.rOut = r₂ →
        ∃ w : H^{(j : ℝ)}(CoordinateSpace m, FormFiber m k),
          BesselPotentialSpace.inclusion (Nat.cast_nonneg j) w =
            BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz χ) u₀ := by
  intro j
  induction j with
  | zero =>
    intro r₁ r₂ _ _ _ χ _ _
    refine ⟨BesselPotentialSpace.inclusion (by simp : ((0 : ℕ) : ℝ) ≤ 0)
      (BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz χ) u₀), ?_⟩
    apply BesselPotentialSpace.ext
    simp
  | succ j ih =>
    intro r₁ r₂ hr₁ hr₁₂ hr₂ χ hχIn hχOut
    let δ : ℝ := (3 * c.R / 8 - r₂) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let η : ContDiffBump c.center :=
      { rIn := r₂
        rOut := r₂ + δ
        rIn_pos := by linarith
        rIn_lt_rOut := by linarith }
    let ψ : ContDiffBump c.center :=
      { rIn := r₂ + 2 * δ
        rOut := r₂ + 5 * δ / 2
        rIn_pos := by linarith
        rIn_lt_rOut := by linarith }
    obtain ⟨w_j, hw_j⟩ := ih (r₂ + 2 * δ) (r₂ + 5 * δ / 2) (by linarith) (by linarith)
      (by dsimp only [δ]; linarith) ψ rfl rfl
    let ηC := bumpToComplexSchwartz η
    let ψC := bumpToComplexSchwartz ψ
    let χC := bumpToComplexSchwartz χ
    let v_j : H^{(j : ℝ)}(CoordinateSpace m, FormFiber m k) :=
      BesselPotentialSpace.smulLeftCLM (j : ℝ) ηC w_j
    have hv_j0 : BesselPotentialSpace.inclusion (Nat.cast_nonneg j) v_j =
        BesselPotentialSpace.smulLeftCLM 0 ηC u₀ := by
      rw [inclusion_smulLeftCLM, hw_j]
      refine smulLeftCLM_smulLeftCLM_of_eq_one 0 ηC ψC (fun y hy ↦ ?_) u₀
      have hmem : y ∈ Metric.closedBall c.center (r₂ + δ) := by
        have hsup : y ∈ tsupport (ηC : CoordinateSpace m → ℂ) := subset_tsupport _ hy
        exact tsupport_bumpToComplexSchwartz_subset η hsup
      have hψ1 : ψ y = 1 :=
        ψ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (by linarith) hmem)
      simp [ψC, hψ1]
    have hcomm_loc : (c.commSymbol hkl η η.contDiff).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl η.contDiff η.hasCompactSupport) 0 u₀ =
      (c.commSymbol hkl η η.contDiff).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl η.contDiff η.hasCompactSupport) 0
        (BesselPotentialSpace.smulLeftCLM 0 ψC u₀) := by
      dsimp only [ψC]
      rw [bumpToComplexSchwartz_eq]
      symm
      refine quantizeSobolev_commSymbol_smulLeftCLM_zero c hkl η ψ η.contDiff η.hasCompactSupport
        ψ.contDiff ψ.hasCompactSupport (fun x hx ↦ ?_) u₀
      rw [η.tsupport_eq] at hx
      have hx_ball : x ∈ Metric.ball c.center (r₂ + 2 * δ) :=
        Metric.closedBall_subset_ball (by linarith) hx
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
      exact ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    let f_j : H^{((j + 1 : ℕ) : ℝ) - 2}(CoordinateSpace m, FormFiber m k) :=
      SchwartzMap.toBesselPotentialSpaceCLM (((j + 1 : ℕ) : ℝ) - 2) 2
          (SchwartzMap.smulLeftCLM (FormFiber m k) (ηC : CoordinateSpace m → ℂ) g_rhs) +
        BesselPotentialSpace.inclusion (by push_cast; linarith :
            ((j + 1 : ℕ) : ℝ) - 2 ≤ (j : ℝ) - 1)
          ((c.commSymbol hkl η η.contDiff).toSymbol.quantizeSobolev
            (c.hasCompactSpatialSupport_commSymbol hkl η.contDiff η.hasCompactSupport) (j : ℝ) w_j)
    have hOp_eq : (c.localSymbol hkl).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_localSymbol hkl) (j : ℝ) v_j =
      BesselPotentialSpace.inclusion (by push_cast; linarith :
          (j : ℝ) - 2 ≤ ((j + 1 : ℕ) : ℝ) - 2) f_j := by
      refine besselPotential_inclusion_injective
        (by linarith [Nat.cast_nonneg (α := ℝ) j] : (0 : ℝ) - 2 ≤ (j : ℝ) - 2) ?_
      have hL := DFunLike.congr_fun
        (Symbol.inclusion_comp_quantizeSobolev (c.hasCompactSpatialSupport_localSymbol hkl)
          (Nat.cast_nonneg (α := ℝ) j)) v_j
      have hC := DFunLike.congr_fun
        (Symbol.inclusion_comp_quantizeSobolev
          (c.hasCompactSpatialSupport_commSymbol hkl η.contDiff η.hasCompactSupport)
          (Nat.cast_nonneg (α := ℝ) j)) w_j
      simp only [ContinuousLinearMap.comp_apply] at hL hC
      rw [hL, hv_j0]
      dsimp only [ηC]
      rw [bumpToComplexSchwartz_eq, quantizeSobolev_localSymbol_smulLeftCLM_zero c hkl η η.contDiff
          η.hasCompactSupport u₀, ← bumpToComplexSchwartz_eq, hPDE,
        smulLeftCLM_toBesselPotentialSpaceCLM, hcomm_loc, ← hw_j, ← hC]
      simp only [f_j, ηC, map_add, BesselPotentialSpace.inclusion_inclusion,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
    have hχ_supp : tsupport (χC : CoordinateSpace m → ℂ) ⊆ Metric.ball c.center (3 * c.R / 8) :=
      (tsupport_bumpToComplexSchwartz_subset χ).trans
        (Metric.closedBall_subset_ball (by rw [hχOut]; exact hr₂))
    obtain ⟨w_next, hw_next⟩ :=
      ClassicalSymbol.exists_inclusion_eq_smulLeftCLM_of_quantizeSobolev_eq
      (c.isElliptic_ellipticSymbol hkl hm)
      (c.hasCompactSpatialSupport_localSymbol hkl)
      (hasCompactSupport_bumpToComplexSchwartz χ)
      (c.localSymbol_eventuallyEq_ellipticSymbol hkl hχ_supp)
      (by push_cast; linarith : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ))
      hOp_eq
    refine ⟨w_next, ?_⟩
    calc BesselPotentialSpace.inclusion (Nat.cast_nonneg (j + 1)) w_next
        = BesselPotentialSpace.inclusion (Nat.cast_nonneg j)
            (BesselPotentialSpace.inclusion (by push_cast; linarith : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ))
              w_next) := by
          rw [BesselPotentialSpace.inclusion_inclusion]
      _ = BesselPotentialSpace.inclusion (Nat.cast_nonneg j)
            (BesselPotentialSpace.smulLeftCLM (j : ℝ) χC v_j) := by rw [hw_next]
      _ = BesselPotentialSpace.smulLeftCLM 0 χC
            (BesselPotentialSpace.inclusion (Nat.cast_nonneg j) v_j) :=
          inclusion_smulLeftCLM _ _ _
      _ = BesselPotentialSpace.smulLeftCLM 0 χC (BesselPotentialSpace.smulLeftCLM 0 ηC u₀) := by
          rw [hv_j0]
      _ = BesselPotentialSpace.smulLeftCLM 0 χC u₀ := by
          refine smulLeftCLM_smulLeftCLM_of_eq_one 0 χC ηC (fun y hy ↦ ?_) u₀
          have hmem : y ∈ Metric.closedBall c.center r₂ := by
            have hsup : y ∈ tsupport (χC : CoordinateSpace m → ℂ) := subset_tsupport _ hy
            have := tsupport_bumpToComplexSchwartz_subset χ hsup
            rwa [hχOut] at this
          have hη1 : η y = 1 := η.one_of_mem_closedBall hmem
          simp [ηC, hη1]

end SobolevBootstrap

/-! ### Section 3: Smooth chart representatives and global regularity -/

section GlobalRegularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- **Pillar 2 (Elliptic regularity for weak solutions of the Hodge Laplacian)**:
if `u : HodgeL2 o hkl` satisfies `⟪u, toH (Δ φ)⟫ = ⟪toH f, toH φ⟫` for all smooth `k`-forms `φ`,
then `u = toH α` for a smooth `k`-form `α` solving `Δ α = f`. -/
theorem exists_smoothForm_of_weak_laplacian
    [BoundarylessManifold I M] [CompactSpace M] [NeZero m] [MeasurableSpace E] [BorelSpace E]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (u : HodgeL2 o hkl) (f : SmoothForm I M ℝ k)
    (hweak : ∀ φ : SmoothForm I M ℝ k,
      ⟪u, toH o hkl (SmoothForm.hodgeLaplacian o hkl φ)⟫_ℝ = ⟪toH o hkl f, toH o hkl φ⟫_ℝ) :
    ∃ α : SmoothForm I M ℝ k, toH o hkl α = u ∧ SmoothForm.hodgeLaplacian o hkl α = f := by
  obtain ⟨cov⟩ := exists_hodgeCover o
  let θ₁ : ∀ i : Fin cov.N, ContDiffBump (cov.chart i).center := fun i ↦
    { rIn := (cov.chart i).R / 4
      rOut := 5 * (cov.chart i).R / 16
      rIn_pos := by linarith [(cov.chart i).hR_pos]
      rIn_lt_rOut := by linarith [(cov.chart i).hR_pos] }
  let θ₂ : ∀ i : Fin cov.N, ContDiffBump (cov.chart i).center := fun i ↦
    { rIn := (cov.chart i).R / 8
      rOut := 3 * (cov.chart i).R / 16
      rIn_pos := by linarith [(cov.chart i).hR_pos]
      rIn_lt_rOut := by linarith [(cov.chart i).hR_pos] }
  have hchart_rep : ∀ i : Fin cov.N, ∃ u_i : 𝓢(CoordinateSpace m, FormFiber m k),
      localizeH (cov.chart i) hkl (θ₂ i) (θ₂ i).contDiff (r := 3 * (cov.chart i).R / 16)
        (by linarith [(cov.chart i).hR_pos]) (by rw [(θ₂ i).tsupport_eq]) u =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 u_i := by
    intro i
    let c := cov.chart i
    let u₀ := localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
      (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) u
    have hPDE := quantizeSobolev_localSymbol_localizeH_eq c hkl u f hweak
    have hlifts : ∀ j : ℕ, ∃ w : H^{(j : ℝ)}(CoordinateSpace m, FormFiber m k),
        BesselPotentialSpace.inclusion (Nat.cast_nonneg j) w =
          BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₁ i)) u₀ := fun j ↦
      exists_sobolev_lift_smulLeftCLM c hkl (NeZero.ne m) u₀ (weightSchwartz c hkl f) hPDE
        j (c.R / 4) (5 * c.R / 16) (by linarith [c.hR_pos]) (by linarith [c.hR_pos])
        (by linarith [c.hR_pos]) (θ₁ i) rfl rfl
    obtain ⟨g, hg_sm, hg_ae⟩ := exists_smooth_rep_of_sobolev_lifts _ hlifts
    let u_i : 𝓢(CoordinateSpace m, FormFiber m k) :=
      HasCompactSupport.toSchwartzMap (f := fun y ↦ θ₂ i y • g y)
        ((θ₂ i).hasCompactSupport.smul_right) ((θ₂ i).contDiff.fun_smul hg_sm)
    refine ⟨u_i, ?_⟩
    have hloc_eq : localizeH c hkl (θ₂ i) (θ₂ i).contDiff (r := 3 * c.R / 16)
        (by linarith [c.hR_pos]) (by rw [(θ₂ i).tsupport_eq]) u =
      BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₂ i))
        (BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₁ i)) u₀) := by
      have hcontL : Continuous (fun v : HodgeL2 o hkl ↦
          localizeH c hkl (θ₂ i) (θ₂ i).contDiff (r := 3 * c.R / 16)
            (by linarith [c.hR_pos]) (by rw [(θ₂ i).tsupport_eq]) v) :=
        ContinuousLinearMap.continuous _
      have hcontR : Continuous (fun v : HodgeL2 o hkl ↦
          BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₂ i))
            (BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₁ i))
              (localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
                (by linarith [c.hR_pos])
                (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) v))) :=
        ((BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₂ i))).continuous.comp
          ((BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₁ i))).continuous.comp
            (ContinuousLinearMap.continuous _)))
      dsimp only [u₀]
      refine (denseRange_toH o hkl).induction_on u (isClosed_eq hcontL hcontR) fun φ ↦ ?_
      rw [localizeH_toH, localizeH_toH, smulLeftCLM_toBesselPotentialSpaceCLM,
        smulLeftCLM_toBesselPotentialSpaceCLM]
      congr 1
      apply SchwartzMap.ext
      intro y
      rw [SchwartzMap.smulLeftCLM_apply_apply (bumpToComplexSchwartz (θ₂ i)).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply (bumpToComplexSchwartz (θ₁ i)).hasTemperateGrowth,
        bumpToComplexSchwartz_apply, bumpToComplexSchwartz_apply, coordSchwartz_apply,
        coordSchwartz_apply]
      by_cases hy : y ∈ Metric.closedBall c.center (3 * c.R / 16)
      · have h1 : θ₁ i y = 1 :=
          (θ₁ i).one_of_mem_closedBall
            (Metric.closedBall_subset_closedBall (by dsimp only [θ₁, c]; linarith [c.hR_pos]) hy)
        have hb : bumpBlend c y = 1 :=
          (bumpBlend c).one_of_mem_closedBall
            (by
              rw [bumpBlend_rIn]
              exact Metric.closedBall_subset_closedBall (by linarith [c.hR_pos]) hy)
        simp [h1, hb, ← Complex.coe_algebraMap, algebraMap_smul]
      · have h0 : θ₂ i y = 0 := by
          by_contra hne
          have : y ∈ tsupport (θ₂ i) := subset_tsupport _ hne
          rw [(θ₂ i).tsupport_eq] at this
          exact hy this
        simp [h0]
    rw [hloc_eq]
    apply BesselPotentialSpace.ext
    refine DFunLike.ext _ _ fun ψ ↦ ?_
    rw [BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply,
      toDistr_zero_eq_toLp, Lp.toTemperedDistribution_apply,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with y hy
    rw [SchwartzMap.smulLeftCLM_apply_apply (bumpToComplexSchwartz (θ₂ i)).hasTemperateGrowth,
      bumpToComplexSchwartz_apply, hy]
    simp only [u_i, HasCompactSupport.toSchwartzMap_toFun, smul_eq_mul, mul_smul,
      ← Complex.coe_algebraMap, algebraMap_smul]
    exact smul_comm (θ₂ i y) (ψ y) (g y)
  choose u_chart hu_chart using hchart_rep
  let α : SmoothForm I M ℝ k :=
    ∑ i : Fin cov.N, (cov.chart i).coordToForm
      (bumpForRadius (cov.chart i) (r := (cov.chart i).R / 8)
        (by linarith [(cov.chart i).hR_pos]))
      (bumpForRadius_rOut_lt _ _)
      (fun y ↦ cov.weight i y • fiberRe m k (u_chart i y))
      ((cov.hweight_smooth i).fun_smul ((fiberRe m k).contDiff.comp (u_chart i).smooth'))
  have hα : toH o hkl α = u := by
    rw [map_sum]
    have hterm : ∀ i : Fin cov.N,
        toH o hkl ((cov.chart i).coordToForm
          (bumpForRadius (cov.chart i) (r := (cov.chart i).R / 8)
            (by linarith [(cov.chart i).hR_pos]))
          (bumpForRadius_rOut_lt _ _)
          (fun y ↦ cov.weight i y • fiberRe m k (u_chart i y))
          ((cov.hweight_smooth i).fun_smul ((fiberRe m k).contDiff.comp (u_chart i).smooth'))) =
        reconstructH (cov.chart i) hkl (cov.weight i) (cov.hweight_smooth i)
          (by linarith [(cov.chart i).hR_pos]) (cov.hweight_supp i)
          (localizeH (cov.chart i) hkl (θ₂ i) (θ₂ i).contDiff (r := 3 * (cov.chart i).R / 16)
            (by linarith [(cov.chart i).hR_pos]) (by rw [(θ₂ i).tsupport_eq]) u) := fun i ↦ by
      rw [hu_chart i, reconstructH_toBesselPotentialSpaceCLM]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    exact sum_reconstructH_localizeH cov hkl (fun i ↦ θ₂ i) (fun i ↦ (θ₂ i).contDiff)
      (fun i ↦ 3 * (cov.chart i).R / 16) (fun i ↦ by linarith [(cov.chart i).hR_pos])
      (fun i ↦ by rw [(θ₂ i).tsupport_eq])
      (fun i y hy ↦ (θ₂ i).one_of_mem_closedBall hy) u
  refine ⟨α, hα, ?_⟩
  have hdiff_zero : toH o hkl (SmoothForm.hodgeLaplacian o hkl α - f) = 0 := by
    have hinner0 : ∀ d : SmoothForm I M ℝ k,
        ⟪toH o hkl (SmoothForm.hodgeLaplacian o hkl α - f), toH o hkl d⟫_ℝ = 0 := fun d ↦ by
      rw [map_sub, inner_sub_left, inner_toH, hodgeInner_hodgeLaplacian_comm o hkl α d,
        ← inner_toH o hkl, hα, hweak d, sub_self]
    have hnorm0 : ‖toH o hkl (SmoothForm.hodgeLaplacian o hkl α - f)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hinner0 _
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
  have heq : toH o hkl (SmoothForm.hodgeLaplacian o hkl α) = toH o hkl f := by
    rw [map_sub, sub_eq_zero] at hdiff_zero
    exact hdiff_zero
  exact toH_injective o hkl heq

end GlobalRegularity

end TauCeti
