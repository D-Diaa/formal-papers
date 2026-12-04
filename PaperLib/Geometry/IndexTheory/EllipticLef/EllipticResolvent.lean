module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticHodge

/-!
# Coercive Elliptic Resolvents, Hodge Cokernel, and Intertwining

This file builds on `EllipticHodge` to construct:

1. `resolventStepOp`, `resolventStepEquivZero`, `resolventStepEquiv`, `resolventPowLift`,
   `resolventOp`, `resolventPowOp`: coercive resolvent `(I + ε^{2d} L)^{-1}` and its smoothing
   powers `(I + ε^{2d} L)^{-N}` for every `ε > 0`, with `L²` contraction, self-adjointness,
   fixing of `laplacianKer`, and smoothness preservation.
2. Instantiation for an elliptic differential operator `D` of order `d > 0` with `Δ_V = D* D` and
   `Δ_W = D D*`: `finiteDimensional_ker_elliptic`, `hodgeCokerEquiv`,
   `finiteDimensional_coker_elliptic`, and the exact intertwining identities with `D` and `D*`.
-/

noncomputable section

open scoped Manifold ContDiff InnerProductSpace FourierTransform SchwartzMap LineDeriv
  BesselPotentialSpace
open Bundle MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open PaperLib

namespace TauCeti

open PaperLib.Geometry.IndexTheory

public section

/-! ### 1. Coercive Resolvent `(I + ε^{2d} L)^{-1}` and Smoothing Powers -/

section ResolventSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The coercive operator `I + ε^{2d} L : GlobalSobolev O (2d + k) →L[ℂ] GlobalSobolev O k`. -/
def resolventStepOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (ε : ℝ) (k : ℕ) :
    GlobalSobolev O (((d + d) + k : ℕ) : ℤ) →L[ℂ] GlobalSobolev O (k : ℤ) :=
  globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d))) +
    ((ε ^ (2 * d) : ℝ) : ℂ) • laplacianOp O L k

omit [BoundarylessManifold I M] in
theorem resolventStepOp_chartEmbedGlobal (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (ε : ℝ) (k : ℕ) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    resolventStepOp O L ε k (chartEmbedGlobal O (((d + d) + k : ℕ) : ℤ) s) =
      chartEmbedGlobal O (k : ℤ) (s + ((ε ^ (2 * d) : ℝ) : ℂ) • ComplexPair.map L.1 s) := by
  dsimp only [resolventStepOp]
  rw [add_apply, smul_apply, globalInclusion_chartEmbedGlobal, laplacianOp_chartEmbedGlobal,
    map_add, map_smul]

omit [BoundarylessManifold I M] in
theorem resolventStepOp_zero_chartEmbedGlobal (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (ε : ℝ) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    resolventStepOp O L ε 0 (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s) =
      chartEmbedGlobal O 0 (s + ((ε ^ (2 * d) : ℝ) : ℂ) • ComplexPair.map L.1 s) :=
  resolventStepOp_chartEmbedGlobal O L ε 0 s

omit [BoundarylessManifold I M] in
theorem resolventStepOp_zero_apply (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (ε : ℝ) (u : GlobalSobolev O ((d + d : ℕ) : ℤ)) :
    resolventStepOp O L ε 0 u =
      globalInclusion O (Int.natCast_nonneg (d + d)) u +
        ((ε ^ (2 * d) : ℝ) : ℂ) • laplacianOp O L 0 u := by
  dsimp only [resolventStepOp]
  rfl

omit [BoundarylessManifold I M] in
private theorem laplacianOp_zero_apply_eq (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (u : GlobalSobolev O ((d + d : ℕ) : ℤ)) :
    laplacianOp O L 0 u =
      globalInclusion O (by omega : 0 ≤ ((d + d : ℕ) : ℤ) - ((d + d : ℕ) : ℤ))
        (lefDiffOpSob O O L ((d + d : ℕ) : ℤ) u) := by
  rw [laplacianOp_eq O L 0, ContinuousLinearMap.comp_apply]
  rfl

omit [BoundarylessManifold I M] in
private theorem globalInclusion_comp_laplacianOp_zero (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d)) :
    globalInclusion O (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ 0) ∘L laplacianOp O L 0 =
      lefDiffOpSob O O L 0 ∘L globalInclusion O (by omega : 0 ≤ (((d + d) + 0 : ℕ) : ℤ)) := by
  refine globalSobolev_clm_ext O fun s ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    globalInclusion_chartEmbedGlobal, diffOpSobolev_chartEmbedGlobal]
  change globalInclusion O (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ 0)
      (laplacianOp O L 0 (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s)) = _
  rw [laplacianOp_zero_chartEmbedGlobal]
  exact globalInclusion_chartEmbedGlobal O (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ 0)
    (ComplexPair.map L.1 s)

omit [BoundarylessManifold I M] in
theorem globalInclusion_comp_resolventStepOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (ε : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    globalInclusion O (Int.ofNat_le.mpr hk) ∘L resolventStepOp O L ε k₂ =
      resolventStepOp O L ε k₁ ∘L
        globalInclusion O (Int.ofNat_le.mpr (Nat.add_le_add_left hk (d + d))) := by
  refine globalSobolev_clm_ext O fun s ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, resolventStepOp_chartEmbedGlobal,
    globalInclusion_chartEmbedGlobal]

omit [BoundarylessManifold I M] in
theorem re_inner_laplacianOp_nonneg (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (u : GlobalSobolev O ((d + d : ℕ) : ℤ)) :
    0 ≤ (inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) u) (laplacianOp O L 0 u)).re := by
  have hcont : Continuous fun w : GlobalSobolev O ((d + d : ℕ) : ℤ) ↦
      (inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) w) (laplacianOp O L 0 w)).re :=
    Complex.continuous_re.comp
      ((globalInclusion O _).continuous.inner (laplacianOp O L 0).continuous)
  have hcl : IsClosed {w : GlobalSobolev O ((d + d : ℕ) : ℤ) |
      0 ≤ (inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) w) (laplacianOp O L 0 w)).re} :=
    isClosed_le continuous_const hcont
  have hdense : Set.range (chartEmbedGlobal O ((d + d : ℕ) : ℤ)) ⊆
      {w | 0 ≤ (inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) w)
        (laplacianOp O L 0 w)).re} := by
    rintro _ ⟨s, rfl⟩
    change 0 ≤ (inner ℂ (globalInclusion O _ (chartEmbedGlobal O _ s))
      (laplacianOp O L 0 (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s))).re
    rw [globalInclusion_chartEmbedGlobal, laplacianOp_zero_chartEmbedGlobal]
    change 0 ≤ (inner ℂ (chartEmbedGlobal O 0 s)
      (chartEmbedGlobal O 0 (ComplexPair.map L.1 s))).re
    rw [inner_chartEmbedGlobal_zero, complexAtlasInner_def, ComplexPair.map_re, ComplexPair.map_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
    rw [atlasIntegral_add_of_continuous A (O.contMDiff_fiberInner s.re (L.1 s.re)).continuous
      (O.contMDiff_fiberInner s.im (L.1 s.im)).continuous]
    exact add_nonneg (hL_nonneg s.re) (hL_nonneg s.im)
  have hcl_sub := closure_minimal hdense hcl
  rw [(denseRange_chartEmbedGlobal O ((d + d : ℕ) : ℤ)).closure_eq] at hcl_sub
  exact hcl_sub trivial

omit [BoundarylessManifold I M] in
/-- Coercive `H^0` bound: `‖ι u‖ ≤ ‖(I + ε^{2d} L) u‖` for `ε > 0`. -/
theorem norm_globalInclusion_le_resolventStepOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    {ε : ℝ} (hε : 0 < ε) (u : GlobalSobolev O ((d + d : ℕ) : ℤ)) :
    ‖globalInclusion O (Int.natCast_nonneg (d + d)) u‖ ≤ ‖resolventStepOp O L ε 0 u‖ := by
  let u0 := globalInclusion O (Int.natCast_nonneg (d + d)) u
  by_cases hu0 : ‖u0‖ = 0
  · rw [hu0]; exact norm_nonneg _
  · have hpos : 0 < ‖u0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    have hre : ‖u0‖ ^ 2 ≤ (inner ℂ u0 (resolventStepOp O L ε 0 u)).re := by
      rw [resolventStepOp_zero_apply, inner_add_right,
        inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
      have hself : (inner ℂ u0 u0).re = ‖u0‖ ^ 2 := by
        rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
      have hnn : 0 ≤ ε ^ (2 * d) * (inner ℂ u0 (laplacianOp O L 0 u)).re :=
        mul_nonneg (pow_nonneg hε.le _) (re_inner_laplacianOp_nonneg O L hL_nonneg u)
      linarith
    have hcs : (inner ℂ u0 (resolventStepOp O L ε 0 u)).re ≤
        ‖u0‖ * ‖resolventStepOp O L ε 0 u‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hsq : ‖u0‖ * ‖u0‖ ≤ ‖u0‖ * ‖resolventStepOp O L ε 0 u‖ := by
      rw [← sq]; exact hre.trans hcs
    exact le_of_mul_le_mul_left hsq hpos

omit [BoundarylessManifold I M] in
private theorem resolventStepOp_zero_orth_weak (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    {ε : ℝ} (hε : 0 < ε) (w : GlobalSobolev O 0)
    (hw : w ∈ (LinearMap.range (resolventStepOp O L ε 0).toLinearMap)ᗮ) :
    lefDiffOpSob O O L 0 w =
      globalInclusion O (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ 0)
        (((-(ε ^ (2 * d))⁻¹ : ℝ) : ℂ) • w) := by
  let c : ℝ := ε ^ (2 * d)
  have hc_pos : 0 < c := pow_pos hε _
  have hc_ne : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  refine globalInclusion_injective O
    (by omega : -((d + d : ℕ) : ℤ) ≤ 0 - ((d + d : ℕ) : ℤ)) ?_
  rw [globalInclusion_comp]
  have hdiff :
      globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0 - ((d + d : ℕ) : ℤ))
          (lefDiffOpSob O O L 0 w) -
        globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0) (((-c⁻¹ : ℝ) : ℂ) • w) = 0 := by
    refine eq_zero_of_chartPairing_chartEmbedGlobal_eq_zero O ((d + d : ℕ) : ℤ) _ fun s ↦ ?_
    have hsub_pair :
        chartPairing (Module.finrank ℝ E) (Module.finrank ℝ F) A.m ((d + d : ℕ) : ℤ)
            (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s).1
            ((globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0 - ((d + d : ℕ) : ℤ))
                (lefDiffOpSob O O L 0 w) -
              globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0)
                (((-c⁻¹ : ℝ) : ℂ) • w)).1) =
          chartPairing (Module.finrank ℝ E) (Module.finrank ℝ F) A.m ((d + d : ℕ) : ℤ)
            (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s).1
            (globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0 - ((d + d : ℕ) : ℤ))
              (lefDiffOpSob O O L 0 w)).1 -
          chartPairing (Module.finrank ℝ E) (Module.finrank ℝ F) A.m ((d + d : ℕ) : ℤ)
            (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s).1
            (globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0)
              (((-c⁻¹ : ℝ) : ℂ) • w)).1 := by
      simp only [chartPairing_def, Submodule.coe_sub, PiLp.sub_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      generalize (globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0 - ((d + d : ℕ) : ℤ))
        (lefDiffOpSob O O L 0 w)).1.ofLp i = a
      generalize (globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0)
        (((-c⁻¹ : ℝ) : ℂ) • w)).1.ofLp i = b
      have hsub : (a - b).toLp = a.toLp - b.toLp := by
        have hneg : (-b).toLp = -b.toLp := by
          rw [← neg_one_smul ℂ b, BesselPotentialSpace.toLp_smul, neg_one_smul]
        rw [sub_eq_add_neg, BesselPotentialSpace.toLp_add, hneg, ← sub_eq_add_neg]
      rw [hsub, inner_sub_right]
    rw [hsub_pair, chartPairing_diffOpSobolev_symm O L hL_symm, globalInclusion_coe,
      chartPairing_inclusion_right _ _ _ (Int.natCast_nonneg (d + d)),
      ← globalInclusion_coe O (Int.natCast_nonneg (d + d))]
    have hL0 : globalInclusion O (by omega : 0 ≤ ((d + d : ℕ) : ℤ) - ((d + d : ℕ) : ℤ))
          (lefDiffOpSob O O L ((d + d : ℕ) : ℤ) (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s)) =
        laplacianOp O L 0 (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s) :=
      (laplacianOp_zero_apply_eq O L (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s)).symm
    rw [hL0]
    change inner ℂ (laplacianOp O L 0 (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s)) w -
        inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d))
          (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s)) (((-c⁻¹ : ℝ) : ℂ) • w) = 0
    have horth := (Submodule.mem_orthogonal _ _).mp hw
      (resolventStepOp O L ε 0 (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s))
      ⟨chartEmbedGlobal O ((d + d : ℕ) : ℤ) s, rfl⟩
    rw [resolventStepOp_zero_apply, inner_add_left, inner_smul_left,
      Complex.conj_ofReal] at horth
    rw [inner_smul_right, Complex.ofReal_neg, Complex.ofReal_inv]
    apply mul_left_cancel₀ hc_ne
    rw [mul_zero, mul_sub]
    have hcancel : ((c : ℝ) : ℂ) * (-((c : ℝ) : ℂ)⁻¹ *
        inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d))
          (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s)) w) =
        -inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d))
          (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s)) w := by
      field_simp [hc_ne]
    rw [hcancel, sub_neg_eq_add]
    dsimp only [c] at horth ⊢
    rw [add_comm]
    exact horth
  exact sub_eq_zero.mp hdiff

private theorem resolventStepOp_zero_orth_eq_zero (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    {ε : ℝ} (hε : 0 < ε) (w : GlobalSobolev O 0)
    (hw : w ∈ (LinearMap.range (resolventStepOp O L ε 0).toLinearMap)ᗮ) : w = 0 := by
  let c : ℝ := ε ^ (2 * d)
  have hc_pos : 0 < c := pow_pos hε _
  have hweak := resolventStepOp_zero_orth_weak O L hL_symm hε w hw
  obtain ⟨w₁, hw₁⟩ := elliptic_regularity_lift O L hL_pos (Int.natCast_nonneg (d + d)) w
    (globalInclusion O (by omega : ((d + d : ℕ) : ℤ) - ((d + d : ℕ) : ℤ) ≤ 0)
      (((-c⁻¹ : ℝ) : ℂ) • w)) (by rw [hweak, globalInclusion_comp])
  have hTw₁ : resolventStepOp O L ε 0 w₁ = 0 := by
    refine globalInclusion_injective O (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ 0) ?_
    rw [map_zero, resolventStepOp_zero_apply, map_add, map_smul, hw₁]
    have hL_inc : globalInclusion O (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ 0)
        (laplacianOp O L 0 w₁) = lefDiffOpSob O O L 0 w := by
      have h := congrArg (fun T ↦ T w₁) (globalInclusion_comp_laplacianOp_zero O L)
      simp only [ContinuousLinearMap.comp_apply] at h
      rw [h, hw₁]
    rw [hL_inc, hweak, map_smul, smul_smul]
    have hmul : ((ε ^ (2 * d) : ℝ) : ℂ) * ((-c⁻¹ : ℝ) : ℂ) = -1 := by
      dsimp only [c]
      rw [← Complex.ofReal_mul, mul_neg, mul_inv_cancel₀ (ne_of_gt hc_pos), Complex.ofReal_neg,
        Complex.ofReal_one]
    rw [hmul, neg_one_smul, add_neg_cancel]
  have hw_le := norm_globalInclusion_le_resolventStepOp O L hL_nonneg hε w₁
  rw [hw₁, hTw₁, norm_zero] at hw_le
  exact norm_le_zero_iff.mp hw_le

/-- Base-level coercive resolvent equivalence `(I + ε^{2d} L) : H^{2d} ≃L[ℂ] H^0`. -/
def resolventStepEquivZero (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    {ε : ℝ} (hε : 0 < ε) :
    GlobalSobolev O ((d + d : ℕ) : ℤ) ≃L[ℂ] GlobalSobolev O 0 := by
  have hap := lef_apriori_est O L hL_pos (Int.natCast_nonneg (d + d))
  let C₀ := hap.choose
  have hC₀0 : 0 ≤ C₀ := hap.choose_spec.1
  let c : ℝ := ε ^ (2 * d)
  have hc_pos : 0 < c := pow_pos hε _
  let Ctot : ℝ := C₀ * (2 / c + 1) + 1
  have hCtot_pos : 0 < Ctot := by positivity
  refine clEquivOfBoundAndOrthBot (resolventStepOp O L ε 0) hCtot_pos (fun u ↦ ?_)
    (resolventStepOp_zero_orth_eq_zero O L hL_pos hL_symm hL_nonneg hε)
  have hu0 := norm_globalInclusion_le_resolventStepOp O L hL_nonneg hε u
  have hL_le : ‖laplacianOp O L 0 u‖ ≤ (2 / c) * ‖resolventStepOp O L ε 0 u‖ := by
    have heq : ((c : ℝ) : ℂ) • laplacianOp O L 0 u =
        resolventStepOp O L ε 0 u - globalInclusion O (Int.natCast_nonneg (d + d)) u := by
      dsimp only [c]
      rw [resolventStepOp_zero_apply]
      abel
    have h1 : c * ‖laplacianOp O L 0 u‖ ≤ 2 * ‖resolventStepOp O L ε 0 u‖ := by
      calc c * ‖laplacianOp O L 0 u‖
          = ‖((c : ℝ) : ℂ) • laplacianOp O L 0 u‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        _ = ‖resolventStepOp O L ε 0 u - globalInclusion O (Int.natCast_nonneg (d + d)) u‖ := by
              rw [heq]
        _ ≤ ‖resolventStepOp O L ε 0 u‖ + ‖globalInclusion O (Int.natCast_nonneg (d + d)) u‖ :=
              norm_sub_le _ _
        _ ≤ 2 * ‖resolventStepOp O L ε 0 u‖ := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    linarith
  have hD_le : ‖lefDiffOpSob O O L ((d + d : ℕ) : ℤ) u‖ ≤
      (2 / c) * ‖resolventStepOp O L ε 0 u‖ := by
    rw [← norm_laplacianOp_zero_apply O L]
    exact hL_le
  calc ‖u‖ ≤ C₀ * (‖lefDiffOpSob O O L ((d + d : ℕ) : ℤ) u‖ +
          ‖globalInclusion O (Int.natCast_nonneg (d + d)) u‖) := hap.choose_spec.2 u
    _ ≤ C₀ * ((2 / c) * ‖resolventStepOp O L ε 0 u‖ + ‖resolventStepOp O L ε 0 u‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hD_le hu0) hC₀0
    _ = (C₀ * (2 / c + 1)) * ‖resolventStepOp O L ε 0 u‖ := by ring
    _ ≤ Ctot * ‖resolventStepOp O L ε 0 u‖ := by
        dsimp only [Ctot]
        nlinarith [norm_nonneg (resolventStepOp O L ε 0 u)]

theorem resolventStepEquivZero_apply (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    {ε : ℝ} (hε : 0 < ε) (u : GlobalSobolev O ((d + d : ℕ) : ℤ)) :
    resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε u = resolventStepOp O L ε 0 u := by
  dsimp only [resolventStepEquivZero]
  exact clEquivOfBoundAndOrthBot_apply _ _ _ _ u

/-- Higher-order coercive resolvent equivalence `(I + ε^{2d} L) : H^{2d + k} ≃L[ℂ] H^k` for any
`k : ℕ` and `ε > 0`, proved via regularity bootstrap from `resolventStepEquivZero`. -/
def resolventStepEquiv (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    GlobalSobolev O (((d + d) + k : ℕ) : ℤ) ≃L[ℂ] GlobalSobolev O (k : ℤ) := by
  have hinj : LinearMap.ker (resolventStepOp O L ε k).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have h0 : resolventStepOp O L ε 0
        (globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_right (d + d) k)) u) = 0 := by
      have hcomm := congrArg (fun T ↦ T u)
        (globalInclusion_comp_resolventStepOp O L ε (Nat.zero_le k))
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      have hu0 : resolventStepOp O L ε k u = 0 := hu
      rw [← hcomm, hu0, map_zero]
    have h1 : globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_right (d + d) k)) u = 0 :=
      (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).injective (by
        rw [resolventStepEquivZero_apply, resolventStepEquivZero_apply, h0, map_zero])
    exact globalInclusion_injective O _ (h1.trans (map_zero _).symm)
  have hsurj : LinearMap.range (resolventStepOp O L ε k).toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro g
    let u₀ : GlobalSobolev O ((d + d : ℕ) : ℤ) :=
      (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).symm
        (globalInclusion O (Int.natCast_nonneg k) g)
    have hu₀_eq : resolventStepOp O L ε 0 u₀ = globalInclusion O (Int.natCast_nonneg k) g := by
      simpa only [resolventStepEquivZero_apply] using
        (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).apply_symm_apply
          (globalInclusion O (Int.natCast_nonneg k) g)
    let c : ℝ := ε ^ (2 * d)
    have hc_ne : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (pow_pos hε _))
    have hboot : ∀ j : ℕ, j ≤ k →
        ∃ uj : GlobalSobolev O (((d + d) + j : ℕ) : ℤ),
          globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_right (d + d) j)) uj = u₀ := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨u₀, globalInclusion_self O _ u₀⟩
      | succ j ih =>
        intro hj
        obtain ⟨uj, huj⟩ := ih (Nat.le_of_succ_le hj)
        have hstep_eq : resolventStepOp O L ε j uj =
            globalInclusion O (Int.ofNat_le.mpr (Nat.le_of_succ_le hj)) g := by
          refine globalInclusion_injective O (Int.natCast_nonneg j) ?_
          have hcomm := congrArg (fun T ↦ T uj)
            (globalInclusion_comp_resolventStepOp O L ε (Nat.zero_le j))
          simp only [ContinuousLinearMap.comp_apply] at hcomm
          rw [hcomm, huj, hu₀_eq, globalInclusion_comp]
        let rhs : GlobalSobolev O ((j + 1 : ℕ) : ℤ) :=
          ((c⁻¹ : ℝ) : ℂ) •
            (globalInclusion O (Int.ofNat_le.mpr hj) g -
              globalInclusion O (Int.ofNat_le.mpr (by omega : j + 1 ≤ (d + d) + j)) uj)
        have hLu_j : lefDiffOpSob O O L (((d + d) + j : ℕ) : ℤ) uj =
            globalInclusion O (by omega : (((d + d) + j : ℕ) : ℤ) - ((d + d : ℕ) : ℤ) ≤
              (((d + d) + (j + 1) : ℕ) : ℤ) - ((d + d : ℕ) : ℤ))
              (globalInclusion O (by omega :
                (((d + d) + (j + 1) : ℕ) : ℤ) - ((d + d : ℕ) : ℤ) ≤ ((j + 1 : ℕ) : ℤ)) rhs) := by
          refine globalInclusion_injective O
            (by omega : (j : ℤ) ≤ (((d + d) + j : ℕ) : ℤ) - ((d + d : ℕ) : ℤ)) ?_
          have hL_j : globalInclusion O
                (by omega : (j : ℤ) ≤ (((d + d) + j : ℕ) : ℤ) - ((d + d : ℕ) : ℤ))
                (lefDiffOpSob O O L (((d + d) + j : ℕ) : ℤ) uj) =
              laplacianOp O L j uj := by
            rw [laplacianOp_eq O L j, ContinuousLinearMap.comp_apply]
          rw [hL_j, globalInclusion_comp, globalInclusion_comp]
          dsimp only [rhs]
          rw [map_smul, map_sub, globalInclusion_comp, globalInclusion_comp]
          refine smul_right_injective (GlobalSobolev O (j : ℤ)) hc_ne ?_
          dsimp only
          rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (pow_pos hε _)),
            Complex.ofReal_one, one_smul]
          have h1 := hstep_eq
          dsimp only [resolventStepOp] at h1
          rw [add_apply, smul_apply] at h1
          exact eq_sub_of_add_eq' h1
        obtain ⟨uj1, huj1⟩ := elliptic_regularity_lift O L hL_pos
          (Int.ofNat_le.mpr (by omega : (d + d) + j ≤ (d + d) + (j + 1))) uj _ hLu_j
        refine ⟨uj1, ?_⟩
        rw [← huj, ← huj1, globalInclusion_comp]
    obtain ⟨uk, huk⟩ := hboot k le_rfl
    refine ⟨uk, ?_⟩
    change resolventStepOp O L ε k uk = g
    refine globalInclusion_injective O (Int.natCast_nonneg k) ?_
    have hcomm := congrArg (fun T ↦ T uk)
      (globalInclusion_comp_resolventStepOp O L ε (Nat.zero_le k))
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [hcomm, huk, hu₀_eq]
  exact ContinuousLinearEquiv.ofBijective (resolventStepOp O L ε k) hinj hsurj

theorem resolventStepEquiv_apply (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (k : ℕ) (u : GlobalSobolev O (((d + d) + k : ℕ) : ℤ)) :
    resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε k u = resolventStepOp O L ε k u := by
  dsimp only [resolventStepEquiv]
  rfl

/-- Iterated smoothing resolvent
`R_ε^N : GlobalSobolev O 0 →L[ℂ] GlobalSobolev O ((d + d) * N)`. -/
def resolventPowLift (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    (N : ℕ) → GlobalSobolev O 0 →L[ℂ] GlobalSobolev O (((d + d) * N : ℕ) : ℤ)
  | 0 => ContinuousLinearMap.id ℂ (GlobalSobolev O 0)
  | N + 1 =>
      globalInclusion O (Int.ofNat_le.mpr (Nat.le_of_eq (by ring))) ∘L
        (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε
          ((d + d) * N)).symm.toContinuousLinearMap ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N

theorem resolventPowLift_zero (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε 0 =
      ContinuousLinearMap.id ℂ (GlobalSobolev O 0) := by
  dsimp only [resolventPowLift]

theorem resolventPowLift_succ (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N + 1) =
      globalInclusion O (Int.ofNat_le.mpr (Nat.le_of_eq (by ring))) ∘L
        (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε
          ((d + d) * N)).symm.toContinuousLinearMap ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N := by
  dsimp only [resolventPowLift]

/-- Single-step `H^0 → H^0` resolvent `R_ε = (I + ε^{2d} L)^{-1}`. -/
def resolventOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    {ε : ℝ} (hε : 0 < ε) :
    GlobalSobolev O 0 →L[ℂ] GlobalSobolev O 0 :=
  globalInclusion O (Int.natCast_nonneg (d + d)) ∘L
    (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).symm.toContinuousLinearMap

/-- `N`-th power `H^0 → H^0` resolvent `R_ε^N`. -/
def resolventPowOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    GlobalSobolev O 0 →L[ℂ] GlobalSobolev O 0 :=
  globalInclusion O (Int.natCast_nonneg ((d + d) * N)) ∘L
    resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N

theorem resolventPowOp_eq (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N =
      globalInclusion O (Int.natCast_nonneg ((d + d) * N)) ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N := by
  dsimp only [resolventPowOp]

theorem resolventStepEquiv_symm_compat (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (k : ℕ) (u : GlobalSobolev O (k : ℤ)) :
    globalInclusion O (Int.natCast_nonneg ((d + d) + k))
        ((resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε k).symm u) =
      resolventOp O L hL_pos hL_symm hL_nonneg hε (globalInclusion O (Int.natCast_nonneg k) u) := by
  have h1 :
      globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_right (d + d) k))
          ((resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε k).symm u) =
        (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).symm
          (globalInclusion O (Int.natCast_nonneg k) u) := by
    apply (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, resolventStepEquivZero_apply]
    have hcomm := congrArg (fun T ↦ T
        ((resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε k).symm u))
      (globalInclusion_comp_resolventStepOp O L ε (Nat.zero_le k))
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [← hcomm]
    congr 1
    exact (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε k).apply_symm_apply u
  dsimp only [resolventOp]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← h1, globalInclusion_comp]

theorem resolventPowOp_zero (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε 0 =
      ContinuousLinearMap.id ℂ (GlobalSobolev O 0) := by
  ext1 u
  dsimp only [resolventPowOp, resolventPowLift]
  exact globalInclusion_self O 0 u

theorem resolventPowOp_succ (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε (N + 1) =
      resolventOp O L hL_pos hL_symm hL_nonneg hε ∘L
        resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N := by
  ext1 u
  dsimp only [resolventPowOp, resolventPowLift]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [globalInclusion_comp]
  exact resolventStepEquiv_symm_compat O L hL_pos hL_symm hL_nonneg hd hε ((d + d) * N) _

theorem resolventPowOp_add (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N₁ N₂ : ℕ) :
    resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂) =
      resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₁ ∘L
        resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₂ := by
  induction N₁ with
  | zero =>
    rw [zero_add, resolventPowOp_zero, ContinuousLinearMap.id_comp]
  | succ N₁ ih =>
    rw [Nat.succ_add, resolventPowOp_succ, resolventPowOp_succ, ih, ContinuousLinearMap.comp_assoc]

theorem norm_resolventOp_apply_le (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    {ε : ℝ} (hε : 0 < ε) (u : GlobalSobolev O 0) :
    ‖resolventOp O L hL_pos hL_symm hL_nonneg hε u‖ ≤ ‖u‖ := by
  have h := norm_globalInclusion_le_resolventStepOp O L hL_nonneg hε
    ((resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).symm u)
  have happ : resolventStepOp O L ε 0
      ((resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).symm u) = u := by
    simpa only [resolventStepEquivZero_apply] using
      (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).apply_symm_apply u
  rw [happ] at h
  exact h

theorem norm_resolventPowOp_apply_le (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) (u : GlobalSobolev O 0) :
    ‖resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N u‖ ≤ ‖u‖ := by
  induction N with
  | zero =>
    rw [resolventPowOp_zero, ContinuousLinearMap.id_apply]
  | succ N ih =>
    rw [resolventPowOp_succ, ContinuousLinearMap.comp_apply]
    exact (norm_resolventOp_apply_le O L hL_pos hL_symm hL_nonneg hε _).trans ih

/-- Self-adjointness of `resolventOp` on `GlobalSobolev O 0`. -/
theorem inner_resolventOp_symm (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    {ε : ℝ} (hε : 0 < ε) (u v : GlobalSobolev O 0) :
    inner ℂ (resolventOp O L hL_pos hL_symm hL_nonneg hε u) v =
      inner ℂ u (resolventOp O L hL_pos hL_symm hL_nonneg hε v) := by
  let x := (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).symm u
  let y := (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).symm v
  have hx : resolventStepOp O L ε 0 x = u := by
    simpa only [resolventStepEquivZero_apply] using
      (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).apply_symm_apply u
  have hy : resolventStepOp O L ε 0 y = v := by
    simpa only [resolventStepEquivZero_apply] using
      (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).apply_symm_apply v
  have hsymm_L :
      inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) x) (laplacianOp O L 0 y) =
        inner ℂ (laplacianOp O L 0 x) (globalInclusion O (Int.natCast_nonneg (d + d)) y) := by
    have h1 := chartPairing_diffOpSobolev_symm O L hL_symm x
      (globalInclusion O (Int.natCast_nonneg (d + d)) y)
    have h2 := chartPairing_inclusion_right (Module.finrank ℝ E) (Module.finrank ℝ F) A.m
      (Int.natCast_nonneg (d + d)) x.1 (laplacianOp O L 0 y).1
    have hcomm := congrArg (fun T ↦ T y)
      (globalInclusion_comp_diffOpSobolev O O L (Int.natCast_nonneg (d + d)))
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    have hinc :
        globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0 - ((d + d : ℕ) : ℤ))
            (lefDiffOpSob O O L 0 (globalInclusion O (Int.natCast_nonneg (d + d)) y)) =
          globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0) (laplacianOp O L 0 y) := by
      rw [← hcomm, laplacianOp_zero_apply_eq O L y, globalInclusion_comp, globalInclusion_comp]
    rw [hinc, globalInclusion_coe, ← laplacianOp_zero_apply_eq O L x] at h1
    exact h2.symm.trans h1
  change inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) x) v =
    inner ℂ u (globalInclusion O (Int.natCast_nonneg (d + d)) y)
  rw [← hx, ← hy]
  dsimp only [resolventStepOp]
  simp only [add_apply, smul_apply, inner_add_right,
    inner_add_left, inner_smul_right, inner_smul_left, Complex.conj_ofReal, hsymm_L]

theorem inner_resolventPowOp_symm (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) (u v : GlobalSobolev O 0) :
    inner ℂ (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N u) v =
      inner ℂ u (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N v) := by
  induction N generalizing u v with
  | zero =>
    rw [resolventPowOp_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  | succ N ih =>
    calc inner ℂ (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε (N + 1) u) v
        = inner ℂ (resolventOp O L hL_pos hL_symm hL_nonneg hε
            (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N u)) v := by
              rw [resolventPowOp_succ, ContinuousLinearMap.comp_apply]
      _ = inner ℂ (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N u)
            (resolventOp O L hL_pos hL_symm hL_nonneg hε v) :=
              inner_resolventOp_symm O L hL_pos hL_symm hL_nonneg hε _ _
      _ = inner ℂ u (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N
            (resolventOp O L hL_pos hL_symm hL_nonneg hε v)) := ih _ _
      _ = inner ℂ u (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε (N + 1) v) := by
            congr 1
            have h1 : resolventOp O L hL_pos hL_symm hL_nonneg hε =
                resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε 1 := by
              rw [resolventPowOp_succ, resolventPowOp_zero, ContinuousLinearMap.comp_id]
            rw [h1, ← ContinuousLinearMap.comp_apply, ← resolventPowOp_add]

/-- `resolventOp` fixes every element of `laplacianKer O L`. -/
theorem resolventOp_of_mem_ker (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    {ε : ℝ} (hε : 0 < ε) {u : GlobalSobolev O 0} (hu : u ∈ laplacianKer O L) :
    resolventOp O L hL_pos hL_symm hL_nonneg hε u = u := by
  obtain ⟨s, ⟨hs1, hs2⟩, -⟩ := exists_chartEmbedGlobal_of_mem_laplacianKer O L hL_pos hu
  have heq : resolventStepOp O L ε 0 (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s) = u := by
    rw [resolventStepOp_zero_chartEmbedGlobal, hs2, smul_zero, add_zero, hs1]
  have hsymm : (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).symm u =
      chartEmbedGlobal O ((d + d : ℕ) : ℤ) s := by
    apply (resolventStepEquivZero O L hL_pos hL_symm hL_nonneg hε).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, resolventStepEquivZero_apply]
    exact heq.symm
  dsimp only [resolventOp]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsymm,
    globalInclusion_chartEmbedGlobal, hs1]

theorem resolventPowOp_of_mem_ker (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) {u : GlobalSobolev O 0} (hu : u ∈ laplacianKer O L) :
    resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N u = u := by
  induction N with
  | zero =>
    rw [resolventPowOp_zero, ContinuousLinearMap.id_apply]
  | succ N ih =>
    rw [resolventPowOp_succ, ContinuousLinearMap.comp_apply, ih,
      resolventOp_of_mem_ker O L hL_pos hL_symm hL_nonneg hε hu]

/-- Smoothness of `resolventOp`: `resolventOp` maps smooth sections into smooth sections. -/
theorem exists_chartEmbedGlobal_resolventOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    ∃! t : ComplexPair (Cₛ^∞⟮I; F, V⟯),
      chartEmbedGlobal O 0 t =
        resolventOp O L hL_pos hL_symm hL_nonneg hε (chartEmbedGlobal O 0 s) := by
  refine exists_chartEmbedGlobal_of_forall_mem_globalSobolev O _ fun k ↦ ?_
  refine ⟨globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d)))
      ((resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε k).symm
        (chartEmbedGlobal O (k : ℤ) s)), ?_⟩
  rw [globalInclusion_comp, resolventStepEquiv_symm_compat, globalInclusion_chartEmbedGlobal]

end ResolventSection

/-! ### 2. Hodge Theory and Intertwining for an Elliptic Operator `D` (`0 < d`) -/

section EllipticHodgeTheory

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

theorem laplacianV_pos (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) :
    ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x), ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * OV.fiberInner x
        (bundlePrincipalSymbol I F V F V (laplacianV OV OW D) x
          BoundarylessManifold.isInteriorPoint ξ v) v := by
  intro x ξ v hξ hv
  rw [fiberInner_bundlePrincipalSymbol_laplacianV]
  have hbij :=
    (isEllipticDifferentialOperator_iff D).mp hD x BoundarylessManifold.isInteriorPoint ξ hξ
  have hne : bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint ξ v ≠ 0 :=
    fun h0 ↦ hv (hbij.1 (h0.trans (map_zero _).symm))
  exact lt_of_le_of_ne (OW.fiberInner_self_nonneg x _)
    (Ne.symm (mt (OW.fiberInner_self_eq_zero x _) hne))

theorem laplacianW_pos (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) :
    ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (w : W x), ξ ≠ 0 → w ≠ 0 →
      0 < (-1 : ℝ) ^ d * OW.fiberInner x
        (bundlePrincipalSymbol I G W G W (laplacianW OV OW D) x
          BoundarylessManifold.isInteriorPoint ξ w) w := by
  intro x ξ w hξ hw
  rw [fiberInner_bundlePrincipalSymbol_laplacianW]
  have hDadj := isElliptic_formalAdjointOp OV OW D hD
  have hbij := (isEllipticDifferentialOperator_iff (formalAdjointOp OV OW D)).mp hDadj x
    BoundarylessManifold.isInteriorPoint ξ hξ
  have hne : bundlePrincipalSymbol I G W F V (formalAdjointOp OV OW D) x
      BoundarylessManifold.isInteriorPoint ξ w ≠ 0 :=
    fun h0 ↦ hw (hbij.1 (h0.trans (map_zero _).symm))
  exact lt_of_le_of_ne (OV.fiberInner_self_nonneg x _)
    (Ne.symm (mt (OV.fiberInner_self_eq_zero x _) hne))

omit [BoundarylessManifold I M] in
theorem laplacianV_nonneg (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s : Cₛ^∞⟮I; F, V⟯) :
    0 ≤ A.atlasIntegral (fun x ↦ OV.fiberInner x (s x) ((laplacianV OV OW D).1 s x)) := by
  rw [atlasIntegral_laplacianV_eq]
  exact A.atlasIntegral_nonneg fun x ↦ OW.fiberInner_self_nonneg x (D.1 s x)

omit [BoundarylessManifold I M] in
theorem laplacianW_nonneg (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (t : Cₛ^∞⟮I; G, W⟯) :
    0 ≤ A.atlasIntegral (fun x ↦ OW.fiberInner x (t x) ((laplacianW OV OW D).1 t x)) := by
  have hsym : (fun x ↦ OW.fiberInner x (t x) ((laplacianW OV OW D).1 t x)) =
      fun x ↦ OW.fiberInner x ((laplacianW OV OW D).1 t x) (t x) :=
    funext fun x ↦ OW.fiberInner_symm x _ _
  rw [hsym, atlasIntegral_laplacianW_eq]
  exact A.atlasIntegral_nonneg fun x ↦
    OV.fiberInner_self_nonneg x ((formalAdjointOp OV OW D).1 t x)

/-- **Finite dimensionality of `ker D`** for an elliptic operator `D` of order `d > 0`. -/
theorem finiteDimensional_ker_elliptic (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (hd : 0 < d) :
    FiniteDimensional ℝ (LinearMap.ker D.1) := by
  let _ : FiniteDimensional ℂ (laplacianKer OV (laplacianV OV OW D)) :=
    finiteDimensional_laplacianKer OV (laplacianV OV OW D) (laplacianV_pos OV OW D hD) hd
  let e1 := laplacianKerEquiv OV (laplacianV OV OW D) (laplacianV_pos OV OW D hD)
  let e2 := ComplexPair.kerEquiv (laplacianV OV OW D).1
  let _ : FiniteDimensional ℂ (ComplexPair (LinearMap.ker (laplacianV OV OW D).1)) :=
    (e1.symm.trans e2).finiteDimensional
  have hfin_L : FiniteDimensional ℝ (LinearMap.ker (laplacianV OV OW D).1) :=
    ComplexPair.finiteDimensional_real_of_complex
  have hker_eq : LinearMap.ker D.1 = LinearMap.ker (laplacianV OV OW D).1 := by
    ext s
    exact (laplacianV_apply_eq_zero_iff OV OW D s).symm
  exact hker_eq.symm ▸ hfin_L

/-- **Hodge isomorphism**: `ker D* ≃ₗ[ℝ] coker D` for an elliptic operator `D` of order `d > 0`. -/
def hodgeCokerEquiv (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (hd : 0 < d) :
    LinearMap.ker (formalAdjointOp OV OW D).1 ≃ₗ[ℝ] Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1 :=
  LinearEquiv.ofBijective
    ((LinearMap.range D.1).mkQ.comp (LinearMap.ker (formalAdjointOp OV OW D).1).subtype)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro k hk
      change Submodule.Quotient.mk k.1 = (0 : Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) at hk
      rw [Submodule.Quotient.mk_eq_zero] at hk
      obtain ⟨s, hs⟩ := hk
      apply Subtype.ext
      refine eq_zero_of_atlasIntegral_fiberInner_self_eq_zero A OW ?_
      have h1 := atlasIntegral_fiberInner_formalAdjoint OV OW D s k.1
      have hk0 : lefAdj OV OW D k.1 = 0 := by
        rw [← formalAdjointOp_coe OV OW D]
        exact k.2
      rw [hs, hk0] at h1
      rw [h1]
      simpa [OV.fiberInner_zero_right] using atlasIntegral_zero (F' := ℝ) A,
     by
      intro q
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range D.1) q
      let LW := laplacianW OV OW D
      have hWpos := laplacianW_pos OV OW D hD
      have hWsymm := atlasIntegral_laplacianW_symm OV OW D
      obtain ⟨sk, ⟨hsk1, hsk2⟩, -⟩ := exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos
        ((laplacianKer OW LW).starProjection_apply_mem
          (chartEmbedGlobal OW 0 (ComplexPair.ofReal t)))
      obtain ⟨sg, hsg, -⟩ :=
        exists_chartEmbedGlobal_greenOp OW LW hWpos hWsymm hd (ComplexPair.ofReal t)
      have hsplit : ComplexPair.ofReal t = sk + ComplexPair.map LW.1 sg := by
        apply chartEmbedGlobal_injective OW 0
        rw [map_add, hsk1, ← laplacianOp_zero_chartEmbedGlobal OW LW sg, hsg,
          laplacianOp_greenOp OW LW hWpos hWsymm hd, add_sub_cancel]
      have ht_re : t = sk.re + LW.1 sg.re := congrArg ComplexPair.re hsplit
      have hsk_ker : (formalAdjointOp OV OW D).1 sk.re = 0 :=
        (laplacianW_apply_eq_zero_iff OV OW D sk.re).mp (congrArg ComplexPair.re hsk2)
      refine ⟨⟨sk.re, hsk_ker⟩, ?_⟩
      change Submodule.Quotient.mk sk.re = Submodule.Quotient.mk t
      rw [Submodule.Quotient.eq]
      refine ⟨-((formalAdjointOp OV OW D).1 sg.re), ?_⟩
      change D.1 (-((formalAdjointOp OV OW D).1 sg.re)) = sk.re - t
      rw [map_neg, ht_re]
      have hLWsg : LW.1 sg.re = D.1 ((formalAdjointOp OV OW D).1 sg.re) := by
        dsimp only [LW]; rw [laplacianW_coe, LinearMap.comp_apply]
      rw [hLWsg]
      abel⟩

@[simp]
theorem hodgeCokerEquiv_apply (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (hd : 0 < d)
    (k : LinearMap.ker (formalAdjointOp OV OW D).1) :
    hodgeCokerEquiv OV OW D hD hd k = Submodule.Quotient.mk k.1 := by
  dsimp only [hodgeCokerEquiv]
  rfl

/-- **Finite dimensionality of `coker D`** for an elliptic operator `D` of order `d > 0`. -/
theorem finiteDimensional_coker_elliptic (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (hd : 0 < d) :
    FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) := by
  let _ : FiniteDimensional ℂ (laplacianKer OW (laplacianW OV OW D)) :=
    finiteDimensional_laplacianKer OW (laplacianW OV OW D) (laplacianW_pos OV OW D hD) hd
  let e1 := laplacianKerEquiv OW (laplacianW OV OW D) (laplacianW_pos OV OW D hD)
  let e2 := ComplexPair.kerEquiv (laplacianW OV OW D).1
  let _ : FiniteDimensional ℂ (ComplexPair (LinearMap.ker (laplacianW OV OW D).1)) :=
    (e1.symm.trans e2).finiteDimensional
  have hfin_L : FiniteDimensional ℝ (LinearMap.ker (laplacianW OV OW D).1) :=
    ComplexPair.finiteDimensional_real_of_complex
  have hker_eq : LinearMap.ker (formalAdjointOp OV OW D).1 =
      LinearMap.ker (laplacianW OV OW D).1 := by
    ext t
    exact (laplacianW_apply_eq_zero_iff OV OW D t).symm
  let _ : FiniteDimensional ℝ (LinearMap.ker (formalAdjointOp OV OW D).1) :=
    hker_eq.symm ▸ hfin_L
  exact (hodgeCokerEquiv OV OW D hD hd).finiteDimensional

/-- Exact intertwining `D ∘ R_{V,ε} = R_{W,ε} ∘ D` on smooth sections. -/
theorem diffOpSobolev_D_comp_resolventOp (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    lefDiffOpSob OV OW D (d : ℤ)
        (globalInclusion OV (Int.ofNat_le.mpr (by omega : d ≤ (d + d) + d))
          ((resolventStepEquiv OV (laplacianV OV OW D) (laplacianV_pos OV OW D hD)
            (atlasIntegral_laplacianV_symm OV OW D) (laplacianV_nonneg OV OW D) hd hε d).symm
            (chartEmbedGlobal OV (d : ℤ) s))) =
      globalInclusion OW (by omega : (d : ℤ) - (d : ℤ) ≤ 0)
        (resolventOp OW (laplacianW OV OW D) (laplacianW_pos OV OW D hD)
          (atlasIntegral_laplacianW_symm OV OW D) (laplacianW_nonneg OV OW D) hε
          (chartEmbedGlobal OW 0 (ComplexPair.map D.1 s))) := by
  let LV := laplacianV OV OW D
  let LW := laplacianW OV OW D
  have hVpos := laplacianV_pos OV OW D hD
  have hVsym := atlasIntegral_laplacianV_symm OV OW D
  have hVnn := laplacianV_nonneg OV OW D
  have hWpos := laplacianW_pos OV OW D hD
  have hWsym := atlasIntegral_laplacianW_symm OV OW D
  have hWnn := laplacianW_nonneg OV OW D
  obtain ⟨t, ht, -⟩ := exists_chartEmbedGlobal_resolventOp OV LV hVpos hVsym hVnn hd hε s
  have htd : (resolventStepEquiv OV LV hVpos hVsym hVnn hd hε d).symm
      (chartEmbedGlobal OV (d : ℤ) s) = chartEmbedGlobal OV (((d + d) + d : ℕ) : ℤ) t := by
    refine globalInclusion_injective OV (Int.natCast_nonneg ((d + d) + d)) ?_
    rw [resolventStepEquiv_symm_compat, globalInclusion_chartEmbedGlobal,
      globalInclusion_chartEmbedGlobal, ht]
  have hs_eq : t + ((ε ^ (2 * d) : ℝ) : ℂ) • ComplexPair.map LV.1 t = s := by
    apply chartEmbedGlobal_injective OV (d : ℤ)
    rw [← resolventStepOp_chartEmbedGlobal OV LV ε d t, ← htd]
    exact (resolventStepEquiv OV LV hVpos hVsym hVnn hd hε d).apply_symm_apply _
  have hDt_eq : ComplexPair.map D.1 t +
      ((ε ^ (2 * d) : ℝ) : ℂ) • ComplexPair.map LW.1 (ComplexPair.map D.1 t) =
      ComplexPair.map D.1 s := by
    have hcomm : ComplexPair.map LW.1 (ComplexPair.map D.1 t) =
        ComplexPair.map D.1 (ComplexPair.map LV.1 t) :=
      ComplexPair.ext rfl rfl
    rw [hcomm, ← map_smul, ← map_add, hs_eq]
  have hRW : resolventOp OW LW hWpos hWsym hWnn hε (chartEmbedGlobal OW 0 (ComplexPair.map D.1 s)) =
      chartEmbedGlobal OW 0 (ComplexPair.map D.1 t) := by
    have hstep : resolventStepOp OW LW ε 0
        (chartEmbedGlobal OW ((d + d : ℕ) : ℤ) (ComplexPair.map D.1 t)) =
        chartEmbedGlobal OW 0 (ComplexPair.map D.1 s) := by
      rw [resolventStepOp_zero_chartEmbedGlobal, hDt_eq]
    have hsymm : (resolventStepEquivZero OW LW hWpos hWsym hWnn hε).symm
        (chartEmbedGlobal OW 0 (ComplexPair.map D.1 s)) =
        chartEmbedGlobal OW ((d + d : ℕ) : ℤ) (ComplexPair.map D.1 t) := by
      apply (resolventStepEquivZero OW LW hWpos hWsym hWnn hε).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, resolventStepEquivZero_apply]
      exact hstep.symm
    dsimp only [resolventOp]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsymm,
      globalInclusion_chartEmbedGlobal]
  rw [htd, globalInclusion_chartEmbedGlobal, diffOpSobolev_chartEmbedGlobal, hRW,
    globalInclusion_chartEmbedGlobal]

/-- Exact intertwining `D ∘ R_{V,ε}^N = R_{W,ε}^N ∘ D` on smooth sections for every `N : ℕ`. -/
theorem resolventPowOp_D_comm (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    ∃ t : ComplexPair (Cₛ^∞⟮I; F, V⟯),
      chartEmbedGlobal OV 0 t =
        resolventPowOp OV (laplacianV OV OW D) (laplacianV_pos OV OW D hD)
          (atlasIntegral_laplacianV_symm OV OW D) (laplacianV_nonneg OV OW D) hd hε N
          (chartEmbedGlobal OV 0 s) ∧
      chartEmbedGlobal OW 0 (ComplexPair.map D.1 t) =
        resolventPowOp OW (laplacianW OV OW D) (laplacianW_pos OV OW D hD)
          (atlasIntegral_laplacianW_symm OV OW D) (laplacianW_nonneg OV OW D) hd hε N
          (chartEmbedGlobal OW 0 (ComplexPair.map D.1 s)) := by
  let LV := laplacianV OV OW D
  let LW := laplacianW OV OW D
  have hVpos := laplacianV_pos OV OW D hD
  have hVsym := atlasIntegral_laplacianV_symm OV OW D
  have hVnn := laplacianV_nonneg OV OW D
  have hWpos := laplacianW_pos OV OW D hD
  have hWsym := atlasIntegral_laplacianW_symm OV OW D
  have hWnn := laplacianW_nonneg OV OW D
  induction N generalizing s with
  | zero =>
    refine ⟨s, ?_, ?_⟩
    · rw [resolventPowOp_zero, ContinuousLinearMap.id_apply]
    · rw [resolventPowOp_zero, ContinuousLinearMap.id_apply]
  | succ N ih =>
    obtain ⟨t₁, ht₁V, ht₁W⟩ := ih s
    obtain ⟨t₂, ht₂V, -⟩ := exists_chartEmbedGlobal_resolventOp OV LV hVpos hVsym hVnn hd hε t₁
    have hstep := diffOpSobolev_D_comp_resolventOp OV OW D hD hd hε t₁
    have ht₂d : (resolventStepEquiv OV LV hVpos hVsym hVnn hd hε d).symm
        (chartEmbedGlobal OV (d : ℤ) t₁) = chartEmbedGlobal OV (((d + d) + d : ℕ) : ℤ) t₂ := by
      refine globalInclusion_injective OV (Int.natCast_nonneg ((d + d) + d)) ?_
      rw [resolventStepEquiv_symm_compat, globalInclusion_chartEmbedGlobal,
        globalInclusion_chartEmbedGlobal, ht₂V]
    rw [ht₂d, globalInclusion_chartEmbedGlobal, diffOpSobolev_chartEmbedGlobal] at hstep
    have hDW : chartEmbedGlobal OW 0 (ComplexPair.map D.1 t₂) =
        resolventOp OW LW hWpos hWsym hWnn hε
          (chartEmbedGlobal OW 0 (ComplexPair.map D.1 t₁)) := by
      refine globalInclusion_injective OW (by omega : (d : ℤ) - (d : ℤ) ≤ 0) ?_
      rw [globalInclusion_chartEmbedGlobal]
      exact hstep
    refine ⟨t₂, ?_, ?_⟩
    · rw [resolventPowOp_succ, ContinuousLinearMap.comp_apply, ← ht₁V, ht₂V]
    · rw [resolventPowOp_succ, ContinuousLinearMap.comp_apply, ← ht₁W, hDW]

/-- Smooth Hodge intertwining `D* (G_W t) = G_V (D* t)` on smooth sections. -/
theorem greenOp_formalAdjoint_comm (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (hd : 0 < d)
    (s : ComplexPair (Cₛ^∞⟮I; G, W⟯)) :
    ∃ t : ComplexPair (Cₛ^∞⟮I; G, W⟯),
      chartEmbedGlobal OW ((d + d : ℕ) : ℤ) t =
        greenOp OW (laplacianW OV OW D) (laplacianW_pos OV OW D hD)
          (atlasIntegral_laplacianW_symm OV OW D) hd (chartEmbedGlobal OW 0 s) ∧
      chartEmbedGlobal OV ((d + d : ℕ) : ℤ)
          (ComplexPair.map (formalAdjointOp OV OW D).1 t) =
        greenOp OV (laplacianV OV OW D) (laplacianV_pos OV OW D hD)
          (atlasIntegral_laplacianV_symm OV OW D) hd
          (chartEmbedGlobal OV 0 (ComplexPair.map (formalAdjointOp OV OW D).1 s)) := by
  let LV := laplacianV OV OW D
  let LW := laplacianW OV OW D
  have hVpos := laplacianV_pos OV OW D hD
  have hVsym := atlasIntegral_laplacianV_symm OV OW D
  have hWpos := laplacianW_pos OV OW D hD
  have hWsym := atlasIntegral_laplacianW_symm OV OW D
  obtain ⟨t, ht, -⟩ := exists_chartEmbedGlobal_greenOp OW LW hWpos hWsym hd s
  refine ⟨t, ht, ?_⟩
  obtain ⟨sk, ⟨hsk1, hsk2⟩, -⟩ := exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos
    ((laplacianKer OW LW).starProjection_apply_mem (chartEmbedGlobal OW 0 s))
  have hLWt : ComplexPair.map LW.1 t = s - sk := by
    apply chartEmbedGlobal_injective OW 0
    rw [← laplacianOp_zero_chartEmbedGlobal OW LW t, ht,
      laplacianOp_greenOp OW LW hWpos hWsym hd, map_sub, hsk1]
  have hDadj_sk : ComplexPair.map (formalAdjointOp OV OW D).1 sk = 0 := by
    refine ComplexPair.ext ?_ ?_
    · exact (laplacianW_apply_eq_zero_iff OV OW D sk.re).mp (congrArg ComplexPair.re hsk2)
    · exact (laplacianW_apply_eq_zero_iff OV OW D sk.im).mp (congrArg ComplexPair.im hsk2)
  have hLV_Dadjt :
      ComplexPair.map LV.1 (ComplexPair.map (formalAdjointOp OV OW D).1 t) =
        ComplexPair.map (formalAdjointOp OV OW D).1 s := by
    have hcomm : ComplexPair.map LV.1 (ComplexPair.map (formalAdjointOp OV OW D).1 t) =
        ComplexPair.map (formalAdjointOp OV OW D).1 (ComplexPair.map LW.1 t) := by
      refine ComplexPair.ext ?_ ?_ <;>
        simp [LV, LW, ComplexPair.map_re, ComplexPair.map_im, laplacianV_coe, laplacianW_coe]
    rw [hcomm, hLWt, map_sub, hDadj_sk, sub_zero]
  have horth_Dadjt :
      chartEmbedGlobal OV 0 (ComplexPair.map (formalAdjointOp OV OW D).1 t) ∈
        (laplacianKer OV LV)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    obtain ⟨skV, ⟨hskV1, hskV2⟩, -⟩ := exists_chartEmbedGlobal_of_mem_laplacianKer OV LV hVpos hk
    rw [← hskV1, ← globalInclusion_chartEmbedGlobal OV (Int.natCast_nonneg d) skV,
      ← globalInclusion_chartEmbedGlobal OV (by omega : 0 ≤ (d : ℤ) - (d : ℤ)),
      ← diffOpSobolev_chartEmbedGlobal OW OV (formalAdjointOp OV OW D) (d : ℤ) t,
      ← inner_diffOpSobolev_formalAdjoint OV OW D
        (chartEmbedGlobal OV (d : ℤ) skV) (chartEmbedGlobal OW (d : ℤ) t),
      diffOpSobolev_chartEmbedGlobal]
    have hDskV : ComplexPair.map D.1 skV = 0 := by
      refine ComplexPair.ext ?_ ?_
      · exact (laplacianV_apply_eq_zero_iff OV OW D skV.re).mp (congrArg ComplexPair.re hskV2)
      · exact (laplacianV_apply_eq_zero_iff OV OW D skV.im).mp (congrArg ComplexPair.im hskV2)
    rw [hDskV, map_zero, map_zero, inner_zero_left]
  refine globalInclusion_injective OV (Int.natCast_nonneg (d + d)) ?_
  have hleft := greenOp0_laplacianOp OV LV hVpos hVsym hd
    (chartEmbedGlobal OV ((d + d : ℕ) : ℤ) (ComplexPair.map (formalAdjointOp OV OW D).1 t))
  rw [greenOp0_apply, laplacianOp_zero_chartEmbedGlobal, hLV_Dadjt,
    globalInclusion_chartEmbedGlobal] at hleft
  have hproj0 : (laplacianKer OV LV).starProjection
      (chartEmbedGlobal OV 0 (ComplexPair.map (formalAdjointOp OV OW D).1 t)) = 0 := by
    let u := chartEmbedGlobal OV 0 (ComplexPair.map (formalAdjointOp OV OW D).1 t)
    have h1 := (laplacianKer OV LV).starProjection_apply_mem u
    have h2 := (laplacianKer OV LV).sub_starProjection_mem_orthogonal u
    have h3 := Submodule.sub_mem (laplacianKer OV LV)ᗮ horth_Dadjt h2
    rw [sub_sub_cancel] at h3
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp h3 _ h1)
  rw [hproj0, sub_zero] at hleft
  rw [globalInclusion_chartEmbedGlobal]
  exact hleft.symm

end EllipticHodgeTheory

end

end TauCeti
